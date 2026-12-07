# Formalization of `arXiv:2509.03910v2`: *An invertible generative model for forward and inverse problems*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical slips and boundary conditions encountered in the compiled LaTeX source (`reversible_simulator.tex`, `arXiv:2509.03910v2`) during formalization in Lean 4, together with the amended formulations and formal counterexamples.

### 1. Transposed Domain/Codomain Variables in Section 3 Remark (Line 454)

- **Source text** (`reversible_simulator.tex`, line 454):
  > "Indeed, any map $S = (S_1, S_2)$ with $(S_1)_\# \mu_{\mathbf{X}} = \mu_{\mathbf{U}}$ and $(S_2)_\# \mu_{\mathbf{F}} = \mu_{\mathbf{Y}}$ will satisfy *iii)* and *iv)* without necessarily achieving *i)* and *ii)*."
- **Note**: In Definition 3.1, $S$ maps $\mathbb{R}^{n+m}$ (with law $\mu_U \otimes \mu_Y$) to $\mathbb{R}^{n+m}$ (with law $\mu_X \otimes \mu_F$), so $S_1$ takes $(u, y)$ to $x$ and $S_2$ takes $(u, y)$ to $f$. For a decoupled product map $S(u, y) = (\varphi_1(u), \varphi_2(y))$, condition *iii)* $S_\#(\mu_U \otimes \mu_Y) = \mu_X \otimes \mu_F$ requires $(\varphi_1)_\# \mu_U = \mu_X$ and $(\varphi_2)_\# \mu_Y = \mu_F$ (the reverse direction of the printed pushforwards).
- **Formalization & Witness**: `exists_forward_reverse_not_reversibleSimulator` in `Papers/arxiv_2509_03910/ReversibleSimulator.lean` constructs a decoupled map $S = \mathrm{id}$ with $(\varphi_1)_\# \mu_U = \mu_X$ and $(\varphi_2)_\# \mu_Y = \mu_F$ on a correlated bivariate Gaussian target $\mu_{U,F}$, proving that *iii)* and *iv)* hold while *i)* and *ii)* fail.

### 2. Typographical Subscript in Theorem 3.4 (Line 468)

- **Source text** (`reversible_simulator.tex`, line 468):
  > "Then $S$ is a Reversible Simulator (cf. Definition 3.1) for the reference and target measures $\mu_{\mathbf{X}}, \mu_{\mathbf{Y}}$, and $\mu_{\mathbf{U},\mathbf{Y}}$."
- **Note**: The target joint measure introduced on line 461 and used throughout the proof (lines 471–486) is $\mu_{\mathbf{U},\mathbf{F}}$; $\mu_{\mathbf{U},\mathbf{Y}}$ on line 468 is a typographical slip.
- **Formalization**: `isReversibleSimulator_of_triangular` in `Papers/arxiv_2509_03910/ReversibleSimulator.lean` states and proves the theorem for the target joint measure $\mu_{U,F}$.

### 3. Notation Shifts in Lemma 3.7 (Lines 715–732)

- **Source text** (`reversible_simulator.tex`, lines 715–732): Items *i)* and *ii)* write $\pi_{\mathbf{Y}}$ and $\pi_{\mathbf{X}}$ for the reference measures $\mu_{\mathbf{Y}}$ and $\mu_{\mathbf{X}}$ introduced on line 704, and the proof writes $S(\mathbf{y}, \mathbf{u})$, $S_2(\mathbf{y}, \mathbf{u})$, and $\pi_{\mathbf{F} \times \mathbf{X}}$ with transposed argument order relative to $S(\mathbf{u}, \mathbf{y})$, $S_2(\mathbf{u}, \mathbf{y})$, and $\mu_{\mathbf{X}} \otimes \mu_{\mathbf{F}}$.
- **Formalization**: `lossJ1_eq_zero_iff` through `wassersteinLoss_variational_iff` in `Papers/arxiv_2509_03910/VariationalLoss.lean` formalize all five parts *i)*–*v)* with consistent reference measures $\mu_X, \mu_Y$ and argument ordering $(u, y)$ and $(x, f)$.

### 4. Covariance Matrix Typo in Upper-Triangular Map $\widehat{F}$ (Section 4.1, Line 804)

- **Source text** (`reversible_simulator.tex`, line 804):
  $$\widehat{F} = \begin{pmatrix} \Sigma_{\text{post}}^{1/2} & \Sigma_{\mathbf{U}} K^\top (K \Sigma_{\mathbf{U}} K^\top + \Sigma_{\mathbf{U}})^{-1/2} \\ 0 & (K \Sigma_{\mathbf{U}} K^\top + \Sigma_{\mathbf{F}})^{1/2} \end{pmatrix}$$
- **Note**: The upper-right block prints $(K \Sigma_{\mathbf{U}} K^\top + \Sigma_{\mathbf{U}})^{-1/2}$ instead of $(K \Sigma_{\mathbf{U}} K^\top + \Sigma_{\mathbf{F}})^{-1/2}$. When $m \neq n$, $K \Sigma_{\mathbf{U}} K^\top \in \mathbb{R}^{m \times m}$ and $\Sigma_{\mathbf{U}} \in \mathbb{R}^{n \times n}$ cannot even be added; when $m = n$ and $\Sigma_{\mathbf{U}} \neq \Sigma_{\mathbf{F}}$, placing the typographical factor $L_{\mathrm{typo}}$ in the $(1,2)$ block with $L_Y$ in the $(2,2)$ block fails to satisfy $\widehat{F} \widehat{F}^\top = \Sigma_{\mathbf{U},\mathbf{F}}$.
- **Formalization & Counterexample**: `upperTriangularCovMatrix` in `Papers/arxiv_2509_03910/LinearGaussian.lean` uses the observation marginal covariance $\Sigma_Y = K \Sigma_{\mathbf{U}} K^\top + \Sigma_{\mathbf{F}}$ and proves $\widehat{F} \widehat{F}^\top = \Sigma_{\mathbf{U},\mathbf{F}}$ via the Woodbury identity (`upperTriangularCovMatrix_mul_transpose`). `exists_upperTriangularCovMatrix_typo_counterexample` gives a concrete $1 \times 1$ witness ($\Sigma_{\mathbf{U}} = 2 I_1, K = I_1, \Sigma_{\mathbf{F}} = 7 I_1$, with positive-diagonal Cholesky factors $L_Y = 3 I_1$, $L_{\mathrm{typo}} = 2 I_1$, and $L_{\mathrm{post}} = \sqrt{14/9}\,I_1$) showing that placing $L_{\mathrm{typo}}$ in the $(1,2)$ block and $L_Y$ in the $(2,2)$ block fails $\widehat{F} \widehat{F}^\top = \Sigma_{\mathbf{U},\mathbf{F}}$ for every choice of factors $(L_{\mathrm{post}}, L_Y, L_{\mathrm{typo}})$.

### 5. Missing Transposes on Non-Symmetric Cholesky Factors in $S$ and $R$ (Section 4.1, Lines 810 & 813)

- **Source text** (`reversible_simulator.tex`, lines 810 and 813):
  $$S = \begin{pmatrix} \Sigma_{\text{post}}^{1/2} \Sigma_{\mathbf{U}}^{-1} & -\Sigma_{\text{post}}^{1/2} K^\top \Sigma_{\mathbf{F}}^{-1/2} \\ K & \Sigma_{\mathbf{F}}^{1/2} \end{pmatrix}, \qquad R = \begin{pmatrix} \Sigma_{\text{post}}^{1/2} & \Sigma_{\text{post}} K^\top \Sigma_{\mathbf{F}}^{-1} \\ -\Sigma_{\mathbf{F}}^{-1/2} K \Sigma_{\text{post}}^{1/2} & \Sigma_{\mathbf{F}}^{1/2} (\Sigma_{\mathbf{F}} + K \Sigma_{\mathbf{U}} K^\top)^{-1} \end{pmatrix}$$
- **Note**: Line 806 notes that $A^{1/2}$ denotes a lower or upper triangular Cholesky factor satisfying $A^{1/2}(A^{1/2})^\top = A$. Evaluating equations (7) and (8) of Theorem 3.4 from $\widecheck{F}$ and $\widehat{F}$ gives $(1,1)$ block $L_{\text{post}}^\top \Sigma_{\mathbf{U}}^{-1}$ and $(1,2)$ block $-L_{\text{post}}^\top K^\top (L_{\mathbf{F}}^\top)^{-1}$ for $S$, and $(2,2)$ block $L_{\mathbf{F}}^\top (\Sigma_{\mathbf{F}} + K \Sigma_{\mathbf{U}} K^\top)^{-1}$ for $R$. Thus $S$ coincides with line 810 when both $L_{\mathbf{F}}$ and $L_{\text{post}}$ are symmetric ($L_{\mathbf{F}}^\top = L_{\mathbf{F}}$ and $L_{\text{post}}^\top = L_{\text{post}}$), and $R$ coincides with line 813 when $L_{\mathbf{F}}$ is symmetric ($L_{\mathbf{F}}^\top = L_{\mathbf{F}}$); for non-symmetric triangular Cholesky factors $L_{\mathbf{F}}^\top \neq L_{\mathbf{F}}$ or $L_{\text{post}}^\top \neq L_{\text{post}}$, the transposes are needed so that $S R = I$.
- **Formalization & Counterexample**: `gaussianSimMatrix` and `gaussianRevMatrix` in `Papers/arxiv_2509_03910/LinearGaussian.lean` include the transposes, prove $S R = I$ and $R S = I$ for arbitrary square-root factorizations (`gaussianSimMatrix_mul_gaussianRevMatrix`, `gaussianRevMatrix_mul_gaussianSimMatrix`), show exact agreement with line 810 when both $L_{\mathbf{F}}$ and $L_{\text{post}}$ are symmetric (`gaussianSimMatrix_eq_symmetric_sqrt`) and with line 813 when $L_{\mathbf{F}}$ is symmetric (`gaussianRevMatrix_eq_symmetric_sqrt`), and construct a $2 \times 2$ witness with non-symmetric lower-triangular Cholesky factor $L_{\mathbf{F}}$ and lower-triangular Cholesky factor $L_{\text{post}}$ where omitting the transposes violates $S R = I$ (`exists_gaussianSimMatrix_nonsymm_cholesky_counterexample`).

### 6. Condition Number of the Deterministic Limit $S_0$ (Section 4.1, Line 818)

- **Source text** (`reversible_simulator.tex`, line 818):
  > "$$S = \begin{pmatrix} 0_{n \times n} & -I_{n \times n} \\ K & 0_{n \times n} \end{pmatrix},$$ with $\kappa(S) = \|K\|_2$."
- **Note**: For $n \ge 1$ (`[NeZero n]`, needed so $\|I_n\|_2 = 1$), $S_0$ has singular values equal to the singular values of $K$ together with $n$ copies of $1$, so $\|S_0\|_2 = \max(\|K\|_2, 1)$ and $\|S_0^{-1}\|_2 = \max(\|K^{-1}\|_2, 1)$, giving $\kappa(S_0) = \max(\|K\|_2, 1) \max(\|K^{-1}\|_2, 1)$. This equals $\|K\|_2$ whenever $\|K\|_2 \ge 1$ and $\|K^{-1}\|_2 \le 1$, but differs when $\|K\|_2 < 1$ or when $K$ has singular values both above and below $1$.
- **Formalization & Counterexamples**: `l2CondNumber_deterministicLimitSimMatrix` in `Papers/arxiv_2509_03910/LinearGaussian.lean` proves the exact formula $\kappa(S_0) = \max(\|K\|_2, 1) \max(\|K^{-1}\|_2, 1)$, while `exists_deterministicLimitSimMatrix_condNumber_lt_one_counterexample` ($K = \frac{1}{2} I_1$, giving $\kappa(S_0) = 2 \neq \frac{1}{2} = \|K\|_2$) and `exists_deterministicLimitSimMatrix_condNumber_gt_one_counterexample` ($K = \mathrm{diag}(4, 1/2)$, giving $\|K\|_2 = 4$ and $\|K^{-1}\|_2 = 2$ while $\kappa(S_0) = 8 \neq 4$) exhibit both regimes.

### 7. Lower-Triangular Map Symbol in Section 4.2 (Line 823)

- **Source text** (`reversible_simulator.tex`, lines 822–825):
  > "Consider the lower triangular map $\widecheck{F}: \mathbb{R}^2 \rightarrow \mathbb{R}^2$ defined by $$\widehat{F}(x, y) = \begin{pmatrix} a x \\ \text{sign}(x) + b y \end{pmatrix}$$"
- **Note**: The displayed equation prints $\widehat{F}$ instead of $\widecheck{F}$ (whereas $\widehat{F}$ denotes the upper-triangular rearrangement introduced on line 826).
- **Formalization**: `nonlinearLowerKR` in `Papers/arxiv_2509_03910/NonlinearExample.lean` formalizes $\widecheck{F}(x, y) = (a x, \mathrm{sign}(x) + b y)$ as a `LowerTriangularEquiv`.

### 8. Symmetric Positive-Definite Restriction and Polar Factor in the Deterministic Limit of $S$ (Section 4.1, Lines 816–818)

- **Source text** (`reversible_simulator.tex`, lines 817–818):
  > "If $m=n$ and $K$ is invertible, for example, we have $S = \begin{pmatrix} 0_{n \times n} & -I_{n \times n} \\ K & 0_{n \times n} \end{pmatrix}$."
- **Note**: For arbitrary positive-definite prior $\Sigma_{\mathbf{U}} \succ 0$, invertible $K$, vanishing noise $\Sigma_{\mathbf{F}} \to 0$, and arbitrary square-root factorizations $L_{\mathbf{F}} L_{\mathbf{F}}^\top = \Sigma_{\mathbf{F}}$ and $L_{\text{post}} L_{\text{post}}^\top = \Sigma_{\text{post}}$, both $L_{\mathbf{F}} \to 0$ and $L_{\text{post}} \to 0$, while the $(1,2)$ block $M = -L_{\text{post}}^\top K^\top (L_{\mathbf{F}}^\top)^{-1}$ becomes asymptotically orthogonal ($M^\top M \to I$ and $M M^\top \to I$). Under the symmetric positive-definite square root (`CFC.sqrt`) and isotropic $\Sigma_{\mathbf{F}} = \sigma^2 I$, the $(1,2)$ block converges to the negative orthogonal polar factor $-Q = -(K^\top K)^{-1/2} K^\top$, which equals $-I$ when $K$ is symmetric positive definite (`K.PosDef`), but differs from $-I$ for general invertible $K$ (e.g., $K = -I_1$ yields $+I_1$).
- **Formalization & Counterexample**: In `Papers/arxiv_2509_03910/LinearGaussian.lean`, `tendsto_gaussianSimMatrix_vanishingNoise_orthog` proves the general vanishing-noise orthogonal limit for arbitrary $\Sigma_{\mathbf{U}} \succ 0$, invertible $K$, $\Sigma_{\mathbf{F}} \to 0$, and arbitrary square-root factors; `tendsto_gaussianSimMatrix_polarLimit` proves the `CFC.sqrt` isotropic polar-factor limit $\begin{pmatrix} 0 & -Q \\ K & 0 \end{pmatrix}$ (`orthogonal_polarFactor_of_isUnit`) for arbitrary $\Sigma_{\mathbf{U}} \succ 0$ and invertible $K$; `tendsto_gaussianSimMatrix_deterministicLimit` specializes this to `K.PosDef` (still for arbitrary $\Sigma_{\mathbf{U}} \succ 0$) to recover $S_0$; and `exists_deterministicLimitSimMatrix_nonPosDef_counterexample` ($K = -I_1$) witnesses that the literal $-I$ block fails without `K.PosDef`.

### 9. Sign-at-Zero Convention and Almost-Everywhere Equivalence in Section 4.2 (Lines 824 & 841)

- **Source text** (`reversible_simulator.tex`, lines 824 & 841): Uses $\mathrm{sign}(x)$ in $\widecheck{F}(x, y) = (a x, \mathrm{sign}(x) + b y)$ and $L(u, y) = (u, \mathrm{sign}(u) + b y)$.
- **Note**: `nonlinSign` sets `nonlinSign 0 = 1` (binary sign $\{-1, 1\}$), whereas Mathlib's `Real.sign` satisfies `Real.sign 0 = 0`. Since $\mathcal{N}(0, 1)(\{0\}) = 0$, the two agree $\mathcal{N}(0, 1)$-almost everywhere and induce the exact same target joint measure $\mu_{U,F}$ and Reversible Simulator property.
- **Formalization**: `Papers/arxiv_2509_03910/NonlinearExample.lean` provides `nonlinearLowerKR` / `nonlinearRS` (with `nonlinSign`) alongside `nonlinearLowerKRRealSign`, `nonlinearTargetMeasure_eq_map_realSign`, and `isReversibleSimulator_nonlinearRS_realSign` (with `Real.sign`).

### 10. Almost-Everywhere Conditioning in Sections 2–3

- **Note**: Disintegration kernels (`condKernel`, `posteriorKernel`) are uniquely determined almost everywhere with respect to the marginal measures $\mu_{\mathbf{U}}$ (`μ_UF.fst`) and $\mu_{\mathbf{F}}$ (`μ_UF.snd`). Accordingly, the conditional pushforward identities in `TriangularTransport.lean`, `ReversibleSimulator.lean` (`IsReversibleSimulator`), and `VariationalLoss.lean` are stated with `∀ᵐ u ∂μ_UF.fst` and `∀ᵐ f ∂μ_UF.snd`.

## Source & Attribution

- **Title**: *An invertible generative model for forward and inverse problems*
- **Author(s)**: Christoph Brune, Marcello Carioni, Tristan van Leeuwen, Lasse Veenstra
- **Copyright**: Copyright © 2026 Christoph Brune, Marcello Carioni, Tristan van Leeuwen, Lasse Veenstra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03910 (`arXiv:2509.03910v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and analytical examples in `arXiv:2509.03910v2` (`reversible_simulator.tex`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Section 2 (`TriangularTransport.lean`)**: Disintegration kernels (`posteriorKernel`, `pushforwardKernel`), invertible lower- and upper-triangular measurable equivalences (`LowerTriangularEquiv`, `UpperTriangularEquiv`), and conditional likelihood/posterior pushforward theorems (`likelihood_pushforward_condKernel`, `posterior_pushforward_condKernel`).
- **Sections 3.1–3.2 (`ReversibleSimulator.lean`)**: Definition of a Reversible Simulator (`IsReversibleSimulator`), necessary-condition implications (`posterior_of_likelihood_and_forward`, `likelihood_of_posterior_and_forward`), correlated bivariate Gaussian counterexample showing `iii)` and `iv)` alone do not imply `i)` or `ii)` (`exists_forward_reverse_not_reversibleSimulator`), explicit existence construction and decomposition $S = U \circ L$ (`reversibleSimulatorOfTriangular`, `isReversibleSimulator_of_triangular`, `reversibleSimulatorOfTriangular_eq_trans`), and non-uniqueness under fiberwise reference-measure-preserving equivalences (`IsReversibleSimulator.conj_measurePreserving`).
- **Section 3.3 (`VariationalLoss.lean`)**: Variational training objectives $\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3, \mathcal{J}_4$, exact zero-loss characterizations (`lossJ1_eq_zero_iff`–`isReversibleSimulator_iff_losses_eq_zero`, instantiated concretely for $p$-Wasserstein distance in `wassersteinLoss_variational_iff`), and quantitative bi-Lipschitz $p$-Wasserstein stability bounds (`wassersteinLossJ4_le_of_lossJ3_le`, `wassersteinLossJ3_le_of_lossJ4_le`, `wassersteinLossJ2_le_of_add_le`, `wassersteinLossJ1_le_of_add_le`, `wassersteinLoss_approx_bounds`).
- **Section 4.1 (`LinearGaussian.lean`)**: Linear-Gaussian Bayesian inverse problem, Woodbury posterior identities, lower- and upper-triangular Gaussian transport maps, closed-form linear reversible simulator $S$ and $R = S^{-1}$, general vanishing-noise orthogonal limit $\Sigma_F \to 0^+$, isotropic polar-factor and SPD deterministic limits for arbitrary $\Sigma_U \succ 0$, exact $L^2$ operator norm and condition number of the deterministic limit, and concrete counterexamples for minor formula discrepancies in Section 4.1.
- **Section 4.2 (`NonlinearExample.lean`)**: Two-dimensional sign-modulated bimodal Knothe–Rosenblatt transport maps $\widecheck{F}$ and $\widehat{F}$, second marginal CDF $C_F$, logistic posterior weight $\psi$, reversible simulator factorization $S = U \circ L$ (under both `nonlinSign` and `Real.sign`), and concrete non-vacuity witness at $a = 1, b = 1/3$.
- **Section 4.3 (Empirical experiments)**: Section 4.3 reports numerical neural-network (GLOW architecture) image-inpainting experiments on MNIST and handwritten letters without mathematical theorem statements and is outside the scope of formalization.

## Module Structure

All declarations live in `namespace Papers.arxiv_2509_03910` across the five leaf modules below (no umbrella module).

| File | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_03910/TriangularTransport.lean` | Section 2 | `posteriorKernel`, `LowerTriangularEquiv`, `UpperTriangularEquiv`, `likelihood_pushforward_condKernel`, `posterior_pushforward_condKernel` |
| `Papers/arxiv_2509_03910/ReversibleSimulator.lean` | Sections 3.1–3.2 | `IsReversibleSimulator`, `posterior_of_likelihood_and_forward`, `likelihood_of_posterior_and_forward`, `exists_forward_reverse_not_reversibleSimulator`, `reversibleSimulatorOfTriangular`, `isReversibleSimulator_of_triangular`, `reversibleSimulatorOfTriangular_eq_trans`, `IsReversibleSimulator.conj_measurePreserving` |
| `Papers/arxiv_2509_03910/VariationalLoss.lean` | Section 3.3 (Lemma 3.7, Corollary 3.8, Eqs. (13)–(16)) | `lossJ1`–`lossJ4`, `isReversibleSimulator_iff_losses_eq_zero`, `wassersteinLoss_variational_iff`, `wassersteinLossJ4_le_of_lossJ3_le`, `wassersteinLossJ3_le_of_lossJ4_le`, `wassersteinLossJ2_le_of_add_le`, `wassersteinLossJ1_le_of_add_le`, `wassersteinLoss_approx_bounds` |
| `Papers/arxiv_2509_03910/LinearGaussian.lean` | Section 4.1 (Eq. (18)) | `jointCovMatrix`, `postCovMatrix_eq_woodbury`, `lowerTriangularGaussianEquiv`, `upperTriangularGaussianEquiv`, `gaussianSimMatrix`, `gaussianRevMatrix`, `isReversibleSimulator_gaussianSimEquiv`, `tendsto_gaussianSimMatrix_vanishingNoise_orthog`, `tendsto_gaussianSimMatrix_polarLimit`, `tendsto_gaussianSimMatrix_deterministicLimit`, `l2CondNumber_deterministicLimitSimMatrix` |
| `Papers/arxiv_2509_03910/NonlinearExample.lean` | Section 4.2 | `nonlinearLowerKR`, `nonlinearTargetMeasure`, `logisticWeight`, `nonlinearMarginalCDF`, `cdf_nonlinearTargetMeasure_snd`, `nonlinearUpperKR`, `map_nonlinearUpperKR`, `nonlinearRS`, `nonlinearRS_eq_trans`, `isReversibleSimulator_nonlinearRS`, `nonlinearLowerKRRealSign`, `isReversibleSimulator_nonlinearRS_realSign`, `exists_nonlinearRS_benchmark_witness` |
