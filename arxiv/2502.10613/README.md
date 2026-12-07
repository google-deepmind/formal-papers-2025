# Function Recovery and Optimal Sampling in the Presence of Nonuniform Evaluation Costs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`, Ben Adcock, *Function recovery and optimal sampling in the presence of nonuniform evaluation costs*).

### 1. Inline Subdomain Discrete Stability Inequality (`α ≤ α₀`)

- **Source location**: Section 3.1, inline display after `\eqref{32C-today}` (line 409).
- **Note**: The proof introduces the full-domain discrete stability constant
  $$\alpha_0 = \inf \left\{ \sqrt{\frac{1}{m} \sum_{i=1}^m w(x_i) |p(x_i)|^2} : p \in \mathcal{P},\ \|p\|_{L^2_\varrho(D)} = 1 \right\}$$
  and the subdomain discrete stability constant
  $$\alpha = \inf \left\{ \sqrt{\frac{1}{m} \sum_{i=1}^m w(x_i) |p(x_i)|^2 \mathbb{I}_\Omega(x_i)} : p \in \mathcal{P},\ \|p\|_{L^2_\varrho(\Omega)} = 1 \right\},$$
  and writes $\alpha \leq \alpha_0$. Passing from $D$ to a proper subdomain $\Omega \subseteq D$ decreases both the numerator (via $\mathbb{I}_\Omega$) and the denominator $\|p\|_{L^2_\varrho(\Omega)} \leq \|p\|_{L^2_\varrho(D)}$, so neither $\alpha \leq \alpha_0$ nor $\alpha_0 \leq \alpha$ holds in general. (The inequality $\alpha \leq \alpha_0$ is not used anywhere in the subsequent proof of Lemma 1.)
- **Counterexample & Lean formalization**: Take $D = (-1, 1)$ with uniform probability measure $\varrho$, $\Omega = (-1/2, 1/2)$, $\mathcal{P} = \mathbb{P}_0$ ($n = 1$), $w \equiv 1$, $m = 1$, and $x_1 = 0$. Then $\|1\|_{L^2_\varrho(D)} = 1$ gives $\alpha_0 = 1$, whereas $\|\sqrt{2}\|_{L^2_\varrho(\Omega)} = 1$ gives $\alpha = \sqrt{2} > 1 = \alpha_0$. Formalized in `Papers.arxiv_2502_10613.counterexample_subdomainDiscreteStabilityConst_gt` (`Papers/arxiv_2502_10613/ErrataCounterexamples.lean`).

### 2. Omitted $(1 - \sigma)^{-1/2}$ Normalization Factor in Lemma 2

- **Source location**: Section 4.1, Lemma 2 (`\label{lem:Remez}`, lines 566–595).
- **Note**: The proof defines the orthonormal basis $\Phi_i(x) = (1 - \sigma)^{-1/2} \phi_i(x / (1 - \sigma))$ of $L^2_\varrho(\Omega)$ on $\Omega = (-(1 - \sigma), 1 - \sigma)$ (line 581), but omits the prefactor $(1 - \sigma)^{-1/2}$ when computing $\|\Phi_i\|_{L^\infty_\varrho(D)}$ on line 589, stating the Remez constant bound as
  $$\mathcal{R}(\mathcal{P}, L^2_\varrho(\Omega), L^2_\varrho(D)) \leq \mathcal{R}(\mathcal{P}, L^\infty_\varrho(\Omega), L^2_\varrho(D)) \leq n (\rho_\sigma)^{n-1}$$
  rather than $(1 - \sigma)^{-1/2} n (\rho_\sigma)^{n-1}$.
- **Counterexample and formalization**: At $n = 1$ ($\mathcal{P} = \mathbb{P}_0$) for any $0 < \sigma < 1$, the constant function $p(x) = (1 - \sigma)^{-1/2}$ has $\|p\|_{L^2_\varrho(\Omega)} = 1$ and $\|p\|_{L^2_\varrho(D)} = \|p\|_{L^\infty_\varrho(D)} = (1 - \sigma)^{-1/2} > 1 = 1 \cdot (\rho_\sigma)^0$ (`Papers.arxiv_2502_10613.counterexample_remezConst_gt_rpow_sub_one`). Including the $(1 - \sigma)^{-1/2}$ prefactor yields the sharp bound $\mathcal{R} \leq (1 - \sigma)^{-1/2} n (\rho_\sigma)^{n-1}$ (`remezConst_polyApproxSpace_le`), and since $(1 - \sigma)^{-1/2} \leq \rho_\sigma$ (`inv_sqrt_one_sub_le_rhoSigma`), we also obtain $\mathcal{R} \leq n (\rho_\sigma)^n$ (`remezConst_polyApproxSpace_le_rpow_n`), from which Corollary 1 follows intact.

### 3. Critical Exponent $\alpha = 1/2$ Logarithmic Factor in Theorem 4

- **Source location**: Section 4.3, Theorem 4 (`\label{thm:second-approach}`, lines 715–725) and its proof (lines 763–767).
- **Note**: In the proof of Theorem 4, the integral $\int_\sigma^1 y^{-\alpha - 1/2}\,\mathrm{d}y$ (line 763) is evaluated via the antiderivative $\frac{1}{1/2 - \alpha}(1 - \sigma^{1/2 - \alpha})$ (line 765), which divides by zero at $\alpha = 1/2$, and the theorem statement writes $C_{\mathsf{exp}} \lesssim_\alpha n^{\max\{1, 2\alpha\}} \log(3n/\varepsilon)$ for all $\alpha \geq 0$. At $\alpha = 1/2$, $\int_\sigma^1 y^{-1}\,\mathrm{d}y = \log(1/\sigma) \asymp \log n$, so the expected evaluation cost scales as $n (\log n) \log(3n/\varepsilon)$ rather than $O(n \log(3n/\varepsilon))$. For all $\alpha \neq 1/2$, Theorem 4 holds as stated.
- **Counterexample and formalization**: Taking $c(x) = (1 - x^2)^{-1/2}$ on $(-1, 1)$ (which satisfies $0 \leq c(x) \leq 1 \cdot (1 - x^2)^{-1/2}$), for every constant $C > 0$ there exist $n \geq 1$ and $0 < \varepsilon < 1$ such that the expected cost under the subdomain Chebyshev sampling measure `\eqref{mu-sigma-adjust}` strictly exceeds $C n \log(3n/\varepsilon)$ (`Papers.arxiv_2502_10613.counterexample_secondApproach_half_log_factor`). Theorem 4 is formalized with the sharp piecewise rate `C₀ n log(3n/ε)` for `0 ≤ α < 1/2`, `C_{1/2} n (1 + log n) log(3n/ε)` for `α = 1/2`, and `C_{hi} n^{2α} log(3n/ε)` for `α > 1/2` in `Papers.arxiv_2502_10613.second_approach_recovery_and_cost` (`Papers/arxiv_2502_10613/SecondApproach.lean`).

## Source & Attribution

- **Title**: *Function recovery and optimal sampling in the presence of nonuniform evaluation costs*
- **Author(s)**: Ben Adcock
- **Copyright**: Copyright © 2025 Ben Adcock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10613 (`arXiv:2502.10613v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Ben Adcock, *Function recovery and optimal sampling in the presence of nonuniform evaluation costs* (`arXiv:2502.10613`, `CostFunctionsMCQMC2024-rev-v4-clean.tex`). Every mathematical definition, construction, lemma, theorem, corollary, and analytical remark in the paper (Sections 1.2, 2.1–2.3, 3.1–3.3, and 4.1–4.3) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4.4 presents empirical Monte Carlo illustrations (`fig1`, `fig2`) and Remark 2 provides a brief literature comparison with Xu–Narayan–Zhou.

Three minor statement discrepancies in the source preprint—an omitted `(1 - σ)^(-1/2)` factor in Lemma 2, a missing `log n` factor at the critical exponent `α = 1/2` in Theorem 4, and an inline subdomain stability inequality `α ≤ α₀` in Section 3.1—are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2502_10613.lean` | Public root module re-exporting all nine submodules |
| `Papers/arxiv_2502_10613/Setup.lean` | Sampling measure `dμ = v dϱ`, weight `w = 1/v`, expected cost `C_exp`, `ApproxSpace`, `bestApprox`, `IsWlsMinimizer`, `christoffelFun`, `weightedChristoffelConst`, and Christoffel sampling optimality |
| `Papers/arxiv_2502_10613/SubdomainStability.lean` | Subdomain `L²_ϱ(Ω)` / `L^∞_ϱ(Ω)` norms, subdomain Christoffel function, discrete stability constants `α₀` and `α`, and complex Hermitian Matrix Chernoff lower-tail inequality |
| `Papers/arxiv_2502_10613/SubdomainRecovery.lean` | Three-event probability bound `E₁ ∩ E₂ ∩ E₃`, Lemma 1 (`accuracy_subdomain`), and Theorem 1 (`accuracy_fullDomain_of_pos`) |
| `Papers/arxiv_2502_10613/FullDomainRecovery.lean` | Remez extrapolation constant `remezConst`, Theorem 2 (`accuracy_fullDomain`), and general sampling recipe (`general_recipe_recovery_and_cost`) |
| `Papers/arxiv_2502_10613/LegendrePolynomials.lean` | Polynomial space `𝒫 = ℙ_{n-1}` on `(-1, 1)` (`polyApproxSpace`), orthonormal Legendre basis, endpoint/envelope bounds, Christoffel upper bounds, Chebyshev (arcsine) measure, and Bernstein's exterior polynomial growth lemma |
| `Papers/arxiv_2502_10613/RemezExtrapolation.lean` | Joukowski parameter `rhoSigma`, rescaled Legendre basis on `(-(1 - σ), 1 - σ)`, sharp Lemma 2 (`remezConst_polyApproxSpace_le`), and Corollary 1 (`main_example_recovery_and_cost`) |
| `Papers/arxiv_2502_10613/FirstApproach.lean` | Almost-sure uniqueness of polynomial WLS minimizers, subdomain Christoffel scaling, Jacobi-type sampling measure, and Theorem 3 (`first_approach_recovery_and_cost`) |
| `Papers/arxiv_2502_10613/SecondApproach.lean` | Cost-agnostic subdomain Chebyshev sampling measure, `κ_w ≤ 2 n`, sharp Theorem 4 (`second_approach_recovery_and_cost`), and Remark 1 (`rhoSigma_rpow_n_ge_exp_of_subquadratic_decay`) |
| `Papers/arxiv_2502_10613/ErrataCounterexamples.lean` | Compiling counterexamples on canonical polynomial spaces for all three formalization notes |

## Source-to-Lean Correspondence

| Paper Result | Source Location (`CostFunctionsMCQMC2024-rev-v4-clean.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| Weighted least-squares setup & Christoffel function | Section 1.2, Section 2 (`\eqref{Kappa-def}`–`\eqref{orth-proj}`) | `samplingMeasure`, `weightFn`, `expectedCost`, `ApproxSpace`, `IsWlsMinimizer`, `christoffelFun`, `christoffelFun_eq_sum_onb`, `weightedChristoffelConst` |
| Theorem 1 (Sample complexity & recovery on `D`) | Section 2.1 | `accuracy_fullDomain_of_pos` |
| Christoffel sampling optimality | Section 2.2 (`\label{ss:CS}`, `\eqref{mu-opt}`) | `integral_christoffelFun`, `christoffelSampling_weightedChristoffelConst` |
| Main example: Legendre & Chebyshev bounds | Section 2.3 (`\label{ss:main-examp}`, `\eqref{leg-poly-max}`–`\eqref{arcsine-meas}`) | `polyApproxSpace`, `orthonormalLegendreBasis`, `abs_orthonormalLegendreFun_le_one_eval`, `abs_orthonormalLegendreFun_le_envelope`, `christoffelFun_polyApproxSpace_le_min`, `chebyshevArcsineMeasure` |
| Lemma 1 (Subdomain recovery in `Ω`) | Section 3.1 | `prob_recoveryGoodEvent`, `accuracy_subdomain` |
| Remez constant & Theorem 2 (Full-domain recovery) | Section 3.2 (`\eqref{Remez-const}`) | `remezConst`, `norm_le_remezConst_mul_subdomainL2Norm`, `accuracy_fullDomain` |
| General sampling recipe | Section 3.3 | `general_recipe_expectedCost_le`, `general_recipe_recovery_and_cost` |
| Lemma 2 (Remez constant estimate on `(-(1-σ), 1-σ)`) | Section 4.1 (`\label{lem:Remez}`, `\eqref{rho-sigma-def}`) | `rhoSigma`, `half_rhoSigma_add_inv`, `remezConst_polyApproxSpace_le`, `remezConst_polyApproxSpace_le_rpow_n` |
| Corollary 1 (Main example recovery & cost) | Section 4.1 | `sigma_le_half_of_le_rpow_sub_sq`, `main_example_recovery_and_cost` |
| Theorem 3 (First approach: known algebraic cost growth) | Section 4.2 | `firstApproachExponent`, `firstApproachDensity`, `first_approach_recovery_and_cost` |
| Theorem 4 (Second approach: cost-agnostic Chebyshev sampling) | Section 4.3 | `secondApproachDensity`, `subdomainWeightedChristoffelConst_secondApproach_le`, `second_approach_recovery_and_cost` |
| Remark 1 (Exponential Remez blowup for subquadratic `σ`) | Section 4.3 (lines 778–784) | `rhoSigma_ge_exp_half_sqrt`, `rhoSigma_rpow_n_ge_exp_of_subquadratic_decay` |
