# A Unifying Integral Representation of the Gamma Function and Its Reciprocal

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Reinhard Hansen and Chen Tong, *A Unifying Integral Representation of
the Gamma Function and Its Reciprocal* (`RecipGamma.tex`,
`arXiv:2506.12112`).

## Formalization Notes

The notes below record statement discrepancies and intermediate display slips identified when
formalizing Peter Reinhard Hansen and Chen Tong, *A Unifying Integral Representation of the Gamma
Function and Its Reciprocal* (`RecipGamma.tex`, `arXiv:2506.12112`)
in Lean 4. Every discrepancy below appears in the compiled TeX before `\end{document}`, and each
is paired in [`Errata.lean`](Papers/arxiv_2506_12112/Errata.lean) and [`ErrataPolar.lean`](Papers/arxiv_2506_12112/ErrataPolar.lean) with a
formal counterexample satisfying all standing assumptions of the preprint ($\sigma > 0$, $T > 0$,
and $\mathrm{Re}(y) > 0$ or $\mathrm{Re}(y) \le 0$ as applicable), alongside the sharp repaired
statements in [`MainResults.lean`](Papers/arxiv_2506_12112/MainResults.lean), [`GaussianMoments.lean`](Papers/arxiv_2506_12112/GaussianMoments.lean),
[`Contour.lean`](Papers/arxiv_2506_12112/Contour.lean), and [`Errata.lean`](Papers/arxiv_2506_12112/Errata.lean).

---

### 1. Pointwise reflection identities at the poles of $\Gamma$

- **Source locations**: `RecipGamma.tex`, Abstract (lines 88–89), Theorem 1 equation
  `\label{eq:gamma2II(1-z)}` (line 142), and the restated $\tilde{G}(y)$ display in Section 2
  (lines 197–200).
- **Note**: While $1/\Gamma(z) = \pi^{-1} G(z)$ holds
  pointwise for all $z \in \mathbb{C}$, the preprint also writes
  $\Gamma(z)\sin(\pi z) = G(1 - z)$ for all $z \in \mathbb{C}$ and
  $\tilde{G}(y) = \cos(\tfrac{\pi}{2}y)\,\Gamma(\tfrac{1-y}{2})$ for all $y \in \mathbb{C}$. At
  each non-positive integer $z = -m$ ($m \in \mathbb{N}$, including $z = 0$), $\Gamma(z)$ has a
  simple pole and $\sin(\pi z) = 0$, whereas $G_\sigma(1 - (-m)) = \pi / m! \ne 0$.
  Correspondingly, under $y = 2z - 1$, at each odd positive integer $y = 2k + 1$
  ($k \in \mathbb{N}$), $(1 - y)/2 = -k$ is a simple pole of $\Gamma$ and
  $\cos(\tfrac{\pi}{2}y) = 0$, whereas $\tilde{G}_\sigma(2k + 1) = \pi / k! \ne 0$. (In Lean's
  totalized complex Gamma convention, $\Gamma(-m) = 0$, so the pointwise product equals $0 \ne
  \pi / m!$.)
- **Counterexamples**: [`erratum_gamma_mul_sin_at_neg_nat`](Papers/arxiv_2506_12112/Errata.lean),
  [`erratum_gamma_mul_sin_at_zero`](Papers/arxiv_2506_12112/Errata.lean), and
  [`erratum_Gtilde_cos_gamma_at_odd_pos`](Papers/arxiv_2506_12112/Errata.lean) prove that for every $\sigma > 0$, $\Gamma$
  fails to be continuous at the pole while the integral side equals $\pi / m!$ (or $\pi / k!$)
  $\ne 0$ and disagrees with the pointwise product.
- **Amended statements**: [`gamma_mul_sin_eq_G_one_sub`](Papers/arxiv_2506_12112/MainResults.lean) and
  [`Gtilde_eq_cos_mul_Gamma`](Papers/arxiv_2506_12112/MainResults.lean) establish pointwise equality on the pole-free
  domains $z \notin \{0, -1, -2, \ldots\}$ and $y \notin \{1, 3, 5, \ldots\}$, while
  [`tendsto_gamma_mul_sin_eq_G_one_sub`](Papers/arxiv_2506_12112/MainResults.lean) and
  [`tendsto_Gtilde_eq_cos_mul_Gamma`](Papers/arxiv_2506_12112/MainResults.lean) establish the continuous
  removable-singularity limit across all of $\mathbb{C}$.

---

### 2. Unrescaled exponent in the Gaussian-moment scaling step

- **Source location**: `RecipGamma.tex`, Section 2 (line 183).
- **Display discrepancy**: For $\mathrm{Re}(y) > 0$, line 183 writes
  $$\mathbb{E}|X|^{y-1} = \frac{\Gamma(y)}{\pi} \int_{-\infty}^{+\infty}
  \frac{e^{w^2/2}}{w^y}\,\mathrm{d}t = \frac{\Gamma(y)}{\pi} 2^{\frac{1-y}{2}}
  \int_{-\infty}^{+\infty} \frac{e^{w^2/2}}{w^y}\,\mathrm{d}t,$$
  retaining $e^{w^2/2}$ on the right-hand side instead of $e^{w^2}$ after rescaling $t$ and
  $\sigma$ by $\sqrt{2}$. Since $\mathbb{E}|X|^{y-1} \ne 0$ at $y = 2$ while
  $2^{(1 - 2)/2} = 2^{-1/2} \ne 1$, the two sides of the displayed equality differ.
- **Counterexample**: [`erratum_gaussian_moment_half_exponent`](Papers/arxiv_2506_12112/Errata.lean) proves the strict
  inequality for every $\sigma > 0$ at $y = 2$ (satisfying $\mathrm{Re}(y) > 0$).
- **Formalized statement**: [`integral_Gtilde_half_eq`](Papers/arxiv_2506_12112/GaussianMoments.lean) proves the exact
  scaling identity relating the $e^{w^2/2}$ contour integral to $2^{(1-y)/2}\tilde{G}_\sigma(y)$
  (whose integrand carries $e^{w^2}$).

---

### 3. Omitted factor of $2$ in the polar expansion of $I_{BC}(y)$

- **Source location**: `RecipGamma.tex`, Section 2, arc display for $|I_{BC}(y)|$ (line 311).
- **Display discrepancy**: Writing $w = R e^{i\theta}$, we have
  $w^2 = R^2 \cos(2\theta) + i R^2 \sin(2\theta) = R^2 \cos(2\theta) + i(2 R^2 \cos\theta
  \sin\theta)$, whereas line 311 omits the factor of $2$ and writes $i(R^2 \cos\theta \sin\theta)$
  in the exponent of the modulus equality $|I_{BC}(y)| = |\int_\Theta^{\pi/2} \cdots\,\mathrm{d}\theta|$.
- **Counterexamples**: [`erratum_pieceBC_polar_missing_two`](Papers/arxiv_2506_12112/Errata.lean) shows that the un-normed
  integrals already differ at $\sigma = T = 1/10$ and $y = 0$, and
  [`erratum_pieceBC_polar_missing_two_norm`](Papers/arxiv_2506_12112/ErrataPolar.lean) shows that the moduli differ as
  well at $\sigma = 3$, $T = 1/20$, and $y = -1$ (satisfying $\sigma > 0$, $T > 0$, and
  $\mathrm{Re}(y) \le 0$).
- **Formalized statement**: [`pieceBC_eq_polar_integral`](Papers/arxiv_2506_12112/Errata.lean) gives the exact polar
  parameterization of `pieceBC` for all $\sigma, T > 0$ and $y \in \mathbb{C}$ with imaginary
  exponent $2 R^2 \cos\theta \sin\theta$.

---

### 4. Omitted factor $e^{\theta\,\mathrm{Im}(y)}$ in the upper bound for $|I_{BC}(y)|$

- **Source location**: `RecipGamma.tex`, Section 2, second line of the $|I_{BC}(y)|$ estimate
  (line 312, propagating to line 313).
- **Display discrepancy**: Line 312 writes
  $$\left|\int_\Theta^{\pi/2} R^{-y} e^{-i\theta y} e^{w^2} i R e^{i\theta}\,\mathrm{d}\theta\right|
  \le \left|R^{1-y}\right| \left|\int_\Theta^{\pi/2} e^{R^2 \cos(2\theta)}\,\mathrm{d}\theta\right|,$$
  effectively bounding $|e^{-i\theta y}| = e^{\theta\,\mathrm{Im}(y)}$ by $1$. While this holds when
  $\mathrm{Im}(y) \le 0$ on $\theta \in [0, \pi/2]$ (in particular for real $y$), for general complex
  $y$ with $\mathrm{Im}(y) > 0$ the modulus grows up to $e^{\frac{\pi}{2}|\mathrm{Im}(y)|}$
  (and symmetrically on the arc $EA$, where $\theta \in [-\pi/2, -\Theta]$ and $\mathrm{Im}(y) < 0$
  makes $e^{\theta\,\mathrm{Im}(y)} > 1$). Because $R^{1 - \mathrm{Re}(y)} e^{R^2 \cos(2\Theta)}
  (\pi/2 - \Theta) \to 0$ still holds when weighted by the $T$-independent constant
  $e^{\frac{\pi}{2}|\mathrm{Im}(y)|}$, the final limit $I_{BC}(y), I_{EA}(y) \to 0$ as
  $T \to \infty$ remains valid.
- **Counterexample**: [`erratum_arc_estimate_BC`](Papers/arxiv_2506_12112/Errata.lean) proves the strict reverse inequality
  $|R^{1-y}| |\int_\Theta^{\pi/2} e^{R^2 \cos(2\theta)}\,\mathrm{d}\theta| < \|I_{BC}(y)\|$ at
  $\sigma = T = 1/10$ and $y = 4i$ (satisfying $\sigma > 0$, $T > 0$, and $\mathrm{Re}(y) \le 0$).
- **Amended statements**: [`norm_pieceBC_le`](Papers/arxiv_2506_12112/Contour.lean) and
  [`norm_pieceEA_le`](Papers/arxiv_2506_12112/Contour.lean) include the sharp factor $e^{|\mathrm{Im}(y)|\,\pi / 2}$, and
  [`tendsto_pieceBC_zero`](Papers/arxiv_2506_12112/Contour.lean) and [`tendsto_pieceEA_zero`](Papers/arxiv_2506_12112/Contour.lean) deduce
  vanishing as $T \to \infty$.

---

### 5. Upper integration limit in $I_{CD}(y)$ and extra $1/2$ factor in $I_{DE}(y)$

- **Source location**: `RecipGamma.tex`, Section 2, evaluations of $I_{CD}(y)$ (lines 324–325) and
  $I_{DE}(y)$ (line 333).
- **Display discrepancies**:
  1. In $I_{CD}(y)$ (lines 324–325), after substituting $v = r^2$ and $\mathrm{d}v = 2r\,\mathrm{d}r$,
     the upper limit of integration is still written as $R$ instead of $R^2 = \sigma^2 + T^2$.
  2. In $I_{DE}(y)$ (line 333), the intermediate display writes
     $-i e^{\frac{i\pi}{2}y} \int_0^R \frac{e^{-r^2}}{r^y}\tfrac{1}{2}\,\mathrm{d}r$, placing a
     factor of $\tfrac{1}{2}$ inside the un-substituted $r$-integral over $[0, R]$ prior to the
     change of variables $v = r^2$ on $[0, R^2]$. (Both limits as $R \to \infty$ remain unaffected.)
- **Counterexamples**: [`erratum_pieceCD_upper_limit`](Papers/arxiv_2506_12112/Errata.lean) and
  [`erratum_pieceDE_half_factor`](Papers/arxiv_2506_12112/Errata.lean) verify at $\sigma = T = 1$ and $y = 0$ that `pieceCD`
  differs from the $v$-integral stopping at $R = \sqrt{2}$ and `pieceDE` differs from the
  un-substituted $r$-integral carrying the extra factor $1/2$.
- **Amended statements**: [`pieceCD_eq`](Papers/arxiv_2506_12112/Contour.lean) and [`pieceDE_eq`](Papers/arxiv_2506_12112/Contour.lean) express
  both integrals over $[0, \sigma^2 + T^2]$ under $v = r^2$, yielding the exact Gamma limits in
  [`tendsto_pieceCD`](Papers/arxiv_2506_12112/Contour.lean) and [`tendsto_pieceDE`](Papers/arxiv_2506_12112/Contour.lean).

## Source & Attribution

- **Title**: *A Unifying Integral Representation of the Gamma Function and Its Reciprocal*
- **Author(s)**: Peter Reinhard Hansen, Chen Tong
- **Copyright**: Copyright © 2026 Peter Reinhard Hansen, Chen Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12112 (`arXiv:2506.12112v2`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: All formal mathematical definitions, main theorems, proofs, and corollaries of the
  Abstract, Section 2 (both the right half-plane $\mathrm{Re}(z) > 1/2$ via Gaussian absolute
  moments and the left half-plane $\mathrm{Re}(z) \le 1/2$ via the closed five-piece contour in
  Figure 1), and Section 2.1 (digamma function and Euler–Mascheroni constant) are formalized
  unconditionally inside `namespace Papers.arxiv_2506_12112`. Historical background results
  cited in Section 1 (Laplace's 1785 integral in `\label{eq:Laplace}` and the Gradshteyn–Ryzhik
  commentary) are introductory motivation not formalized as paper theorems.
- **Source discrepancies**: Pointwise identities involving $\Gamma(z)\sin(\pi z)$ and
  $\cos(\frac{\pi}{2} y)\,\Gamma(\frac{1 - y}{2})$ at the poles of $\Gamma$, as well as minor
  slips in four intermediate proof displays, are documented in `## Formalization Notes` with
  formal Lean counterexamples in `Errata.lean` and `ErrataPolar.lean` and sharp/continuous-limit
  formulations in `MainResults.lean` and `Contour.lean`.

## Module Overview & Section Mapping

| Source Section / Label | Modules | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Definitions $G_\sigma$, $\tilde{G}_\sigma$, $G'_\sigma$, integrability, $\sigma$-invariance, holomorphy | [`Basic.lean`](Papers/arxiv_2506_12112/Basic.lean) | `G`, `Gtilde`, `GDeriv`, `integrable_G_integrand`, `integrable_Gtilde_integrand`, `integrable_GDeriv_integrand`, `G_sigma_indep`, `Gtilde_sigma_indep`, `hasDerivAt_G`, `differentiable_G`, `differentiable_Gtilde` |
| Section 2 ($\mathrm{Re}(z) > 1/2$): Gaussian moments proof | [`GaussianMoments.lean`](Papers/arxiv_2506_12112/GaussianMoments.lean) | `integrable_abs_cpow_gaussianReal`, `stdGaussian_abs_moment_eq_gamma`, `stdGaussian_abs_moment_eq_contour`, `integral_Gtilde_half_eq`, `Gtilde_eq_pi_div_Gamma_of_re_pos`, `inv_Gamma_eq_G_div_pi_of_half_lt_re` |
| Section 2 ($\mathrm{Re}(z) \le 1/2$): Contour proof | [`Contour.lean`](Papers/arxiv_2506_12112/Contour.lean) | `pieceAB`–`pieceEA`, `contour_sum_eq_zero`, `norm_pieceBC_le`, `norm_pieceEA_le`, `tendsto_pieceBC_zero`, `tendsto_pieceEA_zero`, `pieceCD_eq`, `pieceDE_eq`, `tendsto_pieceCD`, `tendsto_pieceDE`, `Gtilde_eq_cos_mul_Gamma_of_re_nonpos`, `inv_Gamma_eq_G_div_pi_of_re_le_half` |
| Abstract & Section 2 (`\label{Theorem:NewRecipGammaIntegralExp}`, reflection, duplication, decay) | [`MainResults.lean`](Papers/arxiv_2506_12112/MainResults.lean) | `inv_Gamma_eq_G_div_pi`, `G_eq_pi_mul_inv_Gamma`, `G_eq_pi_div_Gamma`, `G_eq_zero_iff`, `Gtilde_eq_pi_div_Gamma`, `gamma_mul_sin_eq_G_one_sub`, `tendsto_gamma_mul_sin_eq_G_one_sub`, `G_reflection`, `Gtilde_eq_cos_mul_Gamma`, `tendsto_Gtilde_eq_cos_mul_Gamma`, `Gtilde_duplication`, `tendsto_cpow_mul_exp_half_sq_zero`, `tendsto_G_integrand_zero` |
| Section 2.1: Digamma function and Euler–Mascheroni constant | [`Digamma.lean`](Papers/arxiv_2506_12112/Digamma.lean) | `digamma_eq_neg_GDeriv_div_G`, `digamma_eq_integral_div_integral`, `eulerMascheroniConstant_eq_GDeriv_one_div_pi`, `real_eulerMascheroniConstant_eq_re_GDeriv_one_div_pi`, `eulerMascheroniConstant_eq_integral_div`, `eulerMascheroniConstant_eq_integral_exp_sub_half_log_sq` |
| Source discrepancy counterexamples | [`Errata.lean`](Papers/arxiv_2506_12112/Errata.lean), [`ErrataPolar.lean`](Papers/arxiv_2506_12112/ErrataPolar.lean) | `erratum_gamma_mul_sin_at_neg_nat`, `erratum_gamma_mul_sin_at_zero`, `erratum_Gtilde_cos_gamma_at_odd_pos`, `erratum_gaussian_moment_half_exponent`, `pieceBC_eq_polar_integral`, `erratum_pieceBC_polar_missing_two`, `erratum_pieceBC_polar_missing_two_norm`, `erratum_arc_estimate_BC`, `erratum_pieceCD_upper_limit`, `erratum_pieceDE_half_factor` |
| Umbrella export | [`../arxiv-2506.12112.lean`](Papers/arxiv_2506_12112/) | Re-exports all seven submodules above |
