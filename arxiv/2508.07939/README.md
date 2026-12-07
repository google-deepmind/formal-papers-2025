# Generalized Gaussian Integrals and Gaussian-Like Integrals of Type I and II (`arXiv:2508.07939`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *An Analysis of the Generalized Gaussian Integrals and Gaussian Like Integrals of Type I and II* (`arXiv:2508.07939v1`, submitted 2025-08-11; `main.tex`) by Prakash Pant, Hem Lal Dhungana, and Sudip Rokaya.

## Source & Attribution

- **Title**: *An Analysis of the Generalized Gaussian Integrals and Gaussian Like Integrals of Type I and II*
- **Author(s)**: Prakash Pant, Hem Lal Dhungana, Sudip Rokaya
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2508.07939 (`arXiv:2508.07939v1`); DOI: https://doi.org/10.3126/jnms.v7i2.73105; Journal of Nepal Mathematical Society, Vol. 7, Issue 2 (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in Sections 2–5 of the source preprint—together with reusable complex and real error function infrastructure in `PaperLib.Analysis.SpecialFunctions.ComplexErfc` and `PaperLib.Analysis.SpecialFunctions.ComplexErfi` and principal complex inverse hyperbolic cosine infrastructure in `PaperLib.Analysis.SpecialFunctions.ComplexArcosh`—are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. One statement discrepancy (Eq. (38)), one intermediate proof sign slip (Theorem 4.6), and two implicit domain/branch specifications (Theorems 4.1 and 3.12) identified in the source preprint are documented with compiling counterexamples, sharpness results, and repaired/explicit statements under `## Formalization Notes` below.

## Section-to-Module Mapping

| Source Section | Module | Summary of Formalized Content |
| :--- | :--- | :--- |
| Auxiliary Special Functions (`PaperLib`) | `PaperLib.Analysis.SpecialFunctions.ComplexErfc`, `PaperLib.Analysis.SpecialFunctions.ComplexErfi` | Complex and real complementary and imaginary error functions $\mathrm{erfc}(z)$ and $\mathrm{erfi}(z) = -i\,\mathrm{erf}(iz)$, entireness, series, symmetries, and contour/interval integral formulas |
| Auxiliary Special Functions (`PaperLib`) | `PaperLib.Analysis.SpecialFunctions.ComplexArcosh` | Principal complex inverse hyperbolic cosine $\mathrm{arcosh}(z) = \mathrm{Log}(z + \sqrt{z-1}\sqrt{z+1})$, global right-inversion of $\cosh$, strip bounds, real-axis formulas, and slit-domain holomorphy |
| Section 2: Generalized Gaussian Integral | `Papers.arxiv_2508_07939.GeneralizedGaussian` | Gamma integral and factorial values, Laurent expansion $\Gamma(z) = z^{-1} - \gamma + \frac{1}{2}(\gamma^2 + \frac{\pi^2}{6})z - \frac{1}{6}(\gamma^3 + \frac{\gamma\pi^2}{2} + 2\zeta(3))z^2 + O(z^3)$ for $\Re(z) > 0$, asymptotic $\Gamma(1/n) \sim n - \gamma$, and $\int_0^\infty e^{-x^n}\,dx = \frac{1}{n}\Gamma(\frac{1}{n}) \sim 1 - \frac{\gamma}{n}$ |
| Section 3 (Preliminaries) | `Papers.arxiv_2508_07939.ErrorFunctionLemmas` | Complex segment, real interval, and improper half-line integral characterizations of $\mathrm{erf}$, $\mathrm{erfc}$, $\mathrm{erfi}$; relation $\mathrm{erf}(ix) = i\,\mathrm{erfi}(x)$; reflection symmetries; limits at $\pm\infty$; King's reflection identity $\int_a^b f(x)\,dx = \int_a^b f(a+b-x)\,dx$ |
| Section 3: Gaussian-Like Integrals of Type I (Part 1) | `Papers.arxiv_2508_07939.TypeIIntegrals` | Evaluations of $\int e^{-f(x)^2}\,dx$ for $\ln x$, principal Lambert $W_0(x)$, $\tan x$, $\cot x$, $\sec x$, $\csc x$, $\sin x$, and $\cos x$ (Theorems 3.1–3.8), together with the Schläfli/Parseval integral representation of modified Bessel functions $I_n(z)$ (Definition 3) |
| Section 3: Gaussian-Like Integrals of Type I (Part 2) | `Papers.arxiv_2508_07939.TypeIInverseIntegrals` | Evaluations of $\int e^{-f(x)^2}\,dx$ for inverse trigonometric ($\arcsin x$, $\arccos x$) and inverse hyperbolic ($\mathrm{arsinh}\,x$, principal complex $\mathrm{arcosh}\,x$) functions (Theorems 3.9–3.12) |
| Section 4: Gaussian-Like Integrals of Type II & Section 5: Miscellaneous Results | `Papers.arxiv_2508_07939.TypeIIAndMiscIntegrals` | Evaluations of $\int_0^\infty e^{-x^2} f(x)\,dx$ for $x^n$ ($n > -1$, sharpness/counterexample for $n \le -1$, and $n \in \mathbb{N}$), $\ln x$, $\cos x$, $\sin x$, $\cosh x$, $\sinh x$, $\mathrm{erf}(x)$, and $\mathrm{erfc}(x)$; general quadratic Gaussian integral $\int_0^\infty e^{-(ax^2+bx+c)}\,dx$ ($a > 0$) and specialization $b = c = 0$ |

## Formalization Notes

### 1. Missing $\frac{\sqrt{\pi}}{2}$ Prefactor in the General Quadratic Gaussian Integral (Eq. (38))

- **Source location**: Section 5 ("Miscellaneous Results on other Generalizations of Gaussian Integrals"), Remarks, Eq. (38) (`main.tex`, lines 490–493, `arXiv:2508.07939v1`).
- **Mathematical note**: For $a > 0$, Eq. (38) displays
  $$\int_0^\infty e^{-(ax^2 + bx + c)} \, dx = \frac{e^{\frac{b^2 - 4ac}{4a}}}{\sqrt{a}} \, \mathrm{erfc}\!\left(\frac{b\sqrt{a}}{2a}\right),$$
  omitting the factor $\frac{\sqrt{\pi}}{2}$ on the right-hand side. In the accompanying proof (`main.tex`, lines 497–498), the factor $\frac{\sqrt{\pi}}{2}$ is retained from $\int_u^\infty e^{-t^2}\,dt = \frac{\sqrt{\pi}}{2}\,\mathrm{erfc}(u)$, and it also appears in the specialization Eq. (39) (`main.tex`, line 502) at $b = c = 0$.
- **Counterexample**: Under the standing assumptions $a > 0$ and $b, c \in \mathbb{R}$, taking $(a, b, c) = (1, 0, 0)$ yields $\int_0^\infty e^{-x^2}\,dx = \frac{\sqrt{\pi}}{2}$ on the left-hand side versus $\frac{e^0}{\sqrt{1}}\,\mathrm{erfc}(0) = 1 \neq \frac{\sqrt{\pi}}{2}$ on the displayed right-hand side, refuted under standard Lean axioms in `Papers.arxiv_2508_07939.not_general_gaussian_integral_formula`.
- **Repaired statement**: For all $a, b, c \in \mathbb{R}$ with $a > 0$,
  $$\int_0^\infty e^{-(ax^2 + bx + c)} \, dx = \frac{\sqrt{\pi}\,e^{\frac{b^2 - 4ac}{4a}}}{2\sqrt{a}} \, \mathrm{erfc}\!\left(\frac{b\sqrt{a}}{2a}\right),$$
  formalized in `Papers.arxiv_2508_07939.integral_Ioi_exp_neg_quadratic` (with specialization $b = c = 0$ in `Papers.arxiv_2508_07939.integral_Ioi_exp_neg_mul_sq`).

### 2. Sign Slip in the Intermediate Proof Display for the Hyperbolic Sine Weight (Theorem 4.6)

- **Source location**: Section 4 ("Gaussian Like Integral of Type-II"), proof of Theorem 4.6 (`main.tex`, lines 460–462; arrow annotation on line 457, `arXiv:2508.07939v1`).
- **Mathematical note**: The theorem statement (`main.tex`, line 453) accurately states
  $$\int_0^\infty e^{-x^2} \sinh(x) \, dx = \frac{\sqrt{\pi}}{2} e^{\frac{1}{4}} \mathrm{erf}\!\left(\frac{1}{2}\right),$$
  and line 458 in the proof correctly factors out $\frac{e^{1/4}}{2}$. However, lines 460–462 misprint the prefactor $e^{1/4}$ as $e^{-1/4}$ in the antiderivative evaluation and final display (and the arrow label on line 457 writes $\sinh(x) = \frac{e^x + e^{-x}}{2}$ while the integrand on the same line uses $\frac{e^x - e^{-x}}{2}$).
- **Counterexample**: Since $e^{-1/4} \neq e^{1/4}$ and $\mathrm{erf}(1/2) > 0$, the misprinted intermediate expression $\frac{\sqrt{\pi}}{2} e^{-1/4} \mathrm{erf}(\frac{1}{2})$ differs from $\int_0^\infty e^{-x^2}\sinh(x)\,dx$, refuted under standard Lean axioms in `Papers.arxiv_2508_07939.not_sinh_intermediate_neg_quarter_exp`.
- **Repaired proof expression**: Replacing $e^{-1/4}$ by $e^{1/4}$ in lines 460–462 yields $\frac{\sqrt{\pi}}{2} e^{1/4} \mathrm{erf}(\frac{1}{2})$, matching Theorem 4.6 in `Papers.arxiv_2508_07939.integral_Ioi_exp_neg_sq_mul_sinh`.

### 3. Implicit Convergence Domain $n > -1$ in the Power-Weighted Gaussian Integral (Theorem 4.1)

- **Source location**: Section 4 ("Gaussian Like Integral of Type-II"), Theorem 4.1 (`main.tex`, lines 388–395, `arXiv:2508.07939v1`).
- **Mathematical note**: Theorem 4.1 states $\int_0^\infty e^{-x^2} x^n \, dx = \frac{1}{2}\Gamma(\frac{n+1}{2})$ without explicitly specifying the domain of $n$. In the proof (`main.tex`, line 394), Eq. (1) / Definition 1 (`main.tex`, line 96, where $\Gamma(x)$ is defined for $x > 0$) is invoked at $\frac{n+1}{2}$, which requires $n > -1$—the exact convergence condition for $\int_0^\infty e^{-x^2} x^n \, dx$.
- **Sharpness & counterexample**: For every $n \le -1$, the integrand $e^{-x^2} x^n$ is non-integrable on $(0, \infty)$ (`Papers.arxiv_2508_07939.not_integrableOn_Ioi_exp_neg_sq_mul_rpow_of_le_neg_one`), and at $n = -2$ Mathlib's totalized Bochner integral evaluates to $0 \neq -\sqrt{\pi} = \frac{1}{2}\Gamma(-\frac{1}{2})$ (`Papers.arxiv_2508_07939.not_integral_Ioi_exp_neg_sq_mul_rpow_unrestricted`).
- **Explicit formalization**: `Papers.arxiv_2508_07939.integral_Ioi_exp_neg_sq_mul_rpow` supplies the sharp convergence hypothesis `-1 < n` for $n \in \mathbb{R}$, and `Papers.arxiv_2508_07939.integral_Ioi_exp_neg_sq_mul_pow` proves the unrestricted natural-number case $n \in \mathbb{N}$.

### 4. Principal Complex Branch of $\mathrm{arcosh}(x)$ on $(0, 1)$ (Theorem 3.12)

- **Source location**: Section 3 ("Gaussian Like Integral of Type-I"), Theorem 3.12 (Eq. (29), `main.tex`, lines 372–384, `arXiv:2508.07939v1`).
- **Mathematical note**: On $(0, 1)$, $\mathrm{arcosh}(x)$ takes purely imaginary values $i\,\arccos(x)$ along the principal complex branch $\mathrm{arcosh}(z) = \mathrm{Log}(z + \sqrt{z - 1}\sqrt{z + 1})$ (which coincides with $\mathrm{Log}(z + (z^2 - 1)^{1/2})$ on $\mathrm{Re}(z) > 0$ and matches the proof's substitution $x = \cosh u$ starting at $u = \frac{i\pi}{2}$ where $\cosh(\frac{i\pi}{2}) = 0$). Moreover, since $(\pm i\,\arccos x)^2 = -\arccos^2 x$, $e^{-\mathrm{arcosh}^2(x)}$ on $(0, 1)$ is independent of the branch sign choice. The formalization fixes the canonical principal branch `Complex.arcosh` from `PaperLib.Analysis.SpecialFunctions.ComplexArcosh` in `Papers.arxiv_2508_07939.integral_Ioi_exp_neg_arcosh_sq`.
