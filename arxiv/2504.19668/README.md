# Weighted Approximation by Max-Product Kantorovich-Type Exponential Sampling Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted approximation By Max-product Kantrovich type Exponential Sampling Series"* (`arXiv:2504.19668v1`).

## Formalization Notes

All items below refer to the compiled text of Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted approximation By Max-product Kantrovich type Exponential Sampling Series"*, `arXiv:2504.19668v1` (`main.tex`).

### 1. Theorem 3.1: Exponent on $\zeta_\varkappa$ and Measurability (`main.tex`, lines 261–314)

- **Compiled statement**: Theorem 3.1 (`main.tex`, line 264) displays
  $$\|\mathscr{M}^{\varkappa}_{\mathrm{m}} h\|_{\mathrm{w}} \le \frac{\|h\|_{\mathrm{w}}}{\zeta_{\varkappa}^2}\left[\left(1+\frac{1}{\mathrm{m}}+\frac{1}{3\mathrm{m}^2}\right)m_{0}(\varkappa)+\left(\frac{1}{\mathrm{m}}+\frac{1}{\mathrm{m}^2}\right)m_{1}(\varkappa)+\frac{1}{\mathrm{m}^2}m_{2}(\varkappa)\right],$$
  whereas the proof (`main.tex`, lines 270–312) divides once by $\zeta_{\varkappa}$ (`1 / \zeta_z`) and derives $1 / \zeta_{\varkappa}$.
- **Note**: Whenever $\zeta_{\varkappa} > 1$, the factor $1 / \zeta_{\varkappa}^2$ is strictly smaller than $1 / \zeta_{\varkappa}$ and can make the displayed bound strictly smaller than $\|\mathscr{M}^{\varkappa}_{\mathrm{m}} h\|_{\mathrm{w}}$. For $\varkappa(z) = 2 \cdot \mathbf{1}_{[1, e]}(z)$ (`errataStepKernel`, measurable via `measurable_errataStepKernel`) and $h(z) = 1$ at $\mathrm{m} = 10$, $\varkappa$ satisfies $(\varkappa_1)$ and $(\varkappa_2)$ with $\zeta_{\varkappa} = 2$ and $m_k(\varkappa) \le 2$ ($k = 0, 1, 2$), giving $\|\mathscr{M}^{\varkappa}_{10}(1)\|_{\mathrm{w}} = 1$ while the printed bound with $1 / \zeta_{\varkappa}^2 = 1/4$ is strictly less than $1$. In addition, `isWeightedBounded_maxProdKantorovich` and `weightedNorm_maxProdKantorovich_le` explicitly record `BddBelow (ϰ '' Icc 1 (Real.exp 1))` (totalization guard for `sInf` in `kernelIccInf`) and `Measurable h` (corresponding to local integrability of $h$).
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_theorem31_inv_zeta_sq_counterexample` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended theorem: `Papers.arxiv_2504_19668.weightedNorm_maxProdKantorovich_le` in [`Convergence.lean`](Papers/arxiv_2504_19668/Convergence.lean).

### 2. Theorem 3.4: Omitted $l = 0$ Term, Nonlinear Supremum Splitting, and Hypotheses (`main.tex`, lines 485–525)

- **Compiled statement**: Theorem 3.4 states a two-sided inequality
  $$\left|\mathrm{m}\big[\mathscr{M}^{\varkappa}_{\mathrm{m}}(h,z)-h(z)\big]-\frac{1}{\mathcal{A}_0(\varkappa)}\sum_{r=1}^{n}\frac{\theta^{r}h(z)}{r!\,\mathrm{m}^{r-1}}\sum_{l=1}^{r}\binom{r}{l}\frac{\mathcal{A}_{l}(\varkappa)}{(r-l+1)}\right|\le \cdots$$
  with inner sum starting at $l = 1$, and its proof (`main.tex`, line 496) splits the nonlinear supremum $\bigvee_{j \in \mathbb{Z}}$ additively (`= I_1 + I_2`) rather than subadditively (`≤`).
- **Note**:
  1. Integrating $(v - \log z)^r = \big((v - j/\mathrm{m}) + (j - \mathrm{m}\log z)/\mathrm{m}\big)^r$ over $[j/\mathrm{m}, (j+1)/\mathrm{m}]$ yields binomial terms $l = 0, 1, \dots, r$; the $l = 0$ term contributes the Kantorovich midpoint shift $\frac{1}{2}\theta^1 h(z)$ at $r = 1$.
  2. For the nonlinear max-product operator $\mathscr{M}^{\varkappa}_{\mathrm{m}}$, the two-sided inequality fails in general, even when all standing and local hypotheses of Theorem 3.4 hold:
     - With $\varkappa(z) = \mathbf{1}_{[e^{-1/2}, e^{1/2}]}(z) + \frac{3}{4}\mathbf{1}_{(e^{1/2}, e]}(z)$ (`errataVoronovskajaKernel`) and $h(u) = 3 - \log u$ (`errataVoronovskajaFunc`, where $\theta^1 h(1) = -1 < 0$) at $z = 1$, $\mathrm{m} = 1$, $n = 1$, $1 \cdot (\mathscr{M}^{\varkappa}_1(h, 1) - h(1)) = -3/8$, differing from both the $l = 1$ main term ($0$) and the $l \in \{0, 1\}$ main term ($-1/2$).
     - Even under **all** hypotheses $(\varkappa_1)$, $(\varkappa_2)$, $(\varkappa_3)$ (with strictly positive $s$-independent moments $\mathcal{A}_0(\varkappa, s) = 1$ and $\mathcal{A}_1(\varkappa, s) = 1/4$ for all $s > 0$), $h > 0$, $h \in \mathscr{C}^1(\mathbb{R}_+)$, and $\theta^1 h \in \mathscr{V}^{\mathrm{w}}_+(\mathbb{R}_+)$, taking $\varkappa(z) = \mathbf{1}_{[1, e]}(z) + \frac{1}{4(-\log z)}\mathbf{1}_{[e^{-2}, e^{-1}]}(z)$ (`errataStrictVoronovskajaKernel`) and $h(u) = 2 + \arctan(\log u)$ (`errataStrictVoronovskajaFunc`, $\theta^1 h(u) = w(u)$) at $z = 1$, $n = 1$, $\mathrm{m} = 10^7$ strictly violates both the printed $l = 1$ two-sided inequality and the $l \in \{0, 1\}$ two-sided inequality.
  3. `voronovskaja_maxProdKantorovich_upper` records the explicit hypotheses $\varkappa(u) \ge 0$ (`u > 0`), $h(x) \ge 0$ (`x > 0`), $\mathrm{m} \ge 1$ (matching $\rho = \mathrm{m}^{-1} \le 1$ at `main.tex`, line 520), $\theta^n h \in \mathscr{B}^{\mathrm{w}}(\mathbb{R}_+)$, and $(\theta^r h)(z) \ge 0$ for $1 \le r \le n$ (used to pull $(\theta^r h)(z)$ outside $\bigvee_{j \in \mathbb{Z}}$; automatic for $n = 1$ from $\theta^1 h \in \mathscr{V}^{\mathrm{w}}_+(\mathbb{R}_+)$), and states the bound directly in terms of `discreteAlgMoment ϰ l (z^m)` without requiring $(\varkappa_3)$.
- **Lean counterexamples, amended theorems & instantiations**:
  - Counterexamples: `Papers.arxiv_2504_19668.errata_theorem34_voronovskaja_counterexample` and `Papers.arxiv_2504_19668.errata_theorem34_voronovskaja_strict_counterexample` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended theorems: `Papers.arxiv_2504_19668.voronovskaja_maxProdKantorovich_upper` (upper quantitative Voronovskaja inequality for $\mathscr{M}^{\varkappa}_{\mathrm{m}}$ with $l = 0, \dots, r$) and `Papers.arxiv_2504_19668.voronovskaja_linearKantorovich` (two-sided quantitative Voronovskaja inequality for the linear Kantorovich operator $I^{\varkappa}_{\mathrm{m}}$) in [`Voronovskaja.lean`](Papers/arxiv_2504_19668/Voronovskaja.lean).
  - Non-vacuity instantiations: `voronovskaja_maxProdKantorovich_upper_mellinBSpline_three_testFuncTwo` and `voronovskaja_linearKantorovich_mellinBSpline_three_testFuncTwo` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).

### 3. Subsection 4.1: Truncated-Power Exponent in the Mellin B-Spline Formula (`main.tex`, line 537)

- **Compiled statement**: Subsection 4.1 prints
  $$B_n(z) := \frac{1}{(n-1)!}\sum_{k=0}^{n}(-1)^k \binom{n}{k}\left(\frac{n}{2} + \log z - k\right)_+^{n+1}.$$
- **Note**: A B-spline of order $n$ is a piecewise polynomial of degree $n - 1$, so the truncated-power exponent must be $n - 1$ rather than $n + 1$. With exponent $n + 1$, at $n = 3$ the alternating sum reduces to $12 \log z$ for all $z \ge e^{3/2}$, growing unboundedly as $z \to \infty$ and failing to have compact support.
- **Lean counterexample & amended definition**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedMellinBSplineFormula_not_compactSupport` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended definition: `Papers.arxiv_2504_19668.cardinalBSpline` and `Papers.arxiv_2504_19668.mellinBSpline` in [`Kernels.lean`](Papers/arxiv_2504_19668/Kernels.lean).

### 4. Subsection 4.1: Piecewise Formula for $B_3(z)$ (`main.tex`, lines 543–548)

- **Compiled statement**: Subsection 4.1 writes $B_3(z)$ piecewise in $|z|$ with knots $1$ and $2$ (`3/4 - z^2` for $|z| \le 1$, `(1/2)(2 - |z|)^2` for $1 < |z| \le 2$) instead of in $|\log z|$ with knots $1/2$ and $3/2$.
- **Note**: Under the printed formula, $B_3(1) = 3/4 - 1^2 = -1/4 < 0$, so $\inf_{z \in [1, e]} B_3(z) = -1/4 < 0$, violating condition $(\varkappa_2)$. Under $B_3(z) = M_3(\log z)$, $\inf_{z \in [1, e]} B_3(z) = B_3(e) = 1/8 > 0$.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedB3Kernel_infimum_neg` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended theorems: `Papers.arxiv_2504_19668.mellinBSpline_three_eq` and `Papers.arxiv_2504_19668.kernelIccInf_mellinBSpline_three` in [`Kernels.lean`](Papers/arxiv_2504_19668/Kernels.lean).

### 5. Subsection 4.2: Scaling Factor and Parameters in the Mellin–Fejér Kernel (`main.tex`, lines 586–589)

- **Compiled statement**: Subsection 4.2 defines
  $$F_\beta^t(z) = \frac{\beta}{2\pi z^t}\,\mathrm{sinc}^2(\beta\pi\log z)$$
  with $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$, and illustrates $\beta = 1$, $t = 0$.
- **Note**: With $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$, the argument $\beta\pi\log z$ vanishes at $z_0 = \exp(1/(\beta\pi)) \in [1, e]$ for every $\beta \ge 1$, giving $\inf_{z \in [1, e]} F_\beta^t(z) = 0$ and violating $(\varkappa_2)$. The canonical Mellin–Fejér kernel uses $\mathrm{sinc}\!\left(\frac{\beta \log z}{2\pi}\right)^2$, which is strictly positive on $[1, e]$ for $0 < \beta < 2\pi$ (including the paper's illustration $\beta = 1$, while vanishing at $z = e$ when $\beta = 2\pi$), and satisfies $(\varkappa_1)$ at $t = 0$ (matching `main.tex`, line 589; for $t \ne 0$, $z^{-t}$ is unbounded on $(0, \infty)$).
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedMellinFejerKernel_infimum_zero` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended definition & positivity: `Papers.arxiv_2504_19668.mellinFejerKernel` and `Papers.arxiv_2504_19668.kernelIccInf_mellinFejerKernel_pos` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).

### 6. Subsection 4.3: Measure in the Mellin–Jackson Normalization Constant (`main.tex`, lines 628–634)

- **Compiled statement**: Subsection 4.3 writes
  $$C_{\beta, n}^{-1} = \int_{0}^{\infty} \mathrm{sinc}^{2n}\!\left(\frac{\log z}{2\beta\pi n}\right)\mathrm{d}z$$
  with Lebesgue measure $\mathrm{d}z$ in place of the Mellin Haar measure $\mathrm{d}z / z$, and illustrates $\beta = 1$, $n = 3$, $t = 0$.
- **Note**: Under the change of variables $z = e^u$, $\mathrm{d}z = e^u\,\mathrm{d}u$, so the integrand $e^u\,\mathrm{sinc}^{2n}(u/(2\beta\pi n))$ grows exponentially along $u \approx 2\beta\pi n(k + 1/2)$ and is not Lebesgue integrable on $(0, \infty)$ for any $\beta \ge 1$ and $n \ge 1$. Replacing $\mathrm{d}z$ by $\mathrm{d}z / z$ yields a finite, strictly positive normalization constant and unit Mellin Haar integral; as for the Mellin–Fejér kernel, $t = 0$ (`main.tex`, line 634) is required for boundedness and $(\varkappa_1)$ on $(0, \infty)$.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedMellinJacksonNorm_not_integrableOn` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended definition & unit Haar integral: `Papers.arxiv_2504_19668.mellinJacksonNormInv`, `Papers.arxiv_2504_19668.mellinJacksonKernel`, and `Papers.arxiv_2504_19668.integral_mellinJacksonKernel_div` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).

### 7. Lemma 2.5(1): Boundary Restriction in the Finite Index Set (`main.tex`, lines 224–236)

- **Compiled statement**: Lemma 2.5(1) states $\bigvee_{j \in \mathbb{I}_{\mathrm{m}}} |\varkappa(e^{-j} z^{\mathrm{m}})| \ge \zeta_z$ for every $z \in [a, b]$ with $\mathbb{I}_{\mathrm{m}} = \{j \in \mathbb{Z} : \lceil \mathrm{m} \log a \rceil \le j \le \lfloor \mathrm{m} \log b \rfloor\}$.
- **Note**: The proof selects $j_1 = \lfloor \mathrm{m} \log z \rfloor$ so that $e^{-j_1} z^{\mathrm{m}} \in [1, e]$. At the left boundary when $\mathrm{m} \log a \notin \mathbb{Z}$ and $\mathrm{m} \log z < \lceil \mathrm{m} \log a \rceil$, one has $\lfloor \mathrm{m} \log z \rfloor < \lceil \mathrm{m} \log a \rceil$, so $j_1 \notin \mathbb{I}_{\mathrm{m}}$; for $\varkappa = \text{errataStepKernel}$, $[a, b] = [e^{1/2}, e^2]$, $\mathrm{m} = 1$, and $z = a$, $\mathbb{I}_1 = \{1, 2\}$ is nonempty yet $\bigvee_{j \in \mathbb{I}_1} |\varkappa(e^{-j} z)| = 0 < 2 = \zeta_\varkappa$. The formalization makes the sharp boundary condition `hlo : ⌈m * Real.log a⌉ ≤ ⌊m * Real.log z⌋` explicit (which holds automatically for all $z \in [a, b]$ whenever $\mathrm{m} \log a \in \mathbb{Z}$, e.g. $a = 1$).
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_lemma25_boundary_counterexample` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended theorem: `Papers.arxiv_2504_19668.kernelIccInf_le_sSup_Icc` in [`Operator.lean`](Papers/arxiv_2504_19668/Operator.lean).

### 8. Lemma 2.4, Theorems 3.2–3.3, and Section 4 Test Signals (`main.tex`, lines 212–223, 317–468, 529)

- **Lemma 2.4 (`main.tex`, lines 212–223)**: The printed statement writes $\mathcal{O}(\mathrm{m}^{-\nu})$ while the proof uses the finite-moment exponent $\mu$ (corresponding to $\kappa > 0$ in `HasFiniteDiscreteMoment ϰ κ`); `kernel_tail_decay` uses $\kappa$ uniformly.
- **Theorems 3.2–3.3 (`main.tex`, lines 317–468)**: `tendsto_maxProdKantorovich_at_logContinuousAt`, `tendsto_weightedNorm_maxProdKantorovich`, and `weightedNorm_maxProdKantorovich_sub_le_modulus` explicitly include the standing kernel nonnegativity hypothesis $\varkappa(u) \ge 0$ (`u > 0`, used by Lemma 2.7), `BddBelow (ϰ '' Icc 1 (Real.exp 1))`, and `Measurable h` (or `IsWeightedLogUnifContNonneg h`), and Theorem 3.3 includes $\mathrm{m} \ge 1$ (matching $\rho \le 1$ at `main.tex`, line 442 with $\rho = \mathrm{m}^{-1}$).
- **Section 4 test signals (`main.tex`, line 529)**: Because $h_1(z) = e^{-z}\cos(2\pi z)$ and $h_3(z) = \sin(z)/(1 + z^2)$ take negative values on $(0, \infty)$, `Kernels.lean` proves $h_1, h_3 \in \mathscr{V}^{\mathrm{w}}(\mathbb{R}_+)$ and $h_2 \in \mathscr{V}^{\mathrm{w}}_+(\mathbb{R}_+)$, and also provides nonnegatively shifted variants `testFuncOneShift = h_1 + 1` and `testFuncThreeShift = h_3 + 1` in $\mathscr{V}^{\mathrm{w}}_+(\mathbb{R}_+)$.

## Source & Attribution

- **Title**: *Weighted approximation By Max-product Kantrovich type Exponential Sampling Series*
- **Author(s)**: Satyaranjan Pradhan, Madan Mohan Soren
- **Copyright**: Copyright © 2025 Satyaranjan Pradhan, Madan Mohan Soren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19668 (`arXiv:2504.19668v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in Sections 2, 3, and 4 of `arXiv:2504.19668v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_19668`:

- **Section 2 (Preliminaries and Operator Properties)**: Logarithmic weight $w(z) = (1 + \log^2 z)^{-1}$, weighted spaces $\mathcal{B}^w(\mathbb{R}_+)$, $\mathcal{V}^w(\mathbb{R}_+)$, and $\mathcal{V}^w_+(\mathbb{R}_+)$, weighted logarithmic modulus of continuity $\Upsilon(h, \rho)$ (Definition 2.1), Lemma 2.2 (1)–(5), discrete absolute and algebraic kernel moments $m_\kappa(\varkappa)$ and $\mathcal{A}_k(\varkappa, s)$, kernel conditions $(\varkappa_1)$ and $(\varkappa_2)$, Lemmas 2.3–2.5, the max-product Kantorovich exponential sampling operator $\mathscr{M}^\varkappa_{\mathrm{m}}(h, z)$ on intervals and on $(0, \infty)$ (Definition 2.6), and Lemma 2.7 (1)–(4).
- **Section 3 (Main Approximation Theorems)**: Boundedness and explicit operator norm bound on $\mathcal{B}^w(\mathbb{R}_+)$ (Theorem 3.1), pointwise convergence at log-continuity points and uniform weighted convergence on $\mathcal{V}^w_+(\mathbb{R}_+)$ (Theorem 3.2), quantitative modulus-of-continuity convergence rate (Theorem 3.3), and quantitative Voronovskaja-type asymptotic theorems (Theorem 3.4). Because the max-product supremum operator $\bigvee_{j \in \mathbb{Z}}$ is subadditive rather than additive, Theorem 3.4 is formalized both as the sharp quantitative upper Voronovskaja inequality for $\mathscr{M}^\varkappa_{\mathrm{m}}$ (including the $l = 0$ Kantorovich midpoint term) and as the full two-sided quantitative Voronovskaja inequality for the linear Kantorovich exponential sampling series $I^\varkappa_{\mathrm{m}}$ (see `## Formalization Notes`).
- **Section 4 (Kernel Examples and Test Signals)**: Normalized $\mathrm{sinc}$ function, test signals $h_1(z) = e^{-z}\cos(2\pi z)$, $h_2(z) = \log(1 + z) \in \mathcal{V}^w_+(\mathbb{R}_+)$, and $h_3(z) = \sin(z)/(1 + z^2)$ (along with nonnegatively shifted variants $h_1 + 1, h_3 + 1 \in \mathcal{V}^w_+(\mathbb{R}_+)$, since $h_1$ and $h_3$ take negative values on $(0, \infty)$), centered cardinal and Mellin B-spline kernels $M_n$ and $B_n$ (Subsection 4.1), Mellin–Fejér kernel $F_\beta^t$ (Subsection 4.2), Mellin–Jackson kernel $J_{\beta, n}^t$ (Subsection 4.3), and direct instantiations of Theorems 3.2, 3.3, and 3.4.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Def. 2.1, Lemma 2.2) | [`WeightedSpaces.lean`](Papers/arxiv_2504_19668/WeightedSpaces.lean) | `logWeight`, `IsWeightedBounded`, `weightedNorm`, `IsWeightedLogUnifCont`, `IsWeightedLogUnifContNonneg`, `weightedLogModulus`, `weightedLogModulus_mono`, `weightedLogModulus_le_three_mul_weightedNorm`, `weightedLogModulus_mul_le`, `abs_sub_le_weightedLogModulus`, `tendsto_weightedLogModulus_zero` |
| Section 3 (Mellin–Taylor & moments) | [`MellinTaylor.lean`](Papers/arxiv_2504_19668/MellinTaylor.lean) | `mellinTaylorPoly`, `mellinTaylorRemainder`, `exists_mellinTaylorRemainder_eq_lagrange`, `abs_mellinTaylorRemainder_le_of_osc_bound`, `kantorovich_binomial_integral`, `kantorovich_abs_pow_integral_le`, `kantorovich_one_add_sq_bound` |
| Section 2 (Lemmas 2.3–2.7, Def. 2.6) | [`Operator.lean`](Papers/arxiv_2504_19668/Operator.lean) | `discreteAbsMoment`, `HasFiniteDiscreteMoment`, `hasFiniteDiscreteMoment_of_le`, `kernel_tail_decay`, `kernelIccInf`, `kernelIccInf_le_sSup_Icc`, `kernelIccInf_le_sSup_univ`, `discreteAlgMoment`, `maxProdKantorovichOn`, `maxProdKantorovich`, `linearKantorovich`, `maxProdKantorovichOn_mono`, `maxProdKantorovichOn_add_le`, `abs_maxProdKantorovichOn_sub_le`, `maxProdKantorovichOn_const_mul` |
| Section 3 (Theorems 3.1–3.3) | [`Convergence.lean`](Papers/arxiv_2504_19668/Convergence.lean) | `isWeightedBounded_maxProdKantorovich`, `weightedNorm_maxProdKantorovich_le`, `tendsto_maxProdKantorovich_at_logContinuousAt`, `tendsto_weightedNorm_maxProdKantorovich`, `weightedNorm_maxProdKantorovich_sub_le_modulus` |
| Section 3 (Theorem 3.4) | [`Voronovskaja.lean`](Papers/arxiv_2504_19668/Voronovskaja.lean) | `voronovskaja_maxProdKantorovich_upper`, `linearAlgMoment`, `linearAbsMoment`, `voronovskaja_linearKantorovich` |
| Section 4 (Subsection 4.1) | [`Kernels.lean`](Papers/arxiv_2504_19668/Kernels.lean) | `normalizedSinc`, `testFuncOne`, `testFuncTwo`, `testFuncThree`, `cardinalBSpline`, `cardinalBSpline_succ_eq_integral`, `mellinBSpline`, `hasFiniteDiscreteMoment_mellinBSpline`, `kernelIccInf_mellinBSpline_pos`, `kernelIccInf_mellinBSpline_three`, `tsum_mellinBSpline_three`, `tendsto_weightedNorm_maxProdKantorovich_mellinBSpline` |
| Section 4 (Subsections 4.2–4.3 & formalization notes) | [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean) | `mellinFejerKernel`, `hasFiniteDiscreteMoment_mellinFejerKernel_zero`, `kernelIccInf_mellinFejerKernel_pos`, `mellinJacksonNormInv`, `mellinJacksonKernel`, `integral_mellinJacksonKernel_div`, `kernelIccInf_mellinJacksonKernel_pos`, `errata_lemma25_boundary_counterexample`, `errata_theorem31_inv_zeta_sq_counterexample`, `errata_theorem34_voronovskaja_counterexample`, `errata_theorem34_voronovskaja_strict_counterexample`, `voronovskaja_maxProdKantorovich_upper_mellinBSpline_three_testFuncTwo`, `voronovskaja_linearKantorovich_mellinBSpline_three_testFuncTwo`, `errata_printedMellinBSplineFormula_not_compactSupport`, `errata_printedB3Kernel_infimum_neg`, `errata_printedMellinFejerKernel_infimum_zero`, `errata_printedMellinJacksonNorm_not_integrableOn` |
