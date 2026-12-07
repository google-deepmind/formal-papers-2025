# On the Difference of the Two Initial Logarithmic Coefficients for Bazilevič Class of Univalent Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Obradović and N. Tuneski, *On the difference of the two initial logarithmic coefficients for Bazilevič class of univalent functions* (`arXiv:2504.09928v1`, `arXiv:2504.09928v1`, `main.tex`).

## Formalization Notes

During formalization of M. Obradović and N. Tuneski, *On the difference of the two initial logarithmic coefficients for Bazilevič class of univalent functions* (`arXiv:2504.09928v1`, `main.tex`), three discrepancies were identified in the lower-bound sharpness proof of Theorem 1 (`main.tex`, lines 123–125 and 231–258). Each discrepancy is accompanied by a compiling counterexample in `Papers/arxiv_2504_09928/MainTheorem.lean` and resolved cleanly without weakening any theorem statement.

### 1. Cubic Polynomial Ansatz in the Lower-Bound Sharpness Proof (`main.tex`, lines 231–236)

- **Source passage**: In the proof of sharpness of the lower bound in Theorem 1, the source sets $b_2 = 2 / \sqrt{(\alpha + 1)^2 + 1}$, defines the cubic polynomial
  $$f(z) = z + b_2 e^{i\theta} z^2 + \frac{1}{2} b_2^2 e^{2i\theta} z^3$$
  (`Papers.arxiv_2504_09928.paperLowerPoly α θ`), and writes
  $$\left(\frac{f(z)}{z}\right)^{\alpha - 1} f'(z) = 1 + (\alpha + 1) b_2 e^{i\theta} z + \frac{\alpha(\alpha + 2)}{2} b_2^2 e^{2i\theta} z^2 =: h_2(z)$$
  (`Papers.arxiv_2504_09928.paperLowerH2 α θ`).
- **Note**:
  1. The identity above omits terms of degree $3$ and higher in $z$ in the expansion of $(f(z)/z)^{\alpha - 1} f'(z)$; even for integer $\alpha = 2$ and $\theta = 0$, the exact product $(f(z)/z)^{2 - 1} f'(z)$ is a quartic polynomial with strictly positive $z^3$ and $z^4$ coefficients.
  2. Moreover, for every $0 < \alpha < \sqrt{5} - 1$ (which covers the entire interval $[\alpha_1, \alpha_2]$), the derivative $f'(z) = 1 + 2 b_2 e^{i\theta} z + \frac{3}{2} b_2^2 e^{2i\theta} z^2$ vanishes at the interior unit-disc point
     $$z_0 = \frac{-2 + i\sqrt{2}}{3 b_2 e^{i\theta}} \in \mathbb{D}, \qquad |z_0| = \sqrt{\frac{(\alpha + 1)^2 + 1}{6}} < 1,$$
     so $f'(z_0) = 0$ and $f$ does not belong to $\mathcal{B}_1(\alpha)$.
- **Formal counterexamples (`Papers/arxiv_2504_09928/MainTheorem.lean`)**:
  - `Papers.arxiv_2504_09928.not_isBazilevic_paperLowerPoly`: proves `¬ IsBazilevic α (paperLowerPoly α θ)` for all $0 < \alpha < \sqrt{5} - 1$ and $\theta \in \mathbb{R}$.
  - `Papers.arxiv_2504_09928.not_isBazilevic_paperLowerPoly_of_mem_Icc`: specializes this to $\alpha \in [\alpha_1, \alpha_2]$.
  - `Papers.arxiv_2504_09928.bazilevicTransform_paperLowerPoly_two_ne_paperLowerH2`: exhibits $z = 1/2 \in \mathbb{D}$ where $(f(z)/z)^{2 - 1} f'(z) \neq h_2(z)$ at $\alpha = 2, \theta = 0$.

### 2. Omitted $b_2^2$ Factor in $\psi(t) = \mathrm{Re}\{h_2(e^{i\phi})\}$ (`main.tex`, lines 240, 250, 256)

- **Source passage**: Substituting $\cos(\theta + \phi) = t \in [-1, 1]$ into $\mathrm{Re}\{h_2(e^{i\phi})\} = 1 + (\alpha + 1) b_2 \cos(\theta + \phi) + \frac{\alpha(\alpha + 2)}{2} b_2^2 \cos(2(\theta + \phi))$, line 240 writes
  $$\mathrm{Re}\{h_2(e^{i\phi})\} = \alpha(\alpha + 2) b_2^2 t^2 + (\alpha + 1) b_2 t + 1 - \frac{\alpha(\alpha + 2)}{2} =: \psi(t),$$
  and lines 250 and 256 carry forward the constant term $1 - \frac{\alpha(\alpha + 2)}{2}$ rather than $1 - \frac{\alpha(\alpha + 2)}{2} b_2^2$.
- **Note**: Because $\cos(2(\theta + \phi)) = 2t^2 - 1$, the constant term of $\mathrm{Re}\{h_2(e^{i\phi})\}$ is $1 - \frac{\alpha(\alpha + 2)}{2} b_2^2$, where $b_2^2 = \frac{4}{(\alpha + 1)^2 + 1} \neq 1$. While the algebraic quadratic $\psi(\alpha, t)$ written on line 240 is indeed nonnegative on $[-1, 1]$ if and only if $\alpha \in [\alpha_1, \alpha_2]$ (`Papers.arxiv_2504_09928.paperPsi_nonneg_on_Icc_iff`), with the correct $b_2^2$ factor included the truncated quadratic $h_2(z)$ does not have positive real part on $\mathbb{D}$ for $\alpha \in [\alpha_1, \alpha_2]$: at $\alpha = 1/3 \in [\alpha_1, \alpha_2]$, $\theta = 0$, and $z_0 = -\frac{3}{4} + \frac{3}{5} i \in \mathbb{D}$, one has $\mathrm{Re}\{h_2(z_0)\} = -\frac{866}{10000} < 0$.
- **Formal counterexamples (`Papers/arxiv_2504_09928/MainTheorem.lean`)**:
  - `Papers.arxiv_2504_09928.one_third_mem_Icc`: proves $\alpha_1 \le 1/3 \le \alpha_2$.
  - `Papers.arxiv_2504_09928.not_isNormalizedCaratheodory_paperLowerH2_one_third`: proves `¬ IsNormalizedCaratheodory (paperLowerH2 (1 / 3) 0)`.

### 3. Lower-Bound Sharpness Holds for All $\alpha > 0$ (`main.tex`, lines 123–125 and 231–258)

- **Source passage**: Theorem 1 (`main.tex`, lines 123–125) states that the lower bound $-1 / \sqrt{(\alpha + 1)^2 + 1}$ is sharp for $\alpha_1 \le \alpha \le \alpha_2$, where $\alpha_1 = (\sqrt{6} - 2)/2$ and $\alpha_2 = \sqrt{2} - 1$ are the positive roots of $2\alpha^4 + 8\alpha^3 + 5\alpha^2 - 6\alpha + 1 = 0$.
- **Resolution & generalization**: Applying the paper's integral realization formula (`main.tex`, `\eqref{eq6}`–`\eqref{eq7}`, formalized as `Papers.arxiv_2504_09928.bazilevicRealize`) to the rational normalized Carathéodory function
  $$h(z) = \frac{1 - (e^{i\theta} z)^2}{1 - 2 r e^{i\theta} z + (e^{i\theta} z)^2}, \qquad r = \frac{\alpha + 1}{\sqrt{(\alpha + 1)^2 + 1}} \in (0, 1)$$
  (`Papers.arxiv_2504_09928.lowerExtremalH α θ` in `Papers/arxiv_2504_09928/Extremals.lean`) produces an extremal Bazilevič function $f = \mathrm{lowerExtremalF}\ \alpha\ \theta \in \mathcal{B}_1(\alpha)$ with $\gamma_1(f) = e^{i\theta} / \sqrt{(\alpha + 1)^2 + 1}$ and $\gamma_2(f) = 0$. Consequently, the lower bound $-1 / \sqrt{(\alpha + 1)^2 + 1}$ is sharp for **all** $\alpha > 0$, strictly generalizing $[\alpha_1, \alpha_2]$.
- **Formal declarations**:
  - `Papers.arxiv_2504_09928.main_theorem_lower_sharp`: proves sharpness for all $0 < \alpha$.
  - `Papers.arxiv_2504_09928.alphaOne_alphaTwo_eq_iff`, `Papers.arxiv_2504_09928.alphaThree_eq_iff`, and `Papers.arxiv_2504_09928.paperPsi_nonneg_on_Icc_iff`: characterize $\alpha_1, \alpha_2, \alpha_3$ and prove $\forall t \in [-1, 1],\, 0 \le \psi(\alpha, t) \iff \alpha_1 \le \alpha \le \alpha_2$ for $\alpha > 0$.

## Source & Attribution

- **Title**: *On the difference of the two initial logarithmic coefficients for Bazilevic class of univalent functions*
- **Author(s)**: M. Obradovic, N. Tuneski
- **Copyright**: Copyright © 2025 M. Obradovic, N. Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09928 (`arXiv:2504.09928v1`, `arXiv:2504.09928v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every formalizable definition, cited background theorem, intermediate estimate, integral realization, univalence claim, and main theorem in `main.tex` (`arXiv:2504.09928v1`) is formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Bazilevič class $\mathcal{B}_1(\alpha) \subseteq \mathcal{S}$ (`IsBazilevic α`, `IsBazilevic.isSchlicht`, `IsBazilevic.hasSum_bazilevicLog`)**: Defined via a canonical holomorphic branch `bazilevicLog f` of $\log(f(z)/z)$ on the open unit disc `Metric.ball (0 : ℂ) 1` normalized by $L(0) = 0$ (agreeing pointwise on $\mathbb{D}$ with Mathlib's principal `Complex.cpow` whenever $\alpha \ge 1/2$, while avoiding slit-cut discontinuities for $0 < \alpha < 1/2$), proved to be a subclass of `Complex.IsSchlicht` for all $\alpha > 0$, and shown to expand globally on $\mathbb{D}$ as $\log(f(z)/z) = 2 \sum_{n=1}^\infty \gamma_n(f) z^n$ (`Complex.logCoeff`).
- **Theorem A (`theoremA`, `theoremA_upper_sharp`, `theoremA_lower_sharp`)**: Proves the background sharp bounds $-\frac{\sqrt{2}}{2} \le |\gamma_2(f)| - |\gamma_1(f)| \le \frac{1}{2}$ for normalized univalent (*schlicht*) functions $f \in \mathcal{S}$ (`Complex.IsSchlicht`) via the area-theorem bound $|a_2^2 - a_3| \le 1$, together with explicit extremal functions $z/(1 - z^2)$ and $z/(1 - \sqrt{2}z + z^2)$.
- **Two-sided integral realization (`bazilevicRealize`, `isBazilevic_bazilevicRealize`, `IsBazilevic.eq_bazilevicRealize`)**: Proves holomorphy, positive real part, and the differential equation $Q(z) + \frac{z}{\alpha} Q'(z) = h(z)$ for $Q(z) = \alpha \int_0^1 u^{\alpha - 1} h(uz)\,du$, showing both that $f(z) = z (Q(z))^{1/\alpha}$ belongs to `IsBazilevic α` whenever $h$ is normalized Carathéodory (`Complex.IsNormalizedCaratheodory`) and $\alpha > 0$, and conversely that every $f \in \mathcal{B}_1(\alpha)$ is recovered on $\mathbb{D}$ from $h = \mathrm{bazilevicTransform}\ \alpha\ f$.
- **Theorem 1 (`main_theorem`, `main_theorem_upper_sharp`, `main_theorem_lower_sharp`)**: Proves
  $$-\frac{1}{\sqrt{(\alpha + 1)^2 + 1}} \le |\gamma_2(f)| - |\gamma_1(f)| \le \frac{1}{\alpha + 2}$$
  for every $f \in \mathcal{B}_1(\alpha)$ ($\alpha > 0$), proves sharpness of the upper bound for all $\alpha > 0$ via $h(z) = (1 + z^2)/(1 - z^2)$, and proves sharpness of the lower bound for **all** $\alpha > 0$ (generalizing the preprint's $[\alpha_1, \alpha_2]$ interval) via the rational Carathéodory extremal $h(z) = \frac{1 - (e^{i\theta} z)^2}{1 - 2 r e^{i\theta} z + (e^{i\theta} z)^2}$ with $r = (\alpha + 1)/\sqrt{(\alpha + 1)^2 + 1} \in (0, 1)$, alongside exact root and quadratic $\psi(\alpha, t)$ characterizations (`alphaOne_alphaTwo_eq_iff`, `alphaThree_eq_iff`, `paperPsi_nonneg_on_Icc_iff`).

## Module Overview

- `Papers/arxiv_2504_09928.lean`: Top-level module re-exporting all submodules.
- `Papers/arxiv_2504_09928/Defs.lean`: `IsBazilevic`, canonical branch `bazilevicLog`, Carathéodory transform `bazilevicTransform`, Cayley–Schwarz map `bazilevicSchwarz`, equivalence with `Complex.IsNoshiroWarschawski` at $\alpha = 1$, and initial coefficient bounds on $a_2$ and $a_3 - \frac{\alpha + 3}{2(\alpha + 2)} a_2^2$.
- `Papers/arxiv_2504_09928/TheoremA.lean`: Complete proof and sharpness witnesses for Theorem A on `Complex.IsSchlicht`.
- `Papers/arxiv_2504_09928/Realization.lean`: Auxiliary integral `bazilevicAuxIntegral`, realization `bazilevicRealize`, differential equation `bazilevicAuxIntegral_ode`, and Taylor coefficient formulas.
- `Papers/arxiv_2504_09928/Univalence.lean`: Converse integral representation `IsBazilevic.eq_bazilevicRealize`, principal-power agreement for $\alpha \ge 1/2$, univalence `IsBazilevic.isSchlicht`, and global logarithmic series `IsBazilevic.hasSum_bazilevicLog`.
- `Papers/arxiv_2504_09928/Extremals.lean`: Upper and lower extremal Carathéodory kernels and Bazilevič functions `upperExtremalF` and `lowerExtremalF`.
- `Papers/arxiv_2504_09928/MainTheorem.lean`: Theorem 1 inequalities, sharpness theorems for all $\alpha > 0$, root and quadratic $\psi(\alpha, t)$ characterizations, and formal counterexamples documented in `## Formalization Notes`.
- `## Formalization Notes`: Formalization notes on the lower-bound sharpness construction in `main.tex`.
