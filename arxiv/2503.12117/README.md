# The Resonance Bias Framework: Resonance, Structure, and Arithmetic in Quadrature Error (`arXiv:2503.12117v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William Cook, *The Resonance Bias Framework: Resonance, Structure, and
Arithmetic in Quadrature Error* (`arXiv:2503.12117v3`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex`
of William Cook, *The Resonance Bias Framework: Resonance, Structure, and Arithmetic in
Quadrature Error* (`arXiv:2503.12117v3`).

### 1. Root Set of the Continuous Correction Term $C(m)$ (Section 3.2, line 120)

- **Source statement**: In Section 3.2 (line 120), following $C(m) := \frac{\sin(2\pi m)}{4\pi m}$,
  the text notes: *"Note that $C(m) = 0$ if and only if $m$ is a non-zero integer, reflecting the
  exact integration of integer-frequency cosines over $[0,1]$."*
- **Mathematical note**: For $m \neq 0$, $\sin(2\pi m) = 0$ holds if and only if $2m$ is a
  non-zero integer, i.e., $m \in \frac{1}{2}\mathbb{Z} \setminus \{0\}$ (non-zero half-integers,
  not only non-zero integers). Correspondingly, $\int_0^1 \cos(2\pi m x)\,dx = 0$ whenever $2m$ is
  a non-zero integer. For example, at $m = 1/2$ ($k = 1/4 > 0$, $f(x) = \sin^2(\frac{\pi}{2}x)$),
  $C(1/2) = \frac{\sin \pi}{2\pi} = 0$ even though $1/2 \notin \mathbb{Z}$.
- **Formalization**:
  - Counterexample at $m = 1/2$: `Papers.arxiv_2503_12117.continuousCorrection_half`
    (`Papers/arxiv_2503_12117/PrototypeBias.lean`).
  - Sharp characterization: `Papers.arxiv_2503_12117.continuousCorrection_eq_zero_iff`
    (`continuousCorrection m = 0 ↔ ∃ N : ℤ, 2 * m = (N : ℝ)` for $m \neq 0$).

### 2. Pointwise Limit of $\tilde{\chi}_P(y)$ at Non-Integer Rationals $y = n/q$ (Section 4.6, Remark, line 343)

- **Source statement**: In the Remark at the end of Section 4.6 (line 343), the text states:
  *"No Pointwise Limit (Rational $y$): For $y = n/q$ (lowest terms, $q > 1$),
  $\lim_{P \to \infty} \tilde{\chi}_P(y)$ typically does not exist (depends on $P \pmod q$)."*
- **Mathematical note**: Because $\tilde{\chi}_P(y) = \frac{1}{P}\sum_{j=0}^{P-1} e^{2\pi i y j}$
  includes the prefactor $1/P$, for every $y \notin \mathbb{Z}$ (whether irrational or a
  non-integer rational $n/q$ with $q > 1$ and $\gcd(n, q) = 1$) we have
  $|e^{2\pi i y} - 1| > 0$ and
  $$|\tilde{\chi}_P(y)| = \frac{|1 - e^{2\pi i P y}|}{P |1 - e^{2\pi i y}|}
    \le \frac{2}{P |1 - e^{2\pi i y}|} \longrightarrow 0 \quad (P \to \infty).$$
  For example, at $y = 1/2$ ($q = 2 > 1$), $\tilde{\chi}_P(1/2) = 0$ for even $P$ and
  $\tilde{\chi}_P(1/2) = 1/P$ for odd $P$, so $\lim_{P \to \infty} \tilde{\chi}_P(1/2) = 0$. What
  oscillates periodically with $P \pmod q$ and fails to converge as $P \to \infty$ is the
  unnormalized exponential sum $S_P(n/q) = P\,\tilde{\chi}_P(n/q)$.
- **Formalization**:
  - Counterexample at $y = 1/2$: `Papers.arxiv_2503_12117.tendsto_complexResonance_half_atTop`
    (`Papers/arxiv_2503_12117/ResonanceAsymptotics.lean`).
  - General convergence for all $y \notin \mathbb{Z}$ and oscillation of $P\,\tilde{\chi}_P(1/2)$:
    `Papers.arxiv_2503_12117.tendsto_complexResonance_atTop_of_not_int` and
    `Papers.arxiv_2503_12117.not_tendsto_unnormalized_half_atTop`
    (`Papers/arxiv_2503_12117/ResonanceAsymptotics.lean`).

### 3. Real Part of the Two-Dimensional Resonance Function (Appendix A, Figure 5 caption, line 620)

- **Source statement**: Section 5.6 (line 506) defines the 2D real resonance landscape as
  $\chi_P^{(2)}(y_1, y_2) = \operatorname{Re}[\tilde{\chi}_P(y_1)\tilde{\chi}_P(y_2)]$, whereas
  the caption of Figure 5 in Appendix A (line 620) writes
  $\chi_P^{(2)}(y_1, y_2) = \chi_P(y_1)\chi_P(y_2)$.
- **Mathematical note**: Expanding the real part of the product gives
  $$\operatorname{Re}[\tilde{\chi}_P(y_1)\tilde{\chi}_P(y_2)]
    = \chi_P(y_1)\chi_P(y_2) - \operatorname{Im}(\tilde{\chi}_P(y_1))\operatorname{Im}(\tilde{\chi}_P(y_2)),$$
  which equals $\chi_P(y_1)\chi_P(y_2)$ when at least one argument makes $\tilde{\chi}_P(y_i)$
  real (such as integer points or cancellation lines), but differs when both imaginary parts are
  non-zero (for instance, at $P = 3$ and $(y_1, y_2) = (1/4, 1/4)$,
  $\chi_3^{(2)}(1/4, 1/4) = -1/9 \neq 0 = \chi_3(1/4)^2$).
- **Formalization**:
  - Exact expansion and counterexample at $P = 3$, $(y_1, y_2) = (1/4, 1/4)$:
    `Papers.arxiv_2503_12117.realResonance2D_eq_sub_im` and
    `Papers.arxiv_2503_12117.realResonance2D_ne_mul_witness`
    (`Papers/arxiv_2503_12117/TwoDimExtension.lean`).

## Source & Attribution

- **Title**: *The Resonance Bias Framework: Resonance, Structure, and Arithmetic in Quadrature Error*
- **Author(s)**: William Cook
- **Copyright**: Copyright © 2025 William Cook (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12117 (`arXiv:2503.12117v3`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, propositions, theorems, convergence bounds, two-dimensional tensor-product extensions, and Appendix A analytical test cases in `arXiv:2503.12117v3`.

## Section-to-Module Mapping

| Source Section (`arXiv:2503.12117v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 4.1–4.5 (Resonance functions $\tilde{\chi}_P, \chi_P$, Proposition 4.2, closed forms, Dirichlet kernel, rotating arrows, DFT on $\mathbb{Z}/P\mathbb{Z}$) | `Papers/arxiv_2503_12117/ResonanceFunction.lean` | `complexResonance`, `realResonance`, `norm_complexResonance_eq_one_iff`, `complexResonance_int_div_eq_ite`, `complexResonance_eq_sin_div_sin`, `realResonance_eq_sin_div_sin_mul_cos`, `complexResonance_odd_eq_dirichletKernel`, `invDFT_one_eq_complexResonance` |
| Section 4.6 (Fine structure, Taylor expansion around integer resonances, Euler totient zeros, $P \to \infty$ limits) | `Papers/arxiv_2503_12117/ResonanceAsymptotics.lean` | `deriv_deriv_realResonance_int`, `realResonance_taylor_near_int`, `card_primitiveRationalZeros`, `tendsto_complexResonance_atTop_of_not_int`, `tendsto_complexResonance_half_atTop`, `not_tendsto_unnormalized_half_atTop` |
| Section 3 (Prototype $f(x)=\sin^2(2\pi k x)$, Theorem 3.1, resonant cases, classical $C^2$ bound, $k \to 0^+$ limit) | `Papers/arxiv_2503_12117/PrototypeBias.lean` | `sinSqPrototype`, `continuousCorrection`, `exactIntegralReal_sinSqPrototype`, `periodicTrapezoidalReal_sinSqPrototype`, `quadratureBiasReal_sinSqPrototype`, `abs_quadratureBiasReal_sinSqPrototype_le_classical`, `tendsto_quadratureBiasReal_sinSqPrototype_zero` |
| Sections 2 & 5.1–5.5 (Theorem 5.1 general RBF bias formula, classical aliasing equivalence, real-valued Hermitian symmetry, $\zeta(s+1)$ and exponential bounds) | `Papers/arxiv_2503_12117/GeneralBias.lean` | `HasAbsConvFourierSeries`, `hasAbsConvFourierSeries_of_unitAddCircle`, `quadratureBias_eq_tsum_complexResonance`, `quadratureBias_eq_tsum_aliasing`, `quadratureBias_eq_tsum_two_mul_re_of_realValued`, `norm_quadratureBias_le_zeta`, `norm_quadratureBias_le_exp` |
| Section 5.6 & Appendix A (2D factorisation, 2D RBF bias & aliasing equivalence, landscape properties, Table 1 Cases 1–3) | `Papers/arxiv_2503_12117/TwoDimExtension.lean` | `complexResonance2D_eq_mul`, `quadratureBias2D_eq_tsum_complexResonance`, `quadratureBias2D_eq_tsum_aliasing`, `appendix_case1_bias`, `appendix_case2_bias_eq_one`, `appendix_case3_bias2D_eq_one` |
| Public Umbrella | `Papers/arxiv_2503_12117.lean` | Exports all modules above in `namespace Papers.arxiv_2503_12117` |

## Source Notes

Three minor statement discrepancies in `arXiv:2503.12117v3` were identified during formalization (the half-integer zeros of $C(m)$ in Section 3.2, the $P \to \infty$ limit of $\tilde{\chi}_P(n/q)$ in the Remark of Section 4.6, and the real-part expansion of $\chi_P^{(2)}(y_1, y_2)$ in the caption of Figure 5); see `## Formalization Notes` for details and formal counterexamples.
