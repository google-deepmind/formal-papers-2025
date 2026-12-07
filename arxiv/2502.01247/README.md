# *Polynomial, trigonometric, and tropical activations* (`arXiv:2502.01247v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, corollaries, and
proofs from Ismail Khalfaoui-Hassani and Stefan Kesselheim, *Polynomial, trigonometric, and
tropical activations* (`arXiv:2502.01247v3`).

## Source & Attribution

- **Title**: *Polynomial, trigonometric, and tropical activations*
- **Author(s)**: Ismail Khalfaoui-Hassani, Stefan Kesselheim
- **Copyright**: Copyright © 2026 Ismail Khalfaoui-Hassani, Stefan Kesselheim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01247 (`arXiv:2502.01247v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2502_01247.lean`](Papers/arxiv_2502_01247/): Top-level umbrella importing all
  modules below.
- [`Papers/arxiv_2502_01247/Basic.lean`](Papers/arxiv_2502_01247/Basic.lean): Section 3.1 variance-preserving
  initialization (`variance_mul_of_indepFun`, `variance_sum_mul_of_indep`, `forwardGain`,
  `backwardGain`) and Appendix B ReLU second-moment and gain calculations (`relu` recalling
  `NeuralNetwork.relu`, `relu_sq_integral_gaussianReal`, `deriv_relu_sq_integral_gaussianReal`,
  `forwardGain_relu_gaussianReal`, `backwardGain_relu_gaussianReal`).
- [`Papers/arxiv_2502_01247/Hermite.lean`](Papers/arxiv_2502_01247/Hermite.lean): Sections 3.2 and 3.5 and Appendix C —
  Rodrigues equivalence (`hermite_eq_rodrigues`), three-term recurrence
  (`hermite_three_term_recurrence`), explicit formula (`hermite_div_factorial_eq_sum`), Gaussian
  orthogonality, `hermiteActivation`, forward/backward second moments, repaired non-Lipschitz
  analysis (`not_lipschitz_hermiteActivation`, `hermite_lip_remark_counterexample`), gain equality
  (`hermite_moments_eq_iff`), `hermite_variance_preserving`, `tendsto_hermiteNormCoeff_gains`,
  and all-ones limit (`tendsto_hermiteAllOnesNorm_gains`).
- [`Papers/arxiv_2502_01247/Fourier.lean`](Papers/arxiv_2502_01247/Fourier.lean): Sections 3.3 and 3.5 and Appendix D —
  `fourierActivation`, `fourierActivationScaled_eq_trigPartialSum`, amplitude-phase equivalence
  (`fourierActivationAmpPhase_eq_fourierActivation`, `fourierActivationAmpPhase_normCoeff_gains`),
  trigonometric orthogonality (`integral_cos_mul_cos_Icc_nat`, `integral_sin_mul_sin_Icc_nat`),
  forward/backward second moments, repaired `√2` Lipschitz bound (`abs_deriv_fourierActivation_le`,
  `lipschitzWith_fourierActivation`), gain equality (`fourier_moments_eq_iff`),
  `fourier_variance_preserving`, modified Bessel `I₀(2)` limit (`tendsto_fourierNormCoeff_moments`,
  `tendsto_fourierNormCoeff_gains`, `tendsto_fourierAllOnesNorm_gains`), and `U(-√3, √3)`
  rescaling analysis, together with compiled counterexamples for identified source discrepancies.
- [`Papers/arxiv_2502_01247/Tropical.lean`](Papers/arxiv_2502_01247/Tropical.lean): Section 3.4 and Appendices E and H —
  `MaxTropical`/`MinTropical` semiring correspondence, `tropicalPolynomial`, real-exponent
  `tropicalRealPolynomial` (`convexOn_tropicalRealPolynomial`, `continuous_tropicalRealPolynomial`,
  `tropicalPolynomial_eq_tropicalRealPolynomial`), Fenchel–Legendre conjugate and biconjugate
  epigraph hull via `TauCeti.fenchelConjugate` (`fenchelConjugate_tropicalCoeffFun`,
  `biconjugate_tropicalCoeffFun_properties`), scaled tropical convergence to `√2 * relu` with
  unitary limit gains (`scaledTropicalActivation_ones_eq`,
  `tendsto_forwardGain_scaledTropicalActivation_ones`,
  `backwardGain_scaledTropicalActivation_ones`, `forwardGain_sqrt_two_mul_relu`,
  `backwardGain_sqrt_two_mul_relu`), and tropical rational activations / Laurent
  interpolation (`tropicalQuot`, `tropicalRational`, `continuous_tropicalRational_realPolynomial`,
  `tropicalLaurentHalfSq_le_sq_div_two`).
- [`Papers/arxiv_2502_01247/PolynomialNetworks.lean`](Papers/arxiv_2502_01247/PolynomialNetworks.lean): Appendices F and J
  — multivariate polynomial mappings (`IsPolynomialMapping`, `IsPolynomialMappingOfDegree`), MLP
  degree bounds via `TauCeti.Neuromanifold.MLPSpec` (`mlp_polynomial_realization_degree_le`,
  `mlp_polynomial_realization_degree_le_of_pos`, `prop_mapping_layer_indexing_counterexample`),
  3-layer collapse (`mlp_collapse_three_layer`), exponential degree growth
  (`mlp_exponential_degree_growth`), monomial dimension count via
  `TauCeti.finrank_restrictTotalDegree` (`monomial_count_restrictTotalDegree`), unconditional
  Kolmogorov–Arnold representation theorem (`kolmogorov_arnold_representation`,
  `kolmogorov_arnold_representation_unitCube`), and Liu-style KAN layers (`silu` recalling
  `Real.silu`, `kanLiuLayer`, `kanLiuLayer_eq_scaledKANLayer_eval` using `BSpline.basis` and
  `NeuralNetwork.ScaledKANLayer`).

## Formalization Notes

### Verified Discrepancies and Sharp Repairs (`arXiv:2502.01247v3`)

This note records verified mathematical discrepancies found during the Lean 4 formalization of
Ismail Khalfaoui-Hassani and Stefan Kesselheim, *Polynomial, trigonometric, and tropical
activations* (`arXiv:2502.01247v3`, `iclr2026_conference.tex`).
(Note: compared with `v1`, the `v3` manuscript added the `1/2` factor in `prop:fourier_equality`
and included `b_k = 1` in `thm:fourier` and `coro:fourier`, resolving those two earlier
discrepancies.) Each remaining item below has a compiling Lean 4 counterexample and a repaired
formalization in the corresponding module.

1. **Max-tropical additive identity (Section 3.4, `iclr2026_conference.tex:303`)**
   - *Source claim*: Defines the max-tropical semiring as
     $\mathbb{T} = (\mathbb{R} \cup \{+\infty\}, \max, +)$.
   - *Discrepancy*: Under addition $\oplus = \max$, the additive identity is $-\infty$ (satisfies
     $\max(x, -\infty) = x$), whereas $+\infty$ satisfies $\max(0, +\infty) = +\infty \neq 0$ and is
     instead the additive identity of the min-tropical semiring $(\mathbb{R} \cup \{+\infty\}, \min, +)$.
   - *Formal witness & repair*: `Papers.arxiv_2502_01247.maxTropical_zero_eq_bot`,
     `minTropical_zero_eq_top`, and `max_withTop_top_ne_zero` in
     [`Tropical.lean`](Papers/arxiv_2502_01247/Tropical.lean).

2. **Missing coefficient hypothesis for unboundedness of $F'$ in Hermite activations (Appendix C,
   Remark `remark:hermite_lip`, `iclr2026_conference.tex:832–835`)**
   - *Source claim*: States that for all $n > 2$, $F'$ is unbounded with $\lim_{x \to \infty} F'(x) = +\infty$.
   - *Discrepancy*: Without hypotheses on the coefficients $a_k$, $F'$ need not diverge to $+\infty$
     or even be unbounded: for $n = 3$ and $a_k = 0$ for all $k$, $F' \equiv 0$ is $0$-Lipschitz; for
     $a_3 = -1$ and $a_0 = a_1 = a_2 = 0$, $F'(x) = -\frac{1}{2}(x^2 - 1) \to -\infty$ as $x \to +\infty$.
   - *Formal witness & repair*: `Papers.arxiv_2502_01247.hermite_lip_remark_counterexample`,
     repaired under $a_n > 0$ (`tendsto_deriv_hermiteActivation_atTop_of_pos`) and under
     $\exists k \in [2, n], a_k \neq 0$ (`not_lipschitz_hermiteActivation`) in
     [`Hermite.lean`](Papers/arxiv_2502_01247/Hermite.lean).

3. **Domain quantifier in trigonometric orthogonality (Appendix D, Property `property:fourier_ortho`,
   `iclr2026_conference.tex:897–908`)**
   - *Source claim*: States for all $(m, n) \in \mathbb{Z}^2$ that
     $\int_{-\pi}^{\pi} \cos(mx)\cos(nx)\,dx = \pi \delta_{nm}$ and
     $\int_{-\pi}^{\pi} \sin(mx)\sin(nx)\,dx = \pi \delta_{nm}$.
   - *Discrepancy*: Fails at $m = n = 0$ ($\int_{-\pi}^\pi \cos^2(0)\,dx = 2\pi \neq \pi$ and
     $\int_{-\pi}^\pi \sin^2(0)\,dx = 0 \neq \pi$) and at $(m, n) = (-1, 1)$
     ($\int_{-\pi}^\pi \cos(-x)\cos(x)\,dx = \pi \neq 0$ and
     $\int_{-\pi}^\pi \sin(-x)\sin(x)\,dx = -\pi \neq 0$). It holds on positive integers
     $m, n \in \mathbb{N}^*$.
   - *Formal witness & repair*: `Papers.arxiv_2502_01247.fourier_ortho_counterexample_zero`,
     `fourier_ortho_counterexample_neg`, `integral_cos_mul_cos_Icc_nat`, and
     `integral_sin_mul_sin_Icc_nat` in [`Fourier.lean`](Papers/arxiv_2502_01247/Fourier.lean).

4. **Missing $\sqrt{2}$ factor in the Fourier derivative / Lipschitz bound (Appendix D, Remark,
   `iclr2026_conference.tex:956–962`)**
   - *Source claim*: States $|F'(x)| \le \max_{1 \le k \le n}(|a_k|, |b_k|) \sum_{k=1}^n \frac{1}{(k-1)!} \le e \max_{1 \le k \le n}(|a_k|, |b_k|)$.
   - *Discrepancy*: Each summand $|-a_k \sin(kx) + b_k \cos(kx)|$ can reach $\sqrt{a_k^2 + b_k^2} \le \sqrt{2} \max(|a_k|, |b_k|)$, not $\max(|a_k|, |b_k|)$. For $n = 1, a_1 = -1, b_1 = 1$, at $x = \pi/4$ one gets $|F'(\pi/4)| = \sqrt{2} > 1$; for $n = 3$ with $\max(|a_k|, |b_k|) = 1$ one gets $|F'(\pi/4)| = 1 + \frac{3}{2}\sqrt{2} > e$.
   - *Formal witness & repair*: `Papers.arxiv_2502_01247.fourier_lip_counterexample` and
     `fourier_lip_counterexample_exp`; sharp repaired bound `abs_deriv_fourierActivation_le` and
     `lipschitzWith_fourierActivation` in [`Fourier.lean`](Papers/arxiv_2502_01247/Fourier.lean).

5. **Variance factor $\operatorname{Var}[\mathcal{U}(-\pi, \pi)] = \pi^2/3$ in Theorem `thm:fourier`
   and Corollary `coro:fourier` (Section 3.3, `iclr2026_conference.tex:276–297`)**
   - *Source claim*: Under the standing assumption $x \sim \mathcal{U}(-\pi, \pi)$ (`L264`), states
     that with $a_k = b_k = 1$ ($1 \le k \le n$) and $a_0 = \sqrt{1 - (n!)^{-2}}$, the forward and
     backward gains equal $\left(\sum_{k=0}^{n-1} (k!)^{-2}\right)^{-1}$ (and converge to $1$ when
     divided by $\sqrt{I_0(2)}$).
   - *Discrepancy*: Because $\operatorname{Var}[\mathcal{U}(-\pi, \pi)] = \pi^2 / 3 \neq 1$, the
     equalized literal gains $\alpha = \alpha'$ under $\mathcal{U}(-\pi, \pi)$ carry the factor
     $\pi^2 / 3$ (converging to $\pi^2 / 3 \neq 1$ under $I_0(2)^{-1/2}$ normalization), while the
     reciprocal second moments $\mathbb{E}[F(x)^2]^{-1} = \mathbb{E}[F'(x)^2]^{-1}$ equal
     $\left(\sum_{k=0}^{n-1} (k!)^{-2}\right)^{-1}$ (and converge to $1$).
   - *Formal witness & repair*: `Papers.arxiv_2502_01247.fourier_uniform_pi_gain_counterexample`,
     `fourier_moments_eq_sum`, `fourier_variance_preserving`, `tendsto_fourierNormCoeff_moments`,
     and `tendsto_fourierNormCoeff_gains` in [`Fourier.lean`](Papers/arxiv_2502_01247/Fourier.lean).

6. **Scaling factor in backward moment under $\mathcal{U}(-\sqrt{3}, \sqrt{3})$ rescaling (Appendix D,
   Remark `eq:fourier_final`, `iclr2026_conference.tex:990–998`)**
   - *Source claim*: After rescaling frequencies to $k \frac{\pi}{\sqrt{3}} x$ for
     $x \sim \mathcal{U}(-\sqrt{3}, \sqrt{3})$, states that the second-moment calculation stays the
     same except for a factor $\frac{\pi}{\sqrt{3}}$.
   - *Discrepancy*: Differentiating $\cos(k \frac{\pi}{\sqrt{3}} x)$ and $\sin(k \frac{\pi}{\sqrt{3}} x)$
     brings out $\frac{\pi}{\sqrt{3}}$, so squaring introduces $(\pi/\sqrt{3})^2 = \pi^2/3$ (not
     $\pi/\sqrt{3}$) in the backward second moment while leaving the forward second moment unchanged.
     Consequently, for $n = 1$ with $a_0 = 0, a_1 = b_1 = 1$, $\mathbb{E}[F(x)^2] = 1$ whereas
     $\mathbb{E}[F'(x)^2] = \pi^2/3$, giving `forwardGain = 1 ≠ 3 / π² = backwardGain`.
   - *Formal witness & repair*: `Papers.arxiv_2502_01247.fourier_scaled_sqrt_three_counterexample`,
     `fourierActivationScaled_sq_integral`, and `deriv_fourierActivationScaled_sq_integral` in
     [`Fourier.lean`](Papers/arxiv_2502_01247/Fourier.lean).

7. **Layer-count indexing mismatch in deep polynomial MLP degree bound (Appendix F, Definition and
   Proposition `prop:mapping`, `iclr2026_conference.tex:1046–1072`)**
   - *Source claim*: Defines an $L$-layer network at line 1049 with $L$ affine maps and $L - 1$
     activations ($W_L \sigma(\dots \sigma(W_1 x + b_1)\dots) + b_L$), then proves a degree bound of
     $d^L$ using base case $L = 1$ at line 1063 written with $2$ affine maps and $1$ activation
     ($W_1 \sigma(W_0 x + b_0) + b_1$).
   - *Discrepancy*: Under the literal line-1049 $L$-affine / $(L - 1)$-activation definition, an
     $L = 1$ network with degree-$0$ (constant) activation has $0$ activations and realizes an affine
     map $x \mapsto W_1 x + b_1$, which can have total degree $1 > 0^1 = 0$. The sharp bound for the
     $L$-affine definition is $d^{L-1}$ (which is $\le d^L$ whenever $d \ge 1$ or $L \ge 2$), while
     the $d^L$ bound holds unconditionally under the $L$-hidden-activation / $(L + 1)$-affine indexing
     of the proof.
   - *Formal witness & repair*: `Papers.arxiv_2502_01247.prop_mapping_layer_indexing_counterexample`,
     `mlp_polynomial_realization_degree_le_of_pos`, and `mlp_polynomial_realization_degree_le` in
     [`PolynomialNetworks.lean`](Papers/arxiv_2502_01247/PolynomialNetworks.lean).
