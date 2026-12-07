# Szegő-Type Limit Theorem in the Drury-Arveson space (`arXiv:2508.00708v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to compiled statements in `main.tex` (`arXiv:2508.00708v1`).

### 1. Normalization exponent, positivity hypothesis, and domain in Corollary 3.10

- **Source location**: `arXiv:2508.00708v1`, Section 3, Corollary 3.10 (`main.tex:505–510`, p. 11).
- **Statement in source**: For any Toeplitz-like operator $T \in \mathcal{T}_d$ with continuous symbol $\phi$,
  $$\lim_{N \to \infty} \det(T_N)^{1/N} = \exp\left(\int_{\mathbb{T}} \log(\phi)\,dm\right).$$
- **Note**:
  1. **Normalization exponent**: The finite-section operator $T_N = P_N T P_N|_{H_N}$ acts on $H_N = \mathrm{span}\{e_w : |w| \le N\}$, which has dimension $d_N = \dim H_N = \binom{N+d}{d}$ rather than $N$. For $d = 2$ and the positive Toeplitz-like operator $T = 2I \in \mathcal{T}_2$ (which has constant positive symbol $\phi = 2$), $\det(T_N) = 2^{d_N} = 2^{\binom{N+2}{2}}$, so $\det(T_N)^{1/N} = 2^{(N+1)(N+2)/(2N)} \to +\infty$ as $N \to \infty$, whereas $\exp\left(\int_{\partial\mathbb{B}_2} \log\phi\,d\sigma\right) = 2$.
  2. **Uniform positivity**: Without assuming $T \ge cI$ for some $c > 0$, $\det(T_N)$ can vanish identically (e.g., $T = 0 \in \mathcal{T}_d$, or even $T = I - P_0 \in \mathcal{T}_d$ which satisfies $T \ge 0$ and $\pi(T) = 1 > 0$) and $\log\phi$ need not be real-valued or integrable.
  3. **Domain of integration**: In dimension $d \ge 1$, the continuous symbol $\phi = \pi(T)$ is defined on the unit sphere $\partial\mathbb{B}_d$ equipped with normalized surface measure $d\sigma$ (which coincides with the unit circle $(\mathbb{T}, dm)$ only when $d = 1$).
- **Lean counterexamples & adjusted formulation** ([Errata.lean](Papers/arxiv_2508_00708/Errata.lean)):
  - `corollary_3_10_counterexample_exponent` ($d = 2$, $T = 2I \in \mathcal{T}_2$).
  - `corollary_3_10_counterexample_nonpositive` ($T = 0 \in \mathcal{T}_d$).
  - `corollary_3_10_repaired`: for $d \ge 1$ and any uniformly positive Toeplitz-like operator $T \in \mathcal{T}_d$ ($T \ge cI$ with $c > 0$),
    $$\lim_{N \to \infty} (\det T_N)^{1/d_N} = \exp\left(\int_{\partial\mathbb{B}_d} \log(\mathrm{Re}\,\phi(z))\,d\sigma(z)\right).$$

### 2. Support of finite-section eigenvalues vs. range $[a, b]$ in Theorem 1.1

- **Source location**: `arXiv:2508.00708v1`, Section 1, Theorem 1.1 (`main.tex:121–127`, p. 2).
- **Statement in source**: For a positive operator $T \in \mathcal{T}_d$ with continuous symbol $\phi$ and $[a, b]$ the range of $\phi$, for a continuous function $f$ on $[a, b]$,
  $$\lim_{N \to \infty} \frac{1}{d_N} \sum_{i=1}^{d_N} f(\lambda_i) = \lim_{N \to \infty} \int_a^b f\,d\mu_T^N = \int_{\partial\mathbb{B}_d} f \circ \phi\,d\sigma.$$
- **Note**: Unlike pure Toeplitz operators $T_\phi$, a positive Toeplitz-like operator $T = T_\phi + K \in \mathcal{T}_d$ ($K \in \mathcal{K}(H_d^2)$) can have finite-section eigenvalues $\lambda_i$ outside the range $[a, b]$ of $\phi = \pi(T)$, so $\mu_T^N$ need not be supported in $[a, b]$ and restricting the integral to $[a, b]$ loses mass (whereas $\frac{1}{d_N} \sum_{i=1}^{d_N} f(\lambda_i) = \int_{\mathbb{R}} f\,d\mu_T^N$ integrates over $\mathbb{R}$). Specifically, for $d = 1$ and the rank-one projection $T = P_0 \in \mathcal{T}_1$ onto $\mathbb{C} e_0$, $T$ is positive and compact so $\phi = \pi(P_0) = 0$ with range $[a, b] = [0, 0]$, yet for every $N \ge 0$ the compression $P_N P_0 P_N|_{H_N}$ has eigenvalue $\lambda_1 = 1 \notin [0, 0]$ with multiplicity $1$, so $\mu_T^N([0, 0]) = \frac{N}{N+1} < 1$ for every $N \ge 0$.
- **Counterexample and formalization**:
  - `theorem_1_1_range_counterexample` in [Errata.lean](Papers/arxiv_2508_00708/Errata.lean) ($d = 1$, $T = P_0 \in \mathcal{T}_1$).
  - `tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral` in [MainTheorem.lean](Papers/arxiv_2508_00708/MainTheorem.lean): taking $g \in C(\mathbb{R}, \mathbb{R})$ and integrating over $\mathbb{R}$ gives $\lim_{N \to \infty} \int_{\mathbb{R}} g\,d\mu_T^N = \int_{\partial\mathbb{B}_d} (g \circ \phi)\,d\sigma$.

### 3. Shift weight denominator in the weighted Bergman extension (Section 3)

- **Source location**: `arXiv:2508.00708v1`, Section 3, unnumbered weighted Bergman extension (`main.tex:536–540`, p. 11).
- **Statement in source**: With the orthonormal basis $e_m^\alpha(z) = \sqrt{\frac{\Gamma(d + |m| + \alpha + 1)}{m!\,\Gamma(d + \alpha + 1)}}\,z^m$ of $A_\alpha^2(\mathbb{B}_d)$ ($\alpha > -1$), the source prints the shift matrix entry $S_i^\alpha e_m^\alpha = \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 2}}\,e_{m'}^\alpha$ (and the corresponding asymptotic ratio).
- **Note**: Since $\Gamma(d + |m'| + \alpha + 1) = \Gamma(d + |m| + \alpha + 2) = (d + |m| + \alpha + 1)\,\Gamma(d + |m| + \alpha + 1)$ and $m'! = (m_i + 1)\,m!$ for $m' = m + \epsilon_i$, multiplication by $z_i$ actually gives
  $$S_i^\alpha e_m^\alpha = \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}\,e_{m'}^\alpha,$$
  whereas $d + |m| + \alpha + 2$ corresponds to parameter $\alpha + 1$. The asymptotic ratio $\sqrt{\frac{d + |m| + \alpha + 1}{|m| + 1}} \to 1$ and the compact perturbation factorization $S_i^\alpha = S_i(I + K_{i,\alpha})$ hold unchanged; [WeightedBergman.lean](Papers/arxiv_2508_00708/WeightedBergman.lean) formalizes the exact denominator $d + |m| + \alpha + 1$ directly from coordinate multiplication $(S_i^\alpha f)(z) = z_i f(z)$ and provides the explicit witness `bergmanShift_denominator_witness` on $d = 1, \alpha = 0, m = 0$.

## Source & Attribution

- **Title**: *Szegő-Type Limit Theorem in the Drury-Arveson space*
- **Author(s)**: Arya Gayathri Memana
- **Copyright**: Copyright © 2025 Arya Gayathri Memana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00708 (`arXiv:2508.00708v1`); arXiv `math.FA` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and proof arguments in the compiled text of `arXiv:2508.00708v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Drury–Arveson space & Toeplitz $C^*$-algebra (Sections 1–2)**: Holomorphic Drury–Arveson reproducing kernel Hilbert space $H_d^2$ on $\mathbb{B}_d$ with reproducing kernel $K(z, w) = (1 - \langle z, w \rangle)^{-1}$, canonical weighted-monomial orthonormal basis $e_w(z) = \sqrt{\frac{|w|!}{w!}}\,z^w$, coordinate-multiplication shifts $(S_i f)(z) = z_i f(z)$ and multi-index shifts $S^\alpha$, Toeplitz $C^*$-algebra $\mathcal{T}_d = C^*(1, S_1, \dots, S_d)$ (Definitions 2.1–2.2), containment $\mathcal{K}(H_d^2) \subseteq \mathcal{T}_d$, Arveson's short exact sequence $0 \to \mathcal{K}(H_d^2) \to \mathcal{T}_d \xrightarrow{\pi} C(\partial\mathbb{B}_d, \mathbb{C}) \to 0$ (Theorem 2.3), polynomial-plus-compact density (Remark 1), and the continuous symbol $\pi(T)$ (Definition 2.4).
- **Følner sequences & Bédos's Szegő pair criterion (Section 2)**: Bédos's commutator trace lemma (Lemma 2.5), Szegő pairs (Definition 2.6), and characterization of Szegő pairs $(\{P_N\}, \chi)$ via trace convergence and the Følner condition (Theorem 2.7).
- **Main Szegő-type limit theorem & weighted Bergman extension (Sections 1 & 3)**:
  - Følner property of the degree projections $P_N$ onto $H_N = \mathrm{span}\{e_w : |w| \le N\}$ for $\mathcal{T}_d$ (Proposition 3.1).
  - Normalized trace asymptotics $\lim_{N \to \infty} \chi_N(K) = 0$ for compact $K$ (Proposition 3.3), $\chi_N((S^\alpha)^* S^\beta) = 0$ for $\alpha \ne \beta$ (Proposition 3.4), multi-dimensional Chu–Vandermonde identities (Lemmas 3.5 and 3.6), $\lim_{N \to \infty} \chi_N((S^\alpha)^* S^\alpha) = \frac{(d-1)!\,\alpha!}{(d-1+|\alpha|)!}$ (Proposition 3.7), polynomial-plus-compact trace integrals over $(\partial\mathbb{B}_d, \sigma)$ (Corollary 3.8), and weak$^*$ convergence $\lim_{N \to \infty} \chi_N(T) = \int_{\partial\mathbb{B}_d} \pi(T)\,d\sigma$ (Proposition 3.9).
  - Szegő-type limit theorem (Theorem 1.1): $(\{P_N\}, \chi)$ is a Szegő pair for $\mathcal{T}_d$, and for every positive Toeplitz-like operator $T \in \mathcal{T}_d$ and $g \in C(\mathbb{R}, \mathbb{R})$,
    $$\lim_{N \to \infty} \int_{\mathbb{R}} g\, d\mu_T^N = \int_{\partial\mathbb{B}_d} (g \circ \pi(T))\, d\sigma.$$
  - Extension to weighted Bergman spaces $A_\alpha^2(\mathbb{B}_d) = L^2(\mathbb{B}_d, d\nu_\alpha) \cap \mathcal{H}(\mathbb{B}_d)$ ($\alpha > -1$) with reproducing kernel $K^\alpha(z, w) = (1 - \langle z, w \rangle)^{-(d+1+\alpha)}$, coordinate-multiplication shifts $(S_i^\alpha f)(z) = z_i f(z)$, unitary equivalence $U_\alpha : A_\alpha^2(\mathbb{B}_d) \xrightarrow{\sim} H_d^2$, compact perturbation factorization $S_i^\alpha = S_i(I + K_i)$, subalgebra inclusion $\tau_d^\alpha \subseteq \mathcal{T}_d$, and the Szegő-type limit theorem directly on $A_\alpha^2(\mathbb{B}_d)$ (Section 3).
- **Formalization notes & adjusted formulations**: Adjustments for `arXiv:2508.00708v1` (the integration interval $[a, b]$ in Theorem 1.1, the normalization exponent/positivity hypothesis/domain in Corollary 3.10, and the shift weight denominator $d + |m| + \alpha + 1$ in the weighted Bergman extension) are documented in `## Formalization Notes`, with counterexamples and corrected formulations in [Errata.lean](Papers/arxiv_2508_00708/Errata.lean) and [WeightedBergman.lean](Papers/arxiv_2508_00708/WeightedBergman.lean).

## Section-to-Module Mapping

| Source Location (`arXiv:2508.00708v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 3, Lemmas 3.5–3.6 (Chu–Vandermonde identities) | [Combinatorics.lean](Papers/arxiv_2508_00708/Combinatorics.lean) | `chuVandermonde_two`, `chuVandermonde_multi`, `folner_ratio_tendsto_zero`, `trace_shift_diag_ratio_tendsto` |
| Sections 1–3, Definitions 2.1, 2.2, & 3.2, Remark 2 | [DruryArveson.lean](Papers/arxiv_2508_00708/DruryArveson.lean) | `DruryArvesonSpace`, `druryArveson_reproducing_kernel`, `daBasis`, `daShift`, `daShift_apply_ball`, `daShiftMulti`, `toeplitzCStarAlgebra`, `degreeSubspace`, `degreeProj`, `chiN` |
| Section 3, Rudin Propositions 1.4.8–1.4.9 | [SphericalIntegral.lean](Papers/arxiv_2508_00708/SphericalIntegral.lean) | `ComplexBallBoundary`, `sphereMeasure`, `sphereMonomial`, `integral_sphere_conj_monomial_mul_monomial_eq_zero`, `integral_sphere_norm_monomial_sq` |
| Section 2, Calkin commutativity & boundary states (Theorem 2.3, Remark 1) | [CalkinCommutators.lean](Papers/arxiv_2508_00708/CalkinCommutators.lean) | `commutator_daShift_star_mem_compactTwoSidedIdeal`, `calkinToeplitzSubalgebra`, `calkinToeplitzSubalgebra_mul_comm`, `radialStateVec` |
| Section 2, Gelfand identification of $\mathcal{T}_d / \mathcal{K}(H_d^2)$ | [CalkinSymbol.lean](Papers/arxiv_2508_00708/CalkinSymbol.lean) | `calkinToeplitzStarAlgEquiv`, `calkinToeplitzStarAlgEquiv_calkinShift` |
| Section 2, Theorem 2.3, Remark 1, Definition 2.4 | [ArvesonExtension.lean](Papers/arxiv_2508_00708/ArvesonExtension.lean) | `arvesonSymbolHom`, `arvesonSymbolHom_surjective`, `ker_arvesonSymbolHom`, `dense_span_shiftStar_mul_shift_add_compact`, `continuousSymbol` |
| Section 2, Lemma 2.5, Definition 2.6, & Theorem 2.7 (Bédos) | [FolnerSzego.lean](Papers/arxiv_2508_00708/FolnerSzego.lean) | `IsFolnerSequence`, `empiricalSpectralMeasure`, `gnsSpectralMeasure`, `IsSzegoPair`, `isSzegoPair_iff` |
| Section 3, Propositions 3.1, 3.3, 3.4, 3.7, 3.9, Corollary 3.8, & Theorem 1.1 | [MainTheorem.lean](Papers/arxiv_2508_00708/MainTheorem.lean) | `isFolnerSequence_degreeSubspace_toeplitzCStarAlgebra`, `tendsto_chiN_of_mem_compactTwoSidedIdeal`, `tendsto_chiN_star_daShiftMulti_mul_self`, `toeplitzLimitState`, `isSzegoPair_degreeSubspace_toeplitzCStarAlgebra`, `tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral` |
| Section 3, Weighted Bergman spaces $A_\alpha^2(\mathbb{B}_d)$ ($\alpha > -1$) | [WeightedBergman.lean](Papers/arxiv_2508_00708/WeightedBergman.lean) | `bergmanMeasure`, `WeightedBergmanSpace`, `bergmanKernelVec_representative`, `bergmanShiftOp`, `bergmanToDruryArveson`, `bergmanShift`, `bergmanPerturbation_mem_compactTwoSidedIdeal`, `bergmanShift_eq_daShift_mul_one_add_compact`, `bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra`, `bergmanToeplitzOpCStarAlgebra`, `tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz`, `tendsto_integral_empiricalSpectralMeasure_bergmanToeplitzOp`, `bergmanShift_denominator_witness` |
| Section 1 Theorem 1.1 & Section 3 Corollary 3.10 | [Errata.lean](Papers/arxiv_2508_00708/Errata.lean) | `corollary_3_10_counterexample_exponent`, `corollary_3_10_counterexample_nonpositive`, `corollary_3_10_repaired`, `theorem_1_1_range_counterexample` |
