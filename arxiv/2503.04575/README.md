# On Approximate Representation of Fractional Brownian Motion (`arXiv:2503.04575v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Konstantin A. Rybakov's paper *On Approximate Representation of Fractional Brownian Motion* (`arXiv:2503.04575v3`, `Rybakov_arXiv_v3.tex`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`, Konstantin A. Rybakov, *On Approximate Representation of Fractional Brownian Motion*) during formalization in Lean 4.

### 1. Missing $1 / \Gamma(H + 1/2)$ Prefactor in the Formula for $k_H(t, \tau)$

- **Source location**: `Rybakov_arXiv_v3.tex`, Section 2 (*The Problem Statement*), display equation at line 106.
- **Note**: Line 106 writes the Decreusefond–Üstünel Volterra kernel as
  $$k_H(t, \tau) = a_H (t - \tau)^{H - 1/2} \, {}_2F_1\!\left(\frac{1}{2} - H, H - \frac{1}{2}, H + \frac{1}{2}, 1 - \frac{t}{\tau}\right) 1(t - \tau),$$
  omitting the normalizing factor $1 / \Gamma(H + 1/2)$. Without this factor, the formula disagrees with the operator factorization in Section 3 (Equation (7), lines 155–160, where $\mathcal{J}_{0+}^{2H}$ and $\mathcal{J}_{0+}^{1/2-H}$ supply $1 / (\Gamma(2H)\Gamma(1/2-H))$, which reduces via Pfaff's transformation to $1 / \Gamma(H + 1/2)$), as well as with the covariance identity $R_H(t, \tau) = \int_0^T k_H(t, \theta) k_H(\tau, \theta)\,d\theta$ (line 125) and the squared $L^2(\mathds{T}^2)$ norm $\|k_H\|_{L^2(\mathds{T}^2)}^2 = T^{2H+1}/(2H+1)$ (Equation (4), line 133).
- **Counterexample**: Defining $k_H^{\mathrm{lit}}(t, \tau)$ literally without $1 / \Gamma(H + 1/2)$ (`fbmKernelLiteral` in [`FractionalKernel.lean`](Papers/arxiv_2503_04575/FractionalKernel.lean)), for $H = 1/4$ and $T = 1$ we have
  $$\iint_{[0, 1]^2} k_{1/4}^{\mathrm{lit}}(t, \tau)^2 \, dt \, d\tau = \Gamma(3/4)^2 \cdot \frac{2}{3} \neq \frac{2}{3} = \frac{1^{2(1/4)+1}}{2(1/4)+1},$$
  formalized in `integral_sq_fbmKernelLiteral_ne` ([`KernelNorm.lean`](Papers/arxiv_2503_04575/KernelNorm.lean)).
- **Resolution**: [`FractionalKernel.lean`](Papers/arxiv_2503_04575/FractionalKernel.lean) defines `fbmKernel` with the required $1 / \Gamma(H + 1/2)$ prefactor:
  $$k_H(t, \tau) = \frac{a_H}{\Gamma(H + 1/2)} (t - \tau)^{H - 1/2} \, {}_2F_1\!\left(\frac{1}{2} - H, H - \frac{1}{2}, H + \frac{1}{2}, 1 - \frac{t}{\tau}\right) 1(t - \tau),$$
  under which the operator factorization (`fbmKernelOp_eq_fbmFactoredOp`), covariance identity (`integral_Icc_fbmKernel_mul_eq_fbmCov`), squared norm (`integral_sq_fbmKernel_Icc_prod`), and Theorem 1 (`fbmKernelMatrix_eq_sum`, `fbmKernelMatrix_eq_expanded`) hold identically.

### 2. Repeated Time Variable in the 2D Legendre Series Expansion of $k_H(t, \tau)$

- **Source location**: `Rybakov_arXiv_v3.tex`, Section 4 (*The Main Result*), Remark 2, line 403.
- **Note**: In the inline display for the 2D $L^2(\mathds{T}^2)$ expansion of $k_H(t, \tau)$, the second basis function is printed as $\hat{P}(j, t)$ instead of $\hat{P}(j, \tau)$. Evaluating both basis factors at $t$ omits the $\tau$-dependence of the kernel.
- **Resolution**: In accordance with Equation (5) (Section 2, line 138), [`ApproxFBM.lean`](Papers/arxiv_2503_04575/ApproxFBM.lean) formalizes the 2D expansion (`hasSum_fbmKernelProdLp`) using the tensor-product Hilbert basis `hatLegendreProdHilbertBasis T hT (i, j)`, whose representative is $(t, \tau) \mapsto \hat{P}(i, t)\,\hat{P}(j, \tau)$.

### 3. Universal Strict Inequality $\bar{K}^H \neq \tilde{K}^H$ and $\varepsilon^* > \varepsilon$ for $H \neq 1/2$

- **Source location**: `Rybakov_arXiv_v3.tex`, Section 5 (*Approximate Representation of Fractional Brownian Motion*), lines 444 and 509.
- **Note**: Line 444 asserts unconditionally that $\bar{K}^H \neq \tilde{K}^H$ for all $H \neq 1/2$, and line 509 similarly states that $\varepsilon^* > \varepsilon$ except at $H = 1/2$. While this holds generically (e.g., at $(H, L) = (1/4, 1)$ for every $T > 0$), it fails in the degenerate case $L = 0$ (empty $0 \times 0$ matrices) and also fails at $L = 1$ for an interior Hurst parameter $H_0 \in (0, 1/2)$. Specifically, for $L = 1$ and $H \in (0, 1/2)$, the $(0, 0)$ entry equality $\tilde{K}_{00}^H = (\tilde{K}_A^H)_{00} = \bar{K}_{00}^H$ reduces to $\Gamma(2H + 2)\,\Gamma(5/2 - H)^2 = H + 3/2$; at $H = 0$ the left-hand side is $9\pi / 16 > 3/2$, while at $H = 1/4$ it is $< 7/4$, so by the intermediate value theorem there exists $H_0 \in (0, 1/4)$ (with $H_0 \neq 1/2$) where $\bar{K}^{H_0} = \tilde{K}^{H_0} = \tilde{K}_A^{H_0}$ and $\varepsilon^*(H_0, T, 1) = \varepsilon_A^*(H_0, T, 1) = \varepsilon(H_0, T, 1)$ for all $T > 0$.
- **Counterexamples**: [`TruncatedMatrices.lean`](Papers/arxiv_2503_04575/TruncatedMatrices.lean) proves `approxKernelMatrix_eq_truncMatrix_zero` ($L = 0$) and `exists_approxKernelMatrix_eq_truncMatrix_of_ne_half` ($L = 1$, $H_0 \in (0, 1/2)$), and [`ApproxFBM.lean`](Papers/arxiv_2503_04575/ApproxFBM.lean) proves `exists_fbmApproxMSEStar_eq_fbmApproxMSE_of_ne_half` ($\varepsilon^* = \varepsilon_A^* = \varepsilon$ at $H_0 \neq 1/2$).
- **Resolution**: [`ApproxFBM.lean`](Papers/arxiv_2503_04575/ApproxFBM.lean) proves the exact comparison $\varepsilon^* = \varepsilon + \|\bar{K}^H - \tilde{K}^H\|^2$ (`fbmApproxMSEStar_eq_add`) and the resulting non-strict bound $\varepsilon \le \varepsilon^*$ (`fbmApproxMSE_le_fbmApproxMSEStar`), together with the sharp equivalences $\varepsilon < \varepsilon^* \iff \tilde{K}^H \neq \bar{K}^H$ (`fbmApproxMSE_lt_fbmApproxMSEStar_iff`) and $\varepsilon^* = \varepsilon \iff \tilde{K}^H = \bar{K}^H$ (`fbmApproxMSEStar_eq_fbmApproxMSE_iff`), equality at $H = 1/2$ (`fbmApproxMSEStar_half_eq`), and strict-inequality witnesses at $(H, L) = (1/4, 1)$ for all $T > 0$ (`fbmApproxMSE_lt_fbmApproxMSEStar_witness`, `fbmApproxMSE_lt_fbmApproxMSEStar_witness_of_pos`).

## Source & Attribution

- **Title**: *On Approximate Representation of Fractional Brownian Motion*
- **Author(s)**: Konstantin A. Rybakov
- **Copyright**: Copyright © 2026 Konstantin A. Rybakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04575 (`arXiv:2503.04575v3`); DOI: https://doi.org/10.1007/s11009-025-10219-w; Methodol. Comput. Appl. Probab. 2025, 27(4), 88
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2503_04575` under [`Papers/arxiv_2503_04575/`](Papers/arxiv_2503_04575/):

- [`LegendreBasis.lean`](Papers/arxiv_2503_04575/LegendreBasis.lean) — Rising and falling factorials, normalized Legendre polynomials $\hat{P}(i, t)$ on $[0, T]$, and 1D/2D $L^2$ Hilbert bases (`hatLegendreHilbertBasis`, `hatLegendreTimeHilbertBasis`, `hatLegendreProdHilbertBasis`).
- [`PowerLegendre.lean`](Papers/arxiv_2503_04575/PowerLegendre.lean) — Legendre expansion coefficients $F_i^\alpha$ of $t^\alpha$, index and degree recurrences, Parseval identity, and Raabe–Duhamel convergence test ($\lim_{i \to \infty} i ((F_i^\alpha)^2 / (F_{i+1}^\alpha)^2 - 1) = 4\alpha + 3$).
- [`FractionalKernel.lean`](Papers/arxiv_2503_04575/FractionalKernel.lean) — Decreusefond–Üstünel kernel $k_H(t, \tau)$, $H = 1/2$ specialization, self-similarity scaling, singularity bound, and the operator factorization $\mathcal{K}_H = a_H \mathcal{J}_{0+}^{2H} \circ \mathcal{A}_{f_{1/2-H}} \circ \mathcal{J}_{0+}^{1/2-H} \circ \mathcal{A}_{f_{H-1/2}}$ ($H < 1/2$) and $\mathcal{K}_H = a_H \mathcal{J}_{0+}^1 \circ \mathcal{A}_{f_{H-1/2}} \circ \mathcal{J}_{0+}^{H-1/2} \circ \mathcal{A}_{f_{1/2-H}}$ ($H > 1/2$).
- [`SpectralMatrices.lean`](Papers/arxiv_2503_04575/SpectralMatrices.lean) — Explicit matrix representations $A^\alpha$ (multiplication by $t^\alpha$), $P^{-\beta}$ (left-sided Riemann–Liouville fractional integration, including $\beta \in (-1/2, 0)$ and $\beta = 1$), and **Theorem 1** (`fbmKernelMatrix_eq_sum`, `fbmKernelMatrix_eq_expanded`) giving explicit closed forms for $K_{ij}^H$, together with the $H = 1/2$ reduction and $T^{H+1/2}$ scaling.
- [`KernelCovariance.lean`](Papers/arxiv_2503_04575/KernelCovariance.lean) — Exact covariance identity $\int_0^T k_H(t, \theta) k_H(\tau, \theta)\,d\theta = R_H(t, \tau) = \frac{1}{2}(t^{2H} + \tau^{2H} - |t - \tau|^{2H})$ for all $H \in (0, 1)$ and $t, \tau \in [0, T]$.
- [`KernelNorm.lean`](Papers/arxiv_2503_04575/KernelNorm.lean) — Square-integrability $k_H \in L^2([0, T]^2)$ and exact squared norm $\|k_H\|_{L^2([0, T]^2)}^2 = T^{2H + 1} / (2H + 1)$, plus a counterexample showing failure without the $1/\Gamma(H + 1/2)$ prefactor.
- [`MatrixFactorization.lean`](Papers/arxiv_2503_04575/MatrixFactorization.lean) — Infinite-matrix product identities $K^H = a_H P^{-2H} A^{1/2-H} P^{-(1/2-H)} A^{H-1/2}$ ($H < 1/2$) and $K^H = a_H P^{-1} A^{H-1/2} P^{-(H-1/2)} A^{1/2-H}$ ($H > 1/2$), and $\beta = 0$ identity matrix specialization.
- [`TruncatedMatrices.lean`](Papers/arxiv_2503_04575/TruncatedMatrices.lean) — Finite $L \times L$ truncations $\bar{K}^H$ and approximate matrix products $\tilde{K}^H$ (both piecewise and unified extended forms $\tilde{K}_A^H$, $\tilde{K}_B^H$ for all $H \in (0, 1)$), $H = 1/2$ equality, $(H, L) = (1/4, 1)$ strict inequality witness for all $T > 0$, $L = 0$ and $L = 1$ ($H_0 \in (0, 1/2)$) equality counterexamples, and $T^{2H+1}$ Frobenius norm scaling.
- [`ApproxFBM.lean`](Papers/arxiv_2503_04575/ApproxFBM.lean) — 2D $L^2([0, T]^2)$ kernel expansion and Parseval identity, orthonormal Wiener–Legendre Gaussian atoms in $L^2(\Omega, P; L^2([0, T]))$, finite-rank approximations $\tilde{B}_H$, $\tilde{B}_H^*$, $\tilde{B}_H^{*,A}$, and $\tilde{B}_H^{*,B}$ with pointwise-to-$L^2$ bridges (`coeFn_fbmPolyApproxLp`, `fbmApproxMSE_eq_integral`), **Theorem 2** (`fbmApproxMSE_eq`, `fbmApproxMSEStar_eq`, `fbmApproxMSEStarA_eq`, `fbmApproxMSEStarB_eq`), error comparison $\varepsilon^* = \varepsilon + \|\bar{K}^H - \tilde{K}^H\|^2 \ge \varepsilon$, sharp equality/strict-inequality iff characterizations, $L = 1$ ($H_0 \in (0, 1/2)$) equality counterexample, $T^{2H+1}$ error scaling, and canonical `Measure.infinitePi` instantiation (`exists_canonical_wienerLegendre_seq`).
- [`WienerApproxFBM.lean`](Papers/arxiv_2503_04575/WienerApproxFBM.lean) — Decreusefond–Üstünel Wiener integral construction $B_H(t) = \int_0^t k_H(t, \tau)\,dB(\tau)$ (`fbmWienerProcess`), centered Gaussian process and covariance $R_H$ proofs (`isGaussianProcess_fbmWienerProcess`, `covariance_fbmWienerProcess_eq_fbmCov`), Wiener–Legendre Gaussian sequence $\mathcal{V}_j = \int_0^T \hat{P}(j, t)\,dB(t)$ (`wienerLegendreRV`), pointwise $L^2(P)$ orthogonal expansion (`hasSum_fbmWienerProcess`), and **Theorem 2** proved directly for `fbmWienerProcess` across $\bar{K}^H$, $\tilde{K}^H$, $\tilde{K}_A^H$, and $\tilde{K}_B^H$ (`integral_fbmWienerProcess_sub_fbmPolyApprox_sq`, `integral_fbmWienerProcess_sub_fbmPolyApproxStar_sq`, `integral_fbmWienerProcess_sub_fbmPolyApproxStarA_sq`, `integral_fbmWienerProcess_sub_fbmPolyApproxStarB_sq`).

Supporting reusable hypergeometric identities (${}_2F_1$, Pfaff transformations, and Euler integral representations) were added in [`PaperLib/Analysis/SpecialFunctions/Hypergeometric/Pfaff.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Hypergeometric/Pfaff.lean).

## Scope

- Every theorem and lemma is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.
- All mathematical definitions, equations, remarks, and theorems (Theorem 1 and Theorem 2) of `arXiv:2503.04575v3` are formalized. Numerical floating-point benchmark tables (Tables 1–3, generated externally via C++ `Boost.Multiprecision`) are non-theorem numerical illustrations and are not formalized.
- Three discrepancies in the source LaTeX (one omitted normalization prefactor, one repeated index variable, and one unproved universal strict-inequality claim failing at $L = 0$ and at an $L = 1$ root $H_0 \in (0, 1/4)$) are documented with counterexamples and amended formulations in `## Formalization Notes`.
