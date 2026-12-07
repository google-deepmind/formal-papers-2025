# Modeling of Stochastic Processes in $L_p(T)$ Using Orthogonal Polynomials (`arXiv:2503.17532v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Oleksandr Mokliachuk, *"Modeling of stochastic processes in $L_p(T)$ using orthogonal polynomials"* (`arXiv:2503.17532v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below refer to the compiled source `main.tex` (`arXiv:2503.17532v1`) of Oleksandr Mokliachuk, *"Modeling of stochastic processes in $L_p(T)$ using orthogonal polynomials"* (Universal Journal of Applied Mathematics 2(3), pp. 141–147, 2014). Each discrepancy is accompanied by a compiling Lean 4 counterexample satisfying the relevant standing assumptions and by a repaired formal theorem.

### 1. Unscaled $\delta$ Thresholds for $L_p(0, T)$-Norm Events (Section 1, Theorem 2, lines 129–135; recurring in Theorems 3–6, lines 196, 297, 368, 429)

- **Note**: The condition $c_N = \int_0^T \tau_\varphi(X(t) - X_N(t))^p\,dt$ has $p$-th-power homogeneity in $X - X_N$, whereas the accuracy event in $L_p(0, T)$ is $\{\|X - X_N\|_{L_p(0,T)} > \delta\} = \{\int_0^T |X(t) - X_N(t)|^p\,dt > \delta^p\}$. The displayed inequalities write $\delta$ instead of $\delta^p$ in the numerators $\delta / (\beta \ln \frac{2}{\alpha})^{p/\beta}$ and $\delta / p^{p(1-1/\gamma)}$.
- **Counterexample**: `Papers.arxiv_2503_17532.theorem2_unscaled_delta_counterexample` (`Papers/arxiv_2503_17532/SubPhiLpError.lean`) constructs an i.i.d. standard normal sequence $\xi_k \sim \mathcal{N}(0, 1)$, $T = 1$, $p = 2$, $\gamma = 4$, $\beta = 4/3$, $\alpha = 1/2$, $\delta = 1/100$, $N = 1$, $a_1 = 1/40$, and $\hat{a}_1 = 0$, verifying all orthonormality, independence, $B(\varphi)$-norm, $L^2$-convergence, and unscaled-$\delta$ threshold assumptions while showing $P\{\|X - X_N\|_{L_2(0,1)} > 1/100\} > 1/2 = \alpha$.
- **Amended formalization**: `subPhi_lp_error_bound`, `modelingError_lp_bound`, and `modelingError_lp_bound₀` (`SubPhiLpError.lean`) prove the $L_p(0, T)$-norm bound with $\delta^p$ on the right-hand side; `subPhi_lp_error_bound_rpow` formalizes the corresponding unscaled $\delta$ bound for the $p$-th-power integral event $\{\int_0^T |Y(t)|^p\,dt > \delta\}$.

### 2. Hermite Function Weight and Normalization Constant (Section 1.1, Eq. (4), line 176; proof line 205)

- **Note**: Using probabilists' Hermite polynomials $H_k(\lambda) = (-1)^k e^{\lambda^2/2} \frac{d^k}{d\lambda^k} e^{-\lambda^2/2}$ (line 181, which also prints $d^n/d\lambda^n$), the weight is $e^{-\lambda^2/2}$ and $\int_{-\infty}^\infty H_m(\lambda) H_n(\lambda) e^{-\lambda^2/2}\,d\lambda = \delta_{mn} k!\sqrt{2\pi}$. Eq. (4) (line 176) writes $\exp\{-\lambda^2/2\}$ instead of $\exp\{-\lambda^2/4\}$ in $\hat{H}_k(\lambda)$, which breaks both unit normalization and orthogonality; the proof at line 205 switches to $e^{-\lambda^2/4}$ but replaces $1/\sqrt[4]{2\pi}$ by $1/\sqrt[4]{\pi}$.
- **Counterexamples**: In `Papers/arxiv_2503_17532/HermiteModels.lean`:
  - `paperHermiteFnEq176_norm_sq_ne_one` proves $\int_{-\infty}^\infty (\hat{H}^{\mathrm{eq.(4)}}_0(\lambda))^2\,d\lambda = 1/\sqrt{2} \ne 1$.
  - `paperHermiteFnEq176_inner_zero_two_ne_zero` proves $\int_{-\infty}^\infty \hat{H}^{\mathrm{eq.(4)}}_0(\lambda)\hat{H}^{\mathrm{eq.(4)}}_2(\lambda)\,d\lambda = -1/4 \ne 0$.
  - `paperHermiteFnProof205_norm_sq_ne_one` proves $\int_{-\infty}^\infty (\hat{H}^{\mathrm{line\ 205}}_0(\lambda))^2\,d\lambda = \sqrt{2} \ne 1$.
- **Amended formalization**: `mokliachukHermiteFn` and `mokliachukHermiteHilbertBasis` (`Papers/arxiv_2503_17532/HermiteDecay.lean`) define $\hat{H}_k(x) = H_k(x) e^{-x^2/4} / \sqrt{k!\sqrt{2\pi}}$ and establish orthonormality and completeness in $L^2(\mathbb{R})$.

### 3. Omitted $k = 0$ Mode, Boundedness of $\lambda f(t, \lambda)$, and $L^1$ vs. $L^2$ Remainder Condition (Section 1.1, Theorem 3, lines 186–235)

- **Discrepancies**:
  1. The Hermite expansion (line 168) starts at $k = 0$, whereas the finite sum in $c_N$ (line 192) and model $X_N$ (line 110) sum over $1 \le k \le N$, omitting the $k = 0$ approximation error $\delta_0(t)$.
  2. Line 235 justifies the vanishing of boundary terms by asserting that boundedness of $f(t,\lambda)$ implies boundedness of $\lambda \mapsto \lambda f(t,\lambda)$. In addition, line 194 asks for $Z_f(t, \cdot) \in L^1(\mathbb{R})$ while the proof requires $\int_{-\infty}^\infty Z_f^2(t,\lambda)\,d\lambda < \infty$, i.e., $Z_f(t, \cdot) \in L^2(\mathbb{R})$.
- **Counterexamples**:
  - `theorem3_missing_k0_counterexample` (`HermiteModels.lean`) exhibits a $0$-mode process ($a_0 = 1$, $\hat{a}_0 = 0$) satisfying $Z_f(t, \cdot) \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, $1$-based $c_N$ bounds with $\delta^p$ scaling, and all standing conditions, yet $P\{\|X - X_N\|_{L_2} > 1/2\} = 1 > 1/2 = \alpha$.
  - `line235_bounded_mul_counterexample` (`HermiteModels.lean`) verifies that $f(\lambda) = (1 + \lambda^2)^{-3/8}$ belongs to $C^\infty(\mathbb{R}) \cap L^\infty(\mathbb{R}) \cap L^2(\mathbb{R})$, yet $\lambda \mapsto \lambda f(\lambda)$ is unbounded.
- **Amended formalization**: `abs_integral_mul_mokliachukHermiteFn_sq_le` and `hermite_modelingError_lp_bound` (`HermiteDecay.lean`) prove the integration-by-parts decay bound using only boundedness and twice differentiability of $f(t,\cdot)$ together with `MemLp (hermiteRemainder f t) 2 volume` (dropping both boundedness of $\lambda f(t,\lambda)$ and $L^1$ integrability of $Z_f$), use $0$-indexed truncation `processModel₀` (`Finset.range (N + 1)`), and use $\delta^p$ scaling, with joint non-vacuity witness `theorem3_repaired_nonvacuous`.

### 4. Incompatibility of Unit Variance with Decaying $B(\varphi)$ Norms (Sections 1.1–1.2, Theorems 4–6, lines 291, 358, 423)

- **Note**: Theorems 4–6 retain the unit-variance assumption $\mathbb{E}[\xi_k^2] = 1$ (Eq. (1), line 100; line 171) alongside $\tau_\varphi(\xi_k) = \tau\omega^k$ with $|\omega| < 1$ (or $0 < \omega < 1$). Since `subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ τ * ω^k` implies $\mathbb{E}[\xi_k^2] \le C(\gamma,\beta) (\tau \omega^k)^2 \to 0$ as $k \to \infty$, these two assumptions cannot hold simultaneously. Moreover, allowing $-1 < \omega < 0$ (line 291) makes $\tau \omega^k$ negative on odd $k$.
- **Counterexamples**: `theorem4_orthonormal_subPhi_decay_inconsistent` (`HermiteModels.lean`) and `inconsistent_unit_variance_subPhi_decay` (`ChebyshevModels.lean`) prove $\neg(\forall k,\, \mathbb{E}[\xi_k^2] = 1)$ whenever `subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ τ * ω^k` with $0 \le \omega < 1$.
- **Amended formalization**: `hermite_modelingError_decay_bound`, `chebyshevT_modelingError_lp_bound`, `chebyshevU_modelingError_lp_bound`, and `chebyshevU_modelingError_lp_bound_gf` assume $0 \le \omega < 1$ and the $B(\varphi)$-norm bound `subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ ↑(τ * Real.toNNReal (ω ^ k))` without requiring $\mathbb{E}[\xi_k^2] = 1$.

### 5. Hermite-Squared Generating Function $GF_{H^2}$ and Signed Subtraction $-\sum \tau\omega^k \hat{a}_k$ (Section 1.1, Theorem 4, lines 293, 309, 335)

- **Discrepancies**:
  1. Line 309 states $GF_{H^2}(\lambda, \omega) = \sum_{k=1}^\infty \frac{H_k^2(\lambda)}{k! 2^k} \omega^k = \frac{1}{\sqrt{1-\omega^2}}\exp\{\frac{2\lambda^2\omega}{1+\omega}\}$, which fails when indexed from $k = 1$ (giving $0 \ne 1$ at $\lambda = 0, \omega = 0$) and also differs from the sum indexed from $k = 0$ for probabilists' Hermite polynomials $H_k$ (whose extra $2^{-k}$ scaling differs from physicists' Hermite polynomials).
  2. Line 293 (and analogously lines 360 and 425) writes $c_N = \int_0^T (\frac{\tau}{\sqrt{1-\omega^2}}(\int f^2)^{1/2} - \sum_{k=0}^N \tau\omega^k \hat{a}_k(t))^p\,dt$, omitting the required error contribution $+\sum_{k=0}^N \tau\omega^k \delta_k(t)$ and leaving the base signed (so for large positive $\hat{a}_k(t)$ and odd $p$, the base and its $p$-th power become negative).
- **Counterexamples**: In `HermiteModels.lean`:
  - `line309_gfH2_counterexample` proves both the $k = 1$ mismatch at $(\lambda, \omega) = (0, 0)$ and the $k = 0$ mismatch for probabilists' Hermite polynomials at $(\lambda, \omega) = (0, 1/2)$ (sum $\le 13/12 < 2/\sqrt{3}$).
  - `theorem4_sub_aHat_counterexample` refutes the signed $-\sum_{k=0}^N \tau\omega^k \hat{a}_k(t)$ version for $p = 3$ ($\hat{a}_0 = 2, a_0 = 1/10$).
- **Amended formalization**: `abs_tsum_pow_mul_basisCoeff_le`, `hermiteCoeff_decay_bound`, `sqrt_head_add_tail_le_corrected_base`, and `hermite_modelingError_decay_bound` derive the sharp Parseval + Cauchy–Schwarz bound directly without $GF_{H^2}$, replace $-\sum_{k=0}^N \tau\omega^k \hat{a}_k(t)$ by the nonnegative base $+\sum_{k=0}^N \tau\omega^k (\delta_k(t) - |a_k(t)|)$, and are witnessed by `theorem4_repaired_nonvacuous`.

### 6. Omitted Weight Factors in Chebyshev Systems (Section 1.2, lines 346, 413)

- **Note**: Lines 346 and 413 introduce $\hat{T}_n(\lambda) = \sqrt{2/\pi}\,T_n(\lambda)$ and $\hat{U}_n(\lambda) = \sqrt{2/\pi}\,U_n(\lambda)$ as orthonormal bases in unweighted $L^2((-1, 1], d\lambda)$, omitting the weight factors $(1 - \lambda^2)^{-1/4}$ and $(1 - \lambda^2)^{1/4}$ respectively.
- **Counterexamples**: In `Papers/arxiv_2503_17532/ChebyshevModels.lean`:
  - `paperChebyshevT_norm_sq_zero_ne_one` ($\int_{-1}^1 (\sqrt{2/\pi}\,T_0)^2 = 4/\pi \ne 1$) and `paperChebyshevT_zero_two_ne_zero` ($\int_{-1}^1 \frac{2}{\pi} T_0 T_2 = -4/(3\pi) \ne 0$).
  - `paperChebyshevU_norm_sq_zero_ne_one` ($\int_{-1}^1 (\sqrt{2/\pi}\,U_0)^2 = 4/\pi \ne 1$) and `paperChebyshevU_zero_two_ne_zero` ($\int_{-1}^1 \frac{2}{\pi} U_0 U_2 = 4/(3\pi) \ne 0$).
- **Amended formalization**: Type I uses `TauCeti.chebyshevTEnvelopeHilbertBasis ℝ` (with factor $(1 - x^2)^{-1/4}$), and Type II constructs `chebyshevUEnvelope` and `chebyshevUEnvelopeHilbertBasis` (with factor $(1 - x^2)^{1/4}$) in `ChebyshevModels.lean`.

### 7. Chebyshev Type I Generating Function, $D_T(\omega)$, and Signed Base (Section 1.2, Theorem 5, lines 352–406)

- **Discrepancies**:
  1. Line 379 writes $GF_T(\lambda, \omega) = \frac{1 - \omega\lambda}{2 - \omega\lambda + \omega^2}$ instead of $\frac{1 - \omega\lambda}{1 - 2\omega\lambda + \omega^2}$.
  2. Evaluating the squared integral of that misstated generating function yields $D_T(\omega)$ (lines 362–364, which also prints $5 + 5\omega^2 + 2\omega^2$), making $\sqrt{2/\pi}\,\sqrt{D_T(\omega)}$ strictly smaller than $(1-\omega^2)^{-1/2}$.
  3. As in Theorem 4, subtracting $\sum_{k=0}^N \tau\omega^k \hat{a}_k(t)$ fails for odd $p$ and large $\hat{a}_k$.
- **Counterexamples**: In `ChebyshevModels.lean`:
  - `line379_gfT_counterexample` proves $\sum_{k=0}^\infty T_k(0) (1/2)^k = 4/5 \ne 4/9$.
  - `theorem5_DT_counterexample` refutes the $D_T(\omega)$ bound for $p = 1, \omega = 1/2, \alpha = 19/20, \delta = 1$ using a genuine `TauCeti.chebyshevTEnvelope`-expanded process.
  - `theorem5_sub_aHat_counterexample` refutes the signed $-\sum_{k=0}^N \tau\omega^k \hat{a}_k(t)$ base for $p = 3$.
- **Amended formalization**: `hasSum_chebyshevT_mul_pow` proves the true Type I generating function, and `chebyshevT_modelingError_lp_bound` proves the sharp bound with constant $\tau / \sqrt{1 - \omega^2}$, corrected nonnegative base, and $\delta^p$ scaling (non-vacuity witness `theorem5_repaired_nonvacuous`).

### 8. Chebyshev Type II Denominator Sign and Signed Base (Section 1.2, Theorem 6, lines 419–460)

- **Note**: Lines 425, 449, and 458 write $\omega^2 - 1$ instead of $1 - \omega^2$ in the denominator $\frac{2\tau}{\sqrt{\pi}(\omega^2 - 1)}$ for $0 < \omega < 1$, making the constant negative; together with the signed subtraction $-\sum_{k=0}^N \tau\omega^k \hat{a}_k(t)$, unscaled $\delta$, and unit-variance conflict.
- **Counterexample**: `theorem6_neg_denom_counterexample` (`ChebyshevModels.lean`) exhibits a `chebyshevUEnvelope`-expanded process for $p = 3, \omega = 1/2$ where the $\omega^2 - 1$ integrand is strictly negative, satisfying all $c_N$ inequalities while $P\{\|X - X_N\|_{L_3} > 1\} = 1 > 1/2 = \alpha$.
- **Amended formalization**: `hasSum_chebyshevU_mul_pow` and `integral_inv_sq_one_sub_two_mul_add_sq` establish the generating function and exact $L^2$ integral $2 / (1 - \omega^2)^2$; `chebyshevU_modelingError_lp_bound` proves the sharp bound with constant $\tau / \sqrt{1 - \omega^2}$, and `chebyshevU_modelingError_lp_bound_gf` proves the corrected generating-function bound with positive constant $2\tau / (\sqrt{\pi}(1 - \omega^2))$, both witnessed by `theorem6_repaired_nonvacuous`.

## Source & Attribution

- **Title**: *Modeling of stochastic processes in $L_p(T)$ using orthogonal polynomials*
- **Author(s)**: Oleksandr Mokliachuk
- **Copyright**: Copyright © 2025 Oleksandr Mokliachuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17532 (`arXiv:2503.17532v1`); DOI: https://doi.org/10.13189/ujam.2014.020304; Universal Journal of Applied Mathematics Vol. 2(3), pp. 141 - 147, 2014
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Real-valued setting**: Following Sections 1.1 and 1.2 of the paper, stochastic processes are modeled as real-valued maps $X : T \to \Omega \to \mathbb{R}$ with $L^2(\Lambda, \mu)$ Hilbert spaces over $\mathbb{R}$. (In Section 1, Theorem 1 writes complex-conjugation bars in $B(t,s) = \mathbb{E}[X(t)\overline{X(s)}]$ and $a_k(t) = \int f(t,\lambda)\overline{g_k(\lambda)}\,d\mu(\lambda)$ while omitting conjugation on $f(s,\lambda)$ in the covariance integral; our formalization treats the real-valued setting.)
- **Index conventions**: Basis expansion theory (`HasBasisExpansion`, `basisCoeff`) uses $0$-based natural-number indexing (`ℕ`), matching the Hermite and Chebyshev expansions ($k \ge 0$). Both the $1$-based truncation `processModel` ($\sum_{k=1}^N \hat{a}_k(t)\xi_k$) and the $0$-based truncation `processModel₀` ($\sum_{k=0}^N \hat{a}_k(t)\xi_k$) are formalized.
- **Amended statements**: Several theorem displays and proof formulas in `arXiv:2503.17532v1` contain algebraic, scaling, normalization, or hypothesis discrepancies. Each such discrepancy is documented with a compiling Lean counterexample and sharp amended theorem in `## Formalization Notes`.

## Source-to-Module Mapping

| Source location (`main.tex`, `arXiv:2503.17532v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1 (Eqs. (1)–(2)) | `Papers.arxiv_2503_17532.ProcessExpansion` | `corr`, `basisCoeff`, `IsCenteredOrthonormalRV`, `HasBasisExpansion`, `corr_eq_integral_of_hasBasisExpansion`, `exists_centeredOrthonormalRV_of_corr_eq_of_denseSpan`, `corr_eq_integral_iff_of_denseSpan`, `exists_centeredOrthonormalRV_enlarged_of_corr_eq`, `corr_eq_integral_iff_enlarged`, `exists_finiteProbSpace_no_infinite_orthonormal` |
| Section 1, Definition 1 (Eq. (3)) | `Papers.arxiv_2503_17532.ProcessExpansion` | `processModel`, `processModel₀`, `approxError`, `integral_sq_sub_processModel₀`, `hermite_rademacher_processExpansion_witness`, `hermite_nonDense_enlarged_witness` |
| Section 1, Theorem 2 | `Papers.arxiv_2503_17532.SubPhiLpError` | `mokliachukPhi`, `isSubPhiConvex_mokliachukPhi`, `isConvOrder_mokliachukPhi_two`, `eLpNorm_le_of_hasSubPhiMGF_mokliachukPhi`, `subPhi_lp_error_bound`, `subPhi_lp_error_bound_rpow`, `modelingError_lp_bound`, `modelingError_lp_bound₀`, `theorem2_unscaled_delta_counterexample`, `theorem2_repaired_nonvacuous` |
| Section 1.1, Eq. (4) | `Papers.arxiv_2503_17532.HermiteDecay` | `mokliachukHermiteFn`, `mokliachukHermiteFnLp`, `mokliachukHermiteHilbertBasis`, `hermiteCoeff`, `tsum_hermiteCoeff_sq` |
| Section 1.1, Theorem 3 | `Papers.arxiv_2503_17532.HermiteDecay` | `hermiteOperator`, `hermiteRemainder`, `hermiteOperator_mokliachukHermiteFn`, `abs_integral_mul_mokliachukHermiteFn_sq_le`, `hermite_modelingError_lp_bound` |
| Section 1.1, Theorem 4 & Section 1.1 counterexamples/witnesses | `Papers.arxiv_2503_17532.HermiteModels` | `abs_tsum_pow_mul_basisCoeff_le`, `hermiteCoeff_decay_bound`, `sqrt_head_add_tail_le_corrected_base`, `hermite_modelingError_decay_bound`, `paperHermiteFnEq176_norm_sq_ne_one`, `paperHermiteFnEq176_inner_zero_two_ne_zero`, `paperHermiteFnProof205_norm_sq_ne_one`, `line235_bounded_mul_counterexample`, `theorem3_missing_k0_counterexample`, `theorem4_orthonormal_subPhi_decay_inconsistent`, `line309_gfH2_counterexample`, `theorem4_sub_aHat_counterexample`, `theorem3_repaired_nonvacuous`, `theorem4_repaired_nonvacuous` |
| Section 1.2, Chebyshev Type I & Type II Theorems (Theorems 5 & 6) | `Papers.arxiv_2503_17532.ChebyshevModels` | `chebyshevTCoeff`, `hasSum_chebyshevT_mul_pow`, `chebyshevT_decay_norm_bound`, `chebyshevT_modelingError_lp_bound`, `chebyshevUEnvelope`, `chebyshevUEnvelopeHilbertBasis`, `chebyshevUCoeff`, `hasSum_chebyshevU_mul_pow`, `integral_inv_sq_one_sub_two_mul_add_sq`, `chebyshevU_decay_norm_bound`, `chebyshevU_modelingError_lp_bound`, `chebyshevU_modelingError_lp_bound_gf`, `inconsistent_unit_variance_subPhi_decay`, `paperChebyshevT_norm_sq_zero_ne_one`, `paperChebyshevT_zero_two_ne_zero`, `paperChebyshevU_norm_sq_zero_ne_one`, `paperChebyshevU_zero_two_ne_zero`, `line379_gfT_counterexample`, `theorem5_DT_counterexample`, `theorem5_sub_aHat_counterexample`, `theorem6_neg_denom_counterexample`, `theorem5_repaired_nonvacuous`, `theorem6_repaired_nonvacuous` |
