# Formalization of *The Fejér–Dirichlet Lift: Entire Functions and $\zeta$-Factorization Identities* (`arXiv:2509.12297v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2509.12297v1` by Sebastian Fuchs inside `namespace Papers.arxiv_2509_12297`, located in [`Papers/arxiv_2509_12297/`](Papers/arxiv_2509_12297/).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies encountered while formalizing Sebastian Fuchs, *"The Fejér–Dirichlet Lift: Entire Functions and $\zeta$-Factorization Identities"*, `arXiv:2509.12297v1` (`fejer_kernel_lift.tex`). Every item below is accompanied by a compiling witness on canonical `Mathlib`/`TauCeti`/`PaperLib` carriers satisfying all standing hypotheses of the relevant section, together with the amended theorem proved in `namespace Papers.arxiv_2509_12297`.

---

### 1. Radial Exponential Type and Global Strip Bound for $\mathfrak{F}(\cdot, q)$ (Section 4.2, Theorem 4.2, `fejer_kernel_lift.tex` L805–818)

- **Source statement and proof step**: Theorem 4.2 (L806) states that for any fixed $q \in \mathbb{C}$ with $|q| > 1$, $z \mapsto \mathfrak{F}(z, q)$ has radial exponential type at most $2\pi$, and its proof (L815) writes $|\mathfrak{F}(x + \mathrm{i}y, q)| \le C e^{2\pi |y|}$ globally on $\mathbb{C}$.
- **Note**: While the Fejér sum $\mathfrak{S}(z, q)$ is globally bounded by $\frac{|q - 1|}{|q| - 1}\cosh(2\pi |\mathrm{Im}\, z|)$ (`norm_fejerSum_le_cosh_im`), the subtracted corrector $(q - 1)q\,q^{-z} = (q - 1)q\,e^{-z \log q}$ has modulus $|q - 1|\,|q|\,|q|^{-x} e^{y \arg q}$ on the principal branch. Along the negative real axis $z = -n$ ($y = 0, n \to \infty$), $|\mathfrak{F}(-n, q)| \sim |q - 1|\,|q|\,|q|^n \to \infty$, so no $x$-independent strip bound $C e^{2\pi |y|}$ holds for any real $q > 1$; moreover, when $|\log q| > 2\pi$ (for instance $q = e^{3\pi} > 1$), the radial exponential type is $|\log q| = 3\pi > 2\pi$.
- **Compiling witnesses**: `Papers.arxiv_2509_12297.thm_analyticity_growth_strip_bound_false` and `Papers.arxiv_2509_12297.thm_analyticity_growth_radial_type_false` ([`Errata.lean`](Papers/arxiv_2509_12297/Errata.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.orderLE_primeIndicator`, `Papers.arxiv_2509_12297.isExponentialType1_primeIndicator`, `Papers.arxiv_2509_12297.exists_primeIndicator_halfPlane_bound` (uniform $2\pi$ strip bound on every right half-plane $\mathrm{Re}\, z \ge x_0$ for all complex $|q| > 1$, since $|\arg q| \le \pi < 2\pi$), and `Papers.arxiv_2509_12297.exists_primeIndicator_radial_bound` (global radial exponential type $\max(2\pi, |\log q|)$, reducing to $2\pi$ whenever $|q| > 1$ and $|\log q| \le 2\pi$, in particular for real $1 < q \le e^{2\pi}$) ([`PrimeIndicator.lean`](Papers/arxiv_2509_12297/PrimeIndicator.lean)).

---

### 2. Denominator Zeros in $\zeta(s)$ Quotient Reconstruction (Section 5.1, Corollary 5.2 & Remark 5.3, `fejer_kernel_lift.tex` L1128–1137)

- **Source statement**: Corollary 5.2 (L1128–1134) states that for all $|q| > 1$ and $\mathrm{Re}\, s > 1$, the denominator $\mathrm{Li}_s(1/q) - q^{-1} = \sum_{n \ge 2} q^{-n} n^{-s}$ is nonzero so that $\zeta(s)$ is given by the quotient of the Dirichlet series of $\mathfrak{S}(n, q)$ and $(q - 1)q(\mathrm{Li}_s(1/q) - q^{-1})$; the accompanying Remark 5.3 (L1135–1137) writes $\mathrm{Li}_s(1/q) \in (0, \infty)$ for real $q > 1$ and $\mathrm{Re}\, s > 1$.
- **Note**: On the full complex domain $|q| > 1, \mathrm{Re}\, s > 1$, writing $w = 1/q$ ($0 < |w| < 1$), we have $\mathrm{Li}_s(w) - w = w^2(2^{-s} + \sum_{k \ge 1} (k + 2)^{-s} w^k)$. At $s = 1 + 10^{-4} + 10\mathrm{i}$ ($\mathrm{Re}\, s > 1$), Rouché's theorem on the closed disk $|w - w_0| \le 0.01$ around $w_0 = -0.12 + 0.773\mathrm{i}$ ($|w_0| < 0.79 < 1$) produces a root $w_\star$ with $0 < |w_\star| < 1$, giving $q_\star = 1/w_\star$ with $|q_\star| > 1$ and $\mathrm{Li}_s(1/q_\star) - q_\star^{-1} = 0$. In Remark 5.3, for real $q = 2 > 1$ and non-real $s = 2 + \mathrm{i}$ ($\mathrm{Re}\, s = 2 > 1$), $\mathrm{Im}(\mathrm{Li}_s(1/2) - 1/2) \ne 0$.
- **Compiling witnesses**: `Papers.arxiv_2509_12297.cor_reconstruct_zeta_complex_root` and `Papers.arxiv_2509_12297.cor_reconstruct_zeta_nonreal_ofReal` ([`Errata.lean`](Papers/arxiv_2509_12297/Errata.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.polylog_sub_inv_ofReal_ne_zero` and `Papers.arxiv_2509_12297.riemannZeta_eq_LSeries_fejerSum_div_ofReal` (for real $q > 1$ and real $s > 1$), together with `Papers.arxiv_2509_12297.polylog_sub_inv_ne_zero_of_le_norm`, `Papers.arxiv_2509_12297.riemannZeta_eq_LSeries_fejerSum_div`, and `Papers.arxiv_2509_12297.riemannZeta_eq_LSeries_fejerSum_div_of_five_thirds_le` (for complex $|q| \ge 1 + (2/3)^{\mathrm{Re}\, s}$, and in particular $|q| \ge 5/3$, with $\mathrm{Re}\, s > 1$) ([`PolylogZeta.lean`](Papers/arxiv_2509_12297/PolylogZeta.lean)).

---

### 3. Vertical Strip Prefactor and Radial Type for $\mathfrak{F}^{\sharp}(\cdot, q)$ (Section 4.6, Lemma 4.11, `fejer_kernel_lift.tex` L994–1023)

- **Source statement and proof step**: Lemma 4.11 (L998–1000) bounds $|\mathfrak{F}^{\sharp}(x + \mathrm{i}y, q)|$ for fixed $q > 1$ using $(q - 1)q\,\Sigma(q)\cosh(2\pi |y|)$ with $\Sigma(q) = \sum_{i \ge 2} q^{-i}/i^2$ (derived via $|S_q(x + \mathrm{i}y)| \le \Sigma(q)\cosh(2\pi |y|)$ at L1010) and states that $\mathfrak{F}^{\sharp}(\cdot, q)$ has radial exponential type at most $2\pi$.
- **Note**: In $S_q(z) = \sum_{i \ge 2} q^{-i} F(z, i)/i^2$, the strip bound $|F(z, i)| \le i^2 \cosh(2\pi |y|)$ cancels the $i^{-2}$ denominator, yielding $\sum_{i \ge 2} q^{-i} = \frac{1}{q(q - 1)}$ rather than $\Sigma(q)$. At $q = 2, z = 2$, $S_2(2) = 1/4 > 1/10 > \Sigma(2)$, and at $q = 2, z = 6$, $|\mathfrak{F}^{\sharp}(6, 2)| = 3/4$ exceeds the stated upper bound $2(\Sigma(2) + 2^{-6}(1 + \frac{\log 2}{2\pi}))$. Moreover, at $q = e^{3\pi}$, $\mathfrak{F}^{\sharp}(-n, q)$ grows like $e^{3\pi n}$, exceeding radial exponential type $2\pi$.
- **Compiling witnesses**: `Papers.arxiv_2509_12297.lem_fsharp_growth_proof_step_false`, `Papers.arxiv_2509_12297.lem_fsharp_growth_inequality_false`, and `Papers.arxiv_2509_12297.lem_fsharp_growth_radial_type_false` ([`Errata.lean`](Papers/arxiv_2509_12297/Errata.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.norm_rawSum_le`, `Papers.arxiv_2509_12297.norm_sharpIndicator_le_cosh` ([`TangentMatched.lean`](Papers/arxiv_2509_12297/TangentMatched.lean)), and `Papers.arxiv_2509_12297.isExponentialType1_sharpIndicator` ([`PeriodicNormalizer.lean`](Papers/arxiv_2509_12297/PeriodicNormalizer.lean)).

---

### 4. Second-Derivative Curvature Sign and Small-Prime Behavior in Proposition 4.14 (Section 4.6, Proposition 4.14, `fejer_kernel_lift.tex` L1058–1083)

- **Source statement**: Proposition 4.14 states that for every $q > 1$ and every prime $p$, $(\mathfrak{F}^{\sharp})''(p, q) = 2(q - 1)q K(q, p)$ with $K(q, p) = \frac{1}{2}(S''(p) - (\log q)^2 q^{-p})$ (L1063, L1069), asserts local quadratic nonnegativity on $(p - \delta, p)$, and notes that $p = 2, 3$ can be checked directly (L1074).
- **Note**: Because $\mathfrak{F}^{\sharp}(x, q) = (q - 1)q(S_q(x) - C(x))$ and $C''(p) = -(\log q)^2 q^{-p}$ (correctly computed at L1078), subtracting $C''(p)$ gives $(\mathfrak{F}^{\sharp})''(p, q) = (q - 1)q(S''(p) + (\log q)^2 q^{-p}) = 2(q - 1)q K^{\sharp}(q, p) > 2(q - 1)q K(q, p)$ for every $q > 1$ and $p$. In addition, for the even prime $p = 2$ at $q = 2$, the $i = 2$ divisor term $-2^{-2}\pi^2/2 = -\pi^2/8$ makes both $K(2, 2) < 0$ and $K^{\sharp}(2, 2) < 0$, so $(\mathfrak{F}^{\sharp})''(2, 2) < 0$ and $\mathfrak{F}^{\sharp}(x, 2) < 0$ on $(2 - \delta_0, 2)$ for small $\delta_0 > 0$; at $q = 10, p = 2$, $K(10, 2) < 0 < K^{\sharp}(10, 2)$.
- **Compiling witnesses**: `Papers.arxiv_2509_12297.prop_local_nonneg_second_deriv_ne`, `Papers.arxiv_2509_12297.prop_local_nonneg_false_q2_p2`, and `Papers.arxiv_2509_12297.prop_local_nonneg_sign_reversal_q10_p2` ([`ErrataDetails.lean`](Papers/arxiv_2509_12297/ErrataDetails.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.iteratedDeriv_two_sharpIndicatorReal_intCast`, `Papers.arxiv_2509_12297.sharpIndicatorReal_local_quadratic_curvatureK`, and `Papers.arxiv_2509_12297.sharpIndicatorReal_local_nonneg` (establishing positive curvature and local quadratic positivity for all odd primes $p \ge 5$ and all $q > 1$) ([`TangentMatched.lean`](Papers/arxiv_2509_12297/TangentMatched.lean)).

---

### 5. Cubic Taylor Term for Non-Divisor Indices $i \nmid m$ (Appendix D L2099 & Appendix F, Lemma F.8 Item 1, `fejer_kernel_lift.tex` L2568–2573)

- **Source statement**: Lemma F.8 item 1 (L2570; see also Appendix D L2099) writes $\phi_i(m + \eta) = \frac{\pi^2}{i^2\sin^2(\pi m / i)}\eta^2 + O(\eta^4)$ whenever $m \ge 2$ and $i \nmid m$.
- **Note**: Differentiating $\phi_i(x) = \frac{\sin^2(\pi x)}{i^2 \sin^2(\pi x / i)}$ three times at $x = m$ when $i \nmid m$ yields $\phi_i'''(m) = -\frac{12\pi^3 \cos(\pi m / i)}{i^3 \sin^3(\pi m / i)}$, which vanishes only when $i \mid 2m$. At $m = 2, i = 3$ ($3 \nmid 2$), $\phi_3'''(2) = \frac{16\pi^3}{27\sqrt{3}} \ne 0$, so the local Taylor remainder around $\eta = 0$ is $O(|\eta|^3)$ rather than $O(\eta^4)$. (All downstream prime-window estimates in Appendix F use third-derivative $O(|\eta|^3)$ bounds and remain unaffected.)
- **Compiling witness**: `Papers.arxiv_2509_12297.lem_second_derivatives_item1_not_O_eta_four` ([`ErrataDetails.lean`](Papers/arxiv_2509_12297/ErrataDetails.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.iteratedDeriv_three_phiReal_of_not_dvd` ([`FejerKernelBounds.lean`](Papers/arxiv_2509_12297/FejerKernelBounds.lean)) and `Papers.arxiv_2509_12297.phiReal_add_sub_quadratic_of_not_dvd` ([`FejerKernelUniform.lean`](Papers/arxiv_2509_12297/FejerKernelUniform.lean)).

---

### 6. Character Orthogonality Normalization and $\gcd$-Split on the Unit Circle (Section 6.3, Proposition 6.16, `fejer_kernel_lift.tex` L1486–1497)

- **Source statement**: Proposition 6.16 (L1492) writes, for $\theta = 2\pi a / m$ ($m \ge 1, a \in \{0, \dots, m - 1\}, \mathrm{Re}\, s > 1$), $\sum_{n \ge 1} e^{-\mathrm{i}\theta n} n^{-s} = m^{-s} \sum_{\chi \bmod m} \tau(\overline{\chi}, a)\,L(s, \chi)$.
- **Note**: Three normalization/support adjustments are needed in the second equality: (i) $L(s, \chi) = \sum_{n \ge 1} \chi(n) n^{-s}$ already incorporates $n^{-s}$, so the prefactor $m^{-s}$ from the Hurwitz zeta step does not carry over; (ii) character orthogonality modulo $m$ introduces $\frac{1}{\varphi(m)}$; and (iii) Dirichlet characters modulo $m$ vanish when $\gcd(n, m) > 1$, so summing over all $n \ge 1$ requires splitting by $d = \gcd(n, m) \mid m$. Even in the coprime case $(m, a, s) = (2, 1, 2)$, the literal RHS equals $-\pi^2/32$ while the LHS equals $-\eta(2) = -\pi^2/12$; at $(m, a, s) = (4, 2, 2)$, even $\frac{1}{\varphi(4)}\sum_{\chi \bmod 4} \tau(\overline{\chi}, 2) L(2, \chi) = -\pi^2/8 \ne -\pi^2/12$.
- **Compiling witnesses**: `Papers.arxiv_2509_12297.prop_lerch_L_unit_literal_false_coprime` and `Papers.arxiv_2509_12297.prop_lerch_L_unit_totient_only_false_noncoprime` ([`ErrataDetails.lean`](Papers/arxiv_2509_12297/ErrataDetails.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.LSeries_cexp_eq_hurwitzZeta_sum` (first equality, valid as stated), `Papers.arxiv_2509_12297.LSeries_cexp_coprime_eq_sum_LFunction` (coprime subseries with $\varphi(m)^{-1}$), and `Papers.arxiv_2509_12297.LSeries_cexp_eq_sum_divisors_LFunction` / `Papers.arxiv_2509_12297.polylog_inv_exp_two_pi_I_eq_sum_divisors_LFunction` (full decomposition over $d \mid m$) ([`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean)).

---

### 7. Omitted $m^{-s}$ Factor in the Lerch Deformation Statement (Section 6.3, Proposition 6.17, `fejer_kernel_lift.tex` L1505–1523)

- **Source statement**: Proposition 6.17 (L1511) writes $\mathrm{Li}_s(q^{-1}) = \sum_{r = 1}^m e^{-2\pi\mathrm{i} a r / m} R^{-r} \Phi(R^{-m}, s, r/m)$ for $q = R e^{2\pi\mathrm{i} a / m}$ ($R > 1, \mathrm{Re}\, s > 1$), whereas its proof sketch (L1521) derives $\sum_{r = 1}^m e^{-\mathrm{i}\theta r} R^{-r} m^{-s} \Phi(R^{-m}, s, r/m)$.
- **Note**: Because $\Phi(z, s, \alpha) = \sum_{k \ge 0} z^k (k + \alpha)^{-s}$ satisfies $(m k + r)^{-s} = m^{-s}(k + r/m)^{-s}$, the factor $m^{-s}$ from L1521 was omitted when transcribing L1511. At $(R, m, a, s) = (2, 2, 1, 2)$, $\mathrm{Li}_2(-1/2) \ne 0$, so omitting $2^{-2} = 1/4$ changes the value by a factor of $4$.
- **Compiling witness**: `Papers.arxiv_2509_12297.prop_lerch_deformation_missing_m_pow_false` ([`ErrataDetails.lean`](Papers/arxiv_2509_12297/ErrataDetails.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.polylog_inv_eq_hurwitzLerchZeta_sum` and `Papers.arxiv_2509_12297.tendsto_polylog_inv_nhdsGT_one` ([`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean)).

---

### 8. Phase-Locking Condition for Non-Real Complex Parameters $q$ (Section 6.3, Proposition 6.21, `fejer_kernel_lift.tex` L1565–1584)

- **Source statement and proof sketch**: Proposition 6.21 states that for any $q = R e^{\mathrm{i}\theta}$ ($R > 0$) and real zero $x \in \mathbb{R}$ of $\mathfrak{F}^{\sharp}(\cdot, q)$, $\tan(\theta x) = \frac{\theta S_1(x)}{1 + (\ln R) S_1(x)}$, justifying this at L1579 by writing *"For real $x$, the Fejér sum is real."*
- **Note**: While $F(x, i)/i^2 \in \mathbb{R}$ for real $x$, the weights $q^{-i} = R^{-i} e^{-\mathrm{i}\theta i}$ in $S_q(x) = \sum_{i \ge 2} q^{-i} \phi_i(x)$ are non-real for general $\theta \notin \pi\mathbb{Z}$, so $\mathrm{Im}\, S_q(x)$ need not vanish. Specifically, for $q = 2 e^{\mathrm{i}\pi/4}$ ($|q| = 2 > 1, \theta = \pi/4$) and the prime $x = 3$, $\mathfrak{F}^{\sharp}(3, q) = 0$ (`sharpIndicator_eq_zero_of_prime`), $\cos(3\pi/4) = -\sqrt{2}/2 \ne 0$, and $1 + (\ln 2) S_1(3) = 1 \ne 0$, yet $\mathrm{Im}\, S_q(3) \ne 0$ and $\tan(3\pi/4) = -1 \ne 0 = \frac{(\pi/4) S_1(3)}{1 + (\ln 2) S_1(3)}$. (When $q = -Q < 0$ is negative real, $\theta = \pi$, $q^{-i} \in \mathbb{R}$, so $\mathrm{Im}\, S_{-Q}(x) = 0$ holds automatically.)
- **Compiling witnesses**: `Papers.arxiv_2509_12297.sharpIndicator_two_mul_exp_pi_div_four_three_eq_zero_and_phase_locking_fails` ([`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean)) and `Papers.arxiv_2509_12297.prop_phase_locking_cos_zero_spurious` ([`ErrataDetails.lean`](Papers/arxiv_2509_12297/ErrataDetails.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.sharpIndicator_eq_zero_phase_condition`, `Papers.arxiv_2509_12297.sharpIndicator_eq_zero_tan`, `Papers.arxiv_2509_12297.sharpIndicator_neg_eq_zero_phase_condition`, and `Papers.arxiv_2509_12297.sharpIndicator_neg_eq_zero_tan` ([`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean)).

---

### 9. Appendix G Proof Displays for $q = -1$ and $q = -Q < -1$ (Appendix G, proofs of Proposition 6.2 & Proposition 6.24, `fejer_kernel_lift.tex` L2855 & L2882–2886)

- **Source proof displays**:
  1. In the Appendix G proof of Proposition 6.2, L2847–2851 decomposes $\mathfrak{S}_r(z) = 2\sum_{i \ge 2}(-r)^i(\phi_i(z) - \phi_\infty(z)) + 2\phi_\infty(z)\frac{r^2}{1 + r}$, whose second term tends to $\phi_\infty(z)$, but L2855 writes $\mathfrak{S}(z, -1) = \sum_{i \ge 2}(-1)^i(\phi_i(z) - \phi_\infty(z)) + \phi_\infty(z)$ without the prefactor $2$ on the series.
  2. In the Appendix G proof of Proposition 6.24 (whose main-text statement at L1625–1626 is $\sum_{n \ge 2}\mathfrak{F}(n, -Q) n^{-s} = Q(Q + 1)(\zeta(s) - 1)(\frac{1}{Q} - \eta_Q(s))$), L2884–2886 equates $\mathrm{Li}_s(-1/Q) + Q^{-1}$ with $-\eta_Q(s)$, dropping $+Q^{-1}$ in the final line L2886.
- **Note**: At $z = 2$, the true Abel limit is $\mathfrak{S}(2, -1) = 2$, whereas the L2855 expression without the factor $2$ evaluates to $1$. At $Q = 2, s = 2$, $\sum_{n \ge 2} \mathfrak{F}(n, -2) n^{-2} = 6(\zeta(2) - 1)(\frac{1}{2} - \eta_2(2)) \ne 6(\zeta(2) - 1)(-\eta_2(2))$.
- **Compiling witnesses**: `Papers.arxiv_2509_12297.prop_qminus1_appendix_missing_two_false` ([`ErrataDetails.lean`](Papers/arxiv_2509_12297/ErrataDetails.lean)) and `Papers.arxiv_2509_12297.LSeries_primeIndicator_neg_two_ne_omitted_inv` ([`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean)).
- **Amended theorems**: `Papers.arxiv_2509_12297.tendsto_abelFejerSum_locallyUniformly` ([`AlternatingRegime.lean`](Papers/arxiv_2509_12297/AlternatingRegime.lean)) and `Papers.arxiv_2509_12297.LSeries_primeIndicator_neg_ge_two` ([`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean)).

## Source & Attribution

- **Title**: *The Fejér–Dirichlet Lift: Entire Functions and $\zeta$-Factorization Identities*
- **Author(s)**: Sebastian Fuchs
- **Copyright**: Copyright © 2025 Sebastian Fuchs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12297 (`arXiv:2509.12297v1`); arXiv math.GM (2025); companion code/data archive DOI `10.5281/zenodo.17122709`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Conditional and conjectural statements**:
  - `Papers.arxiv_2509_12297.abs_psi_sub_self_le` (`RenormalizedLift.lean`, Section 3.4, Corollary 3.10 / Corollary (RH)) gives the bound $|\psi(x) - x| \le C\,x^{1/2}(\log x)^2$ using the classical `RH` axiom (detailed in `## Conditional Axiom Dependencies (RH / GRH)` below), while its conditional companion `Papers.arxiv_2509_12297.abs_psi_sub_self_le_of_riemannHypothesis` takes Mathlib's canonical `_root_.RiemannHypothesis` predicate as an explicit hypothesis under standard Lean axioms.
  - `UniquenessCompanionConjecture` (`CompanionZeros.lean`, Section 4.5, Conjecture 4.6) records the paper's open uniqueness conjecture for the original indicator $\mathfrak{F}(\cdot, q)$ on $(p - 1, p)$ as a `Prop` definition without assuming it; the proved three-window uniqueness criterion `unique_left_companion_zero_of_conditions` (Theorem E.9) is accompanied by a verified concrete witness at $(q, p, \alpha) = (100, 5, 1/100)$.
- **Source discrepancies**: Nine mathematical statement or proof-step discrepancies in `arXiv:2509.12297v1` were identified during formalization; each is documented in `## Formalization Notes` alongside compiling counterexample witnesses (`Errata.lean`, `ErrataDetails.lean`, and `LerchNegativeRegime.lean`) and sharp amended theorems.
- **Routine non-degeneracy guard**: In Lemma 6.18 (`primeIndicator_eq_zero_iff_residue_sum_eq_zero` in [`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean)), the equivalence $\mathfrak{F}(n, q) = 0 \iff \sum_{r=0}^{m-1} e^{-2\pi\mathrm{i} a r / m} S_r(n; R) = 0$ includes the explicit non-degeneracy guard `hq1 : q ≠ 1` (automatically discharged when $R > 1$ in `primeIndicator_eq_zero_iff_residue_sum_eq_zero_of_one_lt`), since at the degenerate boundary $R = 1, a = 0$ ($q = 1$) the prefactor $(q - 1)q$ vanishes while $S_0(n; 1) > 0$ for composite $n$.
- **Non-theorem material**: Empirical complex-zero and 3D plots (`Figures 1–12`), qualitative visual morphology heuristics, and the external Python check script (`real_zero_verifier.py`) are illustrative/computational rather than theorem statements; all mathematical definitions, lemmas, propositions, theorems, corollaries, and exact algebraic sample-numerics identities (including Section 5.4 Examples 1 and 2) are formalized.

## Conditional Axiom Dependencies (RH / GRH)

- `Papers.arxiv_2509_12297.abs_psi_sub_self_le` (companion proved strictly under standard Lean axioms: `Papers.arxiv_2509_12297.abs_psi_sub_self_le_of_riemannHypothesis`) — uses registered axiom `RH` (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, formally proved in Lean 4 by Levent Alpöge, Nov 20, 2026, https://alpo.ge/remark.pdf); formalizes Corollary 3.10 (`Corollary (RH)`, Section 3.4, `fejer_kernel_lift.tex:554-555`), stated conditionally in the source as `"Under the Riemann Hypothesis one has"`.

## Module Map

| Module | Source sections (`arXiv:2509.12297v1`) | Main formalized content |
|:--- |:--- |:--- |
| [`FejerKernel.lean`](Papers/arxiv_2509_12297/FejerKernel.lean) | §2, §3.1, §6.2, App. C | `fejerKernel`, `fejerTerm`, `fejerInf`, closed forms (Proposition 2.2, Lemma C.1), integer divisor filter, dyadic cascade (Lemma 6.10), strip bounds |
| [`FejerKernelBounds.lean`](Papers/arxiv_2509_12297/FejerKernelBounds.lean) | App. C–F | Sinc renormalization identity, $O_R(i^{-2})$ uniform bound, `phiReal`, exact integer derivatives up to order $3$ (Lemma F.8) |
| [`FejerKernelUniform.lean`](Papers/arxiv_2509_12297/FejerKernelUniform.lean) | App. D–F | Uniform $C^3$/$C^4$ bounds, Master Taylor bound (Lemma E.5), Lemma F.9, local quadratic Taylor expansions (Lemma F.8) |
| [`FDLift.lean`](Papers/arxiv_2509_12297/FDLift.lean) | §3.1–3.2, §3.5, §5.4 | `fdLift`, entireness, order $\le 1$, exponential type $\le 2\pi$ (Lemma 3.2, Corollary 3.5), Theorem 3.4, Möbius inversion, Lemma 3.13, Examples 1 & 2 ($\zeta(3)$ and $L(3, \chi_4) = \pi^3/32$) |
| [`RenormalizedLift.lean`](Papers/arxiv_2509_12297/RenormalizedLift.lean) | §3.4 (Track 1), App. C | `muLambda`, `renormalizedMuLambdaLift` (Theorem 3.8), spectral identity $-\zeta'(s)/\zeta(s)$, `abelMuLambdaLift`, truncated explicit formula bridge, Corollary 3.10 (`Corollary (RH)`) via `abs_psi_sub_self_le` & `abs_psi_sub_self_le_of_riemannHypothesis` |
| [`ExplicitFormula.lean`](Papers/arxiv_2509_12297/ExplicitFormula.lean) | §3.4 (Track 1) | `psiSymmetric`, Perron limit of `renormalizedMuLambdaLift`, exact symmetric explicit formula (Proposition 3.6) for all $x > 1$ |
| [`TwoVarLift.lean`](Papers/arxiv_2509_12297/TwoVarLift.lean) | §3.5 (Track 2), App. C | `twoVarLift`, `renormalizedTwoVarLift`, spectral differentiation at $s = 0$ (Proposition 3.12) |
| [`PrimeIndicator.lean`](Papers/arxiv_2509_12297/PrimeIndicator.lean) | §4.1–4.5, App. B, E | `rawSum`, `fejerSum`, `primeIndicator`, Lemma E.2, repaired Theorem 4.2, Proposition B.1, Theorem 4.3, Lemma E.1, Theorem 4.4 |
| [`WindowCurvature.lean`](Papers/arxiv_2509_12297/WindowCurvature.lean) | §4.6, App. E–F | `fejerMass`, three-window bounds (Lemma F.14, Lemma F.15), `curvatureK`, Lemma 4.13, Lemma F.5, `T3` (Lemma F.10) |
| [`CompanionZeros.lean`](Papers/arxiv_2509_12297/CompanionZeros.lean) | §4.5, App. E | Proposition 4.5, Corollary E.8, `UniquenessCompanionConjecture` (Conjecture 4.6), Theorem E.9 + concrete witness, Remark 4.7 |
| [`PeriodicNormalizer.lean`](Papers/arxiv_2509_12297/PeriodicNormalizer.lean) | §4.6, §6.4, App. F | `periodicNormalizer`, `sharpCorrector`, `sharpIndicator` (Definition 4.10), Lemma 4.12, Lemma F.6, Corollary F.7, Lemma F.3 |
| [`TangentMatched.lean`](Papers/arxiv_2509_12297/TangentMatched.lean) | §4.5–4.6, App. F | Repaired Lemma 4.11, `sharpCurvature`, `thresholdP0` (Definition F.12), Lemma F.11, Lemma F.13, repaired Proposition 4.14, Theorem 4.8, Theorem 4.9 |
| [`PolylogZeta.lean`](Papers/arxiv_2509_12297/PolylogZeta.lean) | §5.1–5.3, App. C | Theorem 5.1, repaired Corollary 5.2 & Remark 5.3, `qAnalogTau`, `qAnalogSigma`, entireness, Theorem 5.6, non-integer divergence |
| [`AlternatingRegime.lean`](Papers/arxiv_2509_12297/AlternatingRegime.lean) | §6.1–6.2, App. G | Abel-sense $q = -1$ indicators, Proposition 6.2, Proposition 6.4, Corollary 6.5, Proposition 6.6, Lemma 6.7, Theorem 6.11, Lemma 6.13 |
| [`LerchNegativeRegime.lean`](Papers/arxiv_2509_12297/LerchNegativeRegime.lean) | §6.3–6.4, App. G | Repaired Proposition 6.16, repaired Proposition 6.17, Lemma 6.18, Corollary 6.20, repaired Proposition 6.21, `weightedEta`, Proposition 6.24, Lemma 6.25 |
| [`Errata.lean`](Papers/arxiv_2509_12297/Errata.lean) | §4.2, §4.6, §5.1 | Compiling witnesses for Theorem 4.2, Corollary 5.2 (Rouché zero near $w_0 = -0.12 + 0.773\mathrm{i}$), and Lemma 4.11 |
| [`ErrataDetails.lean`](Papers/arxiv_2509_12297/ErrataDetails.lean) | §4.6, §6.3, App. D–G | Compiling witnesses for Proposition 4.14, Lemma F.8 item 1, Proposition 6.16, Proposition 6.17, Proposition 6.21, and Appendix G proof of Proposition 6.2 |
