# Two Identities Involving Cohen–Ramanujan Expansions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, expansions, shifted convolution theorems, and asymptotic identities in **Arya Chandran and K. Vishnu Namboothiri**, *Two identities involving Cohen-Ramanujan expansions* (`arXiv:2503.12027`, posted 2025-12-06).

## Formalization Notes

The following four statement discrepancies were noted in the compiled LaTeX source (`2025-11-15-asymptotic-two-identities.tex`) of Arya Chandran and K. Vishnu Namboothiri, *Two identities involving Cohen-Ramanujan expansions* (`arXiv:2503.12027`). For each item, the formalization provides both a compiling Lean counterexample under all standing and local assumptions of the paper and the corresponding sharp amended statement.

### 1. Index Mismatch in Ramanujan's Jordan Totient Expansion (Eq. (4))

- **Source location**: `arXiv:2503.12027`, Section 1, displayed Equation (4) (`2025-11-15-asymptotic-two-identities.tex`, line 103).
- **Note**: Equation (4) is printed as
  $$\frac{J_k(n)}{n^k}\zeta(k+1) = \sum_{r=1}^{\infty}\frac{\mu(r)}{J_{s+1}(r)} c_r(n),$$
  with denominator $J_{s+1}(r)$ containing an unbound index $s$ instead of $k$.
- **Lean witness**: `Papers.arxiv_2503_12027.ramanujan_identity_s_ne_k_counterexample` and `Papers.arxiv_2503_12027.ramanujan_identity_s_ne_k_counterexample_int` (`Papers/arxiv_2503_12027/JordanExpansion.lean`) verify that for $k = 1$, $s = 2$, and $n = 1$, the left-hand side evaluates to $\zeta(2)$ while the right-hand side evaluates to $\zeta(3)$, which are unequal.
- **Amended statements**: `Papers.arxiv_2503_12027.ramanujan_jordanTotient_expansion` and `Papers.arxiv_2503_12027.ramanujan_jordanTotient_expansion_int` with denominator $J_{k+1}(r)$.

### 2. Missing Non-Vanishing Hypothesis for Asymptotic Equivalence in Theorem 2.2

- **Source location**: `arXiv:2503.12027`, Section 2, Theorem 2.2 (`2025-11-15-asymptotic-two-identities.tex`, lines 202–210), where Section 1 (line 122) defines $F(x) \sim G(x)$ by $\lim_{x \to \infty} F(x) / G(x) = 1$.
- **Note**: Under the stated hypotheses—absolutely convergent Cohen–Ramanujan expansions $f(n) = \sum_r \widehat{f}(r)\,c_r^s(n)$, $g(n) = \sum_k \widehat{g}(k)\,c_k^s(n)$ and $\sum_{r,k} \lvert\widehat{f}(r)\rvert\,\lvert\widehat{g}(k)\rvert (r^s k^s)^{1/2}\tau_s(r^s)\tau_s(k^s) < \infty$—the Cesàro limit $\lim_{N \to \infty} \frac{1}{N}\sum_{n=1}^N f(n)g(n+h) = \sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)$ holds unconditionally (`tendsto_shifted_convolution_cohenRamanujan`). However, if the main-term constant $\sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)$ equals $0$, the ratio $\frac{\sum_{n=1}^N f(n)g(n+h)}{N \cdot 0}$ is undefined (and `Asymptotics.IsEquivalent` requires the sum to vanish eventually).
- **Lean witness**: `Papers.arxiv_2503_12027.shifted_convolution_zero_main_term_counterexample` (`Papers/arxiv_2503_12027/ShiftedConvolution.lean`) exhibits $s = 1$, $h = 1$, $f(n) = 1$ ($\widehat{f} = \mathbf{1}_{\{1\}}$), and $g(n) = (-1)^n = c_2^1(n)$ ($\widehat{g} = \mathbf{1}_{\{2\}}$), which satisfy every hypothesis of Theorem 2.2, have $\sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^1(1) = 0$, and satisfy $\sum_{n=1}^{2m+1} f(n)g(n+1) = 1 \neq 0$ for all $m \in \mathbb{N}$, falsifying both `Asymptotics.IsEquivalent` and ratio convergence to $1$.
- **Amended statements**: `Papers.arxiv_2503_12027.tendsto_shifted_convolution_cohenRamanujan` (unconditional Cesàro limit), together with `Papers.arxiv_2503_12027.isEquivalent_shifted_convolution_cohenRamanujan` and `Papers.arxiv_2503_12027.tendsto_ratio_shifted_convolution_cohenRamanujan` under the explicit main-term non-vanishing condition $\sum_{r=0}^\infty \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h) \neq 0$.

### 3. Direct vs. $s$-th-Power Cohen–Ramanujan Arguments in Theorem 1.2 for $s > 1$

- **Source location**: `arXiv:2503.12027`, Section 1, Theorem 1.2 (`2025-11-15-asymptotic-two-identities.tex`, lines 125–130) and proof (lines 214–241).
- **Note**: In the proof of Theorem 1.2 (lines 215–228), Theorem 2.2—which applies to direct-argument Cohen–Ramanujan expansions $f(n) = \sum_r \widehat{f}(r)\,c_r^s(n)$—is applied to the coefficients $\widehat{f}_{s,a}(r) = \frac{\mu(r)}{J_{s+a}(r)\,\zeta(s+a)}$ from Theorem 1.1, whose expansion uses $c_r^s(n^s)$ rather than $c_r^s(n)$. For $s > 1$, the direct series $\sum_{r=1}^\infty \widehat{f}_{s,a}(r)\,c_r^s(n)$ evaluates to `powerTotientDensity s a n` ($\prod_{p^s \mid n}(1 - p^{-a})$) rather than $J_a(n) / n^a = \prod_{p \mid n}(1 - p^{-a})$. Consequently, the order-$s$ Euler-product constant `cohenTotientEulerConstant s a b m` governs the shifted correlation sum of `powerTotientDensity`, whereas the shifted Jordan totient sum $\sum_{n=1}^N \frac{J_a(n)}{n^a}\frac{J_b(n+h)}{(n+h)^b}$ is independent of $s$ and is asymptotic to $N \cdot \mathrm{cohenTotientEulerConstant}\;1\;a\;b\;h$.
- **Lean witness**: `Papers.arxiv_2503_12027.jordanTotient_shifted_not_asymptotic_thm12_rhs` (`Papers/arxiv_2503_12027/AsymptoticIdentity.lean`) verifies at $(s, a, b, m, k, h) = (2, 3, 3, 1, 1, 1)$ (where $m = 1$ has no prime divisors, so the $p \mid m$ factor is empty and unaffected by Item 4 below) that all hypotheses of Theorem 1.2 hold, `cohenTotientEulerConstant 1 3 3 1 < cohenTotientEulerConstant 2 3 3 1`, and $\sum_{n=1}^N \frac{J_3(n)}{n^3}\frac{J_3(n+1)}{(n+1)^3}$ fails both `Asymptotics.IsEquivalent` and ratio convergence to $1$ against $N \cdot \mathrm{cohenTotientEulerConstant}\;2\;3\;3\;1$.
- **Amended statements**: `Papers.arxiv_2503_12027.isEquivalent_powerTotientDensity_shifted` and `Papers.arxiv_2503_12027.tendsto_ratio_powerTotientDensity_shifted` for general $s \ge 1$ (`powerTotientDensity`), and `Papers.arxiv_2503_12027.isEquivalent_jordanTotient_shifted` and `Papers.arxiv_2503_12027.tendsto_ratio_jordanTotient_shifted` at $s = 1$ (`jordanTotient`).

### 4. Printed Numerator $p^{s-1}$ vs. $p^s - 1$ in the $p \mid m$ Euler Factor of Theorem 1.2

- **Source location**: `arXiv:2503.12027`, Section 1, Theorem 1.2 (`2025-11-15-asymptotic-two-identities.tex`, line 128).
- **Note**: The statement of Theorem 1.2 prints the $p \mid m$ local Euler factor as
  $$\Bigl(1 - \frac{1}{p^{s+a}}\Bigr)\Bigl(1 - \frac{1}{p^{s+b}}\Bigr) + \frac{p^{s-1}}{p^{a+b+2s}},$$
  whereas line 238 of the proof evaluates $c_p^s(m^s) = p^s - 1$ (`cohenTotientDivFactor`). Since $p^{s-1} < p^s - 1$ for every prime $p \ge 2$ and every $s > 1$ (e.g., $2^{2-1} = 2 < 3 = 2^2 - 1$), the printed constant `cohenTotientStmtTypoConstant s a b m` strictly differs from both `cohenTotientEulerConstant s a b m` and `cohenTotientEulerConstant 1 a b (m ^ s * k)` whenever $m$ has a prime divisor.
- **Lean witnesses**: `Papers.arxiv_2503_12027.powerTotientDensity_shifted_not_asymptotic_stmt_typo` and `Papers.arxiv_2503_12027.jordanTotient_shifted_not_asymptotic_stmt_typo` (`Papers/arxiv_2503_12027/AsymptoticIdentity.lean`) prove at $(s, a, b, m, k, h) = (2, 3, 3, 2, 1, 4)$ that all hypotheses of Theorem 1.2 hold, `cohenTotientEulerConstant 1 3 3 4 < cohenTotientStmtTypoConstant 2 3 3 2 < cohenTotientEulerConstant 2 3 3 2`, and both the shifted `powerTotientDensity` sum and the shifted `jordanTotient` sum fail `Asymptotics.IsEquivalent` and ratio convergence to $1$ against $N \cdot \mathrm{cohenTotientStmtTypoConstant}\;2\;3\;3\;2$.
- **Amended factor**: `Papers.arxiv_2503_12027.cohenTotientDivFactor` with numerator $p^s - 1$, used in `cohenTotientEulerConstant` across all amended Theorem 1.2 identities.

## Source & Attribution

- **Title**: *Two identities involving Cohen-Ramanujan expansions*
- **Author(s)**: Arya Chandran, K Vishnu Namboothiri
- **Source**: [https://arxiv.org/abs/2503.12027](https://arxiv.org/abs/2503.12027) (`arXiv:2503.12027v2`, `2025-11-15-asymptotic-two-identities.tex`)
- **Copyright**: Copyright © 2025 Arya Chandran, K Vishnu Namboothiri (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2503_12027.lean` and `Papers/arxiv_2503_12027/*.lean`, together with this `README.md`, constitute an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement Notice**: Nothing in this formalization implies any endorsement by or affiliation with the original authors or copyright holders.

## Mathematical Scope

All definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. All compiled results in Sections 1 and 2 of `2025-11-15-asymptotic-two-identities.tex` are formalized directly on integer, complex, and arithmetic-function objects from `Mathlib` and `PaperLib`:

- **Section 1 & Section 2 (first part)**: Cohen's $k$-vector trigonometric sum $c^k(n, r)$ and the bridge identity $c^s(n, r) = c_r^s(n^s)$, Jordan's totient product formula $J_k(n) = n^k \prod_{p \mid n}(1 - p^{-k})$, Cohen's totient $\varphi_k(r)$ and its equivalence $\varphi_k(r) = J_k(r)$ (with $\varphi_1 = \varphi$), divisor and reciprocal bounds $\sigma_0(n) \le n$, $\sigma_0(n) \le 2\sqrt{n}$, and $J_m(r)^{-1} \le \zeta(m)/r^m$, the $s$-power totient density $\prod_{p^s \mid n}(1 - p^{-k})$, the general Cohen–Ramanujan Euler-product series at arbitrary $n \ge 1$, Theorem 1.1 ($\frac{J_k(n)}{n^k}\zeta(s + k) = \sum_{q=1}^\infty \frac{\mu(q)}{J_{s+k}(q)} c_q^s(n^s)$), Sivaramakrishnan's $s$-vector expansion, and Ramanujan's classical $s = 1$ expansion.
- **Section 2, Theorem 2.2 (shifted convolution of Cohen–Ramanujan expansions)**: direct-argument ($c_r^s(n)$) and $s$-th-power-argument ($c_r^s(n^s)$) expansion predicates, full-period shifted orthogonality and Cesàro correlation limits, uniform $L^2$ and Cauchy–Schwarz correlation bounds, and Tannery dominated-convergence proof of the shifted convolution limit, together with guarded asymptotic equivalence (`Asymptotics.IsEquivalent`) and ratio-limit formulations when the main-term constant $\sum_r \widehat{f}(r)\,\widehat{g}(r)\,c_r^s(h)$ is nonzero.
- **Section 1 & Section 2, Theorem 1.2 (shifted totient asymptotics)**: local and global Euler-product constants `cohenTotientDivFactor`, `cohenTotientNondivFactor`, and `cohenTotientEulerConstant`, strict positivity, diagonal series evaluation at shifts $h = m^s k$ for $s$-power-free $k$, double-series product divisor-weight summability for $a, b > 1 + s / 2$, and sharp repaired asymptotic identities for `powerTotientDensity` (for general $s \ge 1$) and for normalized Jordan totients $J_a(n)/n^a$ (at $s = 1$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.12027`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2503_12027.lean` | Re-exports all three submodules below |
| §1 & §2 (Eqs. (2)–(5), Theorem 1.1) | `Papers/arxiv_2503_12027/JordanExpansion.lean` | `cohenVectorSum`, `cohenVectorSum_eq_cohenRamanujanSum_pow`, `jordanTotient_eq_pow_mul_prod_primeFactors_real`, `cohenTotient`, `cohenTotient_eq_jordanTotient`, `inv_jordanTotient_le_zeta_div_pow`, `powerTotientDensity`, `powerTotientDensity_mul_zeta_eq_tsum`, `jordanTotient_div_pow_mul_zeta_eq_tsum`, `jordanTotient_div_pow_mul_zeta_eq_tsum_cohenVectorSum`, `ramanujan_jordanTotient_expansion`, `ramanujan_identity_s_ne_k_counterexample` |
| §2 Definition 2.1 & Theorem 2.2 | `Papers/arxiv_2503_12027/ShiftedConvolution.lean` | `HasCohenRamanujanExpansion`, `HasPowCohenRamanujanExpansion`, `sum_Icc_cohenRamanujanSum_mul_shift`, `tendsto_inv_mul_sum_Icc_cohenRamanujanSum_mul_shift`, `sum_Icc_norm_sq_cohenRamanujanSum_le`, `norm_sum_Icc_cohenRamanujanSum_mul_shift_le`, `tendsto_shifted_convolution_cohenRamanujan`, `isEquivalent_shifted_convolution_cohenRamanujan`, `tendsto_ratio_shifted_convolution_cohenRamanujan`, `shifted_convolution_zero_main_term_counterexample` |
| §1 & §2 Theorem 1.2 | `Papers/arxiv_2503_12027/AsymptoticIdentity.lean` | `cohenTotientDivFactor`, `cohenTotientNondivFactor`, `cohenTotientEulerConstant`, `cohenTotientEulerConstant_eq_finset_prod_mul_tprod`, `cohenTotientEulerConstant_pos`, `jordanRamanujanCoeff`, `tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum`, `summable_weight_jordanRamanujanCoeff`, `isEquivalent_powerTotientDensity_shifted`, `tendsto_ratio_powerTotientDensity_shifted`, `isEquivalent_jordanTotient_shifted`, `tendsto_ratio_jordanTotient_shifted`, `jordanTotient_shifted_not_asymptotic_thm12_rhs`, `powerTotientDensity_shifted_not_asymptotic_stmt_typo`, `jordanTotient_shifted_not_asymptotic_stmt_typo`, `asymptoticIdentity_intended_domain_witness` |

See `## Formalization Notes` for four source statement discrepancies noted and resolved during formalization.
