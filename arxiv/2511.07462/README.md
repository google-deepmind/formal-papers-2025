# Formalization of *Integral Formulas for the Noncentral Tanny-Dowling Polynomials* (`arXiv:2511.07462v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper:** Mahid M. Mangontarum, Norlailah M. Madid, and Asnawi A. Campong, *Integral Formulas for the Noncentral Tanny-Dowling Polynomials*, European Journal of Pure and Applied Mathematics **18(4)** (2025), Article 6743 (`arXiv:2511.07462v1`, DOI: `10.29020/nybg.ejpam.v18i4.6743`, staged source `Integral_Formulas_for_the_Noncentral_Tanny-Dowling_polynomials.tex`).

All core identities and theorems established in Section 2—the generalized Kellner integral (Theorem 1), the explicit noncentral Whitney Bernoulli formula (Corollary 3), the generalized Worpitzky identity (Remark 4), and Boyadzhiev-type integral representations for $\widetilde{F}_{m, a}(n; x)$ and its exponential generating function (Theorems 5 and 7)—hold cleanly once the convergence domain in Theorem 7 is made explicit and three statement/typographical discrepancies in the TeX source are corrected.

---

### 1. Omitted Convergence Domain in Theorem 7

- **Source location:** `arXiv:2511.07462v1`, Section 2, Theorem 7 (Eq. (23), lines 245–250).
- **Printed statement:** Without specifying restrictions on $m$ or $z$, Theorem 7 writes
  $$\sum_{n=0}^{\infty}\widetilde{F}_{m,a}(n;x)\frac{z^n}{n!}=\int_{0}^{\infty}\exp\!\left[-az-\lambda\left(1-\frac{x}{m}(e^{mz}-1)\right)\right]d\lambda.$$
- **Discrepancy:** Outside the convergence domains of the left-hand exponential generating series and the right-hand improper Laplace integral, each side can diverge independently:
  1. The exponential generating series converges iff $|z| < R(m, x)$, where $R(m, x) \in (0, \infty]$ is the distance in $\mathbb{C}$ from $0$ to the nearest zero of $m - x(e^{m z} - 1)$ (for instance $R(1, 1) = \log 2$). When $x = 1$, $m = 1$, $a = 0$, and $z = -1$, the improper integral on the right converges because $1 - (e^{-1} - 1) = 2 - e^{-1} > 0$, whereas the left-hand series has $n$-th term $w_n (-1)^n / n!$ with $|w_n (-1)^n / n!| \ge 1$ and diverges.
  2. Conversely, the improper integral $\int_0^\infty \exp\bigl(-a z - \lambda (1 - \frac{x}{m}(e^{m z} - 1))\bigr)\,d\lambda$ converges iff $1 - \frac{x}{m}(e^{m z} - 1) > 0$. At $(m, a, x, z) = (1, 0, 1, 1)$, $1 - (e - 1) = 2 - e < 0$, so the integrand grows exponentially as $\lambda \to \infty$ and is not integrable on $(0, \infty)$.
- **Counterexamples:**
  - `Papers.arxiv_2511_07462.not_summable_noncentralTannyDowlingPoly_neg_one` proves that at $m = 1, a = 0, x = 1, z = -1$ the left-hand series is not summable even though the right-hand integrand is integrable on $(0, \infty)$.
  - `Papers.arxiv_2511_07462.not_integrableOn_noncentralTannyDowling_integrand_one` proves that at $m = 1, a = 0, x = 1, z = 1$ the right-hand integrand is not integrable on $(0, \infty)$.
- **Amended statements:**
  - `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_eq_integral` and `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral` prove the identity for all $m > 0$, $a, x, z \in \mathbb{R}$ in the sharp convergence interval $|z| < R(m, x)$ (`Papers.arxiv_2511_07462.noncentralTannyDowlingRadius`), showing via `Papers.arxiv_2511_07462.one_sub_div_mul_exp_sub_one_pos` that $1 - \frac{x}{m}(e^{m z} - 1) > 0$ holds automatically throughout $|z| < R(m, x)$.
  - `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral_of_abs_lt` provides the elementary sufficient condition $|x|(e^{m|z|} - 1) < m$ under which termwise integration via Fubini/dominated convergence is justified.

---

### 2. Lower Summation Limit at `n = 0` in Equation (9)

- **Source location:** `arXiv:2511.07462v1`, Section 1, Equation (9) (line 113).
- **Printed statement:** The paper writes the Stirling–Bernoulli explicit formula as
  $$B_n = \sum_{k=1}^{n} (-1)^k \frac{k!}{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}.$$
- **Discrepancy:** Under standard convention, the empty sum $\sum_{k=1}^{0} (\cdots)$ evaluates to $0$, whereas $B_0 = 1$ (which matches Equation (8) and Corollary 3 / Equation (17) specialized at $m = 1, a = 0$, both of which sum from $k = 0$).
- **Counterexample (`Papers.arxiv_2511_07462.bernoulli_zero_ne_sum_Icc_one`):** Proves in Lean that `bernoulli 0 = 1 ≠ 0 = ∑ k ∈ Finset.Icc 1 0, (-1)^k * (k! / (k + 1)) * StirlingS2 0 k`.
- **Amended statements:**
  - `Papers.arxiv_2511_07462.bernoulli_eq_sum_stirlingSecond` sums from $k = 0$ to $n$ and holds for all $n \in \mathbb{N}$.
  - `Papers.arxiv_2511_07462.bernoulli_eq_sum_Icc_one_stirlingSecond` retains the lower limit $k = 1$ under the explicit hypothesis $1 \le n$.

---

### 3. Exponent Misprint in Equation (20) (Noncentral Dowling EGF)

- **Source location:** `arXiv:2511.07462v1`, Section 2, Equation (20) (line 211).
- **Printed statement:** The exponential generating function of the noncentral Dowling polynomials $\widetilde{D}_{m, a}(n; x)$ is printed as
  $$\sum_{n=0}^{\infty}\widetilde{D}_{m,a}(n;x)\frac{z^n}{n!} = e^{-az + (emz - a)(x/m)}.$$
- **Discrepancy:** Evaluating the right-hand side of Equation (20) at $x = m = 1, a = 0$ would yield $e^{e z}$ instead of the Touchard exponential generating function $e^{e^z - 1}$ (`\widetilde{D}_{1, 0}(n; 1) = \phi_n(1) = B_n^{\mathrm{Bell}}`), and at $z = 0$ with $a \ne 0$ would evaluate to $e^{-a x / m} \ne 1 = \widetilde{D}_{m, a}(0; x)$. The intended exponent is `-a z + (e^{m z} - 1)(x / m)` (which is indeed the expression used by the authors in the proof of Theorem 7 on line 259).
- **Counterexample (`Papers.arxiv_2511_07462.dowlingExp_misprint_ne_eval_zero`):** Proves in Lean at $(m, a, x, z) = (1, 2, 1, 0)$ that the generating series evaluates to $1$, whereas both literal readings of the misprinted exponent yield $e^{-1} \ne 1$ and $e^{-2} \ne 1$.
- **Amended statements (`Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial_complex`, `Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial`):** Prove unconditionally for all $m \ne 0$ and all $a, x, z \in \mathbb{C}$ (or $\mathbb{R}$) that
  $$\sum_{n=0}^{\infty} \widetilde{D}_{m, a}(n; x) \frac{z^n}{n!} = \exp\!\left(-a z + (e^{m z} - 1) \frac{x}{m}\right).$$

---

### 4. Minor Typographical Notes in Source TeX

The following minor typographical slips in the LaTeX source have no impact on the mathematical statements formalized cleanly in Lean:

- **Equation (4) (line 92):** The specialization $w_n := w_n(1)$ includes a stray `x^k` factor at the end of $\sum_{k=0}^{n} k! \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ (the intended constant sum $\sum_{k=0}^{n} k! \genfrac{\{}{\}}{0pt}{}{n}{k}$ is formalized in `Papers.arxiv_2511_07462.eval_fubini_one`).
- **Equation (7) (line 105):** The Bernoulli EGF writes $x^k$ in place of $x^n$ inside $\sum_{n=0}^{\infty} B_n \frac{x^k}{n!} = \frac{x}{e^x - 1}$.
- **Equation (12) (line 125):** The exponent inside Boyadzhiev's geometric-polynomial EGF writes $e^x$ in place of $e^z$ (and Remark 8 on line 266 omits a closing parenthesis).
- **Equation (14) (line 135):** The summation index starts at $n = k$ instead of $n = 0$ in $\sum_{n=k}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}$.
- **Theorem 1 proof (line 158) and Remark 4 (line 196):** The evaluation bar in line 158 prints `\biggl|^{0}_{1}` rather than `\biggl|^{0}_{-1}` (though the next line evaluates at $x = 0$ minus $x = -1$ correctly), and the outer summation index in Equation (18) (line 196) writes `\sum_{j=0}^{n}\sum_{j=0}^{k}` instead of `\sum_{k=0}^{n}\sum_{j=0}^{k}`.

## Source & Attribution

- **Title**: Integral Formulas for the Noncentral Tanny-Dowling Polynomials
- **Authors**: Mahid M. Mangontarum, Norlailah M. Madid, and Asnawi A. Campong
- **Copyright**: Copyright © 2025 Mahid M. Mangontarum, Norlailah M. Madid, and Asnawi A. Campong (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2511.07462 (`arXiv:2511.07462v1`, TeX source `Integral_Formulas_for_the_Noncentral_Tanny-Dowling_polynomials.tex`; published in *European Journal of Pure and Applied Mathematics*, Vol. 18(4) (2025), Article 6743, DOI: https://doi.org/10.29020/nybg.ejpam.v18i4.6743)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2511_07462.lean` and `Papers/arxiv_2511_07462/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, formulas, theorems, corollaries, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of Mangontarum, Madid, and Campong (`arXiv:2511.07462v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorem axioms and assuming no open conjectures:

1. **Noncentral Whitney Numbers, Polynomial Families & Formal EGFs (`NoncentralWhitney.lean`)**: Defines the noncentral Whitney numbers of the second kind $\widetilde{W}_{m, a}(n, k)$, noncentral Dowling polynomials $\widetilde{D}_{m, a}(n; x)$, and noncentral Tanny–Dowling polynomials $\widetilde{F}_{m, a}(n; x)$ over arbitrary commutative rings, proving closed-form alternating binomial sums, binomial–Stirling expansions, $(m, a) = (1, 0)$ specializations to Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n}{k}$, canonical Touchard (exponential) polynomials `Polynomial.touchardPoly`, canonical Fubini (geometric) polynomials `Polynomial.fubini`, and canonical ordered Bell numbers `Nat.orderedBell` ($w_n = w_n(1)$), as well as their formal exponential generating series identities in $R\llbracket Z \rrbracket$.
2. **Generalized Kellner Integral & Worpitzky Formulas (`KellnerWorpitzky.lean`)**: Proves Theorem 1 ($\int_{-1}^{0} \widetilde{F}_{m, a}(n; m x)\, \mathrm{d}x = m^n B_n(-a/m)$), the analytic generating-series integral evaluation over $[-1, 0]$, Kellner's classical identity (Remark 2 / Eq. (6)), Corollary 3's explicit noncentral Whitney expansion of $B_n(-a/m)$ (Eq. (17)), the generalized and classical Worpitzky identities (Remark 4 / Eq. (18) and Eq. (8)), and the classical Stirling–Bernoulli identity (Eq. (9), together with the $n = 0$ counterexample witness when summing from $k = 1$).
3. **Laplace–Gamma Integrals & Analytic Dowling EGF (`DowlingAnalyticEGF.lean`)**: Proves the Gamma factorial integral (Eq. (19)), Theorem 5's improper Laplace–Gamma integral expressing $\widetilde{F}_{m, a}(n; x)$ in terms of $\widetilde{D}_{m, a}(n; x \lambda)$ (Eq. (21)) together with Boyadzhiev's specialization (Remark 6 / Eqs. (11) and (22)), and the entire complex and real exponential generating functions of $\widetilde{D}_{m, a}(n; x)$ (Eq. (20), refuting both literal readings of the misprinted exponent and proving the amended identity).
4. **Boyadzhiev-Type Integral EGFs & Sharp Convergence Domain (`BoyadzhievIntegrals.lean`)**: Proves Theorem 7's Boyadzhiev-type integral representation of the exponential generating function of $\widetilde{F}_{m, a}(n; x)$ (Eq. (23)) on its sharp convergence domain $|z| < R(m, x)$ (plus Remark 8 / Eqs. (3), (5), (12), (24) and concrete divergence witnesses outside the convergence disk).

Three mathematical/printing discrepancies in the source TeX (summation lower limit in Eq. (9), exponent misprint in Eq. (20), and omitted convergence domain in Theorem 7), along with minor typographical notes, are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source Location (`Integral_Formulas_for_the_Noncentral_Tanny-Dowling_polynomials.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_07462/NoncentralWhitney.lean` | §1 Eqs. (1)–(5), (10), (13)–(14) (lines 80–96, 117, 131–136), §2 Remark 4 (line 192), Dowling definition (line 207) | `Papers.arxiv_2511_07462.noncentralWhitneySecond`, `Papers.arxiv_2511_07462.noncentralDowlingPoly`, `Papers.arxiv_2511_07462.noncentralTannyDowlingPoly`, `Papers.arxiv_2511_07462.eval_touchardPoly_eq_sum`, `Papers.arxiv_2511_07462.eval_fubini_eq_sum`, `Papers.arxiv_2511_07462.eval_fubini_one`, `Papers.arxiv_2511_07462.noncentralWhitneySecondSeries`, `Papers.arxiv_2511_07462.noncentralTannyDowlingSeries`, `Papers.arxiv_2511_07462.fubiniSeries_mul_one_sub`, `Papers.arxiv_2511_07462.orderedBellSeries_mul_two_sub_exp` |
| `Papers/arxiv_2511_07462/KellnerWorpitzky.lean` | §1 Eqs. (6), (8), (9) (lines 101–113), §2 Theorem 1 (Eqs. (15)–(16)), Remark 2, Corollary 3 (Eq. (17)), Remark 4 (Eq. (18)) (lines 143–199) | `Papers.arxiv_2511_07462.intervalIntegral_noncentralTannyDowlingPoly`, `Papers.arxiv_2511_07462.intervalIntegral_noncentralTannyDowlingPoly_nat`, `Papers.arxiv_2511_07462.intervalIntegral_fubini`, `Papers.arxiv_2511_07462.aeval_bernoulli_eq_sum_noncentralWhitneySecond`, `Papers.arxiv_2511_07462.aeval_bernoulli_eq_double_sum`, `Papers.arxiv_2511_07462.bernoulli_eq_double_sum_worpitzky`, `Papers.arxiv_2511_07462.bernoulli_eq_sum_stirlingSecond`, `Papers.arxiv_2511_07462.bernoulli_eq_sum_Icc_one_stirlingSecond`, `Papers.arxiv_2511_07462.bernoulli_zero_ne_sum_Icc_one`, `Papers.arxiv_2511_07462.intervalIntegral_exp_div_one_sub_mul_exp_sub_one`, `Papers.arxiv_2511_07462.hasSum_intervalIntegral_noncentralTannyDowlingPoly` |
| `Papers/arxiv_2511_07462/DowlingAnalyticEGF.lean` | §1 Eq. (11) (line 121), §2 Eqs. (19)–(20), Theorem 5 (Eq. (21)), Remark 6 (Eq. (22)) (lines 201–242) | `Papers.arxiv_2511_07462.integral_pow_mul_exp_neg`, `Papers.arxiv_2511_07462.integral_noncentralDowlingPoly_mul_exp_neg`, `Papers.arxiv_2511_07462.integral_touchardPoly_mul_exp_neg`, `Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial_complex`, `Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial`, `Papers.arxiv_2511_07462.dowlingExp_misprint_ne_eval_zero` |
| `Papers/arxiv_2511_07462/BoyadzhievIntegrals.lean` | §1 Eqs. (3), (5), (12), (14) (lines 88, 96, 125, 135), §2 Theorem 7 (Eq. (23)), Remark 8 (Eq. (24)) (lines 245–269) | `Papers.arxiv_2511_07462.noncentralTannyDowlingRadius`, `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_div_factorial`, `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_eq_integral`, `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral`, `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral_of_abs_lt`, `Papers.arxiv_2511_07462.tsum_eval_fubini_eq_integral`, `Papers.arxiv_2511_07462.not_summable_noncentralTannyDowlingPoly_neg_one`, `Papers.arxiv_2511_07462.not_integrableOn_noncentralTannyDowling_integrand_one` |
| `Papers/arxiv_2511_07462.lean` | Paper umbrella re-exporting all modules | Re-exports all modules above |
