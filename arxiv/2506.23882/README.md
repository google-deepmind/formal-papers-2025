# Formalization of `arxiv-2506.23882`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Staged source**: `Eulertotient-v5.tex` (`arXiv:2506.23882v2`), by Pei Gao and Qiyu Yang, *An improved upper bound for the distribution of iterated Euler totient functions*.

All counterexamples and amended statements below are formalized in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Discrepancy 1: Remainder Term in Abel Summation (Section 1.2, Remark 1, Eq. (1.11); applied in Section 2, Eq. (2.4))

1. **Exact compiled locations (`arXiv:2506.23882v2`)**:
   - **Section 1.2, Remark 1 (unnumbered display and Eq. (1.11))**:
     Starting from Pollack's `(1 + o(1))` asymptotic in Eq. (1.8),
     $$\sum_{n \le x} \phi_{k+1}(n) \sim \frac{3}{k! e^{k\gamma} \pi^2} \cdot \frac{x^2}{(\log_3 x)^k} \qquad (x \to \infty),$$
     Remark 1 applies Abel summation (Apostol 1976, Theorem 4.2) to deduce
     $$\sum_{n \le x} \frac{\phi_{k+1}(n)}{n} = (1 + o(1))\left[\frac{3}{k! e^{k\gamma} \pi^2} \frac{x}{(\log_3 x)^k} + \frac{3}{k! e^{k\gamma} \pi^2} \int_{2^-}^{x} \frac{1}{(\log_3 t)^k}\,dt\right] = \frac{6}{k! e^{k\gamma} \pi^2} \cdot \frac{x}{(\log_3 x)^k} + O\!\left(\frac{x}{(\log_3 x)^{k+1} \log_2 x \log x}\right)$$
     and uses this to state the initial counting bound in Eq. (1.11).
   - **Section 2, Eq. (2.4)**:
     Applies Eq. (1.11) with $k$ shifted to $k - 1$ and $c$ replaced by $\delta$ to bound $\#\{n \le x : \phi_k(n) \ge \delta n\}$ with the corresponding remainder $O\!\left(\frac{x}{\delta (\log_3 x)^k \log_2 x \log x}\right)$.
2. **Mathematical analysis**:
   - **Remainder inference**: A pure `(1 + o(1))` partial-sum asymptotic $\sum_{n \le t} f(n) = (1 + o(1)) \alpha t^2 / (\log_3 t)^k$ implies by Abel summation that $\sum_{n \le x} f(n)/n = 2\alpha x / (\log_3 x)^k + o(x / (\log_3 x)^k)$, because the $o(1)$ relative error multiplying the main term contributes $o(x / (\log_3 x)^k)$. Without an additional quantitative bound on the partial-sum error term in Eq. (1.8), the stronger secondary remainder $O\bigl(x / ((\log_3 x)^{k+1} \log_2 x \log x)\bigr)$ does not follow, even for nonnegative sequences $f \ge 0$. (In contrast, at $k = 0$ the stronger remainder does hold unconditionally from Mertens–Walfisz bounds for $\sum_{n \le t} \phi(n) - \frac{3}{\pi^2} t^2$.)
   - **Lower integration limit $2^-$**: In the unnumbered Abel-summation display of Remark 1, the integral $\int_{2^-}^{x} (\log_3 t)^{-k}\,dt$ is written from $2^-$ despite $(\log_3 t)^{-k}$ having singularities at $t = e$ ($\log_2 e = 0$) and $t = e^e$ ($\log_3(e^e) = 0$) for $k \ge 1$; formally one splits the Abel sum at a fixed cutoff $a > e^e$ (such as $a \ge \exp^{[4]}(1)$) and absorbs the bounded prefix into the remainder.
3. **Compiling Lean counterexample** (`Papers/arxiv_2506_23882/TotientAbelRemark.lean`):
   - `Papers.arxiv_2506_23882.not_abel_iterLog_strong_err_of_tendsto_asymptotic`: for every $k \in \mathbb{N}$ and $\alpha > 0$, constructs an explicit nonnegative sequence `f : ℕ → ℝ` (`f 0 = 0`, `∀ n, 0 ≤ f n`) satisfying
     $$\Bigl(\sum_{1 \le n \le t} f(n)\Bigr) - \frac{\alpha t^2}{(\log_3 t)^k} = o\!\left(\frac{t^2}{(\log_3 t)^k}\right),$$
     such that for every $C \in \mathbb{R}$ and $x_0 \in \mathbb{R}$ there exists $x \ge x_0$ with $x > \exp^{[3]}(1)$ and
     $$\left|\sum_{1 \le n \le x} \frac{f(n)}{n} - \frac{2\alpha x}{(\log_3 x)^k}\right| > \frac{C x}{(\log_3 x)^{k+1} \log_2 x \log x}.$$
4. **Amended statements**:
   - `Papers.arxiv_2506_23882.isLittleO_sum_div_sub_of_isLittleO_iterLog` (`Papers/arxiv_2506_23882/TotientAbelRemark.lean`): proves the sharp `o(x / (\log_3 x)^k)` Abel-summation asymptotic from the `(1 + o(1))` partial-sum hypothesis for any `f : ℕ → ℝ` with `f 0 = 0` and any $k \in \mathbb{N}$.
   - `Real.exists_abs_sum_div_sub_abel_iterLog_le` (`PaperLib/NumberTheory/Analytic/IteratedLogAbel.lean`): proves the quantitative $O\bigl(x / ((\log_3 x)^{k+1} \log_2 x \log x)\bigr)$ Abel-summation remainder under an explicit partial-sum error hypothesis of order $O\bigl(t^2 / ((\log_3 t)^{k+1} \log_2 t \log t)\bigr)$ starting at $a > \exp^{[3]}(1)$.
   - `Papers.arxiv_2506_23882.exists_abs_sum_div_totient_sub_iterLog_le` and `Papers.arxiv_2506_23882.exists_card_filter_totient_ge_le_abel_zero` (`Papers/arxiv_2506_23882/TotientAbelRemark.lean`): establish the $k = 0$ case unconditionally.

---

### Discrepancy 2: Parameter Choice $y = \exp((\log_3 x)^2)$ in Section 2, Eq. (2.5) and Condition (iv)

1. **Exact compiled location (`arXiv:2506.23882v2`)**:
   - Section 2, Eq. (2.5), condition (iv) (Eq. (2.11)), and the final parameter substitution leading to Eq. (2.13):
     Following the Erdős–Granville–Pomerance–Spiro (EGPS) bound in Section 1.1, Eq. (1.6) (Erdős–Granville–Pomerance–Spiro 1990, (4.2), p. 191) in the regime $y \le \frac{(c_2 k^{-1} \log_2 x)^k}{c_1 \log_2 x} + 1$ ($k \le c_3 \log_2 x$), Eq. (2.5) gives
     $$\#\{n \le x : P(y) \nmid \phi_k(n)\} \le \sum_{p \le y} \#\{n \le x : p \nmid \phi_k(n)\} = O\!\left(\frac{x}{(\log x)^{c_1}} \cdot \frac{y}{\log y}\right).$$
     The final substitution leading to Eq. (2.13) then sets $\delta = c(\log_3 x)^2$ and $y = \exp((\log_3 x)^2)$ inside Eq. (2.5) to obtain the error term $O\bigl(\frac{x \exp((\log_3 x)^2)}{(\log x)^{c_1} (\log_3 x)^2}\bigr)$ for $1 \le k \le \log_2 x / \log_4 x$.
2. **Mathematical analysis**:
   - **EGPS threshold failure**: For every fixed $k \ge 1$ and any $c_1, c_2 > 0$, the EGPS upper threshold $\frac{(c_2 k^{-1} \log_2 x)^k}{c_1 \log_2 x} + 1$ grows at most polynomially in $\log_2 x$ (for $k = 1$, it is the constant $c_2 / c_1 + 1$), whereas $y = \exp((\log_3 x)^2) = \exp((\log \log_2 x)^2)$ grows super-polynomially in $\log_2 x$. Thus $y = \exp((\log_3 x)^2)$ eventually exceeds the threshold in Eq. (1.6) and condition (iv) (Eq. (2.11)) for every fixed $k \ge 1$.
   - **Failure of the Eq. (2.5) bound at $k = 1$**: At $k = 1$ and $y = \exp((\log_3 x)^2)$, the estimate $\#\{n \le x : P(y) \nmid \phi(n)\} = O\bigl(\frac{x y}{(\log x)^{c_1} \log y}\bigr)$ does not hold. Since $p \mid \phi(n)$ only if $p^2 \mid n$ or some prime $q \equiv 1 \pmod p$ divides $n$, choosing a prime $p \in (y/2, y]$ by Bertrand's postulate and bounding $\sum_{q \le x,\, q \equiv 1 \pmod p} 1/q$ via Brun–Titchmarsh gives $\#\{1 \le n \le x : p \mid \phi(n)\} \le \lfloor x \rfloor_+ / 2$ for large $x$, hence $\#\{1 \le n \le x : P(y) \nmid \phi(n)\} \ge \lfloor x \rfloor_+ / 2 > x / 4$, while $\frac{x \exp((\log_3 x)^2)}{(\log x)^{c_1} (\log_3 x)^2} = o(x)$ for every $c_1 > 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2506_23882/SieveSplitting.lean`):
   - `Papers.arxiv_2506_23882.eventually_exp_iterLog_three_sq_gt_egps_threshold`: proves that for every $k \ge 1$ and $c_1, c_2 > 0$, $(c_2 k^{-1} \log_2 x)^k / (c_1 \log_2 x) + 1 < \exp((\log_3 x)^2)$ eventually as $x \to \infty$.
   - `Papers.arxiv_2506_23882.not_card_filter_not_primorial_dvd_totient_le_exp_iterLog_sq` (using `Papers.arxiv_2506_23882.prime_dvd_totient_imp_sq_dvd_or_exists_prime_modEq_one` and `Papers.arxiv_2506_23882.card_filter_prime_dvd_totient_le`): proves that for every $c_1 > 0$, $C \in \mathbb{R}$, and $x_0 \in \mathbb{R}$, there exists $x \ge x_0$ ($x > \exp^{[3]}(1)$) such that
     $$\#\{1 \le n \le x : P(\lfloor \exp((\log_3 x)^2) \rfloor_+) \nmid \phi(n)\} > \frac{C x \exp((\log_3 x)^2)}{(\log x)^{c_1} (\log_3 x)^2}.$$
4. **Amended statements**:
   - `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_rpow_log` (`Papers/arxiv_2506_23882/SieveSplitting.lean`): fixes a primorial cutoff $M = \lfloor y_0(c) \rfloor_+$ depending only on $c > 0$ (via Mertens' third theorem $\prod_{p \le y_0}(1 - 1/p) < c$) and applies the Fundamental Lemma totient congruence sieve (`Nat.exists_card_filter_not_primorial_dvd_totient_le`) to obtain an unconditional $O_c(x / (\log x)^\beta)$ bound ($\beta > 0$) uniform in $k \ge 1$.
   - `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le` and `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_atTop` (`Papers/arxiv_2506_23882/MainTheorem.lean`): combine this fixed-cutoff bound for $1 \le k < K_0(c)$ with the exponential halving bound `Papers.arxiv_2506_23882.card_filter_totient_iterate_ge_le_inv` for $k \ge K_0(c)$ to prove Theorem 1 (Eq. (1.10)) unconditionally across all $c > 0$, $c_1 \le 1$, $x > \exp^{[3]}(1)$, and $k \ge 1$.

---

### Formalization Conventions (Tacit Hypotheses Made Explicit)

- **Positivity $0 < c$ in Theorem 1**: Section 1.2, Theorem 1 (Eq. (1.10)) states $c < 1/2$ without printing $0 < c$, whereas Section 2 explicitly specifies $c > 0$ and $c$ appears in the denominator of Eq. (1.10). The formalization makes `0 < c` explicit in `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le` (and records in `Papers.arxiv_2506_23882.not_thm2_of_c_nonpos` that the bound fails for $c \le 0$).
- **Domain cutoff $x > \exp(\exp(\exp 1))$**: Required for $\log_3 x > 1$ and $\log_4 x > 0$ (`Papers.arxiv_2506_23882.one_lt_iterLog_two_div_iterLog_four`), keeping $\log$, $\log_2$, $\log_3$, $\log_4$, and fractional powers strictly inside their positive domain.

## Source & Attribution

- **Title**: *An improved upper bound for the distribution of iterated Euler totient functions*
- **Author(s)**: Pei Gao, Qiyu Yang
- **Copyright**: Copyright © 2025 Pei Gao, Qiyu Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23882 (`arXiv:2506.23882v2`; TeX source `Eulertotient-v5.tex`), arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All Lean modules in this formalization compile with zero `sorry`s in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or open-conjecture assumptions. All paper declarations live inside `namespace Papers.arxiv_2506_23882`.

* **Theorem 1 (Eq. (1.10))**: Formalized unconditionally—and generalized from the printed hypotheses $0 < c < 1/2$, $0 < c_1 \le 1$, and $1 \le k \le \log_2 x / \log_4 x$ to all $c > 0$, $c_1 \le 1$, $x > \exp(\exp(\exp 1))$, and $k \ge 1$—by `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le` and `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_atTop`.
* **Proof route & boundary**: Because two intermediate derivations in the paper (Remark 1's inference of an $O(x / ((\log_3 x)^{k+1} \log_2 x \log x))$ remainder from Pollack's `(1 + o(1))` asymptotic in Eq. (1.8), and Section 2's substitution $y = \exp((\log_3 x)^2)$ into the Erdős–Granville–Pomerance–Spiro bound in Eq. (2.5)) fail as stated (see `## Formalization Notes`), Theorem 1 is proved here unconditionally by splitting at $K_0(c) = \lfloor \log_2(1/c) \rfloor + 1$: exponential halving (`Papers.arxiv_2506_23882.card_filter_totient_iterate_ge_le_inv`) yields $O_c(1)$ for $k \ge K_0$, while a fixed-$c$ primorial cutoff via Mertens' third theorem and a Fundamental Lemma congruence sieve (`Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_rpow_log`) yields $O_c(x / (\log x)^\beta)$ uniformly for bounded $k \ge 1$.
* **Background citations**: Cited external results in Section 1.1 (Alaoglu–Erdős 1944, Luca–Pomerance 2002, Erdős 1967, Erdős–Granville–Pomerance–Spiro 1990, Indlekofer–Kátai 2004, Pollack 2011, and Dixit–Bhattacharjee 2024) serve as literature context; the formalization proves the unconditional $k = 0$ reciprocal-totient Abel asymptotic (`Papers.arxiv_2506_23882.exists_abs_sum_div_totient_sub_iterLog_le`), the Erdős (1967) asymptotic scale comparison (`Papers.arxiv_2506_23882.isLittleO_rpow_log_neg_inv_iterLog_three`), and the unconditional fixed-modulus primorial congruence sieve (`PaperLib.NumberTheory.Sieve.TotientCongruenceSieve`) directly.

---

## Module Architecture

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2506_23882.lean` | 107 | Re-export umbrella and package overview |
| `Papers/arxiv_2506_23882/TotientAbelRemark.lean` | 1,350 | Counting set $\mathcal{T}_k(c, x)$, Euler products, $k = 0$ unconditional Abel summation, general-$k$ `(1 + o(1))` Abel transfer, Erdős (1967) comparison, and Remark 1 counterexample |
| `Papers/arxiv_2506_23882/SieveSplitting.lean` | 602 | Halving sharpness ($c < 1/2$), exponential cutoff bound, primorial splitting, $O_c(x / (\log x)^\beta)$ sieve bound, domain range $1 < \log_2 x / \log_4 x$, and $y = \exp((\log_3 x)^2)$ refutation |
| `Papers/arxiv_2506_23882/MainTheorem.lean` | 362 | Generalized unconditional Theorem 1 (Eq. (1.10)), `Filter.atTop` form, joint intended-domain non-vacuity witness, and $c > 0$ necessity witness |
| **Total** | **2,421** | **4 `.lean` files (`0` `sorry`, standard Lean axioms only)** |

Supporting reusable definitions and theorems are imported from `PaperLib.NumberTheory.ArithmeticFunction.IteratedTotient`, `PaperLib.NumberTheory.ArithmeticFunction.TotientSum`, `PaperLib.NumberTheory.Sieve.TotientCongruenceSieve`, and `PaperLib.NumberTheory.Analytic.IteratedLogAbel`.

---

## Source Correspondence (`Eulertotient-v5.tex`, `arXiv:2506.23882v2`)

| Source Location | Mathematical Content | Lean Declarations (`Papers.arxiv_2506_23882.*`) | Module |
|:--- |:--- |:--- |:--- |
| Section 1.1, Eq. (1.1) | Euler product $\phi(n) = n \prod_{p \mid n}(1 - 1/p)$ and iterated analogue | `totient_euler_product_of_pos`, `totient_iterate_succ_euler_product` | `TotientAbelRemark` |
| Section 1.2, Theorem 1, Eq. (1.10) | Main upper bound for $\#\{1 \le n \le x : \phi_{k+1}(n) \ge cn\}$ (`GENERALIZES` to $c > 0$, $c_1 \le 1$, $x > \exp^{[3]}(1)$, $k \ge 1$) | `exists_card_filter_totient_iterate_ge_le`, `exists_card_filter_totient_iterate_ge_le_atTop`, `exists_nonempty_totientIterateGeSet_intendedDomain`, `not_thm2_of_c_nonpos` | `MainTheorem` |
| Section 1.2, Remark 1 (`k = 0`) & Eq. (1.11) | Unconditional $k = 0$ reciprocal-totient Abel summation and counting bound | `exists_abs_sum_div_totient_sub_le_sq_log`, `exists_abs_sum_div_totient_sub_iterLog_le`, `exists_card_filter_totient_ge_le_abel_zero` | `TotientAbelRemark` |
| Section 1.2, Remark 1 (`k ≥ 0`), Eq. (1.8), Eq. (1.11), & Section 2, Eq. (2.4) | General-$k$ `(1 + o(1))` Abel transfer and counterexample to stronger $O(\dots)$ remainder from `(1 + o(1))` alone | `isLittleO_sum_div_sub_of_isLittleO_iterLog`, `not_abel_iterLog_strong_err_of_tendsto_asymptotic` | `TotientAbelRemark` |
| Section 1.1–1.2, Eqs. (1.3)–(1.5) | Comparison showing $(\log x)^{-\alpha} = o((\log_3 x)^{-m})$ (Erdős 1967 bounds are sharper for $k = 1, 2, 3$) | `isLittleO_rpow_log_neg_inv_iterLog_three` | `TotientAbelRemark` |
| Section 2, optimality of $c < 1/2$ | At most two $n \le x$ satisfy $\phi_{k+1}(n) \ge cn$ when $c \ge 1/2$, $k \ge 1$; cutoff bound $\le 1/c$ when $2^{-k} \le c$ | `card_filter_totient_iterate_ge_half_le_two`, `card_filter_totient_iterate_ge_le_inv` | `SieveSplitting` |
| Section 2, Eq. (2.2) & fixed-cutoff splitting | Primorial non-divisibility implication and unconditional uniform $O_c(x / (\log x)^\beta)$ upper bound | `not_primorial_dvd_totient_of_totient_iterate_ge`, `exists_card_filter_totient_iterate_ge_le_rpow_log` | `SieveSplitting` |
| Section 2, range $1 \le k \le \log_2 x / \log_4 x$ | Non-emptiness $\log_4 x > 0$ and $\log_2 x / \log_4 x > 1$ for $x > \exp^{[3]}(1)$ | `one_lt_iterLog_two_div_iterLog_four` | `SieveSplitting` |
| Section 1.1, Eq. (1.6); Section 2, Eq. (2.5), cond. (iv) (Eq. (2.11)), & Eq. (2.13) ($y = \exp((\log_3 x)^2)$) | Divisibility classification, Brun–Titchmarsh bound, EGPS threshold violation, and $k = 1$ refutation of Eq. (2.5) at $y = \exp((\log_3 x)^2)$ | `prime_dvd_totient_imp_sq_dvd_or_exists_prime_modEq_one`, `card_filter_prime_dvd_totient_le`, `eventually_exp_iterLog_three_sq_gt_egps_threshold`, `not_card_filter_not_primorial_dvd_totient_le_exp_iterLog_sq` | `SieveSplitting` |
