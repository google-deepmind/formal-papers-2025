# Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ting Liu, Jinjin Ma, Binjie Chang, and Xinhua Xiong, *"Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums"* (`arXiv:2510.02041v1`).

## Formalization Notes

The notes below record minor typographical and boundary discrepancies in the compiled LaTeX source `riemann-zeta.tex` (`arXiv:2510.02041v1`), together with compiling Lean 4 counterexamples (`Papers/arxiv_2510_02041/ErrataCounterexamples.lean`) and the sharp amended statements formalized in the main modules.

### 1. Equality Printed Instead of Inequality in Lemma 3

- **Source location**: `riemann-zeta.tex`, Section 2, Lemma 3, Eq. (2), line 101 (`arXiv:2510.02041v1`).
- **Note**: Eq. (2) states
  $$\left| \int_a^b f(x) g'(x)\,dx \right| = 2 |f(a)| \max_{a \le x \le b} |g(x)|$$
  for differentiable $f, g$ with $f > 0$ decreasing. In general, the second mean value theorem and integration by parts give an upper bound ($\le$), not an equality ($=$).
- **Lean counterexample**: `Papers.arxiv_2510_02041.erratum1_lemma2_1_strict_inequality` in `Papers/arxiv_2510_02041/ErrataCounterexamples.lean` takes $[a, b] = [1, 2]$, $f(x) = x^{-1} > 0$ (strictly decreasing), and $g(x) = x - 1$, where $\left|\int_1^2 x^{-1}\,dx\right| = \log 2 < 2 = 2 |f(1)| \max_{1 \le x \le 2} |g(x)|$.
- **Formalized statement**: `Papers.arxiv_2510_02041.lemma2_1` (`Papers/arxiv_2510_02041/TrigIntegrals.lean`) proves the sharp inequality `|∫ x in a..b, f x * g' x| ≤ 2 * |f a| * M`.

### 2. Missing Lower Cutoff $a \ge e^2$ in Lemma 4

- **Source location**: `riemann-zeta.tex`, Section 2, Lemma 4, line 106 (`arXiv:2510.02041v1`).
- **Note**: Lemma 4 assumes only $b > a > \frac{t}{2\pi}$, $V \in \mathbb{Z}_{\ge 1}$, and $\sigma \ge 0$, and asserts in line 131 that $f(x) = \frac{\log x}{x^\sigma (2\pi v x \mp t)} > 0$ is decreasing on $[a, b]$. When $\sigma = 0$ and $0 < a < 1$, $\log a < 0$ makes the right-hand side $\frac{2 \log a}{a^\sigma (2\pi v a \pm t)}$ strictly negative (and on $(0, e^2)$, $x \mapsto \log x / (2\pi v x + t)$ is not decreasing). Throughout the paper (lines 296–312), Lemma 4 is applied only at $a = t \ge e^2$.
- **Lean counterexample**: `Papers.arxiv_2510_02041.erratum2_lemma2_2_rhs_neg_for_small_a` in `Papers/arxiv_2510_02041/ErrataCounterexamples.lean` takes $t = 1/2 > 0$, $v = 1$, $\sigma = 0$, $a = 1/4 > t/(2\pi)$, and $b = 1/2 > a$, where the printed right-hand side is strictly negative.
- **Formalized statement**: `Papers.arxiv_2510_02041.lemma2_2a_add`..`lemma2_2d` (`Papers/arxiv_2510_02041/TrigIntegrals.lean`) assume `Real.exp 2 ≤ a` in addition to `0 < t`, `t / (2 * Real.pi) < a`, and `a < b` (under the paper's standing regime $t > 0$).

### 3. Initial Interval $1 \le n \le 7$ in Lower-Tail Integral Bounds (Eqs. (12) and (14))

- **Source location**: `riemann-zeta.tex`, Section 3, Eq. (12), line 368, and Section 4, Eq. (14), line 390 (`arXiv:2510.02041v1`).
- **Note**: Eq. (12) writes
  $$\left|\sum_{n=1}^{[t]} \frac{\log n}{n^s}\right| \le \int_0^t \frac{\log u}{u^{1/2}}\,du = 2 t^{1/2}(\log t - 2), \quad t \ge e^2,$$
  and Eq. (14) writes the corresponding bound $2 t^{1/6}(\frac{1}{3} \log t - 2)$ for $\sum_{n \le t^{1/3}} (\log n)/n^s$ ($t \ge e^6$). Because $u \mapsto (\log u)/u^{1/2}$ is negative on $(0, 1)$ and increasing on $[1, e^2]$, the integral comparison holds for $n \ge 8 > e^2$, while at $t = e^2$ the right-hand side $2 t^{1/2}(\log t - 2)$ vanishes identically.
- **Lean counterexample**: `Papers.arxiv_2510_02041.erratum3_eq8_fails_at_exp_two` in `Papers/arxiv_2510_02041/ErrataCounterexamples.lean` evaluates both sides at $t = e^2$, where $2 (e^2)^{1/2} (\log(e^2) - 2) = 0 < \left\|\sum_{n=1}^{7} (\log n) n^{-(1/2 + i e^2)}\right\|$.
- **Formalized statement**: `Papers.arxiv_2510_02041.norm_sum_Icc_one_floor_le` (`Papers/arxiv_2510_02041/Theorem1.lean`) proves `‖∑ n ∈ Icc 1 ⌊u⌋₊, (log n) * n^(-s)‖ ≤ 2 * u^(1/2) * log u - 4 * u^(1/2) + 4.499` for all `u ≥ exp 2` and `t : ℝ`. In Theorem 1 (`theorem1_1`), pairing $I_1$ with $D(\lfloor t^2 \rfloor, s)$ absorbs the $4.499$ term within the stated `6.399` constant; in Theorem 2 (`theorem1_2`), `constQ6` includes the resulting `10.451` constant.

### 4. Upper Summation Limit in $S'_m(K)$ in Lemma 10

- **Source location**: `riemann-zeta.tex`, Section 4.2, Lemma 10, line 475 (`arXiv:2510.02041v1`).
- **Note**: Line 475 prints $S'_m(K) = \sum_{n=N+1}^{N+L} e^{2\pi i [f(n+m)-f(n)]}$ with upper limit $N + L$ instead of $N + K$ (Lemma 11, line 489, writes the intended upper limit $N_{j-1} + K$).
- **Lean counterexample**: `Papers.arxiv_2510_02041.erratum4_lemma4_3_upper_limit` in `Papers/arxiv_2510_02041/ErrataCounterexamples.lean` takes $N = 0$, $L = 2$, $M = 3 \ge 1$, and $f(n) = 1/2$ for $n = 3$ ($0$ otherwise), where the left-hand side is $\left\|\sum_{n=1}^{2} e^{2\pi i f(n)}\right\|^2 = \|1 + 1\|^2 = 4$, whereas the literal $S'_1(K) = e^0 + e^{\pi i} = 0$ and $S'_2(K) = e^{\pi i} + e^0 = 0$ give a right-hand side of $\frac{(2+3)\cdot 2}{3} = \frac{10}{3} < 4$.
- **Formalized statement**: `Papers.arxiv_2510_02041.lemma4_3` (`Papers/arxiv_2510_02041/VanDerCorputBounds.lean`) uses the intended upper limit `N + K` inside `max_{1 ≤ K ≤ L} |S'_m(K)|`.

### 5. Equality Printed Instead of Inequality in Lemma 13

- **Source location**: `riemann-zeta.tex`, Section 4.2, Lemma 13, lines 509–510 (`arXiv:2510.02041v1`).
- **Note**: Lines 509–510 print equalities $\sum_{m=1}^{M-1} (1 - \frac{m}{M}) m = \frac{1}{6} M^2$ and $\sum_{m=1}^{M-1} (1 - \frac{m}{M}) = \frac{1}{2} M$. Their exact values are $\frac{M^2 - 1}{6}$ and $\frac{M - 1}{2}$, which are bounded above by $\frac{1}{6} M^2$ and $\frac{1}{2} M$.
- **Lean counterexample**: `Papers.arxiv_2510_02041.erratum5_lemma4_6_strict_inequality` in `Papers/arxiv_2510_02041/ErrataCounterexamples.lean` evaluates both sums at $M = 2$, obtaining $1/2 \ne 2/3$ and $1/2 \ne 1$.
- **Formalized statement**: `Papers.arxiv_2510_02041.lemma4_6_linear` and `Papers.arxiv_2510_02041.lemma4_6_const` (`Papers/arxiv_2510_02041/VanDerCorputBounds.lean`) prove the upper bounds `≤ (1 / 6) * M ^ 2` and `≤ (1 / 2) * M`.

## Source & Attribution

- **Title**: *Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums*
- **Author(s)**: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua Xiong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2510.02041 (`arXiv:2510.02041v1`); arXiv math.NT (2025-10-02)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, lemmas, and main theorems of `arXiv:2510.02041v1` (`riemann-zeta.tex`, lines 1–580) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_02041`:

1. **Theorem 1 (`Papers.arxiv_2510_02041.theorem1_1`)**: For all $t \ge e^2$,
   $$\left|\zeta'\!\left(\frac{1}{2} + it\right)\right| \le 2 t^{1/2} \log t - 4 t^{1/2} + 8.047 \log t + 6.399.$$
2. **Theorem 2 (`Papers.arxiv_2510_02041.theorem1_2`)**: For all parameters $k > 1$, $\tau > 1$, $q \ge 2$, $t_1 \ge e^3$, $t_2 \ge e^6$ satisfying $q t_2^{-1/3} \le 1$, and all $t \ge e^6$,
   $$\left|\zeta'\!\left(\frac{1}{2} + it\right)\right| \le Q_1 t^{1/6} (\log t)^2 + Q_2 t^{1/6} \log t + Q_3 t^{1/6} + Q_4 (\log t)^2 + Q_5 \log t + Q_6,$$
   where `constQ1`..`constQ6` are given in closed form in terms of `constC1`..`constC11` (Lemma 9) and `constc1`..`constc6` (Lemma 14). In `constQ6`, the numerical constant term is $4.499 + 1.944 + 4.008 = 10.451$, arising from the sharp lower-tail estimate on $1 \le n \le t^{1/3}$ (`norm_sum_Icc_one_floor_le`) combined with Lemma 6 (`1.944`) and Eq. (15) (`4.008`).

## Module Map

- `Papers/arxiv_2510_02041.lean`: Umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2510_02041/TrigIntegrals.lean`: Second-mean-value oscillatory integral bounds (`lemma2_1`, `lemma2_2a_add`..`lemma2_2d`) and periodic sawtooth Fourier series integration (`sawtooth_fourier_integral_eq`).
- `Papers/arxiv_2510_02041/ZetaRepresentation.lean`: Truncated Euler–Maclaurin representation of $\zeta'(s)$, remainder bounds (`lemma2_3`, `norm_zetaErrE_le_of_exp_two_le`, `norm_zetaErrE_le_of_exp_six_le`), and vertex convexity for exponential sums (`lemma2_5`).
- `Papers/arxiv_2510_02041/TailSum.lean`: Euler–Maclaurin estimate for $\sum_{t < n \le t^2} (\log n)/n^s$ (`lemma2_4`).
- `Papers/arxiv_2510_02041/Theorem1.lean`: Sharp lower-tail Dirichlet polynomial bound (`norm_sum_Icc_one_floor_le`) and proof of Theorem 1 (`theorem1_1`).
- `Papers/arxiv_2510_02041/VanDerCorputBounds.lean`: First-derivative van der Corput oscillatory integral bound (`norm_integral_exp_two_pi_mul_I_le_of_deriv_pos`), Weyl–van der Corput A-process (`lemma4_3`), and discrete Fejér-weighted power-sum bounds (`lemma4_6_sqrt`, `lemma4_6_inv_sqrt`, `lemma4_6_linear`, `lemma4_6_const`).
- `Papers/arxiv_2510_02041/SawtoothOscillatoryBound.lean`: Stationary-phase sawtooth oscillatory integral estimates for the second-derivative van der Corput method.
- `Papers/arxiv_2510_02041/SecondDerivBounds.lean`: Continuous second-derivative van der Corput oscillatory integral bounds.
- `Papers/arxiv_2510_02041/SecondDerivArithmetic.lean`: Small-$x$ and $M = 0$ arithmetic reductions for the discrete second-derivative van der Corput estimate.
- `Papers/arxiv_2510_02041/SecondDerivSum.lean`: Discrete second-derivative van der Corput exponential sum bound (`lemma4_1`).
- `Papers/arxiv_2510_02041/DyadicExponentialSum.lean`: Dyadic Weyl–van der Corput inner-sum and differenced-phase bounds (`lemma4_4`, `lemma4_5`).
- `Papers/arxiv_2510_02041/DyadicZetaSum.lean`: Dyadic exponential-sum bound on $(t^{2/3}, t]$ (`constC1`..`constC11`, `lemma4_2`).
- `Papers/arxiv_2510_02041/Theorem2.lean`: Dyadic Weyl–van der Corput bound on $(t^{1/3}, t^{2/3}]$ (`constc1`..`constc6`, `lemma4_7`) and proof of Theorem 2 (`constQ1`..`constQ6`, `theorem1_2`).
- `Papers/arxiv_2510_02041/ErrataCounterexamples.lean`: Compiling Lean 4 counterexamples for the typographical and boundary discrepancies documented in `## Formalization Notes`.

## Source-to-Lean Fidelity Table

| Source (`riemann-zeta.tex`) | Kind | Lean Declaration | Carrier / Statement | Status | Notes |
| --- | --- | --- | --- | --- | --- |
| Theorem 1 (ll. 76–81, 361–378) | Theorem | `Papers.arxiv_2510_02041.theorem1_1` | `deriv riemannZeta (1/2 + t * I)` for `t ≥ exp 2` | Faithful | Proved unconditionally via `norm_sum_Icc_one_floor_le`, `lemma2_4`, and `norm_zetaTermA_add_B_add_C_le` |
| Theorem 2 (ll. 83–89, 540–547) | Theorem | `Papers.arxiv_2510_02041.theorem1_2` | `deriv riemannZeta (1/2 + t * I)` for `t ≥ exp 6` | Faithful | Explicit `constQ1`..`constQ6`; `constQ6` uses exact `10.451` constant |
| Lemma 3 (ll. 98–103) | Lemma | `Papers.arxiv_2510_02041.lemma2_1` | Interval integral `∫ x in a..b, f x * g' x` | Faithful (repaired) | Repaired `=` to `≤` (see `## Formalization Notes`, Item 1) |
| Lemma 4 (ll. 105–161) | Lemma | `lemma2_2a_add`, `lemma2_2a_sub`, `lemma2_2b_add`, `lemma2_2b_sub`, `lemma2_2c`, `lemma2_2d` | Oscillatory logarithmic sine/cosine integrals on `[a, b]` | Faithful (repaired) | Adds `exp 2 ≤ a` required for monotonicity when `σ = 0` (see `## Formalization Notes`, Item 2) |
| Truncation Eq. (4) (ll. 168–182) | Definition / Identity | `zetaTermA`..`zetaTermD`, `zetaErrE`, `deriv_riemannZeta_eq_neg_sum_add_err` | `deriv riemannZeta s` truncation at `N` | Faithful | Exact identity for `1 ≤ N`, `0 < s.re`, `s ≠ 1` |
| Lemma 5 (ll. 184–213) | Lemma | `lemma2_3`, `norm_zetaErrE_le_of_exp_two_le`, `norm_zetaErrE_le_of_exp_six_le` | `zetaErrE ⌊t^2⌋₊ (1/2 + t * I)` | Faithful | Symbolic bound (`t > 1`) and explicit numerical bounds (`t ≥ e^2`, `t ≥ e^6`) |
| Lemma 6 (ll. 224–325) | Lemma | `lemma2_4` | `∑_{t < n ≤ t^2} (log n) / n^s` for `t ≥ exp 2` | Faithful | Uses Euler summation (`euler_summation_Ioc`) and sawtooth Fourier series |
| Lemma 7 (ll. 327–359) | Lemma | `subsetExpMax`, `lemma2_5` | `∑ j : Fin n, a j * exp(I * x j)` | Faithful | Multilinear convexity on `[0, 1]^n` |
| Eq. (12) & Eq. (14) (ll. 368, 390) | Lemma | `norm_sum_Icc_one_floor_le` | `∑_{n=1}^{⌊u⌋₊} (log n) / n^s` for `u ≥ exp 2` | Faithful (repaired) | Adds `+ 4.499` from splitting `1 ≤ n ≤ 7` (see `## Formalization Notes`, Item 3) |
| Lemma 8 (ll. 399–408) | Lemma | `lemma4_1` | `∑_{n=N+1}^{N+L} exp(2π i f(n))` | Faithful | Complete second-derivative van der Corput proof |
| Lemma 9 (ll. 410–465) | Lemma | `constC1`..`constC11`, `lemma4_2` | `∑_{t^{2/3} < n ≤ t} (log n) / n^s` for `t ≥ exp 3` | Faithful | Dyadic partition with exact closed-form `constC1`..`constC11` |
| Lemma 10 (ll. 468–477) | Lemma | `lemma4_3` | Weyl–van der Corput differencing inequality | Faithful (repaired) | Uses intended upper limit `N + K` in `S'_m(K)` (see `## Formalization Notes`, Item 4) |
| Lemma 11 (ll. 479–491) | Lemma | `lemma4_4` | Dyadic van der Corput inner-sum bound | Faithful | Exact Eq. (22) |
| Lemma 12 (ll. 493–502) | Lemma | `lemma4_5` | Differenced logarithmic phase bound | Faithful | Exact Eq. (23) |
| Lemma 13 (ll. 504–512) | Lemma | `lemma4_6_sqrt`, `lemma4_6_inv_sqrt`, `lemma4_6_linear`, `lemma4_6_const` | Fejér-weighted finite sums over `1 ≤ m < M` | Faithful (repaired) | Repaired `=` to `≤` in linear and constant sums (see `## Formalization Notes`, Item 5) |
| Lemma 14 (ll. 514–538) | Lemma | `constc1`..`constc6`, `lemma4_7` | `∑_{t^{1/3} < n ≤ t^{2/3}} (log n) / n^s` for `t ≥ exp 6` | Faithful | Dyadic Weyl–van der Corput bound with explicit `constc1`..`constc6` |
