# On Asymptotic Behavior of Almost Surely Extreme Values of Independent Random Variables (`arXiv:2503.20487v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kateryna Akbash and Ivan Matsak, *"On asymptotic behavior of almost surely extreme values of independent random variables"* (`arXiv:2503.20487v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in Kateryna Akbash and Ivan Matsak, *"On asymptotic behavior of almost surely extreme values of independent random variables"* (`arXiv:2503.20487v1`, `main.tex`), together with Lean 4 counterexamples on the paper's exact setting and amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 1, Eq. (3) (line 132): Zero-Probability Threshold for Unit-Rate Exponential Lower Envelopes

* **Source statement**: For i.i.d. unit-rate exponential random variables $\xi_i \sim \mathrm{Exp}(1)$ and $L_k(n) = \log L_{k-1}(n)$ ($L_1(n) = \log n$), Eq. (3) states
  $$\mathbf{P}\bigl(\bar{\xi}_n \le L(n) - L_3(n) + c \;\text{ i.o.}\bigr) = \begin{cases} 1, & \text{if } c \ge 0, \\ 0, & \text{if } c < 1. \end{cases}$$
* **Note**: The second branch $c < 1$ overlaps the first branch $c \ge 0$ on $[0, 1)$. Setting $\alpha = e^{-c}$, the Robbins–Siegmund–Klass series $\sum_n p_n e^{-n p_n}$ behaves asymptotically like $\sum_n \frac{\alpha L_3(n)}{n (L_1(n))^\alpha}$, which diverges for $\alpha \le 1$ ($c \ge 0$) and converges for $\alpha > 1$ ($c < 0$). Thus the zero-probability threshold is $c < 0$, not $c < 1$.
* **Formalized counterexample & repair** (`Papers.arxiv_2503_20487`, `Papers/arxiv_2503_20487/KieferExponential.lean`):
  * `eq3_boundary_counterexample` constructs the canonical i.i.d. $\mathrm{Exp}(1)$ product space $(\mathbb{R}^{\mathbb{N}}, \mathrm{Exp}(1)^{\otimes \mathbb{N}})$ at $c = 1/2 \in [0, 1)$ and proves that $\mathbb{P}(\bar{\xi}_n \le \log n - \log \log \log n + 1/2 \text{ i.o.}) = 1 \ne 0$.
  * `kiefer_eq3_repaired_expMeasure` establishes the sharp dichotomy: probability $1$ if $0 \le c$ and probability $0$ if $c < 0$.

---

### 2. Section 1, Theorem B(ii) (lines 350–359): Omitted Positive Lower Bound on Step Hazards

* **Source statement**: Theorem B(ii) states that if $\exists C_0 < \infty$ such that $\forall n \ge 1$, $r(n) \le C_0$, then for every integer $m$, $\mathbf{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 1$.
* **Note**: When $r(n)$ is bounded above by $C_0$ but decays to $0$ sufficiently rapidly (so $R(n) = \sum_{k=1}^n r(k)$ grows slowly and the quantile levels $a_n$ jump super-linearly), the partial maximum $\bar{\xi}_n$ almost surely misses every strip $a_n + m$. (In the surrounding prose on lines 334–336, the authors refer to tails close to the geometric distribution, where $r(n)$ is bounded both above and away from $0$.)
* **Formalized counterexample & repair** (`Papers.arxiv_2503_20487`, `Papers/arxiv_2503_20487/TheoremBDichotomy.lean`):
  * `log2SlowTailMeasure` defines the full-support probability law on $\mathbb{N}$ with upper tail $\nu([k, \infty)) = \log 2 / \log(k + 2)$, for which $R(k) = \log(\log(k + 2) / \log 2)$, $a_n = 2^n - 2$, and $0 < r(n) \le 1$ is strictly decreasing for all $n \ge 1$. `theoremB_part_ii_counterexample` proves that on $(\mathbb{N}^{\mathbb{N}}, \nu^{\otimes \mathbb{N}})$, $\mathbb{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 0$ for every $m \in \mathbb{Z}$.
  * `theoremB_part_ii_repaired` proves that under uniform two-sided bounds $0 < c_0 \le r(n) \le C_0$ for all $n \ge 1$, $\mathbb{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 1$ for every $m \in \mathbb{Z}$.

---

### 3. Section 5, Example 1 (line 947): Sign of $+\lambda$ in the Stirling Expansion of $R(n)$ for Poisson Laws

* **Source statement**: For a Poisson random variable $\xi$ with $p_i = \frac{\lambda^i}{i!} e^{-\lambda}$ ($\lambda > 0$), Example 1 writes
  $$R(n) = \left(n + \frac{1}{2}\right) \ln n - n(\ln \lambda + 1) + \frac{1}{2}\ln 2\pi - \lambda + o(1).$$
* **Note**: Since $\mathbf{P}(\xi \ge n) = p_n(1 + O(\lambda / n))$, taking $-\ln \mathbf{P}(\xi \ge n) = -\ln p_n + o(1) = \lambda - n \ln \lambda + \ln(n!) + o(1)$ and applying Stirling's formula $\ln(n!) = (n + \tfrac{1}{2})\ln n - n + \tfrac{1}{2}\ln(2\pi) + o(1)$ yields $+\lambda$, not $-\lambda$.
* **Formalized counterexample & repair** (`Papers.arxiv_2503_20487`, `Papers/arxiv_2503_20487/Examples.lean`):
  * `example1_cumLogTail_sign_counterexample` proves that for every Poisson rate $r > 0$, the difference between $R(n)$ and the printed expression with $-r$ converges to $2r \ne 0$.
  * `tendsto_cumLogTail_poissonMeasure_stirling` proves that with $+r$, the remainder converges to $0$ as $n \to \infty$.

---

### 4. Section 5, Example 2 (lines 977–982): Boundary Case $(m - 1) C = 1$ for Double-Logarithmic Step Hazards

* **Source statement**: For $0 < C < 1$ and $r(n) = (C + o(1)) L_2(n) \uparrow \infty$, Example 2 sets $m = \min\{l \ge 1 : l \cdot C > 1\}$ and asserts that the double-exponential series in Corollary 2 converges for $j = m$ and diverges for $j = m - 1$, yielding $\liminf_{n \to \infty} (\bar{\xi}_n - a_n) = -m$ a.s.
* **Note**: When $1/C$ is an integer (for example $C = 1/2$, where $m = 3$ and $(m - 1) C = 1$), the $o(1)$ perturbation in $r(n)$ determines whether $\sum_k \exp(-e^{(m-1)r(k)})$ diverges or converges; if the $o(1)$ term is positive (e.g. $r(n) = \tfrac{1}{2} L_2(n + 4) + 1$), the $j = m - 1$ series converges and $\liminf_{n \to \infty}(\bar{\xi}_n - a_n) = -(m - 1)$ a.s. instead of $-m$.
* **Formalized counterexample & repair** (`Papers.arxiv_2503_20487`, `Papers/arxiv_2503_20487/Examples.lean`):
  * `example2_boundary_counterexample` constructs an explicit full-support probability measure on $\mathbb{N}$ with strictly increasing $r(n) = \tfrac{1}{2} \log\log(n + 4) + 1 \sim \tfrac{1}{2} L_2(n)$ ($m = 3$, $(m - 1) C = 1$) and proves that $\liminf_{n \to \infty}(\bar{\xi}_n - a_n) = -2 \ne -3$ a.s.
  * `example2_repaired` proves that adding the non-boundary condition $(m - 1) C < 1$ guarantees divergence at $j = m - 1$, $\liminf_{n \to \infty}(\bar{\xi}_n - a_n) = -m$ a.s., and infinite recurrence of $\bar{\xi}_n = a_n + l$ for all integers $l \ge -m$ (`example2_repaired_concrete_witness` instantiates this at $C = 2/3$, $m = 2$).

---

### 5. Section 1, Corollary 2(ii): Restriction to $m \ge 2$ for Arbitrary Nonnegative Shifts $l \ge 0$

* **Source statement**: Corollary 2 states the hypothesis $m \ge 1$ and asserts in part (ii) that if $\sum_{k \ge 1} \exp(-e^{j r(k)})$ converges for $j = m$ and diverges for $j = m - 1$, then $\mathbf{P}(\bar{\xi}_n = a_n + l \text{ i.o.}) = 1$ for every $l \ge 0$ (and, under $\lim_{n \to \infty} r(n)/n = 0$, also $\mathbf{P}(\bar{\xi}_n = a_n - l \text{ i.o.}) = 1$ for every $l \in \{1, \ldots, m\}$).
* **Note**: When $m = 1$, the divergence hypothesis at $j = m - 1 = 0$ reduces to $\sum_{k \ge 1} e^{-1} = \infty$, which holds automatically for every distribution without restricting the growth rate of $r(n)$. For rapidly growing hazards—such as the Poisson distribution (Example 1), where $r(n) = \ln n + O(1)$—the $j = 1$ series $\sum_{k \ge 1} \exp(-e^{r(k)})$ converges and $\liminf_{n \to \infty}(\bar{\xi}_n - a_n) = -1$ a.s., yet $\sum_{k \ge 1} \exp(-j r(k)) < \infty$ for $j \ge 2$, so by Theorem 1(ii) $\mathbf{P}(\bar{\xi}_n = a_n + l \text{ i.o.}) = 0$ for all $l \ge 3$. When $m \ge 2$, divergence of $\sum_{k \ge 1} \exp(-e^{(m-1) r(k)})$ implies $\sum_{k \ge 1} \exp(-j r(k)) = \infty$ for every $j \ge 0$, so Theorem 1(ii) yields $\mathbf{P}(\bar{\xi}_n = a_n + l \text{ i.o.}) = 1$ for all $l \ge 0$.
* **Formalized repair** (`Papers.arxiv_2503_20487`, `Papers/arxiv_2503_20487/ExactLowerHits.lean`):
  * `corollary2_part_i` retains the full range $1 \le m$ and proves $\liminf_{n \to \infty}(\bar{\xi}_n - a_n) = -m$ a.s. (including $\liminf_{n \to \infty}(\bar{\xi}_n - a_n) = -1$ a.s. when $m = 1$).
  * `corollary2_part_ii` and `corollary2` require $2 \le m$, under which $\mathbb{P}(\bar{\xi}_n = a_n + l \text{ i.o.}) = 1$ holds for every $l \ge 0$ (and $\mathbb{P}(\bar{\xi}_n = a_n - l \text{ i.o.}) = 1$ for every $l \in \{1, \ldots, m\}$ under $r(n)/n \to 0$).

## Source & Attribution

- **Title**: *On asymptotic behavior of almost surely extreme values of independent random variables*
- **Author(s)**: Kateryna Akbash, Ivan Matsak
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.20487 (`arXiv:2503.20487v1`); arXiv math.PR (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized version**: `arXiv:2503.20487v1` (`main.tex`).
* **Axioms**: Every theorem, lemma, corollary, example, and counterexample in `Papers.arxiv_2503_20487` and `PaperLib.Probability.ExtremeValue.PartialMaxCriterion` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
* **Statement repairs & counterexamples**: Five statement discrepancies in `arXiv:2503.20487v1` (Kiefer's lower threshold $c < 0$ vs. $c < 1$ in Eq. (3); the positive lower bound $0 < c_0 \le r(n)$ in Theorem B(ii); the $+\lambda$ sign in the Poisson Stirling expansion in Example 1; the non-boundary condition $(m - 1) C < 1$ in Example 2; and the $2 \le m$ restriction in Corollary 2(ii)) are documented in `## Formalization Notes` alongside amended theorems and compiling counterexamples.

## Module Map

* [`Papers/arxiv_2503_20487.lean`](Papers/arxiv_2503_20487/): top-level umbrella module re-exporting all nine paper submodules.
* [`Defs.lean`](Papers/arxiv_2503_20487/Defs.lean): cumulative and stepwise log-tail hazards $R(n)$, $r(n)$, characteristic quantile levels $a_n$, partial maxima $\bar{\xi}_n$, level blocks $I_k$, minimal block indices $n_k$, Borel–Cantelli and Kochen–Stone lower bounds (Lemma 1), and Hewitt–Savage zero–one upgrades (Remark 2).
* [`RecordHits.lean`](Papers/arxiv_2503_20487/RecordHits.lean): record-hit events $A_n = \{\xi_{n-1} = \bar{\xi}_n = a_n + l\}$, series divergence criteria (Lemma 2), and pairwise correlation bounds (Lemma 3).
* [`UpperAsymptotics.lean`](Papers/arxiv_2503_20487/UpperAsymptotics.lean): upper exact shift hitting dichotomy (Theorem 1), upper relative stability (Theorem A(i)), fast logarithmic tail upper part (Remark 1(b)), upper `limsup` stabilization (Corollary 1), and universal nonnegative shift hitting (Remark 3).
* [`LowerAsymptotics.lean`](Papers/arxiv_2503_20487/LowerAsymptotics.lean): discrete Robbins–Siegmund–Klass series and boundary criteria (Lemma 4), lower-envelope double-exponential dichotomy (Theorem 2), and lower relative stability (Theorem A(ii)).
* [`ExactLowerHits.lean`](Papers/arxiv_2503_20487/ExactLowerHits.lean): complete integer shift stabilization (Corollary 1, Remark 1(b)), exact lower-shift hitting via block-minimum events (Theorem 3), two-sided integer `liminf` stabilization (Corollary 2), and ultra-slowly growing step hazards (Theorem B(i)).
* [`TheoremBDichotomy.lean`](Papers/arxiv_2503_20487/TheoremBDichotomy.lean): slow-tail counterexample `log2SlowTailMeasure` (`theoremB_part_ii_counterexample`) and two-sided bounded-hazard repair (`theoremB_part_ii_repaired`) for Theorem B(ii).
* [`KieferExponential.lean`](Papers/arxiv_2503_20487/KieferExponential.lean): unit-rate exponential upper and repaired lower boundary laws (Eq. (2)–(3), `eq3_boundary_counterexample`), LIL (`kiefer_lil_expMeasure`), and LTL (`kiefer_ltl_expMeasure`).
* [`GeometricExpCoupling.lean`](Papers/arxiv_2503_20487/GeometricExpCoupling.lean): geometric distribution hazards and recurrence (Example 3) and continuous-to-discrete exponential floor coupling (Remark 4).
* [`Examples.lean`](Papers/arxiv_2503_20487/Examples.lean): Poisson Stirling asymptotic with $+\lambda$ sign repair, quantile expansion, and extremal laws (Example 1), plus double-logarithmic step-hazard threshold laws and boundary counterexample (Example 2).
* [`PaperLib/Probability/ExtremeValue/PartialMaxCriterion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/ExtremeValue/PartialMaxCriterion.lean): general real-valued partial-maximum `prefixSupMax` API, Hewitt–Savage zero–one law, boundary regimes, and Robbins–Siegmund–Klass series criterion.
