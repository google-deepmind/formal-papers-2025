# Formalization of *On a theorem of Erdős and Loxton* (`arXiv:2504.03446v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled statements in `main.tex` (`arXiv:2504.03446v1`, submitted 2025-04-04) by Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*. Each entry records the literal source statement, gives a compiling Lean counterexample in `namespace Papers.arxiv_2504_03446`, and points to the sharp amended theorem.

### 1. Literal $k = 1$ upper bound exceeds $0.444$ (`main.tex`, line 85)

- **Source location**: Section 1, `arXiv:2504.03446v1` (`main.tex:83–85`).
- **Note**: After stating the $k = 1$ closed form
  $$-\frac{2(1 - 2^{-\rho} - 3^{-\rho})}{\rho \zeta'(\rho)} \le c \le -\frac{2(1 - 2^{-\rho})}{\rho \zeta'(\rho)},$$
  line 85 writes: *"The previous inequality only gives us $c \in [0.349, 0.444]$."* Evaluating the $k = 1$ upper bound at Kalmár's constant $\rho \approx 1.728647239$ (with $-\zeta'(\rho) \approx 1.818148743$) gives $\text{upperBound } 1 \approx 0.44434 > 0.444$. Thus the $k = 1$ upper bound alone gives $c \le 0.445$, though passing to $k = 2$ in Theorem 3 recovers $c \le 0.444$.
- **Lean counterexample**: [`upperBound_one_gt_0444_counterexample`](Papers/arxiv_2504_03446/NumericalBounds.lean) (`(0.444 : ℝ) < upperBound 1`) and [`upperBound_one_bounds`](Papers/arxiv_2504_03446/NumericalBounds.lean) (`(0.444 : ℝ) < upperBound 1 ∧ upperBound 1 < (0.445 : ℝ)`).
- **Formalized statement**: [`lowerBound_one_ge_0349`](Papers/arxiv_2504_03446/NumericalBounds.lean) (`0.349 ≤ lowerBound 1`), [`upperBound_two_le_0444`](Papers/arxiv_2504_03446/NumericalBounds.lean) (`upperBound 2 ≤ 0.444`), and [`erdosLoxtonConst_numerical_bounds`](Papers/arxiv_2504_03446/NumericalBounds.lean) (`0.349 ≤ erdosLoxtonConst ∧ erdosLoxtonConst ≤ 0.444`).

### 2. Shifted linear-logarithmic coefficients in Theorem 5 (`main.tex`, lines 90–93)

- **Source location**: Section 1, Theorem 5, `arXiv:2504.03446v1` (`main.tex:89–95`, citing Erdős and Loxton 1979, Theorem 3).
- **Note**: Lines 90–93 print the $\log n$ and $\log\log n$ terms of $\log f(n)$ as
  $$\left(\frac{1}{2} + \frac{1 + \log\log 2}{\log 2}\right)\log n - \left(1 + \frac{\log\log 2}{\log 2}\right)\log\log n,$$
  which differs from the Erdős–Loxton main term by $+\log n - \log\log n$. Since $\log n - \log\log n \to \infty$ as $n \to \infty$, no $1$-periodic function $V : \mathbb{R} \to \mathbb{R}$ can make the difference with $\log f(n)$ converge to $0$.
- **Lean counterexample**: [`theorem_5_shifted_counterexample`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) (proved unconditionally under standard Lean axioms for every $1$-periodic `V : ℝ → ℝ`).
- **Formalized statement**: [`theorem_5_repaired_periodic`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) with coefficients $\left(-\frac{1}{2} + \frac{1 + \log\log 2}{\log 2}\right)\log n - \frac{\log\log 2}{\log 2}\log\log n$ (proved unconditionally under standard Lean axioms via `PaperLib.Nat.exists_periodic_log_divisorChainCount_sub_mainTerm`), together with [`theorem_5_unconditional_sub_isBigO`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) and [`theorem_5_leading_order`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean).

### 3. Omitted $+1$ boundary term in $A(x) = B(x) + B(x - 1)$ (`main.tex`, line 103)

- **Source location**: Section 2, `arXiv:2504.03446v1` (`main.tex:103`).
- **Note**: Line 103 derives $a(n) = b(n) + b(n - 1)$ and writes *"If we let $B(x)$ be the sum of $b(n)$ over all $n \le x$, then we have $A(x) = B(x) + B(x - 1)$."* While $a(n) = b(n) + b(n - 1)$ holds for all $n \ge 1$ under the empty-partition value $b(0) = 1$, the summatory function $B(x) = \sum_{1 \le n \le x} b(n)$ omits $b(0) = 1$, so $A(x) = B(x) + B(x - 1) + 1$ for every $x \ge 1$. At $x = 1$, $A(1) = a(1) = 1 \ne 0 = B(1) + B(0)$. The asymptotic $A(x) \sim 2 B(x)$ is unaffected.
- **Lean counterexample**: [`A_eq_B_add_B_sub_one_boundary_counterexample`](Papers/arxiv_2504_03446/Bijection.lean) (`Nat.distinctDivisorChainSum 1 ≠ Nat.strictDivisorChainSum 1 + Nat.strictDivisorChainSum (1 - 1)`).
- **Formalized statement**: [`A_eq_B_add_B_sub_one_add_one`](Papers/arxiv_2504_03446/Bijection.lean) (`∀ {x : ℝ}, 1 ≤ x → A(x) = B(x) + B(x - 1) + 1`), alongside [`a_eq_b_add_b_pred`](Papers/arxiv_2504_03446/Bijection.lean).

### 4. Unit-tail overcount $g(1) = 1$ in the finite-$x$ prefix lower bound (`main.tex`, lines 134–135)

- **Source location**: Section 2, proof of Theorem 3, `arXiv:2504.03446v1` (`main.tex:134–137`).
- **Note**: Line 135 lower-bounds $B(x)$ (strict partitions of $n \le x$ with $> k$ parts $> 1$) by $\sum_{d_1,\dots,d_k > 1} G(x / (2 + S(d)))$. Because $G(y) = \sum_{1 \le m \le y} g(m)$ includes $g(1) = 1$ while partitions with $> k$ parts $> 1$ require $a_{k+1} \ge 2$, the finite-$x$ sum overcounts by $\sum_{d : 2 + S(d) \le x} 1$. At $k = 1, x = 4$, $B_{>1}(4) = 0$ whereas the $d_1 = 2$ term contributes $G(1) = 1$. Since this unit-tail correction is $o(x^\rho)$, the asymptotic proof of Theorem 3 is unaffected. (Line 134 also writes $d_i = D_{k - i}$ in place of $d_i = D_{k + 1 - i}$ for $1$-based indices $1 \le i \le k$.)
- **Lean counterexample**: [`tailStrictPartitions_lt_tailPrefixSumLower_counterexample`](Papers/arxiv_2504_03446/PrefixLowerBound.lean) (`tailStrictPartitions 1 4 < tailPrefixSumLower 1 4`).
- **Formalized statement**: [`tailPrefixSumLower_sub_le_tailStrictPartitions`](Papers/arxiv_2504_03446/PrefixLowerBound.lean) (`tailPrefixSumLower k x - unitTailCorrection k x ≤ tailStrictPartitions k x` for `1 ≤ k`) and [`unitTailCorrection_isLittleO`](Papers/arxiv_2504_03446/PrefixLowerBound.lean).

### 5. Pointwise lower bound $a(n) \ge A(n) / n$ (`main.tex`, line 153)

- **Source location**: Section 3, `arXiv:2504.03446v1` (`main.tex:153–155`).
- **Note**: Line 153 writes *"Clearly, $a(n) \in [A(n)/n, A(n)]$,"* before deducing the running-maximum bounds in lines 154–155. While $\max_{1 \le k \le n} a(k) \in [A(n)/n, A(n)]$ holds for all $n \ge 1$ and suffices for lines 154–155, the pointwise lower bound $a(n) \ge A(n)/n$ fails in general: at $n = 23$, $a(23) = 4 < 96 / 23 = A(23) / 23$.
- **Lean counterexample**: [`a_ge_A_div_counterexample`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) (`(Nat.distinctDivisorChainCount 23 : ℝ) < Nat.distinctDivisorChainSum 23 / 23`), via [`a_twenty_three_eq_four`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) and [`A_twenty_three_eq_ninety_six`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean).
- **Formalized statement**: [`A_div_le_runningMaxDistinct`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean), [`B_div_le_runningMaxStrict`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean), [`running_max_bounds_of_tendsto`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean), and [`running_max_instantiation`](Papers/arxiv_2504_03446/MainTheorem.lean).

### 6. Base case $b(1) = 1$ (`main.tex`, line 173)

- **Source location**: Section 3, `arXiv:2504.03446v1` (`main.tex:173–174`).
- **Note**: Line 173 writes *"The base case is $b(1) = 1$."* Since $b(n)$ counts strict divisor-chain partitions whose smallest part is strictly greater than $1$, there are no such partitions of $1$, so $b(1) = 0$. The recurrence $b(n) = \sum_{d \mid n,\, d > 1} b(n/d - 1)$ ($n \ge 1$) holds instead with the empty-partition value $b(0) = 1$ (from $d = n$).
- **Lean counterexample**: [`b_one_ne_one`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) (`Nat.strictDivisorChainCount 1 = 0 ∧ Nat.strictDivisorChainCount 1 ≠ 1`).
- **Formalized statement**: [`b_recurrence`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) and [`b_le_rpow`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) (`1 ≤ n → b(n) ≤ n ^ ρ`).

### 7. Self-recurrence for $a(n)$ (`main.tex`, lines 176–177)

- **Source location**: Section 3, `arXiv:2504.03446v1` (`main.tex:175–177`).
- **Note**: Lines 175–177 state $a(n) = \sum_{d \mid n} a(n/d - 1)$ with $a(0) = 1$. Using $b(n/d - 1)$ instead of $a(n/d - 1)$ on the right-hand side makes the identity hold for all $n \ge 1$ (matching $a(n) = b(n) + b(n - 1)$ via the $d = 1$ and $d > 1$ summands), whereas the self-recurrence with $a(n/d - 1)$ fails already at $n = 2$ ($1 \ne 2 = a(1) + a(0)$) and $n = 10$ ($4 \ne 8 = a(9) + a(4) + a(1) + a(0)$).
- **Lean counterexamples**: [`a_self_recurrence_counterexample_two`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) and [`a_self_recurrence_counterexample_ten`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean).
- **Formalized statement**: [`a_recurrence_strict`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) (`1 ≤ n → a(n) = ∑ d ∈ n.divisors, b(n / d - 1)`).

## Source & Attribution

- **Title**: *On a theorem of Erdős and Loxton*
- **Author(s)**: Noah Lebowitz-Lockard
- **Copyright**: Copyright © 2025 Noah Lebowitz-Lockard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03446 (`arXiv:2504.03446v1`, submitted 2025-04-04); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, and open conjectures in `main.tex` inside `namespace Papers.arxiv_2504_03446` (exported by [`Papers.arxiv_2504_03446`](Papers/arxiv_2504_03446/)):

- `theorem_1_kalmar`: Kalmár's asymptotic $G(x) \sim -\frac{1}{\rho \zeta'(\rho)} x^\rho$.
- `proposition_6`: $G(x/2) \le B(x) \le G(x)$ for all $x \in \mathbb{R}$, via the explicit ratio bijection between strict divisor-chain partitions and ordered factorizations.
- `theorem_2_asymptotic` and `theorem_2_omega`: existence of a positive constant $c = \text{erdosLoxtonConst} > 0$ such that $A(x) \sim c x^\rho$ (along with $B(x) \sim (c / 2) x^\rho$), together with the Erdős–Loxton (1979, Theorem 2) non-improvement result that no $\varepsilon > 0$ satisfies $A(x) - c x^\rho = O(x^{\rho - \varepsilon})$.
- `theorem_3_main`: two-sided prefix bounds $\text{lowerBound } k \le c \le \text{upperBound } k$ for all $k \ge 1$ (plus the $k = 0$ Proposition 6 interval and closed forms for $k = 1$).
- `corollary_4_limit` and `corollary_4_eq_limUnder`: $c = -\frac{2}{\rho\zeta'(\rho)} \lim_{k\to\infty} \sum_{d_1,\dots,d_k > 1} (d_1 + d_1 d_2 + \cdots + d_1 \cdots d_k)^{-\rho}$.
- Sharpened brackets $121/70 + 1/18000 < \rho < 121/70 + 1/9000$ and $-\zeta'(\rho) \le 1.81841$ via convex tail quadrature (`ConvexTail`, `QuadratureBounds`), yielding certified numerical bounds $0.349 \le c \le 0.444$ (`erdosLoxtonConst_numerical_bounds`, using $k = 1$ for the lower bound and $k = 2$ for the upper bound).
- Repaired periodic asymptotic (`theorem_5_repaired_periodic`, Erdős–Loxton 1979 Theorem 3 via `PaperLib.Nat.exists_periodic_log_divisorChainCount_expanded`), `O((\log\log n)^2)` error estimate (`theorem_5_unconditional_sub_isBigO`), and quadratic leading order (`theorem_5_leading_order`) for $\log f(n)$.
- `theorem_7_g_le_rpow` ($g(n) \le n^\rho$), Coppersmith–Lowenstein bounds `b_le_rpow` ($b(n) \le n^\rho$) and `a_le_two_mul_rpow` ($a(n) \le 2 n^\rho$), exact divisor recurrences (`b_recurrence`, `a_recurrence_strict`), prime values `b(p) = 1`, running-maximum asymptotics (`running_max_instantiation`), the prime obstruction (`conjecture_8_prime_obstruction`), and all counterexamples and amended statements listed in `## Formalization Notes`.
- **Open conjecture**: Conjecture 8 (`PaperLib.Nat.DistinctDivisorChainOrderConjecture`, stating $b(n) \asymp n^{\rho - 1}$ for composite $n$ and $a(n) \asymp n^{\rho - 1}$ for all $n$) is formalized as an explicit `Prop` predicate and characterized equivalently in `conjecture_8_isTheta_iff` and `conjecture_8_iff` without being assumed as an axiom.

## Section-to-Module Map

| Paper section (`main.tex`) | Content formalized | Lean module |
|:--- |:--- |:--- |
| §1 (lines 31–46), §2 (lines 103–118) | Example $a(10) = 4$, Theorem 1 (Kalmár), $a(n) = b(n) + b(n-1)$, repaired $A(x) = B(x) + B(x-1) + 1$, ratio bijection, Proposition 6 ($G(x/2) \le B(x) \le G(x)$) | [`Bijection.lean`](Papers/arxiv_2504_03446/Bijection.lean) |
| §2 (lines 121–128) | Prefix tuples `RatioTuple k`, partial-product sums $S(d)$, splitting $B = B_{\le k} + B_{> k}$, Hardy–Wright $B_{\le k}(x) = o(x^\rho)$ | [`PrefixTruncation.lean`](Papers/arxiv_2504_03446/PrefixTruncation.lean) |
| §2 (lines 123–131) | Finite ratio boxes, prefix list decompositions, upper bound $B_{> k}(x) \le \sum G(x / (1 + S(d)))$ | [`PrefixBounds.lean`](Papers/arxiv_2504_03446/PrefixBounds.lean) |
| §2 (lines 132–137) | Repaired prefix lower bound with unit-tail correction `unitTailCorrection k x = o(x^ρ)`, $k = 1, x = 4$ counterexample | [`PrefixLowerBound.lean`](Papers/arxiv_2504_03446/PrefixLowerBound.lean) |
| §1 (lines 67–77), §2 (line 138) | Convergence $\sum (d_1 \cdots d_k)^{-\rho} = 1$, ratio factor $(1 + 2^{-k})^\rho$, dominated convergence limits for `tailPrefixSumUpper`/`Lower` | [`PrefixSeries.lean`](Papers/arxiv_2504_03446/PrefixSeries.lean) |
| §1 (lines 52–84), §2 (lines 138–148) | Erdős–Loxton constant `erdosLoxtonConst`, Theorem 3, Corollary 4, Theorem 2 ($A(x) \sim c x^\rho$ and $\Omega$-error), running-max instantiation, $k = 0, 1$ closed forms | [`MainTheorem.lean`](Papers/arxiv_2504_03446/MainTheorem.lean) |
| §1 (line 85) support | Convex trapezoid and midpoint quadrature tail estimates for $\zeta(s)$ and $-\zeta'(s)$, exponential-linear power splitting | [`ConvexTail.lean`](Papers/arxiv_2504_03446/ConvexTail.lean) |
| §1 (line 85) support | Sharpened certified brackets $121/70 + 1/18000 < \rho < 121/70 + 1/9000$ and $-\zeta'(\rho) \le 1.81841$ | [`QuadratureBounds.lean`](Papers/arxiv_2504_03446/QuadratureBounds.lean) |
| §1 (line 85) | Certified bounds $0.444 < \text{upperBound } 1 < 0.445$, $\text{upperBound } 2 \le 0.444$, $0.349 \le \text{lowerBound } 1$, and $0.349 \le c \le 0.444$ | [`NumericalBounds.lean`](Papers/arxiv_2504_03446/NumericalBounds.lean) |
| §1 (lines 89–95), §3 (lines 151–182) | Theorem 5 counterexample & repair, running maxima and $n = 23$ counterexample, Theorem 7 ($g(n) \le n^\rho$), bounds and recurrences for $b, a$, Conjecture 8 and prime obstruction | [`BoundsAndGrowth.lean`](Papers/arxiv_2504_03446/BoundsAndGrowth.lean) |

## Canonical Upstream Carriers

- Ordered factorizations (`ArithmeticFunction.orderedFactorization`, `Nat.orderedFactorizations`): `PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization`.
- Divisor-count order (`Nat.eventually_card_divisors_le_rpow`, Hardy–Wright Theorem 317): `PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder`.
- Kalmár's constant and asymptotic (`Real.kalmarConstant`, `Real.kalmarSum`, `Real.kalmarAsympConst`, `Real.tendsto_kalmarSum_div_rpow`): `PaperLib.NumberTheory.ArithmeticFunction.Kalmar.{Constant,Asymptotics}`.
- Divisor-chain partitions (`Nat.divisorChainCount`, `Nat.distinctDivisorChainCount`, `Nat.strictDivisorChainCount`, `Nat.distinctDivisorChainSum`, `Nat.strictDivisorChainSum`) and Erdős–Loxton theorems: `PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.{Basic,ChainMainTerm,ChainGrowth,SaddlePoint,ErdosLoxton}`.
