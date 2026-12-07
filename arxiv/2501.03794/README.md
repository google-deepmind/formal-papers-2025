# Several Facts About Theodor Wittstein, Gaetano Balducci, and Some Expressions of the Net Single Premiums Under Their Mortality Assumption

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the net single premiums under their mortality assumption*
- **Author(s)**: Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2501.03794 (`arXiv:2501.03794v1`); DOI: https://doi.org/10.1007/s13385-025-00433-8
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work (`standard Lean axioms`: `propext`, `Classical.choice`, `Quot.sound`). No endorsement by or affiliation with the original authors or copyright holders is implied.

Lean 4 formalization of:

> Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius,
> *Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the net single premiums under their mortality assumption*,
> `arXiv:2501.03794v1` (`sn-article.tex`).

## Scope

- **Domain guards**: Stand-alone closed-form $\mathrm{Ei}(\cdot)$ integral evaluations (`Lemmas.lean`), Proposition 3's $m = 1, 2$ closed forms for $T_x \nu^{T_x}$, and the zero-mortality $\mathrm{Ei}(\cdot)$ limit theorems carry `i ≠ 0` (equivalently $\delta = \log(1 + i) \ne 0$) so that arguments of $\mathrm{Ei}$ stay strictly away from its pole at $0$ (whereas Propositions 1, 4, and 6 hold for all `i > -1` because their $m \delta$ prefactor vanishes at $i = 0$). Balducci–UDD discount dominance carries `0 ≤ i` (so $\nu \le 1$), and Balducci interpolation/denominator formulas require `0 < oneYrSurv` ($p_{x+k} > 0$), matching the source paper's standing positivity assumption $s(u) > 0$.
- **Source statement repairs**: Four statement discrepancies in `arXiv:2501.03794v1` are formalized in their corrected mathematical form (`Interpolation.lean`, `Moments.lean`, `Subannual.lean`), accompanied by compiling counterexamples on genuine interpolated probability spaces in [`Errata.lean`](Papers/arxiv_2501_03794/Errata.lean) and detailed documentation in `## Formalization Notes`.
- **Numerical examples**: Section 3's two illustrative mortality tables (linear survival table and discrete Weibull distribution) are formalized with concrete probability measures, joint satisfaction of all theorem hypotheses, exact closed-form moment identities, infinite-horizon limits for Propositions 1–6, and Balducci–UDD dominance inequalities; the paper's 6-digit floating-point decimal approximations (`\approx`) in Section 3 tables are not evaluated numerically.

## Mathematical Overview

Let $X : \Omega \to \mathbb{R}$ be an absolutely continuous lifetime random variable with survival function $s(u) = \mathbb{P}(X \ge u)$ and conditional future lifetime $T_x = X - x$ given $X \ge x$ (for $x \in \mathbb{N}_0$ with $s(x) > 0$). Under two standard fractional-age interpolations between integer ages:

1. **Uniform Distribution of Deaths (UDD)**: $s(x + k + t) = (1 - t) s(x + k) + t s(x + k + 1)$ for $t \in [0, 1]$, giving constant piecewise conditional density $f_x(k + t) = {}_{k|1}q_x = d_{x+k} / l_x$ and increasing force of mortality $\mu_{x+t} = q_x / (1 - t q_x)$ on $(0, 1)$.
2. **Balducci (Harmonic) Assumption**: $1 / s(x + k + t) = (1 - t) / s(x + k) + t / s(x + k + 1)$ whenever $s(x + k + 1) > 0$, giving hyperbolic conditional density $f_x(k + t) = {}_{k+1}p_x \, q_{x+k} / (1 - (1 - t) q_{x+k})^2$ and decreasing force of mortality $\mu_{x+t} = q_x / (1 - (1 - t) q_x)$ on $(0, 1)$.

Using canonical Lebesgue-density probability spaces (`uddTableMeasure` and `balducciTableMeasure`) for arbitrary discrete survival tables, the formalization proves:

- **Dominance & Wittstein's identity** (Section 1 & Section 4): Balducci expectations dominate UDD expectations for piecewise antitone (or differentiable non-increasing) payoffs—in particular for the discount factor $\nu^{T_x}$ when $i \ge 0$—and are dominated by UDD for piecewise monotone (or differentiable non-decreasing) payoffs. Wittstein's identity ${}_{1-t}q_{x+t} = q_x (1 - t)/(1 - t q_x)$ is proved to characterize UDD (when $s(m) > 0 \implies s(m+1) > 0$), whereas Balducci satisfies ${}_{1-t}q_{x+t} = (1 - t) q_x$.
- **Annual & deferred net single premium moments** (Section 2, Propositions 1–4 & Remarks 1–5): closed-form formulas for $\mathbb{E}[\nu^{m T_x} \mathbbm{1}_{\{l \le T_x < l+n\}}]$, $\mathbb{E}[T_x^m \mathbbm{1}_{\{l \le T_x < l+n\}}]$ (plus $m = 0, 1, 2$), $\mathbb{E}[(T_x \nu^{T_x})^m \mathbbm{1}_{\{l \le T_x < l+n\}}]$ (plus $m = 1, 2$), and $\mathbb{E}[(\lfloor T_x + 1 \rfloor \nu^{T_x})^m \mathbbm{1}_{\{l \le T_x < l+n\}}]$, together with whole-life ($n \to \infty$) limits, boundary asymptotics as $p_{x+k} \to 0$ or $q_{x+k} \to 0^+$, and the alternating series expansion of $\mathrm{Ei}(-z)$.
- **Sub-annual fractional moments** (Section 2, Propositions 5–6 & Remark 6): repaired $m$-th moments of $\nu^{(\lfloor T_x j \rfloor + 1)/j}$, $(\lfloor T_x j \rfloor + 1)/j$, and $\lfloor j T_x + 1 \rfloor \nu^{T_x}$ over $[l + n_1/j,\, n + l + n_1/j)$, infinite-horizon limits, and small-mortality asymptotics.
- **Illustrative tables** (Section 3, Examples 1–2): full instantiations of the linear table $s(k) = (100 - k)/100$ ($k \le 100$) and the discrete Weibull table $s(k) = \exp(-(k/50)^3)$, verifying joint consistency of all theorem hypotheses and applying the main moment and dominance results across Propositions 1–6.

## Module Structure

| Module | Source correspondence (`sn-article.tex`) | Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2501_03794/Defs.lean) | Sections 1–2, 5 (Eqs. (1)–(3), (7)–(10)) | Survival functions, `condAtAge`, `futureLifetime`, `IsUDDInterpolated`, `IsBalducciInterpolated`, `IsDiscreteSurvivalTable`, discount and $\mathrm{Ei}$-difference definitions |
| [`Lemmas.lean`](Papers/arxiv_2501_03794/Lemmas.lean) | Section 1, Section 4 (Lemmas 1–3, Eqs. (4)–(6), (29)–(31)) | Closed-form Balducci $\mathrm{Ei}$ integrals, sub-annual survival decrements, Balducci–UDD dominance inequalities |
| [`Interpolation.lean`](Papers/arxiv_2501_03794/Interpolation.lean) | Section 1, Section 4 (Eqs. (1)–(2), Force of Mortality, Lemma 1) | `uddTableMeasure`, `balducciTableMeasure`, fractional-age derivatives, force-of-mortality monotonicity, expectation-density bridges, Wittstein's identity |
| [`Moments.lean`](Papers/arxiv_2501_03794/Moments.lean) | Section 2 (Propositions 1–4, Remarks 1–5, Eqs. (11)–(19)) | Moments of $\nu^{T_x}$, $T_x$, $T_x \nu^{T_x}$, $\lfloor T_x + 1 \rfloor \nu^{T_x}$, infinite-horizon limits, boundary limits, $\mathrm{Ei}(-z)$ series |
| [`Subannual.lean`](Papers/arxiv_2501_03794/Subannual.lean) | Section 2 (Propositions 5–6, Remark 6, Eqs. (20)–(27)) | Sub-annual interval partitions, repaired $j$-thly payable and $j$-thly increasing moments, $n \to \infty$ limits, `balducciSubEiDiff` limit |
| [`Examples.lean`](Papers/arxiv_2501_03794/Examples.lean) | Section 3 (Examples 1–2, Eq. (28), Propositions 1–6) | Linear and discrete Weibull survival tables, joint hypothesis checks, exact moment evaluations, infinite-horizon limits, Balducci–UDD comparison |
| [`Errata.lean`](Papers/arxiv_2501_03794/Errata.lean) | Section 1 (`sn-article.tex:170–173`), Section 2 (Remark 5, Props 5–6), Section 3 (Ex 2) | Compiling counterexamples on genuine `balducciTableMeasure` and `uddTableMeasure` spaces for all four statement discrepancies |

## Formalization Notes

The notes below record the four statement discrepancies identified during formalization of the compiled source `sn-article.tex` (`arXiv:2501.03794v1`, by Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius). Each entry includes the exact source location, a mathematical summary, compiling Lean counterexample declarations in [`Errata.lean`](Papers/arxiv_2501_03794/Errata.lean) constructed on genuine `balducciTableMeasure` and `uddTableMeasure` probability spaces, and the corresponding amended theorems in [`Interpolation.lean`](Papers/arxiv_2501_03794/Interpolation.lean), [`Moments.lean`](Papers/arxiv_2501_03794/Moments.lean), and [`Subannual.lean`](Papers/arxiv_2501_03794/Subannual.lean).

---

### 1. Wittstein's Fractional-Age Identity and Equivalence Claim

- **Source location**: `sn-article.tex`, `arXiv:2501.03794v1`, Section 1 (Introduction), lines 170–173.
- **Note**: The paper displays Wittstein's fractional-age mortality identity
  $${}_{1-t}q_{x+t} = \frac{q_x \cdot (1 - t)}{1 - t \cdot q_x}, \qquad x \in \mathbb{N}_0,\quad 0 < t < 1,$$
  and states that it is equivalent to Balducci's assumption (eq. (2)). In fact, the displayed fraction characterizes the uniform distribution of deaths assumption (eq. (1)) (whenever $s(m) > 0 \implies s(m + 1) > 0$; if $s(m + 1) = 0$, both sides reduce identically to $1$ on $(m, m + 1)$ regardless of interpolation), whereas Balducci's assumption (eq. (2)) satisfies ${}_{1-t}q_{x+t} = (1 - t) q_x$.
- **Counterexamples ([`Errata.lean`](Papers/arxiv_2501_03794/Errata.lean))**:
  - `Papers.arxiv_2501_03794.wittstein_balducci_counterexample`: on the linear survival table $s(k) = (100 - k)/100$ ($k \le 100$) under `balducciTableMeasure` at $x = 0$, $t = 1/2$, we have ${}_{1/2}q_{1/2} = 1/200$, whereas $q_0 (1 - 1/2)/(1 - (1/2) q_0) = 1/199$.
  - `Papers.arxiv_2501_03794.wittstein_udd_counterexample`: on the same linear table under `uddTableMeasure`, UDD satisfies the displayed formula (`1/199 = 1/199`) while failing `IsBalducciInterpolated`.
  - `Papers.arxiv_2501_03794.not_isBalducciInterpolated_iff_wittstein`: refutes the claimed universal equivalence between `IsBalducciInterpolated` and the displayed relation.
- **Amended statements ([`Interpolation.lean`](Papers/arxiv_2501_03794/Interpolation.lean))**:
  - `Papers.arxiv_2501_03794.condMort_one_sub_add_of_isBalducciInterpolated` and `Papers.arxiv_2501_03794.isBalducciInterpolated_iff_condMort_one_sub`: ${}_{1-t}q_{x+t} = (1 - t) q_x$.
  - `Papers.arxiv_2501_03794.condMort_one_sub_add_of_isUDDInterpolated` and `Papers.arxiv_2501_03794.isUDDInterpolated_iff_condMort_one_sub`: ${}_{1-t}q_{x+t} = q_x (1 - t) / (1 - t q_x)$.

---

### 2. Sub-Annual Payable Moment Formula (Proposition 5)

- **Source location**: `sn-article.tex`, `arXiv:2501.03794v1`, Section 2, Proposition 5 (line 379), and Section 3, Example 2 (line 545).
- **Note**: In Proposition 5's displayed formula, the first term sums over $l \le k \le n + l - 1$ with the inner sum restricted to $n_1 \le d \le j - 1$ for every $k$:
  $$\frac{1}{j} \sum_{k=l}^{n+l-1} \sum_{d=n_1}^{j-1} \cdots$$
  For $n \ge 2$ and $n_1 \ge 1$, the sub-annual intervals $[k + d/j,\, k + (d+1)/j)$ with $0 \le d < n_1$ also lie inside $[l + n_1/j,\, n + l + n_1/j)$ (denoted $l*n_1 \le T_x < n + l*n_1$ in the source) on all intermediate years $l + 1 \le k \le n + l - 1$, so omitting them makes the printed right-hand side strictly smaller than the true expectation $\mathbb{E}\bigl[(\nu^{(\lfloor T_x j \rfloor + 1)/j})^m \mathbbm{1}_{\{l + n_1/j \le T_x < n + l + n_1/j\}}\bigr]$. In Example 2 (`sn-article.tex:545`), the printed decimal approximations (`0.125392` and `0.0313064`) likewise reflect this omission, whereas the repaired limit is given by `Papers.arxiv_2501_03794.ex2_prop5_tendsto`. In addition, positivity of one-year survival probabilities $p_{x+k} > 0$ (for $l \le k < n + l$, and for $k = n + l$ when $n_1 \ne 0$) is required for Balducci interpolation and the sub-annual denominators.
- **Counterexamples ([`Errata.lean`](Papers/arxiv_2501_03794/Errata.lean))**:
  - `Papers.arxiv_2501_03794.prop5_printed_lt_expectation_of_pos`: proves strict inequality between `prop5PrintedSum` and the true expectation whenever $n \ge 2$, $1 \le n_1 < j$, and survival/mortality probabilities are positive.
  - `Papers.arxiv_2501_03794.prop5_printed_linear_counterexample`: concrete strict inequality on the linear survival table ($x = 0$, $i = 1/20$, $l = 0$, $n = 2$, $j = 2$, $n_1 = 1$, $m = 1$).
  - `Papers.arxiv_2501_03794.prop5_printed_weibull_counterexample`: concrete strict inequality on the Example 2 discrete Weibull survival table ($x = 0$, $i = 1/20$, $l = 1$, $n = 2$, $j = 12$, $n_1 = 2$, $m = 1$).
- **Amended statements ([`Subannual.lean`](Papers/arxiv_2501_03794/Subannual.lean))**:
  - `Papers.arxiv_2501_03794.expectation_subannual_discountFactor_pow_balducci`: splits the outer sum into the initial partial year $k = l$ ($n_1 \le d < j$), the intermediate full years $l + 1 \le k \le n + l - 1$ ($0 \le d < j$), and the final partial year $k = n + l$ ($0 \le d < n_1$), with specializations `expectation_subannual_discountFactor_pow_balducci_of_zero` ($n_1 = 0$) and `expectation_subannual_discountFactor_pow_balducci_of_one` ($n = 1$).

---

### 3. Sub-Annual Increasing Moment Formula (Proposition 6)

- **Source location**: `sn-article.tex`, `arXiv:2501.03794v1`, Section 2, Proposition 6 (lines 393–406), and Section 3, Example 2 (lines 547–548).
- **Note**: Proposition 6 exhibits three related issues in its printed right-hand side:
  1. Both double sums over $l \le k \le n + l - 1$ restrict the inner sum to $n_1 \le d \le j - 1$ for every $k$, omitting $0 \le d < n_1$ on intermediate years $l + 1 \le k \le n + l - 1$ (which already yields a strict deficit at $i = 0$, where all exponential-integral terms vanish).
  2. In the final boundary exponential-integral sum (line 405), the index range is printed as $\sum_{d=n_1}^{j-1}$ instead of $\sum_{d=0}^{n_1-1}$, and the discount exponent prints an unbound index $q_{x+k}$ instead of $q_{x+n+l}$.
  3. When $n_1 \ne 0$, the final partial year $[n + l,\, n + l + n_1/j)$ also requires $p_{x+n+l} > 0$ and $q_{x+n+l} > 0$ (which are not covered by $l \le k \le n + l - 1$).
  Similarly, in Example 2 (`sn-article.tex:547–548`), the printed decimal approximations (`10.1107` and `114.207`) differ from the true infinite-horizon limits (`Papers.arxiv_2501_03794.ex2_prop6_tendsto`).
- **Counterexamples ([`Errata.lean`](Papers/arxiv_2501_03794/Errata.lean))**:
  - `Papers.arxiv_2501_03794.prop6_printed_intermediate_counterexample`: on the linear survival table at $i = 0$ (eliminating exponential-integral terms), $l = 0$, $n = 2$, $j = 2$, $n_1 = 1$, $m = 1$, `prop6PrintedSum` is strictly less than the true expectation.
  - `Papers.arxiv_2501_03794.prop6_printed_boundary_ei_counterexample`: on the linear survival table at $n = 1$ (no intermediate years), $l = 0$, $j = 3$, $n_1 = 1$, $m = 1$, $i = 1/20$, even with the unbound $q_{x+k}$ disambiguated to $q_{x+n+l}$, `prop6PrintedSum` is strictly less than the true expectation.
- **Amended statements ([`Subannual.lean`](Papers/arxiv_2501_03794/Subannual.lean))**:
  - `Papers.arxiv_2501_03794.expectation_subannual_increasing_discountFactor_pow_balducci` (with specializations `expectation_subannual_increasing_discountFactor_pow_balducci_of_zero` and `expectation_subannual_increasing_discountFactor_pow_balducci_of_one`), incorporating full inner ranges $0 \le d < j$ on intermediate years, $\sum_{d=0}^{n_1-1}$ and $q_{x+n+l}$ on the boundary year, and the $n_1 \ne 0$ positivity guards at $x + n + l$.

---

### 4. Zero-Mortality Limit in Remark 5

- **Source location**: `sn-article.tex`, `arXiv:2501.03794v1`, Section 2, Remark 5 (line 348).
- **Note**: Referring to the summands of Proposition 4, Remark 5 states that if $q_{x+k} = 0$, the limits as $q_{x+k} \to 0$ in those summands are ${}_k p_x \cdot k^m \cdot \nu^{mk} \cdot (\nu^m - 1)$. In fact, the $k$-th summand of the second (exponential-integral) sum in Proposition 4 carries $(k + 1)^m$ rather than $k^m$ and converges as $q_{x+k} \to 0^+$ to ${}_k p_x \cdot (k + 1)^m \cdot \nu^{mk} \cdot (\nu^m - 1)$, while the combined $k$-th term (summing both sums in Proposition 4) converges to $0$ (consistent with zero probability of death in $[k, k + 1)$).
- **Counterexamples ([`Errata.lean`](Papers/arxiv_2501_03794/Errata.lean))**:
  - `Papers.arxiv_2501_03794.remark5_ei_summand_counterexample_zero` ($k = 0$) and `Papers.arxiv_2501_03794.remark5_ei_summand_counterexample_one` ($k = 1$): on the linear survival table with $i = 1/20$, $m = 1$, the second-sum limit differs from ${}_k p_x \cdot k^m \cdot \nu^{mk} \cdot (\nu^m - 1)$.
  - `Papers.arxiv_2501_03794.remark5_total_summand_counterexample_one` ($k = 1$): the combined $k$-th summand converges to $0 \ne {}_1 p_0 \cdot 1^1 \cdot \nu^1 \cdot (\nu^1 - 1)$.
- **Amended statements ([`Moments.lean`](Papers/arxiv_2501_03794/Moments.lean))**:
  - `Papers.arxiv_2501_03794.tendsto_propFour_ei_summand_at_zero_mort`: limit ${}_k p_x (k + 1)^m \nu^{mk} (\nu^m - 1)$.
  - `Papers.arxiv_2501_03794.tendsto_propFour_total_summand_at_zero_mort`: combined $k$-th summand limit $0$.
