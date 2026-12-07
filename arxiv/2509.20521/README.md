# Scaled Arndt Compositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian Hopkins and Augustine Munagi, *"Scaled Arndt Compositions"*
(`arXiv:2509.20521v1`).

## Formalization Notes

# Source Statement Discrepancies and Formalization Notes (`arXiv:2509.20521v1`)

All citations refer to the compiled LaTeX source (`HMx.tex`,
strictly before `\end{document}`) of Brian Hopkins and Augustine Munagi, *"Scaled Arndt
Compositions"*, `arXiv:2509.20521v1` (`arXiv:2509.20521v1`, 2025-09-24).

### 1. Lower summation limit `r = 0` and threshold `n > s + t` in Corollary 2 (`\label{rec}`, `HMx.tex`, lines 95–98, `arXiv:2509.20521v1`)

- **Compiled statement**: For relatively prime positive integers $s$ and $t$, Corollary 2
  (`\label{rec}`, `HMx.tex`, lines 95–98) displays
  $$a_{s,t}(n) = \left(\sum_{r=1}^{s-1} a_{s,t}\!\left(n - r - \left\lceil\frac{rt + 1}{s}\right\rceil\right)\right) + a_{s,t}(n - s - t).$$
- **Note**:
  1. The summation index in the displayed formula starts at $r = 1$ rather than $r = 0$, omitting
     the $r = 0$ ($m_0 = 1$) summand $a_{s,t}(n - 1)$. In the proof immediately following
     (`HMx.tex`, lines 104–106), the rational generating function is derived as
     $$\frac{1 - x^{s+t}}{1 - x^{s+t} - \sum_{r=0}^{s-1} x^{m_r}},$$
     whose denominator includes $r = 0$ ($x^{m_0} = x$), and every generating function and numerical
     sequence in `HMx.tex` (lines 114–121 and Table 3 on lines 133–141) includes the $a_{s,t}(n - 1)$
     term. Since $a_{s,t}(n - 1) \ge 1$ for every $n > s + t \ge 2$, the displayed right-hand side
     starting at $r = 1$ is strictly smaller than $a_{s,t}(n)$ for all positive integers $s, t$ and
     all $n > s + t$. For instance, at $(s, t) = (2, 3)$ and $n = 6$, Table 1 and
     Table 3 give $a_{2,3}(6) = 7$, whereas the $r = 1$ expression gives
     $a_{2,3}(6 - 3) + a_{2,3}(6 - 5) = a_{2,3}(3) + a_{2,3}(1) = 2 + 1 = 3 \ne 7$ (with $r = 0$
     included, $a_{2,3}(5) + a_{2,3}(3) + a_{2,3}(1) = 4 + 2 + 1 = 7$).
  2. Because the numerator of the rational generating function is $1 - x^{s+t}$ rather than $1$,
     extraction of the coefficient of $x^n$ yields the homogeneous recurrence for $n > s + t$ (as
     noted in `HMx.tex`, line 110, where the first $s + t$ terms provide the initial values). At the
     boundary $n = s + t$ (with $a_{s,t}(0) = 1$, `HMx.tex`, line 112), the $-x^{s+t}$ numerator
     term cancels $-a_{s,t}(0) x^{s+t}$ on the left-hand side, so even with $r = 0$ included the
     homogeneous right-hand side exceeds $a_{s,t}(s + t)$ by $a_{s,t}(0) = 1$; for example, at
     $(s, t, n) = (2, 3, 5)$, $a_{2,3}(5) = 4$ while $a_{2,3}(4) + a_{2,3}(2) + a_{2,3}(0) = 3 + 1 + 1 = 5$.
- **Counterexample witnesses (`Recurrence.lean`)**:
  - `Papers.arxiv_2509_20521.scaledArndtCount_gt_unrepaired_rhs` and
    `Papers.arxiv_2509_20521.scaledArndtCount_ne_unrepaired_rhs` (strict inequality and
    disequality for all $0 < s$, $0 < t$, and $s + t < n$).
  - `Papers.arxiv_2509_20521.corollary2_unrepaired_counterexample_2_3_6` ($0 < 2$, $0 < 3$,
    $\gcd(2, 3) = 1$, $2 + 3 < 6$, $a_{2,3}(6) = 7 \ne 3$) and
    `Papers.arxiv_2509_20521.corollary2_unrepaired_counterexample_3_2_6` ($a_{3,2}(6) = 19 \ne 9$).
  - `Papers.arxiv_2509_20521.scaledArndtCount_add_ne_recurrence_rhs` and
    `Papers.arxiv_2509_20521.recurrence_boundary_ne_at_add_2_3_5` ($a_{2,3}(5) = 4$ vs. $5$ at
    $n = s + t$).
- **Amended theorems (`Recurrence.lean`)**:
  - `Papers.arxiv_2509_20521.scaledArndtCount_recurrence`,
    `Papers.arxiv_2509_20521.scaledArndtCount_recurrence_Ico`, and
    `Papers.arxiv_2509_20521.scaledArndtCount_recurrence_ceil` (for $0 < s$, $0 < t$, and
    $s + t < n$, summing over $0 \le r < s$).
  - `Papers.arxiv_2509_20521.scaledArndtCount_le_add` and
    `Papers.arxiv_2509_20521.scaledArndtCount_add_eq_sum_range` (exact initial-value recurrence
    for $1 \le n \le s + t$).

## Source & Attribution

- **Title**: *Scaled Arndt Compositions*
- **Author(s)**: Brian Hopkins, Augustine Munagi
- **Copyright**: Copyright © 2025 Brian Hopkins, Augustine Munagi (retained under CC BY 4.0; no
  separate verbatim copyright notice appears in the compiled LaTeX source).
- **Source**: https://arxiv.org/abs/2509.20521 (`arXiv:2509.20521v1`, `arXiv:2509.20521v1`,
  2025-09-24); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2509_20521.lean` and
  `Papers/arxiv_2509_20521/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from the source preprint, including the statement repair and
  counterexample witnesses documented in `## Formalization Notes`. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2509.20521v1` (all compiled content in
  `HMx.tex` across Sections 1–3, Theorem 1, Corollary 2, and
  Tables 1–3).
- **Generality and statement repair**: Both the explicit bijection of Theorem 1
  (`scaledArndtEquivCongruence`, `scaledArndtCount_eq_congruenceCompositionCount`) and the rational
  generating function and recurrence of Corollary 2 (`scaledArndtSeries_denom_mul`,
  `scaledArndtCount_recurrence`) are proved for all positive integers $s$ and $t$ (generalizing the
  coprime assumption $\gcd(s, t) = 1$, alongside explicit $\gcd$-reduction identities). In
  Corollary 2, the printed recurrence sum starts at $r = 1$ rather than $r = 0$ and
  omits the threshold $n > s + t$; see `## Formalization Notes` for the repaired recurrence and
  counterexample witnesses.

## Mathematical Overview & Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2509_20521` on Mathlib's
canonical `Composition n`, `PowerSeries R`, and `Nat.fib` types:

| Paper section / item (`HMx.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §1–§2 Definitions, scaling invariance, $\gcd$ reduction, and bounds $1 \le a_{s,t}(n) \le 2^{n-1}$ (lines 32–44, 110, 112) | `Bijection.lean` | `IsScaledArndt`, `scaledArndtCompositions`, `scaledArndtCount`, `scaledArndtCompositions_mul_left`, `scaledArndtCount_div_gcd`, `scaledArndtCount_bounds`, `comp321_mem_scaledArndt_one_one_and_not_two_three`, `comp34_mem_scaledArndt_three_two_and_not_one_one` |
| §2 Theorem 1 (`\label{big}`, lines 45–59): pair-and-singleton bijection onto congruence-restricted compositions | `Bijection.lean` | `residueTerm`, `ceil_mul_add_one_div`, `residueTerm_strictMono`, `residueTerm_lt_add`, `IsAllowedResiduePart`, `IsCongruenceRestricted`, `scaledArndtEquivCongruence`, `scaledArndtCount_eq_congruenceCompositionCount` |
| §2 Table 1 (`\label{big23}`, lines 61–74): explicit bijection between $A_{2,3}(6)$ and $C_{1,3(5)}(6)$ | `Bijection.lean` | `image_blocks_scaledArndtCompositions_2_3_6`, `scaledArndtCount_2_3_6`, `table1_bijection_images`, `image_blocks_congruenceCompositions_2_3_6` |
| §2 Proof of Corollary 2 (lines 100–110): Heubach–Mansour restricted-part generating series and periodic rational generating functions | `RestrictedGenerating.lean` | `HasPartsIn`, `restrictedCompositions`, `restrictedCompositionCount`, `one_sub_partIndicatorSeries_mul_restrictedCompositionSeries`, `restrictedCompositionSeries_eq_inv`, `periodicPartSet`, `periodic_denom_mul_restrictedCompositionSeries`, `restrictedCompositionCount_periodic_recurrence`, `restrictedCompositionCount_periodic_le` |
| §2 Corollary 2 (`\label{rec}`, lines 95–110): rational generating function, repaired linear recurrence ($n > s + t$), initial values ($1 \le n \le s + t$), and discrepancy counterexamples | `Recurrence.lean` | `scaledArndtSeries`, `scaledArndtSeries_denom_mul`, `scaledArndtSeries_eq_mul_inv`, `scaledArndtCount_recurrence`, `scaledArndtCount_recurrence_Ico`, `scaledArndtCount_recurrence_ceil`, `scaledArndtCount_le_add`, `scaledArndtCount_gt_unrepaired_rhs`, `corollary2_unrepaired_counterexample_2_3_6`, `recurrence_boundary_ne_at_add_2_3_5` |
| §1–§2 Classical Fibonacci identity $a_{1,1}(n) = F_n$, $(1, t)$ and $(s, 1)$ OEIS families, $s + t = 5$ series, Table 2, and Table 3 | `Recurrence.lean` | `scaledArndtCount_one_one`, `scaledArndtSeries_one_one`, `scaledArndtCount_one_left_recurrence`, `scaledArndtCount_one_right_recurrence`, `scaledArndtSeries_one_four`, `scaledArndtSeries_two_three`, `scaledArndtSeries_three_two`, `scaledArndtSeries_four_one`, `scaledArndtCount_three_four_values`, `table2_residues`, `table3_counts` |
| §3 Affine scaled Arndt compositions $s c_{2i-1} > t c_{2i} + k$ (lines 145–150) | `Bijection.lean` | `IsAffineScaledArndt`, `affineScaledArndtCompositions`, `affineScaledArndtCount`, `affineScaledArndtCompositions_zero`, `affineScaledArndtCount_anti_shift`, `affineScaledArndtCount_two_three_strict_lt` |

## Formalization Notes (Non-Discrepancies)

- **Introduction preview inequalities (`HMx.tex`, line 36) and Fibonacci count notation (line 39)**:
  The introductory overview on line 36 informally writes $s c_{2i-1} \ge t c_{2i}$ and
  $s c_{2i-1} \ge t c_{2i} + k$, whereas the actual definitions in Section 2 (`HMx.tex`, line 39,
  supported by $2 \cdot 3 \not> 3 \cdot 2$ on line 43 and the proof of Theorem 1 on line 50) and
  Section 3 (`HMx.tex`, line 148) use the strict inequalities $s c_{2i-1} > t c_{2i}$ and
  $s c_{2i-1} > t c_{2i} + k$; `IsScaledArndt` and `IsAffineScaledArndt` follow the formal
  strict-inequality definitions. Likewise, line 39 prints $A_{1,1}(n) = F_n$ where the cardinality
  $a_{1,1}(n) = |A_{1,1}(n)| = F_n$ is intended (`scaledArndtCount_one_one`).
- **Proof of Theorem 1 (`\label{big}`, `HMx.tex`, lines 52 and 54)**: When describing parts $d > 1$
  in the image of a pair $(a, b)$ with $b = q s + r$, lines 52 and 54 write $1 \le r \le s - 1$;
  when $s \mid b$ ($r = 0$ and $q = b / s \ge 1$), the formula on line 51 produces
  $d = q(s + t) + 1 > 1$ with $r = 0$, matching the Theorem 1 statement ($0 \le r \le s - 1$) and
  the entry $(4, 2) \mapsto (6)$ in Table 1. In `Bijection.lean`,
  `scaledArndtEquivCongruence` treats all $0 \le r < s$ uniformly and establishes Theorem 1 for all
  positive integers $s$ and $t$ (without requiring $\gcd(s, t) = 1$).
- **Empty-composition convention at $n = 0$ (`HMx.tex`, lines 32, 39, 112)**: Following Mathlib's
  `Composition 0` and line 112 of `HMx.tex` (*"there is one empty composition of zero"*),
  `scaledArndtCount s t 0 = 1`, while $F_0 = 0$; Arndt's identity $a_{1,1}(n) = F_n$ holds for all
  positive $n \ge 1$ (`scaledArndtCount_one_one`), matching Section 1's standing domain of
  compositions of positive integers.
