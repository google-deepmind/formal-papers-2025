# A Closed-Form Symbolic Generator: $A^n + B^n = C^n + D^n$, for $n = 2, 3$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jamal Agbanwa's preprint on divisor-based parametrizations and a
closed-form symbolic generator for integer solutions to $A^n + B^n = C^n + D^n$ ($n = 2, 3$).

## Source & Attribution

- **Title**: *A Closed-Form Symbolic Generator: $A^n + B^n = C^n + D^n$, for $n = 2,3$*
- **Author(s)**: Jamal Agbanwa
- **Copyright**: Copyright © 2025 Jamal Agbanwa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19173 (`arXiv:2506.19173v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All definitions, algebraic and combinatorial identities, divisor parametrizations and completeness
theorems, closed-form generator theorems, numerical examples, digit-count verifications, and
asymptotic growth bounds in `arXiv:2506.19173v1` are formalized and proved under standard Lean
axioms, with no external axioms and no `sorry`.

Notably, both conjectures stated in Section 2.2 of the preprint are proved unconditionally as
theorems:
1. **Conjecture 1 (Infinite Families for $n = 3$)**: `conjecture_1_infinite_two_cube_sums` and
   `conjecture_1_infinite_two_cube_sums_nat` (with existential corollary
   `exists_infinite_two_cube_sums`) prove unconditionally that the closed-form generator produces
   infinitely many positive integers expressible as sums of two positive cubes in two distinct ways
   (with strict ordering $0 < B(c_1) < D(c_1) < C(c_1) < A(c_1)$ for all $c_1 \ge 1$).
2. **Conjecture 2 (Divisor Bounds $r < \sqrt[n]{\Delta_n}$)**: `quadParamC_pos_iff_lt_sqrt`,
   `quadParamInt_pos_iff_lt_sqrt`, `quadParamInt_pos_imp_lt_sqrt` ($n = 2$), and
   `cubicParamCPlus_pos_iff_cube_lt`, `cubicParamCPlus_pos_iff_lt_rpow`, `cubicParamC_pos_iff`,
   `cubic_int_pos_imp_lt_rpow`, `cubicParamIntCPlus_pos_iff_lt_rpow`, `cubic_four_pos_iff_lt_rpow`
   ($n = 3$) prove that $r < \sqrt[n]{\Delta_n}$ is an exact necessary and sufficient condition for
   strictly positive values of the positive-branch parameters $B$ and $C$ (and hence $A$ and $D$),
   while `not_rat_cubicParamCPlus_999_1` and `cubic_neg_C_counterexample_1729` establish exact
   rationality and sign boundaries.

See [Formalization Notes](#formalization-notes) for a small number of minor arithmetic/typographical discrepancies in
the preprint (`arXiv:2506.19173v1`) together with compiling Lean counterexamples and repaired
statements.

## Module Overview

All paper-specific declarations live inside `namespace Papers.arxiv_2506_19173` and are re-exported
by [`Papers/arxiv_2506_19173.lean`](Papers/arxiv_2506_19173/).

| Module | Paper Coverage (`arXiv:2506.19173v1`) | Key Declarations |
| :--- | :--- | :--- |
| [`QuadraticDivisor.lean`](Papers/arxiv_2506_19173/QuadraticDivisor.lean) | Section 2.1 ($n = 2$ divisor parametrization, completeness, combinatorial insight, Examples 1–2, $n = 2$ case of Conjecture 2) | `IsEqualPowerSum`, `quadParamC`, `quadParamA`, `quadParamIntC`, `quadParamIntA`, `quadParam_isEqualPowerSumReal`, `quad_division_reduction`, `quad_combinatorial_iff`, `quadParam_dvd_iff_even_sub`, `quadParamInt_isEqualPowerSum`, `quadParamInt_complete`, `quadParamC_pos_iff_lt_sqrt`, `example_delta_24`, `delta_24_int_divisors_le_sqrt`, `example_delta_15_odd`, `example_delta_1000_first`, `example_delta_1000_second`, `delta_1000_int_divisors_below_sqrt` |
| [`CubicDivisor.lean`](Papers/arxiv_2506_19173/CubicDivisor.lean) | Section 2.2 ($n = 3$ cubic-to-quadratic reduction, radical parametrization, completeness, coupled quadratic Eq. (2.15), Hardy–Ramanujan $1729$, Theorem 3.1 divisor part, $n = 3$ case of Conjecture 2, Heuristic, Combinatorial insights & Figure 2 Pascal's triangle) | `cubicDisc`, `cubicParamC`, `cubicParamA`, `cubicParamCPlus`, `cubicParamCMinus`, `binomial_diff_pow`, `pascal_triangle_rows_0_to_3`, `pascal_row2_diff_identity`, `pascal_row3_diff_identity`, `cubic_pascal_identity`, `cubicParamC_quadratic`, `cubicParamA_cube`, `cubicParam_disc_root_identity`, `cubicParam_sum_cubes`, `theorem_3_1_divisor_real`, `cubicParam_complete`, `cubicParamPlus_complete`, `coupled_quadratic_iff_equal_cubes`, `coupled_quadratic_3_9_iff`, `hardy_ramanujan_plus_example`, `hardy_ramanujan_minus_example`, `cubicParamCPlus_pos_iff_lt_rpow`, `cubicParamCPlus_nonneg_iff_le_rpow`, `cubic_four_pos_iff_lt_rpow`, `not_rat_cubicParamCPlus_999_1`, `cubic_neg_C_counterexample_1729`, `cubicDisc_eq_sq_of_int_diff` |
| [`SymbolicGenerator.lean`](Papers/arxiv_2506_19173/SymbolicGenerator.lean) | Section 2.2 (closed-form symbolic generator, Theorem 3.1 closed-form family, Table 1, $1729$ exclusion, $c_1 = 5$ and $c_1 = 8$ examples, Conjecture 1) | `alphaRoot`, `betaRoot`, `genA`, `genB`, `genC`, `genD`, `genIntA`, `genIntB`, `genIntC`, `genIntD`, `genA_eq_int`, `genB_eq_int`, `genC_eq_int`, `genD_eq_int`, `gen_is_integer`, `gen_pell_identity`, `gen_coupled_quadratic`, `gen_cube_diff_eq_delta3`, `theorem_3_1_real`, `theorem_3_1_int`, `theorem_3_1_isEqualPowerSum`, `genInt_zero_example`, `table_1_solutions`, `example_c1_5`, `record_c1_8_example`, `genInt_cube_sum_ne_1729`, `genInt_strict_order`, `genInt_cube_sum_strictMono`, `conjecture_1_infinite_two_cube_sums` |
| [`GrowthAnalysis.lean`](Papers/arxiv_2506_19173/GrowthAnalysis.lean) | Section 2.2 (Headline Result, Growth Rate Analysis, Table 2, Figure 1 digit-growth plot, $c_1 = 100$ digit counts, unification of Theorem 3.1 formulations) | `betaRoot_gt_thirteen`, `betaRoot_lt_fourteen`, `alphaRoot_pos`, `alphaRoot_lt_one`, `alphaRoot_decimal_bounds`, `betaRoot_decimal_bounds`, `alphaRoot_pow_tendsto_zero`, `genA_bounds`, `genA_div_betaRoot_tendsto`, `log_genA_div_tendsto`, `log10_genA_div_tendsto`, `log10_genA_sub_affine_tendsto`, `log10_betaRoot_bounds`, `log10_betaRoot_sharp_bounds`, `log10_prefactor_bounds`, `fig_digit_growth_points`, `genIntA_100_digit_count`, `genIntB_100_digit_count`, `genIntC_100_digit_count`, `genIntD_100_digit_count`, `digits_genIntA_div_tendsto`, `genIntDelta3`, `genC_eq_cubicParamCPlus`, `genB_eq_cubicParamCPlus`, `genA_eq_cubicParamAPlus`, `genD_eq_cubicParamAPlus`, `theorem_3_1_unification` |

## Formalization Notes

This document records statement discrepancies identified between the compiled LaTeX source
(`main.tex`, version `arXiv:2506.19173v1`) and verified Lean 4
formalizations, together with compiling Lean counterexamples and repaired statements.

---

### 1. Integrality Condition for $n = 2$ Divisors (`Example 2` and `Conjecture 2`)

- **Source location (`arXiv:2506.19173v1`)**:
  - `main.tex`, Section 2.1, Example 2 (line 229)
  - `main.tex`, Section 2.2, Conjecture 2 (lines 703–713)
- **Statement discrepancy**:
  In Example 2 ($\Delta_2 = 1000$), after restricting to positive divisors $r < \sqrt{1000}$ and
  removing odd divisors $\{5, 25\}$, the text states that $\{2, 4, 8, 10, 20\}$ are divisors
  sure to yield integer values for $A, B, C, D$. Similarly, the prose following Conjecture 2
  states that $r < \sqrt[n]{\Delta_n}$ ensures that $\frac{\Delta_n - r^2}{2r}$ is a non-negative
  integer. For $\Delta_2 = 1000$ and $r = 8$, we have $r > 0$, $r \mid 1000$, $r$ even, and
  $8 < \sqrt{1000}$, yet $\Delta_2 / r = 125$ is odd, so
  $$C = \frac{1000 - 8^2}{2 \cdot 8} = \frac{936}{16} = \frac{117}{2} \notin \mathbb{Z}.$$
- **Lean counterexample**:
  `Papers.arxiv_2506_19173.erratum_delta_1000_r_8_counterexample` in
  `Papers/arxiv_2506_19173/QuadraticDivisor.lean`:
  ```lean
  (0 : ℤ) < 8 ∧ (8 : ℤ) ∣ 1000 ∧ (8 : ℝ) < Real.sqrt 1000 ∧
    ¬ ((2 * 8 : ℤ) ∣ 1000 - 8 ^ 2) ∧ quadParamC 1000 8 = 117 / 2
  ```
- **Repaired statement**:
  For $\Delta_2 \in \mathbb{Z}_{>0}$ and $r \in \mathbb{Z}_{>0}$ dividing $\Delta_2$,
  $\frac{\Delta_2 \pm r^2}{2r} \in \mathbb{Z}$ if and only if $\Delta_2 / r \equiv r \pmod{2}$
  (`Papers.arxiv_2506_19173.quadParam_dvd_iff_even_sub`), and positive integrality holds if
  and only if in addition $r < \sqrt{\Delta_2}$
  (`Papers.arxiv_2506_19173.quadParamInt_pos_iff_lt_sqrt`). For $\Delta_2 = 1000$, the exact
  set of positive divisors $r < \sqrt{1000}$ yielding integer parameters is $\{2, 4, 10, 20\}$
  (`Papers.arxiv_2506_19173.delta_1000_int_divisors_below_sqrt`).

---

### 2. Discriminant Evaluations and Negative-Branch Sum for $\Delta_3 = 999$

- **Source location (`arXiv:2506.19173v1`)**:
  - `main.tex`, Section 2.2, lines 446, 450, and 484
- **Statement discrepancy**:
  1. At $\Delta_3 = 999$, lines 446 and 450 write
     $t_{3,1}^2 = 11988 \cdot 3 - 3 \cdot 3^4 = 189$ and
     $t_{3,2}^2 = 11988 \cdot 9 - 3 \cdot 9^4 = 297$, writing the square roots $t_{3,1} = 189$ and
     $t_{3,2} = 297$ in place of their squares $189^2 = 35721$ and $297^2 = 88209$.
  2. In the negative-branch evaluation (line 484), the text writes
     $(-9)^3 + (-10)^3 = (-12)^3 + (-1)^3 = 1729$, omitting the minus sign on the common sum
     $-1729$.
- **Lean counterexamples**:
  `Papers.arxiv_2506_19173.erratum_discriminant_999` and
  `Papers.arxiv_2506_19173.erratum_hardy_ramanujan_minus_sum` in
  `Papers/arxiv_2506_19173/CubicDivisor.lean`.
- **Repaired statement**:
  `cubicDisc 999 3 = 35721` ($= 189^2$), `cubicDisc 999 9 = 88209` ($= 297^2$), and
  $(-9)^3 + (-10)^3 = (-12)^3 + (-1)^3 = -1729$
  (`Papers.arxiv_2506_19173.hardy_ramanujan_minus_example`).

---

### 3. Headline Formula Exponent Grouping and Growth-Rate Constants

- **Source location (`arXiv:2506.19173v1`)**:
  - `main.tex`, Section 2.2, Headline Result (lines 633–635, 640)
  - `main.tex`, Section 2.2, Growth Rate Analysis (lines 727, 739,
    744, 772, 844)
- **Statement discrepancy**:
  1. In the Headline Result (lines 633–635), the text writes
     $A(c_1) = \frac{-6 + \alpha^{c_1} + \beta^{c_1}}{4} + 3$ with
     $\alpha = (15 - 7\sqrt{3})(7 - 4\sqrt{3})$ and $\beta = (15 + 7\sqrt{3})(7 + 4\sqrt{3})$,
     which raises the prefactors $(15 \mp 7\sqrt{3})$ to the $c_1$-th power. At $c_1 = 0$ this
     expression evaluates to $2 \neq 9 = A(0)$, and at $c_1 = 2$ it disagrees with $A(2) = 1317$.
  2. In the Growth Rate Analysis (lines 727, 739, 744), $\beta = 7 + 4\sqrt{3}$ is approximated as
     $14.928$ instead of $\approx 13.9282$, $\log_{10}(\beta)$ is approximated as $1.1739$ instead
     of $\approx 1.1439$, and $\log_{10}((15 + 7\sqrt{3})/4)$ is approximated as $0.253$ instead
     of $\approx 0.8313$, leading to the linear estimate $1.4 \cdot c_1$ ($\approx 140$ digits at
     $c_1 = 100$) rather than the true asymptotic slope $\log_{10}(7 + 4\sqrt{3}) \in (1.11, 1.15)$
     (giving $116$ digits at $c_1 = 100$, close to line 640's remark of $115$ digits).
- **Lean counterexamples**:
  `Papers.arxiv_2506_19173.erratum_headline_alpha_power` and
  `Papers.arxiv_2506_19173.erratum_growth_constants` in
  `Papers/arxiv_2506_19173/GrowthAnalysis.lean`.
- **Repaired statement**:
  With $\alpha = 7 - 4\sqrt{3}$ and $\beta = 7 + 4\sqrt{3}$,
  $$A(c_1) = \frac{-6 + (15 - 7\sqrt{3})\alpha^{c_1} + (15 + 7\sqrt{3})\beta^{c_1}}{4} + 3$$
  (`Papers.arxiv_2506_19173.genA_def`), satisfying
  $\lim_{c_1 \to \infty} \frac{\log_{10} A(c_1)}{c_1} = \log_{10} \beta \in (1.14, 1.15)$
  (`Papers.arxiv_2506_19173.log10_genA_div_tendsto`,
  `Papers.arxiv_2506_19173.log10_betaRoot_sharp_bounds`),
  $\log_{10}((15 + 7\sqrt{3})/4) \in (0.83, 0.84)$
  (`Papers.arxiv_2506_19173.log10_prefactor_bounds`), $116$ decimal digits for $A(100)$ and
  $C(100)$ (`Papers.arxiv_2506_19173.genIntA_100_digit_count`,
  `Papers.arxiv_2506_19173.genIntC_100_digit_count`), and $115$ decimal digits for $B(100)$ and
  $D(100)$ (`Papers.arxiv_2506_19173.genIntB_100_digit_count`,
  `Papers.arxiv_2506_19173.genIntD_100_digit_count`).

---

### 4. Base-10 Digit Count of $A(2)$ in Table 2 and Figure 1

- **Source location (`arXiv:2506.19173v1`)**:
  - `main.tex`, Table 2 (`\label{tab:digits}`, line 759) and Figure 1
    (`\label{fig:digit_growth}`, line 819)
- **Statement discrepancy**:
  Both Table 2 and Figure 1 list $3$ as the actual decimal digit count of $A(2)$. From Table 1
  (`\label{tab:solutions}`, line 578) and the closed-form generator, $A(2) = 1317$, which has $4$
  decimal digits ($10^3 \le 1317 < 10^4$), whereas $B(2) = 755$ has $3$ decimal digits.
- **Lean counterexample**:
  `Papers.arxiv_2506_19173.erratum_table2_digit_count` in
  `Papers/arxiv_2506_19173/GrowthAnalysis.lean`:
  ```lean
  genIntA 2 = 1317 ∧ (Nat.digits 10 (genIntA 2).toNat).length = 4 ∧
    (Nat.digits 10 (genIntA 2).toNat).length ≠ 3 ∧
    (Nat.digits 10 (genIntB 2).toNat).length = 3
  ```
- **Repaired statement**:
  For $c_1 = 1, 2, 3, 4, 5, 6, 7, 8$, the decimal digit counts of $A(c_1)$ are
  $2, 4, 5, 6, 7, 8, 9, 10$ respectively (`Papers.arxiv_2506_19173.fig_digit_growth_points`).
