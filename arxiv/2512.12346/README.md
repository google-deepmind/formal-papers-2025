# On Glaisher's Partition Theorem (`arXiv:2512.12346v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Glaisher's Partition Theorem*
- **Author(s)**: George E. Andrews, Aritram Dhar
- **Copyright**: Copyright © 2026 George E. Andrews, Aritram Dhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12346 (`arXiv:2512.12346v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of George E. Andrews and Aritram Dhar's
paper *"On Glaisher's Partition Theorem"* (`arXiv:2512.12346v3`,
`Andrews-Kumar-Yee_generalization_v1.tex`).

The formalization covers every section and result of the `v3` paper:

1. **Weighted partition identities and modulus-$m$ bijections (Section 1)**:
   - Partition counting functions $A_m(n)$ (`glaisherA`), $B_m(n)$ (`glaisherB`), residue-refined
     counts $B_m^{(k)}(n)$ (`glaisherBMod`), and companion/nonnegative-part counts $C_m(n)$
     (`glaisherC`) and $D_m(n)$ (`glaisherD`), together with concrete small-$n$ evaluations.
   - Euler's theorem `(1.1)`, **Theorem 1.1** (eq. `(1.2)`, Andrews--Kumar--Yee),
     **Theorem 1.2** (eq. `(1.3)`, Glaisher's theorem for all $m \ge 2$), eq. `(1.4)`,
     **Theorem 1.3** (eq. `(1.5)`, Lin--Zang's theorem for all $m \ge 2$), generating series
     `(2.1)` and `(2.4)`, and the general partition identity **Theorem 1.7** (eq. `(1.10)`).
2. **Cyclotomic $q$-series, Section 2 analysis, and Theorem 1.4**:
   - Roots of unity $\zeta_m, \omega$, character $\chi_m$, formal $q$-Pochhammer infinite
     products (`qPochhammerInfPS`), and Euler's identities `(2.2.5)` and `(2.2.6)`.
   - Standard-Lean-axioms formal and analytic counterexamples showing that the literal base-$q$
     print of eq. `(1.7)` in `v3` fails Theorems 1.4, 1.5, and 1.7 (`ErrorSeriesLiteral.lean`,
     `ErrorSeriesAnalytic.lean`).
   - Section-2-faithful base-$q^m$ repair of eq. `(1.7)` (`ErrorSeries.lean`,
     `ErrorSeriesAnalytic.lean`), proving eq. `(2.4)` (`powerSeries_glaisherC_eq_add_error`),
     **Theorem 1.4** (`glaisherC_eq_add_glaisherE_div`), **Theorem 1.7** (`theorem_1_7`), the
     $m = 2$ telescoping evaluations `errorPowerSeries_two` and `errorSeries_two_eq`, absolute
     summability `summable_errorSeries`, and the open-unit-disk power-series bridge
     `hasSum_glaisherE_mul_pow` on $\lVert q \rVert < 1$.
3. **Section 3 mod-$3$ theory (Theorem 1.5, Corollary 1.6, and Section 4 remark)**:
   - Both formal power series (`ℂ⟦X⟧`, `ModThreeIdentity.lean`) and analytic open-unit-disk
     ($\lVert q \rVert < 1$ in `ℂ`, `ModThreeAnalytic.lean`, `ErrorSeriesAnalytic.lean`) proofs of
     **Theorem 1.5** (eq. `(1.8)`), via `(3.1)`, `(3.2)`, the quadratic-factor
     expansion, and `tsum_glaisherE_three_mul_pow_eq`.
   - Exact coefficient formulas for $E_3(n)$ and **Corollary 1.6** (eq. `(1.9)`)
     with its sharp `↔` characterization and infinitude of shifted-triangular exceptions (where
     Section 4 notes the open problem of finding a bijective proof).
4. **Finite and infinite $q$-series decompositions (Theorem 1.8, Corollary 1.9, Remark 2)**:
   - Double-telescoping proof of **Theorem 1.8** (eq. `(1.11)`) over arbitrary
     fields, on the complex open unit disk $\lVert q \rVert < 1$, over `RatFunc K`, and in
     `PowerSeries R`, plus the $N \to \infty$ limit **Corollary 1.9** (eq. `(1.12)`),
     the $m = 2$ Andrews--Bachraoui specialization (**Remark 2**) and combinatorial
     partition generating-function bridges (`powerSeries_glaisherB_eq`,
     `powerSeries_glaisherB_eq_one_add_tsum`), and explicit numerical evaluation at
     $(m, N, q) = (3, 2, 1/2)$.

## Module Map & Key Declarations

| Module | Paper Coverage | Key Lean Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_12346/FiniteQSeries.lean` | Theorem 1.8 (eq. `(1.11)`), Remark 2 finite decompositions | `glaisherModDenom`, `qPochhammer_mul_eq_mul_prod_Icc`, `glaisherModDenom_step`, `one_add_sum_glaisherMod_mul_ringInverse`, `one_add_sum_glaisherMod_eq_div_field`, `one_add_sum_glaisherMod_eq_div`, `one_add_sum_two_glaisherMod_eq_div`, `one_add_sum_glaisherMod_three_two_one_half` |
| `Papers/arxiv_2512_12346/FiniteQSeriesAnalytic.lean` | Corollary 1.9 (eq. `(1.12)`), Remark 2 analytic limit on $\lVert q \rVert < 1$ | `summable_nat_glaisherMod`, `summable_glaisherMod`, `hasSum_nat_glaisherMod`, `hasSum_glaisherMod`, `one_add_tsum_glaisherMod_eq_div`, `one_add_tsum_nat_glaisherMod_eq_div`, `one_add_tsum_two_glaisherMod_eq_div` |
| `Papers/arxiv_2512_12346/FiniteQSeriesRatFunc.lean` | Universal rational-function identity for Theorem 1.8 (`RatFunc K`) | `one_add_sum_glaisherMod_ratFunc` |
| `Papers/arxiv_2512_12346/FiniteQSeriesPowerSeries.lean` | Formal power series `R⟦X⟧` forms of Theorem 1.8, Corollary 1.9, and Remark 2 combinatorial generating functions | `one_add_sum_glaisherMod_powerSeries`, `summable_glaisherMod_powerSeries`, `hasSum_glaisherMod_powerSeries`, `one_add_tsum_glaisherMod_powerSeries`, `powerSeries_glaisherB_eq`, `powerSeries_glaisherBMod_eq`, `powerSeries_glaisherB_eq_one_add_tsum`, `powerSeries_glaisherB_bounded_eq` |
| `Papers/arxiv_2512_12346/Partitions.lean` | Eq. `(1.1)`, Theorem 1.2 (eq. `(1.3)`), Eq. `(1.4)`, $C_m(n)$, $D_m(n)$ definitions & fibers | `glaisherA`, `glaisherB`, `glaisherBMod`, `glaisherC`, `IsSmallestPartExactPartition`, `glaisherD`, `glaisherA_two_eq_glaisherB_two`, `glaisherA_eq_glaisherB`, `glaisherB_eq_sum_glaisherBMod`, `glaisherB_zero_ne_sum_glaisherBMod`, `glaisherD_eq_sum_range` |
| `Papers/arxiv_2512_12346/PartitionCGeneratingFunction.lean` | Theorem 1.3 (eq. `(1.5)`, Lin--Zang), eq. `(2.1)`, Theorem 1.7 first chain | `glaisherBMod_pred_eq_glaisherC_succ`, `glaisherC_eq_sum_range_coeff`, `hasSum_glaisherC_powerSeries`, `powerSeries_glaisherC_eq`, `glaisherA_eq_sum_glaisherBMod_add_glaisherC_succ` |
| `Papers/arxiv_2512_12346/PartitionDGeneratingFunction.lean` | Generating series `(2.4)` for $D_m(n)$ and small evaluations | `glaisherD_eq_sum_range_coeff`, `hasSum_glaisherD_powerSeries`, `summable_glaisherD_powerSeries`, `powerSeries_glaisherD_eq`, `powerSeries_glaisherD_eq_geom` |
| `Papers/arxiv_2512_12346/AndrewsKumarYeeIdentity.lean` | Theorem 1.1 (eq. `(1.2)`, Andrews--Kumar--Yee at $m = 2$) | `glaisherB_two_eq_glaisherC_two_succ`, `two_mul_glaisherA_two_eq_glaisherD_two_succ`, `two_mul_glaisherC_two_succ_eq_glaisherD_two_succ`, `andrews_kumar_yee_identity` |
| `Papers/arxiv_2512_12346/RootsOfUnity.lean` | Roots of unity $\zeta_m, \omega$, character $\chi_m$, cyclotomic factorizations | `zeta`, `omega`, `chi`, `isPrimitiveRoot_zeta`, `sum_zeta_zpow`, `sum_zeta_pow`, `chi_eq_ite`, `chi_three_eq_omega_add`, `sum_chi_eq_zero`, `prod_one_sub_zeta_mul_complex`, `prod_one_sub_zeta_mul` |
| `Papers/arxiv_2512_12346/FormalQPochhammer.lean` | Infinite $q$-Pochhammer products, cyclotomic product identities, formal Euler `(2.2.5)` and `(2.2.6)` | `qPochhammerInfPS`, `hasProd_qPochhammerInfPS`, `qPochhammerInfPS_shift`, `qPochhammer_mul_qPochhammerInfPS`, `prod_qPochhammerInfPS_zeta`, `prod_qPochhammerInf_zeta`, `euler_inv_qPochhammerInfPS`, `invOfUnit_qPochhammerInfPS_eq`, `euler_qPochhammerInfPS` |
| `Papers/arxiv_2512_12346/PartitionCardBounds.lean` | Partition generating-function summability and $p(d)$ coefficient bounds for `qPochhammerInfPS` | `summable_partition_card_mul_pow`, `coeff_qPochhammerInfPS_eq_prod_range`, `norm_coeff_qPochhammerInfPS_prod_range_le`, `norm_coeff_qPochhammerInfPS_le`, `norm_coeff_invOfUnit_qPochhammerInfPS_le` |
| `Papers/arxiv_2512_12346/QPochhammerAnalyticEval.lean` | Open-unit-disk ($\lVert q \rVert < 1$) evaluation bridge between `ℂ⟦X⟧` and `TauCeti.qPochhammerInf` | `hasSum_coeff_qPochhammerInfPS`, `hasSum_coeff_invOfUnit_qPochhammerInfPS`, `hasSum_coeff_tsum_error_general` |
| `Papers/arxiv_2512_12346/ErrorSeriesLiteral.lean` | Literal base-$q$ print of eq. `(1.7)` and counterexamples | `errorPowerSeriesLiteral`, `glaisherELiteral`, `errorSeriesLiteral`, `glaisherELiteral_two_zero`, `glaisherELiteral_two_one`, `glaisherELiteral_two_two`, `glaisherELiteral_two_three`, `glaisherELiteral_three_four`, `not_theorem_1_4_literal`, `not_theorem_1_4_literal_gt_one`, `theorem_1_4_literal_nonvacuous`, `not_theorem_1_5_literal`, `not_theorem_1_7_literal` |
| `Papers/arxiv_2512_12346/ErrorSeries.lean` | Repaired base-$q^m$ eq. `(1.7)`, Section 2 eq. `(2.4)`, Theorem 1.4 (eq. `(1.6)`), Theorem 1.7 (eq. `(1.10)`) | `errorPowerSeries`, `glaisherE`, `errorSeries`, `glaisherE_eq_sum_range_coeff`, `powerSeries_glaisherC_eq_add_error`, `glaisherC_eq_add_glaisherE_div`, `mul_glaisherC_eq_glaisherD_add_glaisherE`, `glaisherE_eq_int`, `theorem_1_7`, `glaisherE_zero`, `glaisherE_one`, `errorPowerSeries_two`, `summable_errorSeries` |
| `Papers/arxiv_2512_12346/ModThreeIdentity.lean` | Section 3 formal eqs. `(3.1)`--`(3.2)`, Theorem 1.5 (eq. `(1.8)`), Corollary 1.6 (eq. `(1.9)`) | `errorPowerSeries_three_eq_omega`, `errorPowerSeries_three_eq_double_sum`, `errorPowerSeries_three_eq_tsum_quad`, `errorPowerSeries_three`, `errorPowerSeries_three_nat_shift`, `glaisherE_three_zero`, `glaisherE_three_one`, `glaisherE_three_two`, `glaisherE_three_choose_add_one`, `glaisherE_three_eq_zero_iff`, `three_mul_glaisherC_three_eq_glaisherD_three`, `glaisherC_three_eq_div_glaisherD_three`, `glaisherC_three_eq_div_iff`, `glaisherC_three_three_eq_div`, `infinite_glaisherC_three_ne_div` |
| `Papers/arxiv_2512_12346/ModThreeAnalytic.lean` | Analytic Euler `(2.2.5)`--`(2.2.6)`, Section 3 eq. `(3.1)`, Theorem 1.5 on $\lVert q \rVert < 1$ | `hasSum_pow_div_qPochhammer`, `tsum_pow_div_qPochhammer`, `hasSum_choose_qPochhammer`, `tsum_choose_qPochhammer`, `errorSeries_three_eq_omega`, `errorSeries_three_eq_tsum_quad`, `errorSeries_three_eq` |
| `Papers/arxiv_2512_12346/ErrorSeriesAnalytic.lean` | Open-unit-disk power-series bridges for eq. `(1.7)` & Theorem 1.5, plus analytic literal disproof | `hasSum_glaisherE_mul_pow`, `errorSeries_eq_tsum_glaisherE`, `errorSeries_two_eq`, `hasSum_glaisherELiteral_mul_pow`, `errorSeriesLiteral_eq_tsum_glaisherELiteral`, `not_theorem_1_4_literal_analytic`, `hasSum_glaisherE_three_mul_pow`, `tsum_glaisherE_three_mul_pow_eq` |

## Formalization Notes

### Positive-Integer Guard $n \ge 1$ in Eq. `(1.4)` (`arXiv:2512.12346v3`)

In Section 1 (`Andrews-Kumar-Yee_generalization_v1.tex:104-106`, `arXiv:2512.12346v3`), eq. `(1.4)`
states $B_m(n) = \sum_{j=1}^{m-1} B_m^{(j)}(n)$, where $B_m^{(j)}(n)$ counts partitions of $n$ into
parts not divisible by $m$ whose largest part is congruent to $j$ modulo $m$. At $n = 0$, the empty
partition of $0$ has no parts divisible by $m$ ($B_m(0) = 1$, `glaisherB_zero_right`), whereas an
empty partition has no largest part, so $B_m^{(j)}(0) = 0$ for every $j$ (`glaisherBMod_zero_right`)
and $\sum_{j=1}^{m-1} B_m^{(j)}(0) = 0 \ne 1$. Accordingly, `glaisherB_eq_sum_glaisherBMod` in
`Partitions.lean` includes the sharp hypothesis `hn : 1 ≤ n`, accompanied by the formal $n = 0$
counterexamples `glaisherB_zero_ne_sum_glaisherBMod` and
`not_forall_glaisherB_eq_sum_glaisherBMod` (matching Remark 2 and Corollary 1.9,
`Andrews-Kumar-Yee_generalization_v1.tex:166-170`, where the generating series separates the $n = 0$
term as $1 + \sum_{n=1}^{\infty} \cdots$).

### Base-$q^m$ Repair in Eq. `(1.7)` and Section 2 (`arXiv:2512.12346v3`)

In Section 2 (`Andrews-Kumar-Yee_generalization_v1.tex:200`, `arXiv:2512.12346v3`), splitting out the
$k = 0$ term yields

$$\frac{(q^m; q^m)_\infty}{m} \sum_{j=0}^{\infty} \frac{q^{mj}}{(q^m; q^m)_j}
\sum_{k=1}^{m-1} \frac{1}{(\zeta_m^k q^{j+1}; q)_\infty}.$$

Since $\frac{(q^m; q^m)_\infty}{(q^m; q^m)_j} = (q^{m(j+1)}; q^m)_\infty$ has base $q^m$, the
prefactor $(q^{m(n+1)}; q)_\infty$ printed with base $q$ in eq. `(1.7)`
(`Andrews-Kumar-Yee_generalization_v1.tex:133`) and line `202`
(`Andrews-Kumar-Yee_generalization_v1.tex:202`) omits the exponent $m$ on the second $q$.

- **Counterexamples under the literal base-$q$ print (`ErrorSeriesLiteral.lean`,
  `ErrorSeriesAnalytic.lean`)**: Defining `errorPowerSeriesLiteral`, `glaisherELiteral`, and
  `errorSeriesLiteral` literally with $(q^{m(n+1)}; q)_\infty$, Theorem 1.4 fails at
  $(m, n) = (2, 3)$ where $E_2^{\mathrm{lit}}(3) = -1 \ne 0$ while $2 C_2(3) = D_2(3)$
  (`not_theorem_1_4_literal`, `not_theorem_1_4_literal_gt_one`; analytic open-unit-disk disproof
  `not_theorem_1_4_literal_analytic`; non-vacuity witnessed at $(m, n) = (2, 2)$ by
  `theorem_1_4_literal_nonvacuous`), Theorem 1.5 fails at $X^4$ where
  $E_3^{\mathrm{lit}}(4) = -3 \ne -1$ (`not_theorem_1_5_literal`), and Theorem 1.7 fails at
  $(m, n) = (2, 2)$ (`not_theorem_1_7_literal`).
- **Sharp base-$q^m$ repair and full downstream proofs (`ErrorSeries.lean`, `ModThreeIdentity.lean`,
  `ModThreeAnalytic.lean`, `ErrorSeriesAnalytic.lean`)**: Defining `errorPowerSeries`, `glaisherE`,
  and `errorSeries` with the Section-2 base $(q^{m(n+1)}; q^m)_\infty$ matching line `200`, eq.
  `(1.7)` (`hasSum_glaisherE_mul_pow`, `errorSeries_eq_tsum_glaisherE`, `errorSeries_two_eq`), eq.
  `(2.4)` (`powerSeries_glaisherC_eq_add_error`), Theorem 1.4 (`glaisherC_eq_add_glaisherE_div`),
  Theorem 1.5 (`errorPowerSeries_three`, `errorSeries_three_eq`,
  `tsum_glaisherE_three_mul_pow_eq`), Corollary 1.6 (`glaisherC_three_eq_div_glaisherD_three`),
  and Theorem 1.7 (`theorem_1_7`) all hold in full generality for every $m \ge 2$.
