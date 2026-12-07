# Formalization of `arXiv:2502.21050v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Ying Wang and Yingrui Zhang,
*"Hankel determinants for convolution powers of Motzkin numbers"* (`arXiv:2502.21050v1`),
verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero external megatheorems and zero conditional conjecture axioms.

> **Important scope note:** All sound results of the paper — the $r = 1$ case, Theorems 1, 2, 4,
> 5, 6 (with sharp sign repairs for lines 235, 251, and 296), Proposition 10 (Sulanke–Xin's
> quadratic transformation $\tau$), the Section 3.1 and 3.2 calculations, and Conjecture 8 for
> $3 \le r \le 7$ — are formally proved. **Theorem 9** (`main.tex:193, 334-336`, *"The above
> Conjectures hold for $r \le 27$"*) is **formally refuted** under standard Lean axioms; see
> [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Hankel determinants for convolution powers of Motzkin numbers*
- **Author(s)**: Ying Wang, Yingrui Zhang
- **Copyright**: Copyright © 2025 Ying Wang, Yingrui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.21050 (`arXiv:2502.21050v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers

- `Matrix.hankel` (`PaperLib.Analysis.Approximation.PronyMethod.Hankel`) — Hankel matrix carrier
- `Nat.motzkin`, `PowerSeries.motzkinSeries`, `Nat.motzkin_eq_sum_choose_mul_catalan`,
  `PowerSeries.motzkinSeries_eq` (`PaperLib.Combinatorics.Enumerative.Motzkin`) — Motzkin
  numbers and generating function
- `PowerSeries`, `Polynomial`, `Matrix.det`, and block matrix determinant lemmas (`Mathlib`)

## Module Map

| File | Contents |
| --- | --- |
| `Papers/arxiv-2502.21050.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv-2502.21050/Defs.lean` | `seriesHankelMatrix`, `hankelDet`, `motzkinPowSeries`, `motzkinConv`, Chebyshev–Motzkin polynomials `motzkinHullPoly`, and quadratic functional equations for $F(x, r) = M(x)^r$ |
| `Papers/arxiv-2502.21050/SulankeXin.lean` | Section 2, Proposition 10 (`prop10_part_i/ii/iii`), anti-diagonal and lower-Toeplitz determinant reductions, and reusable $\tau$-step lemmas |
| `Papers/arxiv-2502.21050/Theorem1.lean` | $r = 1$ (`hankelDet_motzkinPowSeries_one`), Theorem 1 ($r = 2, 3$: `theorem1_part1`, `theorem1_part2`), and Section 3.1 (`sec3_eq_3G0`, `sec3_eq_3G3n`, `sec3_F3_initial_values`) |
| `Papers/arxiv-2502.21050/Theorem2.lean` | Theorem 2 ($r = 6$: `theorem2_rat`, `theorem2`), exact cancellation identity, and Conjecture 3 analysis for $r = 3, 6$ |
| `Papers/arxiv-2502.21050/Theorem4.lean` | Theorem 4 ($r = 4$: `theorem4_rat`, `theorem4`), Section 3.2 (`sec3_eq_4G0`, `sec3_eq_4G4n`), and disproof of the line-235 sign typo (`not_theorem4_literal_compiled`) |
| `Papers/arxiv-2502.21050/Theorem5.lean` | Theorem 5 ($r = 5$: `theorem5_rat`, `theorem5`) and disproof of the line-251 sign typo (`not_theorem5_literal_compiled`) |
| `Papers/arxiv-2502.21050/Theorem6Defs.lean` | Section 1/2 algebraic $\tau$-chain definitions and $F(x, 7) \to F_1^{(1)}$ initial reduction for $r = 7$ |
| `Papers/arxiv-2502.21050/Theorem6SegA.lean` | First Sulanke–Xin segment ($F_1^{(p)} \to F_8^{(p)}$) for $r = 7$ |
| `Papers/arxiv-2502.21050/Theorem6SegB.lean` | Second Sulanke–Xin segment ($F_8^{(p)} \to F_{14}^{(p)}$) for $r = 7$ |
| `Papers/arxiv-2502.21050/Theorem6SegC.lean` | Third Sulanke–Xin segment ($F_{14}^{(p)} \to F_1^{(p+1)}$) for $r = 7$ |
| `Papers/arxiv-2502.21050/Theorem6.lean` | Theorem 6 ($r = 7$: `theorem6_rat`, `theorem6`), $r = 7$ shift recursion, and disproof of the line-296 sign typo (`not_theorem6_literal_compiled`) |
| `Papers/arxiv-2502.21050/Theorem9Refutations.lean` | Exact evaluation $H_9(F(x, 9)) = 256$, Conjecture 3 refutation at $r = 9$, Conjecture 7 formalization/refutations/repairs for $r \in \{4, 5, 7\}$, minimal signed quasi-polynomial period Conjecture 8 for $3 \le r \le 7$ (plus $r = 1, 2$), and formal refutation of Theorem 9 on $3 \le r \le 27$ with non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Status | Lean Declarations (`Papers.arxiv_2502_21050.*`) |
| --- | --- | --- |
| $r = 1$ (`main.tex:172-174`) | Proved | `hankelDet_motzkinPowSeries_one`, `hankelDet_motzkinSeries` |
| Theorem 1 (`main.tex:177-191`, §3.1) | Proved | `theorem1_part1`, `theorem1_part2_rat`, `theorem1_part2`, `sec3_eq_3G0`, `sec3_eq_3G3n` |
| Theorem 2 (`main.tex:197-213`) | Proved | `theorem2_rat`, `theorem2`, `hankelDet_motzkinPowSeries_six_add_two_add_sub_one` |
| Conjecture 3 (`main.tex:193, 215-222`) | Formalized; proved for $r = 3, 6$ (relaxed); refuted at $r = 6$ (literal) and $r = 9$ | `Conjecture3SignCorrected`, `Conjecture3ConstantAlpha`, `conjecture3SignCorrected_{three,six}`, `not_conjecture3ConstantAlpha_six`, `not_conjecture3SignCorrected_nine` |
| Theorem 4 (`main.tex:227-240`, §3.2) | Repaired sign at line 235 + disproof of typo | `theorem4_rat`, `theorem4`, `sec3_eq_4G0`, `sec3_eq_4G4n`, `not_theorem4_literal_compiled` |
| Theorem 5 (`main.tex:242-256`) | Repaired sign at line 251 + disproof of typo | `theorem5_rat`, `theorem5`, `not_theorem5_literal_compiled` |
| Theorem 6 (`main.tex:259-315`) | Repaired sign at line 296 + disproof of typo | `theorem6_rat`, `theorem6`, `hankelDet_motzkinPowSeries_seven_add_two_add_sub_one`, `not_theorem6_literal_compiled` |
| Conjecture 7 (`main.tex:193, 317-326`) | Formalized ($r \ge 3$); refuted at $r \in \{4, 5, 7\}$; repaired for $r = 4, 5, 7$ | `Conjecture7Literal`, `Conjecture7SignRelaxed`, `not_conjecture7SignRelaxed_{four,five,seven}`, `conjecture7_repaired_{four,five,seven}` |
| Conjecture 8 (`main.tex:193, 328-331`) | Formalized (unique minimal signed quasi-polynomial period, $r \ge 3$); proved for $3 \le r \le 7$ | `HasSignedQuasiPolyPeriod`, `IsMinimalHankelShiftPeriod`, `isMinimalHankelShiftPeriod_unique`, `Conjecture8`, `conjecture8_le_seven` |
| Theorem 9 (`main.tex:193, 334-336`) | **Refuted** ($3 \le r \le 27$, with non-vacuity witness) | `Theorem9Literal`, `Theorem9SignRelaxed`, `not_theorem9Literal`, `not_theorem9SignRelaxed`, `not_theorem9_conj3_only`, `not_theorem9_conj7_only`, `theorem9_hypotheses_nonvacuous` |
| Proposition 10 (`main.tex:359-377`) | Proved | `prop10_part_i`, `prop10_part_ii`, `prop10_part_iii` |

## Scope Notes

The paper mentions Maple software computations for $r \le 27$ (`main.tex:224, 342`);
no external computer-algebra software is invoked, and all formal proofs and counterexamples
are verified directly in Lean 4.

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source of
Ying Wang and Yingrui Zhang, *"Hankel determinants for convolution powers of Motzkin numbers"*
(`arXiv:2502.21050v1`, `main.tex`). Every refutation and repair
below is proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Theorem 9 (`main.tex:193, 334-336`, `arXiv:2502.21050v1`)

**Compiled claim (`main.tex:334-336`, under the standing $r \ge 3$ scope of `main.tex:193`, referring to Conjectures 3, 7, and 8):**
> **Theorem 9.** *The above Conjectures hold for $r \leq 27$.*

**Discrepancy:**
Theorem 9 is false under both the literal constant-sign readings (`Conjecture3ConstantAlpha`,
`Conjecture7Literal`) and the sign-relaxed $n$-dependent readings (`Conjecture3SignCorrected`,
`Conjecture7SignRelaxed`) of Conjectures 3 and 7. It is independently refuted in both congruence
classes modulo $3$ within the standing scope $3 \le r \le 27$:

1. **Conjecture 3 fails at $r = 9 \in [3, 27]$ (`main.tex:215-222`).**
   Even the first equation of Conjecture 3 asserts
   $H_{rn}(F(x, r)) = (-1)^n (n + 1)^{r - 1}$ for all $r \ge 3$ with $r \equiv 0 \pmod 3$.
   At $r = 9$ and $n = 1$, this predicts $H_9(F(x, 9)) = (-1)^1 (1 + 1)^8 = -256$, whereas
   exact evaluation of the $9 \times 9$ integer Hankel matrix of $M(x)^9$ gives
   $H_9(F(x, 9)) = +256$.
2. **Conjecture 7 fails at $r \in \{4, 5, 7\} \subseteq [3, 27]$ (`main.tex:317-326`).**
   See Section 3 below for the specific counterexamples in Equations 1 and 3.

**Formal disproofs and non-vacuity witness (standard Lean axioms only):**
- `Papers.arxiv_2502_21050.hankelDet_motzkinPowSeries_nine_nine` ($H_9(F(x, 9)) = 256$)
- `Papers.arxiv_2502_21050.not_conjecture3SignCorrected_nine` and
  `Papers.arxiv_2502_21050.not_conjecture3ConstantAlpha_nine`
- `Papers.arxiv_2502_21050.not_theorem9_conj3_only`
- `Papers.arxiv_2502_21050.not_theorem9_conj7_only`
- `Papers.arxiv_2502_21050.not_theorem9SignRelaxed`
- `Papers.arxiv_2502_21050.not_theorem9Literal`
- `Papers.arxiv_2502_21050.theorem9_hypotheses_nonvacuous` (joint non-vacuity witness for
  $3 \le r \le 27$ in both congruence classes $r \equiv 0 \pmod 3$ and $r \equiv 1, 2 \pmod 3$)

**Downstream results depending on Theorem 9:** None (all remaining results of the paper are formalized).

---

### 2. Repairable Sign Discrepancies in Theorems 4, 5, and 6

### 2.1 Theorem 4 (`main.tex:235`, `arXiv:2502.21050v1`)

- **Compiled statement (`main.tex:235`):**
  $H_{12n+7}(F(x, 4)) = H_{12n+10}(F(x, 4)) = -64(n + 1)^2$.
- **Discrepancy:**
  At $n = 0$, $H_7(F(x, 4)) = +64 \neq -64$. In fact, the authors' own Section 3.2 calculation
  (`main.tex:478, 480`) gives $H_6(F_1^{(n+1)}) = +64(n + 1)^2$ and
  $H_9(F_1^{(n+1)}) = -64(n + 1)^2$, which via $H_{12n+j+1}(F(x, 4)) = H_j(F_1^{(n+1)})$ yields
  opposite signs:
  $$H_{12n+7}(F(x, 4)) = +64(n + 1)^2, \qquad H_{12n+10}(F(x, 4)) = -64(n + 1)^2.$$
- **Formalization:**
  Disproof of the literal compiled statement:
  `Papers.arxiv_2502_21050.not_theorem4_literal_compiled`.
  Sharp repaired statements: `Papers.arxiv_2502_21050.theorem4_rat` and
  `Papers.arxiv_2502_21050.theorem4` (all other ten residue classes match `main.tex:229-238`
  verbatim).

### 2.2 Theorem 5 (`main.tex:251`, `arXiv:2502.21050v1`)

- **Compiled statement (`main.tex:251`):**
  $H_{15n+9}(F(x, 5)) = H_{15n+12}(F(x, 5)) = 1000(n + 1)^3$.
- **Discrepancy:**
  At $n = 0$, $H_9(F(x, 5)) = -1000 \neq 1000$. The true values have opposite signs:
  $$H_{15n+9}(F(x, 5)) = -1000(n + 1)^3, \qquad H_{15n+12}(F(x, 5)) = +1000(n + 1)^3.$$
- **Formalization:**
  Disproof of the literal compiled statement:
  `Papers.arxiv_2502_21050.not_theorem5_literal_compiled`.
  Sharp repaired statements: `Papers.arxiv_2502_21050.theorem5_rat` and
  `Papers.arxiv_2502_21050.theorem5` (all other thirteen residue classes match `main.tex:244-254`
  verbatim).

### 2.3 Theorem 6 (`main.tex:296`, `arXiv:2502.21050v1`)

- **Compiled statement (`main.tex:296`):**
  $H_{21n+13}(F(x, 7)) = H_{21n+16}(F(x, 7)) = (-1)^{n+1} 537824 (n + 1)^5$.
- **Discrepancy:**
  At $n = 0$, $H_{13}(F(x, 7)) = +537824 \neq -537824$. The true values have opposite signs:
  $$H_{21n+13}(F(x, 7)) = (-1)^n \cdot 537824 (n + 1)^5, \qquad
    H_{21n+16}(F(x, 7)) = (-1)^{n+1} \cdot 537824 (n + 1)^5.$$
- **Formalization:**
  Disproof of the literal compiled statement:
  `Papers.arxiv_2502_21050.not_theorem6_literal_compiled`.
  Sharp repaired statements: `Papers.arxiv_2502_21050.theorem6_rat` and
  `Papers.arxiv_2502_21050.theorem6` (all other nineteen residue classes match
  `main.tex:261-313` verbatim).

---

### 3. Discrepancies in Conjectures 3 and 7 (`main.tex:193, 215-222, 317-326`)

### 3.1 Conjecture 3 (`main.tex:215-222`, `arXiv:2502.21050v1`)

1. **Missing alternating sign in the second identity at $r = 6$ (`main.tex:219`):**
   Theorem 2 gives
   $H_{6n+2}(F(x, 6)) + H_{6n-1}(F(x, 6)) = (-1)^{n+1} \cdot 9(n + 1)^5$ for all $n \ge 1$
   (`Papers.arxiv_2502_21050.hankelDet_motzkinPowSeries_six_add_two_add_sub_one`). Thus no
   $n$-independent constant $\alpha$ satisfies $H_{6n+2} + H_{6n-1} = 3^2 \alpha (n+1)^5$
   (`Papers.arxiv_2502_21050.not_conjecture3ConstantAlpha_six`), whereas allowing
   $\alpha_n = (-1)^{n+1}$ makes the identity hold for $r = 6$
   (`Papers.arxiv_2502_21050.conjecture3SignCorrected_six`).
2. **Sign failure of the first identity at $r = 9$ (`main.tex:218`):**
   As noted in Section 1, $H_9(F(x, 9)) = +256 \neq -256 = (-1)^1 (1 + 1)^8$
   (`Papers.arxiv_2502_21050.not_conjecture3SignCorrected_nine`).

### 3.2 Conjecture 7 (`main.tex:317-326`, `arXiv:2502.21050v1`)

Even when the unit signs $\alpha_n, \beta_n, \gamma_n \in \{\pm 1\}$ are allowed to depend on $n$
(`Papers.arxiv_2502_21050.Conjecture7SignRelaxed`), Conjecture 7 fails for every tested
$r \in \{4, 5, 7\}$ within the standing $r \ge 3$ scope:

- **Equation 1 (`main.tex:320`):** Asserts
  $H_{3rn} = H_{3rn+1} = H_{3rn+r} = H_{3rn+r+1} = \alpha$, which fails at $r = 4$
  ($H_0 = 1 \neq -1 = H_4$) and $r = 7$ ($H_0 = 1 \neq -1 = H_7$).
- **Equation 3 (`main.tex:322`):** Asserts
  $H_{3rn+2r-1} + H_{3rn+2r+2} = \beta ((2r)(n + 1))^{r-2}$ with $|\beta| = 1$. For every
  $r \in \{4, 5, 7\}$ and every $n \ge 0$, the two summands have equal magnitude
  $((2r)(n + 1))^{r-2}$ and opposite signs, so their sum is $0 \neq \pm ((2r)(n + 1))^{r-2}$.
  (Even with the sign typos of Theorems 4, 5, and 6, the sum would have been
  $\pm 2 ((2r)(n + 1))^{r-2}$, differing by a factor of $2$.)
- **Formal disproofs:** `Papers.arxiv_2502_21050.not_conjecture7SignRelaxed_four`,
  `Papers.arxiv_2502_21050.not_conjecture7SignRelaxed_five`,
  `Papers.arxiv_2502_21050.not_conjecture7SignRelaxed_seven`.
- **Repaired identities for $r = 4, 5, 7$:**
  `Papers.arxiv_2502_21050.conjecture7_repaired_four`,
  `Papers.arxiv_2502_21050.conjecture7_repaired_five`, and
  `Papers.arxiv_2502_21050.conjecture7_repaired_seven`.

---

### 4. Intermediate Proof Display Typos in Section 3 (`main.tex:419, 452-466`)

1. **Section 3.1 (`main.tex:419`):** The initial value $H_2(F_1^{(n+1)})$ is printed as
   $((n + 2)/(n + 1))^2$ without a minus sign; the true value is $-((n + 2)/(n + 1))^2$, which
   is required to match Equation `(e-3G3n)` (`main.tex:415`) and Theorem 1 (`main.tex:189`).
   Proved with the correct minus sign in `Papers.arxiv_2502_21050.sec3_F3_initial_values`.
2. **Section 3.2 (`main.tex:452-466`):** In the displayed proof of Theorem 4, line 452 omits outer
   parentheses around the numerator polynomial of $F_1^{(p)}$, line 463 contains an extraneous
   factor $H_{k-1}(F_1^p)$, line 466 prints $H_{k-12}(F_9^p)$ in place of $H_{k-11}(F_9^p)$, and
   the final step $F_{10}^{(p)} \to F_{11}^{(p)} = F_1^{(p+1)}$ is omitted from the display.
   The resulting recursion $H_{k-1}(F_1^{(p)}) = H_{k-13}(F_1^{(p+1)})$ (`main.tex:469`) and all
   thirteen initial values (`main.tex:476-482`) are valid and proved in
   `Papers/arxiv-2502.21050/Theorem4.lean`.
