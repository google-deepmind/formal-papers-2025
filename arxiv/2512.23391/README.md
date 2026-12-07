# Two-Color Partitions with Evens in One Color (`arXiv:2512.23391`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two-color partitions with evens in one color*
- **Author(s)**: George E. Andrews, Mohamed El Bachraoui
- **Copyright**: Copyright © 2025 George E. Andrews, Mohamed El Bachraoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23391 (`arXiv:2512.23391v1`); DOI: https://doi.org/10.1142/S1793042126500995; Published (math.NT, DOI 10.1142/S1793042126500995)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes in Lean 4 the complete mathematical contents of George E. Andrews and
Mohamed El Bachraoui, *Two-color partitions with evens in one color* (`arXiv:2512.23391v1`,
`GEA-MEL_2-color_even1colr.tex`, DOI `10.1142/S1793042126500995`), proven under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

Every compiled definition, bijection, $q$-series derivation, theorem, corollary, and Section 5
extremal-part identity is formalized faithfully on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Nat.Partition`, `Nat.Partition.overpartitionCount`,
`Nat.Partition.oddOverpartitionCount`, `PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`,
`PowerSeries.jacobi_triple_product`, and `QAnalogue.qPochhammer`). Where the compiled text
contains sign, boundary (`n = 0`), or denominator typos (Theorems 1–2, Corollaries 1–2, Theorem 6,
one intermediate display in Section 4, and Section 5 item 2 equations (5.2), (5.4), (5.5), and
(5.6)), we prove both explicit standard-Lean-axioms disproofs of the literal statements and
repaired theorems covering all `n : ℕ`. See [Formalization Notes](#formalization-notes) for the
itemized list of discrepancies and repairs.

Open Problems 1 and 2 (`GEA-MEL_2-color_even1colr.tex:432-434, 488-490`) ask for alternative
bijective proofs (of Corollaries 1–2 and Theorems 3–4) and analytic proofs (of Eqs. (5.3) and
(5.6)), respectively; all underlying partition and $q$-series equalities themselves are proved in
full in the formalization.

## Module Map

Module directory: [`Papers/arxiv_2512_23391/`](Papers/arxiv_2512_23391/)

| Module | Source Sections | Key Formalized Contents |
| --- | --- | --- |
| [`TwoColorPartitions.lean`](Papers/arxiv_2512_23391/TwoColorPartitions.lean) | §1 (setup) | `PartColor` (`red < blue`), `ColoredPart` (`\lambda_b > \lambda_r`), `TwoColorPartition`, `twoColorPartitionEquiv` |
| [`PartitionFamilies.lean`](Papers/arxiv_2512_23391/PartitionFamilies.lean) | §1 (Definitions 1–2, mex), §2 (Definitions 3–4) | `FSet`, `F`, `F_eq_overpartitionCount`, `F0`–`F3`, `mexBlue`, `pBlue`, `pBarBlue`, `HSet`, `H`, `H_eq_oddOverpartitionCount`, `H0`–`H3` |
| [`SmallValues.lean`](Papers/arxiv_2512_23391/SmallValues.lean) | §1 (`n = 4` examples), §2 (`n = 4` examples) | Exact evaluations (`F` `0`–`6`, `F0`–`F3`, `pBlue`, `pBarBlue`, `H` `0`–`6`, `H0`–`H3`) and joint non-vacuity witnesses |
| [`OverpartitionIdentities.lean`](Papers/arxiv_2512_23391/OverpartitionIdentities.lean) | §1 ((1.1)–(1.3)), §2 (Theorem 5, (2.5)–(2.6), Theorem 6) | Generating series `fSeries`, `hSeries`, Theorem 5 (`F0_eq_overpartitionCount_add_half`, `F1_eq_overpartitionCount_sub_half`), repaired Theorem 6 (`H0`–`H3`) and literal disproofs `literal_thm_H_wt_*` |
| [`ModSixteenIdentities.lean`](Papers/arxiv_2512_23391/ModSixteenIdentities.lean) | §1 (Theorems 1–2), §3 | Section 3 JTP identities ((3.1)–(3.4)), repaired Theorems 1 & 2 (`f0Series_mul_tprod_eq`, `f1Series_mul_tprod_eq`), literal disproofs `literal_thm_mainF0_false`, `literal_thm_mainF1_false` |
| [`ModSixteenCorollaries.lean`](Papers/arxiv_2512_23391/ModSixteenCorollaries.lean) | §1 (Corollaries 1–2) | Combinatorial bridge, disproofs `literal_corF0_false` (`24 ≠ 22`) and `literal_corF1_false` (`4 ≠ 2`), impossibility `no_pure_twoColor_congruence_for_F0`, repaired overlined `F0_eq_repairedCor1Count` and `F1_eq_repairedCor2Count` |
| [`MexIdentities.lean`](Papers/arxiv_2512_23391/MexIdentities.lean) | §1 (Theorems 3–4), §4 | Section 4 $q$-series derivations, sign-typo disproof `literal_sec4_f3_sign_typo_false`, blue-mex generating series `pBlueSeries`, `pBarBlueSeries`, Theorems 3 & 4 (`F2_eq_pBlue`, `F3_eq_pBarBlue`) |
| [`ExtremalPartF.lean`](Papers/arxiv_2512_23391/ExtremalPartF.lean) | §5 item 2 ((5.1)–(5.3)) | `qPochInf`, `FMaxSet`, `FMinSet`, `F_eq_sum_maxPart`, `F_eq_sum_minPart`, `fSeries_eq_gpt_sum`, repaired `fSeries_eq_one_add_spt_sum`, `f_genF2_identities`, disproof `literal_F_spt_false` |
| [`ExtremalPartH.lean`](Papers/arxiv_2512_23391/ExtremalPartH.lean) | §5 item 2 ((5.4)–(5.6)) | `HMaxSet`, `HMinSet`, `H_eq_sum_maxPart`, `H_eq_sum_minPart`, repaired `hSeries_eq_gpt_sum`, `hSeries_eq_spt_sum`, `h_genH2_identities`, disproofs `literal_H_gpt_false`, `literal_H_spt_false`, `literal_gen_H2_false` |

## Formalization Notes

All items below correspond to compiled statements or derivations in
`GEA-MEL_2-color_even1colr.tex` (`arXiv:2512.23391v1`,
DOI `10.1142/S1793042126500995`). In every case, the formalization in `Papers/arxiv_2512_23391/`
proves both a standard-Lean-axioms disproof of the literal compiled statement and a repaired
counterpart valid for all `n : ℕ`.

### 1. Theorem 1 (`GEA-MEL_2-color_even1colr.tex:121-126`) and Eq. (3.4) (`line 366`)

- **Compiled claim**:
  $$\sum_{n \ge 0} F_0(n) q^n = \frac{(q^{16}, q^6, q^{10}; q^{16})_\infty}{(q; q^2)_\infty (q^2; q^2)_\infty^2}.$$
- **Discrepancy**: Evaluating the Jacobi triple product (4.1) at $q \mapsto q^{16}$,
  $x = q^{-6}$ produces $\sum_{m \in \mathbb{Z}} q^{8m^2 + 2m} = (q^{16}, -q^6, -q^{10}; q^{16})_\infty$,
  not $(q^{16}, q^6, q^{10}; q^{16})_\infty$. In cleared-denominator form, the true coefficient of
  $q^6$ is $+1$, whereas the literal numerator has $-1$ (corresponding to $F_0(6) = 24$ vs. $22$).
- **Formalized disproofs**: `Papers.arxiv_2512_23391.literal_thm_mainF0_false`,
  `Papers.arxiv_2512_23391.literal_thm_mainF0_field_false` (`ModSixteenIdentities.lean`).
- **Repaired theorems**: `Papers.arxiv_2512_23391.f0Series_mul_tprod_eq`,
  `Papers.arxiv_2512_23391.f0Series_eq_tprod_ringInverse`,
  `Papers.arxiv_2512_23391.f0Series_eq_tprod_inv` (`ModSixteenIdentities.lean`).

### 2. Corollary 1 (`GEA-MEL_2-color_even1colr.tex:128-132`)

- **Compiled claim**: For all $n \ge 0$, $F_0(n)$ equals the number of two-color partitions of $n$
  wherein odd parts and parts $\equiv 6, 10, 16 \pmod{16}$ appear only in blue.
- **Discrepancy**: Inherited from the sign omission in Theorem 1. At $n = 6$, $F_0(6) = 24$, while
  the literal two-color count is $22$. Moreover, no pure two-color congruence restriction on even
  parts (keeping odd parts blue) yields $24$ at $n = 6$ (any such family has cardinality $\le 23$).
- **Formalized disproofs & impossibility**: `Papers.arxiv_2512_23391.cor1LiteralCount_six`,
  `Papers.arxiv_2512_23391.literal_corF0_false`,
  `Papers.arxiv_2512_23391.not_forall_F0_eq_cor1LiteralCount`,
  `Papers.arxiv_2512_23391.no_pure_twoColor_congruence_for_F0_card_le`,
  `Papers.arxiv_2512_23391.no_pure_twoColor_congruence_for_F0` (`ModSixteenCorollaries.lean`).
- **Repaired theorem**: `Papers.arxiv_2512_23391.F0_eq_repairedCor1Count`
  (`ModSixteenCorollaries.lean`), where odd parts and multiples of $16$ appear only in blue and the
  first occurrence of a blue part $\equiv 6, 10 \pmod{16}$ may optionally be overlined.

### 3. Theorem 2 (`GEA-MEL_2-color_even1colr.tex:134-139`) and Section 3 (`lines 372-379`)

- **Compiled claim**:
  $$\sum_{n \ge 0} F_1(n) q^n = q \frac{(q^{16}, q^2, q^{14}; q^{16})_\infty}{(q; q^2)_\infty (q^2; q^2)_\infty^2}.$$
- **Discrepancy**: Evaluating Eq. (4.1) at $q \mapsto q^{16}$, $x = q^{-2}$ gives
  $\sum_{m \in \mathbb{Z}} q^{8m^2 + 6m} = (q^{16}, -q^2, -q^{14}; q^{16})_\infty$. In
  cleared-denominator form, the true coefficient of $q^3$ is $+1$, whereas the literal numerator has
  $-1$ (corresponding to $F_1(3) = 4$ vs. $2$). (In Section 3 proof lines 372 and 376, the heading
  also repeats Theorem 1 instead of Theorem 2 and prints $q^{2n^n+n}$ for $q^{2n^2+n}$.)
- **Formalized disproofs**: `Papers.arxiv_2512_23391.literal_thm_mainF1_false`,
  `Papers.arxiv_2512_23391.literal_thm_mainF1_field_false` (`ModSixteenIdentities.lean`).
- **Repaired theorems**: `Papers.arxiv_2512_23391.f1Series_mul_tprod_eq`,
  `Papers.arxiv_2512_23391.f1Series_eq_tprod_ringInverse`,
  `Papers.arxiv_2512_23391.f1Series_eq_tprod_inv` (`ModSixteenIdentities.lean`).

### 4. Corollary 2 (`GEA-MEL_2-color_even1colr.tex:141-145`)

- **Compiled claim**: For all $n \ge 0$, $F_1(n)$ equals the number of two-color partitions of
  $n - 1$ wherein odd parts and parts $\equiv 2, 14, 16 \pmod{16}$ appear only in blue.
- **Discrepancy**: Inherited from Theorem 2: at $n = 3$, $F_1(3) = 4$, whereas the literal count at
  $n - 1 = 2$ is $2$. For $n = 0$, $n - 1$ must count as $0$ since $F_1(0) = 0$.
- **Formalized disproofs**: `Papers.arxiv_2512_23391.cor2LiteralCount_three`,
  `Papers.arxiv_2512_23391.literal_corF1_false`,
  `Papers.arxiv_2512_23391.not_forall_F1_eq_cor2LiteralCount` (`ModSixteenCorollaries.lean`).
- **Repaired theorem**: `Papers.arxiv_2512_23391.F1_eq_repairedCor2Count`
  (`ModSixteenCorollaries.lean`), giving $0$ at $n = 0$ and, for $n \ge 1$, partitions of $n - 1$
  with odd parts and multiples of $16$ blue-only and optional overlining of the first occurrence of
  blue parts $\equiv 2, 14 \pmod{16}$.

### 5. Theorem 6 (`GEA-MEL_2-color_even1colr.tex:290-308`)

- **Compiled claims (a)–(d)**: Give $\overline{p}_o(n)/2 \pm \{1, (-1)^n, (1)^n\}$ whenever $n$
  is a square, stated for all $n \ge 0$.
- **Discrepancy**:
  1. The constant term of $\varphi(\pm q) = 1 + 2 \sum_{k \ge 1} (\pm 1)^k q^{k^2}$ is $1$, not $2$.
     Hence at $n = 0$ ($\overline{p}_o(0) = 1$), $H_0(0) = 1 \ne 3/2$, $H_1(0) = 0 \ne -1/2$,
     $H_2(0) = 1 \ne 3/2$, and $H_3(0) = 0 \ne -1/2$.
  2. In part (d) (`line 303`), `-(1)^n` omits the negative sign inside `(-1)^n`, failing even for
     $n > 0$ at $n = 1$ ($H_3(1) = 2 \ne \overline{p}_o(1)/2 - 1^1 = 0$).
- **Formalized disproofs**: `Papers.arxiv_2512_23391.literal_thm_H_wt_a_false`,
  `literal_thm_H_wt_b_false`, `literal_thm_H_wt_c_false`, `literal_thm_H_wt_d_false`, and
  `literal_thm_H_wt_d_sign_typo_false` (`OverpartitionIdentities.lean`).
- **Repaired theorems**: `Papers.arxiv_2512_23391.H0_eq_oddOverpartitionCount_add_half` through
  `H3_eq_oddOverpartitionCount_sub_half` (all $n \ge 0$), `H0_eq_of_pos` through `H3_eq_of_pos`
  ($n > 0$), and integer versions `two_mul_H0_eq`–`two_mul_H3_eq_int`
  (`OverpartitionIdentities.lean`).

### 6. Section 4 Proof of Theorem 4 (`GEA-MEL_2-color_even1colr.tex:418-419`)

- **Compiled display**: Writes $\sum_{n \ge 1} (-1)^n q^{2n^2} = \sum_{n \ge 0} (-1)^{n+1}
  q^{2(n+1)^2}$ after subtracting Eq. (4.2) from Eq. (4.3) and dividing by $2$.
- **Discrepancy**: Since $\frac{1}{2}\bigl(1 - (1 + 2\sum_{n \ge 1} (-1)^n q^{2n^2})\bigr) =
  -\sum_{n \ge 1} (-1)^n q^{2n^2} = \sum_{n \ge 0} (-1)^n q^{2(n+1)^2}$, the intermediate lines
  418–419 have opposite signs (at $q^2$, $+1$ vs. $-1$); line 420 recovers the true sign.
- **Formalized disproof**: `Papers.arxiv_2512_23391.literal_sec4_f3_sign_typo_false`
  (`MexIdentities.lean`).
- **Repaired theorems**: `Papers.arxiv_2512_23391.f3Series_mul_tprod_eq_tsum_negOnePow` and
  `Papers.arxiv_2512_23391.f3Series_mul_tprod_eq_tsum_paired` (`MexIdentities.lean`).

### 7. Section 5 item 2, Eq. (5.2) (`GEA-MEL_2-color_even1colr.tex:450-455`)

- **Compiled display**: Equates $\sum_{n \ge 0} F(n) q^n$ to the sum of the three smallest-part
  series without a leading $1 +$ for the empty partition.
- **Discrepancy**: At $q^0$, $\sum_{n \ge 0} F(n) q^n$ has constant term $F(0) = 1$, while every
  smallest-part sum vanishes at $q^0$. (The subsequent display (5.3) at line 459 correctly
  includes the leading $1 +$.)
- **Formalized disproof**: `Papers.arxiv_2512_23391.literal_F_spt_false` (`ExtremalPartF.lean`).
- **Repaired theorems**: `Papers.arxiv_2512_23391.fSeries_eq_one_add_spt_sum` and
  `Papers.arxiv_2512_23391.fSeries_eq_one_add_spt_sum_inv` (`ExtremalPartF.lean`).

### 8. Section 5 item 2, Eqs. (5.4) and (5.5) (`GEA-MEL_2-color_even1colr.tex:468-478`)

- **Compiled displays**: Start the left-hand sums at $n \ge 1$ while including $1 +$ on the right-hand
  sides.
- **Discrepancy**: At $q^0$, $\sum_{n \ge 1} H(n) q^n$ has coefficient $0$, whereas both right-hand
  sides have coefficient $1$; the left-hand sum must start at $n \ge 0$ (using $H(0) = 1$).
- **Formalized disproofs**: `Papers.arxiv_2512_23391.literal_H_gpt_false`,
  `Papers.arxiv_2512_23391.literal_H_spt_false` (`ExtremalPartH.lean`).
- **Repaired theorems**: `Papers.arxiv_2512_23391.hSeries_eq_gpt_sum`,
  `Papers.arxiv_2512_23391.hSeries_eq_spt_sum` (`ExtremalPartH.lean`).

### 9. Section 5 item 2, Eq. (5.6) (`GEA-MEL_2-color_even1colr.tex:480-486`)

- **Compiled middle expression (`line 483`)**: Writes
  $$\sum_{n \ge 0} q^{2n+1} (-q^{2n+1}, -q^{2n+2}, -q^{2n+3}; q^2)_\infty
    \left(1 + \frac{1}{1 + q^{2n+1}} + \frac{q}{(1 + q^{2n+1})(1 + q^{2n+1})}\right).$$
- **Discrepancy**: In combining the three sums of Eq. (5.5) and factoring out
  $(-q^{2n+1}, -q^{2n+2}, -q^{2n+3}; q^2)_\infty$, the even-smallest-part term requires absorbing
  $(1 + q^{2n+2})^{-1}$, so the final fraction must be
  $\frac{q}{(1 + q^{2n+1})(1 + q^{2n+2})}$. At $q^3$, the true series has coefficient $H(3) = 4$,
  whereas the literal middle expression has coefficient $3$.
- **Formalized disproofs**: `Papers.arxiv_2512_23391.literal_gen_H2_false` and
  `Papers.arxiv_2512_23391.literal_gen_H2_field_false` (`ExtremalPartH.lean`).
- **Repaired theorems**: `Papers.arxiv_2512_23391.h_spt_combined_eq_hSeries_sub_one`,
  `Papers.arxiv_2512_23391.h_genH2_identities`, and field counterparts
  `h_spt_combined_eq_hSeries_sub_one_inv`, `h_genH2_identities_inv` (`ExtremalPartH.lean`).
