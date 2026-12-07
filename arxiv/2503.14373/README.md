# Size-Minimal Combinatorial Designs of Staircase Type (`arXiv:2503.14373`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> Barbora Batíková, Tomáš J. Kepka, and Petr C. Němec,
> *Size-minimal combinatorial designs of staircase type*,
> `arXiv:2503.14373v1` (`math.CO`, 2025), *Mathematica Slovaca* 76 (2026), 291–301.

## Overview

Given a positive integer $n$, a **combinatorial design of staircase type** on an $n$-element base
set $A$ arranges $A$ as a union of $t \ge 1$ row-strips of widths $r_1 > r_2 > \dots > r_t \ge 1$
and heights $s_1, \dots, s_t \ge 1$ satisfying $\sum_{i=1}^t r_i s_i = n$. Taking the $r_1$
non-empty columns together with the $\sum_{i=1}^t s_i$ rows yields a block system of size
$w = r_1 + s_1 + \dots + s_t$ in which every symbol lies in exactly $2$ blocks (one row block and
one column block).

This formalization verifies the full characterization of the minimum block count $\varphi(n)$:
every integer $n \ge 1$ lies in a unique square-centered interval $[k^2 - k + 1, k^2 + k]$ with
$k \ge 1$, and
$$\varphi(n) = \begin{cases} 2k & \text{if } k^2 - k + 1 \le n \le k^2, \\ 2k + 1 & \text{if } k^2 + 1 \le n \le k^2 + k, \end{cases}$$
together with all auxiliary results in Sections 1–8 on the divisor-sum invariants $\alpha(n)$,
$\beta(n)$, $\gamma(n)$, $\delta(n)$, and $\varepsilon(n)$, including a self-contained elementary
Chebyshev proof of Nagura's prime-interval bound $(n, 4n/3)$ for $n \ge 9$ (via $(x, 6x/5)$ for
$x \ge 25$).

## Module Structure

| Module | Paper Sections | Highlights |
| :--- | :--- | :--- |
| `Papers/arxiv_2503_14373/Defs.lean` | Section 1 | `A`, `B`, `alpha`, `beta`, `betaPos`, `gamma`, `delta`, `eps`, `I`, `J`, `IsStaircaseRep`, `phi`, `staircaseCells`, `staircaseBlock` |
| `Papers/arxiv_2503_14373/Preliminaries.lean` | Sections 2, 3 (part 1) | Propositions 2.1–2.3, Remark 2.4, Lemmas 3.1–3.2, Propositions 3.3–3.5 |
| `Papers/arxiv_2503_14373/FirstObservations.lean` | Section 3 (part 2) | Example 3.6 (111-row table), Lemmas 3.7–3.8, Observation 3.9 `(i)`–`(xv)`, Proposition 3.10 |
| `Papers/arxiv_2503_14373/SecondObservations.lean` | Section 4 | Proposition 4.1, Lemma 4.2 `(i)`–`(xviii)` |
| `Papers/arxiv_2503_14373/Consequences.lean` | Section 5 | Nagura's `(x, 6x/5)` and `(n, 4n/3)` prime bounds, Remark 5.3, Propositions 5.1, 5.2, 5.4 |
| `Papers/arxiv_2503_14373/Preparatory.lean` | Section 6 | Partition of `ℕ+` by `I k` and `J k`, Lemmas 6.1–6.2, Proposition 6.3, Example 6.4, Lemmas 6.5–6.6, Proposition 6.7, Example 6.8 |
| `Papers/arxiv_2503_14373/MainResults.lean` | Sections 7, 8 | Propositions 7.1 and 7.7, Examples 7.2–7.4, 7.6, 7.8–7.10, 7.12, Remarks 7.5 and 7.11, Theorem 8.1, Remark 8.2, Example 8.3 |
| `Papers/arxiv_2503_14373.lean` | Umbrella | Re-exports all seven modules |

## Main Theorem Correspondence

| Paper Item (`main.tex`) | Lean Declarations |
| :--- | :--- |
| Section 1 staircase design (`L39-57`) | `staircaseCells`, `staircaseBlock`, `card_staircaseCells`, `card_staircaseDesign_blocks`, `card_staircaseBlock_containing` |
| Proposition 2.1 (`L66-67`) | `alpha_eq_div_four_of_even`, `alpha_eq_sub_one_div_four_of_odd`, `real_alpha_eq_div_four_of_even`, `real_alpha_eq_sub_one_div_four_of_odd` |
| Proposition 2.2 (`L71`) | `beta_eq_zero`, `betaPos_eq`, `prop2_2_counterexample`, `prop2_2_literal_false` |
| Proposition 2.3 (`L75`) | `gamma_eq_add_one` |
| Remark 2.4 (`L79`) | `le_mul_of_mem_A`, `add_le_of_mem_BSet` |
| Lemma 3.1 (`L83-85`) | `real_add_div_ge_two_sqrt`, `real_add_div_eq_two_sqrt_iff` |
| Lemma 3.2 (`L89-92`) | `eq_or_eq_div_of_add_div_eq`, `add_div_lt_add_div_of_lt`, `div_sq_lt_of_sq_gt` |
| Proposition 3.3 (`L100-102`) | `delta_eq_eps_add_div`, `delta_eq_eps_sq_add_div`, `delta_lt_add_div_of_ne`, `prop3_3_parenthetical_counterexample`, `prop3_3_parenthetical_false` |
| Proposition 3.4 (`L106-108`) | `two_sqrt_le_delta`, `delta_eq_two_sqrt_iff`, `delta_sq` |
| Proposition 3.5 (`L112-114`) | `two_le_delta`, `delta_le_add_one`, `delta_eq_add_one_iff` |
| Example 3.6 (`L118-213`) | `example3_6_table_verified`, `delta_92_eq_27`, `example3_6_counterexample`, `example3_6_literal_false` |
| Lemma 3.7 (`L181-183`) | `delta_lt_div_four_iff_of_le_111`, `delta_eq_div_four_iff_of_le_111` |
| Lemma 3.8 (`L189-191`) | `le_64_and_delta_le_div_four_of_eps_ge_eight`, `delta_lt_div_four_of_eps_ge_eight` |
| Observation 3.9 (`L197-212`) | `obs3_9_i` through `obs3_9_xv` |
| Proposition 3.10 (`L215-219`, raw TeX counter 3.7) | `delta_lt_div_four_iff`, `delta_eq_div_four_iff` |
| Proposition 4.1 (`L240-245`) | `four_mul_delta_lt_add_twelve_iff`, `delta_lt_add_twelve_div_four_iff`, `delta_eq_add_twelve_div_four_iff`, `prop4_1_counterexample`, `prop4_1_literal_false` |
| Lemma 4.2 (`L251-271`) | `lemma4_2_i` through `lemma4_2_xviii`, `lemma4_2_xi_counterexample`, `lemma4_2_xi_literal_false` |
| Proposition 5.1 (`L279`) | `forall_lt_delta_lt_iff` |
| Proposition 5.2 (`L283`) | `forall_composite_lt_delta_lt_iff` |
| Remark 5.3 (`L288-292`) | `nagura_exists_prime_real`, `nagura_exists_prime_nat`, `nagura_sharp_24`, `exists_prime_gt_and_three_mul_lt_four_mul`, `rem5_3_exists_prime_lt_four_thirds` |
| Proposition 5.4 (`L294`) | `delta_sq_add_self`, `forall_gt_delta_lt_iff` |
| Lemma 6.1 (`L302`) | `min_delta_on_I` |
| Lemma 6.2 (`L306-309`) | `lemma6_2_i_iff_ii`, `lemma6_2_ii_iff_iii`, `lemma6_2_tfae` |
| Proposition 6.3 (`L316-318`) | `prop6_3_i`, `prop6_3_ii` |
| Example 6.4 (`L322`) | `example6_4` |
| Lemma 6.5 (`L324`) | `min_delta_on_J` |
| Lemma 6.6 (`L328-331`) | `lemma6_6_i_iff_ii`, `lemma6_6_ii_iff_iii`, `lemma6_6_tfae` |
| Proposition 6.7 (`L338-340`) | `prop6_7_i`, `prop6_7_ii`, `prop6_7_ii_real`, `prop6_7_i_counterexample`, `prop6_7_i_literal_false` |
| Example 6.8 (`L344`) | `example6_8`, `example6_8_k8_counterexample`, `example6_8_k8_literal_60_false` |
| Proposition 7.1 (`L348`) | `prop7_1` |
| Examples 7.2–7.6, Remark 7.5 (`L356-368`) | `example7_2`, `example7_3`, `example7_4_i`–`example7_4_iv`, `rem7_5_ge_two`, `rem7_5_one`, `example7_6_i`, `example7_6_ii` |
| Proposition 7.7 (`L370`) | `prop7_7` |
| Examples 7.8–7.12, Remark 7.11 (`L374-385`) | `example7_8`, `example7_9`, `example7_10_i`, `example7_10_ii`, `rem7_11_one`, `rem7_11_ge_two`, `example7_12` |
| Theorem 8.1 (`L389-392`) | `theorem8_1_i`, `theorem8_1_ii`, `theorem8_1_iii`, `exists_minimal_staircaseDesign` |
| Remark 8.2 (`L396`) | `rem8_2` |
| Example 8.3 (`L401-410`) | `example8_3_verified`, `phi_1_eq_2`, `phi_1111111_eq_2109`, `example8_3_counterexample`, `example8_3_literal_false` |

## Formalization Notes

Ten minor typographical or boundary slips in `main.tex` were
identified during formalization. Each item is documented below together with its compiled
counterexample/disproof theorem and its repaired statement.

### 1. Proposition 2.2 (`main.tex:62, 71`) — Boundary Pair `(0, n) ∈ A(n)`

Section 2 defines $A(n) = \{(r, s) \in \mathbb{N}_0 \times \mathbb{N}_0 \mid r + s = n\}$ with
$\mathbb{N}_0 = \{0, 1, 2, \dots\}$ (`main.tex:62`), so $(0, n) \in A(n)$ gives $0 \cdot n = 0$ and
therefore $\beta(n) = 0$ (`beta_eq_zero`). Proposition 2.2 states $\beta(n) = n - 1$ for $n \ge 2$,
which holds over positive summands $r, s \ge 1$. We refute the literal $\mathbb{N}_0$ statement at
$n = 2$ (`prop2_2_counterexample`, `prop2_2_literal_false`) and prove `betaPos_eq :
2 ≤ n → betaPos n = n - 1`.

### 2. Proposition 3.3(i) (`main.tex:101`) — Missing Exponent in Parenthetical Identity

Proposition 3.3(i) proves $\delta(n) = \varepsilon(n) + n / \varepsilon(n)$ (`delta_eq_eps_add_div`),
followed by the parenthetical rewrite `(= (\varepsilon(n) + n) / \varepsilon(n))` omitting the
square on the first $\varepsilon(n)$. We refute the literal parenthetical at $n = 6$
($\varepsilon(6) = 2$, $\delta(6) = 5 \ne (2 + 6) / 2 = 4$) via
`prop3_3_parenthetical_counterexample` and `prop3_3_parenthetical_false`, and prove the exact
identity `delta_eq_eps_sq_add_div`.

### 3. Example 3.6 (`main.tex:172`) — Table Value `δ(92)`

Row $n = 92$ of Example 3.6 prints $\varepsilon(92) = 4$ and $\delta(92) = 24$, whereas
$4 + 92 / 4 = 4 + 23 = 27$. We prove `delta_92_eq_27`, refute the unedited row via
`example3_6_counterexample` and `example3_6_literal_false`, and verify all remaining values in
`example3_6_table_verified`.

### 4. Proposition 4.1(i)(b) (`main.tex:243`) — Omission of `32` from Exception List

The proof of Proposition 4.1 explicitly computes $\delta(32) = 12 < 16 = 32 / 2$ and lists $32$
among the exceptions below $36$ (`main.tex:247, 249`), whereas $32$ was omitted when copying the
$12$-element list into the statement (`main.tex:243`). We refute the $12$-element list at $n = 32$
(`prop4_1_counterexample`, `prop4_1_literal_false`) and prove the complete $13$-element exception
characterization in `four_mul_delta_lt_add_twelve_iff` and `delta_lt_add_twelve_div_four_iff`.

### 5. Lemma 4.2(xi) (`main.tex:263`) — `\ne` Typo for `\le`

Lemma 4.2 quantifies over all $n \ge 1$, and clause (xi) prints
$\delta(n) \ne (n - 1) / 2 \iff (n \ge 20 \text{ and } n \ne p, 2p \text{ for prime } p \ge 11)$,
whereas the alternating $\le$ / $=$ pattern of clauses (i)–(xviii) and the proof establish the
intended inequality $\delta(n) \le (n - 1) / 2$. At $n = 1$, $\delta(1) = 2 \ne 0 = (1 - 1) / 2$
while $1 < 20$, refuting the literal $\ne$ biconditional (`lemma4_2_xi_counterexample`,
`lemma4_2_xi_literal_false`). We prove the intended $\le$ characterization for all $n \ge 1$ in
`lemma4_2_xi`.

### 6. Proposition 6.7(i) (`main.tex:339`) — Reversed Inequality `\le` for `\ge`

Proposition 6.7(i) prints $\delta(n) \le 2k + 1$ for $n \in J(k)$, whereas its proof (`main.tex:341`,
citing Lemma 6.6(ii)) and its downstream application in Proposition 7.7 (`main.tex:371`) both prove
and use the lower bound $\delta(n) \ge 2k + 1$ (dual to Proposition 6.3(i)). At $k = 2, n = 5 \in
J(2)$, $\delta(5) = 6 > 5 = 2 \cdot 2 + 1$ refutes $\le$ (`prop6_7_i_counterexample`,
`prop6_7_i_literal_false`). We prove `prop6_7_i : 2 * k + 1 ≤ delta n`.

### 7. Example 6.8 (`main.tex:344`) — Arithmetic Slip `60` for `66`

Evaluating $n = k^2 + k - l^2 - l$ at $k = 8, l = 2$ gives $64 + 8 - 4 - 2 = 66 = 6 \cdot 11 \in
J(8)$ with $\delta(66) = 17 = 2 \cdot 8 + 1$, whereas `main.tex:344` prints $60$ ($60 \notin J(8) =
[65, 72]$). We refute `{60, 70, 72}` via `example6_8_k8_counterexample` and
`example6_8_k8_literal_60_false`, and prove the corrected sets in `example6_8`.

### 8. Example 7.4(iii) (`main.tex:362`) — Display Slip `2 · 8 = 18`

For $n = 57 \in I(8)$, `main.tex:362` writes $w = 8 + 5 + 2 + 1 = 18 = 2 \cdot 8$; the actual sum
and product both equal $16$. Formalized in `example7_4_iii`.

### 9. Example 7.10(ii) (`main.tex:379`) — Display Slip `122 = 11^2 + 11`

For $n = 122 \in J(11)$, `main.tex:379` writes $122 = 11^2 + 11$ instead of $122 = 11^2 + 1$; the
displayed staircase $11 \cdot 8 + 10 + 9 + 8 + 7 = 122$ of weight $23 = 2 \cdot 11 + 1$ is accurate
and is verified alongside `122 ≠ 11 ^ 2 + 11` in `example7_10_ii`.

### 10. Example 8.3 (`main.tex:403, 409`) — Table Values `φ(1)` and `φ(1111111)`

In the $25$-entry table of Example 8.3:
- For $n = 1 \in I(1)$, Theorem 8.1(ii) gives $\varphi(1) = 2$ (`phi_1_eq_2`), whereas the table
  prints $1$ (a $1 \times 1$ design has $1$ row block and $1$ column block, giving $2$ blocks).
- For $n = 1111111$, since $1054^2 + 1 = 1110917 \le 1111111 \le 1111970 = 1054^2 + 1054$, we have
  $1111111 \in J(1054)$ and Theorem 8.1(iii) gives $\varphi(1111111) = 2109$
  (`phi_1111111_eq_2109`), whereas the table prints $2110$.

We refute the unedited table via `example8_3_counterexample` and `example8_3_literal_false`, and
verify all remaining $23$ entries in `example8_3_verified`.

### 11. TeX Environment Numbering Note (`Proposition 3.10` vs. Raw TeX Counter `3.7`)

In `main.tex:118-213`, `\begin{ex}` (Example 3.6) encloses Lemma 3.7, Lemma 3.8, and Observation
3.9 under a shared theorem counter before closing at `\end{ex}` (`main.tex:213`), so the compiled
PDF numbers the proposition at `main.tex:215-219` as Proposition 3.10 (`delta_lt_div_four_iff`,
`delta_eq_div_four_iff`).

## Source & Attribution

- **Source work:** Barbora Batíková, Tomáš J. Kepka, and Petr C. Němec,
  *"Size-minimal combinatorial designs of staircase type"*, `arXiv:2503.14373v1`
  (`https://arxiv.org/abs/2503.14373`), published in *Mathematica Slovaca* 76 (2026), 291–301.
- **Source license:** Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0-1.0`),
  `https://creativecommons.org/publicdomain/zero/1.0/` (full legal text:
  `https://creativecommons.org/publicdomain/zero/1.0/legalcode`). Provided without warranties of
  any kind.
- **Adaptation notice:** This Lean 4 formalization is an AI-generated mathematical adaptation of
  the source paper released under the Apache License, Version 2.0 (`Apache-2.0`). No endorsement
  by the original authors is implied.
