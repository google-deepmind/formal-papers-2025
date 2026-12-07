# $q$-Congruences for Z.-W. Sun's Generalized Polynomials $w_k^{(\alpha)}(x)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Lin-Yue Li** and **Rong-Hua Wang**, *"$q$-Congruences for Z.-W. Sun's generalized polynomials $w_k^{(\alpha)}(x)$"* (`arXiv:2507.04653v1`, submitted 2025-07-07).

All theorems, lemmas, and corollaries proved in the paper — together with the classical background identities recalled in Section 1 and the general $2\beta$-fold product congruence of Theorem 1.7 — are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Two typographical discrepancies in intermediate formulas (a minus sign in Lemma 2.2 and a missing factor of $2$ in Section 4's reduced congruence) are recorded with compiling counterexamples and repaired proofs in `## Formalization Notes`.

## Scope

- **Proved under standard Lean axioms**: All classical Section 1 identities and divisibility properties (`sunNumber`, `Nat.narayanaNumber`, `littleSchroederPoly`, `sunPoly`, `genSunPoly`), Sagan's $q$-Lucas theorem (Lemma 2.3), Lemma 3.1, amended Lemma 2.2, Lemma 2.4, Theorem 2.1, Theorem 1.3, Theorem 1.4, Theorem 1.5, repaired Section 4 cyclotomic congruence, Theorem 1.6, Theorem 1.7 (for all $\beta \ge 1$), Theorem 1.8, and the resulting confirmations of Z.-W. Sun's Conjecture 5.2 (Equation (1.1) for all $n \ge 1$; Equations (1.2)–(1.3) for odd $n \ge 1$) and Conjecture 5.4(i)–(ii) (Equations (1.4)–(1.5)).
- **Background conjectures not proved in the paper**: As stated in Section 1 of the paper, the even-$n$ cases of Equations (1.2)–(1.3) in Conjecture 1.1 (Sun Conjecture 5.2) are not proved by the paper's $q$-congruences, and Equation (1.6) of Conjecture 1.2 (Sun Conjecture 5.4(iii), attributed in the paper to Jia and Huang) is outside the paper's scope.

## Module Map

| Module | Paper Sections & Content |
|:--- |:--- |
| `Papers.arxiv_2507_04653.Defs` | Abstract & Section 1 (classical background): Sun numbers $w(n, k)$ (`sunNumber`), Catalan diagonal specialization, mutual binomial transforms with `Nat.narayanaNumber`, oddness of $\sum_{k=0}^{2b} w(n, k+1)$ (`odd_sum_sunNumber_of_pos`, `odd_sum_ringChoose_sunNumber`), little Schröder polynomials $s_n(x)$, Sun polynomials $w_n(x)$, generalized Sun polynomials $w_k^{(\alpha)}(x)$, functional equation $w_n(-1-x) = (-1)^{n-1} w_n(x)$, divisibility $(2x+1) \mid w_{2j}(x)$, and Sun's alternating square-sum identity. |
| `Papers.arxiv_2507_04653.QLucas` | Section 1 ($q$-analogues), Section 2 (Lemma 2.3), Section 3 (Lemma 3.1): asymmetric signed Laurent $q$-integers $[n]_q$ (`laurentQInt`) and $q$-binomials (`laurentQBinom`) in $\mathbb{Z}[T, T^{-1}]$, ring homomorphisms $q \mapsto q^2$ (`laurentSubSq`, `polyLaurSubSq`) and $q \mapsto 1$ (`polyLaurEvalOne`), cyclotomic divisibility, Lemma 3.1, cancellation of $2$, coprime product divisibility, and Sagan's $q$-Lucas theorem (`laurentQBinom_lucas`). |
| `Papers.arxiv_2507_04653.QSunPoly` | Section 1 (`eq:q-w(n,k)`), Section 2 (Lemma 2.2, Lemma 2.4), Section 4 (`(4.1)`–`(4.2)`): $q$-analogue $w_k^{(\alpha)}(x; q)$ (`qGenSunPoly`) and its $q = 1$ specialization, upper-negation reflections, amended Lemma 2.2 (`qGenSunPoly_eq_neg_upper_sum`, `toLaurent_qGenSunPoly_eq_finsum`) and counterexamples to the printed minus sign (`qGenSunPoly_printed_minus_counterexample`, `toLaurent_qGenSunPoly_printed_minus_finsum_counterexample`), auxiliary polynomial $B_{a,b,d}^{(\alpha)}(x; q)$ (`qBPoly`), Lemma 2.4 (`qGenSunPoly_mod_cyclotomic`, `qGenSunPoly_reflect_mod_cyclotomic`), and its $q \mapsto q^2$ and shifted variants. |
| `Papers.arxiv_2507_04653.SingleCongruences` | Section 1 (Theorems 1.3–1.5, Conjecture 1.1 corollaries), Section 2 (Theorem 2.1), Section 3 (proof of Theorem 1.4): `qCongruence_single_mod_cyclotomic`, `qCongruence_single_mod_qInt`, `qCongruence_alt_single_mod_cyclotomic_odd`, `qCongruence_alt_single_mod_cyclotomic_even`, `qCongruence_alt_single_mod_cyclotomic_prod`, `genSunPoly_single_sum_dvd`/`_int`, `genSunPoly_alt_single_sum_dvd`/`_int`, and Sun Conjecture 5.2 corollaries. |
| `Papers.arxiv_2507_04653.ProductCongruences` | Section 1 (Theorems 1.6–1.8, Conjecture 1.2(i)–(ii) corollaries), Section 4 (proof of Theorem 1.6): repaired `(4.3)` (`qCongruence_pair_range_sub_one_mod_cyclotomic`) and counterexample to the printed `[k+1]` typo (`eq4_3_printed_counterexample`), `qCongruence_pair_mod_qInt`, `qCongruence_prod_mod_cyclotomic`, `qCongruence_prod_mod_qInt`, `lcm_dvd_two_mul_sum_prod_genSunPoly`, `two_div_lcm_mul_sum_prod_genSunPoly_mem_intPoly`, and `sun_conj_5_4_i`/`_dvd`, `sun_conj_5_4_ii`/`_dvd`. |
| `Papers.arxiv_2507_04653` | Umbrella module exporting all five leaf modules. |

## Main Results Index

| Paper Reference | Lean Declaration(s) (`Papers.arxiv_2507_04653.*`) |
|:--- |:--- |
| Section 1, $w(n, k)$ & Catalan diagonal | `sunNumber`, `mul_sunNumber`, `cast_sunNumber_rat`, `sunNumber_diag_eq_catalan` |
| Section 1, Narayana transforms & parity | `sunNumber_eq_sum_narayanaNumber`, `narayanaNumber_eq_sum_sunNumber`, `odd_sum_sunNumber_of_pos`, `odd_sum_ringChoose_sunNumber` |
| Section 1, $w_n(x) = s_n(x)$, symmetry, $(2x+1) \mid w_{2j}(x)$ | `sunPoly_eq_littleSchroederPoly`, `sunPoly_comp_neg_one_sub`, `sum_alternating_choose_mul_sunNumber`, `two_mul_X_add_one_dvd_sunPoly_two_mul`, `two_mul_X_add_one_mul_sum_sunPoly_sq` |
| Theorem 1.3 | `qCongruence_single_mod_qInt` |
| Theorem 1.4 | `qCongruence_alt_single_mod_cyclotomic_prod` |
| Theorem 1.5 | `genSunPoly_single_sum_dvd`, `genSunPoly_single_sum_int`, `genSunPoly_alt_single_sum_dvd`, `genSunPoly_alt_single_sum_int` |
| Conjecture 1.1 / Sun Conj. 5.2 corollaries | `sun_conj_5_2_eq1`, `sun_conj_5_2_eq2_of_odd`, `sun_conj_5_2_eq3_of_odd` (and `_dvd` forms) |
| Theorem 1.6 | `qCongruence_pair_mod_qInt` |
| Theorem 1.7 | `qCongruence_prod_mod_cyclotomic`, `qCongruence_prod_mod_qInt` |
| Theorem 1.8 | `lcm_dvd_two_mul_sum_prod_genSunPoly`, `two_div_lcm_mul_sum_prod_genSunPoly_mem_intPoly` |
| Conjecture 1.2(i)–(ii) / Sun Conj. 5.4(i)–(ii) | `sun_conj_5_4_i_dvd`, `sun_conj_5_4_i`, `sun_conj_5_4_ii_dvd`, `sun_conj_5_4_ii` |
| Theorem 2.1 | `qCongruence_single_mod_cyclotomic` |
| Lemma 2.2 (`\label{eq:q-w(n,k)another form}`, repaired) | `qGenSunPoly_eq_neg_upper_sum`, `toLaurent_qGenSunPoly_eq_finsum`, `qGenSunPoly_printed_minus_counterexample`, `toLaurent_qGenSunPoly_printed_minus_finsum_counterexample` |
| Lemma 2.3 (`\label{lem:Lucas}`, Sagan's $q$-Lucas) | `laurentQBinom_lucas` |
| Lemma 2.4 | `qBPoly`, `qGenSunPoly_mod_cyclotomic`, `qGenSunPoly_reflect_mod_cyclotomic` |
| Lemma 3.1 | `laurentCyclotomic_dvd_subSq_of_odd`, `laurentSubSq_laurentCyclotomic_of_even` |
| Section 4, `(4.1)`–`(4.3)` (repaired) | `qGenSunPoly_add_one_mod_cyclotomic`, `qGenSunPoly_reflect_sub_two_mod_cyclotomic`, `qCongruence_pair_range_sub_one_mod_cyclotomic`, `eq4_3_printed_counterexample` |

## Formalization Notes

Source checked: `q-Congruences_of_Z.-W._Sun_s_generalized_polynomial_w___alpha___k_x_.tex` (`arXiv:2507.04653v1`, submitted 2025-07-07).

Both items below are localized typographical discrepancies in intermediate equations whose surrounding proofs already use the corrected expressions; none of the main theorems of the paper are affected.

### 1. Sign inside the $\alpha$-th power in Lemma 2.2

- **Source location**: `arXiv:2507.04653v1`, Section 2, Lemma 2.2, lines 306–311.
- **Note**: The lemma states
  $$w_k^{(\alpha)}(x; q) = \sum_{-\infty < j < \infty} (-1)^{\alpha j} q^{\alpha j^2} \left(q^{k+1}\begin{bmatrix} k-1 \\ j-1 \end{bmatrix}\begin{bmatrix} -k-1 \\ j \end{bmatrix} - \begin{bmatrix} k \\ j \end{bmatrix}\begin{bmatrix} -k-2 \\ j-1 \end{bmatrix}\right)^\alpha x^{j-1},$$
  with a minus sign between the two $q$-binomial products inside the parentheses. However, substituting the two upper-negation identities `\eqref{eq:k+j,j}` (which carries $(-1)^j$) and `\eqref{eq:k+j,j-1}` (which carries $(-1)^{j-1} = -(-1)^j$) into the difference defining $w_k^{(\alpha)}(x; q)$ in `\eqref{eq:q-w(n,k)}` turns the relative sign between the two terms into a plus sign. Indeed, the proof of Lemma 2.4 immediately below (line 364) defines $A_{a,b,s,t,d}(q)$ with `+`.
- **Counterexample**: Taking $\alpha = 1$ and $k = 1$ (both in $\mathbb{Z}^+$), the definition `\eqref{eq:q-w(n,k)}` gives $w_1^{(1)}(x; q) = q^2$ (`qGenSunPoly_one_one`), whereas the printed formula with `-` vanishes outside $j = 1$ and evaluates to $q^2 + 2q \ne q^2$ (at $q = 1$, $3 \ne 1$). Proved in Lean in both finite-sum and two-sided infinite-sum (`-\infty < j < \infty`) forms as `Papers.arxiv_2507_04653.qGenSunPoly_printed_minus_counterexample` and `Papers.arxiv_2507_04653.toLaurent_qGenSunPoly_printed_minus_finsum_counterexample` in `Papers/arxiv_2507_04653/QSunPoly.lean`.
- **Formalized statement**: Replacing `-` by `+` inside the $\alpha$-th power yields the exact identity in both finite-sum and two-sided infinite-sum forms, proved in `Papers.arxiv_2507_04653.qGenSunPoly_eq_neg_upper_sum` and `Papers.arxiv_2507_04653.toLaurent_qGenSunPoly_eq_finsum`.

### 2. Factor $[k + 1]$ in place of $[2(k + 1)]$ in Section 4

- **Source location**: `arXiv:2507.04653v1`, Section 4, proof of Theorem 1.6, lines 544–549.
- **Note**: The displayed reduction states that it suffices to prove
  $$\sum_{k=0}^{n-2} [k(k+2)]^r [k+1] q^{(n-2-k)(2\alpha m + 1)} \bigl(w_k^{(\alpha)}(x; q) w_{k+1}^{(\alpha)}(x; q)\bigr)^m \equiv 0 \pmod{\Phi_d(q)},$$
  omitting the factor of $2$ inside $[2(k+1)]$. Both the statement of Theorem 1.6 (line 257) and the subsequent lines of the Section 4 proof (lines 554–583) use $[2(k+1)]$.
- **Counterexample**: Taking $\alpha = m = r = 1$ and $n = d = 4$ (satisfying $\alpha, m, n, r \in \mathbb{Z}^+$, $d \mid n$, $d > 1$), the printed sum over $k \in \{0, 1, 2\}$ with $[k+1]$ is not divisible by $\Phi_4(q) = q^2 + 1$: evaluating the constant term ($x = 0$) at $q = 2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ annihilates $\Phi_4(q)$ while sending the printed sum to $1 \ne 0$ in $\mathbb{Z}/5\mathbb{Z}$. Proved in Lean as `Papers.arxiv_2507_04653.eq4_3_printed_counterexample` in `Papers/arxiv_2507_04653/ProductCongruences.lean`.
- **Formalized statement**: Replacing $[k + 1]$ by $[2(k + 1)]$ yields the intended cyclotomic congruence for every $\alpha, m, n, r \ge 1$ and $d \mid n$ with $d > 1$, proved in `Papers.arxiv_2507_04653.qCongruence_pair_range_sub_one_mod_cyclotomic`, from which Theorem 1.6 (`qCongruence_pair_mod_qInt`) follows directly.

## Source & Attribution

- **Title**: *$q$-Congruences for Z.-W. Sun's generalized polynomials $w^{(\alpha)}_k(x)$*
- **Author(s)**: Lin-Yue Li, Rong-Hua Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.04653 (`arXiv:2507.04653v1`); arXiv math.NT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
