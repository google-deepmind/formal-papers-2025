# Formalization of `arXiv:2506.21936v1` (*Some more constructions of $n-$cycle permutation polynomials*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Varsha Jarali, Prasanna Poojary, and Vadiraja Bhatta G. R., *"Some more constructions of $n-$cycle permutation polynomials"* (`arXiv:2506.21936v1`, `archive_format.tex`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `archive_format.tex` of `arXiv:2506.21936v1` (Varsha Jarali, Prasanna Poojary, and Vadiraja Bhatta G. R., *"Some more constructions of $n-$cycle permutation polynomials"*, submitted 2025-06-27). Every item is witnessed by a compiling finite-field counterexample over `GaloisField` or `ZMod` and paired with its repaired Lean 4 formalization.

---

### 1. Theorem 2.1 (Section 2, Eqs. (2)–(3), lines 74–83): Dickson Matrix Determinant & Inverse

- **Source statement discrepancy**:
  1. Equation (2) (line 77) prints the column-$0$ cofactor expansion of the $m \times m$ Dickson matrix $D_L$ over $F_{q^m}$ as
     $$\det(D_L) = a_0 \bar{a}_0 + \sum_{i=0}^{m-1} a_{m-i}^{2^i} \bar{a}_i.$$
     Starting the sum at $i = 0$ double-counts the $a_0 \bar{a}_0$ term when indices are read modulo $m$ ($m - 0 \equiv 0 \pmod m$).
  2. Equations (2) and (3) (lines 77 and 81) print base $2$ ($a_{m-i}^{2^i}$ and $x^{2^i}$) instead of base $q$ ($a_{m-i}^{q^i}$ and $x^{q^i}$) for a general $q$-linearized polynomial over $F_{q^m}$.
- **Counterexamples**:
  - `Papers.arxiv_2506_21936.dicksonDet_erratum_doubleCount_gf9` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_9$ (`GaloisField 3 2`, $q = 3, m = 2$) with $a_0 = 1, a_1 = 0$, $\det(D_L) = 1$, whereas $a_0 \bar{a}_0 + \sum_{i=0}^{1} a_{(2 - i) \bmod 2}^{2^i} \bar{a}_i = 2 \neq 1$.
  - `Papers.arxiv_2506_21936.dicksonDet_erratum_baseTwo_gf9` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_9$ (`GaloisField 3 2`, $q = 3, m = 2$) with $a_0 = 0$ and $a_1 = \alpha \in \mathbb{F}_9^\times$ of order $8$, $\det(D_L) = -\alpha^4$, whereas using base $2$ gives $a_0 \bar{a}_0 + a_1^{2^1} \bar{a}_1 = -\alpha^3 \neq -\alpha^4$.
- **Amended formalization**: `Papers.arxiv_2506_21936.det_dicksonMatrix_eq_cofactor_sum` and `Papers.arxiv_2506_21936.wuLiu_inv_eq` in `Papers/arxiv_2506_21936/Preliminary.lean` sum over $i \in \{1, \dots, m - 1\}$ with base $q$.

---

### 2. Proposition 3.1, Example 3.1, and Theorem 3.1 (Section 3, Eqs. (4)–(26), lines 91–222): Linearized $n$-Cycle Criteria

- **Source statement discrepancies**:
  1. **Wrap-around index**: In Proposition 3.1 (Eqs. (5), (7), (9)) and Theorem 3.1 (Eqs. (14), (16), (17), (20), (21), (24)), when $i > k$ (respectively $i_{(2n-3)} > i_{(2n-1)}$), the wrap-around coefficient index is printed as $a_{m + 1 - i}^{2^i}$ with `1` in place of the target index $k$ (respectively $i_{(2n-1)}$). The modular difference $(k - i) \bmod m$ for $k < i < m$ is $m + k - i$.
  2. **Bound-variable summation in Theorem 3.1**: Equations (13) and (26) (lines 139 and 218) print
     $$\bar{a}_{i_{(2n-1)}} = \det(D_L) \sum_{i_{(2n-1)}=0}^{m-1} c_{i_{(2n-1)}},$$
     summing over the free index $i_{(2n-1)}$ instead of equating each $k$-th cofactor $\bar{a}_k$ to $\det(D_L)\, c^{(n-1)}_k$. In addition, the base cases $c^{(0)}_k = \delta_{k,0}$ and $c^{(1)}_k = a_k$ of the recursion for $L^{(r)}(x)$ are not stated explicitly.
  3. **Summed coefficients in Example 3.1**: Equation (11) (line 128) states that $L(x) = a_0 x + a_1 x^2$ ($a_i = 0$ for $2 \le i \le m - 1$, $m \ge 3$) is a triple-cycle permutation polynomial if and only if $\det(D_L) \neq 0$ and
     $$\bar{a}_k = \det(D_L)\bigl(a_0^2 + (a_0 a_1 + a_1 a_0^2) + a_1^3\bigr)$$
     for every $k \in \{0, \dots, m - 1\}$, summing the three coefficients instead of matching each $2^k$-coefficient separately ($a_0^2$ for $k = 0$, $a_0 a_1 + a_1 a_0^2$ for $k = 1$, $a_1^3$ for $k = 2$, and $0$ for $3 \le k \le m - 1$).
- **Counterexamples**:
  - `Papers.arxiv_2506_21936.wrapIndex_erratum_counterexample_gf8` (`Papers/arxiv_2506_21936/LinearizedCycles.lean`): over $\mathbb{F}_8$ (`GaloisField 2 3`), $L(x) = x^4$ ($a_0 = a_1 = 0, a_2 = 1$) is a $3$-cycle with $\det(D_L) \neq 0$ and $\bar{a}_0 = 0$, whereas using $m + 1 - i$ at $k = 0$ yields $\det(D_L) \neq 0$.
  - `Papers.arxiv_2506_21936.linearizedCycle_erratum_sum_gf8` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_8$ (`GaloisField 2 3`), $L(x) = x^2$ ($a_0 = 0, a_1 = 1$) is a $3$-cycle with $\det(D_L) \neq 0$ and $\bar{a}_0 = 0$, whereas $\det(D_L) \sum_{j=0}^{2} c^{(2)}_j = \det(D_L) \neq 0$.
  - `Papers.arxiv_2506_21936.twoTermLinearized_erratum_counterexample_gf8` (`Papers/arxiv_2506_21936/LinearizedCycles.lean`): over $\mathbb{F}_8$ (`GaloisField 2 3`), $L(x) = x^2$ ($a_0 = 0, a_1 = 1$) has $\bar{a}_0 = 0 \neq \det(D_L)(a_0^2 + (a_0 a_1 + a_1 a_0^2) + a_1^3)$.
- **Amended formalization**: `Papers.arxiv_2506_21936.iterLinearizedCoeff`, `Papers.arxiv_2506_21936.wuLiu_isCyclePermPoly_iff`, `Papers.arxiv_2506_21936.wuLiu_isCyclePermPoly_iff_split`, `Papers.arxiv_2506_21936.linearizedPoly_isCyclePermPoly_three_iff`, `Papers.arxiv_2506_21936.linearizedPoly_isCyclePermPoly_three_iff_split`, and `Papers.arxiv_2506_21936.twoTermLinearized_isCyclePermPoly_three_iff` in `Papers/arxiv_2506_21936/LinearizedCycles.lean`.

---

### 3. Lemma 3.1 (Section 3.1, lines 225–227): Monomial $n$-Cycle Criterion ($d = 0$ Edge Case)

- **Source statement discrepancy**: Lemma 3.1 states that $f(x) = x^d$ is an $n$-cycle permutation polynomial over $F_{q^m}$ if and only if $d^n \equiv 1 \pmod{q^m - 1}$, without requiring $d > 0$ (and $n > 0$ per Definition 2.1). Over $\mathbb{F}_2$ ($q^m = 2$), for $d = 0$ and $n = 2$, $0^2 \equiv 1 \pmod{2 - 1}$ holds trivially because $2 - 1 = 1$, whereas $x^0 = 1$ is constant and not a permutation polynomial.
- **Counterexample**: `Papers.arxiv_2506_21936.monomialCycle_erratum_zero_deg_gf2` (`Papers/arxiv_2506_21936/Counterexamples.lean`) over `ZMod 2` ($d = 0, n = 2$).
- **Amended formalization**: `Papers.arxiv_2506_21936.monomial_isCyclePermPoly_iff` and `Papers.arxiv_2506_21936.monomial_isCyclePermPoly_iff_pow` in `Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean` include the hypotheses `0 < d` and `0 < n`.

---

### 4. Proposition 3.2 and Remark 3.1 (Section 3.1, lines 232–240): Enumeration of Monomial $n$-Cycles

- **Source statement discrepancy**: Proposition 3.2 states that the number of monomial $n$-cycle permutation polynomials on $F_{2^m}$ equals $n^t$, where $t$ counts prime factors $p_i \mid 2^m - 1$ such that $n \mid (p_i - 1)$ or ($p_i = n$ and $\alpha_i \ge 2$). In a cyclic group $(\mathbb{Z}/p_i^{\alpha_i}\mathbb{Z})^\times$ of order $\varphi(p_i^{\alpha_i})$, the number of elements $u$ satisfying $u^n = 1$ is $\gcd(n, \varphi(p_i^{\alpha_i}))$, which equals $n$ when $n \mid \varphi(p_i^{\alpha_i})$ and $1$ when $\gcd(n, \varphi(p_i^{\alpha_i})) = 1$, but takes intermediate divisors of $\gcd(n, \varphi(p_i^{\alpha_i}))$ when $n$ is composite. Likewise, Remark 3.1 gives $1$ when $n \nmid (2^m - 2)$ for a Mersenne prime $2^m - 1$, whereas for general $n > 0$ the count is $\gcd(n, 2^m - 2)$.
- **Counterexamples**: `Papers.arxiv_2506_21936.prop_3_2_counterexample_m2_n6` (over $\mathbb{F}_4$, $m = 2, n = 6$: count is $\gcd(6, 2) = 2 \neq 6^0 = 1$) and `Papers.arxiv_2506_21936.prop_3_2_counterexample_m3_n4` (over $\mathbb{F}_8$, $m = 3, n = 4$ with Mersenne prime $2^3 - 1 = 7$: count is $\gcd(4, 6) = 2 \neq 4^0 = 1$) in `Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`.
- **Amended formalization**: `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_eq` (general product $\prod_{p \mid 2^m - 1} \gcd(n, p^{v_p(2^m - 1) - 1}(p - 1))$), `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_prime_eq` ($n^t$ when $n$ is prime), `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_mersenne_eq` ($\gcd(n, 2^m - 2)$ for Mersenne primes), and `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_mersenne_prime_eq` in `Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`.

---

### 5. Propositions 3.3 and 3.4 (Section 3.1, lines 245–258): Kasami and Gold Power Functions

- **Source statement discrepancies**:
  1. **Proposition 3.3 (Kasami)**: States that for even $m$, $x^{2^{2k} - 2^k + 1}$ is an $n$-cycle permutation polynomial over $F_{2^m}$ if and only if $m \mid k$. In fact, $2^{2k} - 2^k + 1 \equiv 1 \pmod{2^m - 1}$ is equivalent to $m \mid k$, whereas $x^{2^{2k} - 2^k + 1}$ is an $n$-cycle if and only if $(2^{2k} - 2^k + 1)^n \equiv 1 \pmod{2^m - 1}$, which can hold for $n > 1$ without $m \mid k$.
  2. **Proposition 3.4 (Gold)**: States that $x^{2^k + 1}$ ($\gcd(k, m) = 1$) is an $n$-cycle permutation polynomial over $F_{2^m}$ if and only if $m = 1$. In fact, $2^k + 1 \equiv 1 \pmod{2^m - 1}$ is equivalent to $m = 1$, whereas $(2^k + 1)^n \equiv 1 \pmod{2^m - 1}$ can hold for $m > 1$ when $n > 1$.
  Both equivalences hold when $\gcd(n, \varphi(2^m - 1)) = 1$.
- **Counterexamples**:
  - `Papers.arxiv_2506_21936.kasami_counterexample_m4_k2_n4` (`Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`): over $\mathbb{F}_{16}$ ($m = 4$ even), $k = 2$, $n = 4$, $x^{13}$ is a $4$-cycle ($13^4 \equiv 1 \pmod{15}$) although $4 \nmid 2$.
  - `Papers.arxiv_2506_21936.gold_counterexample_m3_k1_n6` (`Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`): over $\mathbb{F}_8$ ($m = 3$), $k = 1$ ($\gcd(1, 3) = 1$), $n = 6$, $x^3$ is a $6$-cycle ($3^6 \equiv 1 \pmod 7$) although $m = 3 \neq 1$.
- **Amended formalization**: `Papers.arxiv_2506_21936.kasami_isCyclePermPoly_iff`, `Papers.arxiv_2506_21936.kasami_congr_one_iff`, `Papers.arxiv_2506_21936.kasami_isCyclePermPoly_iff_dvd_of_coprime`, `Papers.arxiv_2506_21936.gold_isCyclePermPoly_iff`, `Papers.arxiv_2506_21936.gold_congr_one_iff`, and `Papers.arxiv_2506_21936.gold_isCyclePermPoly_iff_eq_one_of_coprime` in `Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`.

---

### 6. Corollary 3.1 (Section 3.1, Eq. (27), lines 264–291): Trace-Perturbed Linearized $n$-Cycles

- **Source statement discrepancy**: Equation (27) (line 266) and the converse step in the proof (line 290) print the upper summation bound as $m - 1$ instead of $n - 1$ (matching Eq. (29) at line 282 in the proof), and omit $n > 0$.
- **Counterexample**: `Papers.arxiv_2506_21936.traceCycle_erratum_upperBound_gf9` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_9 / \mathbb{F}_3$ ($q = 3, m = 2$) with $n = 3$, $L(X) = X$, $h(X) = X$, and $\gamma = 1 \in \mathbb{F}_3^\times$, $\sum_{i=0}^{m-1} L^i(h(\bar{F}^{(n-1-i)}(y))) = 0$ for all $y \in \mathrm{Tr}_{\mathbb{F}_9/\mathbb{F}_3}(\mathbb{F}_9)$, yet $F(X) = X + \mathrm{Tr}_{\mathbb{F}_9/\mathbb{F}_3}(X)$ is not a $3$-cycle permutation polynomial.
- **Amended formalization**: `Papers.arxiv_2506_21936.linearized_add_trace_isCyclePermPoly_iff` and `Papers.arxiv_2506_21936.linearized_add_trace_isCyclePermPoly_iff_range` in `Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`.

---

### 7. Proposition 3.5 (Section 3.1, Eq. (30), lines 292–308): Linearized Trace Perturbations $L_1(x) + \gamma L_2(\mathrm{Tr}_{q^m/q}(x))$

- **Source statement discrepancy**: Proposition 3.5 omits the hypotheses that $L_1$ is an $n$-cycle permutation polynomial ($n > 0$), that $L_1$ commutes with $\mathrm{Tr}_{q^m/q}$, that $\mathrm{Tr}_{q^m/q}(\gamma L_2(y)) = 0$ for $y \in F_q$ (written in the source as $\mathrm{Tr}_{q^m/q}(L_2(x)) = 0$), and the vanishing of the $n$-term sum $\sum_{k=0}^{n-1} L_1^k(\gamma L_2(L_1^{n-1-k}(y))) = 0$ (which holds automatically when $L_1, L_2 \in F_q[X]$ are $q$-linearized, $\mathrm{char}(F_q) \mid n$, and $\gamma$ commutes with $L_1$, e.g. $\gamma \in F_q$, whereas Eq. (30) at lines 299–306 in the proof also prints upper limit $m - 1$ instead of $n - 1$ alongside Eq. (29)).
- **Counterexamples**:
  - `Papers.arxiv_2506_21936.prop_p1_literal_counterexample` (`Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`): over $K = \mathbb{F}_2$, $E = \mathbb{F}_4$ with $n = 3$, $L_1 = X \in K[X]$, $L_2 = \omega X^2 + (\omega + 1) X \in E[X]$ ($\omega^2 + \omega + 1 = 0$), and $\gamma = 1 \in K^\times$, we have $\mathrm{Tr}_{E/K}(L_2(x)) = 0$ for every $x \in E$ and $\gamma$ commutes with $L_1$, yet $L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$ is not a $3$-cycle permutation polynomial ($\mathrm{char}(K) = 2 \nmid 3$).
  - `Papers.arxiv_2506_21936.prop_p1_counterexample` (`Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`): over $K = \mathbb{F}_2$, $E = \mathbb{F}_{16}$ with $n = 2$ ($\mathrm{char}(K) \mid n$), $L_1 = X^4$, and $L_2 = X$, there exists $\gamma \in E^\times \setminus K$ with $\mathrm{Tr}_{E/K}(\gamma L_2(y)) = 0$ for all $y \in K$ for which $L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$ is not a $2$-cycle permutation polynomial because $\gamma$ does not commute with $L_1$.
- **Amended formalization**: `Papers.arxiv_2506_21936.linearized_add_linearizedTrace_isCyclePermPoly_iff`, `Papers.arxiv_2506_21936.linearized_add_linearizedTrace_isCyclePermPoly_iff_of_comm`, `Papers.arxiv_2506_21936.linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd`, and `Papers.arxiv_2506_21936.linearized_add_linearizedTrace_isCyclePermPoly_of_base_of_char_dvd` in `Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean`.

---

### 8. Theorem 3.2 and Remark 3.2 (Section 3.1, lines 312–392): Boolean Perturbations $G(x) + \gamma f(x)$

- **Source statement discrepancies**:
  1. In Theorem 3.2 (line 313), the field of $\gamma$ is printed as $F_{q^m}^*$ instead of $F_{2^m}^*$, and the second line of Eq. (38) (lines 362–365) omits the argument $(G^{-1}(x))$ in $G^{-1}(x + \gamma f)$.
  2. Remark 3.2 (lines 390–392) asserts that if $G(x + \gamma) = G(x) + \gamma$, then $F(x) = G(x) + \gamma f(x)$ cannot be an $n$-cycle permutation polynomial over $F_{2^m}$. This holds when $n$ is odd and $S_1 = \{x \in F_{2^m} \mid f(x) = 1\}$ is nonempty, but fails when $n$ is even (provided $\gamma$ is a $0$-linear structure of $f$) or when $S_1 = \emptyset$ ($f = 0$).
- **Counterexamples**:
  - `Papers.arxiv_2506_21936.exists_shiftComm_even_cycle_counterexample` (`Papers/arxiv_2506_21936/BooleanAndBinomialCycles.lean`): over $\mathbb{F}_4$, $G(X) = X, f(X) = 1, \gamma = 1, n = 2$ (even) yields a $2$-cycle permutation polynomial.
  - `Papers.arxiv_2506_21936.exists_shiftComm_empty_odd_cycle_counterexample` (`Papers/arxiv_2506_21936/BooleanAndBinomialCycles.lean`): over $\mathbb{F}_4$, $G(X) = X, f(X) = 0, \gamma = 1, n = 3$ ($S_1 = \emptyset$) yields a $3$-cycle permutation polynomial.
- **Amended formalization**: `Papers.arxiv_2506_21936.isCycleMap_add_mul_bool_iff`, `Papers.arxiv_2506_21936.isCyclePermPoly_add_mul_bool_iff`, `Papers.arxiv_2506_21936.not_isCyclePermPoly_add_mul_bool_of_odd`, and `Papers.arxiv_2506_21936.isCyclePermPoly_add_mul_bool_of_even_comm` in `Papers/arxiv_2506_21936/BooleanAndBinomialCycles.lean`.

---

### 9. Propositions 4.2 and 4.3 (Section 4, lines 410–480): Quadruple and Quintuple Perturbations $x^d + \gamma f(x)$

- **Source statement discrepancies**:
  1. All interior binomial expansions over characteristic $2$ omit the binomial coefficients $\binom{N}{r} \pmod 2$.
  2. In Proposition 4.2 (lines 415 and 444), $\gamma^{d j} x^{d^2 j}$ appears instead of $\gamma^{d - j} x^{d^2 j}$, the double sum uses upper limit $0 < k < d^2$ instead of $0 < k < d j$ (producing negative exponents $d - j + d j - k < 0$ when $k > d j$, e.g. $d \ge 3, j = 1$), and line 451 prints $(x + \gamma f(x^{d^3}))^3$ instead of $(x + \gamma f(x^{d^3}))^{d^3}$.
  3. In Proposition 4.3 (lines 470–478), nested sums use upper limits $0 < l < d^3$ and $0 < k < d^2$ instead of $0 < l < d k$, $0 < l < d^2 j$, and $0 < k < d j$ (producing negative exponents), omit $\sum_{0 < j < d} \sum_{0 < k < d j} \binom{d}{j}\binom{d j}{k} \gamma^{d - j + d j - k} x^{d^2 k}$, and contain exponent typos (such as $\gamma^{d k + d^2 - k + d - j}$ instead of $\gamma^{d k + d j - k + d - j}$).
  4. Both propositions split the single condition $F^{[n - 1]}(x) = (x + \gamma)^{d^{n - 1}}$ for $x \in S_1$ into two separate equations (requiring $\sum_{r=0}^{n-1} \gamma^{d^r} = 0$ unconditionally) and omit the quantifier $\forall x \in S_1$ (for $f = 0$, $S_1 = \emptyset$ and $x^d$ is a $4$- or $5$-cycle for every $\gamma \in F_{2^m}^*$, even when $\sum_{r=0}^{n-1} \gamma^{d^r} \neq 0$).
- **Counterexamples**:
  - `Papers.arxiv_2506_21936.exists_quadruple_empty_support_counterexample` (`Papers/arxiv_2506_21936/BooleanAndBinomialCycles.lean`): over $\mathbb{F}_{16}$ ($m = 4, d = 2, f = 0$), there exists $\gamma \in \mathbb{F}_{16}^\times$ such that $X^2 + \gamma \cdot 0$ is a $4$-cycle while $\gamma^8 + \gamma^4 + \gamma^2 + \gamma \neq 0$.
  - `Papers.arxiv_2506_21936.exists_quintuple_empty_support_counterexample` (`Papers/arxiv_2506_21936/BooleanAndBinomialCycles.lean`): over $\mathbb{F}_{32}$ ($m = 5, d = 2, f = 0$), $\gamma = 1 \in \mathbb{F}_{32}^\times$ yields a $5$-cycle $X^2 + 1 \cdot 0$ while $1^{16} + 1^8 + 1^4 + 1^2 + 1 = 1 \neq 0$.
  - `Papers.arxiv_2506_21936.exists_quadruple_bool_nontrivial_gf16` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_{16}$ ($m = 4, d = 4, f = \mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}$), $X^4 + \gamma \mathrm{Tr}(X)$ is a $4$-cycle with $\gamma^4 \neq \gamma^3$ and index pair $(j, k) = (1, 8)$ satisfying $0 < j < 4, 0 < k < 16$ and $4 - 1 + 4 \cdot 1 < 8$.
  - `Papers.arxiv_2506_21936.exists_quintuple_bool_nontrivial_gf32` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_{32}$ ($m = 5, d = 4, f = \mathrm{Tr}_{\mathbb{F}_{32}/\mathbb{F}_2}$), $X^4 + \gamma \mathrm{Tr}(X)$ is a $5$-cycle with index triple $(j, k, l) = (1, 1, 20)$ satisfying $0 < j < 4, 0 < k < 16, 0 < l < 64$ and $4 - 1 + 4 \cdot 1 - 1 + 4 \cdot 1 < 20$.
- **Amended formalization**: `Papers.arxiv_2506_21936.quadruple_pow_add_mul_bool_map_iff`, `Papers.arxiv_2506_21936.quadruple_pow_add_mul_bool_iff`, `Papers.arxiv_2506_21936.quintuple_pow_add_mul_bool_map_iff`, and `Papers.arxiv_2506_21936.quintuple_pow_add_mul_bool_iff` in `Papers/arxiv_2506_21936/BooleanAndBinomialCycles.lean`.

---

### 10. Theorem 4.1 and Corollary 4.1 (Section 4, Eqs. (50)–(71), lines 482–616): Triple-Cycle Linear Binomials

- **Source statement discrepancies**:
  1. **Three-iterate formula (Eq. (56), lines 520–527)**: Prints $a^{2^{3 i} + 1}$ and $b^{2^{3 j} + 1}$ instead of $A_1 = a^{2^{2 i} + 2^i + 1}$ and $A_2 = b^{2^{2 j} + 2^j + 1}$.
  2. **Part 2 ($3 \mid m$)**: Writes "$m = 3k$, or $2m = 3k$" with $j = i + k$, whereas Eqs. (50)–(52) (lines 489–498) treat only $m = 3k$ ($j - i = m / 3$), omitting the branch $j - i = 2 m / 3$ (which occurs for all $3 \mid m$, including odd $m$, e.g. $m = 3, i = 0, j = 2$ where $2m = 3k$ with $k = 2$). For $i = 0$, Eq. (50) (line 489) states $a^2 + b^2 = 1$ and $a^2 b = 0$ (which has no solutions with $a, b \in F_{2^m}^*$), whereas $3$-cycles exist with $i = 0$ and $a, b \neq 0$ (e.g. over $\mathbb{F}_{64}$). For the other two branches, Eqs. (51) and (52) (lines 493 and 498) write $3 i = 2 k$ and $3 i = k$ instead of $(2 i + j) \equiv 0 \pmod m$ and $(i + 2 j) \equiv 0 \pmod m$, and $a^{2^{2k}+1} = b^{2^{2k}+1}$, $a^2 + a b = 1$ (resp. $b^2 + a b = 1$) instead of $A_1 + A_2 = 0$ and $B_1 = 1$ (resp. $B_2 = 1$).
  3. **Part 3 ($m = 2 k$) and Corollary 4.1**: Theorem 4.1(3) prints $i = j + k$ (contradicting $i < j$; the exponent difference is $j - i = k = m / 2$) and omits the $(3 j) \equiv 0 \pmod m$ branch when $j > 0$ (e.g. $m = 6, i = 1, j = 4$). Moreover, both Theorem 4.1(3) (Eqs. (53)–(54)) and Corollary 4.1 (Eq. (71)) require $a, b \in F_{2^k}$ (with $b^2 = a b + 1$ in Corollary 4.1); in fact, $a x^{2^k} + b x$ ($a, b \in F_{2^{2k}}^*$) is a $3$-cycle over $F_{2^{2k}}$ if and only if $b^3 + a^{2^k + 1} b^{2^k} = 1$ and $a^{2^k + 1} + b^2 + b^{2^k + 1} + b^{2^{k + 1}} = 0$, which never holds when $a, b \in F_{2^k}^*$, whereas solutions exist outside $F_{2^k}$.
- **Counterexamples**:
  - `Papers.arxiv_2506_21936.linearBinomial_erratum_eq524_gf8` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_8$, $a^{2^3 + 1} \neq a^{2^2 + 2^1 + 1}$ for $a \in \mathbb{F}_8 \setminus \mathbb{F}_2$.
  - `Papers.arxiv_2506_21936.linearBinomial_part2_i0_nontrivial_gf64` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_{64}$ ($m = 6, i = 0, j = 2$), there exist $a, b \in \mathbb{F}_{64}^\times$ with $a^2 b \neq 0$ such that $a X + b X^4$ is a $3$-cycle permutation polynomial.
  - `Papers.arxiv_2506_21936.linearBinomial_part2_twoThirds_gf64` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_{64}$ ($m = 6, i = 0, j = 4 = 2 m / 3$), there exist $a, b \in \mathbb{F}_{64}^\times$ such that $a X + b X^{16}$ is a $3$-cycle permutation polynomial.
  - `Papers.arxiv_2506_21936.linearBinomial_part3_jPos_gf64` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_{64}$ ($m = 6 = 2 \cdot 3, i = 1, j = 4 > 0$), $X^2 + b X^{16}$ ($b \in \mathbb{F}_8 \setminus \mathbb{F}_2$) is a $3$-cycle permutation polynomial.
  - `Papers.arxiv_2506_21936.exists_linearBinomial_half_subfield_counterexample` (`Papers/arxiv_2506_21936/LinearBinomialCycles.lean`) and `Papers.arxiv_2506_21936.linearBinomial_half_nontrivial_gf16` (`Papers/arxiv_2506_21936/Counterexamples.lean`): over $\mathbb{F}_{16}$ ($m = 4 = 2 \cdot 2, k = 2$), no $a, b \in \mathbb{F}_4^\times$ (including solutions to $b^2 = a b + 1$) yield a $3$-cycle $a X^4 + b X$, whereas explicit $a, b \in \mathbb{F}_{16} \setminus \mathbb{F}_4$ do.
- **Amended formalization**: `Papers.arxiv_2506_21936.eval_iterate_three_linearBinomial`, `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_iff`, `Papers.arxiv_2506_21936.not_isCyclePermPoly_three_linearBinomial_of_coprime`, `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_of_three_mul_iff`, `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_of_three_mul_two_iff`, `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_of_two_mul_iff`, `Papers.arxiv_2506_21936.linearBinomial_half_isCyclePermPoly_three_iff`, and `Papers.arxiv_2506_21936.not_isCyclePermPoly_three_linearBinomial_half_of_subfield` in `Papers/arxiv_2506_21936/LinearBinomialCycles.lean`.

## Source & Attribution

- **Title**: *Some more constructions of $n-$cycle permutation polynomials*
- **Author(s)**: Varsha Jarali, Prasanna Poojary, Vadiraja Bhatta G. R
- **Copyright**: Copyright © 2025 Varsha Jarali, Prasanna Poojary, Vadiraja Bhatta G. R (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21936 (`arXiv:2506.21936v1`); arXiv math.RA (2025), submitted 2025-06-27
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Scope**: Every formalizable definition, lemma, proposition, theorem, corollary, example, and remark in Sections 2–4 of `archive_format.tex` (`arXiv:2506.21936v1`) is formalized over finite fields (`Field F`, `Finite F`) and finite field extensions (`Algebra K E`), compiling `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source Discrepancies & Counterexamples**: Several statements in `arXiv:2506.21936v1` contain index, summation-bound, algebraic, or hypothesis discrepancies. In each case, this formalization proves the sharp corrected statement and provides explicit compiling finite-field counterexamples on `GaloisField` and `ZMod` in `Papers/arxiv_2506_21936/Counterexamples.lean` (as well as in the corresponding section modules). Full details are recorded in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source Section / Labels (`archive_format.tex`) | Main Lean Declarations (`Papers.arxiv_2506_21936.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_21936/Preliminary.lean` | Section 2: Unnumbered $q$-linearized polynomial, Eq. (1), Def. 2.1, Def. 2.2, Lemma 2.1, Lemma 2.2, Theorem 2.1 | `IsCycleMap`, `IsCyclePermPoly`, `IsCycleMap.bijective`, `IsCyclePermPoly.isPermutation`, `IsLinearStructure`, `IsBoolLinearStructure`, `isLinearStructure_zmod_two_iff`, `charpinKyureghyan_isPermutation_add_mul`, `charpinMesnagerSarkar_symm_eq`, `linearizedPoly`, `dicksonMatrix`, `dicksonCofactor`, `det_dicksonMatrix_eq_cofactor_sum`, `eq_zero_of_sum_frobeniusPow_eq_zero`, `wuLiu_isPermutation_iff_det_ne_zero`, `wuLiu_inv_eq`, `tracePoly`, `eval_tracePoly`, `isQLinearized_tracePoly` |
| `Papers/arxiv_2506_21936/LinearizedCycles.lean` | Section 3 (Part 1): Proposition 3.1, Example 3.1, Theorem 3.1 | `iterLinearizedCoeff`, `iterLinearizedCoeff_succ_eq_split`, `eval_iterate_linearizedPoly`, `wuLiu_isCyclePermPoly_iff`, `wuLiu_isCyclePermPoly_iff_split`, `linearizedPoly_isCyclePermPoly_three_iff`, `linearizedPoly_isCyclePermPoly_three_iff_split`, `twoTermCoeff`, `eval_iterate_two_twoTermLinearized`, `twoTermLinearized_isCyclePermPoly_three_iff` |
| `Papers/arxiv_2506_21936/MonomialAndTraceCycles.lean` | Section 3 (Part 2): Lemma 3.1, Lemma 3.2, Proposition 3.2, Remark 3.1, Proposition 3.3 (Kasami), Proposition 3.4 (Gold), Corollary 3.1, Proposition 3.5 | `monomial_isCyclePermPoly_iff`, `monomial_isCyclePermPoly_iff_pow`, `card_poly_root_zmod_eq_prod`, `card_units_zmod_two_pow_sub_one_pow_eq_one`, `card_monomial_isCyclePermPoly_eq`, `card_monomial_isCyclePermPoly_prime_eq`, `card_monomial_isCyclePermPoly_mersenne_eq`, `card_monomial_isCyclePermPoly_mersenne_prime_eq`, `kasami_isCyclePermPoly_iff`, `kasami_congr_one_iff`, `kasami_isCyclePermPoly_iff_dvd_of_coprime`, `gold_isCyclePermPoly_iff`, `gold_congr_one_iff`, `gold_isCyclePermPoly_iff_eq_one_of_coprime`, `linearized_add_trace_isCyclePermPoly_iff`, `linearized_add_trace_isCyclePermPoly_iff_range`, `linearized_add_linearizedTrace_isCyclePermPoly_iff`, `linearized_add_linearizedTrace_isCyclePermPoly_iff_of_comm`, `linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd`, `linearized_add_linearizedTrace_isCyclePermPoly_of_base_of_char_dvd`, `prop_p1_counterexample`, `prop_p1_literal_counterexample` |
| `Papers/arxiv_2506_21936/BooleanAndBinomialCycles.lean` | Section 3 (Part 3) & Section 4 (Part 1): Theorem 3.2, Remark 3.2, Proposition 4.1, Proposition 4.2, Proposition 4.3 | `isCycleMap_add_mul_bool_iff`, `isCyclePermPoly_add_mul_bool_iff`, `not_isCyclePermPoly_add_mul_bool_of_odd`, `isCyclePermPoly_add_mul_bool_of_even_comm`, `linearized_add_trace_involution`, `charTwo_add_pow`, `quadruple_pow_add_mul_bool_map_iff`, `quadruple_pow_add_mul_bool_iff`, `quintuple_pow_add_mul_bool_map_iff`, `quintuple_pow_add_mul_bool_iff` |
| `Papers/arxiv_2506_21936/LinearBinomialCycles.lean` | Section 4 (Part 2): Theorem 4.1, Corollary 4.1 | `eval_iterate_three_linearBinomial`, `linearBinomial_isCyclePermPoly_three_iff`, `not_isCyclePermPoly_three_linearBinomial_of_coprime`, `linearBinomial_isCyclePermPoly_three_of_three_mul_iff`, `linearBinomial_isCyclePermPoly_three_of_three_mul_two_iff`, `linearBinomial_isCyclePermPoly_three_of_two_mul_iff`, `linearBinomial_half_isCyclePermPoly_three_iff`, `not_isCyclePermPoly_three_linearBinomial_half_of_subfield` |
| `Papers/arxiv_2506_21936/Counterexamples.lean` | Finite-field counterexamples & non-vacuity witnesses across Sections 2–4 | `dicksonDet_erratum_doubleCount_gf9`, `dicksonDet_erratum_baseTwo_gf9`, `linearizedCycle_erratum_sum_gf8`, `monomialCycle_erratum_zero_deg_gf2`, `traceCycle_erratum_upperBound_gf9`, `exists_boolCycle_nontrivial_gf16`, `exists_traceKernelInvolution_nontrivial_gf16`, `exists_quadruple_bool_nontrivial_gf16`, `exists_quintuple_bool_nontrivial_gf32`, `linearBinomial_erratum_eq524_gf8`, `linearBinomial_part2_i0_nontrivial_gf64`, `linearBinomial_part2_twoThirds_gf64`, `linearBinomial_part3_jPos_gf64`, `linearBinomial_half_nontrivial_gf16` |
