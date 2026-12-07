# The New Combinatorial Identities of Symmetric Functions (`arXiv:2504.20219v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite exact line numbers, compiled statement numbers, and compiled equation numbers in Bouzeraib, Boussayoud, and Boulaaras, *"The new combinatorial identities of symmetric functions"* (`arXiv:2504.20219v1`, 28 April 2025). Each item is accompanied by a compiling Lean 4 counterexample over $\mathbb{Q}$, $\mathbb{R}$, or $\mathbb{C}$ in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean) satisfying the paper's positive-integer and nonzero-discriminant standing assumptions, paired with the proved amended theorem.

1. **Section 1, Remarks 1 and 2** (`arXiv:2504.20219v1`, `main.tex:163, 179`, Eqs. (1.2) and (1.4)):
   - **Printed text**: Writes $S_n(x_1 + x_2) = h_2(x_1, x_2)$ in Remark 1 and $\phi_n(x_1 + x_2) = p_2(x_1, x_2)$ in Remark 2 for any positive integer $n$.
   - **Note**: For a two-variable alphabet $A = \{x_1, x_2\}$, $S_n(x_1 + x_2)$ and $\phi_n(x_1 + x_2)$ are the $n$-th complete homogeneous and $n$-th power-sum symmetric polynomials $h_n(x_1, x_2)$ and $p_n(x_1, x_2)$, respectively, not the degree-$2$ polynomials $h_2(x_1, x_2)$ and $p_2(x_1, x_2)$ (at $n = 1$, $S_1(1 + 1) = 2 \neq 3 = h_2(1, 1)$ and $\phi_1(2 + 1) = 3 \neq 5 = p_2(2, 1)$).
   - **Counterexample and formalization**: `erratum_sec1_rem1_rem2_degree_two_subscript` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `symmSA_eq_eval_hsymm`, `symmSA_eq_multiset_hsymm`, and `symmPhi_eq_eval_psum` in [Preliminaries.lean](Papers/arxiv_2504_20219/Preliminaries.lean).

2. **Section 1, Lemma 2** (`arXiv:2504.20219v1`, `main.tex:203–204`, Eq. (1.8)):
   - **Printed text**: Writes $\sum_{n=0}^\infty S_{n-1}(x_1 + x_2) \frac{z^n}{n!} = \frac{1}{e_1 - e_2}\bigl(\exp(x_1 z) - \exp(x_2 z)\bigr)$.
   - **Note**: For the two-element alphabet $A = \{x_1, x_2\}$ (where $E = \{0, 0\}$, or even if $e_1 = x_1 + x_2$ and $e_2 = x_1 x_2$ denoted the elementary symmetric polynomials), the denominator of the exponential generating function is $x_1 - x_2$ rather than $e_1 - e_2$ (at $(x_1, x_2) = (3, 1)$ with $e_1 = 4, e_2 = 3$, the $z^1$ coefficient of the left-hand side is $S_0(3 + 1) = 1$, whereas the printed right-hand side has $z^1$ coefficient $(4 - 3)^{-1}(3 - 1) = 2$, and the complex series sum at $z = 1$ is $\frac{e^3 - e}{2} \neq e^3 - e$).
   - **Counterexample and formalization**: `erratum_sec1_lem2_egf_denom_typo` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `sub_smul_egfSymmS`, `egfSymmS_eq_of_ne`, and `hasSum_symmS_mul_pow_div_factorial` in [Preliminaries.lean](Papers/arxiv_2504_20219/Preliminaries.lean).

3. **Section 1, Definition 4 Binet formulas** (`arXiv:2504.20219v1`, `main.tex:241–243`):
   - **Printed text**: Lists the two characteristic roots of $\lambda^2 - y\lambda - t = 0$ as $\lambda_1 = \frac{y + \sqrt{y^2 + 4t}}{2}$ and $\lambda_1 = \frac{y + \sqrt{y^2 + 4t}}{2}$ (repeating $\lambda_1$ in place of $\lambda_2 = \frac{y - \sqrt{y^2 + 4t}}{2}$).
   - **Note**: With $\lambda_2 = \lambda_1$, the denominator $\lambda_1 - \lambda_2$ in $F_n(y, t)$ vanishes and $\lambda_1^n + \lambda_1^n = 2\lambda_1^n \neq L_n(y, t)$ (e.g., at $y = 1, t = 1, n = 1$ over $\mathbb{R}$, $1 + \sqrt{5} \neq 1$).
   - **Counterexample and formalization**: `erratum_sec1_def4_binet_repeat` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `bivFibonacci_eq_div`, `bivLucas_eq_add`, `bivFibonacci_eq_div_real_sqrt`, and `bivLucas_eq_add_real_sqrt` in [Preliminaries.lean](Papers/arxiv_2504_20219/Preliminaries.lean).

4. **Section 1, Definition 5 Binet formulas** (`arXiv:2504.20219v1`, `main.tex:269–274`):
   - **Printed text**: Writes $C_n(y, t) = \frac{1}{2}(\lambda_1^n - \lambda_2^n)$ and defines $\lambda_2 = 3y + \sqrt{9y^2 - t}$.
   - **Note**: The characteristic roots of $\lambda^2 - 6y\lambda + t = 0$ are $\lambda_1 = 3y + \sqrt{9y^2 - t}$ and $\lambda_2 = 3y - \sqrt{9y^2 - t}$, and $C_n(y, t) = \frac{1}{2}(\lambda_1^n + \lambda_2^n)$ (with a plus sign). With a minus sign at $y = 1, t = 1, n = 1$, $\frac{1}{2}(\lambda_1^1 - \lambda_2^1) = \sqrt{8} \neq 3 = C_1(1, 1)$; with $\lambda_2 = \lambda_1$ and a plus sign at $n = 1$, $\frac{1}{2}(\lambda_1^1 + \lambda_1^1) = 3 + \sqrt{8} \neq 3$.
   - **Counterexample and formalization**: `erratum_sec1_def5_binet_sign` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `bivBalancing_eq_div`, `bivLucasBalancing_eq_half_add`, `bivBalancing_eq_div_real_sqrt`, and `bivLucasBalancing_eq_half_add_real_sqrt` in [Preliminaries.lean](Papers/arxiv_2504_20219/Preliminaries.lean).

5. **Section 2.2, Case 1, Corollary 1 (second identity)** (`arXiv:2504.20219v1`, `main.tex:400`):
   - **Printed text**: $\sum_{k=0}^n \binom{n}{k} L_{n-k}(y, t) L_k(y, t) = 2^n F_n(y, t) + 2y^n$.
   - **Note**: Specializing $\phi_n = L_n$ in Theorem 1 (Eq. (2.2)) gives $2^n L_n(y, t) + 2y^n$ on the right-hand side rather than $2^n F_n(y, t) + 2y^n$ (at $y = 1, t = 1, n = 2$, the left-hand side is $14$ while the printed right-hand side is $6$).
   - **Counterexample and formalization**: `erratum_sec2_cor1_eq2_fib_for_lucas` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `corollary1_part2` in [SymmetricConvolutions.lean](Papers/arxiv_2504_20219/SymmetricConvolutions.lean).

6. **Section 2.2, Case 2, Corollary 4 (second identity)** (`arXiv:2504.20219v1`, `main.tex:433`):
   - **Printed text**: $\sum_{k=0}^n 2 C_{n-k}(y, t) C_k(y, t) = (n + 1) C_n(y, t) + B^*_{n+1}(x, y)$.
   - **Note**: Specializing Theorem 2 (Eq. (2.4)) at $x_1 = 3y + \sqrt{9y^2 - t}$ and $x_2 = 3y - \sqrt{9y^2 - t}$ gives $B^*_{n+1}(y, t)$ rather than $B^*_{n+1}(x, y)$ (at $y = 1, t = 5, x = 0, n = 1$, the left-hand side is $12$ while the printed right-hand side is $6$; on the diagonal $x = y$ at $y = 2, t = 5, n = 2$, $340 \neq 343$).
   - **Counterexample and formalization**: `erratum_sec2_cor4_eq2_var_typo` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `corollary4_part2` in [SymmetricConvolutions.lean](Papers/arxiv_2504_20219/SymmetricConvolutions.lean).

7. **Section 3.1, Theorem 5** (`arXiv:2504.20219v1`, `main.tex:520`, Eq. (3.5)):
   - **Printed text**: $\sum_{\substack{k=0 \\ n \equiv k [2]}}^m \binom{n}{k} (x_1 - x_2)^{m-k} \frac{G_{m-k-2}}{m - k - 2} \bigl(2^k \phi_k(x_1 + x_2) + 2(x_1 + x_2)^k\bigr) = -2(x_1 - x_2)^2 (x_1 + x_2)^m$.
   - **Note**: Substituting $n = m + 2$ into Theorem 4 (Eq. (3.3)) gives the divided Genocchi factor $\frac{G_{m+2-k}}{m + 2 - k}$ (whereas $m - k - 2$ vanishes at $k = m - 2$ and is negative at $k = m$ for $m \ge 2$), with $m$ rather than $n$ in $\binom{m}{k}$ and $m \equiv k \pmod 2$, and dividing both sides by $(x_1 - x_2)^2$ leaves $-2(x_1 + x_2)^m$ on the right-hand side without the stray factor $(x_1 - x_2)^2$ (at $x_1 = 2, x_2 = 0, m = 1$, the left-hand side with $\frac{G_{m+2-k}}{m+2-k}$ is $-4 \neq -16$).
   - **Counterexample and formalization**: `erratum_sec3_thm5_genocchi_rhs_and_index` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `theorem5` in [NumberConvolutions.lean](Papers/arxiv_2504_20219/NumberConvolutions.lean).

8. **Section 3.1, Theorem 7 (second identity)** (`arXiv:2504.20219v1`, `main.tex:591`, Eq. (3.10)):
   - **Printed text**: $\sum_{k=0}^n \binom{n}{k} (x_1 - x_2)^{n-k} (n - k - 1) \bigl(2^k \phi_k(x_1 + x_2) + 2(x_1 + x_2)^k\bigr) B_{n-k} = -n(1 - n)(x_1 - x_2)^2 (x_1 + x_2)^{n-2}$.
   - **Note**: Substituting $G_{n-k} = 2(1 - 2^{n-k}) B_{n-k}$ into Theorem 4 (Eq. (3.3)) introduces the factor $(1 - 2^{n-k})$ inside the sum and divides the right-hand side $-2n(n - 1)(x_1 - x_2)^2 (x_1 + x_2)^{n-2}$ by $2$, yielding $+n(1 - n)(x_1 - x_2)^2 (x_1 + x_2)^{n-2}$ (at $x_1 = 2, x_2 = 0, n = 2$, the printed left-hand side is $-64/3$ while the printed right-hand side is $8$).
   - **Counterexample and formalization**: `erratum_sec3_thm7_eq2_bernoulli_factor_and_sign` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `theorem7_part2` in [NumberConvolutions.lean](Papers/arxiv_2504_20219/NumberConvolutions.lean).

9. **Section 3.1, Theorem 8 (both identities)** (`arXiv:2504.20219v1`, `main.tex:626–631`, Eqs. (3.12) and (3.13)):
   - **Printed text**: Both identities write $\frac{B_{m-k-2}}{m - k - 2}$ on the left-hand side; the first identity (Eq. (3.12)) writes $\frac{2^{m+2}(\phi_{m+2}(x_1 + x_2) - 2(x_1 + x_2)^{m+2})}{(x_1 - x_2)^2 (m + 2)(m + 1)} - 2(x_1 + x_2)^m$ on the right-hand side; the second (Eq. (3.13)) writes $(e_1 + e_2)^m$ in place of $(x_1 + x_2)^m$.
   - **Note**: Both sums require $\frac{B_{m+2-k}}{m + 2 - k}$ (since $m - k - 2$ vanishes at $k = m - 2$ and is negative at $k = m$); in the first identity, the $k = m + 2$ term from Theorem 7 (Eq. (3.9)) contributes $-(2^{m+2}\phi_{m+2}(x_1 + x_2) - 2(x_1 + x_2)^{m+2})$ (so $2^{m+2}$ multiplies only $\phi_{m+2}(x_1 + x_2)$), and the trailing term after dividing by $(m + 2)(m + 1)(x_1 - x_2)^2$ is $-(x_1 + x_2)^m$ rather than $-2(x_1 + x_2)^m$ (at $x_1 = 2, x_2 = 0, m = 1$, the repaired left-hand side is $0$ whereas the printed right-hand side is $-20/3$; in the second identity at $x_1 = 2, x_2 = 1, e_1 = 3, e_2 = 2, m = 1$, $3 \neq 5$).
   - **Counterexample and formalization**: `erratum_sec3_thm8_bernoulli_eq1_and_eq2` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `theorem8_part1_divFree`, `theorem8_part1`, and `theorem8_part2` in [NumberConvolutions.lean](Papers/arxiv_2504_20219/NumberConvolutions.lean).

10. **Section 3.2, Case 1, Corollaries 5 and 6** (`arXiv:2504.20219v1`, `main.tex:699, 706`):
    - **Printed text**: Prints $2x^k$ in Corollary 5 and both $2x^k$ and $x^{n-2}$ in Corollary 6.
    - **Note**: Here $x_1 + x_2 = y$, so $2(x_1 + x_2)^k = 2y^k$ and $(x_1 + x_2)^{n-2} = y^{n-2}$ (an unbound variable $x$ was printed in place of $y$).
    - **Counterexample and formalization**: `erratum_sec3_case1_cor1_cor2_var_typo` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `section3_case1_corollary1*` and `section3_case1_corollary2*` in [FibonacciNumberIdentities.lean](Papers/arxiv_2504_20219/FibonacciNumberIdentities.lean).

11. **Section 3.2, Case 1, Corollary 7** (`arXiv:2504.20219v1`, `main.tex:713`):
    - **Printed text**: $\sum_{\substack{k=0 \\ m \equiv k [2]}}^m \binom{m}{k} \sqrt{y^2 + 4t}^{m-k} \frac{G_{m-k-2}}{n - k - 2} \bigl(2^k L_k(y, t) + 2y^k\bigr) = -2(y^2 + 4t)x^m$.
    - **Note**: Inherits the shifted Genocchi index $\frac{G_{m+2-k}}{m + 2 - k}$ and stray discriminant factor $(y^2 + 4t)$ from Theorem 5 (Eq. (3.5)), together with $x^m$ for $y^m$; the exact right-hand side is $-2y^m$ (at $y = 1, t = 2, \delta = 3, m = 1$, the repaired left-hand side is $-2 \neq -18$, and $-2 \neq 0$ at $x = 0$).
    - **Counterexample and formalization**: `erratum_sec3_case1_cor3_genocchi_index_and_rhs` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `section3_case1_corollary3*` in [FibonacciNumberIdentities.lean](Papers/arxiv_2504_20219/FibonacciNumberIdentities.lean).

12. **Section 3.2, Case 1, Corollary 8** (`arXiv:2504.20219v1`, `main.tex:719–720`):
    - **Printed text**: Sums over all $k = 0, \dots, n$ without the parity filter $n \equiv k \pmod 2$ and prints $L_{n-1}(y, t)$ on the right-hand side of both identities.
    - **Note**: Because $B_1 = -\frac{1}{2} \neq 0$, the unfiltered sum retains the $k = n - 1$ term, and Theorem 6 (Eqs. (3.6)–(3.7)) produces $S_{n-2}(x_1 + x_2) = F_{n-1}(y, t)$ rather than $L_{n-1}(y, t)$ (at $y = 1, t = 2, n = 1$, the unfiltered left-hand side of the first identity is $0 \neq 9$).
    - **Counterexample and formalization**: `erratum_sec3_case1_cor4_unfiltered_and_lucas_rhs` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `section3_case1_corollary4_part1*` and `section3_case1_corollary4_part2*` in [FibonacciNumberIdentities.lean](Papers/arxiv_2504_20219/FibonacciNumberIdentities.lean).

13. **Section 3.2, Case 1, Corollary 9** (`arXiv:2504.20219v1`, `main.tex:726–727`):
    - **Printed text**: Prints $(y^2 + 4t)^2$ on the right-hand side of both identities (and $x^{n-2}$ in place of $y^{n-2}$ in the first identity).
    - **Note**: Since $(x_1 - x_2)^2 = y^2 + 4t$, Theorem 7 (Eqs. (3.9)–(3.10)) yields $(y^2 + 4t)$ to the first power rather than $(y^2 + 4t)^2$ (at $y = 1, t = 2, n = 2$, the left-hand side of the first identity is $-18 \neq -162$).
    - **Counterexample and formalization**: `erratum_sec3_case1_cor5_sq_discriminant` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `section3_case1_corollary5_part1*` and `section3_case1_corollary5_part2*` in [FibonacciNumberIdentities.lean](Papers/arxiv_2504_20219/FibonacciNumberIdentities.lean).

14. **Section 3.2, Case 1, Corollary 10** (`arXiv:2504.20219v1`, `main.tex:733–734`):
    - **Printed text**: Uses $n$ instead of $m$ in the summation bounds and $\frac{B_{n-k-2}}{n - k - 2}$ on the left-hand side of both identities, writes $\frac{2^{m+2}(L_{m+2}(y, t) - 2x^{m+2})}{(y^2 + 4t)(m + 2)(m + 1)} - y^m$ on the right-hand side of the first identity, and writes $(2^{n-k} - 1)$ instead of $(2^{m-k+2} - 1)$ in the second identity.
    - **Note**: Inherits the index $\frac{B_{m+2-k}}{m + 2 - k}$, the factor $(2^{m-k+2} - 1)$ in the second identity, and the numerator parenthesization $\frac{2^{m+2} L_{m+2}(y, t) - 2y^{m+2}}{(y^2 + 4t)(m + 2)(m + 1)} - y^m$ in the first identity from Theorem 8 (Eqs. (3.12)–(3.13)) (at $y = 1, t = 2, \delta = 3, m = 1$, the first repaired left-hand side is $0 \neq -7/27$ with $x = y$ and $0 \neq 1/27$ with $x = 0$, and $(2^{m-k} - 1)$ in the second left-hand side gives $0 \neq 1$).
    - **Counterexample and formalization**: `erratum_sec3_case1_cor6_bernoulli_parenthesis` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `section3_case1_corollary6_part1*` and `section3_case1_corollary6_part2*` in [FibonacciNumberIdentities.lean](Papers/arxiv_2504_20219/FibonacciNumberIdentities.lean).

15. **Section 3.2, Case 2, Corollaries 12, 14, 15, 16, and 17** (`arXiv:2504.20219v1`, `main.tex:754, 770, 779–780, 788–789, 798–799`):
    - **Printed text & discrepancies**:
      - *Corollary 12* (`main.tex:754`): prints $(9x^2 - y)^2$ instead of $(9x^2 - y)$ on the right-hand side (at $x = 1, y = 5, n = 2$, $-64 \neq -256$).
      - *Corollary 14* (`main.tex:770`): prints $\frac{G_{n-k-2}}{n - k - 2}$ and $-8(9x^2 - y)(6x)^n$ instead of $\frac{G_{m+2-k}}{m + 2 - k}$ and $-2(6x)^m$ (at $x = 1, y = 5, \delta = 2, m = 1$, $-12 \neq -192$).
      - *Corollary 15* (`main.tex:779–780`): omits $n \equiv k \pmod 2$ in both identities and omits the factor $2$ inside $(2\sqrt{9x^2 - y})^{n-k}$ in the second identity (at $x = 1, y = 5, n = 2$, the unfiltered second identity with $\delta$ for $2\delta$ yields $20 \neq -16$ and the parity-filtered second identity with $\delta$ for $2\delta$ yields $-8 \neq -16$, whereas the unfiltered first identity evaluates to $16 = 16$ at $n = 2$ and fails for $n \ge 3$).
      - *Corollary 16, second identity* (`main.tex:788–789`): prints $-2n(1 - n)(9x^2 - y)(6x)^{n-2}$ instead of $+2n(1 - n)(9x^2 - y)(6x)^{n-2}$ (at $x = 1, y = 5, n = 2$, $-16 \neq 16$).
      - *Corollary 17* (`main.tex:798–799`): prints $\frac{B_{m-k-2}}{m - k - 2}$ in both identities; the first identity prints $2^{m+2}(C_{m+2}(x, y) - (6x)^{m+2})$ instead of $2^{m+2} C_{m+2}(x, y) - (6x)^{m+2}$ and $-(6x)^n$ instead of $-\frac{1}{2}(6x)^m$ (at $x = 1, y = 5, \delta = 2, m = 1$, $0 \neq -75/4$); the second identity sums to $n$ instead of $m$ and prints $-2(6x)^m$ instead of $+(6x)^m$ (at $x = 1, y = 5, \delta = 2, m = 1$, $6 \neq -12$).
    - **Counterexample and formalization**: `erratum_sec3_case2_corollaries_typos` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `section3_case2_corollary1*` through `section3_case2_corollary6*` in [BalancingNumberIdentities.lean](Papers/arxiv_2504_20219/BalancingNumberIdentities.lean).

16. **Section 4.2, Case 1 Corollary 19 and Case 2 Corollaries 23 and 24** (`arXiv:2504.20219v1`, `main.tex:928–929, 969, 979`):
    - **Printed text & discrepancies**:
      - *Case 1, Corollary 19* (`main.tex:928–929`): omits the factor $\sqrt{y^2 + 4t}$ (coming from $x_1 - x_2$ in Theorem 10, Eq. (4.1)) on the right-hand side when $\sqrt{y^2 + 4t}^{n-k}$ appears on the left-hand side (at $y = 0, t = 1, \delta = 2, x = 0, n = 1$, $8 \neq 4$).
      - *Case 2, Corollary 23* (`main.tex:969`): prints $2^{k+1} C_k(y, t) - (6y)^k$ instead of $2^{k+1} C_k(y, t) - 2(6y)^k$ inside the sum (at $y = 1, t = 5, \delta = 2, x = 0, n = 1$, $1 \neq 0$).
      - *Case 2, Corollary 24* (`main.tex:979`): prints $6y + (x - 2)\sqrt{9y^2 - t}$ instead of $6y + (2x - 2)\sqrt{9y^2 - t}$ in the second right-hand side base (at $y = 1, t = 5, \delta = 2, x = 1, n = 1$, $32 \neq 28$).
    - **Counterexample and formalization**: `erratum_sec4_case1_cor1_and_case2_cor2_cor3` in [Errata.lean](Papers/arxiv_2504_20219/Errata.lean); repaired in `section4_case1_corollary1*`, `section4_case2_corollary2*`, and `section4_case2_corollary3*` in [PolynomialConvolutions.lean](Papers/arxiv_2504_20219/PolynomialConvolutions.lean).

## Source & Attribution

- **Title**: *The new combinatorial identities of symmetric functions*
- **Author(s)**: Meryem Bouzeraib, Ali Boussayoud, Salah Boulaaras
- **Copyright**: Copyright © 2025 Meryem Bouzeraib, Ali Boussayoud, Salah Boulaaras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20219 (`arXiv:2504.20219v1`, 28 April 2025); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, unconditional Lean 4 formalization of Bouzeraib, Boussayoud, and Boulaaras, *"The new combinatorial identities of symmetric functions"* (`arXiv:2504.20219v1`). Every definition, lemma, theorem, corollary, and specialization in Sections 1–4 of the compiled preprint is formalized inside `namespace Papers.arxiv_2504_20219` and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no custom axioms, and no unproven conjecture hypotheses.

Where the printed preprint contains typographical slips, shifted indices, missing factors, or sign discrepancies, the main theorems formalize the mathematically sound amended statements over commutative $\mathbb{Q}$-algebras, characteristic-zero fields, $\mathbb{R}$, and $\mathbb{C}$, while `## Formalization Notes` and [Errata.lean](Papers/arxiv_2504_20219/Errata.lean) document each discrepancy and provide compiling Lean 4 counterexamples against the literal printed formulas.

## Architecture & Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| **Section 1** (Definitions 1–5, Lemmas 1–2) | Difference-of-alphabets (`symmAlphabetDiff`), two-variable complete homogeneous (`symmSA`, `symmS`), and power-sum (`symmPhi`) symmetric functions, algebraic identities, formal and convergent complex exponential generating functions, Bernoulli/Euler/Genocchi exponential generating series, bivariate Fibonacci (`bivFibonacci`), Lucas (`bivLucas`), balancing (`bivBalancing`), and Lucas-balancing (`bivLucasBalancing`) sequences, Binet formulas, and universal bivariate polynomial transfer (`bivPolyEval`). | [Preliminaries.lean](Papers/arxiv_2504_20219/Preliminaries.lean) |
| **Section 2** (Theorems 1–2, Corollaries 1–4) | Binomial and ordinary (non-binomial) convolutions of `symmS` and `symmPhi`, specialized to bivariate Fibonacci/Lucas and bivariate balancing/Lucas-balancing polynomials, univariate polynomials ($t = 1$), and integer sequences ($y = t = 1$). | [SymmetricConvolutions.lean](Papers/arxiv_2504_20219/SymmetricConvolutions.lean) |
| **Section 3.1** (Theorems 3–9) | Parity-filtered, $(n - k - 1)$-weighted, and divided binomial convolutions of `symmPhi` and power sums with classical Genocchi, Bernoulli, and Euler numbers. | [NumberConvolutions.lean](Papers/arxiv_2504_20219/NumberConvolutions.lean) |
| **Section 3.2, Case 1** (Corollaries 5–11) | Specializations of Theorems 3–9 to bivariate Fibonacci and Lucas sequences ($x_1 = \frac{y + \sqrt{y^2 + 4t}}{2}$, $x_2 = \frac{y - \sqrt{y^2 + 4t}}{2}$) in algebraic, real (`Real.sqrt`), and complex (`Complex.sqrt`) forms, plus $t = 1$ (`Polynomial.fibonacciPoly`, `Polynomial.lucasPoly`) and $y = t = 1$ (`Nat.fib`, `Nat.lucas`, $\delta = \sqrt{5}$) specializations. | [FibonacciNumberIdentities.lean](Papers/arxiv_2504_20219/FibonacciNumberIdentities.lean) |
| **Section 3.2, Case 2** (Corollaries 12–18) | Specializations of Theorems 3–9 to bivariate balancing and Lucas-balancing sequences ($x_1 = 3y + \sqrt{9y^2 - t}$, $x_2 = 3y - \sqrt{9y^2 - t}$) in algebraic, real, and complex forms, plus $t = 1$ (`balancingPoly`, `lucasBalancingPoly`) and $y = t = 1$ (`Nat.balancingNumber`, `Nat.lucasBalancingNumber`, $\delta = \sqrt{8}$) specializations. | [BalancingNumberIdentities.lean](Papers/arxiv_2504_20219/BalancingNumberIdentities.lean) |
| **Section 4** (Theorems 10–12, Case 1 Corollaries 19–21, Case 2 Corollaries 22–24) | Binomial convolutions of `symmPhi` and power sums with Genocchi, Bernoulli, and Euler polynomials, specialized to bivariate Lucas and Lucas-balancing polynomials as well as univariate polynomials ($t = 1$) and integer sequences ($y = t = 1$). | [PolynomialConvolutions.lean](Papers/arxiv_2504_20219/PolynomialConvolutions.lean) |
| **Source Discrepancies & Non-Vacuity** | Explicit Lean 4 counterexamples over $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$ for all 16 source discrepancies, together with joint non-vacuity witnesses (`nonvacuity_witnesses`). | [Errata.lean](Papers/arxiv_2504_20219/Errata.lean) |
| **Umbrella Export** | Top-level module re-exporting all seven submodules. | [../arxiv_2504_20219.lean](Papers/arxiv_2504_20219/) |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2504_20219
```
