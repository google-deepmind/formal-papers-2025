# Some Generalizations of Totient Function with Elementary Symmetric Sums

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Udvas Acharjee and N. Uday Kiran, *Some Generalizations of Totient Function with Elementary Symmetric Sums* (`arXiv:2511.19502`, 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) under namespace `Papers.arxiv_2511_19502`.

## Formalization Notes

The notes below record statement discrepancies observed while formalizing `main.tex` (*Some Generalizations of Totient Function with Elementary Symmetric Sums*, Udvas Acharjee and N. Uday Kiran, `arXiv:2511.19502`, 2025) in Lean 4, together with compiling counterexamples on canonical integer-polynomial and finite-field carriers, proved amended statements, and brief formalization notes.

### 1. Mod-2 Root Count $N_k(\{2, k\}, 2)$ (Corollary 0.5, `main.tex:314–325`)

**Compiled statement (`main.tex:322–324`)**: For $k > 2$,
$$
N_k(\{2, k\}, 2) = \frac{1}{4}\left(2^{k+1} + 2(\sqrt{2})^{k+1}\cos\left(\frac{\pi}{4} - \frac{k\pi}{4}\right)\right) - 1.
$$

**Discrepancy**: Over $\mathbb{F}_2$, the condition $e_k(x) \equiv 0 \pmod 2$ excludes precisely the all-ones vector $(1, \dots, 1)$ (Hamming weight $j = k$). This vector satisfies $e_2(1, \dots, 1) = \binom{k}{2} \equiv 0 \pmod 2$ if and only if $k \equiv 0$ or $1 \pmod 4$. Subtracting $1$ unconditionally from $N_k(\{2\}, 2)$ therefore undercounts by $1$ whenever $k \equiv 2$ or $3 \pmod 4$.

**Counterexample**: At $k = 3 > 2$ and $p = 2$, the all-ones vector $(1, 1, 1) \in \mathbb{F}_2^3$ has $e_2(1, 1, 1) = 3 \equiv 1 \pmod 2$, so removing it leaves all $4$ roots of $e_2(x) \equiv 0 \pmod 2$ intact: $N_3(\{2, 3\}, 2) = 4$, whereas the unguarded formula evaluates to $3$. Formalized in `WeakSymmetricTotient.lean` as `Papers.arxiv_2511_19502.erratum_two_k_mod_two_counterexample`.

**Amended statement**:
$$
N_k(\{2, k\}, 2) = \frac{1}{4}\left(2^{k+1} + 2(\sqrt{2})^{k+1}\cos\left(\frac{\pi}{4} - \frac{k\pi}{4}\right)\right) - \mathbf{1}_{k \equiv 0, 1 \pmod 4},
$$
proved in `ModTwoFilter.lean` as `Papers.arxiv_2511_19502.esymmZeroCount_two_k_two` and used in `Papers.arxiv_2511_19502.weakTotient_two_k_explicit` (`WeakSymmetricTotient.lean`).

### 2. Mod-2 Root Count $N_k(\{1, 2, k\}, 2)$ (Corollary 0.6, `main.tex:331–342`)

**Compiled statement (`main.tex:339–341`)**: For $k > 2$,
$$
N_k(\{1, 2, k\}, 2) = \frac{1}{4}\left(2^k + 2(\sqrt{2})^k\cos\frac{k\pi}{4}\right) - 1.
$$

**Discrepancy**: The all-ones vector $(1, \dots, 1) \in \mathbb{F}_2^k$ satisfies both $e_1(x) \equiv 0 \pmod 2$ and $e_2(x) \equiv 0 \pmod 2$ if and only if $k \equiv 0 \pmod 4$. Subtracting $1$ unconditionally from $N_k(\{1, 2\}, 2)$ undercounts by $1$ whenever $k \not\equiv 0 \pmod 4$.

**Counterexample**: At $k = 3 > 2$ and $p = 2$, the sole root of $\{e_1, e_2\}$ in $\mathbb{F}_2^3$ is $(0, 0, 0)$, which also satisfies $e_3(0, 0, 0) = 0$. Hence $N_3(\{1, 2, 3\}, 2) = 1$, whereas the printed expression evaluates to $0$. Formalized in `WeakSymmetricTotient.lean` as `Papers.arxiv_2511_19502.erratum_one_two_k_mod_two_counterexample`.

**Amended statement**:
$$
N_k(\{1, 2, k\}, 2) = \frac{1}{4}\left(2^k + 2(\sqrt{2})^k\cos\frac{k\pi}{4}\right) - \mathbf{1}_{k \equiv 0 \pmod 4},
$$
proved in `ModTwoFilter.lean` as `Papers.arxiv_2511_19502.esymmZeroCount_one_two_k_two` and used in `Papers.arxiv_2511_19502.weakTotient_one_two_k_explicit` (`WeakSymmetricTotient.lean`).

### 3. Odd-$k$ Term in $h_k(p)$ (Theorem 0.9, `main.tex:390–406`)

**Compiled statement (`main.tex:396`)**: For odd $k \ge 2$ and odd $n$, the second term of $h_k(p)$ is printed as
$$
-\,p^{(k-1)/2}\eta\bigl((-1)^k(1 - \gcd(k - 1, n))\bigr).
$$

**Discrepancy**: Substituting $N_k(\{1, 2\}, p)$ and $N_k(\{2\}, p)$ from Theorems 0.1 and 0.2 into $\widetilde{N}_k(\{1, 2\}, p) = p^{k-1} + N_k(\{2\}, p) - N_k(\{1, 2\}, p)$ yields $(-1)^{(k-1)/2}(1 - \gcd(k - 1, p))$ rather than $(-1)^k(1 - \gcd(k - 1, n))$: both the exponent of $-1$ (which should be $(k - 1)/2$ instead of $k$) and the second argument of $\gcd$ (which should be the local prime $p$ rather than the composite modulus $n$) differ from the derivation.

**Counterexamples**: Both components fail independently on odd $k \ge 2$ and odd $n$:
- At $(k, n) = (7, 15)$ (where $(-1)^7 = (-1)^3 = -1$, isolating $\gcd(6, n)$ vs $\gcd(6, p)$): $\gcd(6, 15) = 3$ whereas $\gcd(6, 5) = 1$, so the $p = 5$ Euler factor differs (`Papers.arxiv_2511_19502.erratum_three_counterexample_k7_n15` in `StrongSymmetricTotient.lean`).
- At $(k, n) = (13, 3)$ (where $n = p = 3$, isolating $(-1)^k$ vs $(-1)^{(k-1)/2}$): $(-1)^{13} = -1 \ne 1 = (-1)^6$, reversing the sign in the Legendre symbol (`Papers.arxiv_2511_19502.erratum_three_counterexample_k13_n3` in `StrongSymmetricTotient.lean`).

**Amended statement**: Using
$$
h_k(p) = p^{(k-3)/2}\eta\bigl((-1)^{(k-1)/2} k\bigr) - p^{(k-1)/2}\eta\bigl((-1)^{(k-1)/2}(1 - \gcd(k - 1, p))\bigr)
$$
for odd $k$ (`Papers.arxiv_2511_19502.hFactor`), the Euler product
$$
\phi_{\{1, 2\}}(n) = n^k \prod_{p \mid n} \left(1 - \frac{1}{p} - \frac{p - 1}{p^2} + (p - 1)\frac{h_k(p)}{p^k}\right)
$$
holds for all $k \ge 2$ and odd $n$, proved in `StrongSymmetricTotient.lean` as `Papers.arxiv_2511_19502.strongTotient_one_two_odd` and `Papers.arxiv_2511_19502.strongTotient_one_two_odd_and_two_pow`.

### 4. Euler Factor for Restricted Linear Congruences (Section 4 Example 1, `main.tex:447–464`)

**Compiled statement (`main.tex:457–459`)**: For $k \ge 2$, odd $n \ge 1$, and $\gcd(m, n) = 1$, the solution count $g_k(n) = \phi_{\{1, 2\}}(n) / \varphi(n)$ of $x_1 + \dots + x_k \equiv m \pmod n$ with $\gcd(e_2(x), n) = 1$ is printed as
$$
g_k(n) = n^{k-1} \prod_{p \mid n} \left(\frac{1}{p} - \frac{1}{p^2} + \frac{h_k(p)}{p^k}\right).
$$

**Discrepancy**: In each local factor of $\phi_{\{1, 2\}}(n)$ from Theorem 0.9,
$$
1 - \frac{1}{p} - \frac{p - 1}{p^2} + (p - 1)\frac{h_k(p)}{p^k}
= \left(1 - \frac{1}{p}\right)^2 + \left(1 - \frac{1}{p}\right)\frac{h_k(p)}{p^{k-1}}
= \left(1 - \frac{1}{p}\right)\left(1 - \frac{1}{p} + \frac{h_k(p)}{p^{k-1}}\right).
$$
Dividing by $\varphi(n) = n \prod_{p \mid n} (1 - 1/p)$ cancels $(1 - 1/p)$ and leaves $1 - 1/p + h_k(p)/p^{k-1}$ rather than $1/p - 1/p^2 + h_k(p)/p^k$.

**Counterexamples**: For prime $n = 3$ and $m = 1$, both `hFactor` and the printed odd-$k$ expression coincide, yet the unamended formula gives fractional or mis-scaled values:
- At $(k, m, n) = (2, 1, 3)$, $h_2(3) = -1$ and the true count is $1$, whereas the printed formula gives $3(1/3 - 1/9 - 1/9) = 1/3$ (`Papers.arxiv_2511_19502.erratum_four_counterexample_k2_n3` in `RestrictedLinearCongruence.lean`).
- At $(k, m, n) = (3, 1, 3)$, $h_3(3) = 0$ and the true count is $6$, whereas the printed formula gives $9(1/3 - 1/9) = 2$ (`Papers.arxiv_2511_19502.erratum_four_counterexample_k3_n3` in `RestrictedLinearCongruence.lean`).

**Amended statement**: For $k \ge 2$, odd $n$, and $\gcd(m, n) = 1$,
$$
g_k(m, n) = n^{k-1} \prod_{p \mid n} \left(1 - \frac{1}{p} + \frac{h_k(p)}{p^{k-1}}\right),
$$
proved in `RestrictedLinearCongruence.lean` as `Papers.arxiv_2511_19502.restrictedLinearCongCount_ones_two_odd`.

### 5. Minor Typographical and Domain Notes

- **Proof of Theorem 0.10 (`main.tex:433–435`)**: The proof text describes scaling the coefficient tuple $(a_1, \dots, a_k)$ by $r^{-1}$, whereas the identity $g_k(b, n) = g_k(\gcd(b, n), n)$ requires scaling the solution tuple $\mathbf{x}$ by a unit lift $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ satisfying $b \equiv u \cdot \gcd(b, n) \pmod n$ (since $f_i$ are homogeneous in $\mathbf{x}$). The formalization (`restrictedLinearCongCount_eq_gcd` in `RestrictedLinearCongruence.lean`) establishes this via unit lifting (`zmod_intCast_eq_unit_mul_gcd`) and scaling $\mathbf{x}$.
- **Variable count in Lemma 0.3 (`main.tex:291`)**: The phrase "in $\mathbb{F}_p^n$" is a minor typo for $\mathbb{F}_p^k$; the formalization (`card_dotProduct_mulVec_eq_zmod`) uses `Fin k → ZMod p`.
- **Standard positivity and index-set guards**: Results involving $0^k$ in Euler products at $n = 0$ require $k > 0$ (`cast_weakTotient_eq_mul_prod`, `cast_strongTotient_eq_mul_prod`, `strongTotient_one_k_eq_mul_prod`); single-residue mod-4 binomial sums and $2^l$ formulas require $k > 0$ (and $l > 0$ for $\varphi(2^l)$); and Theorem 0.7 on index sets $J$ requires $J \subseteq \{0, \dots, k\}$ so that $j \mapsto e_j$ is injective on $J$ (`strongTotient_prime_pow_eq_sum_weakTotient`). Conversely, Theorem 0.4 (`esymmZeroCount_insert_self`) holds without assuming $J \neq \emptyset$, and the $\{2, k\}$ and $\{1, 2, k\}$ inclusion–exclusion prime recurrences hold for all primes including $p = 2$.

## Source & Attribution

- **Title**: *Some Generalizations of Totient Function with Elementary Symmetric Sums*
- **Author(s)**: Udvas Acharjee, N. Uday Kiran
- **Copyright**: Copyright © 2025 Udvas Acharjee, N. Uday Kiran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19502 (`arXiv:2511.19502v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, lemmas, propositions, theorems, corollaries, and examples in `main.tex` (`arXiv:2511.19502`, lines 99–497). No external axioms or unproven conjectures are assumed; every declaration compiles under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib's elementary symmetric polynomials `MvPolynomial.esymm`, finite-field quadratic character machinery, and general multivariate polynomial totients and Menon identities (`PaperLib.NumberTheory.ModularRoots.PolynomialTotient` and `PaperLib.NumberTheory.ArithmeticFunction.GeneralizedMenon`).

In four compiled statements in `arXiv:2511.19502`, literal evaluation reveals mathematical discrepancies; compiling counterexamples on canonical integer-polynomial / finite-field carriers and proved repairs are documented in `## Formalization Notes` alongside routine positivity/subset domain clarifications.

## Module Architecture

- [`Papers.arxiv_2511_19502`](Papers/arxiv_2511_19502/): umbrella module re-exporting all five paper submodules.
- [`QuadricSymmetric.lean`](Papers/arxiv_2511_19502/QuadricSymmetric.lean): nondegenerate quadratic-form solution counts over $\mathbb{Z}/p\mathbb{Z}$ for odd primes $p$ (`card_dotProduct_mulVec_eq_zmod_odd`, `card_dotProduct_mulVec_eq_zmod_even`, `card_dotProduct_mulVec_eq_zmod`), constant-diagonal matrix determinants (`det_const_diag_offDiag`), and odd-prime root counts $N_k(\{2\}, p)$ and $N_k(\{1, 2\}, p)$ including degenerate rank reductions via coordinate-shift invariance.
- [`ModTwoFilter.lean`](Papers/arxiv_2511_19502/ModTwoFilter.lean): canonical specializations `symmSystem`, `weakTotient`, `strongTotient`, `esymmZeroCount`, and `esymmUnionCount`; mod-4 roots-of-unity binomial filters; binary evaluation $e_l(x) \equiv \binom{j}{l} \pmod 2$ and Lucas's bitwise AND criterion (`even_choose_iff_land_ne`, `esymmZeroCount_singleton_two_eq_sum_land`); mod-2 root counts for $\{2\}$, $\{1, 2\}$, $\{3\}$, $\{2, k\}$, and $\{1, 2, k\}$; and the exact $n = 2^l$ formula for $\phi_{\{1, 2\}}(2^l)$ (`strongTotient_one_two_two_pow`).
- [`WeakSymmetricTotient.lean`](Papers/arxiv_2511_19502/WeakSymmetricTotient.lean): Euler product formulas for $\varphi_{\{2\}}(n)$ and $\varphi_{\{1, 2\}}(n)$, inclusion–exclusion recurrence for $N_k(J \cup \{k\}, p)$ (`esymmZeroCount_insert_self`), explicit Euler products for $\varphi_{\{2, k\}}(n)$ and $\varphi_{\{1, 2, k\}}(n)$ ($k > 2$), and compiling counterexamples at $(k, p) = (3, 2)$ (`erratum_two_k_mod_two_counterexample`, `erratum_one_two_k_mod_two_counterexample`).
- [`StrongSymmetricTotient.lean`](Papers/arxiv_2511_19502/StrongSymmetricTotient.lean): prime-power inclusion–exclusion relations between $\phi_J(p^r)$ and $\varphi_J(p^r)$, unit-scaling invariance and $\varphi(n) \mid \phi_J(n)$ for $1 \in J$, generalized Menon's identity (`strongTotient_menon_identity` and variants), index-reflection symmetry $\phi_{\{i, k\}}(n) = \phi_{\{k - i, k\}}(n)$ (`strongTotient_pair_symm`), Tóth's product formulas for $\phi_{\{1, k\}}(n)$ and $\phi_{\{k - 1, k\}}(n)$, repaired odd-$n$ Euler product for $\phi_{\{1, 2\}}(n)$ (`strongTotient_one_two_odd`), and counterexamples at $(k, n) = (7, 15)$ and $(13, 3)$ (`erratum_three_counterexample_k7_n15`, `erratum_three_counterexample_k13_n3`).
- [`RestrictedLinearCongruence.lean`](Papers/arxiv_2511_19502/RestrictedLinearCongruence.lean): homogeneous restricted linear congruence count `restrictedLinearCongCount`, GCD reduction $g_k(b, n) = g_k(\gcd(b, n), n)$ (`restrictedLinearCongCount_eq_gcd`), quotient identity $g_k(b, n) = \phi_{F \cup \{a \cdot X\}}(n) / \varphi(n)$ for $\gcd(b, n) = 1$ (`cast_restrictedLinearCongCount_eq_div_totient`), repaired odd-$n$ and exact $2^l$ formulas for $e_2$-restricted unit-coefficient congruences, counterexamples at $(k, m, n) = (2, 1, 3)$ and $(3, 1, 3)$ (`erratum_four_counterexample_k2_n3`, `erratum_four_counterexample_k3_n3`), and composite/power-of-two evaluation witnesses at $(k, m, n) = (3, 7, 15)$ and $(4, 5, 8)$.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Equations (5) and (6) | `weakTotient`, `strongTotient`, `esymmZeroCount`, `esymmUnionCount` |
| Lemma 0.3 | `card_dotProduct_mulVec_eq_zmod_odd`, `card_dotProduct_mulVec_eq_zmod_even`, `card_dotProduct_mulVec_eq_zmod` |
| Theorem 0.1 | `weakTotient_two_eq_mul_prod`, `esymmZeroCount_two_odd_prime`, `esymmZeroCount_two_two`, `weakTotient_two_explicit`, `weakTotient_two_odd` |
| Theorem 0.2 | `weakTotient_one_two_eq_mul_prod`, `esymmZeroCount_one_two_odd_prime`, `esymmZeroCount_one_two_two`, `weakTotient_one_two_explicit`, `weakTotient_one_two_odd` |
| Theorem 0.4 | `esymmZeroCount_insert_self` |
| Corollary 0.5 (see `## Formalization Notes` §1) | `esymmZeroCount_two_k_odd_prime`, `esymmZeroCount_two_k_two`, `weakTotient_two_k_explicit` |
| Corollary 0.6 (see `## Formalization Notes` §2) | `esymmZeroCount_one_two_k_odd_prime`, `esymmZeroCount_one_two_k_two`, `weakTotient_one_two_k_explicit` |
| Theorem 0.7 | `strongTotient_prime_pow_eq_sum_weakTotient`, `weakTotient_prime_pow_eq_sum_strongTotient` |
| Theorem 0.8 (Menon's identity, `1 ∈ J`) | `strongTotient_menon_identity_commRing`, `strongTotient_menon_identity`, `strongTotient_menon_identity_val`, `strongTotient_menon_identity_arith` |
| Section 3 duality & Tóth's formula | `strongTotient_pair_symm`, `strongTotient_one_k_eq_mul_prod`, `strongTotient_pred_k_eq_mul_prod` |
| Theorem 0.9 (see `## Formalization Notes` §3) | `hFactor`, `strongTotient_one_two_odd`, `strongTotient_one_two_two_pow`, `strongTotient_one_two_odd_and_two_pow` |
| Equation (8), Theorem 0.10 | `linearForm`, `restrictedLinearCongCount`, `restrictedLinearCongCount_eq_gcd` |
| Theorem 0.11 | `restrictedLinearCongCount_mul_totient`, `restrictedLinearCongCount_eq_div_totient`, `cast_restrictedLinearCongCount_eq_div_totient` |
| Section 4 Example 1 (see `## Formalization Notes` §4) | `restrictedLinearCongCount_ones_two_eq_div_totient`, `restrictedLinearCongCount_ones_two_odd`, `restrictedLinearCongCount_ones_two_two_pow` |
| Section 4 Lucas remark & Example 2 (`l = 3`) | `esymm_eval₂_zmod_two`, `even_choose_iff_land_ne`, `esymmZeroCount_singleton_two_eq_sum_land`, `esymmZeroCount_three_two` |
