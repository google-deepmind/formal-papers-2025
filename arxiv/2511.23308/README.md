# On a Kind of Generalized Multi-Harmonic Sums (`arXiv:2511.23308v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jiaqi Wang and Rong Ma**, *"On a kind of generalized multi-harmonic sums"* (`arXiv:2511.23308v2`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing **Jiaqi Wang and Rong Ma**, *"On a kind of generalized multi-harmonic sums"* (`arXiv:2511.23308v2`, `main__3_.tex`), together with the corresponding Lean counterexamples and amended statements in `namespace Papers.arxiv_2511_23308`.

---

### 1. Theorems 1 and 2 (`main__3_.tex`, Eqs. (1.7)–(1.8), lines 252–272; Section 3, lines 527–591): Multi-prime inclusion-exclusion intersections for $n \ge 3$

#### Source statement
For $n \ge 1$, distinct odd primes $p_1, \dots, p_n$, and positive integers $r_1, \dots, r_n \ge 1$, Theorem 2 (Eq. (1.8); Theorem 1 is the $r_1 = \cdots = r_n = 1$ specialization in Eq. (1.7)) writes the congruence modulo $p_1^{r_1}$ for
$$Z(p_1^{r_1} \cdots p_n^{r_n}) = \sum_{\substack{i + j + k = p_1^{r_1} \cdots p_n^{r_n} \\ (ijk, p_1 \cdots p_n) = 1}} \frac{1}{ijk}$$
as an alternating sum over subsets $\{j_1, \dots, j_k\} \subseteq \{2, \dots, n\}$ in which each $k$-element subset is weighted by the single-modulus expressions
$$\frac{2}{(p_{j_1} \cdots p_{j_k})^4} \quad \text{and} \quad \frac{2 (p_{j_1} \cdots p_{j_k})^2 + 1}{3 (p_{j_1} \cdots p_{j_k})^3},$$
corresponding to $\psi\!\left(\prod_{j \in s} p_j\right)$ where $\psi(q) = \frac{2q^2 + 1}{q^3} - \frac{2}{q^4}$.

#### Note
At a single auxiliary prime $q \mid N$, a triple $(i, j, k)$ with $i + j + k = N$ fails to have $\gcd(ijk, q) = 1$ in four ways: $q \mid i$ only, $q \mid j$ only, $q \mid k$ only, or $q \mid \gcd(i, j, k)$. When $n \ge 3$ and two distinct primes $p_r, p_s \in \{p_2, \dots, p_n\}$ are sieved simultaneously, cross-coordinate intersections such as $p_r \mid i$ and $p_s \mid j$ (with $p_r p_s \nmid i$) occur in addition to single-coordinate divisibility by $p_r p_s$. Carrying out the five-choice inclusion-exclusion product over all $q \in \{p_2, \dots, p_n\}$ yields the multiplicative factor
$$\prod_{i=2}^n (1 - \psi(p_i)) = \prod_{i=2}^n \left(1 - \frac{2}{p_i}\right)\left(1 - \frac{1}{p_i^3}\right) = 1 + \sum_{\emptyset \neq s \subseteq \{2, \dots, n\}} (-1)^{\lvert s \rvert} \prod_{i \in s} \psi(p_i),$$
rather than $1 + \sum_{\emptyset \neq s \subseteq \{2, \dots, n\}} (-1)^{\lvert s \rvert} \psi\!\left(\prod_{i \in s} p_i\right)$.

When $n \le 2$, every nonempty subset $s \subseteq \{2, \dots, n\}$ has $\lvert s \rvert = 1$, so $\prod_{i \in s} \psi(p_i) = \psi\!\left(\prod_{i \in s} p_i\right)$ and the printed formulas agree with the multiplicative sieve expression (`theorem_one_paper_agree_of_le_two`, `theorem_two_paper_agree_of_le_two`); in particular, Corollaries 1 and 2 hold verbatim as stated. When $n = 3$ and $(p_1, p_2, p_3) = (5, 3, 7)$, the multiplicative product vanishes modulo $5$ because $1 - \frac{2}{7} = \frac{5}{7}$ at $p_3 = 7$ supplies a factor of $5$ (while at $p_2 = 3$ we have $1 - \frac{1}{3^3} = \frac{26}{27}$), giving $Z(105) \equiv -\frac{4940}{3087} \equiv 0 \pmod{5}$ and $Z(525) \equiv -\frac{24700}{3087} \equiv 0 \pmod{25}$, whereas the printed right-hand side is nonzero modulo $5$ (and modulo $25$) under all three combinatorial interpretations of the printed sum over $j_1, \dots, j_k$:
- unordered nonempty subsets (`paperSubsetRhs`): $-\frac{8332}{9261} \equiv 3 \pmod{5}$ and $-\frac{41660}{9261} \equiv 15 \pmod{25}$;
- ordered tuples up to $k < n - 1$ with a single full-product term at $k = n - 1$ (`paperOrderedRhs`): $-\frac{8332}{9261} \equiv 3 \pmod{5}$ and $-\frac{41660}{9261} \equiv 15 \pmod{25}$;
- ordered distinct tuples for all $1 \le k \le n - 1$, weighting size-$k$ subsets by $k!$ (`paperFullOrderedRhs`): $-\frac{43537}{27783} \equiv 1 \pmod{5}$ and $-\frac{217685}{27783} \equiv 5 \pmod{25}$.

#### Counterexamples and repaired Lean declarations
- Counterexamples: `Papers.arxiv_2511_23308.theorem_one_paper_counterexample` and `Papers.arxiv_2511_23308.theorem_two_paper_counterexample` (`MainTheorems.lean`).
- Repaired general theorems (valid for all $n \ge 1$ and all distinct odd primes $p_1, \dots, p_n$, including $p_1 = 3$): `Papers.arxiv_2511_23308.theorem_one_repaired`, `Papers.arxiv_2511_23308.theorem_one_subset_repaired`, `Papers.arxiv_2511_23308.theorem_two_repaired`, and `Papers.arxiv_2511_23308.theorem_two_subset_repaired` (`MainTheorems.lean`).

---

### 2. Lemmas 2.3 and 2.5 (`main__3_.tex`, Section 2, lines 410–449 and 490–522): Boundary prime $p = 3$ for $\alpha \ge 2$

#### Source statement
Lemmas 2.3 and 2.5 state that for any odd prime $p$, positive integers $n, m$ coprime to $p$, and any integer $\alpha \ge 2$,
$$S(m, n p^\alpha; p) \equiv n p^{\alpha - 1} m^2 B_{p - 3} \pmod{p^\alpha}, \qquad
  T(m, n p^\alpha; p) \equiv n \frac{m^3 - m}{3m} p^{\alpha - 1} B_{p - 3} \pmod{p^\alpha}.$$

#### Note
In the inductive step from $\alpha$ to $\alpha + 1$, the proofs of Lemma 2.3 (lines 440–445) and Lemma 2.5 (lines 515–520) cancel quadratic residue sums modulo $p^{\alpha + 1}$ using
$$\sum_{t=0}^{p-1} t^2 \equiv 0 \pmod{p} \quad \text{and} \quad \sum_{t=1}^{p-1} \binom{t}{2} \equiv 0 \pmod{p}.$$
Both congruences hold for every prime $p \ge 5$ (`zmod_sum_range_sq_eq_zero` and `zmod_sum_range_choose_two_eq_zero`), since $p \nmid 6$, but fail at $p = 3$, where $0^2 + 1^2 + 2^2 = 5 \equiv 2 \not\equiv 0 \pmod{3}$ and $\binom{1}{2} + \binom{2}{2} = 1 \not\equiv 0 \pmod{3}$. At $p = 3, \alpha = 2, n = 1$ ($\gcd(1, 3) = 1$):
- For $m = 1$ ($\gcd(1, 3) = 1$), $S(1, 9; 3) = \frac{152487}{313600} \equiv 0 \pmod{9}$, whereas $1 \cdot 3^1 \cdot 1^2 \cdot B_0 = 3 \not\equiv 0 \pmod{9}$.
- For $m = 2$ ($\gcd(2, 3) = 1$), $T(2, 9; 3) = \frac{17609841}{44844800} \equiv 0 \pmod{9}$, whereas $1 \cdot \frac{8 - 2}{6} \cdot 3^1 \cdot B_0 = 3 \not\equiv 0 \pmod{9}$.

Note that for $\alpha = 1$, Lemma 2.2 (`sSum_modEq_bernoulli`) and the Note after Lemma 2.4, Eq. (2.12) (`tSum_modEq_bernoulli`) hold for all odd primes $p \ge 3$ including $p = 3$; moreover, the triple-sum prime-power lift `divZSum_prime_pow_eq_mul_base` (`TripleLift.lean`) holds for $p_1 = 3$ as well because symmetric triple inversion cancels the quadratic error without requiring $p_1 \ge 5$, so Theorems 1–2 and Corollaries 1–2 remain valid at $p_1 = 3$.

#### Counterexamples and repaired Lean declarations
- Counterexamples: `Papers.arxiv_2511_23308.sSum_three_nine_counterexample` and `Papers.arxiv_2511_23308.tSum_three_nine_counterexample` (`DoubleHarmonicLift.lean`).
- Repaired general theorems (for all primes $p \ge 5$ and $\alpha \ge 1$): `Papers.arxiv_2511_23308.sSum_pow_modEq_bernoulli` (`DoubleHarmonicLift.lean`) and `Papers.arxiv_2511_23308.tSum_pow_modEq_bernoulli` (`Floor.lean`).

---

### 3. Lemma 2.4 (`main__3_.tex`, Section 2, lines 451–484): $k = 0$ branch

#### Source statement
For an odd prime $p$, positive integers $n, m$ coprime to $p$ ($\gcd(n, p) = \gcd(m, p) = 1$), and an integer $k \ge 0$ ($k = 0$ or $1 \le k \le p - 2$), Lemma 2.4 states in its $k = 0$ branch that
$$\sum_{\substack{a = 1 \\ (a, p) = 1}}^{np - 1} \left\lfloor \frac{am}{p} \right\rfloor \equiv -\frac{m + 1}{2} n \pmod{p}.$$

#### Note
Writing $a = b + t p$ with $0 \le t < n$ and $1 \le b \le p - 1$ gives $\left\lfloor \frac{(b + t p) m}{p} \right\rfloor = t m + \left\lfloor \frac{b m}{p} \right\rfloor$. Since $\sum_{b=1}^{p-1} \left\lfloor \frac{b m}{p} \right\rfloor = \frac{(p - 1)(m - 1)}{2}$ for $\gcd(m, p) = 1$, summing over $0 \le t < n$ yields
$$\sum_{t=0}^{n-1} \left((p - 1) t m + \frac{(p - 1)(m - 1)}{2}\right) = (p - 1) \frac{n (n - 1)}{2} m + n \frac{(p - 1)(m - 1)}{2} \equiv -\frac{n(m - 1) + n(n - 1)m}{2} \pmod{p}.$$
Even at $n = 1, m = 1, p = 5$, every summand $\left\lfloor \frac{a}{5} \right\rfloor$ ($1 \le a \le 4$) is $0$, so the left-hand side equals $0$, whereas $-\frac{1 + 1}{2} \cdot 1 = -1 \equiv 4 \not\equiv 0 \pmod{5}$. The remaining branches of Lemma 2.4 ($1 \le k \le p - 2$ for $k$ even and $k$ odd, including the $k = 3$ case used in Eq. (2.12) and Lemma 2.5) hold as stated.

#### Counterexample and repaired Lean declarations
- Counterexample: `Papers.arxiv_2511_23308.coprimeFloorHarmonic_zero_counterexample` (`Floor.lean`).
- Repaired $k = 0$ theorem: `Papers.arxiv_2511_23308.coprimeFloorHarmonic_zero_modEq` (`Floor.lean`), alongside the unchanged $1 \le k \le p - 2$ branches `coprimeFloorHarmonic_even_modEq_zero` and `coprimeFloorHarmonic_odd_modEq` (`Floor.lean`).

---

### 4. Section 1 (`main__3_.tex`, line 300): Bound-variable typo in the definition of $T(m, n; p)$

In Section 1 (`main__3_.tex`, line 300), the display defining $T(m, n; p)$ prints the inner congruence condition as $i \equiv sm \pmod{p}$, where the outer summation variable is $a$. In `tSum` (`Defs.lean`), we formalize the intended condition $i \equiv am \pmod{p}$ from Lemma 2.5 (`main__3_.tex`, line 498).

## Source & Attribution

- **Title**: *On a kind of generalized multi-harmonic sums*
- **Author(s)**: Jiaqi Wang, Rong Ma
- **Copyright**: Copyright © 2025 Jiaqi Wang, Rong Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23308 (`arXiv:2511.23308v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, auxiliary lemmas, main theorems, and corollaries of `arXiv:2511.23308v2` (`main__3_.tex`) are formalized inside `namespace Papers.arxiv_2511_23308` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

Rational $p$-adic congruences modulo $p_1$ and $p_1^{r_1}$ are stated on the shared carriers `Rat.IsModIntegral`, `Rat.QModEq`, and `Rat.zmodOf` from `PaperLib.NumberTheory.Supercongruence.Wolstenholme`, together with `bernoulli`, `Int.floor`, and `ZMod` from `Mathlib`.

Three statement discrepancies in `arXiv:2511.23308v2` (the $k = 0$ branch of Lemma 2.4, the boundary prime $p = 3$ for $\alpha \ge 2$ in Lemmas 2.3 and 2.5, and the multi-prime intersection terms for $n \ge 3$ in Theorems 1 and 2) are accompanied by compiling counterexamples and sharp general repairs; see `## Formalization Notes` for details.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2511_23308/Defs.lean) | Multi-harmonic sum `zSum` (Eq. (1.6)), auxiliary sums `sSum` and `tSum`, power-harmonic and floor-harmonic sums `coprimePowerHarmonic` and `coprimeFloorHarmonic`, inclusion-exclusion right-hand sides (`sieveRhs`, `sieveSquarefreeRhs`, `sieveSubsetRhs`, `paperSubsetRhs`, `paperOrderedRhs`, `paperFullOrderedRhs`), Bernoulli $p$-integrality, and all four branches of Lemma 2.1 (`coprimePowerHarmonic_modEq`). |
| [`DoubleHarmonic.lean`](Papers/arxiv_2511_23308/DoubleHarmonic.lean) | Mod-$p$ evaluation of $S(m, np; p)$ (Lemma 2.2, `sSum_modEq_bernoulli`) and $Z(p)$ (`zSum_prime_modEq_bernoulli`) for all odd primes $p \ge 3$. |
| [`DoubleHarmonicLift.lean`](Papers/arxiv_2511_23308/DoubleHarmonicLift.lean) | `ZMod (p ^ α)` block-splitting and Taylor-inverse helpers, prime-power evaluation of $S(m, n p^\alpha; p)$ modulo $p^\alpha$ for primes $p \ge 5$ (Lemma 2.3, `sSum_pow_modEq_bernoulli`), and $p = 3, \alpha = 2$ counterexamples (`sSum_three_nine_counterexample`, `tSum_three_nine_counterexample`). |
| [`Floor.lean`](Papers/arxiv_2511_23308/Floor.lean) | Mod-$p$ evaluation of floor-weighted power-harmonic sums (Lemma 2.4: `coprimeFloorHarmonic_zero_modEq`, `coprimeFloorHarmonic_even_modEq_zero`, `coprimeFloorHarmonic_odd_modEq`, and `coprimeFloorHarmonic_zero_counterexample`), mod-$p$ evaluation of $T(m, np; p)$ (Note after Lemma 2.4, Eq. (2.12), `tSum_modEq_bernoulli`), and mod-$p^\alpha$ evaluation of $T(m, n p^\alpha; p)$ for $p \ge 5$ (Lemma 2.5, `tSum_pow_modEq_bernoulli`). |
| [`TripleLift.lean`](Papers/arxiv_2511_23308/TripleLift.lean) | Divisibility-restricted triple sums `divZSum` and prime-power lifting modulo $p_1^{r_1}$ for all odd primes $p_1 \ge 3$ (`divZSum_prime_pow_lift`, `divZSum_prime_pow_eq_mul_base`). |
| [`DiophantineCount.lean`](Papers/arxiv_2511_23308/DiophantineCount.lean) | Exact residue-fiber counting identities for $d_1 a + d_2 b + d_3 c = Q d_1 d_2 d_3 - m$ (`two_mul_countAbcZ_sub_eq`, `countAbcZ_mul_sub_eq`). |
| [`WeightedTriples.lean`](Papers/arxiv_2511_23308/WeightedTriples.lean) | Mod-$p_1$ and mod-$p_1^{r_1}$ Bernoulli congruences for pairwise-coprime weighted triple sums (`divZSum_prime_modEq_bernoulli`, `divZSum_pow_modEq_bernoulli`). |
| [`InclusionExclusion.lean`](Papers/arxiv_2511_23308/InclusionExclusion.lean) | Section 3 five-choice inclusion-exclusion sieve (`prod_localSieveFactor_eq_triple_sum`, `sieve_exact_zSum`), single-prime `S - T` reduction (`restrictedZSum_sub_sieve_two_prime`, `section_three_st_bridge`), and direct two-prime congruence proof via Lemmas 2.3 and 2.5 (`corollary_two_via_st_bridge`). |
| [`MainTheorems.lean`](Papers/arxiv_2511_23308/MainTheorems.lean) | Amended Theorems 1 and 2 (`theorem_one_repaired`, `theorem_one_subset_repaired`, `theorem_two_repaired`, `theorem_two_subset_repaired`), literal $n \le 2$ agreements (`theorem_one_paper_agree_of_le_two`, `theorem_two_paper_agree_of_le_two`), $n = 3$ counterexamples (`theorem_one_paper_counterexample`, `theorem_two_paper_counterexample`), Corollaries 1 and 2 and Zhao's congruence (`corollary_one`, `corollary_two`, `zhao_congruence`), and composite non-vacuity witnesses. |

## Source-to-Lean Correspondence

| Source item (`main__3_.tex`) | Lean declaration(s) |
|:--- |:--- |
| Eq. (1.1), Zhao's congruence | `zhao_congruence`, `zSum_prime_modEq_bernoulli` |
| Eq. (1.6), definition of $Z(n)$ | `zTriples`, `zSum` |
| Theorem 1, Eq. (1.7) | `theorem_one_repaired`, `theorem_one_subset_repaired`, `theorem_one_paper_agree_of_le_two`, `theorem_one_paper_counterexample` |
| Theorem 2, Eq. (1.8) | `theorem_two_repaired`, `theorem_two_subset_repaired`, `theorem_two_paper_agree_of_le_two`, `theorem_two_paper_counterexample` |
| Corollary 1, Eq. (1.9) | `corollary_one` |
| Corollary 2, Eq. (1.10) | `corollary_two`, `corollary_two_via_st_bridge` |
| Section 1 definitions of $S(m, n; p)$ and $T(m, n; p)$ | `sSum`, `tSum` |
| Lemma 2.1 | `coprimePowerHarmonic_odd_dvd_modEq`, `coprimePowerHarmonic_odd_not_dvd_or_dvd_modEq`, `coprimePowerHarmonic_even_dvd_modEq`, `coprimePowerHarmonic_even_not_dvd_modEq`, `coprimePowerHarmonic_modEq` |
| Lemma 2.2 | `sSum_modEq_bernoulli` |
| Lemma 2.3 | `sSum_pow_modEq_bernoulli`, `sSum_three_nine_counterexample` |
| Lemma 2.4 | `coprimeFloorHarmonic_zero_modEq`, `coprimeFloorHarmonic_even_modEq_zero`, `coprimeFloorHarmonic_odd_modEq`, `coprimeFloorHarmonic_zero_counterexample` |
| Note after Lemma 2.4, Eq. (2.12) | `tSum_modEq_bernoulli` |
| Lemma 2.5 | `tSum_pow_modEq_bernoulli`, `tSum_three_nine_counterexample` |
| Section 3, Eqs. (3.1)–(3.3) | `sieve_exact_zSum`, `prod_localSieveFactor_eq_triple_sum`, `restrictedZSum_sub_sieve_two_prime`, `section_three_st_bridge`, `corollary_two_via_st_bridge` |
