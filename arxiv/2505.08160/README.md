# On Near Superperfect Numbers, the Goormaghtigh Conjecture, and Mertens' Theorem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint by Satvik Beri and Joshua Zelinsky (`arXiv:2505.08160v2`).

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips encountered while formalizing Satvik Beri and Joshua Zelinsky, *"On near superperfect numbers, the Goormaghtigh conjecture, and Mertens' theorem"* (`arXiv:2505.08160v2`, `main.tex`), together with the corresponding compiling Lean 4 counterexamples and amended statements. All environment numbers follow the compiled LaTeX numbering of `main.tex`, where `theorem`, `lemma`, `corollary`, `proposition`, `observation`, `conjecture`, and `question` share a single `[theorem]` counter.

---

### 1. Section 3, Definition of $Q$ (`main.tex` line 303) and Lemmas 25 & 28 (`main.tex` lines 330, 358)

- **Source location**: `arXiv:2505.08160v2`, Section 3, `main.tex` lines 301–303, Lemma 25 (line 330), and Lemma 28 (line 358).
- **Note**: On line 301, the text recalls *deficient-perfect* numbers ($2n - d = \sigma(n)$ for a positive divisor $d \mid n$) by analogy and defines *deficient superperfect* numbers ($2n - d = \sigma(\sigma(n))$ for a positive divisor $d \mid n$). Two lines later (line 303), $Q$ is written as *"the set of numbers which are either near superperfect or are deficient perfect"* rather than *"deficient superperfect"*. Under the literal union with deficient-perfect numbers (`IsNearSuperperfect n ∨ IsDeficientPerfect n`), Lemma 25 ($8 \parallel n$ and $n > 8 \implies n \notin Q$) and Lemma 28 ($2 \mid n$ and $5 \parallel n \implies n \notin Q$) do not hold:
  - $n = 136 = 8 \cdot 17$ satisfies $8 \parallel 136$ and $136 > 8$, while $\sigma(136) = 15 \cdot 18 = 270 = 2 \cdot 136 - 2$ with $2 \mid 136$, so $136$ is deficient-perfect.
  - $n = 10$ satisfies $2 \mid 10$ and $5 \parallel 10$, while $\sigma(10) = 18 = 2 \cdot 10 - 2$ with $2 \mid 10$, so $10$ is deficient-perfect.
- **Lean counterexamples**: `Papers.arxiv_2505_08160.counterexample_literal_q_lemma25_one_thirty_six` and `Papers.arxiv_2505_08160.counterexample_literal_q_lemma28_ten` in `Papers/arxiv_2505_08160/SearchPruning.lean`.
- **Formalized resolution**: Defining $Q$ as the intended union of near superperfect and deficient superperfect numbers (`Papers.arxiv_2505_08160.IsNearOrDeficientSuperperfect`, matching line 301 and the $\sigma(\sigma(n)) \le 3n$ proofs throughout Section 3) validates Proposition 21 and Lemmas 22–28 unconditionally (`Papers/arxiv_2505_08160/SearchPruning.lean`).

---

### 2. Section 2, Conjecture 7 — Exponent Bound in Goormaghtigh's Conjecture (`main.tex` lines 198–201)

- **Source location**: `arXiv:2505.08160v2`, Section 2, Conjecture 7 (`main.tex` lines 198–201).
- **Note**: Conjecture 7 states Goormaghtigh's conjecture for positive integers $x > y$ and $m, n \ge 2$ satisfying $\frac{x^m - 1}{x - 1} = \frac{y^n - 1}{y - 1}$. In addition to requiring $y \ge 2$ so the denominator $y - 1$ is nonzero, allowing $m = 2$ (instead of the classical restriction $m, n \ge 3$ of Goormaghtigh, *L'Intermédiaire des Mathématiciens* **24** (1917), 88) produces infinitely many non-sporadic solutions: for every $y \ge 2$ and $n \ge 3$, setting $x := \left(\sum_{j=0}^{n-1} y^j\right) - 1 > y$ yields $\frac{x^2 - 1}{x - 1} = x + 1 = \frac{y^n - 1}{y - 1}$ (for instance, $(x, y, m, n) = (6, 2, 2, 3)$ gives $7$).
- **Lean counterexamples**: `PaperLib.Nat.geom_sum_two_eq_geom_sum_sub_one` and `PaperLib.Nat.exists_repunit_eq_two_digits` in `PaperLib/NumberTheory/Diophantine/PalindromicDigits/Goormaghtigh.lean`.
- **Formalized resolution**: `PaperLib.Nat.IsGoormaghtighSolution` and `PaperLib.Nat.GoormaghtighConjecture` use the standard bounds $2 \le y < x$ and $3 \le m, n$. Because every prime-power exact divisor $p^a \parallel n$ of an odd Kalita–Saikia number has even $a \ge 2$ (hence repunit exponent $a + 1 \ge 3$), the paper's conditional deduction `Papers.arxiv_2505_08160.noOddKalitaSaikiaNearSuperperfect_of_goormaghtigh` (`main.tex` line 208) holds under this standard formulation without change.

---

### 3. Section 2, Evaluation of $KS(3)$ (`main.tex` line 185)

- **Source location**: `arXiv:2505.08160v2`, Section 2, `main.tex` line 185 (cf. line 167).
- **Note**: Line 185 states *"It is also the case that $a(3) > KS(3) = 5$."* With $P_1 = 2, P_2 = 3, P_3 = 5, \dots$ (as confirmed by $a(2) = 3$ and $KS(2) = 2$ on the same line), the $5$-factor product starting at $P_3 = 5$ ($P_3, \dots, P_7 = 5, 7, 11, 13, 17$) satisfies
  $$\prod_{r=3}^{7} \left(\frac{P_r}{P_r - 1} + \frac{1}{P_r^2}\right) = \frac{129}{100} \cdot \frac{349}{294} \cdot \frac{1341}{1210} \cdot \frac{2209}{2028} \cdot \frac{4929}{4624} < 2,$$
  as established by the authors themselves in the proof of Theorem 3 on `main.tex` line 167. Including the $6$-th prime $P_8 = 19$ brings the product above $2$, so $KS(3) = 6$ (while $a(3) = 7$, preserving the inequality $a(3) > KS(3)$).
- **Lean counterexample & sharp evaluation**: `Papers.arxiv_2505_08160.kalitaSaikiaFn_three_ne_five`, `Papers.arxiv_2505_08160.kalitaSaikiaFn_three` (`kalitaSaikiaFn 3 = 6`), `Papers.arxiv_2505_08160.nortonFn_three` (`nortonFn 3 = 7`), and `Papers.arxiv_2505_08160.kalitaSaikiaFn_three_lt_nortonFn_three` in `Papers/arxiv_2505_08160/OddKalitaSaikia.lean`.

---

### 4. Section 1, Condition $k \ge 1$ in Pollack–Shevelev's First Family (`main.tex` line 57)

- **Source location**: `arXiv:2505.08160v2`, Section 1, item 1 (`main.tex` line 57), summarizing Pollack and Shevelev (*J. Number Theory* **132** (2012), 3037–3046).
- **Note**: Item 1 lists the near-perfect family $2^{t-1}(2^t - 2^k - 1)$ with $2^t - 2^k - 1$ prime and omitted divisor $2^k$, omitting Pollack and Shevelev's condition $k \ge 1$ (equivalently $2^t - 2^k - 1 \neq 2$). At $k = 0, t = 2$, the factor $2^2 - 2^0 - 1 = 2$ is prime, yielding $n = 2^{2-1} \cdot 2 = 4$, for which $\sigma(4) = 7 \neq 2 \cdot 4 + 2^0 = 9$.
- **Lean counterexample & sharp characterization**: `Papers.arxiv_2505_08160.not_isKNearPerfectWith_pollack_shevelev_one_zero_two` and `Papers.arxiv_2505_08160.isKNearPerfectWith_pollack_shevelev_one_iff` (`IsKNearPerfectWith 1 {2 ^ k} (2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)) ↔ 0 < k` whenever $2^t - 2^k - 1$ is prime) in `Papers/arxiv_2505_08160/IntroTwoNearPerfect.lean`.

---

### 5. Minor Typographical Notes in Notation

- **Theorem 3 (`main.tex` line 100)**: *"if $k = 3$, $k + 3$ or $k = 5$"* is a typographical slip for *"if $k = 3$, $k = 4$, or $k = 5$"* (equivalently $k \le 5$, matching the proof on line 166); formalized as both `k ≤ 5` and `k = 3 ∨ k = 4 ∨ k = 5` in `Papers.arxiv_2505_08160.odd_nearSuperperfect_prime_sigma_three_le_and_first_eq_three` and `Papers.arxiv_2505_08160.odd_nearSuperperfect_prime_sigma_first_eq_three_of_mem`.
- **Product upper indices (`main.tex` lines 182, 228, 238)**: the upper product indices `n + a(n) - 1`, `n + KS_4 - 1`, and `n + KNS_\alpha - 1` in the displays defining $KS(n)$, $KS_4(n)$, and $KNS_{\alpha, c}(n)$ denote the respective candidate product lengths $n + KS(n) - 1$, $n + KS_4(n) - 1$, and $n + KNS_{\alpha, c}(n) - 1$, formalized uniformly via `Papers.arxiv_2505_08160.kalitaNortonSaikiaFn` in `Papers/arxiv_2505_08160/Defs.lean`.

## Source & Attribution

- **Title**: *On near superperfect numbers, the Goormaghtigh conjecture, and Mertens' theorem*
- **Authors**: Satvik Beri and Joshua Zelinsky
- **Source**: https://arxiv.org/abs/2505.08160 (formalized version: `arXiv:2505.08160v2`, May 2025)
- **Copyright**: Copyright © 2025 Satvik Beri and Joshua Zelinsky, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source paper is provided without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2505_08160/` (together with `README.md`) constitute an AI-generated formalization adapted from `arXiv:2505.08160v2`, translating the paper's mathematical definitions, statements, and proofs into Lean 4 (including explicit formalization notes recorded in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, proposition, and theorem in Sections 1–4 of `arXiv:2505.08160v2` (`main.tex`) is formalized:

1. **Formalized theorems and constructions**:
   - All core definitions, scoped decidability instances, well-definedness proofs for Norton's function $a(n)$ and the Kalita–Norton–Saikia functions $KS(n)$, $KS_4(n)$, and $KNS_{\alpha,c}(n)$ (via divergence of the prime Euler product), the OEIS A337343 multiplicative function $t(n)$, and concrete benchmarks (`8`, `21`, `512`, Mersenne primes, Kalita–Saikia numbers up to `1156`).
   - Section 1 introductory constructions and classifications: Pollack and Shevelev's three $1$-near-perfect families, Theorem 1 (classification of $2$-near-perfect numbers of the form $2^k p$ into four explicit divisor cases), and Theorem 2 (classification $2^k p^2 \in \{18, 36, 200\}$).
   - Section 2: Theorem 3 ($k \ge 3$ and $k \le 5 \implies p_1 = 3$ for odd Kalita–Saikia near superperfect numbers), Lemma 4 (modified abundancy inequality), exact evaluations $a(2) = 3$, $KS(2) = 2$, $a(3) = 7$, $KS(3) = 6$, $KS_4(2) = a(2)$, and $KS_4(3) = a(3)$, squareness of $\sigma(n)$, prime-power divisor-sum collisions, Theorem 9 (`odd_kalitaSaikia_nearSuperperfect_four_le_factorization`, `odd_kalitaSaikia_nearSuperperfect_pow_four_dvd`), Lemma 10 (fourth-power modified abundancy bound), and Proposition 11 (`odd_kalitaSaikia_nearSuperperfect_seven_le_card_primeFactors_of_not_three_dvd`, applying P. Yuan's 2005 classification of the $m = 3$ Goormaghtigh equation for odd right exponent from `PaperLib.NumberTheory.Diophantine.PalindromicDigits.Goormaghtigh`).
   - Section 3 algorithmic search-pruning exclusions and bounds for near and deficient superperfect numbers: Proposition 21 and Lemmas 22–28 (including Lemma 27, $\sigma(n) \le 3n - \frac{\sqrt{12n + 1} - 1}{2}$ for near superperfect numbers).
   - Section 2 (Lemmas 15–16, Proposition 17) and Section 4 (Proposition 30) asymptotic density theorems: natural density $1$ for $\{n : m! \mid \sigma(n)\}$ and $\{n : \sigma(\sigma(n)) > C\sigma(n)\}$ ($C > 0$), and natural density $0$ for near superperfect numbers, deficient superperfect numbers, Type II near and deficient superperfect numbers (and arbitrary integer divisors $d \mid \sigma(n)$), $k$-near superperfect numbers (Type I and Type II), and $a$-$b$ hybrid superperfect sets $S_{a,b}$.
2. **Conditional open-conjecture theorem**:
   - Following `main.tex` line 208, `Papers.arxiv_2505_08160.noOddKalitaSaikiaNearSuperperfect_of_goormaghtigh` proves `PaperLib.Nat.GoormaghtighConjecture → Papers.arxiv_2505_08160.NoOddKalitaSaikiaNearSuperperfectConjecture` (Conjecture 7 $\implies$ Conjecture 8) under standard Lean axioms alone, taking Goormaghtigh's conjecture as an explicit `Prop` hypothesis.
3. **Empirical search & open questions**:
   - Open questions posed in the paper (Questions 5, 6, 12–14, 18–20, 29) and the external Julia search up to $113{,}615{,}306{,}752$ (`main.tex` line 361) are outside theorem scope; all concrete numerical lists and examples in the text are formally verified.

## Axioms

All declarations in `Papers/arxiv_2505_08160/` use only Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) plus a single audited `PaperLib` megatheorem:

- `LehmerSequence.biluHanrotVoutier_ge_five` (Bilu–Hanrot–Voutier primitive prime divisor theorem for Lehmer sequences, declared in `PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutier`), used transitively through `PaperLib.Nat.yuan_goormaghtigh_three` / `PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_three_le` (Yuan 2005, cited on `main.tex` line 210) in the proofs of Theorem 9 (`odd_kalitaSaikia_nearSuperperfect_four_le_factorization`, `odd_kalitaSaikia_nearSuperperfect_pow_four_dvd`) and Proposition 11 (`odd_kalitaSaikia_nearSuperperfect_seven_le_card_primeFactors_of_not_three_dvd`).

No `sorry`, `admit`, custom axioms, or compiler-trust axioms are used anywhere in the formalization. All other modules and theorems — including all four errata counterexamples and the conditional deduction Conjecture 7 $\implies$ Conjecture 8 — depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Module | Paper Coverage (`arXiv:2505.08160v2`) | Key Declarations (`Papers.arxiv_2505_08160.*` unless noted) |
|:--- |:--- |:--- |
| `PaperLib/NumberTheory/Diophantine/PalindromicDigits/Goormaghtigh.lean` | Reusable Goormaghtigh equation, Conjecture 7 (`GoormaghtighConjecture`), and Yuan's $m = 3$ theorem (cited in Section 2) | `PaperLib.Nat.IsGoormaghtighSolution`, `PaperLib.Nat.GoormaghtighConjecture`, `PaperLib.Nat.yuan_goormaghtigh_three`, `PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_three_le` |
| `Papers/arxiv_2505_08160/Defs.lean` | Core predicates, scoped decidability instances, Norton/KS/$KS_4$/KNS functions, OEIS A337343 function $t(n)$, Type II / $k$-near / hybrid definitions, and intro witnesses | `IsNearSuperperfect`, `IsDeficientSuperperfect`, `IsNearOrDeficientSuperperfect`, `IsKalitaSaikiaNumber`, `kalitaNortonSaikiaFn`, `oeisA337343Fn`, `hybridSuperperfectSet` |
| `Papers/arxiv_2505_08160/IntroTwoNearPerfect.lean` | Section 1: Pollack–Shevelev families and Theorems 1 & 2 ($2$-near-perfect numbers $2^k p$ and $2^k p^2$) | `isKNearPerfectWith_pollack_shevelev_one`, `IsTwoNearPerfectWith.two_pow_mul_prime_cases`, `IsTwoNearPerfectWith.two_pow_mul_prime_sq_mem` |
| `Papers/arxiv_2505_08160/OddKalitaSaikia.lean` | Sections 1–2: Theorem 3, Lemma 4, Norton/KS/$KS_4$ evaluations, Conjecture 7 $\implies$ Conjecture 8, Theorem 9, Lemma 10, Proposition 11, KS pairs, and OEIS A337343 checks | `odd_prime_sigma_div_le_prod`, `odd_nearSuperperfect_prime_sigma_three_le_and_first_eq_three`, `noOddKalitaSaikiaNearSuperperfect_of_goormaghtigh`, `odd_kalitaSaikia_nearSuperperfect_pow_four_dvd`, `odd_kalitaSaikia_nearSuperperfect_seven_le_card_primeFactors_of_not_three_dvd` |
| `Papers/arxiv_2505_08160/SearchPruning.lean` | Section 3: Proposition 21 and Lemmas 22–28 (algorithmic pruning criteria on $Q$ and near superperfect square-root bound) | `IsNearOrDeficientSuperperfect.exists_sigma_eq_two_pow_mul_odd_sq`, `IsNearOrDeficientSuperperfect.sigma_le_three_mul`, `IsNearSuperperfect.sigma_le_three_mul_sub_sqrt`, `not_isNearOrDeficientSuperperfect_of_two_dvd_of_isExactDivisor_five` |
| `Papers/arxiv_2505_08160/DensityAndTypeII.lean` | Section 2 (Lemmas 15–16, Proposition 17) & Section 4 (Type II benchmarks, Proposition 30, $k$-near superperfect & $S_{a,b}$ density zero) | `hasAsymptoticDensity_factorial_dvd_sigma`, `hasAsymptoticDensity_sigma_sigma_gt_mul_sigma`, `hasAsymptoticDensity_isNearSuperperfect_zero`, `hasAsymptoticDensity_exists_int_dvd_sigma_zero`, `hasAsymptoticDensity_hybridSuperperfectSet_zero` |

## Verification Commands

```bash
lake build --no-ansi
lake exe axioms --root Papers
lake exe runLinter --no-build
```
