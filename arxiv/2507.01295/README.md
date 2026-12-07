# The Length of the Repeating Decimal (`arXiv:2507.01295v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siqiong Yao and Akira Toyohara's preprint *"The length of the repeating decimal"* (`arXiv:2507.01295v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero additional axioms.

## Source & Attribution

- **Title**: *The length of the repeating decimal*
- **Author(s)**: Siqiong Yao, Akira Toyohara
- **Copyright**: Copyright © 2025 Siqiong Yao, Akira Toyohara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01295 (`arXiv:2507.01295v1`); arXiv math.NT (2025-07-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Repairs

All definitions, lemmas, main theorems (Theorems 2.1 and 2.2), worked numerical calculations (Section 4), and open-problem predicates (Section 5.2) from the compiled source (`LRD_adv.tex`, `arXiv:2507.01295v1`) are formalized under `namespace Papers.arxiv_2507_01295`, backed by general base-$b$ rational radix expansion foundations in `PaperLib.Data.Rat.RadixExpansion` and Artin primitive-root predicates in `PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic`.

Three compiled statements in `arXiv:2507.01295v1` require boundary repairs to hold as stated (each documented with compiling Lean counterexamples in [Formalization Notes](#formalization-notes)):

1. **Non-coprime denominators ($\gcd(p, 10) > 1$, including terminating primes $p \in \{2, 5\}$) in Lemma 2.1(1) and Eq. (2.2)**: Whenever $\gcd(p, 10) \neq 1$, $10^n \not\equiv 1 \pmod p$ for all $n \ge 1$, so the congruence set $A_p = \{n \ge 1 \mid 10^n \equiv 1 \pmod p\}$ is empty (`modTenOrderSet_eq_empty_of_not_coprime`). In particular, $p - 1 \notin A_p$ for $p \in \{2, 5\}$, and $l_p \neq \min A_p$ holds both for terminating primes $p \in \{2, 5\}$ and for non-terminating composites such as $p = 6$ ($1/6 = 0.1\overline{6}$, $l_6 = 1$, $A_6 = \emptyset$). We restrict $p - 1 \in A_p$ and $l_p = \min A_p$ to $p \neq 2, 5$ (more generally $\gcd(p, 10) = 1$ with $p > 0$), while proving $l_p \mid p - 1$ for all primes $p$.
2. **Terminating primes $p \in \{2, 5\}$ in Theorem 2.1**: For $p \in \{2, 5\}$, $1/p$ terminates with repetend $c_p = 0$ and cycle length $l_{p^n} = 1$ for all $n \ge 1$, so $c_p$ has no factorization $p^{m_p} k$ with $p \nmid k$, and no $m \in \mathbb{N}$ makes the piecewise formula hold for all $n \ge 1$. Theorem 2.1 is formalized with the sharp hypotheses $p \neq 2$, $p \neq 5$, and $n \ge 1$.
3. **Non-strict exponent bound in Lemma 3.2**: In $l_{p^n} = l_p \cdot p^m$ ($n \ge 1$), the strict bound $0 \le m < n - 1$ fails when $m = n - 1$ (e.g., at $n = 1$, or at $p = 7, n = 2$ where $l_{49} = 42 = 6 \cdot 7^1$). Lemma 3.2 is proved with the sharp bound $0 \le m \le n - 1$.

In addition, pairwise distinctness of prime factors in Theorem 2.2 (noted in Section 3's proof) and positive exponent conventions ($k \ge 1$) are made explicit.

## Module Structure and Source Correspondence

| Paper Section | Content | Lean Module / Declarations |
| :--- | :--- | :--- |
| General foundations | Base-$b$ digits, series convergence, $b$-coprime part, multiplicative order, repetend identity; Artin primitive-root predicate | [PaperLib/Data/Rat/RadixExpansion.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Data/Rat/RadixExpansion.lean), [PaperLib/NumberTheory/ArtinPrimitiveRoot/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArtinPrimitiveRoot/Basic.lean) |
| Section 2 (`\label{def:l_p}`, `(2.1)`, unnumbered repetend identities at lines 209–216) | Repeating cycle lengths $l_{q/p}, l_p$, congruence set $A_p$, repetend $c_p$, reduced-fraction invariance, unit repetend formula | [Defs.lean](Papers/arxiv_2507_01295/Defs.lean): `repeatingDecimalLen`, `unitRepeatingDecimalLen`, `modTenOrderSet`, `modTenOrderSet_eq_empty_of_not_coprime`, `unitRepetend`, `repeatingDecimalLen_eq_unitRepeatingDecimalLen`, `unitRepeatingDecimalLen_eq_sInf_modTenOrderSet`, `one_div_eq_unitRepetend_div`, `unitRepetend_eq_pow_sub_one_div` |
| Section 2 (`\label{lemma:l_p|p-1}`, Equations `(2.3)`–`(2.4)`) | Fermat membership $p - 1 \in A_p$ ($p \neq 2, 5$) and divisibility $l_p \mid p - 1$ | [Defs.lean](Papers/arxiv_2507_01295/Defs.lean): `mem_modTenOrderSet_sub_one`, `unitRepeatingDecimalLen_dvd_sub_one` |
| Section 3 (`\label{lemma:minA_p|n}`, unlabeled lemma) | Divisibility by $\min A_p$, prime-power monotonicity $l_{p^n} \mid l_{p^m}$, one-step lifting dichotomy, ratio bound $l_{p^n} = l_p p^m$ ($0 \le m \le n - 1$) | [PrimePowers.lean](Papers/arxiv_2507_01295/PrimePowers.lean): `sInf_modTenOrderSet_dvd`, `unitRepeatingDecimalLen_prime_pow_dvd_of_le`, `unitRepeatingDecimalLen_prime_pow_succ`, `not_dvd_unitRepetend_prime_pow_succ`, `exists_unitRepeatingDecimalLen_prime_pow_eq` |
| Section 2 & 3 | Exact prime-power period formula for $l_{p^n}$ via $v_p(c_p)$ | [PrimePowers.lean](Papers/arxiv_2507_01295/PrimePowers.lean): `theorem_2_1`, `unitRepeatingDecimalLen_prime_pow_eq` |
| Section 2 & 3 | Coprime multiplicativity and LCM formula $l_p = \mathrm{lcm}_k \, l_{p_k^{m_k}}$ | [CompositeNumbers.lean](Papers/arxiv_2507_01295/CompositeNumbers.lean): `unitRepeatingDecimalLen_mul_of_coprime`, `unitRepeatingDecimalLen_prime_pow_mul`, `unitRepeatingDecimalLen_prod_prime_pow`, `theorem_2_2`, `theorem_2_2_fin` |
| Section 4 (4.1–4.3) | Concrete calculations for $7, 11, 13, 7^2, 3^3, 5^3, 42, 90, 2310$ | [Examples.lean](Papers/arxiv_2507_01295/Examples.lean) |
| Section 5.2 | Open-problem predicates (full-reptend primes linked to `Int.IsArtinPrimitiveRoot 10`, base-$10$ Wieferich exponents $m_p$ characterized via $10^{p-1} \equiv 1 \pmod{p^{r+1}}$) and witnesses ($p = 2, 3, 5, 7, 11, 487$) | [Examples.lean](Papers/arxiv_2507_01295/Examples.lean): `IsFullReptendPrime`, `isFullReptendPrime_iff_orderOf`, `InfinitelyManyFullReptendPrimes`, `infinitelyManyFullReptendPrimes_iff_isArtinPrimitiveRoot`, `baseTenWieferichExponent`, `le_baseTenWieferichExponent_iff_pow_sub_one_modEq`, `baseTenWieferichExponent_487`, `InfinitelyManyPosBaseTenWieferichPrimes`, `ExistsBaseTenWieferichExponentGeTwo` |
| Errata disproofs | Compiling Lean counterexamples for boundary discrepancies | [Examples.lean](Papers/arxiv_2507_01295/Examples.lean) |
| Umbrella export | Re-exports all paper modules | [Papers/arxiv_2507_01295.lean](Papers/arxiv_2507_01295/) |

## Formalization Notes

All citations below refer to the compiled LaTeX source `LRD_adv.tex` of `arXiv:2507.01295v1` (*"The length of the repeating decimal"* by Siqiong Yao and Akira Toyohara). Each statement discrepancy below is accompanied by compiling Lean 4 counterexamples in [Examples.lean](Papers/arxiv_2507_01295/Examples.lean) and the repaired theorem in the corresponding module.

### 1. Non-Coprime Denominators ($\gcd(p, 10) > 1$, Including $p \in \{2, 5\}$) in Lemma 2.1(1) and Eq. (2.2)

- **Source location**: `LRD_adv.tex` (`arXiv:2507.01295v1`), Section 2, Equation `(\ref{eq:minA_p})` (lines 199–201) and Lemma `\ref{lemma:l_p|p-1}`(1) (lines 218–224).
- **Discrepancy**: Definition `\ref{def:A_p}` defines $A_p = \{n \in \mathbb{N} \mid 10^n \equiv 1 \pmod p\}$ over positive integers $n \ge 1$. Equation `(\ref{eq:minA_p})` states $l_p = \min A_p$, and Lemma `\ref{lemma:l_p|p-1}`(1) states that $p - 1 \in A_p$ for every prime $p \in \mathbb{P}$. Whenever $\gcd(p, 10) \neq 1$, some prime $q \in \{2, 5\}$ divides both $p$ and $10^n$ for every $n \ge 1$, so $10^n \not\equiv 1 \pmod p$ and $A_p = \emptyset$. In particular, for $p \in \{2, 5\}$ we have $A_2 = A_5 = \emptyset$, $p - 1 \notin A_p$, and $l_2 = l_5 = 1 \neq \min A_p$; likewise for non-terminating composite denominators such as $p = 6$ ($1/6 = 0.1\overline{6}$), $l_6 = 1$ yet $A_6 = \emptyset$. Part (2) of Lemma `\ref{lemma:l_p|p-1}` ($l_p \mid p - 1$) still holds for all primes $p$, including $p = 2, 5$, because $1 \mid p - 1$.
- **Lean counterexamples**: `erratum_lemma_2_1_part1_counterexample_two`, `erratum_lemma_2_1_part1_counterexample_five`, `erratum_eq_minA_counterexample_two`, `erratum_eq_minA_counterexample_five`, and `erratum_eq_minA_counterexample_six` in [Examples.lean](Papers/arxiv_2507_01295/Examples.lean) (together with `modTenOrderSet_eq_empty_of_not_coprime`, `modTenOrderSet_two`, and `modTenOrderSet_five` in [Defs.lean](Papers/arxiv_2507_01295/Defs.lean)).
- **Repaired statements**: `mem_modTenOrderSet_sub_one`, `unitRepeatingDecimalLen_eq_sInf_modTenOrderSet`, and `unitRepeatingDecimalLen_prime_eq_sInf` in [Defs.lean](Papers/arxiv_2507_01295/Defs.lean), which include the hypothesis $p \neq 2, 5$ (or $\gcd(p, 10) = 1$ with $p > 0$), alongside `unitRepeatingDecimalLen_dvd_sub_one` proved for all primes $p$.

### 2. Terminating Primes $p \in \{2, 5\}$ in Theorem 2.1

- **Source location**: `LRD_adv.tex` (`arXiv:2507.01295v1`), Section 2, Theorem `\ref{thm:2.1}` (lines 250–267).
- **Discrepancy**: Theorem `\ref{thm:2.1}` assumes only $p \in \mathbb{P}$ and $p \ge 2$, claiming the existence of a non-negative integer $m_p$ and a natural number $k$ such that $c_p = p^{m_p} \cdot k$ with $p \nmid k$, and expressing $l_{p^n}$ via $m_p$. For $p = 2$ and $p = 5$, $1/p$ has a terminating decimal expansion, so Definition `\ref{def:c_p}` sets $c_2 = c_5 = 0$. Since every prime divides $0$, no representation $0 = p^{m_p} \cdot k$ with $p \nmid k$ exists; moreover $l_{2^n} = l_{5^n} = 1$ for every $n \ge 1$ (as noted by the authors in Section 4.2, lines 774–778), so no non-negative integer $m$ makes the piecewise formula hold at $n = m + 2$.
- **Lean counterexamples**: `erratum_thm_2_1_counterexample_two`, `erratum_thm_2_1_counterexample_five`, `erratum_thm_2_1_formula_counterexample_two`, and `erratum_thm_2_1_formula_counterexample_five` in [Examples.lean](Papers/arxiv_2507_01295/Examples.lean).
- **Repaired statements**: `theorem_2_1` and `unitRepeatingDecimalLen_prime_pow_eq` in [PrimePowers.lean](Papers/arxiv_2507_01295/PrimePowers.lean), adding the hypotheses $p \neq 2$ and $p \neq 5$ (and $n \ge 1$), while `unitRepeatingDecimalLen_two_pow` and `unitRepeatingDecimalLen_five_pow` in [Defs.lean](Papers/arxiv_2507_01295/Defs.lean) record $l_{2^n} = l_{5^n} = 1$.

### 3. Non-Strict Upper Bound $0 \le m \le n - 1$ in Lemma 3.2

- **Source location**: `LRD_adv.tex` (`arXiv:2507.01295v1`), Section 3, Lemma `\ref{lemma:l_p^n=l_pp^m}` (lines 312–317).
- **Discrepancy**: Lemma `\ref{lemma:l_p^n=l_pp^m}` asserts that for $n \in \mathbb{N}$ and $p \in \mathbb{P}$, there exists an integer $m$ satisfying the strict inequality $0 \le m < n - 1$ such that $l_{p^n} = l_p \cdot p^m$. Whenever $m = n - 1$, this strict inequality fails: at $n = 1$ the range $0 \le m < 0$ is empty, and at $n = 2$ for any prime $p \notin \{2, 5\}$ with $p \nmid c_p$ (for example $p = 7$, where $l_7 = 6$, $c_7 = 142857$, and $l_{49} = 42 = 6 \cdot 7^1$), the unique exponent is $m = 1 = n - 1$.
- **Lean counterexamples**: `erratum_lemma_3_2_counterexample_seven_sq` ($p = 7, n = 2$) and `erratum_lemma_3_2_counterexample_seven_one` ($p = 7, n = 1$) in [Examples.lean](Papers/arxiv_2507_01295/Examples.lean).
- **Repaired statement**: `exists_unitRepeatingDecimalLen_prime_pow_eq` in [PrimePowers.lean](Papers/arxiv_2507_01295/PrimePowers.lean), proving the sharp non-strict bound $m \le n - 1$ for every prime $p$ and $n \ge 1$.

### 4. Formalization Notes on Standing Hypotheses

- **Pairwise distinct prime factors in Theorem 2.2**: The statement of Theorem `\ref{thm:2.2}` (Section 2, lines 269–280) writes $p = \prod_{k=1}^n p_k^{m_k}$ without repeating the pairwise distinctness hypothesis stated in Section 3's proof (line 646). Distinctness is required since $l_{7^1 \cdot 7^1} = l_{49} = 42 \neq 6 = \mathrm{lcm}(l_7, l_7)$ (`unitRepeatingDecimalLen_fortyNine_ne_lcm` in [CompositeNumbers.lean](Papers/arxiv_2507_01295/CompositeNumbers.lean)) and is made explicit in `unitRepeatingDecimalLen_prod_prime_pow` and `theorem_2_2_fin`.
- **Positive exponents and $10$-coprime reduction**: In Lemma `\ref{lemma:pn|c_p^k}` (Section 3, lines 431–444), the standing positive-integer hypothesis $k \ge 1$ is made explicit (`unitRepeatingDecimalLen_prime_pow_succ`, `not_dvd_unitRepetend_prime_pow_succ`), since $p^0 = 1$ gives $l_1 = 1$ and $c_1 = 0$. In Lemma `\ref{lemma:l12=lcm12}` (Section 3, lines 610–641), the congruence proof via $10^{l_{p_i^n}} \equiv 1 \pmod{p_i^n}$ applies to primes $p_i \notin \{2, 5\}$, whereas the stated identity $l_{p_1^n p_2^m} = \mathrm{lcm}(l_{p_1^n}, l_{p_2^m})$ holds unconditionally for all distinct primes $p_1 \neq p_2$ (including $2$ and $5$) by reducing denominators to their $10$-coprime parts (`Rat.repeatingCycleLen_one_div_mul_of_coprime`).
