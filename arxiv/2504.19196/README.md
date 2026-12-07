# On a Generalisation of a Function of Ron Graham's

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies in the compiled text of Sarosh Adenwalla, *On a Generalisation of a Function of Ron Graham's* (`arXiv:2504.19196v2`), together with their Lean 4 counterexamples and repaired characterizations.

### 1. Section 4, Theorem 4.13 (`main.tex`, lines 346–353)

- **Printed statement (`arXiv:2504.19196v2`, Section 4, line 347)**:
  > For all $m \ge 2$ and all primes $p$, we have $g_{2m}(p) = 2p$ if and only if $n$ is prime, $n = 0$ or $(2m, n) = (6, 6)$.

- **Note**:
  The left-hand side of the biconditional quantifies over a prime $p$ and evaluates $g_{2m}(p) = 2p$, whereas the right-hand side is stated in terms of a general natural number $n \in \mathbb{N}$. Because $2m \ge 4$ avoids the two exceptional pairs $(2, 2)$ and $(2, 3)$ of Corollary 4.11, the equality $g_{2m}(p) = 2p$ holds unconditionally for every integer $m \ge 2$ and every prime $p$. Taking $m = 2$, $p = 2$, and $n = 1$ makes the left-hand side $g_4(2) = 4 = 2 \cdot 2$ true while $n = 1$ is neither prime, equal to $0$, nor equal to $6$.

- **Context in the paper and formalization**:
  Both the sentence immediately preceding Theorem 4.13 (`main.tex`, line 344: *"We can prove that the full conjecture holds for $2m$ when $m \ge 2$."*) and the proof (`main.tex`, lines 350–353) work uniformly with a general argument $n \in \mathbb{N}$ in place of $p$ on the left-hand side.
  - **Counterexample to the literal printed wording**: `Papers.arxiv_2504_19196.not_forall_g_two_mul_prime_iff_printed` in `Papers/arxiv_2504_19196/UpperBounds.lean` (instantiated at $m = 2$, $p = 2$, $n = 1$).
  - **Formalized statement**: `Papers.arxiv_2504_19196.g_two_mul_eq_two_mul_iff` in `Papers/arxiv_2504_19196/UpperBounds.lean`, proving that for all $m \ge 2$ and all $n \in \mathbb{N}$,
    $$g_{2m}(n) = 2n \iff n\text{ is prime} \lor n = 0 \lor (2m = 6 \land n = 6).$$

### 2. Section 6, Inline $(m / 2)$-th-Power Length Remark (`main.tex`, line 585)

- **Printed statement (`arXiv:2504.19196v2`, Section 6, line 585)**:
  > For instance, it is clear that for even $m \ge 4$ and $x \in \mathbb{N}$, we have $T_m(x^{\frac{m}{2}}) = 2$.

- **Note**:
  Whenever $x = y^2$ is a perfect square, $x^{m / 2} = (y^2)^{m / 2} = y^m$ is already an $m$-th power, so the one-element sequence $[y^m]$ is a corresponding sequence for $g_m(x^{m / 2})$ and $T_m(x^{m / 2}) = 1 \ne 2$. In particular, for the non-degenerate values $m = 4$ and $x = 4 \ge 2$, $4^{4 / 2} = 16 = 2^4$ satisfies $T_4(4^{4 / 2}) = 1$.

- **Context in the paper and formalization**:
  By Lemma 6.6, $T_m(x^{m / 2}) = 2$ holds precisely when $\gcd(\mathrm{exponentGcd}(x^{m / 2}), m) = m / 2$, i.e., when $x$ is not a square.
  - **Counterexample to the unrestricted formula**: `Papers.arxiv_2504_19196.not_forall_minSeqLength_pow_half_eq_two` in `Papers/arxiv_2504_19196/Lengths.lean` (instantiated at $m = 4$ and $x = 4$).
  - **Amended theorems**: `Papers.arxiv_2504_19196.minSeqLength_pow_half_of_even` and the sharp biconditional `Papers.arxiv_2504_19196.minSeqLength_pow_half_eq_two_iff` in `Papers/arxiv_2504_19196/Lengths.lean`, proving that for all even $m \ge 4$ and all $x \in \mathbb{N}$,
    $$T_m(x^{m / 2}) = 2 \iff \neg \exists y \in \mathbb{N},\; x = y^2.$$

## Source & Attribution

- **Title**: *On a Generalisation of a Function of Ron Graham's*
- **Author(s)**: Sarosh Adenwalla
- **Copyright**: Copyright © 2025 Sarosh Adenwalla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19196 (`arXiv:2504.19196v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Sarosh Adenwalla, *On a Generalisation of a Function of Ron Graham's* (`arXiv:2504.19196v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms. All paper-specific definitions, lemmas, propositions, theorems, corollaries, and open conjecture predicates live in `namespace Papers.arxiv_2504_19196` and are re-exported by `Papers/arxiv_2504_19196.lean`.

Ron Graham introduced the function $g(n) = g_2(n)$ mapping each $n \in \mathbb{N}$ to the least integer $s \ge n$ such that some subset of $[n, s]$ containing $n$ has square product. Following Kagey and Rajesh (`arXiv:2410.04728`), Adenwalla studies the $m$-th power generalization $g_m(n)$ for every integer $m \ge 2$: an *$m$-product sequence* is a non-empty non-decreasing sequence $a_1 \le a_2 \le \dots \le a_t$ in $\mathbb{N}$ whose product is an $m$-th power and in which each integer occurs at most $m - 1$ times, and $g_m(n)$ is the smallest ending term $a_t$ of an $m$-product sequence with $a_1 = n$.

Every proved result and appendix evaluation in `arXiv:2504.19196v2` (Sections 1–7) is proved unconditionally under standard Lean axioms. Open conjectures stated in the paper (Conjectures 4.12, 5.6, 5.11, 5.14, and 6.10) are formalized as `Prop` definitions, and statements in Section 5 that the source paper derives conditionally from open problems (the implication from Conjecture 5.6 following Corollary 5.9, the prime-power non-injectivity consequence of Conjecture 5.11, and the infinite collision family in Proposition 5.12 assuming infinitely many primes of the form $a^2 + 1$ or Bunyakovsky's conjecture `Polynomial.BunyakovskyConjecture`) carry those hypotheses explicitly. Two minor statement discrepancies in the compiled text (the `(p, n)` variable mixup in Theorem 4.13 and the omitted non-square condition on $x$ in the Section 6 remark $T_m(x^{m / 2}) = 2$) are documented with Lean counterexamples and repaired characterizations in `## Formalization Notes`.

## Module Mapping

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_19196/Defs.lean` | Section 2; Section 4 (Lemma 4.1, Corollaries 4.2–4.3, Lemma 4.9); Section 7 ($n \in \{0, 1\}$, valuation criterion) | Exact prime-power divisibility `ExactPrimePowDvd` ($p^k \parallel T$); $m$-product sequences `IsMProductSeq` and run-length builder `buildSeq`; generalized Graham function `g` and `IsCorrespondingSeq`; fixed-point characterization `g_eq_self_iff` (Lemma 2.3); $m$-th-power-free corresponding sequences `exists_isCorrespondingSeq_not_pow` (Lemma 2.4); modulo-$m$ sequence product `mulSeq`, `sqSeq`, `iterMulSeq` with commutativity and associativity (Lemma 2.5, Definition 2.6, Corollary 2.7); prime-divisibility lower bounds `add_prime_le_g`, `two_mul_le_g_of_prime`, and divisibility monotonicity `g_le_g_of_dvd`. |
| `Papers/arxiv_2504_19196/Appendix.lean` | Section 7 (Appendix); Section 6 (Lemma 6.7 witness sequences) | Prime-power elimination lemmas (`not_mem_of_exactPrimePowDvd_of_lt_add_prime`, `not_mem_of_prime_mul_gt_getLast`); exact closed-form evaluations of $g_m(n)$ for all $m \ge 2$ and $n \in \{2, 3, 4, 5, 6, 7, 12, 18, 48\}$ (`g_two_eq` through `g_fortyEight_eq`); two-term corresponding-sequence witnesses (`isCorrespondingSeq_five_eighteen`, `isCorrespondingSeq_eleven_fortyEight`, `isCorrespondingSeq_three_two`, `isCorrespondingSeq_five_four`, `isCorrespondingSeq_three_twelve`). |
| `Papers/arxiv_2504_19196/UpperBounds.lean` | Section 1 (Conjecture 1.1); Section 3; Section 4 | Proof of the Kagey–Rajesh conjecture `g_two_eq_two_mul_iff` ($g_2(n) = 2n \iff (n > 3 \text{ prime}) \lor n = 0 \lor n = 6$, Theorem 3.4) via `g_two_mul_le` (Lemma 3.2) and `g_two_lt_two_mul` (Lemma 3.3); Selfridge tightness evaluations `g_two_prime_mul_pred` and `g_two_prime_mul_two_mul_pred`; asymptotic threshold `rBoundConst` ($C(m, k) = (1 - (k / (k + 1))^{1/m})^{-m}$), `g_mul_le_succ_mul_of_gt_rBoundConst` (Lemma 4.4), strict monotonicity `rBoundConst_lt_rBoundConst`, and composite refinement `g_mul_le_succ_mul_of_gt_rBoundConst_minFac`; uniform bound `g_le_two_mul_iff` (Theorem 4.10) and prime formula `g_prime_eq_two_mul_iff` (Corollary 4.11); `DoubleFixedConjecture` (Conjecture 4.12), `g_eq_two_mul_of_cases`, and `g_two_mul_eq_two_mul_iff` (Theorem 4.13). |
| `Papers/arxiv_2504_19196/Bijectivity.lean` | Section 5 | Injectivity `g_injective` for prime $m$ (Theorem 5.1) and non-primality `g_not_prime` (Lemma 5.2); dual function `gBar` ($\overline{g_m}$), positivity `gBar_pos` (Lemma 5.3), inverse identity `g_gBar_eq` (Lemma 5.4), surjectivity `g_surjOn_nonPrimes`, and equivalence `gEquivNonPrimes` ($\mathbb{N} \simeq \{n : \mathbb{N} // \neg n.\mathrm{Prime}\}$, Theorem 5.5); `CompositeNonBijConjecture` (Conjecture 5.6), prime-divisor injectivity criterion `injective_g_iff_forall_eq_of_prime_dvd` (Theorem 5.7), `not_injective_g_of_not_isPrimePow` (Corollary 5.8), `not_injective_g_of_not_surjective` (Corollary 5.9), and unconditional verification `not_surjective_and_not_injective_of_minFac_mem` for $\mathrm{minFac}(m) \in \{2, 3, 5, 7, 11, 17\}$ (Lemma 5.10); `PrimeSqCollisionConjecture` (Conjecture 5.11); conditional infinite collisions `infinite_collision_pairs_of_infinite_sq_add_one_prime` and `infinite_collision_pairs_of_bunyakovsky` (Proposition 5.12); maximum fiber size `maxFiberSize`, divisor bound `maxFiberSize_lt_divisors` ($k(m) < d(m)$, Proposition 5.13), and `PrimePowFiberTightConjecture` (Conjecture 5.14). |
| `Papers/arxiv_2504_19196/Lengths.lean` | Section 6 | Sequence length `seqLength` ($L(A)$), distinct length `distinctSeqLength` ($L'(A)$), minimal length `minSeqLength` ($T_m(n)$), and minimal distinct length `minDistinctSeqLength` ($T'_m(n)$); `minDistinctSeqLength_le_minSeqLength` (Observation 6.2) and `minDistinctSeqLength_le_of_dvd_of_g_eq` (Lemma 6.3); fixed-point and exponent-gcd characterizations `minDistinctSeqLength_eq_one_iff` (Lemma 6.4), `minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff` (Lemma 6.5), `exists_minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff`, `infinite_minDistinctSeqLength_eq_one_and_minSeqLength_eq` (Lemma 6.6), and `minSeqLength_pow_half_eq_two_iff`; length-two evaluations and infinite exponent families `minSeqLength_and_minDistinctSeqLength_examples` (Lemma 6.7), `minDistinctSeqLength_mul_eq_two` (Lemma 6.8), and `minDistinctSeqLength_mul_examples` (Corollary 6.9); `FiniteLengthTwoConjecture` and `finiteLengthTwoConjecture_iff_not_pow` (Conjecture 6.10). |
| `Papers/arxiv_2504_19196.lean` | All sections | Top-level umbrella module re-exporting all five modules above. |

## Verification

To build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2504_19196'
```
