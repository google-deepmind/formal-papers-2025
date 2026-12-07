# Formalization of arXiv:2505.22819v5

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Proof-step note on Corollary 3 (`bernoulli-bessel-stirling.tex`, line 224, `arXiv:2505.22819v5`)

In the proof of Corollary 3 (`bernoulli-bessel-stirling.tex`, lines 204–227 of `arXiv:2505.22819v5`), substituting the classical Stirling–Bernoulli identity into Theorem 2 and interchanging summation order correctly yields the scalar identity
$$\sum_{i=0}^{n} \frac{(-1)^i i!}{i + 1} \sum_{k=i}^{n} 2^{n - k} s(n, k) S(k, i) = \sum_{i=0}^{n} b(n, i) \frac{(-1)^i i!}{i + 1}$$
(formalized as `Papers.arxiv_2505_22819.sum_bernoulli_weight_mul_stirling_conv`). Line 224 then concludes:

> *"Since the factors $\frac{(-1)^i i!}{i + 1}$ are independent, identity (9) follows [3]."*

This inference step does not hold as stated: for every $n \ge 1$, the rational numbers $w_i = \frac{(-1)^i i!}{i + 1}$ ($0 \le i \le n$) are linearly dependent over $\mathbb{Q}$ and $\mathbb{Z}$. For example,
$$1 \cdot w_0 + 2 \cdot w_1 = 1 \cdot 1 + 2 \cdot \left(-\frac{1}{2}\right) = 0,$$
and even restricting to indices $1 \le i \le n$ with $a_0 = b_0 = 0$ (matching the vanishing $k = 0$ column for $n \ge 1$), for every $n \ge 2$ the relation
$$4 \cdot w_1 + 3 \cdot w_2 = 4 \cdot \left(-\frac{1}{2}\right) + 3 \cdot \frac{2}{3} = 0$$
shows that equality of the weighted sums $\sum_{i=0}^n a_i w_i = \sum_{i=0}^n b_i w_i$ does not force $a_i = b_i$.

- **Counterexamples formalized in Lean** (`Papers/arxiv_2505_22819/MainIdentity.lean`):
  - `Papers.arxiv_2505_22819.not_linearIndependent_bernoulli_weights`: for every $n \ge 1$, the family $i \mapsto \frac{(-1)^i i!}{i + 1}$ on $\mathrm{Fin}(n + 1)$ is not $\mathbb{Q}$-linearly independent.
  - `Papers.arxiv_2505_22819.exists_distinct_int_sequences_same_bernoulli_weight_sum`: for every $n \ge 2$, there exist distinct integer sequences $a, b : \mathbb{N} \to \mathbb{Z}$ with $a(0) = b(0) = 0$ and $\sum_{i=0}^n a(i) w_i = \sum_{i=0}^n b(i) w_i$.
- **Unconditional proof of Corollary 3**: the statement of Corollary 3,
  $$\sum_{k=i}^{n} 2^{n - k} s(n, k) S(k, i) = b(n, i),$$
  is completely valid (for all $n, i \in \mathbb{N}$, in particular $0 \le i \le n$) and is proved in `Papers.arxiv_2505_22819.sum_two_pow_signedStirlingFirst_stirlingSecond` directly from the polynomial identity (8) by substituting $X^k = \sum_{i=0}^k S(k, i) (X)_i$ (`X_pow_eq_sum_stirlingSecond_descPochhammer`) and using the linear independence of the falling-factorial polynomial basis $\{(X)_i\}_{i=0}^n$ in $\mathbb{Z}[X]$.

## Source & Attribution

- **Title**: *A New Identity Linking Bernoulli Numbers, Stirling Numbers of the First Kind, and Bessel Numbers of the First Kind*
- **Author(s)**: Abdelhay Benmoussa
- **Copyright**: Copyright © 2025 Abdelhay Benmoussa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22819 (`arXiv:2505.22819v5`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers every compiled mathematical result of `arXiv:2505.22819v5` (`bernoulli-bessel-stirling.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2505_22819` and are stated directly on canonical shared carriers:

- Bernoulli numbers `bernoulli : ℕ → ℚ` (with $B_0 = 1$, $B_1 = -1/2$, `Mathlib.NumberTheory.Bernoulli`),
- Stirling numbers of the second kind `Nat.stirlingSecond : ℕ → ℕ → ℕ` (`Mathlib.Combinatorics.Enumerative.Stirling`),
- Falling Pochhammer polynomials `descPochhammer : (R : Type*) → [Ring R] → ℕ → R[X]` (`Mathlib.RingTheory.Polynomial.Pochhammer`),
- Signed Stirling numbers of the first kind `Nat.signedStirlingFirst : ℕ → ℕ → ℤ` (OEIS A008275, `PaperLib.Combinatorics.Enumerative.Stirling`),
- Signed Bessel numbers of the first kind `Nat.signedBesselFirst : ℕ → ℕ → ℤ` (OEIS A122850, `PaperLib.Combinatorics.BesselNumber.SignedBesselFirst`, built on `Nat.besselFirst`, with boundary convention $b(0, 0) = 1$ and $b(n, 0) = 0$ for $n \ge 1$ determined by the operational identity $(x^{-1} D)^n = \sum_{k=0}^n b(n, k) x^{k - 2n} D^k$).

One proof-step discrepancy in the source proof of Corollary 3 (`bernoulli-bessel-stirling.tex`, line 224) is documented in `## Formalization Notes`; the statement of Corollary 3 itself holds unconditionally and is proved directly from the polynomial identity (8).

## Section-to-Module Mapping

| Source section / result | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 1, Equation (1) | `Papers/arxiv_2505_22819/PolynomialExpansions.lean` | `bernoulli_eq_sum_stirlingSecond` |
| Section 2, Equations (4)–(5) | `PaperLib/Combinatorics/BesselNumber/SignedBesselFirst.lean` | `Nat.signedBesselFirst`, `Nat.signedBesselFirst_eq_factorial_div`, `BesselNumber.iter_invMulDeriv_eq_sum_signedBesselFirst` |
| Section 3, Lemma 1 (Equation (6)) | `Papers/arxiv_2505_22819/PolynomialExpansions.lean` | `prod_X_sub_two_mul_eq_sum_signedStirlingFirst`, `prod_sub_two_mul_eq_sum_signedStirlingFirst` |
| Section 3, proof of Theorem 2 (Equation (5) on $x^t$, Equation (8)) | `Papers/arxiv_2505_22819/PolynomialExpansions.lean` | `iteratedDeriv_rpow_const`, `iter_invMulDeriv_rpow_const`, `prod_sub_two_mul_eq_sum_signedBesselFirst_real`, `prod_X_sub_two_mul_eq_sum_signedBesselFirst`, `sum_two_pow_signedStirlingFirst_X_pow_eq_sum_signedBesselFirst`, `sum_two_pow_signedStirlingFirst_pow_eq_sum_signedBesselFirst` |
| Section 3, Theorem 2 (Equations (2), (7)) | `Papers/arxiv_2505_22819/MainIdentity.lean` | `faulhaberPoly`, `eval_faulhaberPoly_natCast`, `coeff_one_faulhaberPoly`, `descPochhammer_eval_add_one_sub`, `sum_range_descPochhammer_eval`, `coeff_one_inv_mul_descPochhammer_succ`, `sum_two_pow_signedStirlingFirst_faulhaberPoly_eq_sum_signedBesselFirst`, `sum_two_pow_signedStirlingFirst_bernoulli` |
| Section 3, Corollary 3 (Equation (9)) & proof note | `Papers/arxiv_2505_22819/MainIdentity.lean` | `sum_two_pow_signedStirlingFirst_stirlingSecond`, `sum_bernoulli_weight_mul_stirling_conv`, `not_linearIndependent_bernoulli_weights`, `exists_distinct_int_sequences_same_bernoulli_weight_sum` |
