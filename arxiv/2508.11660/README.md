# Divisibility and Sequence Properties of $\sigma^+$ and $\varphi^+$ (`arXiv:2508.11660v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sagar Mandal's paper *"Divisibility and Sequence Properties of $\sigma^+$ and $\varphi^+$"* (`arXiv:2508.11660v2`), building on the prime-power-shifted arithmetic functions $\varphi^+$ and $\sigma^+$ in `PaperLib.NumberTheory.ArithmeticFunction.PrimePowerShift`.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Sagar Mandal, *"Divisibility and Sequence Properties of $\sigma^+$ and $\varphi^+$"* (`arXiv:2508.11660v2`).

## Source & Attribution

- **Title**: *Divisibility and Sequence Properties of $\sigma^+$ and $\varphi^+$*
- **Author(s)**: Sagar Mandal
- **Copyright**: Copyright © 2025 Sagar Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11660 (`arXiv:2508.11660v2`); DOI: https://doi.org/10.7546/nntdm.2025.31.4.899-907; *Notes on Number Theory and Discrete Mathematics*, 31(4), 2025, 899–907
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All proved theorems and lemmas in this formalization compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Shared arithmetic functions (`PaperLib.NumberTheory.ArithmeticFunction.PrimePowerShift`)**: defines Sándor and Atanassov's prime-power-shifted Euler totient $\varphi^+(n) = \prod_{p \mid n} (\varphi(p^{v_p(n)}) + 1)$ (`Nat.totientPlus`, `ArithmeticFunction.totientPlus`) and sum-of-divisors function $\sigma^+(n) = \prod_{p \mid n} (\sigma(p^{v_p(n)}) + 1)$ (`Nat.sigmaPlus`, `ArithmeticFunction.sigmaPlus`), proving coprime multiplicativity, prime-power evaluations, squarefree invariance $\varphi^+(n) = n$, and comparison bounds against $\varphi$ and $\sigma$.
- **Divisibility and abundancy bounds for $\sigma$ and $\sigma^+$ (`Papers.arxiv_2508_11660.SigmaDivisibility`)**: formalizes all sum-of-divisors and shifted sum-of-divisors divisibility theorems in Section 2, including prime observations ($p + 1 \mid \sigma(p)$ and $p + 1 \nmid \sigma^+(p)$), the characterization $\sigma(p^2 q) = 2(p^2 q + 1) \iff (p, q) = (2, 5)$ among primes, the non-divisibility $(pq + 1) \nmid \sigma^+(pq)$, the impossibility of $\sigma^+(p^2 q) = 2(p^2 q + 1)$, and the abundancy index bounds $\frac{1}{2} I(n) < \frac{\sigma^+(n)}{n + 1} < 2^{\omega(n)} I(n)$ for all $n > 1$ (and for indexed prime-power products $n = \prod_{j=1}^r p_j^{e_j}$).
- **Divisibility and ratio bounds for $\varphi^+$ (`Papers.arxiv_2508_11660.TotientDivisibility`)**: formalizes $\varphi^+(n) \nmid (n - 1)$ for primes and squarefree $n > 1$, the prime-power classification $\varphi^+(p^r) \mid (p^r - 1) \iff r = 2 \wedge p = 2$, the strict ratio bound $\prod_{p \mid n} (1 + p^{-2}) < n / \varphi^+(n) < 2^{\omega(n)}$ for all powerful $n > 1$, the amended bound $\prod_{p \mid n} (1 + p^{-2}) \le (n - 1) / \varphi^+(n) < 2^{\omega(n)}$ for all powerful $n > 4$ (both in `primeFactors` and indexed prime-power product forms), and compiling disproofs at $n = 2^2 = 4$ (see `## Formalization Notes`).
- **Sequence properties, conjectures, and open questions (`Papers.arxiv_2508_11660.SequenceProperties`)**: proves that both $\{\sigma^+(n)\}_{n=1}^\infty$ and $\{\varphi^+(n)\}_{n=1}^\infty$ contain infinitely many equal-value pairs and infinitely many non-trivial three-term arithmetic progressions (both as index triples and as distinct value triples), proves $\varphi^+(q) < \varphi^+(q + 1)$ for $q = 2p - 1$ whenever $p \in \text{OEIS A005382}$ with $p > 2$ (with non-vacuity witness $p = 3$), and defines Conjectures 1–2 and Open Questions 1–6 as canonical `Prop` predicates.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_11660.lean` | Root re-export module |
| `Papers/arxiv_2508_11660/SigmaDivisibility.lean` | Divisibility theorems for $\sigma, \sigma^+$ and abundancy index bounds |
| `Papers/arxiv_2508_11660/TotientDivisibility.lean` | Divisibility theorems for $\varphi^+$, powerful-number bounds, and $n = 4$ disproofs |
| `Papers/arxiv_2508_11660/SequenceProperties.lean` | Infinite repeated values, 3-term arithmetic progressions, OEIS A005382 bound, Conjectures 1–2, Open Questions 1–6 |
| `## Formalization Notes` | Statement discrepancy and repair relative to `arXiv:2508.11660v2` |

## 1. Powerful-Number Lower Bound at $n = 4$ (`main.tex`, lines 243–265)

- **Source statement**: For $n = p_1^{r_1} \cdots p_r^{r_r}$ where $p_j$ are distinct primes and $r_j \ge 2$,
  $$
    \prod_{j=1}^r \left(1 + \frac{1}{p_j^2}\right) \le \frac{n - 1}{\varphi^+(n)} < 2^r.
  $$
- **Note**: In the proof (`main.tex`, lines 255–257), the strict rational inequality
  $$
    \prod_{j=1}^r \left(1 + \frac{1}{p_j^2}\right)(p_j^{r_j} - p_j^{r_j - 1} + 1) < \prod_{j=1}^r p_j^{r_j} = n
  $$
  is strengthened to $\le n - 1$ as though the left-hand product were an integer. At $n = 2^2 = 4$ ($r = 1$, $p_1 = 2$, $r_1 = 2$), all hypotheses of the theorem hold and $\varphi^+(4) = \varphi(4) + 1 = 3$, yet
  $$
    \prod_{j=1}^1 \left(1 + \frac{1}{2^2}\right) = \frac{5}{4} > 1 = \frac{4 - 1}{\varphi^+(4)}.
  $$
  For every powerful integer $n > 4$, the stated inequality holds: any prime power $p^e$ with $(p, e) \neq (2, 2)$ and $e \ge 2$ satisfies $(p^2 + 1)\varphi^+(p^e) \le (p^e - 1)p^2$, so $n = 4$ is the sole exception among powerful integers $n > 1$.
- **Formalization** (all verified under standard Lean axioms in `Papers/arxiv_2508_11660/TotientDivisibility.lean`):
  - Compiling counterexample at $n = 4$: `Papers.arxiv_2508_11660.four_counterexample_totientPlus_lower_bound`.
  - Universal disproof of the unrestricted indexed-product lower bound: `Papers.arxiv_2508_11660.not_forall_prod_one_add_inv_sq_le_sub_one_div_totientPlus`.
  - Adjusted formulation for all powerful $n > 4$ ($n \neq 4$): `Papers.arxiv_2508_11660.prod_one_add_inv_sq_le_sub_one_div_totientPlus` and `Papers.arxiv_2508_11660.prod_one_add_inv_sq_le_sub_one_div_totientPlus_prod`.
  - Unconditional strict bound with $n / \varphi^+(n)$ for all powerful $n > 1$: `Papers.arxiv_2508_11660.prod_one_add_inv_sq_lt_self_div_totientPlus` and `Papers.arxiv_2508_11660.prod_one_add_inv_sq_lt_self_div_totientPlus_prod`.
