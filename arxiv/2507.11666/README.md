# On a Family of Sums of Powers of the Floor Function and Their Links with Generalized Dedekind Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Steven Brown, *"On a family of sums of powers of the floor function and their links with generalized Dedekind sums"* (`arXiv:2507.11666v1`, submitted July 15, 2025).

## Formalization Notes

### 1. Proposition 3(iv) — Missing Coprimality Condition ($\gcd(a, n) = 1$)

- **Source location**: `submissionArxiv20250715.tex` (`arXiv:2507.11666v1`), Section 3.1, Proposition 3, item (iv), lines 319–328, and proof on lines 341–344.
- **Compiled statement**: Proposition 3 assumes *"Let $n$, $a$, $b$ and $c$ be any positive integers"* (adding explicit coprimality assumptions on items (ii) and (iii), with no additional hypothesis on item (iv)) and states in item (iv):
  $$\mathbf{W}_n(a) + \mathbf{W}_n(n - a) = \frac{1}{2} n^2 (n - 1).$$
- **Mathematical note**: The proof on line 342 writes
  $$\mathbf{W}_n(a) + \mathbf{W}_n(n - a) = \sum_{k=1}^{n-1} k \bigl((a k \bmod n) + (-a k \bmod n)\bigr).$$
  For $1 \le k \le n - 1$, the sum of remainders $(a k \bmod n) + ((-a k) \bmod n)$ equals $n$ when $n \nmid a k$, whereas both remainders equal $0$ when $n \mid a k$. Letting $d = \gcd(a, n)$, the divisibility $n \mid a k$ occurs on $\{1, \dots, n - 1\}$ at the $d - 1$ multiples $k = j (n / d)$ for $1 \le j \le d - 1$, whose missing contribution is
  $$n \sum_{j=1}^{d-1} j \frac{n}{d} = \frac{1}{2} n^2 (d - 1).$$
  Consequently, for $n = 4$ and $a = 2$ (satisfying $n > 0$, $a > 0$, and $n - a = 2 > 0$),
  $$\mathbf{W}_4(2) = 1 \cdot 2 + 2 \cdot 0 + 3 \cdot 2 = 8, \qquad \mathbf{W}_4(2) + \mathbf{W}_4(4 - 2) = 16 \ne 24 = \frac{1}{2} \cdot 4^2 \cdot (4 - 1).$$
  Proposition 3(iv) is not invoked anywhere else in `arXiv:2507.11666v1`, so no subsequent proposition or theorem is affected.
- **Lean counterexamples and amended statements** (`Papers/arxiv_2507_11666/ModProductSum.lean`):
  - Counterexamples on positive integers satisfying $0 < a < n$:
    `Papers.arxiv_2507_11666.wSum_four_two_counterexample` and `Papers.arxiv_2507_11666.wSum_add_wSum_sub_counterexample`.
  - Exact general identity for all positive integers $n$ and $a$:
    `Papers.arxiv_2507_11666.wSum_add_wSum_sub_eq_gcd` (and integer form `Papers.arxiv_2507_11666.wSum_add_wSum_sub_mul`), establishing
    $$\mathbf{W}_n(a) + \mathbf{W}_n(n - a) = \frac{1}{2} n^2 \bigl(n - \gcd(a, n)\bigr).$$
  - Coprime specialization under $\gcd(a, n) = 1$:
    `Papers.arxiv_2507_11666.wSum_add_wSum_sub_of_coprime`, establishing
    $$\mathbf{W}_n(a) + \mathbf{W}_n(n - a) = \frac{1}{2} n^2 (n - 1).$$

## Source & Attribution

- **Title**: *On a family of sums of powers of the floor function and their links with generalized Dedekind sums*
- **Author(s)**: Steven Brown
- **Copyright**: Copyright © 2025 Steven Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11666 (`arXiv:2507.11666v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, reciprocity identities, Euclidean remainder formulas, and generalized Dedekind sum expansions across Sections 1–5 of `arXiv:2507.11666v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms or omitted sections. All paper-specific declarations reside in `namespace Papers.arxiv_2507_11666` (building on `Real.periodicBernoulli 1` for the midpoint-regularized sawtooth function and `GaussSum.dedekindSum` for the classical Dedekind sum) and are exported via `Papers/arxiv_2507_11666.lean`.

## Mathematical Overview & Section-to-Module Mapping

For integers $r \ge 0$ and $n, m \ge 1$, the paper investigates the floor-power sums

$$\mathbf{S}_r(n, m) := \sum_{k=1}^{n-1} \left\lfloor \frac{k m}{n} \right\rfloor^r$$

together with the Faulhaber sums $\mathbf{F}_r(n) := \sum_{i=0}^n i^r$, the modular remainder correlation sums $\mathbf{W}_n(a, b) := \sum_{k=1}^{n-1} (a k \bmod n)(b k \bmod n)$ and $\mathbf{W}_n(a) := \mathbf{W}_n(a, 1)$, the classical Dedekind sum $s(b, a)$, and Zagier's higher-dimensional Dedekind sums $\delta(b; a_1, \dots, a_n)$.

| Paper Section (`arXiv:2507.11666v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1.1 Notations, §1.2 General considerations (Props. 1–2), §2.1 Formula for $\mathbf{S}_1(n, m)$ | `Papers/arxiv_2507_11666/Basic.lean` | Core definitions (`floorPowerSum`, `faulhaberSum`, `genDedekindSum`, `wSum2`, `wSum`, `euclidAuxF`, `euclidSeq`, `euclidLen`), remainder and summation formulas for `Real.periodicBernoulli 1` and `GaussSum.dedekindSum` (`periodicBernoulli_one_div_of_not_dvd`, `dedekindSum_cast_eq_sum_Icc`, `dedekindSum_cast_eq_sum_Ico`), floor negation lemma (`floor_add_floor_neg`), coprime binomial relation (`floorPowerSum_coprime_binomial_rel`, generalized to all $r \in \mathbb{N}$), gcd decomposition (`floorPowerSum_mul_decomp`, `floorPowerSum_gcd_decomp`), and closed forms for $\mathbf{S}_0(b, a)$ and $\mathbf{S}_1(n, m)$ (`floorPowerSum_zero_eq`, `floorPowerSum_one_coprime`, `floorPowerSum_one_eq`). |
| §2.2 Formula for $\mathbf{S}_2(n, m)$, §2.3 Formula for $\mathbf{S}_3(n, m)$ | `Papers/arxiv_2507_11666/LowPowers.lean` | Expressions for $\mathbf{S}_2(b, a)$, $\mathbf{S}_2(n, m)$, $\mathbf{S}_3(b, a)$, and $\mathbf{S}_3(n, m)$ in terms of $\mathbf{W}_b(a)$ (`floorPowerSum_two_coprime`, `floorPowerSum_two_eq_wSum`, `floorPowerSum_three_coprime`, `floorPowerSum_three_eq_wSum`). |
| §3.1 Basic properties of $\mathbf{W}$ (Props. 3–4), §3.2 Calculation of $\mathbf{W}_b(a)$ when $\gcd(a, b) = 1$ | `Papers/arxiv_2507_11666/ModProductSum.lean` | Remainder invariance (`wSum2_mod`), coprime dilation invariance (`wSum2_mul_right_of_coprime`), modular inverse symmetry (`wSum_eq_of_mul_mod_eq_one`), exact reflection identity $\mathbf{W}_n(a) + \mathbf{W}_n(n - a) = \frac{1}{2} n^2 (n - \gcd(a, n))$ (`wSum_add_wSum_sub_eq_gcd`), coprime specialization (`wSum_add_wSum_sub_of_coprime`), non-coprime counterexample (`wSum_four_two_counterexample`), gcd reduction (`wSum_gcd_decomp`), and identity relating $\mathbf{W}_b(a)$ to $\mathbf{S}_2(a, b)$ (`wSum_coprime_eq_floorPowerSum_two`). |
| §3.3 Euclidean algorithm formula for $\mathbf{W}_a(b)$, §4 Reciprocity laws (Thms. 5–7), §4.1–4.2 Classical Dedekind sum | `Papers/arxiv_2507_11666/ReciprocityAndEuclid.lean` | Reciprocity laws for $\mathbf{S}_2$, $\mathbf{W}$, and $\mathbf{S}_3$ (`floorPowerSum_two_reciprocity`, `wSum_reciprocity`, `floorPowerSum_three_reciprocity`), Euclidean recursion and alternating remainder sum for $\mathbf{W}_a(b)$ (`wSum_induction_step`, `existsUnique_euclidSeq_eq_one`, `wSum_eq_euclidSeq_sum`), relation between $\mathbf{W}_a(b)$ and `GaussSum.dedekindSum` (`dedekindSum_eq_wSum_sub`, `wSum_eq_dedekindSum`), Dedekind's reciprocity law (`dedekindSum_reciprocity`), Euclidean formulas for `GaussSum.dedekindSum` (`dedekindSum_eq_euclidSeq_sum`, `dedekindSum_eq_euclidSeq_sum_swap`), and concrete multi-step benchmarks. |
| §5 Expression of $\mathbf{S}_r(b, a)$ via generalized Dedekind sums (Prop. 8) | `Papers/arxiv_2507_11666/GeneralizedDedekind.lean` | Odd-length vanishing (`genDedekindSum_eq_zero_of_odd`), empty-tuple evaluation (`genDedekindSum_nil`), degree-two link with `GaussSum.dedekindSum` (`genDedekindSum_pair_one_eq_dedekindSum`), trinomial expansion of $\mathbf{S}_r(b, a)$ in terms of $\delta(b; 1, \dots, 1, a, \dots, a)$ (`floorPowerSum_eq_sum_genDedekindSum`, `floorPowerSum_eq_triple_sum_genDedekindSum`), and independent derivation of $\mathbf{S}_1(b, a)$ (`floorPowerSum_one_coprime_via_genDedekindSum`). |

## Formalization Context

- **Proposition 3(iv)**: See `## Formalization Notes` for a statement discrepancy in Section 3.1, Proposition 3(iv) when $\gcd(a, n) > 1$, together with the general $\gcd$-adjusted identity and the coprime specialization proved in `ModProductSum.lean`.
- **Minor generalizations**: Proposition 1 (`floorPowerSum_coprime_binomial_rel`) and Proposition 8 (`floorPowerSum_eq_sum_genDedekindSum`) hold for all $r \in \mathbb{N}$ under $\gcd(a, b) = 1$, and Equations (19) and (22) hold for all positive coprime $a, b$ without requiring $a < b$; Section 4.2 includes closed-form Euclidean expressions for $s(b, a)$ initialized at both $(u_0, u_1) = (a, b)$ and $(u_0, u_1) = (b, a)$.
