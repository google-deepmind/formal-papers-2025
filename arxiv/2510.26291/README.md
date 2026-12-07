# An Alternating Sum of the Floor Function of Square Roots

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Marc Chamberland and Karl Dilcher, *"An alternating sum of the floor function of square roots"* (`arXiv:2510.26291v1`, submitted October 30, 2025).

## Formalization Notes

All main theorems, propositions, remarks, and Conjecture 2.1 in Marc Chamberland and Karl Dilcher, *"An alternating sum of the floor function of square roots"* (`arXiv:2510.26291v1`, 2025-10-30, `alternating9.tex`) hold as stated. Two minor typographical slips in intermediate prose and display equations are recorded below together with their formal verification and repairs.

### 1. Section 2, Prose Preceding Display `(2.3)` (`alternating9.tex`, line 142, `arXiv:2510.26291v1`)

- **Compiled source text**: Introducing the paired-difference reformulation `(2.3)`–`(2.4)` of Theorem 1.1 and Eq. `(1.2)`, line 142 writes: *"The summand for $j = n$ in `(1.2)` is clearly 1, and we consider the differences $d_n(\ell) := \lfloor\sqrt{2\ell n}\rfloor - \lfloor\sqrt{(2\ell - 1)n}\rfloor$..."*
- **Note**: For odd $n \ge 1$, the $j = n$ summand in Eq. `(1.2)` is $(-1)^{n+1}\lfloor\sqrt{n \cdot n}\rfloor = n$ rather than $1$ (so it differs from $1$ for every odd $n \ge 3$, e.g. $3 \ne 1$ at $n = 3$). Using the actual value $n$ yields $\sum_{j=1}^n (-1)^{j+1}\lfloor\sqrt{jn}\rfloor = n - \sum_{\ell=1}^{(n-1)/2} d_n(\ell)$, so the stated equivalence with Eq. `(2.4)` ($\sum_{\ell=1}^{(n-1)/2} d_n(\ell) = (n - 1) / 2$) holds as written.
- **Lean witness**: `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_top_term` (exact value $n$ for all odd $n$), `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_top_term_ne_one` (for all odd $n \ge 3$), and `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_top_term_three` (concrete odd witness $n = 3$) in `Papers/arxiv_2510_26291/AlternatingFloorSqrt.lean`.
- **Amended identity**: `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_eq_sub_sum_floorSqrtDiff` and `Papers.arxiv_2510_26291.sum_alternating_floor_sqrt_eq_iff_sum_floorSqrtDiff`.

### 2. Section 3, Display `(3.8)` (`alternating9.tex`, lines 257–261, `arXiv:2510.26291v1`)

- **Compiled source text**: Substituting $N = \frac{n - 1}{2}$ and $s = k - \frac{1}{2}$ into the third right-hand term $\frac{1}{2 N^s}$ of Eq. `(3.6)` inside Eq. `(3.5)`, lines 257–261 write
  $$\sqrt{2}\sum_{k=1}^{\infty}\frac{(-1)^k}{(2k - 1) 8^k}\binom{2k}{k}\cdot\frac{1}{2}\cdot\left(\frac{1}{2n}\right)^{\frac{1}{2} - k} = \sqrt{2}\cdot\frac{-2}{1\cdot 8}\cdot\frac{\sqrt{2}}{2\sqrt{n - 1}} + O\!\left(n^{-3/2}\right) = -\frac{1}{4\sqrt{n}} + O\!\left(n^{-3/2}\right).$$
- **Note**: Because $N = \frac{n - 1}{2}$ and $s = k - \frac{1}{2}$, the factor $N^{-s} = N^{\frac{1}{2} - k}$ equals $\left(\frac{n - 1}{2}\right)^{\frac{1}{2} - k}$ (analogous to $\left(\frac{n - 1}{2}\right)^{\frac{3}{2} - k}$ in Eq. `(3.7)`) rather than $\left(\frac{1}{2n}\right)^{\frac{1}{2} - k}$. Since $\frac{1}{2} - k < 0$ for every $k \ge 1$, the printed factor $\left(\frac{1}{2n}\right)^{\frac{1}{2} - k} = (2n)^{k - \frac{1}{2}}$ grows exponentially with $k$: for every integer $n \ge 3$ (in particular every odd integer $n \ge 3$), the $k$-th term has absolute value at least $\frac{1}{4\sqrt{n}}$, so the literal series on the left-hand side does not converge. Note that the immediately following step in Eq. `(3.8)` already evaluates the $k = 1$ summand using the intended factor $\frac{1}{2}\left(\frac{n - 1}{2}\right)^{-1/2} = \frac{\sqrt{2}}{2\sqrt{n - 1}}$, so the downstream asymptotic Eq. `(1.3)` is completely unaffected.
- **Lean counterexample**: `Papers.arxiv_2510_26291.not_summable_literal_thirdZetaTerm` (for all integers $n \ge 3$) and `Papers.arxiv_2510_26291.not_summable_literal_thirdZetaTerm_three` (concrete odd witness $n = 3$) in `Papers/arxiv_2510_26291/AsymptoticSqrtSum.lean`.
- **Formalized statement**: Replacing $\left(\frac{1}{2n}\right)^{\frac{1}{2} - k}$ by $\left(\frac{n - 1}{2}\right)^{\frac{1}{2} - k}$ (`Papers.arxiv_2510_26291.thirdZetaTermSeries`) yields an absolutely convergent series for all $n \ge 2$ (`Papers.arxiv_2510_26291.summable_thirdZetaTermSeries`) satisfying $\mathrm{thirdZetaTermSeries}(n) = -\frac{1}{4\sqrt{n}} + O(n^{-3/2})$ as $n \to \infty$ (`Papers.arxiv_2510_26291.isBigO_thirdZetaTermSeries`).

## Source & Attribution

- **Title**: *An alternating sum of the floor function of square roots*
- **Author(s)**: Marc Chamberland, Karl Dilcher
- **Copyright**: Copyright © 2025 Marc Chamberland, Karl Dilcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26291 (`arXiv:2510.26291`, version `arXiv:2510.26291v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All definitions, intermediate lemmas, theorems, numbered equations, numerical approximations, and remarks in `arXiv:2510.26291v1` (`alternating9.tex`) are formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2510_26291`:

1. **Main Alternating Floor-Square-Root Identity (Section 1, Theorem 1.1, Eq. `(1.2)` & Section 2)**:
   For every odd integer $n \ge 1$,
   $$\sum_{j=1}^n (-1)^{j+1}\left\lfloor\sqrt{jn}\right\rfloor = \frac{n + 1}{2}$$
   (`sum_alternating_floor_sqrt_eq`, `alternatingFloorSqrtSum_eq`, `sum_Icc_int_alternating_floor_sqrt_eq`), proved via summation interchange (`alternatingFloorSqrtSum_eq_sum_ceil`), the odd-ceiling counting formula $\#\{1 \le k \le n \mid \lceil k^2 / n \rceil \text{ is odd}\}$ (`alternatingFloorSqrtSum_eq_card_odd_ceil`), and the reflection identity $\lceil (n - k)^2 / n \rceil = n - 2k + \lceil k^2 / n \rceil$ (`ceil_sub_sq_div`).

2. **Paired Differences, Table 1, and Unconditional Proof of Conjecture 2.1 (Section 2)**:
   For $d_n(\ell) := \lfloor\sqrt{2\ell n}\rfloor - \lfloor\sqrt{(2\ell - 1)n}\rfloor$, the formalization establishes the top-summand identity $(-1)^{n+1}\lfloor\sqrt{n^2}\rfloor = n$ (`alternatingFloorSqrtSum_top_term`), the equivalence with $\sum_{\ell=1}^{(n-1)/2} d_n(\ell) = (n - 1) / 2$ (`sum_alternating_floor_sqrt_eq_iff_sum_floorSqrtDiff`, `sum_floorSqrtDiff_eq`), verifies all sixteen entries of Table 1 at $n = 33$ (`map_floorSqrtDiff_33`) along with the explicit correspondences $1 \mapsto \{10, 11\}$, $2 \mapsto \{8\}$, $3 \mapsto \{6\}$, and proves **Conjecture 2.1** unconditionally (`exists_disjoint_zero_runs_floorSqrtDiff`), showing furthermore that the pairwise-disjoint consecutive zero runs associated to indices with $d_n(\lambda) \ge 2$ partition the entire zero set of $d_n$ on $[1, (n - 1) / 2]$ (`biUnion_zeroRunStart_eq_zero_set`, `mem_zero_set_iff_exists_zeroRunStart`).

3. **Unfloored Asymptotic Expansion & Numerical Constant (Section 1, Eq. `(1.3)` & Section 3)**:
   For odd integers $n \ge 1$,
   $$\sum_{j=1}^n (-1)^{j+1}\sqrt{jn} = \frac{n}{2} + C\sqrt{n} + \frac{1}{8} + O\!\left(\frac{1}{n}\right) \qquad (n \to \infty),$$
   where
   $$C = 1 + \sqrt{2}\sum_{k=1}^{\infty} \frac{(-1)^{k+1}}{(2k - 1) 8^k}\binom{2k}{k}\zeta\!\left(k - \tfrac{1}{2}\right) \simeq 0.3801$$
   (`alternatingSqrtConst`, `complexCast_alternatingSqrtConst`, `exists_abs_alternatingSqrtSum_sub_le`, `isBigO_alternatingSqrtSum_odd`, `isBigO_alternatingSqrtSum_two_mul_add_one`), together with the verified 4-decimal enclosure $0.38005 < C < 0.38015$ (`alternatingSqrtConst_approx`, `abs_alternatingSqrtConst_sub_lt` via second-order Euler–Maclaurin bounds `zetaEM2_bounds`), the fractional binomial expansion of $\sqrt{1 - x}$ (`hasSum_sqrt_one_sub`), the uniform Euler–Maclaurin trapezoid bound for $\sum_{m=1}^N m^{-s}$ (`abs_sum_rpow_neg_sub_zeta_le`, `isBigO_sum_rpow_neg_sub_zeta`), and the secondary series evaluations (`isBigO_secondZetaTermSeries`, `isBigO_thirdZetaTermSeries`). See [Formalization Notes](#formalization-notes) for two minor typographical notes (Section 2, line 142, and Section 3, Eq. `(3.8)`).

4. **Contextual Identities (Section 1, Eq. `(1.1)` & Section 4, Eq. `(4.1)`)**:
   The Bouniakowski / Pólya–Szegő prime sum $\sum_{j=1}^{(p-1)/4} \lfloor\sqrt{jp}\rfloor = (p^2 - 1) / 12$ for primes $p \equiv 1 \pmod 4$ (`sum_floor_sqrt_prime_mod_four_eq`) and the Liouville floor-quotient identity $\lfloor\sqrt{k}\rfloor = \sum_{d=1}^k \lambda(d)\lfloor k / d \rfloor$ (`floor_sqrt_eq_sum_liouville_mul_floor_div`).

## Module Layout

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2510_26291.lean` | Public re-export of all paper modules |
| Sections 1, 2, 4 | `Papers/arxiv_2510_26291/AlternatingFloorSqrt.lean` | Prime identity `(1.1)`, Theorem 1.1 and Eq. `(1.2)`, ceiling proof `(2.1)`–`(2.2)`, top-summand witness, paired differences `(2.3)`–`(2.4)`, Table 1, unconditional proof of Conjecture 2.1, and Liouville identity `(4.1)` |
| Section 3 (Eqs. `(3.1)`–`(3.6)`) | `Papers/arxiv_2510_26291/PairingAndEulerMaclaurin.lean` | Constant $C$ `(3.1)`, odd-$n$ pairing `(3.2)`, fractional binomial series `(3.3)`–`(3.5)`, and uniform Euler–Maclaurin zeta partial-sum estimate `(3.6)` |
| Sections 1 & 3 (Eqs. `(1.3)`, `(3.7)`–`(3.8)`) | `Papers/arxiv_2510_26291/AsymptoticSqrtSum.lean` | Integral and endpoint Euler–Maclaurin series `(3.7)`–`(3.8)`, literal-factor divergence counterexample, paired inner-sum asymptotic, and main $O(1/n)$ estimate `(1.3)` |
| Section 1 (`C ≈ 0.3801`) | `Papers/arxiv_2510_26291/ConstantApprox.lean` | Second-order Euler–Maclaurin bounds (`zetaEM2_bounds`) and verified 4-decimal enclosure $0.38005 < C < 0.38015$ (`alternatingSqrtConst_approx`, `abs_alternatingSqrtConst_sub_lt`) |
