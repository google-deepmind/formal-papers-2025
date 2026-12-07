# Three combinatorial sums involving central binomial coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Three combinatorial sums involving central binomial coefficients* by
Kunle Adegoke and Robert Frontczak (`arXiv:2505.09636`).

## Formalization Notes

The notes below record mathematical discrepancies observed when formalizing the compiled source of
Kunle Adegoke and Robert Frontczak, *Three combinatorial sums involving central binomial
coefficients* (`arXiv:2505.09636`, `main.tex`).

### 1. Sign Typo in Section 2, Corollary 2 (`r = 2` Odd-Harmonic Sum)

- **Source location**: Section 2, Corollary 2, Eq. (18) (`arXiv:2505.09636`).
- **Note**: The printed identity states
  $$\sum_{k=0}^n 2^{-2k} k^2 \binom{2k}{k} O_k = \frac{n}{15} 2^{-2n} \binom{2n}{n} \left( (3n + 2)(2n + 1) O_n - \frac{2}{15} (9n - 7)(n - 1) \right).$$
  The linear factor $(9n - 7)$ in the remainder term has a minus sign instead of a plus sign; the
  correct factor is $(9n + 7)$. Note that Remark 1 (Eq. (21)) uses the corrected equivalent form
  $(3n + 2) O_{n+1} - \frac{1}{15}(9n + 16)$.
- **Counterexample**: At $n = 2$, $O_1 = 1$ and $O_2 = 4/3$, so the left-hand side evaluates to
  $$S_2^O(2) = 0 + \frac{1}{4}\cdot 1^2 \cdot \binom{2}{1} \cdot 1 + \frac{1}{16}\cdot 2^2 \cdot \binom{4}{2} \cdot \frac{4}{3} = \frac{1}{2} + 2 = \frac{5}{2},$$
  whereas the printed right-hand side gives
  $$\frac{2}{15}\cdot \frac{3}{8} \left( 8 \cdot 5 \cdot \frac{4}{3} - \frac{2}{15}(18 - 7)(2 - 1) \right) = \frac{1}{20}\left(\frac{160}{3} - \frac{22}{15}\right) = \frac{389}{150} \ne \frac{5}{2}.$$
  Verified in Lean by `Papers.arxiv_2505_09636.sumSO_two_paper_erratum_counterexample`.
- **Formalized statement**: `Papers.arxiv_2505_09636.sumSO_two` proves for every $n \in \mathbb{N}$:
  $$\sum_{k=0}^n 2^{-2k} k^2 \binom{2k}{k} O_k = \frac{n}{15} 2^{-2n} \binom{2n}{n} \left( (3n + 2)(2n + 1) O_n - \frac{2}{15} (9n + 7)(n - 1) \right).$$

### 2. Index Bounds and Proof Typos

- Section 4 (Theorem 6 / Eq. (33), Theorem 8 / Eq. (44), Theorem 9 / Eq. (50), Propositions 2, 3,
  and 6 / Eqs. (39), (40)–(41), and (51), and Proposition 1 / Eqs. (35)–(38)): the compiled
  formulas tacitly restrict the right-hand summation index to $k \le n$ (and $n \ge r$ in
  Proposition 1), keeping $n - k \ge 0$ in binomial coefficients, $r$-Stirling subscripts, and
  $\binom{n}{k}^{-1}$; similarly Proposition 7 (Eq. (54)) and its $r = 0$ specialization
  immediately preceding Eq. (55) require $k < n$ ($1 \le n$ for the $r = 0$ specialization) so that
  $O_{n - k - 1}$ has a nonnegative index (the $k = n$ summand on the left-hand side of Eq. (54)
  vanishes). Our formalization makes these domain bounds explicit via `min r n`, `min (r + 1) n`,
  `_of_le`, `_of_lt`, and `hn : 1 ≤ n`, while Propositions 4 and 5 (Eqs. (48) and (49)) hold
  unconditionally over $0 \le k \le r$ since $\binom{n}{k} = 0$ for $k > n$.
- Minor notation typos inside proofs (the formal theorems themselves are unaffected):
  1. Section 1 (discussion of $P_r(x)$ following Eq. (9)) refers to the degree of $P_r(x)$ as
     "$m - 1$" instead of "$r - 1$" (formalized as `r - 1` in `bataillePoly_natDegree`).
  2. Section 2 (proof of Theorem 3) writes $\sum_{j=0}^r \binom{r+1}{j} k^j (-1)^{r-j} S_j(n)$ with
     a leftover $k^j$ factor inside the sum after $w_k k^j$ was already summed into $S_j(n)$.
  3. Section 4 (proof of Proposition 3) states $H_{1/2 - k} = 2 O_{k - 1} - 2 \ln 2$ without the
     $k \ge 1$ guard (at $k = 0$, $H_{1/2} = 2 - 2\ln 2$), and Section 4 (proof of Proposition 4)
     contains the typographical slip $H_{k + 12}$ in place of $H_{k + 1/2}$ (handled in
     `harmonicExt_half_sub_nat` and `harmonicExt_nat_add_half_sub`).

## Source & Attribution

- **Title**: *Three combinatorial sums involving central binomial coefficients*
- **Author(s)**: Kunle Adegoke, Robert Frontczak
- **Copyright**: Copyright © 2025 Kunle Adegoke, Robert Frontczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09636 (`arXiv:2505.09636v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in the compiled LaTeX source
(`main.tex`, `arXiv:2505.09636`) are formalized in Lean 4 with standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), zero `sorry`s, and no external axioms.

The rational central binomial and harmonic identities are proved directly over `ℚ` (with
polynomial factorizations over `Polynomial ℚ` and real coercions to `PaperLib`), while Section 4's
differentiation of generalized binomial coefficients `Ring.choose` is formalized over `ℂ` using
`harmonicExt z = Complex.digamma (z + 1) + Real.eulerMascheroniConstant` away from integer poles
and then specialized to `ℚ` at half-integer points `t = ±1/2`.

One mathematical discrepancy in the compiled source is documented and repaired with an explicit
counterexample in `## Formalization Notes`: Section 2, Corollary 2 (Eq. (18)), where the printed
linear factor `(9n - 7)` in the $r = 2$ odd-harmonic formula is `(9n + 7)` (`sumSO_two` proves the
corrected formula; `sumSO_two_paper_erratum_counterexample` refutes the printed formula at `n = 2`).
In Section 4, identities whose right-hand sides involve `n - k` (Eqs. (33), (39), (40)–(41), (44),
(50), and (51)) or `O_{n - k - 1}` (Proposition 7 / Eq. (54) and its $r = 0$ specialization
preceding Eq. (55)) make the nonnegative summation domain explicit via `min r n` / `min (r + 1) n`
/ `1 ≤ n` alongside the `r ≤ n` / `r < n` cases (Propositions 4 and 5 / Eqs. (48) and (49) hold
unconditionally over `0 ≤ k ≤ r`).

## Module Map

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2505_09636.Preliminaries` | Section 1 (Eqs. (1)–(13)) | `oddHarmonic`, `centralBinomWeight`, `sumS`, `sumSO`, `sumSH`, `sumS2H`, Riordan identity & dual, Bataille recursion & polynomials, `sumSO_zero`, `harmonicExt` |
| `Papers.arxiv_2505_09636.HarmonicSums` | Sections 2–3 (Theorems 1, 3, 5; Corollaries 2, 4; Remark 1; Eqs. (14)–(30)) | `sumSO_rec`, `sumSO_one`–`sumSO_three`, `sumSO_two_paper_erratum_counterexample`, `sumSO_one_mod`–`sumSO_three_mod`, `sumSH_zero`, `sumSH_rec`, `sumSH_one`–`sumSH_three`, `sumS2H_zero`, `sumS2H_rec`, `sumS2H_one` |
| `Papers.arxiv_2505_09636.GouldIdentities` | Section 4 (Lemma 1; Theorems 6, 8, 9; Proposition 1; Eqs. (31)–(38), (44)–(47), (50)) | Alternating Stirling / $r$-Stirling sums, exponential iterated derivatives, Gould identities, `hasDerivAt_ringChoose`, and harmonic-binomial theorems |
| `Papers.arxiv_2505_09636.ClosedForms` | Section 4 (Propositions 2–7; Corollary 7; Eqs. (39)–(43), (48)–(49), (51)–(56)) | Stirling and $r$-Stirling closed forms for `sumSO` and companion central-binomial odd-harmonic sums |
| `Papers.arxiv_2505_09636` | Umbrella | Re-exports all four modules above |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2505_09636
```
