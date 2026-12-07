# A generalization of Dumas irreducibility criterion (`arXiv:2505.08549v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jitender Singh, *"A generalization of Dumas irreducibility criterion"* (`arXiv:2505.08549v3`, *Archiv der Mathematik*, 2026).

## Formalization Notes

All compiled statements in Jitender Singh, *"A generalization of Dumas irreducibility criterion"* (`arXiv:2505.08549v3`, `DumasGeneralizedv6.tex`) have been formalized. Three minor boundary and sign conditions in the source text require refinement for universal validity, and Lemma 8 is formalized with an explicit nondegeneracy hypothesis ($a_0 \ne 0$) and a sharper 4-case pair dichotomy; each is documented below together with compiling Lean witnesses on genuine polynomial and discrete valuation ring carriers.

### 1. Remark after Theorem 1 (Section 2, `DumasGeneralizedv6.tex`)

- **Source statement**: For any field $\mathbb{K}$ and integers $1 \le \ell < j < 2j = n$ with $\ell \ne j - \ell$, the polynomial
  $$f(1/x, y) = x^{-\ell}(1 + y^{j-\ell}) + x^{-j+\ell+1}y^\ell + y^j + y^{j+\ell} + (1 - x^{-j+\ell+1})y^{2j-\ell} + y^{2j} \in \mathbb{K}[1/x]_{(1/x)}[y]$$
  satisfies hypothesis (ii) of Theorem 1, asserting $\frac{v_\infty(a_\ell(1/x))}{j-\ell} = 1 - \frac{1}{j-\ell} < 1 = \min_{i \ne \ell, i < j}\left\{\frac{v_\infty(a_i(1/x))}{j-i}\right\}$.
- **Note**: At $i = 0$ (which satisfies $0 < j$ and $0 \ne \ell$ since $1 \le \ell < j$), one has $a_0(1/x) = x^{-\ell}$, so $\frac{v_\infty(a_0(1/x))}{j - 0} = \frac{\ell}{j} < 1$. Hence $\frac{v_\infty(a_\ell(1/x))}{j-\ell} = \frac{j-\ell-1}{j-\ell} < \frac{\ell}{j}$ holds if and only if $(j - \ell)^2 < j$.
- **Counterexample**: `Papers.arxiv_2505_08549.remark_theorem1_counterexample_small_j` (`NewtonFactorization.lean`) verifies that at $\ell = 1, j = 4$ (where $(4 - 1)^2 = 9 \not< 4$), $\frac{v_\infty(a_1)}{3} = \frac{2}{3} > \frac{1}{4} = \frac{v_\infty(a_0)}{4}$.
- **Formalized statement**: `Papers.arxiv_2505_08549.sharpness_generalized_dumas_dvr` and `sharpness_generalized_dumas_poly_localization` establish the construction under the exact necessary and sufficient condition $(j - \ell)^2 < j$ (instantiated concretely on $\mathbb{K}[X]_{(X)}$ at $\ell = 3, j = 5$).

### 2. Lemma 8 (Section 3, `DumasGeneralizedv6.tex`)

- **Source statement**: For $1 \le \ell + 1 \le j \le n$, if (i) $v(a_j) = 0$, (ii) $\frac{v(a_\ell)}{j-\ell} < \frac{v(a_i)}{j-i}$ for $0 \le i \le j-1$ ($i \ne \ell$), (iii) $\gcd(v(a_\ell), j-\ell) = 1$, and for $\ell > 1$, (iv) $\frac{v(a_0) - v(a_\ell)}{\ell} > \frac{v(a_0) - v(a_i)}{i}$ ($1 \le i \le \ell - 1$) and (v) $\gcd(v(a_0) - v(a_\ell), \ell) = 1$, then any factorization $f(x) = f_1(x)f_2(x)$ in $R[x]$ satisfies $v(f_1(0)) \in \{0, v(a_\ell)\}$ or $v(f_2(0)) \in \{0, v(a_\ell)\}$.
- **Note**: `DumasGeneralizedv6.tex` already uses `>` in (iv) and concludes $\{0, v(a_\ell)\}$ (since when $j < n$, one factor can carry both negative-slope edges of the Newton polygon while the other carries only nonnegative-slope edges, giving $(v(f_1(0)), v(f_2(0))) \in \{(v(a_0), 0), (0, v(a_0))\}$). The formalization makes explicit the implicit nondegeneracy assumption $a_0 \ne 0$ (so $v(a_0) - v(a_\ell)$ and $v(a_0) - v(a_i)$ are finite) and proves the sharper 4-case pair dichotomy below, which implies the `v6` conclusion.
- **Witness for the `0` case**: `Papers.arxiv_2505_08549.lemma8_literal_counterexample_nonconstant` (`ConstantTermValuation.lean`) constructs $f(X) = (8 + 6X + X^2)(1 + 2X)$ over $\mathbb{Z}_{(2)}$ with $\ell = 1, j = 2, n = 3$: $f$ is primitive of degree $3$ and both factors are nonconstant, with $v_2(f_1(0)) = 3$, $v_2(f_2(0)) = 0$, and $v_2(a_1) = 1$, illustrating why $0$ cannot be omitted from $\{0, v(a_\ell)\}$.
- **Formalized statements**: `Papers.arxiv_2505_08549.generalized_dumas_constant_term_valuation` proves $(v(f_1(0)), v(f_2(0))) \in \{(v(a_0), 0), (0, v(a_0)), (v(a_\ell), v(a_0) - v(a_\ell)), (v(a_0) - v(a_\ell), v(a_\ell))\}$, and `generalized_dumas_constant_term_valuation_of_nonunit` proves $v(f_1(0)) = v(a_\ell)$ or $v(f_2(0)) = v(a_\ell)$ whenever both $f_1(0)$ and $f_2(0)$ are non-units in $R$. (For $\ell = 0$, Lemma 9 holds unconditionally as stated, including $a_0 = 0$; see `dumas_constant_term_valuation_zero`.)

### 3. Theorem 3 and Corollary 4 (Section 2, `DumasGeneralizedv6.tex`)

- **Source statement**: Defines $d = a_0 / p^{v_p(a_0)}$ without absolute value, and asserts that if $j = n$ or every zero $\theta \in \mathbb{C}$ of $f$ satisfies $|\theta| > d$, then $f$ is irreducible in $\mathbb{Z}[x]$.
- **Note**: When $a_0 < 0$, $d = a_0 / p^{v_p(a_0)} \le -1 < 0$, so $|\theta| > d$ holds automatically for every $\theta \in \mathbb{C}$.
- **Counterexample**: `Papers.arxiv_2505_08549.theorem3_literal_counterexample` (`NewtonIrreducibility.lean`) verifies that $f(X) = -2 + 4X - X^2 - X^3 = (-2 + 2X + X^2)(1 - X) \in \mathbb{Z}[X]$ satisfies all hypotheses for $p = 2, j = 2$ with literal $d = -2 / 2^1 = -1$, yet $f$ is reducible.
- **Amended statements**: `Papers.arxiv_2505_08549.generalized_dumas_irreducible_int` and `generalized_dumas_irreducible_int_of_le` (`NewtonIrreducibility.lean`) define $d = |a_0| / p^{v_p(a_0)}$.

### 4. Example after Corollary 5 (Section 2, `DumasGeneralizedv6.tex`)

- **Source statement**: For any prime $p$ and any positive integers $k, m \ge 1$, the polynomial
  $$f(x) = p^k + \sum_{t=1}^k \sum_{s=1}^m p^t x^{(k-t)m + s} + x^{km+1} + x^{km+2} \in \mathbb{Z}[x]$$
  has no cyclotomic factor, has all complex zeros outside the closed unit disk, and is irreducible in $\mathbb{Z}[x]$.
- **Note**: When $k = 1$ and $m$ is odd, $f(-1) = 0$, so $\Phi_2(x) = x + 1$ divides $f(x)$.
- **Counterexample**: `Papers.arxiv_2505_08549.block_divisibility_family_reducible_of_k_eq_one_m_eq_one` (`NewtonIrreducibility.lean`) verifies $p + pX + X^2 + X^3 = (X + 1)(X^2 + p)$ at $k = 1, m = 1$.
- **Formalized statement**: `Papers.arxiv_2505_08549.block_divisibility_family_irreducible` proves that for all $k \ge 2$ or even $m \ge 1$, $f$ has no cyclotomic divisor, every complex zero $\theta$ satisfies $|\theta| > 1$, and $f$ is irreducible in $\mathbb{Z}[X]$.

## Source & Attribution

- **Title**: *A generalization of Dumas irreducibility criterion*
- **Author(s)**: Jitender Singh
- **Copyright**: Copyright © 2025 Jitender Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08549 (`arXiv:2505.08549`); DOI: https://doi.org/10.1007/s00013-026-02249-8; Archiv der Mathematik (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2505.08549v3` (`DumasGeneralizedv6.tex`).
- **Statement repairs**: Three boundary/sign conditions in the source text are repaired with compiling counterexamples on genuine polynomial and discrete valuation ring carriers, and Lemma 8 is formalized with an explicit `a_0 ≠ 0` hypothesis and sharper 4-case dichotomy; see `## Formalization Notes` for full details.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`NewtonFactorization.lean`](Papers/arxiv_2505_08549/NewtonFactorization.lean) | Sections 1–3 (Theorems A, B, 1; Corollary 2; Lemma 7) | Dumas's Newton-polygon product theorem, lattice-point counts on segments, generalized Dumas factor-degree lower bounds and irreducibility over discrete valuation rings, and sharpness constructions |
| [`ConstantTermValuation.lean`](Papers/arxiv_2505_08549/ConstantTermValuation.lean) | Section 3 (Lemmas 8, 9) | Constant-term valuation decomposition for polynomial factorizations over DVRs, the local-to-global bridge between $\mathbb{Z}$ and $\mathbb{Z}_{(p)}$, and compiling witnesses |
| [`NewtonIrreducibility.lean`](Papers/arxiv_2505_08549/NewtonIrreducibility.lean) | Sections 2–3 (Theorems 3, 6; Corollaries 4, 5; Remarks (1)–(3)) | Integer irreducibility criteria, complex root-location bounds, the explicit block-divisibility polynomial family, and the multi-prime bound on the number of irreducible factors with sharpness witness |

## Main Declarations (`namespace Papers.arxiv_2505_08549`)

- **Newton Polygons & Segment Lattice Points** (`NewtonFactorization.lean`):
  - `dumas_newtonPolygon_mul`, `dumas_newtonSlopes_mul` (Theorem B)
  - `latticePointCount_segment`, `no_interior_latticePoints_iff_coprime` (Lemma 7)
- **DVR Factorization & Irreducibility** (`NewtonFactorization.lean`):
  - `generalized_dumas_factor_degree`, `generalized_dumas_irreducible_of_eq` (Theorem 1)
  - `dumas_irreducible_dvr` (Theorem A)
  - `generalized_dumas_factor_degree_of_le`, `generalized_dumas_irreducible_of_le` (Corollary 2)
  - `sharpness_generalized_dumas_dvr`, `sharpness_generalized_dumas_poly_localization` (Remark after Theorem 1)
- **Constant-Term Valuation Dichotomy** (`ConstantTermValuation.lean`):
  - `generalized_dumas_constant_term_valuation`, `generalized_dumas_constant_term_valuation_of_nonunit` (Lemma 8, nondegeneracy `a_0 ≠ 0` explicit and 4-case dichotomy)
  - `dumas_constant_term_valuation_zero`, `dumas_constant_term_valuation_zero_int` (Lemma 9)
- **Integer Criteria, Root Bounds & Factor-Count Bound** (`NewtonIrreducibility.lean`):
  - `generalized_dumas_irreducible_int` (amended Theorem 3)
  - `norm_root_gt_of_constantCoeff_gt_sum` (Remark (1) after Theorem 3)
  - `norm_root_ge_one_of_antitone_pos_coeffs`, `norm_root_gt_one_of_antitone_pos_coeffs_of_no_cyclotomic` (Remarks (2)–(3) after Theorem 3)
  - `generalized_dumas_irreducible_int_of_le` (amended Corollary 4)
  - `generalized_dumas_irreducible_int_block_divisibility` (Corollary 5)
  - `block_divisibility_family_irreducible` (repaired Example after Corollary 5)
  - `irreducible_factors_card_le_of_dumas_primes`, `sharpness_irreducible_factors_card_le` (Theorem 6 and sharpness Remark)
