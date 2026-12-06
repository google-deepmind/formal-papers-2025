module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "The
   Discriminant of the Characteristic Polynomial of the $k$th Fibonacci sequence is not a member
   of the $k$th Lucas sequence", arXiv:2504.02514, https://arxiv.org/abs/2504.02514. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Discriminant
public import Papers.arxiv_2504_02514.Defs

import Papers.arxiv_2504_02514.Bounds
import Papers.arxiv_2504_02514.CaseR12
import Papers.arxiv_2504_02514.CaseR3ToK
import Papers.arxiv_2504_02514.GrowthBounds

/-!
# Main Theorem: Nonexistence of Solutions to $L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$

This module combines all cases (`r = 0`, `r \in \{1, 2\}`, and `3 \le r \le k`) together with the
growth bounds for $k$ and $n$ to prove the main theorem of Batte and Luca (`arXiv:2504.02514v1`):
for all integers $k \ge 2$ and $n \ge 0$, the $k$-generalized Lucas number $L_n^{(k)}$ does not
equal $\lvert\mathrm{Disc}(g_k)\rvert$.

## Main declarations

- `Papers.arxiv_2504_02514.no_main_solution`: impossibility of `IsMainSolution k n` for all
  `k n : ℕ`.
- `Papers.arxiv_2504_02514.theorem_main`: for all `k : ℕ` with `2 ≤ k` and `n : ℤ` with
  `0 ≤ n`, `Int.kGenLucas k n ≠ |(Polynomial.kGenFibCharPoly k).discr|`.

## Source correspondence

Formalizes Theorem 1.1 (`\label{thm1.1}`, lines 78--84) and the synthesis of Section 6
(lines 489--737) of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`).

## Formalization Notes

None in `thm1.1` itself; see `README.md#formalization-notes` for the two statement
discrepancies in intermediate bounds of Sections 6.2 and 6.4.
-/

public section

namespace Papers.arxiv_2504_02514

open PaperLib

/-- There are no pairs `(k, n) : ℕ × ℕ` satisfying `2 ≤ k` and
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$. -/
theorem no_main_solution {k n : ℕ} (hsol : IsMainSolution k n) : False := by
  obtain ⟨hk200, hn_lo, hn_hi⟩ := lemma_n_bounds hsol
  obtain ⟨hk_lt, _⟩ := lemma_k_n_abs_bounds hsol hk200
  have hlog_gamma := abs_log_gamma_lt hsol hk200
  set r : ℕ := n % (k + 1)
  by_cases hr0 : r = 0
  · exact no_solution_of_r_eq_zero hsol hr0
  · by_cases hr12 : r = 1 ∨ r = 2
    · exact no_solution_of_r_eq_one_or_two_of_bounds hsol hk200 hn_lo hn_hi hr12
    · have hr3 : 3 ≤ r := by omega
      exact no_solution_of_three_le_r_of_bounds hsol hk200 hk_lt hn_lo hn_hi hlog_gamma hr3

/-- For every integer $k \ge 2$ and integer $n \ge 0$, the $k$-generalized Lucas number
$L_n^{(k)}$ is never equal to the absolute value of the discriminant of the characteristic
polynomial $g_k(X) = X^k - X^{k-1} - \cdots - 1$. -/
theorem theorem_main {k : ℕ} {n : ℤ} (hk : 2 ≤ k) (hn : 0 ≤ n) :
    Int.kGenLucas k n ≠ |(Polynomial.kGenFibCharPoly k).discr| := by
  intro heq
  have hnat : Int.kGenLucas k (n.toNat : ℤ) = |(Polynomial.kGenFibCharPoly k).discr| := by
    simpa only [Int.toNat_of_nonneg hn] using heq
  exact no_main_solution ((isMainSolution_iff k n.toNat).mpr ⟨hk, hnat⟩)

end Papers.arxiv_2504_02514
