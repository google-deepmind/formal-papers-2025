# An Unexpected Connection Between the Discrete Zeta Function and the Erdős–Straus Conjecture Under Mballa's Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philemon Urbain Mballa, *"An Unexpected Connection Between the Discrete Zeta Function and the Erdős–Straus Conjecture Under Mballa's Conjecture"*, `arXiv:2505.08716v1` (`math.NT`, May 2025).

## Formalization Notes

Source paper: Philemon Urbain Mballa, *"An Unexpected Connection Between the Discrete Zeta Function and the Erdős–Straus Conjecture Under Mballa's Conjecture"*, `arXiv:2505.08716v1` (`math.NT`, May 2025).

All counterexamples and amended statements below are verified in `Papers/arxiv-2505.08716/Defs.lean` and `Papers/arxiv-2505.08716/DiscreteZeta.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lower Bound $x \ge \lfloor n / 4 \rfloor + 1$ in Section 2 (`main.tex:64-67` vs. `main.tex:52, 71, 84, 312`)

- **Source text (`main.tex:64-67`)**: The initial display of Mballa's Conjecture asks that for every $n \ge 2$, there exist $(x, t) \in (\mathbb{N}^*)^2$ and $q \in \mathbb{N}$ satisfying $t^2(4x - n)^2 - 2nxt = q^2$, without repeating the lower bound $x \ge \lfloor n / 4 \rfloor + 1$ introduced in Section 1 (`main.tex:52-54`), assumed in the constructive theorem immediately following (`main.tex:71`), and stated as part of Mballa's Conjecture in the appendix (`main.tex:312`: $x > \lfloor n / 4 \rfloor$). Line 84 then deduces that Mballa's Conjecture implies the Erdős–Straus Conjecture from the constructive theorem of lines 71–82.
- **Discrepancy if $x \ge \lfloor n / 4 \rfloor + 1$ is omitted**: When $n = 4k + 1$ ($k \ge 1$), setting $x = k \ge 1$, $t = 2nk \ge 1$, and $q = 0$ gives $4x - n = -1$, so $t^2(4x - n)^2 - 2nxt = 0 = q^2$ holds trivially (`Papers.arxiv_2505_08716.unguarded_mballa_eq_holds_all`), while the formulas $y = t(4x - n) - q$ and $z = t(4x - n) + q$ produce negative integers $y = z = -2nk < 0 \notin \mathbb{N}^*$. Explicitly, at $n = 5$, $(x, t, q) = (1, 10, 0)$ yields $y = z = -10 < 0$ (`Papers.arxiv_2505_08716.unguarded_mballa_five_neg_denominators`), whereas $(x, t, q) = (2, 4, 8)$ satisfies $x \ge \lfloor 5 / 4 \rfloor + 1 = 2$ and yields positive denominators $(y, z) = (4, 20)$ (`Papers.arxiv_2505_08716.isMballaSolution_five`).
- **Formalization repair**: `Papers.arxiv_2505_08716.IsMballaSolution` and `Papers.arxiv_2505_08716.MballaConjecture` include `n / 4 + 1 ≤ x`, matching `main.tex:52, 71, 312` and allowing `Papers.arxiv_2505_08716.mballaConjecture_imp_erdosStrausConjecture` (`main.tex:84`) to be proved cleanly.

### 2. Strict vs. Non-Strict Lower Bound on $x_n(s)$ in Section 3 (`main.tex:94` vs. `main.tex:137`)

- **Source text (`main.tex:94`)**: In the Section 3 construction for $n \ge 2$ and $s > 1$, the lower bound on $x_n(s)$ is printed with a strict inequality $x_n(s) > \lfloor n^s / 4 \rfloor + 1$, whereas Section 4 (`main.tex:137`) writes the non-strict inequality $x_n(s) \ge \lfloor n^s / 4 \rfloor + 1$ (equivalently $x_n(s) > \lfloor n^s / 4 \rfloor$, as in `main.tex:402`).
- **Counterexample to the strict inequality at $(n, s) = (2, 2)$**: For $n = 2 \ge 2$ and $s = 2 > 1$, we have $n^s = 4$ and $\lfloor 2^2 / 4 \rfloor + 1 = 2$. For every integer $x \ge 3$ and $t \ge 1$, the quantity $t^2(4x - 4)^2 - 8tx$ satisfies
  $$(4t(x - 1) - 2)^2 < t^2(4x - 4)^2 - 8tx < (4t(x - 1) - 1)^2,$$
  so it lies strictly between consecutive integer squares and cannot equal $q^2$ for any $q \in \mathbb{N}$ (`Papers.arxiv_2505_08716.not_exists_strict_mballa_two_sq`). By contrast, at the boundary $x = \lfloor 2^2 / 4 \rfloor + 1 = 2$, $(x, t, q) = (2, 1, 0)$ satisfies the equation and gives $(y, z) = (4, 4)$ (`Papers.arxiv_2505_08716.isMballaSolution_two_sq`).
- **Formalization repair**: Section 3 and Section 4 in `Papers/arxiv-2505.08716/DiscreteZeta.lean` use the non-strict bound `(n ^ s) / 4 + 1 ≤ zetaX hM s hs n hn` (`main.tex:137`), under which $x_n(s) > n^s / 4$ (`eq:1`, `main.tex:140`) and all downstream convergence and zeta-value identities hold without modification.

## Source & Attribution

- **Title**: *An Unexpected Connection Between the Discrete Zeta Function and the Erdos-Straus Conjecture Under Mballa's Conjecture*
- **Author(s)**: Philemon Urbain Mballa
- **Copyright**: Copyright © 2025 Philemon Urbain Mballa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08716 (`arXiv:2505.08716`, version `arXiv:2505.08716v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2505_08716.MballaConjecture` (open conjecture from `arXiv:2505.08716v1`, §2 / `arXiv:2502.20935`; passed explicitly as `(hM : Papers.arxiv_2505_08716.MballaConjecture)` rather than as a kernel axiom).

## Scope & Foundations

Every theorem in `Papers.arxiv_2505_08716` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Open-conjecture hypotheses**: Results in the paper that are stated "under Mballa's Conjecture" take the explicit hypothesis `(hM : Papers.arxiv_2505_08716.MballaConjecture)`. The Erdős–Straus Conjecture is represented by the shared predicate `Nat.ErdosStrausConjecture` (and ordered positive triples by `Nat.IsErdosStrausSolution`) from `PaperLib.NumberTheory.ErdosStraus.Basic`.
- **Riemann zeta function**: Values $\zeta(s)$ for integer $s > 1$ are formalized via `RiemannZeta.riemannZetaReal` (`PaperLib.NumberTheory.LSeries.RealZeta.Basic`) as well as complex `riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`).
- **Source boundary notes**: Two minor boundary discrepancies in the LaTeX text (`main.tex:64-67` and `main.tex:94`) are documented in `## Formalization Notes` alongside formal counterexample theorems and repaired using the lower bound $x \ge \lfloor n / 4 \rfloor + 1$ stated in `main.tex:52, 71, 137, 312`.
- **Computational appendices**: The Python verification scripts in the appendices (`main.tex:222-463`) are numerical illustrations and carry no separate theorem obligations beyond the analytic partial-sum convergence established in `Papers.arxiv_2505_08716.tendsto_partialSum_zetaM` (`main.tex:199-210`).

## Module Map & Source Correspondence

| Module | Source sections (`main.tex`, `arXiv:2505.08716v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2505.08716.lean` | Umbrella export | Re-exports `Defs` and `DiscreteZeta` |
| `Papers/arxiv-2505.08716/Defs.lean` | §1 Introduction (`main.tex:40-60`), §2 Mballa's Conjecture (`main.tex:62-85`), boundary notes | `unit_fraction_eq_iff_sub_div_eq`, `nat_div_four_eq_floor_rat`, `div_four_add_one_le_of_unit_fraction_eq`, `IsMballaSolution`, `mballaY`, `mballaZ`, `IsMballaSolution.four_div_eq_unit_fractions`, `IsMballaSolution.exists_isErdosStrausSolution`, `MballaConjecture`, `mballaConjecture_imp_erdosStrausConjecture`, `exists_isMballaSolution_of_mod_four_ne_one`, `isMballaSolution_five`, `isMballaSolution_two_sq`, `unguarded_mballa_eq_holds_all`, `unguarded_mballa_five_neg_denominators`, `not_exists_strict_mballa_two_sq` |
| `Papers/arxiv-2505.08716/DiscreteZeta.lean` | §3 Construction of the Functional Identity (`main.tex:86-111`), §4 Convergence of $\zeta_M(s)$ (`main.tex:113-196`), §5 Numerical Evidence remark (`main.tex:197-211`) | `summable_four_div_add_two_pow`, `tsum_four_div_add_two_pow`, `zetaX`, `zetaT`, `zetaQ`, `zetaY`, `zetaZ`, `zetaM`, `zeta_unit_fraction_eq`, `summable_mballa_series_direct`, `summable_zetaM_terms_direct`, `series_linearity`, `one_div_x_lt_four_div_pow`, `summable_one_div_mballa_x`, `summable_one_div_zetaX`, `abs_one_div_y_add_one_div_z_conjugate`, `abs_one_div_y_add_one_div_z_eq`, `abs_four_mul_sub_pow_div_le`, `abs_one_div_y_add_one_div_z_lt_eight_div_pow`, `summable_abs_one_div_y_add_one_div_z`, `summable_one_div_y_add_one_div_z`, `summable_zetaM_terms_by_linearity`, `tendsto_partialSum_zetaM_by_linearity`, `mballa_tsum_eq_four_mul_riemannZetaReal_sub_one`, `zetaM_eq_four_mul_riemannZetaReal_sub_one`, `ofReal_zetaM_eq_four_mul_riemannZeta_sub_one`, `tendsto_partialSum_zetaM`, `four_mul_riemannZetaReal_odd_sub_one_eq_zetaM` |
