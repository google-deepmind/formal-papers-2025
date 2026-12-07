# Batte–Luca (`arXiv:2504.02514v1`): $|\mathrm{Disc}(g_k)|$ Is Not a $k$-Generalized Lucas Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies encountered in the compiled LaTeX source of Herbert Batte and Florian Luca, *The Discriminant of the Characteristic Polynomial of the $k$th Fibonacci sequence is not a member of the $k$th Lucas sequence* (`arXiv:2504.02514v1`, `main.tex`), together with the formal counterexamples and amended statements proved in Lean 4. Neither discrepancy affects Theorem 1.1 (`Papers.arxiv_2504_02514.theorem_main`), which holds unconditionally as stated.

### 1. Quotient Bounds for $m = \lfloor n / (k + 1) \rfloor$ (`main.tex`, Sections 6.2 and 6.5)

- **Source location**: `arXiv:2504.02514v1`, `main.tex`, line 497 (Section 6.2) and lines 674, 720 (Section 6.5).
- **Compiled statement**: From $200 < k < 7 \cdot 10^{16}$ and the Lemma 6.1 (Eq. (6.3)) bounds
  $$k + \frac{(k - 2)\log k}{\log 2} - 0.1 < n < k + \frac{(k - 2)\log k}{\log 2} + 2.3,$$
  line 497 states $m \ge 9$ and $m \le 55$ for $m = \lfloor n / (k + 1) \rfloor$, and lines 674 and 720 use $9 \le m \le 55$.
- **Mathematical discrepancy and formal witnesses**: Neither endpoint of $[9, 55]$ follows from $200 < k < 7 \cdot 10^{16}$ and the Lemma 6.1 interval alone:
  - *Lower endpoint ($m = 8$)*: When $201 \le k \le 255$, one has $\log_2 k < 8$, permitting $m = 8$. Specifically, at $(k, n) = (201, 1724)$, $200 < k < 7 \cdot 10^{16}$ and $n$ lies strictly inside the Lemma 6.1 interval, while $\lfloor 1724 / 202 \rfloor = 8 < 9$. This is formally verified in `Papers.arxiv_2504_02514.errata_m_lower_bound_counterexample` (`Papers/arxiv_2504_02514/Bounds.lean`).
  - *Upper endpoint ($m = 56$)*: At $k = 3 \cdot 2^{54} < 7 \cdot 10^{16}$, $\log_2 k \approx 55.585$, so an integer $n$ inside the Lemma 6.1 interval satisfies $\lfloor n / (k + 1) \rfloor = 56 > 55$. This is formally verified in `Papers.arxiv_2504_02514.errata_m_upper_bound_counterexample` (`Papers/arxiv_2504_02514/Bounds.lean`).
- **Repair in formalization**: `Papers.arxiv_2504_02514.quotient_bounds` (`Papers/arxiv_2504_02514/Bounds.lean`) proves the sharp range $8 \le m \le 56$. In Section 6.5 (`Papers.arxiv_2504_02514.abs_k_sub_two_pow_lt_300` in `Papers/arxiv_2504_02514/CaseR3ToKBounds.lean`), combining $\lvert k - 2^m \rvert < 300$ with $k < 7 \cdot 10^{16}$ recovers $m \le 55$, and `Papers.arxiv_2504_02514.no_solution_of_three_le_r_of_bounds` (`Papers/arxiv_2504_02514/CaseR3ToK.lean`) explicitly eliminates the full sharp range $8 \le m \le 55$ (including $m = 8$).

### 2. Parity of $k$ and Congruence Sign in Lemma 6.3 (`main.tex`, Section 6.4)

- **Source location**: `arXiv:2504.02514v1`, `main.tex`, Lemma 6.3 (lines 562–570) and the computational check at line 580 (repeated in Appendix 1, line 806).
- **Compiled statement**: Lemma 6.3 asserts: *"When $r = 1, 2$, then $k$ is odd and $200 < k < 7 \times 10^7$. Furthermore, $2^{k-1} \mid \alpha_1^{b_1} - \alpha_2$,"* where $\alpha_1 = b_1 = k + 1$ and $\alpha_2 = (-1)^m (k - 1)^2 c(m, r)$ with $c(m, 1) = 4m + 1$ and $c(m, 2) = 4m^2 + 6m + 3$. Line 580 tests $(k + 1)^{k + 1} - \alpha_2$ modulo $2^{100}$.
- **Mathematical discrepancy and formal witnesses**:
  - *Parity of $k$*: As line 517 of Section 6.4 correctly observes, $L_n^{(k)}$ is odd when $r \in \{1, 2\}$, whereas Lemma 4.1 gives $\nu_2(\Delta_k) = k - 1 > 0$ for odd $k \ge 3$. Thus $L_n^{(k)} = \Delta_k$ forces $k$ to be **even**, contradicting "$k$ is odd" in line 564. (Line 572 of the text already loops over even $k$.)
  - *Sign in Eq. (6.8)*: Substituting $L_n^{(k)} \equiv \Delta_k \pmod{2^{k-1}}$ and clearing denominators in line 519 gives $-(k + 1)^{k + 1} \equiv \alpha_2 \pmod{2^{k - 1}}$, i.e., $2^{k - 1} \mid (k + 1)^{k + 1} + \alpha_2$ rather than $2^{k - 1} \mid (k + 1)^{k + 1} - \alpha_2$. Because $\alpha_2$ is odd for even $k$, the two congruences are mutually incompatible modulo $2^{k - 1}$ for every even $k \ge 4$ (`Papers.arxiv_2504_02514.errata_lem_ris12_sign_incompatible` in `Papers/arxiv_2504_02514/CaseR12.lean`). At $(k, n) = (4, 6)$ ($r = 1$, $m = 1$, $L_6^{(4)} = 43 \equiv 563 = \Delta_4 \pmod{2^3}$), $k = 4$ is even, $2^3 \mid 5^5 + \alpha_2(4, 1, 1) = 3080$, and $2^3 \nmid 5^5 - \alpha_2(4, 1, 1) = 3170$ (`Papers.arxiv_2504_02514.errata_lem_ris12_counterexample_four_six`).
- **Repair in formalization**: `Papers.arxiv_2504_02514.lemma_r_eq_one_or_two_of_bounds` (`Papers/arxiv_2504_02514/CaseR12.lean`) proves the repaired assertion (`Even k`, `k < 7 * 10^7`, and $2^{k - 1} \mid (k + 1)^{k + 1} + \alpha_2(k, m, r)$), and `Papers.arxiv_2504_02514.no_solution_of_r_eq_one_or_two_of_bounds` unconditionally eliminates all $r \in \{1, 2\}$ candidates for $k > 200$ under the corrected congruence.

## Source & Attribution

- **Title**: *The Discriminant of the Characteristic Polynomial of the $k$th Fibonacci sequence is not a member of the $k$th Lucas sequence*
- **Author(s)**: Herbert Batte, Florian Luca
- **Copyright**: Copyright © 2025 Herbert Batte, Florian Luca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02514 (`arXiv:2504.02514`, version formalized: `arXiv:2504.02514v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preparatory congruences, analytic bounds, case eliminations, and the main theorem (Theorem 1.1, `Papers.arxiv_2504_02514.theorem_main`) of `arXiv:2504.02514v1` (`main.tex`) in Lean 4, including foundational properties of $k$-generalized Fibonacci and Lucas numbers (recurrence formulas, closed-form discriminant evaluation via resultants, dominant-root localization and irreducibility, Binet approximations Eqs. (2.4) and (2.5), and Cooper–Howard $2$-adic congruences of Lemma 3.1), Archimedean and $p$-adic linear-forms-in-logarithms upper bounds (`theorem_matveev_pos_int` and `lemma_k_n_abs_bounds` giving $k < 7 \cdot 10^{16}$ and $n < 4 \cdot 10^{18}$ via Matveev 2000 in `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`; `lemma_bugeaudLaurent_pos_int` and `lemma_r_eq_one_or_two_of_bounds` giving $k < 7 \cdot 10^7$ for $r \in \{1, 2\}$ via Bugeaud–Laurent 1996 proved unconditionally in `PaperLib.NumberTheory.DiophantineApproximation.BugeaudLaurent`), and certified `decide` eliminations for $2 \le k \le 200$, $r \in \{1, 2\}$, and $3 \le r \le k$ directly inside Lean rather than external Python scripts (Appendix 1 of `main.tex`).

Two minor statement discrepancies in `arXiv:2504_02514v1` (concerning the sharp quotient interval `8 ≤ m ≤ 56` and the parity/sign of Lemma 6.3) are documented with explicit counterexamples and repaired proofs in `## Formalization Notes`.

## Axioms

Beyond Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), the formalization depends on a single `PaperLib` megatheorem:

- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (`PaperLib.NumberTheory.DiophantineApproximation.Matveev`): Matveev's (2000, Corollary 2.3) explicit lower bound for homogeneous linear forms in logarithms of algebraic numbers, used via `PaperLib.Real.matveev_linearForm_log` in `Papers.arxiv_2504_02514.theorem_matveev_pos_int` and `Papers.arxiv_2504_02514.lemma_k_n_abs_bounds`.

Bugeaud–Laurent's $p$-adic two-logarithm bound (`Rat.bugeaudLaurent_padicLogarithms`, `Int.bugeaudLaurent_twoAdic_g_one`, `Int.bugeaudLaurent_twoAdic_add_g_one`) and all $k$-generalized Fibonacci/Lucas prerequisites are proved unconditionally under standard Lean axioms in `PaperLib`.

## Module Map

### Supporting Canonical Modules (`PaperLib`)

- `PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic`: $k$-generalized Fibonacci and Lucas recurrences, closed forms for $n \le k+1$, and mod-$2$ periodicity.
- `PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Discriminant`: characteristic polynomial $g_k(X)$, resultant discriminant identity, and $2$-adic valuation $\nu_2(\Delta_k)$.
- `PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Roots`: dominant real root $\alpha(k) \in (2(1 - 2^{-k}), 2)$ and $\mathbb{Q}$-irreducibility of $g_k$.
- `PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.TwoAdic`: Cooper–Howard binomial representations and $2$-adic congruences (`r = 0`, `1`, `2`, and `3 ≤ r ≤ k`).
- `PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Binet`: Binet formula for $L_n^{(k)}$ and explicit dominant-term error estimates (Eqs. (2.4) and (2.5)).
- `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`: Matveev's linear-forms-in-logarithms megatheorem corollary and height interface (backed by `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`).
- `PaperLib.NumberTheory.DiophantineApproximation.BugeaudLaurent`: Bugeaud–Laurent's two $p$-adic logarithms theorem (proved unconditionally), $2$-adic $g = 1$ corollaries, and witnesses/sharpness results.

### Paper Modules (`Papers.arxiv_2504_02514`)

- [Defs.lean](Papers/arxiv_2504_02514/Defs.lean): `IsMainSolution`, Sections 2–5 specializations (`theorem_matveev_pos_int`, `lemma_bugeaudLaurent_pos_int`, `lemma_disc_twoAdic`, `lemma_twoAdic_*`), and Section 6.3 ($r = 0$, `no_solution_of_r_eq_zero`).
- [SmallK.lean](Papers/arxiv_2504_02514/SmallK.lean): certified computational and analytical elimination of $2 \le k \le 200$ (`no_solution_of_k_le_200`).
- [GrowthBounds.lean](Papers/arxiv_2504_02514/GrowthBounds.lean): Lemma 6.1 (`lemma_n_bounds`), exponential proximity (`exists_sign_abs_gamma_lt`), and logarithmic proximity (`abs_log_gamma_lt`).
- [Bounds.lean](Papers/arxiv_2504_02514/Bounds.lean): elementary Catalan bound $3^b - 2^a = \pm 1$ (`two_pow_sub_three_pow_abs_eq_one_le`), $\Gamma \ne 0$ (`gamma_ne_zero`), Lemma 6.2 (`lemma_k_n_abs_bounds`), sharp quotient bounds `8 ≤ n / (k + 1) ≤ 56` (`quotient_bounds`), and boundary witnesses (`errata_m_*`).
- [CaseR12.lean](Papers/arxiv_2504_02514/CaseR12.lean): Section 6.4 ($r \in \{1, 2\}$), amended Lemma 6.3 (`lemma_r_eq_one_or_two_of_bounds`), formal counterexample witnesses (`errata_lem_ris12_*`), and complete elimination (`no_solution_of_r_eq_one_or_two_of_bounds`).
- [CaseR3ToKBounds.lean](Papers/arxiv_2504_02514/CaseR3ToKBounds.lean): reduced quadratic factor `quadCongPoly`, Section 6.5 unlabelled lemma (`lemma_r_ge_three_of_bounds`), $\lvert k - 2^m \rvert < 300$ (`abs_k_sub_two_pow_lt_300`), and exact $2$-adic congruence/multiplicity identities (`delta_and_d_bounds`, `main_congruence_mod_two_pow`).
- [CaseR3ToK.lean](Papers/arxiv_2504_02514/CaseR3ToK.lean): bucketed $2$-adic and $\pmod{2^{64}}$ congruence elimination for $3 \le r \le k$ (`no_solution_of_three_le_r_of_bounds`).
- [Main.lean](Papers/arxiv_2504_02514/Main.lean): assembly of all cases into Theorem 1.1 (`no_main_solution` and `theorem_main`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
