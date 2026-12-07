# Formulas for the Generalized Frobenius Number of Triangular Numbers (`arXiv:2501.08602`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kittipong Subwattanachai, *"Formulas for the Generalized Frobenius Number
of Triangular Numbers"*, `arXiv:2501.08602`.

## Formalization Notes

The notes below record one minor boundary discrepancy encountered while formalizing Kittipong
Subwattanachai, *"Formulas for the Generalized Frobenius Number of Triangular Numbers"*,
`arXiv:2501.08602` (dated January 15, 2025; staged source `main.tex`).
All numbered theorems, lemmas, corollaries, parameter identities, and numerical tables in
`arXiv:2501.08602` hold as stated (with Theorem 5 also valid without its auxiliary case
restriction $s \in \{0, 1, 2\} \lor s \notin \mathbb{B}$ and for all $n \ge 1$).

---

### 1. Division by Zero at $s = 2$ in Remark 12's Even-Regime Upper Condition (`main.tex` lines 1456–1465)

- **Source location**: `main.tex`, Section 3, closing
  Remark 12 (lines 1456–1465 of `arXiv:2501.08602`).
- **Note**: For positive integers $s \ge 1$ and $A_1, A_2, A_3 \in \mathbb{Z}_{> 1}$ with
  $\gcd(A_1, A_2, A_3) = 1$ and $A_2 \mid A_1$, Remark 12 defines
  $$K_s^{\mathrm{ev}} = \lfloor \sqrt{s + 1} \rfloor - 1$$
  and states in the even regime (line 1461):
  $$\text{``If } 2 < \frac{A_2 A_3}{A_1} \text{ and } \frac{A_2 A_3}{A_1} < 2 + \frac{1}{K_s^{\mathrm{ev}}} \text{ (if } k \ge 1\text{, i.e. } s \ge 2\text{), then } \mathtt{g}(A_1, A_2, A_3; s) = \mathtt{g}(A_2, A_3; x_s^{\mathrm{even}}) + y_s^{\mathrm{even}} A_1\text{.''}$$
  Because $s = 2$ has block decomposition $s = 1 \cdot 2 + 0$ ($k = 1, i = 0$),
  $$K_2^{\mathrm{ev}} = \lfloor \sqrt{3} \rfloor - 1 = 0.$$
  Hence $1 / K_2^{\mathrm{ev}}$ is undefined by division by zero at $s = 2$ (and in totalized
  rational/real arithmetic where $1/0 = 0$, the pair of inequalities $2 < R < 2 + 1/0 = 2$ is
  unsatisfiable for every $R$). By contrast, when $s = 2$ ($x_2^{\mathrm{even}} = 0$,
  $y_2^{\mathrm{even}} = 2$), the lower condition $2 < A_2 A_3 / A_1$ alone implies the identity
  $$\mathtt{g}(A_1, A_2, A_3; 2) = \mathtt{g}(A_2, A_3; 0) + 2 A_1$$
  with no upper bound on $A_2 A_3 / A_1$; the upper threshold $2 + 1 / K_s^{\mathrm{ev}}$ begins
  only at $s \ge 3$ (equivalently $K_s^{\mathrm{ev}} \ge 1$). In the odd regime on line 1466, by
  contrast, $K_s^{\mathrm{od}} = \lfloor (\sqrt{4s + 5} - 1) / 2 \rfloor \ge 1$ for all $s \ge 1$
  (with $K_s^{\mathrm{od}} = 1$ for $s \in \{1, 2\}$), so the denominator $2 K_s^{\mathrm{od}} - 1$
  remains strictly positive for every $s \ge 1$.
- **Witnesses (`Papers/arxiv_2501_08602/GeneralTriple.lean`)**:
  - `Papers.arxiv_2501_08602.kEvenParam_two_eq_zero` and
    `Papers.arxiv_2501_08602.intFloor_sqrt_three_sub_one_eq_zero` verify
    $K_2^{\mathrm{ev}} = \lfloor \sqrt{3} \rfloor - 1 = 0$.
  - `Papers.arxiv_2501_08602.remark_even_two_vacuous_of_upper` proves that in totalized rational
    arithmetic no $R \in \mathbb{Q}$ satisfies $2 < R < 2 + 1 / (\lfloor \sqrt{3} \rfloor - 1)$.
  - `Papers.arxiv_2501_08602.remark_even_two_five_witness` verifies on the genuine
    intended-domain triple $(A_1, A_2, A_3) = (2, 2, 5)$ at $s = 2$ that $A_1, A_2, A_3 > 1$,
    $\gcd(2, \gcd(2, 5)) = 1$, $2 \mid 2$, $2 < 2 \cdot 5 / 2 = 5$, and
    $$\mathtt{g}(2, 2, 5; 2) = 7 = \mathtt{g}(2, 5; 0) + 2 \cdot 2.$$
- **Amended statements**: `Papers.arxiv_2501_08602.denumerant_vecThree_even_remark`,
  `Papers.arxiv_2501_08602.genFrobenius_vecThree_even_remark`, and
  `Papers.arxiv_2501_08602.genFrobenius_vecThree_even_remark_real` guard the upper bound
  $A_2 A_3 / A_1 < 2 + 1 / K_s^{\mathrm{ev}}$ by $s \ge 3$ (equivalently $K_s^{\mathrm{ev}} \ge 1$)
  and establish the identity for all $A_1, A_2, A_3 \ge 1$ and $s \ge 0$.

## Source & Attribution

- **Title**: *Formulas for the Generalized Frobenius Number of Triangular Numbers*
- **Author(s)**: Kittipong Subwattanachai
- **Copyright**: Copyright © 2025 Kittipong Subwattanachai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08602 (`arXiv:2501.08602v1`); arXiv math.NT (2025, dated
  January 15, 2025 in `SOURCE_LICENSE.txt`; `arxiv_metadata.json` is
  not present in the staged directory, so no separate `vN` version suffix is recorded).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_08602.lean` and
  `Papers/arxiv_2501_08602/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from the source preprint, translating its definitions, theorems,
  lemmas, corollaries, examples, tables, and proofs into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Scope

For positive integers $a_1, \dots, a_k$ with $\gcd(a_1, \dots, a_k) = 1$ and $s \in \mathbb{N}$,
Sylvester's denumerant $\mathrm{d}(n; a_1, \dots, a_k)$ counts non-negative integer solutions
$(x_1, \dots, x_k) \in \mathbb{N}^k$ to $a_1 x_1 + \cdots + a_k x_k = n$, and the generalized
Frobenius number $\mathrm{g}(a_1, \dots, a_k; s) = \max \{ n \in \mathbb{Z} \mid \mathrm{d}(n;
a_1, \dots, a_k) \le s \}$ is the largest integer having at most $s$ representations.

Taking three consecutive triangular numbers $t_n = n(n+1)/2$, every definition, theorem, lemma,
corollary, remark, parameter identity, and numerical table in the compiled source
(`main.tex`, lines 1–1547) is formalized and proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms,
open-conjecture hypotheses, or external megatheorems. All cited background facts—Beck–Kifer gcd
reduction (`PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius`), two-variable Beck–Robins
formulas, head-splitting and shifted denumerant comparison lemmas, and the triangular gcd
formulas—are proved from first principles. One minor boundary condition discrepancy in the closing
remark at $s = 2$ ($K_2^{\mathrm{ev}} = 0$) is documented with compiling witnesses and sharp
amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2501.08602`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| §1 Introduction: definitions of $\mathrm{d}(n; A)$, $\mathrm{g}(A; s)$, $\mathrm{g}(1, 2) = -1$, $\mathrm{g}(7, 11) = 59$, representability $> 59$, $s = 0$ triangular formula | `PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius`, `Papers/arxiv_2501_08602/GeneralTriple.lean`, `Papers/arxiv_2501_08602/MainTheorem.lean` | `Nat.denumerant`, `Nat.genFrobenius`, `Nat.genFrobenius_pair`, `Nat.denumerant_pair_genFrobenius`, `genFrobenius_one_two_zero`, `genFrobenius_seven_eleven_zero`, `mem_coinRepresentableSet_seven_eleven_of_gt`, `genFrobenius_tri_zero` |
| §1 Theorem 1, bounds `\eqref{definition N}`, jump set $\mathbb{B}$, and Table 1 ($0 \le s \le 20$) | `Papers/arxiv_2501_08602/Sequences.lean`, `Papers/arxiv_2501_08602/MainTheorem.lean` | `qParam`, `cParam`, `deltaParam`, `evenBound`, `oddBound`, `specialB`, `evenBound_eq_floor_sqrt`, `oddBound_eq_floor_sqrt`, `table_one_values`, `genFrobenius_tri_eq_qcd`, `genFrobenius_tri_eq_qcd_of_not_specialB`, `genFrobenius_tri_main_even`, `genFrobenius_tri_main_odd`, `genFrobenius_tri_main`, `genFrobenius_tri_main_of_not_specialB` |
| §1 Theorem 2 (`\label{thm-different-of-g}`, Komatsu's conjecture) & Corollary 3 ($11 \le s \le 17$) | `Papers/arxiv_2501_08602/MainTheorem.lean` | `genFrobenius_tri_succ_sub_of_not_specialB`, `genFrobenius_tri_succ_sub_of_not_specialB_div_two`, `genFrobenius_tri_succ_sub_even_of_specialB`, `genFrobenius_tri_succ_sub_odd_of_sq`, `genFrobenius_tri_succ_sub_odd_of_pronic`, `genFrobenius_tri_diff`, `genFrobenius_tri_eleven` .. `genFrobenius_tri_seventeen` |
| §2 Definition 4, Tables 2–3, Theorem 5, & gcd reductions | `Papers/arxiv_2501_08602/Sequences.lean`, `Papers/arxiv_2501_08602/MainTheorem.lean` | `triNum`, `triGcd`, `blockIdx`, `blockRem`, `xEven`, `yEven`, `xOdd`, `yOdd`, `table_two_values`, `table_N_values`, `triNum_succ_div_triGcd_eq`, `triNum_succ_succ_div_triGcd_eq`, `genFrobenius_tri_eq_xy`, `genFrobenius_tri_eq_xy_of_not_specialB` |
| §2 Preliminary Lemmas 6–9: Beck–Kifer reduction, head splitting, interval characterization, & optimal shift inequality | `Papers/arxiv_2501_08602/ShiftLemmas.lean` | `genFrobenius_vecThree_eq_mul_div_gcd`, `denumerant_vecThree_eq_sum`, `denumerant_tri_reduced_eq_sum`, `denumerant_pair_step_eq`, `denumerant_vecThree_step_eq`, `twoVarGenFrobeniusExt`, `denumerant_pair_add_mul_eq_iff`, `denumerant_pair_sub_mul_ge`, `denumerant_vecThree_gt_of_gt`, `genFrobenius_vecThree_eq_of_denumerant_eq` |
| §2 Lemma 10, Theorem 11, & $s \notin \mathbb{B}$ boundary remark | `Papers/arxiv_2501_08602/Induction.lean` | `denumerant_tri_reduced_eval`, `denumerant_tri_reduced_eval_of_not_specialB`, `genFrobenius_tri_reduced_eq`, `genFrobenius_tri_reduced_eq_of_not_specialB` |
| §3 Parameter algebraic identities, step differences, & closing Remark 12 on general triples $(A_1, A_2, A_3)$ | `Papers/arxiv_2501_08602/Sequences.lean`, `Papers/arxiv_2501_08602/GeneralTriple.lean` | `two_mul_xEven_add_yEven_add_three`, `xEven_eq_cParam`, `xOdd_add_two_mul_yOdd_add_three`, `three_mul_xOdd_sub_one`, `param_diff_of_succ_eq_sq`, `param_diff_of_succ_eq_pronic`, `denumerant_vecThree_even_remark`, `genFrobenius_vecThree_even_remark`, `genFrobenius_vecThree_odd_remark`, `remark_even_two_five_witness` |

## Verification

Build, lint, verify module headers, and inspect axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2501_08602'
lake exe axioms --module 'Papers.arxiv_2501_08602'
```
