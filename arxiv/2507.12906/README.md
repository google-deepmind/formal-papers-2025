# Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, Jelena Pleština
- **Reference**: `arXiv:2507.12906v2`, *Acta Math. Hungar.* (2026), DOI `10.1007/s10474-026-01610-1`
- **Lean namespace & directory**: `Papers.arxiv_2507_12906` (`Papers/arxiv_2507_12906/`)

## Source & Attribution

- **Title**: *Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits*
- **Author(s)**: Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, Jelena Pleština
- **Copyright**: Copyright © 2026 Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, Jelena Pleština (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12906 (`arXiv:2507.12906v2`); DOI: https://doi.org/10.1007/s10474-026-01610-1; Acta Math. Hungar. (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the complete compiled content of `arXiv:2507.12906v2` (`main.tex`,
Sections 1–4, including Subsections 3.1 and 4.1) inside `namespace Papers.arxiv_2507_12906`:

- Base-$g$ repdigits, Thabit and Williams numbers in base $b$, the sum and difference Diophantine
  equations (1)–(2), infinite parametric families (Propositions 1(a)–(e) and 2), and the complete
  base-$2$ solution (Lemma 8) (`Papers/arxiv_2507_12906/Defs.lean`).
- Rational logarithmic height formulas, the Matveev / Bugeaud–Mignotte–Siksek lower bound
  (Lemma 5), the Guzmán–Luca logarithmic inequality (Lemma 6), elementary logarithm and exponential
  estimates, and Baker–Davenport continued-fraction reduction lemmas (Lemma 7)
  (`Papers/arxiv_2507_12906/Preliminaries.lean`).
- General effective upper bounds and finiteness theorems for arbitrary bases $b, g \ge 2$ for sums
  (Lemmas 9–12 and Theorem 3, `Papers/arxiv_2507_12906/Sum.lean`) and differences (Lemmas 14–18 and
  Theorem 4, `Papers/arxiv_2507_12906/Diff.lean`) of two $g$-repdigits.
- Complete decimal ($g = 10$, $2 \le b \le 12$) classifications, exact per-base solution counts,
  parameter maxima (Tables 3 and 5), and Theorems 13 and 19
  (`Papers/arxiv_2507_12906/DecimalElementary.lean`, `Papers/arxiv_2507_12906/DecimalStep1.lean`,
  `Papers/arxiv_2507_12906/PadicLog.lean`, `Papers/arxiv_2507_12906/DecimalStep2P3.lean`,
  `Papers/arxiv_2507_12906/DecimalStep2P7.lean`, `Papers/arxiv_2507_12906/DecimalStep2P11.lean`,
  `Papers/arxiv_2507_12906/DecimalSum.lean`, `Papers/arxiv_2507_12906/DecimalDiff.lean`).

## Formalization Notes

1. **Proposition 1(a)–(e) and Theorem 3 (`main.tex:152–187, 199–204`)**:
   All five infinite parametric families of Proposition 1(a)–(e) are formalized in
   `Papers.arxiv_2507_12906.isSumRepdigitSolution_prop_{a,b,c,d,e}` and
   `Papers.arxiv_2507_12906.infinite_sumRepdigitSolution_prop_{a,b,c,d,e}`, and proved to lie in
   the unified exclusion predicate `IsSumOrderedException`
   (`Papers.arxiv_2507_12906.isSumOrderedException_of_prop_{a,b,c,d,e}`), which combines
   `IsProp12OrderedException` (Proposition 1(a), 1(b), and the $b = g \ge 3$ branch of
   Proposition 1(c)) with `IsMulDepSubbaseException` (all common-root shift-periodic families
   $b = a^\gamma$, $g = a^\delta$, $1 \le \gamma < \delta$, subsuming the $\beta < \alpha$ branch
   of Proposition 1(c), Proposition 1(d), and Proposition 1(e)). Theorem 3 (`sum_bounds` and
   `finite_sumRepdigitSolution_nonException`) establishes finiteness and the paper's exact upper
   bounds $2.71 \cdot 10^{29}$ and $2.08 \cdot 10^{29}$ outside `IsSumException`.
2. **Proposition 2, Lemma 16, and Theorem 4 (`main.tex:191–196, 207–212, 951–1007`)**:
   Excluding the equal-repdigit family of Proposition 2 (`(b, n, s₁, s₂) = (2, 0, -1, -1)`) is
   equivalent to positivity $0 < (b + s_1) b^n + s_2$ (`thabitWilliamsVal_pos_iff`). Lemma 16
   (`diff_l_lt_one_three_mul_log_ratio_add_two`) and Theorem 4 (`diff_bounds`,
   `finite_diffRepdigitSolution_pos`) are proved under this condition with the paper's exact
   constants $2.85 \cdot 10^{29}$ and $2.19 \cdot 10^{29}$.
3. **Subsection 3.1 prose count at $b = 12, n = 0$ (`main.tex:860`)**:
   At $b = 12$ and $n = 0$, the prose states that there are $4$ additional solutions beyond
   $(d_1, d_2, 1, 1, 0)$, whereas exhaustive enumeration of ordered ($l \le m$) solutions gives
   exactly $3$ non-$(1, 1)$ solutions: `(-1, 1, 1, 1, 1, 2, 0)`, `(1, -1, 1, 1, 1, 2, 0)`, and
   `(1, 1, 3, 1, 1, 2, 0)` (`Papers.arxiv_2507_12906.decimal_sum_b12_n_zero_non_one_one`).
   All Table 3 counts ($n \ge 1$), Table 5 counts ($n = 0$ and $n \ge 1$), and headline counts in
   Theorem 13 ($164$ non-exceptional solutions over $2 \le b \le 12$, $163$ for $b \ne 10$) and
   Theorem 19 ($160$ solutions over $2 \le b \le 12$) match `main.tex` verbatim.

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 1, Def. 1, eqs. (1)–(2) | `Papers/arxiv_2507_12906/Defs.lean` | `IsRepdigit`, `IsDecimalRepdigit`, `repdigitVal`, `thabitWilliamsVal`, `IsSumRepdigitSolution`, `IsDiffRepdigitSolution` |
| Section 1, Prop. 1(a)–(e) & Prop. 2 | `Papers/arxiv_2507_12906/Defs.lean` | `infinite_sumRepdigitSolution_prop_{a,b,c,d,e}`, `infinite_diffRepdigitSolution_two_zero_mm`, `isSumOrderedException_of_prop_{a,b,c,d,e}` |
| Section 2, heights, Lemmas 5, 6, 7 | `Papers/arxiv_2507_12906/Preliminaries.lean` | `absLogHeight₁_rat_eq_log_max`, `bms_abs_mulLinearFormSubOne_ge_exp`, `log_abs_rat_three_gt`, `lt_two_pow_mul_log_pow_of_div_log_pow_lt`, `baker_davenport_part_a`, `baker_davenport_part_b` |
| Section 2, Lemma 8 | `Papers/arxiv_2507_12906/Defs.lean` | `eq_zero_and_base_eq_of_isSumRepdigitSolution_two`, `eq_zero_and_base_eq_of_isDiffRepdigitSolution_two` |
| Section 3, Lemmas 9–12 & Theorem 3 | `Papers/arxiv_2507_12906/Sum.lean` | `sum_n_lt_two_five_mul_log_g`, `sum_m_lt_one_three_mul_log_ratio_add_one`, `sumLambda₁_eq_zero_analysis`, `sumLambda₁_eq_zero_unique`, `sumLambda₂_eq_zero_analysis`, `sum_bounds`, `finite_sumRepdigitSolution_nonException` |
| Section 4, Lemmas 14–18 & Theorem 4 | `Papers/arxiv_2507_12906/Diff.lean` | `diff_m_le_l`, `diff_n_lt_one_five_mul_log_g`, `diff_l_lt_one_three_mul_log_ratio_add_two`, `diffLambda₃_ne_zero`, `diffLambda₄_ne_zero`, `diff_bounds`, `finite_diffRepdigitSolution_pos` |
| Subsections 3.1 & 4.1: elementary bounds ($b \in \{2,4,5,6,8,10,12\}$) & verified search engine | `Papers/arxiv_2507_12906/DecimalElementary.lean` | `decimal_sum_b10_n_le_one`, `decimal_diff_b10_n_le_one`, `parseDecimalRepdigit`, `sumSolutionsAt`, `diffSolutionsAt`, `finite_and_ncard_decimalSumPosSet_{two,four,five,six,eight,twelve}`, `finite_and_ncard_decimalDiffPosSet_{two,four,five,six,eight,ten,twelve}` |
| Subsections 3.1 & 4.1: Step 1 reduction ($b \in \{3,7,9,11\}$) | `Papers/arxiv_2507_12906/DecimalStep1.lean` | `log_one_add_div_one_sub_bounds`, `log_{two,three,five,seven,eleven,thirteen,ten}_bounds`, `step1_decimal_gap_le` |
| Subsections 3.1 & 4.1: Step 2 $p$-adic reduction ($b \in \{3,7,9,11\}$) | `PadicLog.lean`, `DecimalStep2P3.lean`, `DecimalStep2P7.lean`, `DecimalStep2P11.lean` | `hornerLogMod_mul_modEq`, `l_modEq_of_pow_mul_modEq`, `decimal_sum_b{3,7,9,11}_n_le_of_gap`, `decimal_diff_b{3,7,9,11}_n_le_of_gap` |
| Subsection 3.1, Table 3 & Theorem 13 | `Papers/arxiv_2507_12906/DecimalSum.lean` | `finite_and_ncard_decimalSumPosSet_{three,seven,nine,eleven}`, `decimal_sum_b10_summary`, `decimal_sum_param_max_*`, `decimal_sum_thm35` |
| Subsection 4.1, Table 5 & Theorem 19 | `Papers/arxiv_2507_12906/DecimalDiff.lean` | `finite_and_ncard_decimalDiffPosSet_{three,seven,nine,eleven}`, `finite_and_ncard_decimalDiffZeroPosSet_*`, `decimal_diff_param_max_*`, `decimal_diff_thm46` |

## Verification

```bash
lake build
lake exe axioms --root Papers
lake exe runLinter --no-build
```

All declarations depend only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) together with the single external `PaperLib` megatheorem axiom
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev's lower bound on linear forms
in logarithms, used in `Preliminaries.lean`, `Sum.lean`, `Diff.lean`, `DecimalSum.lean`, and
`DecimalDiff.lean`, and recorded in `formalization.yaml` under `status.axioms`).
