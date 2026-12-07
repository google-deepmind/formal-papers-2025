# Diophantine Approximation of Multiple Zeta-Star Values (`arXiv:2503.23286`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiangtao Li, *Diophantine approximation of multiple zeta-star values*
(`arXiv:2503.23286v2`, 2025-06-23).

## Formalization Notes

All main theorem and lemma statements in Jiangtao Li, *Diophantine approximation of multiple
zeta-star values* (`arXiv:2503.23286v2`, 2025-06-23;
`Diophantine_approximation_of_multiple_zeta-star_values.tex`) hold
as stated and are proved in `Papers.arxiv_2503_23286` under standard Lean axioms. Two
intermediate displayed inequalities inside proofs require minor adjustments noted below, each paired
with a verified counterexample and sharp replacement in the corresponding Lean module.

### 1. Proof of Lemma 3.1 (Section 3, line 380)

- **Source location**: `Diophantine_approximation_of_multiple_zeta-star_values.tex`, Section 3,
  proof of Lemma 3.1, line 380.
- **Displayed step**: To show monotonicity in $p \ge 2$ of the series
  $\sum_{n \ge 2} \frac{n(p - 1) - p}{n^{p+1}}$, line 380 writes the termwise strict inequality
  $$\frac{n(p - 1) - p}{n^{p+1}} > \frac{np - (p + 1)}{n^{p+2}}$$
  for $n, p \ge 2$.
- **Discrepancy & counterexample**: At $(n, p) = (2, 2)$, the left-hand side equals
  $\frac{2(1) - 2}{2^3} = 0$, whereas the right-hand side equals $\frac{2(2) - 3}{2^4} = \frac{1}{16}$
  (formalized as `Papers.arxiv_2503_23286.not_gt_tailDiff_step_two_two` in
  `Papers/arxiv_2503_23286/TailEstimates.lean`). At $(n, p) = (2, 3)$, both sides equal
  $\frac{1}{16}$.
- **Resolution**: For $p \ge 3$ and all $n \ge 2$, the non-strict termwise inequality
  $\frac{np - (p + 1)}{n^{p+2}} \le \frac{n(p - 1) - p}{n^{p+1}}$ holds
  (`Papers.arxiv_2503_23286.tailDiff_step_ge_of_three_le`), with strict inequality for $n \ge 3$,
  while $p = 2$ is checked directly against $1$. Consequently, the conclusion of Lemma 3.1
  holds strictly for all $p \ge 2$
  (`Papers.arxiv_2503_23286.unsignedZetaStarFrom_two_cons_replicate_one_bounds`).

### 2. Proof of Lemma 4.3 (Section 4, line 812)

- **Source location**: `Diophantine_approximation_of_multiple_zeta-star_values.tex`, Section 4,
  proof of Lemma 4.3, line 812.
- **Displayed step**: For $x \in (0, 1)$, line 812 writes
  $$-\frac{x}{2} > \log(1 - x) > -x.$$
- **Discrepancy & counterexample**: By strict concavity of $\log$ on $(0, +\infty)$, the Taylor
  series $\log(1 - x) = -x - \frac{x^2}{2} - \frac{x^3}{3} - \cdots$ satisfies
  $\log(1 - x) < -x < -\frac{x}{2}$ for every $x \in (0, 1)$, reversing the displayed comparisons.
  At $x = \frac{1}{2} \in (0, 1)$, $\log\left(1 - \frac{1}{2}\right) = -\log 2 < -\frac{1}{2}$,
  refuting $\log(1 - x) > -x$ (formalized as
  `Papers.arxiv_2503_23286.not_neg_lt_log_one_sub_half` in
  `Papers/arxiv_2503_23286/ZetaStarCells.lean`).
- **Resolution**: The sharp upper bound $\log(1 - x) < -x$ holds for all $x \in (0, 1)$
  (`Papers.arxiv_2503_23286.log_one_sub_lt_neg`), giving $0 < 1 - x \le e^{-x}$ on $[0, 1/2]$,
  which is the direction required to deduce
  $\prod_{r=1}^l \left(1 - 2^{-f(r)}\right) \le \exp\left(-\sum_{r=1}^l 2^{-f(r)}\right) \to 0$.
  Lemma 4.3 holds as stated
  (`Papers.arxiv_2503_23286.tendsto_prod_one_sub_two_rpow_neg_zero` and
  `Papers.arxiv_2503_23286.tendsto_prod_Icc_one_sub_two_rpow_neg_zero`).

## Source & Attribution

- **Title**: *Diophantine approximation of multiple zeta-star values*
- **Author(s)**: Jiangtao Li
- **Copyright**: Copyright © 2025 Jiangtao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23286 (`arXiv:2503.23286v2`, 2025-06-23); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, and theorem in `arXiv:2503.23286` is formalized inside
`namespace Papers.arxiv_2503_23286` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

- **Shared mathematical carriers**: Multiple zeta and zeta-star series
  (`MultipleZeta.multipleZeta`, `MultipleZeta.multipleZetaStar`), finite and shifted multiple
  harmonic star sums (`MultipleZeta.unsignedHarmonicStar`, `MultipleZeta.unsignedZetaStarFrom`),
  Arakawa–Kaneko zeta values (`MultipleZeta.arakawaKanekoZeta`), and real Lebesgue measure
  (`MeasureTheory.volume`).
- **Open conjecture posed in Section 1**: Conjecture 1.3 (not assumed by any theorem in
  the paper) is stated as the `Prop` definition
  `Papers.arxiv_2503_23286.DyadicZetaStarZeroOneConjecture`.
- **Proof-step notes**: Two minor intermediate inequalities inside the proofs of Lemma 3.1
  and Lemma 4.3 are documented in `## Formalization Notes` alongside verified
  counterexamples and sharp replacements; all lemma and theorem statements hold unchanged.

## Module & Result Map

| Module | Paper Section & Results | Key Lean Declarations (`Papers.arxiv_2503_23286.*`) |
|:--- |:--- |:--- |
| `IndexOrder.lean` | Sections 1–2, Lemma 2.1 | `IsAdmissibleIndex`, `multipleZetaStarSet`, `AdmissibleInfSeq`, `IndexGt`, `InfSeqGt`, `unsignedHarmonicStar_replicate_one_lt`, `tendsto_unsignedHarmonicStar_replicate_one` |
| `OrderIsomorphism.lean` | Section 2 (order & limit structure) | `multipleZetaStar_append_singleton_sub`, `indexGt_iff_multipleZetaStar_lt`, `tendsto_multipleZetaStar_append_succ_replicate_one`, `tendsto_multipleZetaStar_singleton_succ_replicate_one` |
| `TailEstimates.lean` | Section 3, Lemmas 3.1, 3.2, 3.3 | `multipleZetaStar_two_cons_replicate_one`, `unsignedZetaStarFrom_two_cons_replicate_one_bounds`, `msv_term_eq_of_head_eq_two`, `msv_term_lt_of_two_lt_head`, `unsignedZetaStarFrom_append_one_one_lt` |
| `ZetaStarCorrespondence.lean` | Sections 1–2, 4 ($\eta$ bijection) | `zetaStarCorrespondence`, `zetaStarCorrespondenceEquiv`, `infSeqGt_iff_zetaStarCorrespondence_lt`, `zetaStarSeq`, `zetaStarCoord`, `zetaStarCorrespondence_not_mem_multipleZetaStarSet_iff` |
| `DirichletApproximation.lean` | Sections 1 & 3, Theorem 1.1 | `not_mem_multipleZetaStarSet_iff_frequently_lt_tail`, `not_mem_multipleZetaStarSet_iff_frequently_lt_sub`, `mem_multipleZetaStarSet_iff_eventually_le_tail` |
| `ZeroOneLawConvergent.lean` | Sections 1 & 4, Conjecture 1.3, Lemma 4.2, Theorems 4.1(i) & 1.2(i) | `zetaStarAppendReal`, `unsignedZetaStarFromAppendReal`, `zetaStarApproximationSet`, `dyadicZetaStarApproximationSet`, `DyadicZetaStarZeroOneConjecture`, `tsum_mone_lt`, `measure_iInter_iUnion_zetaStarApproximationLevel_eq_zero`, `measure_zetaStarApproximationSet_eq_zero`, `measure_dyadicZetaStarApproximationSet_eq_zero` |
| `ZetaStarCells.lean` | Section 4, Lemmas 4.3 & 4.4 | `tendsto_prod_one_sub_two_rpow_neg_zero`, `tendsto_prod_Icc_one_sub_two_rpow_neg_zero`, `cellUpperIndex`, `zetaStarCell`, `disjoint_zetaStarCell`, `biUnion_zetaStarCell_eq_Ioc`, `volume_zetaStarCell`, `volume_real_zetaStarCell` |
| `TwoPieceLimit.lean` | Section 4, Lemma 4.5 | `twoPcTerm`, `summable_two_pc`, `tendsto_tsum_two_pc_zero_add`, `tendsto_tsum_two_pc_zero` |
| `ZeroOneLawDivergent.lean` | Sections 1 & 4, Lemma 4.6, Theorems 4.1(ii) & 1.2(ii) | `measure_Ioi_diff_frequently_zetaStarCoord_ge_eq_zero`, `ae_Ioi_frequently_zetaStarCoord_ge`, `measure_Ioi_diff_iInter_iUnion_zetaStarApproximationLevel_eq_zero`, `measure_Ioi_diff_zetaStarApproximationSet_eq_zero`, `zero_one_law_zetaStarApproximationSet` |
| `MultipleSeriesSums.lean` | Sections 1 & 5, Lemma 5.1, Theorem 1.4(i)–(ii) | `hasSum_twistedHurwitzStar_unit`, `tsum_twistedHurwitzStar_unit`, `posCompositionFinset`, `sum_posCompositionFinset_twistedHurwitzStar`, `sum_posAdmissibleFinset_unsignedZetaStarFrom_lt`, `sum_admissibleIndexFinset_unsignedZetaStarFrom_lt` |
