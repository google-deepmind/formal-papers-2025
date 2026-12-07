# Formalization of `arXiv:2502.00690`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Dissecting Submission Limit in Desk-Rejections: A Mathematical Analysis of Fairness in AI Conference Policies* (`arXiv:2502.00690`).

## Source & Attribution

- **Title**: *Dissecting Submission Limit in Desk-Rejections: A Mathematical Analysis of Fairness in AI Conference Policies*
- **Author(s)**: Yuefan Cao, Xiaoyu Li, Yingyu Liang, Zhizhou Sha, Zhenmei Shi, Zhao Song, Jiahao Zhang
- **Copyright**: Copyright © 2025 Yuefan Cao, Xiaoyu Li, Yingyu Liang, Zhizhou Sha, Zhenmei Shi, Zhao Song, Jiahao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00690v1 (`arXiv:2502.00690v1`); arXiv:2502.00690v1
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies all sound definitions, incidence facts, positive and negative desk-rejection dilemma theorems (Section 4 and Appendix A), fairness metric inequalities and matrix equivalences (Section 5 and Appendix B), NP-hardness of Set Cover and of the Individual Fairness-Aware Submission Limit Problem (Section 5.2 and Appendix B.2, using `Cslib.Complexity` from `CslibFrontier`), the conventional order-based algorithm (Algorithm 2), and all four case studies (Example 5.3, Section 6, and Appendix C) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One main theorem of the preprint — **Theorem 5.16 / Theorem B.9** (`thm:lp_equiv` / `thm:lp_equiv_append`, claiming optimal-solution equivalence between the group-fairness 0-1 integer program and its `[0, 1]^m` linear programming relaxation) — is mathematically false under all standing and local hypotheses and is **formally refuted** below. Two local statement discrepancies (Proposition 5.6 and Lemma B.6) are accompanied by compiling counterexamples and sharp repairs.

## Formalization Notes

1. **LP relaxation integrality claim (Theorem 5.16, `main.tex:599-601`; Theorem B.9, `main.tex:1164-1173`, `arXiv:2502.00690`):** The proof in `main.tex:1167-1173` invokes the fundamental theorem of linear programming to conclude that an extreme point of `{r ∈ [0, 1]^m : (W r) / x ≤ 1_n}` must lie in `{0, 1}^m`. Without total unimodularity of `W`, extreme points need not be integral. The literal claim is formally disproved under all standing and local hypotheses (strictly under standard Lean axioms): on the preprint's own `n = 3, m = 3, x = 1` instance (`triangleInstance`, Lemma A.6; standing-hypothesis non-vacuity verified in `Papers.arxiv_2502_00690.standing_hypotheses_nonvacuity`), the integer program has optimal value `1`, while the LP relaxation has unique optimal solution `r* = (1/2, 1/2, 1/2)` with value `3/2 > 1`, so no LP optimum is binary and no IP optimum is LP-optimal (`Papers.arxiv_2502_00690.refute_thm_lp_equiv_value_gap`, `Papers.arxiv_2502_00690.refute_thm_lp_equiv_no_integral_lp_opt`), and Algorithm 1's `r_j = 1` thresholding yields `∅` with `ζ_group = 1 > 2/3` (`Papers.arxiv_2502_00690.triangle_alg1_threshold_suboptimal`). More generally, for every `n ≥ 3` on `completeMinusOneInstance n hn` (`x = n - 2`), the LP relaxation achieves `n(n - 2)/(n - 1) > n - 2` at the fractional point `r*_j = (n - 2)/(n - 1)` (`Papers.arxiv_2502_00690.refute_thm_lp_equiv_family`). (On the two-author Example 6.1, LP exactness does hold and is verified in `example61_ideal_and_lp_optimal`.) Downstream results not formalized (depend on Theorem 5.16 / Theorem B.9): general optimality of Algorithm 1 (`alg:fair_desk_reject_algo`, `main.tex:603-638`); no compiled downstream theorem, lemma, proposition, or corollary environment in `main.tex` depends on Theorem 5.16 / Theorem B.9.
2. **Inequality direction in Proposition 5.6 (`lem:fair_metric_ineq`, `main.tex:502-507`, `arXiv:2502.00690`):** The informal main-body statement prints `ζ_ind(S) ≤ ζ_group(S)`, reversing the true inequality `ζ_group(S) ≤ ζ_ind(S)` stated and proved in Proposition B.1 (`lem:fair_metric_ineq_append`, `main.tex:977-992`) and referenced in prose at `main.tex:558`. We prove a counterexample to the literal main-body direction (`counterexample_prop_fair_metric_ineq_literal`) and prove the true inequality (`prop_fair_metric_ineq`).
3. **Threshold in Lemma B.6 (`lem:useful_lemma`, `main.tex:1060-1093`, `arXiv:2502.00690`) and reduction in Theorem 5.11 / B.7 (`thm:indi_nphard_append`, `main.tex:1095-1129`):**
   - Lemma B.6 states `‖1_n - D⁻¹ W r‖_∞ ≤ 1 - 1 / min_i |P_i| ↔ min_i (W r)_i ≥ 1`. The reverse implication fails whenever author submission counts are unequal, as shown by `counterexample_useful_lemma_literal` (`n = 2, m = 2`, `|P_0| = 2`, `|P_1| = 1`, `r = (0, 1)` gives `(W r)_i = 1` but `‖1_2 - D⁻¹ W r‖_∞ = 1/2 > 0`). Replacing `min_i |P_i|` with `max_i |P_i|` — matching the bound already derived at `main.tex:1086` of the source proof — yields the sharp equivalence `lemma_useful_repaired` (and `lemma_useful_of_uniform_degree` recovers the literal formula when all `|P_i|` are equal).
   - The proof of Theorem B.7 (`main.tex:1102-1126`) sets `x = m` and introduces an auxiliary cardinality constraint `‖r‖_1 ≤ K` not present in Definition 5.7. In `Complexity.lean` (`setCoverToIndFair`, `thm_indi_nphard`), we prove NP-hardness directly for Definition 5.7 / Definition 5.9 itself by adding one auxiliary author who coauthors all `m` papers and setting `x = K`, so the submission limit constraint natively enforces `|S| ≤ K` with threshold `(m - 1) / m = 1 - 1 / m`.
4. **Additional statement and case-study notes:**
   - Lemmas A.4 and A.5 (`main.tex:808,842`) print `$n = 1$` in the first bullet while the titles, surrounding prose, proofs, and Theorem 4.3 specify `n = 2`; we formalize them for `n = 2` (`lemma_n_eq_2_positive`, `lemma_n_eq_2_positive_general`).
   - In Example 6.1 (`main.tex:697`), the exact roulette expectations are `E[ζ_ind] = 51/676 > 1/26` (the preprint prints `≤ 1/26`) and `E[ζ_group] = 1/26 ∈ (1/52, 27/52)`, verified in `example61_roulette_expectations`.
   - In Example C.2 (`main.tex:1187-1195`), the instance specifies `n = 5` authors (`a_1, ..., a_5`), yielding `ζ_group({p_2, p_3}) = 3/10` (rather than `3/8`, which arises from averaging over 4 authors); the divergence between group-optimal (`ζ_group = 3/10`, `ζ_ind = 1`) and individual-optimal (`ζ_ind = 1/2`, `ζ_group = 1/2`) solutions holds strictly and is proved in `exampleC2_divergence`.

## Modules & Main Formalized Results

- `Papers.arxiv_2502_00690.Defs` ([Defs.lean](Papers/arxiv_2502_00690/Defs.lean)):
  - Definition 3.1 (`def:submit_limit_problem`): `SubmissionLimitInstance`, `IsFeasible`, `IsFeasibleReject`, `isFeasible_iff_isFeasibleReject`.
  - Facts 3.2–3.5: `mem_paperAuthors_iff`, `card_papers_eq`, `card_paperAuthors_eq`, `coauthors_eq`.
  - Definitions 4.1, A.1, A.2: `IsIdealDeskRejection`, `isIdealDeskRejection_iff_rejected`, `HasIdealDeskRejection`, `IsNonCompliant`, `IsVulnerable`, `IsSafe`, `author_category_trichotomy`.
  - Definitions 5.1, 5.4, 5.5, 5.7–5.15: `authorCost`, `individualFairness`, `groupFairness`, `authorPaperMatrix`, `degDiagMatrix`, `degDiagInvMatrix`, `indMatrixObj`, `groupMatrixObj`, `IsMatrixFeasible`, optimality predicates.
  - Algorithm 2 (`alg:conventional_desk_reject_algo`): `conventionalDeskReject`, `conventionalDeskReject_isFeasible`.
- `Papers.arxiv_2502_00690.Dilemma` ([Dilemma.lean](Papers/arxiv_2502_00690/Dilemma.lean)):
  - Lemmas A.3–A.5: `lemma_n_eq_1_positive_general`, `lemma_n_eq_2_positive`, `lemma_n_eq_2_positive_general` (with constructive algorithms `idealDeskRejectOne`, `idealDeskRejectTwo`, `idealDeskRejectLeTwo`).
  - Lemmas A.6–A.7: `lemma_n_eq_3_negative` (`triangleInstance`), `lemma_n_geq_3_negative` (`completeMinusOneInstance`).
  - Theorem 4.3 (`thm:main_res_general`): `thm_main_res_general_part1`, `thm_main_res_general_part2`, `thm_main_res_general`.
- `Papers.arxiv_2502_00690.FairnessMetrics` ([FairnessMetrics.lean](Papers/arxiv_2502_00690/FairnessMetrics.lean)):
  - Proposition B.1 & Proposition 5.6 counterexample: `prop_fair_metric_ineq`, `counterexample_prop_fair_metric_ineq_literal`.
  - Fact B.2 & Propositions 5.10 / B.3 and 5.14 / B.8: `fact_author_paper_count`, `prop_equiv_individual`, `prop_equiv_group`.
  - Lemma B.6 counterexample & repair: `counterexample_useful_lemma_literal`, `lemma_useful_repaired`, `lemma_useful_of_uniform_degree`.
  - Theorem 5.16 / B.9 refutation: `standing_hypotheses_nonvacuity`, `triangle_ip_optimal_unit`, `triangle_lp_unique_optimal`, `refute_thm_lp_equiv_value_gap`, `refute_thm_lp_equiv_no_integral_lp_opt`, `refute_thm_lp_equiv_family`, `triangle_alg1_threshold_suboptimal`.
- `Papers.arxiv_2502_00690.Complexity` ([Complexity.lean](Papers/arxiv_2502_00690/Complexity.lean)):
  - Lemma B.5 (`lem:set_cover_np_hard`): `polyTimeReducible_vertexCover_setCover`, `setCover_npHard`, `setCover_npComplete` (on `Cslib.Complexity.SetCover`).
  - Theorem 5.11 / B.7 (`thm:indi_nphard`, `thm:indi_nphard_append`): `IndFairInstance`, `encIndFairInstance`, `IndFairDecision`, `mem_IndFairDecision_iff_matrix`, `setCoverToIndFair`, `computableInPolyTime_setCoverToIndFair`, `setCoverToIndFair_mem_iff`, `thm_indi_nphard`.
- `Papers.arxiv_2502_00690.CaseStudies` ([CaseStudies.lean](Papers/arxiv_2502_00690/CaseStudies.lean)):
  - Examples 5.3, 6.1, C.1, C.2: `example52_comparison`, `example61_conventional`, `example61_ideal_and_lp_optimal`, `example61_roulette_expectations`, `exampleC1_alignment`, `exampleC2_no_ideal`, `exampleC2_divergence`.
- `Papers.arxiv_2502_00690` ([../arxiv-2502.00690.lean](Papers/arxiv_2502_00690/)): top-level re-export module.
