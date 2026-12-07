# How to Set $\beta_1, \beta_2$ in Adam: An Online Learning Perspective (`arXiv:2510.03478v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quan Nguyen, *How to Set $\beta_1, \beta_2$ in Adam: An Online Learning Perspective* (`arXiv:2510.03478v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Compiled TeX coverage**: Formalizes all compiled algorithms and mathematical results in `alt2026-sample.tex` (Sections 1–4 and Appendix Section A; note that `alt2026.cls` / `jmlrutils.sty` numbers `theorem`, `corollary`, `lemma`, and `remark` on a single shared counter: Theorem 1, Corollary 2, Remarks 3–4, Theorem 5, Lemma 6, qualitative prose Remarks 7–8, Theorem 9, Remark 10, Theorem 11, and Lemmas 12–14). Four minor source inaccuracies and singularity guards are documented in `## Formalization Notes` below. Appendix Section B (`fig:betascorr`, `betas_corr2.pdf`) reproduces an empirical hyperparameter heatmap from Orvieto and Gower (2025) as background motivation and contains no mathematical statements.
- **Canonical library bridges**: Connects the paper's Adam and FTRL formulations to `PaperLib.Optimization.FirstOrder.Adam` (`Optimization.adamRollout`), `PaperLib.Optimization.OnlineConvex.DiscountedFTRL` (`Optimization.clipBall`, `Optimization.scaleFreeFTRL`, `Optimization.discountedFTRL`, `Optimization.discountedRegret`), and `PaperLib.Optimization.OnlineConvex.FTRL` (`Optimization.ftrlObj`).

## Formalization Notes

Four minor repairable inaccuracies and domain-singularity guards in `alt2026-sample.tex` (`arXiv:2510.03478v2`) are documented with formal counterexamples and repaired statements/proofs under standard Lean axioms:

1. **Theorem 9 (`eq:RegretBoundPlargerthan1`, `alt2026-sample.tex:478-485`, Equation 27, `arXiv:2510.03478v2`)**:
   - *Compiled statement*: Equation (27) in Theorem 9 (`alt2026-sample.tex:478-485`) states
     $$R_T(u) \leq \left(\frac{u^2}{\alpha} + \frac{\alpha\sqrt{6}}{2}\right)\sqrt{\sum_{t=1}^T \beta_2^{-t} g_t^2} + 7 D_T \max_{0 \leq t \leq T} \lvert \beta_1^{-t} g_t \rvert,$$
     beginning the square-root summation at $t = 1$ rather than $t = 0$ (omitting $g_0^2$).
   - *Counterexamples*: Under all standing and local hypotheses of Algorithm 1 and Theorem 9—specifically $\beta_1 = 1/2$, $\beta_2 = 1/4$ (so $\beta_1 = \sqrt{\beta_2}$), $\alpha = 1$, $T = 1024 \ge 2$, $g_0 = -512 \ne 0$, $g_t = (1/2)^t$ for $t \ge 1$, and $u = -16$ on either $[-16, 16]$ or $\mathbb{R}$—the literal inequality fails strictly (`Papers.arxiv_2510_03478.theorem_three_literal_sum_from_one_false_bounded` and `Papers.arxiv_2510_03478.theorem_three_literal_sum_from_one_false_unbounded` in `Papers/arxiv_2510_03478/ErrataAndWitnesses.lean`).
   - *Repair*: Start the summation at $t = 0$, i.e., $\sqrt{\sum_{t=0}^T \beta_2^{-t} g_t^2}$, matching both the paper's proof (`alt2026-sample.tex:524`, Equation 36) and Remark 10 (`alt2026-sample.tex:490`, Equation 28). The repaired Theorem 9 and all downstream results (Remark 10 and oblivious-adversary optimality) are proved in `Papers.arxiv_2510_03478.adam_regret_bound_of_pRatio_ge_one_of_convex`, `Papers.arxiv_2510_03478.adam_regret_bound_of_pRatio_ge_one_bounded`, `Papers.arxiv_2510_03478.adam_regret_bound_of_pRatio_ge_one_unbounded`, and `Papers.arxiv_2510_03478.adam_discounted_regret_bound_of_pRatio_ge_one*` (`Papers/arxiv_2510_03478/LargeBetaRatioAndNonOblivious.lean`).

2. **Theorem 11 (`theorem:notoptimal`, `alt2026-sample.tex:538, 558-563`, Equation 37, `arXiv:2510.03478v2`)**:
   - *Compiled statement*: The Section 4 setup (`alt2026-sample.tex:538`) assumes only $a, b \in (0, 1)$ with $a \neq b$, and Theorem 11 (`alt2026-sample.tex:558-563`, Equation 37) asserts $\sum_{t=1}^T v_t(\Delta_t - u) < \sum_{t=1}^T v'_t(\Delta'_t - u)$ for all $T \ge 2$ without stating the condition $a < b^2$ (introduced inside Lemma 12 during the proof at `alt2026-sample.tex:589-592`).
   - *Counterexamples*: Without $a < b^2$, the literal statement fails strictly under all stated Section 4 hypotheses—both when $a > b$ (e.g., $p = 1/2, a = 1/2, b = 1/5, v = 1, T = 2$) and even under $0 < a < b < 1$ when $b^2 < a < b$ (e.g., $p = 1/10, a = 89/100, b = 9/10, v = 1, T = 2$) (`Papers.arxiv_2510_03478.theorem_four_literal_without_a_lt_b_sq_false` and `Papers.arxiv_2510_03478.theorem_four_literal_a_lt_b_insufficient` in `Papers/arxiv_2510_03478/ErrataAndWitnesses.lean`).
   - *Repair*: Include $a < b^2$ from Lemma 12 (`alt2026-sample.tex:589-592`). The repaired Theorem 11 (in both Algorithm 2 and Algorithm 1 discounted-regret forms) is proved in `Papers.arxiv_2510_03478.nonOblivious_ftrlRegret_A_lt_APrime` (`Papers/arxiv_2510_03478/LargeBetaRatioAndNonOblivious.lean`) and `Papers.arxiv_2510_03478.nonOblivious_discountedRegret_A_lt_APrime` (`Papers/arxiv_2510_03478/ErrataAndWitnesses.lean`).

3. **Equation (21) (`eq:Bformula`, `alt2026-sample.tex:382`, `arXiv:2510.03478v2`)**:
   - *Compiled statement*: Defines the tightness benchmark $B_{T, \alpha, p, (v_t)_t}(u) \coloneqq \left(\frac{u^2}{\alpha} + \frac{\alpha}{p}\right) \frac{1}{p^T} \sqrt{\sum_{t=0}^T (p^t g_t)^2} + D \max_{0 \le t \le T} \lvert v_t \rvert$, writing $(p^t g_t)^2$ instead of $(p^t v_t)^2$ even though $B_{T, \alpha, p, (v_t)_t}(u)$ depends on $(v_t)_t$ and the proof (`alt2026-sample.tex:442`, Equation 25) immediately evaluates $\sqrt{\sum_{t=0}^T (p^t v_t)^2}$.
   - *Repair*: `Papers.arxiv_2510_03478.regretBoundFunc` (`Papers/arxiv_2510_03478/Basic.lean`) uses $(p^t v_t)^2$, matching the proof and Theorem 5 (`Papers.arxiv_2510_03478.exists_tight_sequence_of_pRatio_le_one`).

4. **Appendix Lemma 13 (`lemma:technicalLemma1`, `alt2026-sample.tex:639-642`, `arXiv:2510.03478v2`)**:
   - *Compiled statement*: States $\frac{x^t(y^t - 1)}{\sqrt{(x^2 y^2)^t - 1}} \le 1$ for all $x \in (0, 1]$, $y \ge \frac{1}{x^2}$, and $t \ge 1$. At the boundary point $(x, y) = (1, 1)$, both numerator and denominator vanish, leaving an indeterminate $0 / 0$ singularity.
   - *Repair*: `Papers.arxiv_2510_03478.technicalLemma1` (`Papers/arxiv_2510_03478/SmallBetaRatio.lean`) adds the guard `x * y ≠ 1` (excluding $(x, y) = (1, 1)$ while preserving $x = 1, y > 1$ and avoiding Lean's `/ 0` totalization), and `Papers.arxiv_2510_03478.technicalLemma1_of_lt_one` establishes the unguarded inequality on the strict interior $x \in (0, 1)$ (which covers all $p \le 0.6$ used in Lemma 6 and Theorem 5).

## Module Map

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2510_03478.Basic` | Section 1 (Algorithms 1 & 2, Eqs. 1–5) | `pRatio`, `normalizedLoss`, `clipToRadius`, `adamLearningRate`, `adamObjective`, `adamUpdate`, `discountedRegret`, `ftrlLearningRate`, `ftrlObjective`, `ftrlUpdate`, `ftrlRegret`, `maxUpdateNorm`, `regretBoundFunc`, `ftrlUpdate_eq_adamUpdate`, `discountedRegret_eq_mul_ftrlRegret`, `adamRollout_params_step_eq_adamUnclippedUpdate`, `isMinOn_ftrlUpdate_Icc`, `isMinOn_ftrlUnclippedUpdate_univ`, `abs_ftrlUpdate_sub_succ_le` |
| `Papers.arxiv_2510_03478.FtrlAnalysis` | Sections 2.2 & 3 (Eqs. 9–20, 29–36) | `prefixMaxAbs`, `prefixWeightedSqSum`, `ftrlRegret_le_potential_plus_sum`, `ftrlObjective_step_diff_le_two_mul_maxUpdateNorm`, `ftrlObjective_step_diff_le_half_eta_mul_sq`, `ftrlRegret_le_sum_min`, `sum_min_bound_le_sqrt`, `sum_min_bound_ge_sqrt` |
| `Papers.arxiv_2510_03478.SmallBetaRatio` | Section 2 & Appendix A (Thm. 1, Cor. 2, Rems. 3–4, Thm. 5, Lem. 6, Lemmas 13–14) | `technicalLemma1`, `technicalLemma1_of_lt_one`, `technicalLemma2`, `abs_ftrlUnclippedUpdate_geom_le_half_radius`, `adam_general_regret_bound_of_convex`, `adam_general_regret_bound_bounded`, `adam_general_regret_bound_unbounded`, `adam_constant_alpha_regret_bound_bounded`, `adam_discounted_regret_bound_constant_alpha_bounded`, `adam_discounted_regret_bound_beta_eq_bounded`, `adam_discounted_regret_bound_beta_eq_single_sqrt`, `adam_oblivious_bound_minimized_at_beta_eq`, `exists_tight_sequence_of_pRatio_le_one` |
| `Papers.arxiv_2510_03478.LargeBetaRatioAndNonOblivious` | Sections 3 & 4 (Thm. 9, Rem. 10, Thm. 11, Lem. 12) | `expDecayStepSize`, `adam_regret_bound_of_pRatio_ge_one_bounded`, `adam_regret_bound_of_pRatio_ge_one_unbounded`, `adam_discounted_regret_bound_of_pRatio_ge_one_bounded`, `adam_discounted_regret_bound_of_pRatio_ge_one_unbounded`, `adam_oblivious_bound_ge_one_minimized_at_beta_eq`, `perRoundRegretA`, `perRoundRegretAPrime`, `perRoundRegretA_lt_perRoundRegretAPrime`, `nonOblivious_ftrlRegret_A_lt_APrime`, `nonOblivious_witness_exists` |
| `Papers.arxiv_2510_03478.ErrataAndWitnesses` | Carrier bridges, Source Divergences & Witnesses | `clipToRadius_eq_clipBall`, `ftrlUpdate_one_eq_scaleFreeFTRL`, `adamUpdate_beta_eq_eq_discountedFTRL`, `ftrlObjective_eq_ftrlObj`, `discountedRegret_eq_optimization_discountedRegret`, `nonOblivious_discountedRegret_A_lt_APrime`, `theorem_three_literal_sum_from_one_false_bounded`, `theorem_three_literal_sum_from_one_false_unbounded`, `theorem_four_literal_without_a_lt_b_sq_false`, `theorem_four_literal_a_lt_b_insufficient`, `theorem_one_bounded_nonvacuous`, `theorem_two_tightness_nonvacuous`, `theorem_three_bounded_nonvacuous`, `theorem_four_discounted_nonvacuous`, `technical_lemmas_nonvacuous`, `adamRollout_bridge_nonvacuous` |

## Source & Attribution

- **Title**: *How to Set $\beta_1, \beta_2$ in Adam: An Online Learning Perspective*
- **Author(s)**: Quan Nguyen
- **Copyright**: Copyright © 2025 Quan Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03478 (`arXiv:2510.03478v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
