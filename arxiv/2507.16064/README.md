# Formalization of Offner (`arXiv:2507.16064v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carl D. Offner, *A Best Possible General Form of the "Master Theorem" for Divide-and-Conquer Recurrences* (`arXiv:2507.16064v1`), compiled source `divide_and_conquer.tex`.

## Source & Attribution

- **Title**: *A Best Possible General Form of the "Master Theorem" for Divide-and-Conquer Recurrences*
- **Author(s)**: Carl D. Offner
- **Copyright**: Copyright © 2025 Carl D. Offner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16064 (`arXiv:2507.16064v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, examples, and statement-discrepancy repairs across Sections 2–7 and Appendix A of `arXiv:2507.16064v1` are formalized `sorry`-free in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems. Statement discrepancies in the source text (exponent shift direction in Section 6.2, necessity boundary $\|\mu\| = 1$ in Section 7, and Appendix A O-regular variation index/bound formulations) are disproved and repaired with explicit counterexamples; see [Formalization Notes](#formalization-notes).

## Module Map

### Supporting `PaperLib` Modules

- [`PaperLib/Analysis/Asymptotics/ORegular/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Asymptotics/ORegular/Basic.lean) (`Asymptotics` namespace): window classes $S(A, B, c)$ (`IsORegularWindow`, `oRegularWindowSet`), local and asymptotic O-regular variation (`IsORegularOn`, `IsORegular`), dilation-ratio stretching, positivity/zero dichotomy, compact interval bounds, interval integrability against $t^q$, Karamata embedding (`IsRegularlyVarying.isORegular`), and sharpness witnesses (`Real.log`, `Real.exp`, `id`).
- [`PaperLib/Analysis/Asymptotics/ORegular/Equivalences.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Asymptotics/ORegular/Equivalences.lean) (`Asymptotics` namespace): extended scaling indices (`oRegularUpperIndex`, `oRegularLowerIndex`), predicates (`HasORegularPositiveMeasureUpperBound`, `HasORegularBgtCriterion`, `HasFiniteORegularIndices`, `HasORegularPolyBounds`, `IsORegularAllRatios`, `IsORegularSomeRatios`), Steinhaus tail finiteness, Bingham–Goldie–Teugels Uniform Boundedness Theorem, four-way measurable-free equivalence (`isORegular_tfae`), and six-way Borel measurable equivalence (`isORegular_measurable_tfae`).
- Reused upstream modules: `PaperLib.Analysis.Asymptotics.RegularVariation` and `PaperLib.MeasureTheory.Measure.DiracCombination`.

### Paper Modules (`Papers.arxiv_2507_16064`)

- [`Papers/arxiv_2507_16064.lean`](Papers/arxiv_2507_16064/): root module re-exporting all five paper modules.
- [`Papers/arxiv_2507_16064/MasterTheorem.lean`](Papers/arxiv_2507_16064/MasterTheorem.lean):
  - Section 2: `isTheta_iff_exists_pos_bounds`, unified three-case Master Theorem (`master_theorem_of_approx_case{1,2,3}`), floor and ceiling corollaries (`master_theorem_{floor,ceil}_case{1,2,3}`), Merge Sort and Strassen recurrences (`merge_sort_recurrence_*`, `strassen_recurrence_*`), and explicit nonnegative witnesses (`mergeSortWitness`, `strassenWitness`).
  - Section 4: `diracBranchMeasure` ($\sum_{i} a_i \delta_{b_i}$), `integral_diracBranchMeasure_eq_sum`, `sum_rpow_neg_eq_one_iff_integral`, `recurrence_sum_iff_integral`, and power-law characterizations (`rpow_solution_single_iff`, `rpow_solution_sum_iff`).
- [`Papers/arxiv_2507_16064/ORegularAppendix.lean`](Papers/arxiv_2507_16064/ORegularAppendix.lean):
  - Section 3: window inclusion/stretching lemmas (`trivial_inclusion_for_S`, `stretching_interval`, `stretching_window_ratio`, `stretching_interval_ratio`), dichotomy and compact bounds (`oregularOn_pos_or_zero*`, `oregularOn_compact_bounds*`, `bounded_pos_implies_interval_oregular`).
  - Appendix A: statement-discrepancy disproofs (`appendix_item3_literal_false`, `appendix_positive_measure_unrestricted_counterexample`, `appendix_neg_exp_lower_index_erratum`), repaired characterizations (`appendix_steinhaus_tail`, `appendix_bgt_propagation`, `appendix_oregular_tfae`, `appendix_oregular_measurable_free_tfae`, pairwise `iff` lemmas), and degenerate-ratio sharpness (`appendix_trivial_ratios_*`).
- [`Papers/arxiv_2507_16064/AkraBazziKernel.lean`](Papers/arxiv_2507_16064/AkraBazziKernel.lean):
  - Section 5: characteristic integral `abPhi` and unique exponent `abExponent μ m M ≥ 0` (`abExponent_spec`, `abExponent_unique`, `abExponent_pos_iff`, `abExponent_eq_zero_iff`), homogeneous solution (`homogeneous_rpow_solves_recurrence`), positivity and O-regularity of $T$ (`T_pos_of_ge_one`, `T_isORegularOn`, `T_isORegular`, `exists_common_constants_with_ratio_m`), and the Akra–Bazzi kernel theorem (`akra_bazzi_kernel_bounds`, `akra_bazzi_kernel`, `akra_bazzi_kernel_of_isORegular`, `akra_bazzi_kernel_zero`) proved via Fubini's theorem and multiplicative change of variables for both $p = 0$ and $p > 0$.
- [`Papers/arxiv_2507_16064/PerturbationSufficiency.lean`](Papers/arxiv_2507_16064/PerturbationSufficiency.lean):
  - Sections 6.1, 6.3, 6.4, and Section 7 (Part 1): perturbation class `PerturbationClass`, stretched window and integral kernel brackets for $g$ (`exists_isORegularOn_M0*`, `bounds_on_g_integral*`), perturbation bounds (23)/(24) (`exists_x0_perturbation_bounds`), multiplicative integral test (`antitone_div_integrableOn_Ioi_iff_bdd`, `antitone_integrableOn_div_iff_summable`, `tendsto_zero_of_integrableOn_div_antitone`), finite/infinite product estimates, integrability guards (`integrableOn_T_perturbed_*`), and sufficiency (`akra_bazzi_perturbation_sufficient_bounds`, `akra_bazzi_perturbation_sufficient`, `akra_bazzi_perturbation_sufficient_of_p_zero*`).
- [`Papers/arxiv_2507_16064/PerturbationNecessity.lean`](Papers/arxiv_2507_16064/PerturbationNecessity.lean):
  - Section 6.2: shifted characteristic integrals (`abPhi_add_eps`, `exists_shifted_exponent_{add,sub}`), disproof of `q < p` (`sec6_2_q_lt_p_literal_false`, `sec6_2_q_lt_p_counterexample`), necessity of $\lambda, \mu \to 0$ when $\|\mu\| > 1$ (`lim_{mu,lam}_eq_zero_necessary`), and $\|\mu\| = 1$ boundary sufficiency (`lim_pos_sufficient_of_p_zero`).
  - Section 7 (Part 2) and Leighton's remark: measurable stage-wise solution (`perturbedRecurrenceStage`, `perturbedRecurrenceSol*`), necessity under divergent $\int_1^\infty \mu(t)/t\,dt$ or $\int_1^\infty \lambda(t)/t\,dt$ (`necessity_of_not_integrableOn_{mu,lam}`, `necessity_{mu,lam}_concrete_a_gt_1_b_3`), repaired equivalences (`akra_bazzi_perturbation_iff_of_measure_gt_one`, `akra_bazzi_perturbation_iff_universal`), Leighton's $1 / \log^\alpha x$ family (`leightonWeight`, `leighton_log_rpow_sufficient`, `leighton_log_one_counterexample`), and fixed probability-measure sharpness (`fixed_prob_measure_necessity_counterexample`).

## Verification

Build, lint, module-system, and axiom checks on the committed targets:

```bash
lake build PaperLib.Analysis.Asymptotics.ORegular.Basic PaperLib.Analysis.Asymptotics.ORegular.Equivalences
lake exe runLinter --no-build PaperLib.Analysis.Asymptotics.ORegular.Basic PaperLib.Analysis.Asymptotics.ORegular.Equivalences
lake exe module-system Papers.arxiv_2507_16064 PaperLib.Analysis.Asymptotics.ORegular.Basic PaperLib.Analysis.Asymptotics.ORegular.Equivalences
lake exe axioms --module Papers.arxiv_2507_16064 --module PaperLib.Analysis.Asymptotics.ORegular.Basic --module PaperLib.Analysis.Asymptotics.ORegular.Equivalences
```

## Formalization Notes

This section records mathematical and typographical discrepancies identified in the compiled source `divide_and_conquer.tex` of Carl D. Offner, *A Best Possible General Form of the "Master Theorem" for Divide-and-Conquer Recurrences* (`arXiv:2507.16064v1`), together with explicit Lean 4 counterexamples and repaired formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 6.2 (`divide_and_conquer.tex:1051-1072`): Exponent Shift Direction ($p < q$ vs. $q < p$) and the $\|\mu\| > 1$ Hypothesis

- **Source text (`divide_and_conquer.tex:1066-1071`)**:
  For $h(x, t) = \varepsilon x$ ($\varepsilon > 0$) and $g \equiv 0$, setting $\alpha(t) = t / (1 + \varepsilon t) < t$, the paper considers the solution $q$ of $\int_m^M \alpha(t)^{-q}\,d\mu(t) = 1$ and states:
  > "Now since $\alpha(t) < t$, we know that $q < p$ and this is incompatible with (19)."
  Earlier, line 1051 states without the $\|\mu\| > 1$ condition that both $\lim_{t \to \infty} \lambda(t) = 0$ and $\lim_{t \to \infty} \mu(t) = 0$ are necessary.
- **Discrepancy**:
  Because $0 < \alpha(t) < t$ on $[m, M]$ and the exponent is negative, $\alpha(t)^{-r} > t^{-r}$ for every $r > 0$. Whenever $\|\mu\| > 1$ (equivalently $p > 0$), we have $\int_m^M \alpha(t)^{-p}\,d\mu(t) > \int_m^M t^{-p}\,d\mu(t) = 1$, and strict monotonicity of $r \mapsto \int_m^M \alpha(t)^{-r}\,d\mu(t)$ forces **$p < q$** rather than $q < p$. The contradiction with $T(x) = \Theta(x^p)$ still goes through (since $q \neq p$), as does $0 < q < p$ for negative shifts $h(x, t) = -\varepsilon x$. When $\|\mu\| = 1$ ($p = 0$), however, even positive constant $\lambda, \mu$ preserve the Akra–Bazzi $\Theta$ bound because $(1 + t h(x, t)/x)^0 = 1$.
- **Lean formalization**:
  - Literal disproof (under all standing hypotheses, $\|\mu\| > 1$, and $0 < \varepsilon < 1 - 1/m$): `Papers.arxiv_2507_16064.sec6_2_q_lt_p_literal_false` proves $\neg (q < \mathrm{abExponent}\ \mu\ m\ M)$.
  - Concrete counterexample: `Papers.arxiv_2507_16064.sec6_2_q_lt_p_counterexample` ($\mu = 2\delta_3$, $\varepsilon = 1/12$, $p = \log_3 2 < q = \log_{12/5} 2$, $\neg (q < p)$, $T(x) = x^q$ solves the perturbed recurrence, and $\neg (x^q = \Theta(x^p))$).
  - Repaired necessity theorems and boundary witness: `Papers.arxiv_2507_16064.exists_shifted_exponent_add` ($p < q$), `Papers.arxiv_2507_16064.exists_shifted_exponent_sub` ($0 < q < p$), `Papers.arxiv_2507_16064.lim_mu_eq_zero_necessary`, `Papers.arxiv_2507_16064.lim_lam_eq_zero_necessary`, and `Papers.arxiv_2507_16064.lim_pos_sufficient_of_p_zero` ($\mu = \delta_3$, $p = 0$, $\lambda = \mu_{\mathrm{pert}} = 1/24$).

---

### 2. Section 7 (`divide_and_conquer.tex:1181-1189`): Necessity at the Boundary $\|\mu\| = 1$ ($p = 0$)

- **Source text (`divide_and_conquer.tex:1181-1189`)**:
  Theorem 7.1 (equation (25)) asserts under the standing conditions ($\|\mu\| \ge 1$) that the Akra–Bazzi bounds (19) hold for all $h \in H(\lambda, \mu)$ if and only if both $\int_1^\infty \frac{\lambda(t)}{t}\,dt < \infty$ and $\int_1^\infty \frac{\mu(t)}{t}\,dt < \infty$.
- **Discrepancy**:
  Sufficiency holds for every $\|\mu\| \ge 1$ (`akra_bazzi_perturbation_sufficient` and `akra_bazzi_perturbation_sufficient_of_p_zero`). For a *fixed* measure $\mu$ with $\|\mu\| = 1$ (so $p = 0$), necessity fails: when $p = 0$, the growth distortion factors $(1 \pm M \cdot)^{p}$ equal $1$, so even divergent $\lambda(t)/t$ and $\mu(t)/t$ leave every admissible solution within $\Theta(1 + \int_{x_0}^x t^{-1} g(t)\,dt)$. Necessity holds cleanly in both intended senses: (a) for any fixed measure with $\|\mu\| > 1$, and (b) universally across all finite measures with $\|\mu\| \ge 1$.
- **Lean formalization**:
  - Fixed-measure $\|\mu\| = 1$ counterexample: `Papers.arxiv_2507_16064.fixed_prob_measure_necessity_counterexample` ($\mu = \delta_3$, $p = 0$, $\lambda(x) = \mu_{\mathrm{pert}}(x) = \frac{1}{24} \varphi_1(x)$ with divergent $\int_1^\infty \frac{\lambda(t)}{t}\,dt$ and $\int_1^\infty \frac{\mu_{\mathrm{pert}}(t)}{t}\,dt$, where every admissible solution satisfies the Akra–Bazzi $\Theta$ bound).
  - Repaired characterizations: `Papers.arxiv_2507_16064.akra_bazzi_perturbation_iff_of_measure_gt_one` (fixed $\mu$ with $\|\mu\| > 1$) and `Papers.arxiv_2507_16064.akra_bazzi_perturbation_iff_universal` (quantified over all admissible $\mu$ with $\|\mu\| \ge 1$).

---

### 3. Appendix A, Item (3) (`divide_and_conquer.tex:1505-1513`): Swapped Exponents in Polynomial Growth Bounds

- **Source text (`divide_and_conquer.tex:1505-1513`)**:
  Appendix A, Item (3) states that there exist numbers $-\infty < \alpha < \beta < \infty$ and positive constants $A, B, X$ such that for $X \le x \le y$,
  $$B\left(\frac{y}{x}\right)^\beta \le \frac{f(y)}{f(x)} \le A\left(\frac{y}{x}\right)^\alpha.$$
- **Discrepancy**:
  Because $y / x \ge 1$ and $\alpha < \beta$, $(y / x)^{\beta - \alpha} \to \infty$ as $y \to \infty$, so no positive function satisfies this inequality. In Bingham–Goldie–Teugels (*Regular Variation*, 1987, Chapter 2), the exponents appear in the opposite order:
  $$B\left(\frac{y}{x}\right)^\alpha \le \frac{f(y)}{f(x)} \le A\left(\frac{y}{x}\right)^\beta.$$
- **Lean formalization**:
  - Literal disproof: `Papers.arxiv_2507_16064.appendix_item3_literal_false`.
  - Repaired predicate and equivalences: `Asymptotics.HasORegularPolyBounds`, `Papers.arxiv_2507_16064.appendix_item3_repair_nonvacuous`, `Papers.arxiv_2507_16064.appendix_item3_repair_of_isORegular`, `Papers.arxiv_2507_16064.appendix_oregular_iff_polyBounds`, and `Papers.arxiv_2507_16064.appendix_oregular_tfae`.

---

### 4. Appendix A (`divide_and_conquer.tex:1468-1477`): Steinhaus Set Domain $(1, \infty)$ and Positivity of $f_*$

- **Source text (`divide_and_conquer.tex:1468-1477`)**:
  Line 1468 states that if $f^*(\lambda) < \infty$ on a set $E$ in $\mathbf{R}^*$ (intended $\mathbf{R}^+ = (0, \infty)$) of positive measure, then $f^*(\lambda) < \infty$ for all $\lambda \ge a_0 \ge 1$. Lines 1473–1476 write $f_*(\lambda_0) > -\infty$ and $-\infty < f_*(\lambda) \le f^*(\lambda) < \infty$ (additive carryover from $\log f$), while Appendix A, Item (1) (line 1500) states $f_*(\lambda) > 0$.
- **Discrepancy**:
  1. Requiring positive measure in $(0, \infty)$ rather than $(1, \infty)$ fails for $f(x) = \exp(x)$: on $E = (0, 1) \subseteq (0, \infty)$, $f^*(\lambda) = 0 < \infty$, and $f_*(\lambda_0) = \infty > 0$ for all $\lambda_0 > 2a_0$, yet $f^*(\lambda) = \infty$ for all $\lambda > 1$ and $\exp$ is not O-regularly varying.
  2. Requiring only $f_*(\lambda_0) > -\infty$ rather than $0 < f_*(\lambda_0)$ fails for $f(x) = \exp(-x)$: for every $\lambda \ge 1$, $f^*(\lambda) \le 1 < \infty$, and as an extended real number $f_*(\lambda) \ge 0 > -\infty$ everywhere, yet $f_*(2) = 0$ and $\exp(-x)$ is not O-regularly varying.
  3. In the six-way equivalence, the scaling-index criteria `(1)` and `(2)` require Borel measurability of $f$ (assumed at line 1460) for the Uniform Boundedness / Steinhaus step, whereas `(3)`, `(4)`, `(5)` are equivalent to O-regular variation unconditionally.
- **Lean formalization**:
  - Counterexamples: `Papers.arxiv_2507_16064.appendix_positive_measure_unrestricted_counterexample` and `Papers.arxiv_2507_16064.appendix_neg_exp_lower_index_erratum`.
  - Repaired statements: `Papers.arxiv_2507_16064.appendix_steinhaus_tail`, `Papers.arxiv_2507_16064.appendix_bgt_propagation`, `Papers.arxiv_2507_16064.appendix_oregular_measurable_free_tfae`, and `Papers.arxiv_2507_16064.appendix_oregular_tfae`.

---

### 5. Minor Typographical Omissions

The following minor typographical slips in `divide_and_conquer.tex` are resolved directly in the Lean statements and proofs:
- `divide_and_conquer.tex:385` and `441` (Section 3.1): `B(x)` for `B f(x)` in the upper inequality for $S(A, B, c)$.
- `divide_and_conquer.tex:528` (Section 4): missing `=` in $T(x) \int_m^M T(x/t)\,d\mu(t) + g(x)$.
- `divide_and_conquer.tex:1299`, `1318`, `1348` (Section 7 proof): stray `v` on line 1299, `[1, m_0 x]` for `[1, m_0 x_0]` on line 1318, and `\Gamma_{j-1e}` for `\Gamma_{j-1}` on line 1348.
