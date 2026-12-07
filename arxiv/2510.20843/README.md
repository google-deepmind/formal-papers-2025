# Formalization of `arXiv:2510.20843v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gourav Banerjee, *"Necessary And Sufficient Characterization Of Absolutely Continuous Functions Defined Over Unbounded Intervals."* (`arXiv:2510.20843v2`).

## Formalization Notes

1. **Abstract phrasing of Lebesgue's Fundamental Theorem of Calculus on `[a, b]` (`main.tex:30`, `arXiv:2510.20843v2`)**:
   The Abstract states that Lebesgue's Fundamental Theorem of Calculus gives a necessary and sufficient condition for a function on a closed bounded interval `[a, b]` to be absolutely continuous, namely that its derivative lies in $L^1_{\mathrm{loc}}([a, b])$. Having $f' \in L^1_{\mathrm{loc}}([a, b])$ alone is necessary (and agrees with $f' \in L^1([a, b])$ on compact $[a, b]$), but not sufficient without the integral representation $f(x) = f(a) + \int_a^x f'(t)\,dt$: the Cantor function is continuous on $\mathbb{R}$ and differentiable almost everywhere with derivative $0 \in L^1_{\mathrm{loc}}([0, 1])$, yet fails to be absolutely continuous on $[0, 1]$. Section 1 (`main.tex:52–62`) and Section 3 (`main.tex:262–280`) give the complete necessary and sufficient statement.
   - Counterexample in Lean (under standard Lean axioms): `Papers.arxiv_2510_20843.cantorFunction_deriv_mem_l1LocSpace_and_notMem_acSpace_Icc`
   - Sharp compact-interval characterization: `Papers.arxiv_2510_20843.mem_acSpace_Icc_iff_exists_integrableOn`

2. **Abstract containment wording for $L^1_G(\mathbb{R})$ (`main.tex:33`, `arXiv:2510.20843v2`)**:
   The Abstract refers to $L^1_G(\mathbb{R})$ as "(a strict subspace of $L^1(\mathbb{R})$)". In fact, $L^1(\mathbb{R}) \subsetneq L^1_G(\mathbb{R}) \subsetneq L^1_{\mathrm{loc}}(\mathbb{R})$, as the paper itself depicts in the Section 2 Venn diagram (`main.tex:138–228`) and states in Section 3 (`main.tex:348`); for example, the constant function $1$ lies in $L^1_G(\mathbb{R}) \setminus L^1(\mathbb{R})$.
   - Counterexample in Lean (under standard Lean axioms): `Papers.arxiv_2510_20843.not_l1GSpace_subset_l1Space_univ`
   - Sharp inclusions: `Papers.arxiv_2510_20843.l1Space_ssubset_l1GSpace_univ` and `Papers.arxiv_2510_20843.l1GSpace_ssubset_l1LocSpace_univ`

3. **Theorem 2 interval non-degeneracy (`main.tex:555`, `arXiv:2510.20843v2`)**:
   Theorem 2 states that $L^1_G(\mathbb{I})$ is a proper subset of $L^1_H(\mathbb{I})$ for an interval $\mathbb{I}$. While the inclusion $L^1_G(\mathbb{I}) \subseteq L^1_H(\mathbb{I})$ holds for every interval (in fact every Lebesgue-measurable set), strictness requires $\mathbb{I}$ to be non-degenerate (`I.Nontrivial`): on empty or singleton intervals (`I.Subsingleton`), every finite-measure subset and superlevel set has measure zero, so $L^1_G(\mathbb{I}) = L^1_H(\mathbb{I})$.
   - Sharp strictness for all non-degenerate intervals: `Papers.arxiv_2510_20843.l1GSpace_ssubset_l1HSpace`
   - Empty/singleton equality: `Papers.arxiv_2510_20843.l1GSpace_eq_l1HSpace_of_subsingleton`

## Source & Attribution

- **Title**: *Necessary And Sufficient Characterization Of Absolutely Continuous Functions Defined Over Unbounded Intervals*
- **Author(s)**: Gourav Banerjee
- **Copyright**: Copyright © 2025 Gourav Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20843v2 (`arXiv:2510.20843v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, counterexamples, applications, and Venn-diagram space classifications from `arXiv:2510.20843v2` (`main.tex`, Sections 1–3, together with both TikZ figures and verbatim Venn witnesses $f_1, \dots, f_7$) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Discrepancies in the Abstract (`main.tex:30`, `main.tex:33`) and the empty/singleton boundary of Theorem 2 (`main.tex:555`) are documented in `## Formalization Notes` with explicit counterexamples and sharp statements.

General domain-independent theory for global absolute continuity on arbitrary subsets of $\mathbb{R}$, the finite-measure integrable space $L^1_G(S)$ (`MeasureTheory.MemFiniteMeasureIntegrableOn`), the superlevel-finite space $L^1_H(S)$ (`MeasureTheory.MemSuperlevelFiniteOn`), the decomposition $L^1_G(S) = L^1(S) + L^\infty(S)$, and the derivative characterization on order-connected subsets is developed in the three leaf modules `PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.Defs`, `PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.FunctionSpaces`, and `PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.Characterization`, and specialized to the paper's Lebesgue-measurable function spaces (`NullMeasurable f (volume.restrict I)`) inside `namespace Papers.arxiv_2510_20843`.

## Section-to-Module Mapping

| Source section (`main.tex`, `arXiv:2510.20843v2`) | Lean module | Principal declarations (`Papers.arxiv_2510_20843`) |
|:--- |:--- |:--- |
| **Abstract** (lines 30, 33) & **Formalization notes** | `Papers/arxiv_2510_20843/SpaceClassification.lean` (`## Formalization Notes`) | `cantorFunction_deriv_mem_l1LocSpace_and_notMem_acSpace_Icc`, `not_l1GSpace_subset_l1Space_univ` |
| **Section 1 — Introduction** (lines 42–100): compact-interval Lebesgue FTC overview, motivating examples on $\mathbb{R}$ ($AC(\mathbb{R}) \subsetneq AC_{\mathrm{loc}}(\mathbb{R})$, $f(x) = x$) | `Papers/arxiv_2510_20843/SpaceClassification.lean` | `id_mem_acSpace_univ_and_deriv_not_integrable`, `acSpace_subset_acLocSpace`, `deriv_locallyIntegrableOn_of_mem_acSpace`, `l1GSpace_ssubset_l1LocSpace_univ` |
| **Section 2 — Function spaces of our interest** (lines 105–137): definitions of $AC(\mathbb{I})$, $AC_{\mathrm{loc}}(\mathbb{I})$, $L^1_G(\mathbb{I})$, $L^1_H(\mathbb{I})$ | `Papers/arxiv_2510_20843/SpaceClassification.lean` | `L1GSpace`, `ACSpace`, `ACLocSpace`, `L1HSpace`, `mem_acSpace_iff_absolutelyContinuousOn`, `mem_acLocSpace_iff_locallyAbsolutelyContinuousOn`, `mem_l1GSpace_iff_memFiniteMeasureIntegrableOn`, `mem_l1HSpace_iff_memSuperlevelFiniteOn`, `derivWithin_ae_eq_deriv_of_ordConnected` |
| **Section 2 — Venn diagram & space classification** (lines 138–228, including TikZ Venn diagram and examples $f_1, \dots, f_7$) | `Papers/arxiv_2510_20843/SpaceClassification.lean` | `L1Space`, `LInftySpace`, `L1LocSpace`, `mem_l1GSpace_iff_exists_l1Space_add_lInftySpace`, `vennFun1`–`vennFun7`, `l1Space_ssubset_l1GSpace_univ`, `lInftySpace_ssubset_l1GSpace_univ`, `l1Space_inter_lInftySpace_nontrivial`, `l1Space_not_subset_lInftySpace_univ`, `lInftySpace_not_subset_l1Space_univ`, `l1Space_union_lInftySpace_ssubset_l1GSpace_univ`, `l1GSpace_ssubset_l1LocSpace_inter_l1HSpace_univ`, `l1LocSpace_not_subset_l1HSpace_univ`, `l1HSpace_not_subset_l1LocSpace_univ`, `joint_nonvacuity_example_univ` |
| **Section 3 — Fundamental Theorem Of Calculus: compact-interval Lebesgue FTC** (lines 258–280): AC on $[a, b]$, Lebesgue FTC, indefinite-integral equivalence | `Papers/arxiv_2510_20843/SpaceClassification.lean` | `mem_acSpace_Icc_iff_Ioo`, `acSpace_Icc_ae_differentiable_and_ftc`, `indefiniteIntegral_mem_acSpace_Icc`, `mem_acSpace_Icc_iff_exists_integrableOn` |
| **Section 3 — Example 0.7 ($AC_{\mathrm{loc}}(\mathbb{R}) \setminus AC(\mathbb{R})$)** (lines 285–342, including TikZ arch plot) | `Papers/arxiv_2510_20843/PeriodicSqrtExample.lean` | `periodicSqrt`, `periodicSqrt_periodic`, `periodicSqrt_eq_sqrt_sub_two_mul`, `periodicSqrt_eq_sqrt_two_mul_sub`, `continuous_periodicSqrt`, `locallyAbsolutelyContinuousOn_periodicSqrt_univ`, `sum_length_periodicSqrt_witness_lt`, `sum_osc_periodicSqrt_witness_eq`, `tendsto_sum_osc_periodicSqrt_witness_atTop`, `not_absolutelyContinuousOn_periodicSqrt_univ` |
| **Section 3 — Theorem 0.8 (Theorem 1)** (lines 354–541): $f \in AC(\mathbb{I}) \iff f \in AC_{\mathrm{loc}}(\mathbb{I}) \wedge f' \in L^1_G(\mathbb{I})$ on $\mathbb{R}$ and any interval $\mathbb{I} \subseteq \mathbb{R}$ | `Papers/arxiv_2510_20843/SpaceClassification.lean` (`PaperLib/MeasureTheory/Function/GlobalAbsoluteContinuity/Characterization.lean`) | `mem_acSpace_univ_iff`, `mem_acSpace_iff_acLoc_and_deriv`, `mem_acSpace_iff_derivWithin` (backed by `MeasureTheory.absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv`) |
| **Section 3 — Application of Theorem 1** (Remark 0.10, lines 543–551): finite-measure set $A = \bigcup_{n \ge 1} [2n, 2n + 1/n^2]$ with $\int_A \lvert f'\rvert = \infty$ | `Papers/arxiv_2510_20843/PeriodicSqrtExample.lean`, `Papers/arxiv_2510_20843/SpaceClassification.lean` | `periodicSqrtTestSet`, `volume_periodicSqrtTestSet_lt_top`, `lintegral_abs_deriv_periodicSqrt_testSet_eq_top`, `not_memFiniteMeasureIntegrableOn_deriv_periodicSqrt`, `deriv_periodicSqrt_notMem_l1GSpace_univ`, `periodicSqrt_notMem_acSpace_univ_via_l1GSpace` |
| **Section 3 — Theorem 0.11 (Theorem 2)** (lines 554–612): $L^1_G(\mathbb{I}) \subsetneq L^1_H(\mathbb{I})$ (for non-degenerate $\mathbb{I}$) and $(L^1_H(\mathbb{I}))^c \subseteq (L^1_G(\mathbb{I}))^c$ | `Papers/arxiv_2510_20843/SpaceClassification.lean` (`PaperLib/MeasureTheory/Function/GlobalAbsoluteContinuity/FunctionSpaces.lean`) | `l1GSpace_subset_l1HSpace`, `l1GSpace_ssubset_l1HSpace`, `l1GSpace_eq_l1HSpace_of_subsingleton`, `l1GSpace_ssubset_l1HSpace_univ`, `compl_l1HSpace_subset_compl_l1GSpace`, `deriv_mem_l1HSpace_of_mem_acSpace`, `derivWithin_mem_l1HSpace_of_mem_acSpace` (backed by `MeasureTheory.MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn`) |
| **Section 3 — Application of Theorem 2** (Remark 0.12, lines 614–619): $\mu\{x \in \mathbb{R} \mid \lvert f'(x)\rvert > r\} = \infty$ for all $r > 0$ | `Papers/arxiv_2510_20843/PeriodicSqrtExample.lean`, `Papers/arxiv_2510_20843/SpaceClassification.lean` | `volume_gt_abs_deriv_periodicSqrt_eq_top`, `not_memSuperlevelFiniteOn_deriv_periodicSqrt`, `deriv_periodicSqrt_notMem_l1HSpace_univ`, `periodicSqrt_notMem_acSpace_univ_via_l1HSpace` |

## Verification

Build, lint, and verify axioms and module visibility with:

```bash
lake build --no-ansi -q \
  Papers.arxiv_2510_20843.PeriodicSqrtExample \
  Papers.arxiv_2510_20843.SpaceClassification
lake exe runLinter --no-build \
  Papers.arxiv_2510_20843.PeriodicSqrtExample \
  Papers.arxiv_2510_20843.SpaceClassification
lake exe module-system \
  Papers.arxiv_2510_20843.PeriodicSqrtExample \
  Papers.arxiv_2510_20843.SpaceClassification
lake exe axioms --module Papers.arxiv_2510_20843.SpaceClassification
python3 .lake/packages/PaperLib/scripts/pre_commit.py
```
