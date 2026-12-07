# Benford Behavior in Stick Fragmentation Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bruce Fang, Ava Irons, Ella Lippelman, and Steven J. Miller,
*Benford Behavior in Stick Fragmentation Problems* (`arXiv:2508.17360v1`, staged source
`Benford_group_paper.tex`,
publication date `2025-08-24`; no separate version metadata file is present in the staged source).

## Source & Attribution

- **Title**: *Benford Behavior in Stick Fragmentation Problems*
- **Author(s)**: Bruce Fang, Ava Irons, Ella Lippelman, Steven J. Miller
- **Copyright**: Copyright © 2025 Bruce Fang, Ava Irons, Ella Lippelman, Steven J. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17360 (`arXiv:2508.17360v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, and theorem in Sections 1–2 of the paper is formalized
in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`s
and no additional axioms — with every paper declaration isolated in `namespace Papers.arxiv_2508_17360`
and re-exported via [`Papers/arxiv_2508_17360.lean`](Papers/arxiv_2508_17360/):

- **Shared Benford foundations**: Paper-independent results on base-$b$ leading digits, strong
  Benford convergence, equidistribution modulo $1$, Portmanteau/Fourier equivalence with
  `ProbabilityTheory.benfordMeasure`, leading-digit frequencies, and positive scale invariance
  live in the shared foundation module
  [`PaperLib/Probability/Benford/StrongConvergence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/Benford/StrongConvergence.lean)
  and are re-exported in [`BenfordConvergence.lean`](Papers/arxiv_2508_17360/BenfordConvergence.lean).
- **Both directions proved unconditionally**: In the source paper, Section 2 proves the necessity
  direction (when every adjacent ratio $\log_{10}(p_i / p_{i+1})$ is rational, convergence to
  strong Benford's law fails) and cites Fang–Miller `[FM]` for the sufficiency direction. Here,
  both necessity (`Papers.arxiv_2508_17360.not_isStrongBenford_fragStickLength_of_all_rat`) and
  sufficiency (`Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_of_exists_irrational`,
  proved via Fourier decay on the infinite product space) are established unconditionally in Lean
  with standard axioms.
- **Concrete numerical instances and unformalized prose**: Concrete trinomial ($m = 3$)
  proportion families from Section 4 (referred to as the appendix in Section 2; Figures
  `fig:tri1` and `fig:tri5`) are formally instantiated as explicit parameter witnesses
  (`Papers.arxiv_2508_17360.example_tri_rational_not_isStrongBenford` and
  `Papers.arxiv_2508_17360.example_tri_irrational_isStrongBenford`). Section 3 (*Future Work*)
  poses an open prose question about limiting non-Benford distributions, and the remaining
  Section 4 figures (`fig:tri2`, `fig:quadsum1`, `fig:quadsum2`, `fig:tri6`, `fig:quad1`,
  `fig:quad2`) are empirical plots covered by the general main theorem.

## Mathematical Overview

Fix an integer $m > 2$, proportions $p_1, \dots, p_{m-1} \in (0, 1)$ satisfying
$\sum_{i=1}^{m-1} p_i < 1$, and an initial stick length $L > 0$, setting
$p_m := 1 - \sum_{i=1}^{m-1} p_i$ (`Papers.arxiv_2508_17360.cutProportion`). Repeatedly
splitting every stick at proportions $p_1, \dots, p_m$ yields $m^N$ substicks after $N$ stages,
indexed uniformly by finite paths $\sigma : \mathrm{Fin}\, N \to \mathrm{Fin}\, m$ with lengths
`Papers.arxiv_2508_17360.pathStickLength` and multinomial representation
$$A_{k_1, \dots, k_m} = L p_1^{k_1} \cdots p_m^{k_m}, \qquad k_1 + \cdots + k_m = N$$
(`Papers.arxiv_2508_17360.multinomialStickLength`). Writing $y_i = \log_{10}(p_i / p_{i+1})$ for
$1 \le i \le m - 1$, `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation` characterizes
convergence of the $N$-stage stick lengths to strong Benford's law in base $10$: the process
converges to strong Benford's law (and consequently obeys the base-10 leading-digit law,
`Papers.arxiv_2508_17360.mainTheorem_stickFragmentation_hasBenfordLeadingDigit`) if and only if
$y_i \notin \mathbb{Q}$ for at least one $i \in \{1, \dots, m - 1\}$.

The formalization models trajectories as canonical infinite sequences in
$(\mathbb{N} \to \mathrm{Fin}\, m, \mathrm{fragMeasure}\, m)$ (`Papers.arxiv_2508_17360.fragMeasure`,
the countable product `Measure.infinitePi` of `categoricalMeasure (uniformSimplex (Fin m))`),
relates finite stage-$N$ marginals `Papers.arxiv_2508_17360.stageMeasure` to uniform counting
over all $m^N$ paths and to `TauCeti.Probability.multinomialMeasure`, proves the telescoping
factorization (`Papers.arxiv_2508_17360.multinomialStickLength_telescoping`,
`Papers.arxiv_2508_17360.logb_pathStickLength_telescoping`), establishes the finite-denominator
mod-1 support bound (`Papers.arxiv_2508_17360.card_image_fract_logb_pathStickLength_le`) when all
ratios are rational, and proves exponential decay of nonzero torus Fourier moments when at least
one adjacent ratio is irrational.

## Module Structure & Source Mapping

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [`PaperLib/Probability/Benford/StrongConvergence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/Benford/StrongConvergence.lean) | Paper-independent Benford foundations (Section 1.1 & Section 2 scale invariance) | `Real.leadingDigit`, `Real.leadingDigit_eq_iff`, `Real.existsUnique_mantissa_baseTen`, `ProbabilityTheory.IsStrongBenford`, `ProbabilityTheory.isStrongBenford_iff_Ico`, `ProbabilityTheory.IsEquidistributedModOneRV`, `ProbabilityTheory.isStrongBenford_iff_isEquidistributedModOneRV_logb`, `ProbabilityTheory.HasBenfordLeadingDigit`, `ProbabilityTheory.IsStrongBenford.hasBenfordLeadingDigit`, `ProbabilityTheory.isStrongBenford_iff_tendsToBenford`, `ProbabilityTheory.isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero`, `ProbabilityTheory.IsStrongBenford.const_mul`, `ProbabilityTheory.isStrongBenford_const_benfordMeasure`, `ProbabilityTheory.not_isStrongBenford_const` |
| [`Defs.lean`](Papers/arxiv_2508_17360/Defs.lean) | Section 1.2 model definitions (`sec: modelmulti`) | `Papers.arxiv_2508_17360.cutCounts`, `Papers.arxiv_2508_17360.sum_cutCounts`, `Papers.arxiv_2508_17360.adjLeft`, `Papers.arxiv_2508_17360.adjRight`, `Papers.arxiv_2508_17360.cutProportion`, `Papers.arxiv_2508_17360.sum_cutProportion`, `Papers.arxiv_2508_17360.cutProportion_pos`, `Papers.arxiv_2508_17360.stageMeasure`, `Papers.arxiv_2508_17360.fragMeasure`, `Papers.arxiv_2508_17360.prefixPath`, `Papers.arxiv_2508_17360.map_prefixPath_fragMeasure`, `Papers.arxiv_2508_17360.pathStickLength`, `Papers.arxiv_2508_17360.multinomialStickLength`, `Papers.arxiv_2508_17360.fragStickLength` |
| [`BenfordConvergence.lean`](Papers/arxiv_2508_17360/BenfordConvergence.lean) | Section 1.1 (`defi: benflaw`, `defi: sig`, `eqn:sigeq`, `eq:StrongBenfordBehavior`, `defi: unifmod1`, `eqn:unifdis`, `thm:unithm`), Section 2 scale invariance | `Papers.arxiv_2508_17360.leadingDigit`, `Papers.arxiv_2508_17360.existsUnique_mantissa_baseTen`, `Papers.arxiv_2508_17360.IsStrongBenford`, `Papers.arxiv_2508_17360.isStrongBenford_iff_Ico`, `Papers.arxiv_2508_17360.IsEquidistributedModOneRV`, `Papers.arxiv_2508_17360.isStrongBenford_iff_isEquidistributedModOneRV_logb`, `Papers.arxiv_2508_17360.HasBenfordLeadingDigit`, `Papers.arxiv_2508_17360.isStrongBenford_hasBenfordLeadingDigit`, `Papers.arxiv_2508_17360.isStrongBenford_hasBenfordLeadingDigit_ten`, `Papers.arxiv_2508_17360.isStrongBenford_const_mul` |
| [`StickModel.lean`](Papers/arxiv_2508_17360/StickModel.lean) | Section 1.2 (`sec: modelmulti`, `defi: mcoef`, `eq:mcoeq`, `thm: mthm`, `eqn: meq`), Section 2 (`factorization`) | `Papers.arxiv_2508_17360.cutCounts_mem_piAntidiag`, `Papers.arxiv_2508_17360.cutProportion_two`, `Papers.arxiv_2508_17360.stageMeasure_real_singleton`, `Papers.arxiv_2508_17360.stageMeasure_real_set`, `Papers.arxiv_2508_17360.pathStickLength_eq_multinomialStickLength`, `Papers.arxiv_2508_17360.card_piAntidiag_fin`, `Papers.arxiv_2508_17360.map_cutCounts_stageMeasure`, `Papers.arxiv_2508_17360.card_filter_cutCounts_eq_multinomial`, `Papers.arxiv_2508_17360.multinomial_eq_factorial_div_prod`, `Papers.arxiv_2508_17360.multinomialMeasure_real_singleton_eq`, `Papers.arxiv_2508_17360.multinomialTheorem_factorial`, `Papers.arxiv_2508_17360.fragMeasure_real_preimage_fragStickLength`, `Papers.arxiv_2508_17360.fragMeasure_real_preimage_eq_div`, `Papers.arxiv_2508_17360.fragMeasure_real_preimage_eq_multinomialMeasure`, `Papers.arxiv_2508_17360.fragMeasure_real_preimage_eq_sum_multinomial`, `Papers.arxiv_2508_17360.multinomialStickLength_telescoping`, `Papers.arxiv_2508_17360.logb_pathStickLength`, `Papers.arxiv_2508_17360.logb_pathStickLength_telescoping` |
| [`MainTheorem.lean`](Papers/arxiv_2508_17360/MainTheorem.lean) | Section 1 (`thm: 1 dimensional main theorem`, `thm:becker`), Section 2 (`thm: 1 dimensional main result`), Section 4 (`fig:tri1`, `fig:tri5`) | `Papers.arxiv_2508_17360.card_image_fract_logb_pathStickLength_le`, `Papers.arxiv_2508_17360.not_isStrongBenford_fragStickLength_of_all_rat`, `Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_of_exists_irrational`, `Papers.arxiv_2508_17360.general_stickFragmentation_iff`, `Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_iff_tendsto_ncard`, `Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_iff_tendsto_multinomial`, `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation`, `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation_iff_tendsto_ncard`, `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation_iff_tendsto_multinomial_sum`, `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation_hasBenfordLeadingDigit`, `Papers.arxiv_2508_17360.becker_fixedSingleProportion`, `Papers.arxiv_2508_17360.example_tri_rational_not_isStrongBenford`, `Papers.arxiv_2508_17360.example_tri_irrational_isStrongBenford` |
| [`Papers/arxiv_2508_17360.lean`](Papers/arxiv_2508_17360/) | Top-level paper entry point | Re-exports `Defs`, `BenfordConvergence`, `StickModel`, and `MainTheorem` |

## Verification

```bash
lake build PaperLib.Probability.Benford.StrongConvergence
lake exe runLinter --no-build PaperLib.Probability.Benford.StrongConvergence
lake env .lake/build/bin/module-system 'Papers.arxiv_2508_17360' PaperLib.Probability.Benford.StrongConvergence
```

## Formalization Notes

None.
