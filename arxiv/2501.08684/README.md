# Cellular Automata Can Really Solve the Parity Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Cellular automata can really solve the parity problem* by Barbara Wolnik,
Anna Nenca, Pedro Paulo Balbi, and Bernard De Baets (`arXiv:2501.08684`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Cellular automata can really solve the parity problem*
- **Author(s)**: Barbara Wolnik, Anna Nenca, Pedro Paulo Balbi, Bernard De Baets
- **Copyright**: Copyright © 2025 Barbara Wolnik, Anna Nenca, Pedro Paulo Balbi, Bernard De Baets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08684 (`arXiv:2501.08684v2`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

Formalized source file: `cellular_automata_can_really_solve_the_parity_problem_ver2.tex` (arXiv submission date `2025-11-10`).

## Formalization Scope

This formalization covers all definitions, active-transition tables, propositions, lemmas,
corollaries, and theorems of Sections 2–4 of `arXiv:2501.08684`, together with the Figure 1
13-cell space-time traces (both the corrected and original unreflected BFO rules) and the Figure 2
switch-count example. Every theorem is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s.

Main headline results:

- **Parity conservation** (`bfo_parity`, `bfo_parity_iterate`, `parityBool_bfoRule_iterate`): the
  corrected radius-4 BFO global rule `bfoRule` preserves parity on every finite cyclic grid `ZMod n`
  (`n ≠ 0`).
- **Fixed points** (`bfo_fixed_point_iff`, `not_bfo_fixed_point_even_witness`): on every
  odd-length cyclic grid, `bfoRule x = x` if and only if `x` is homogeneous (all `0`s or all `1`s),
  with `01` on `ZMod 2` witnessing necessity of odd length.
- **Switch monotonicity and AT-pair dynamics** (`switchCount_bfoRule_le`,
  `switchCount_bfoRule_iterate_antitone`, `lem_t1t2`–`lem_t9t12`, `bfo_switch_dynamics`): the
  box/switch count `switchCount` never increases under `bfoRule` and strictly decreases whenever
  `D₅,₆ʳ`, `D₇,₈ʳ`, `D₉,₁₀ʳ`, `D₉,₁₂ʳ`, or block-merging `T₁,₂`/`T₃,₄` occurs.
- **Non-persistence of ordered blocks** (`orderedBlock_length_le_of_odd`, `thm_5_12`, `lem_alter`,
  `lem_D56`, `lem_longer`, `prop_snakes`, `cor_snakes`): no configuration with constant switch count
  on an odd-length grid contains any ordered block or box-domain AT configuration.
- **Solution to the parity problem** (`constantSwitches_iff_isHomogeneous`,
  `bfo_eventually_isHomogeneous`, `bfo_solves_parity_problem`): `bfoLocalRule` solves the parity
  problem on all odd-length cyclic configurations (`SolvesParityProblem 4 bfoLocalRule`).
- **Failure of the original BFO rule** (`origBfoLocalRule`, `origBfo_period_13_fig1`,
  `not_solvesParityProblem_origBfoLocalRule`): explicit verification that the original unreflected
  rule enters a period-13 cycle on `0001110101001` and therefore does not solve the parity problem.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2501_08684` and are re-exported by
[`Papers/arxiv_2501_08684.lean`](Papers/arxiv_2501_08684/).

| Module | Source sections / labels | Main declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2501_08684/Defs.lean) | Sec. 2: Def. 1, Tables `tab`, `SevenATpairs`, `tab-2`, Def. `def:switch`, Prop. `prop:hom=0`, Figs. `fig:ts-diagram`, `fig:example` | `Config`, `IsHomogeneous`, `parity`, `parityBool`, `cyclicCA`, `SolvesParityProblem`, `at1`–`at12`, `bfoLocalRule`, `bfoRule`, `HasD12`–`HasD912b`, `IsBox`, `HasSwitch`, `switchCount`, `isHomogeneous_iff_switchCount_eq_zero`, `fig1_converges_in_13`, `fig2_switch_counts` |
| [`ParityAndFixedPoints.lean`](Papers/arxiv_2501_08684/ParityAndFixedPoints.lean) | Sec. 2: Table `tab`, Thm. `thm:BFO1`, Thm. `thm:BFO2`; Sec. 4: Table `tab-3` | `bfo_at_pairwise_disjoint`, `bfoFlip_zmod2_eq_sum`, `bfo_parity`, `parityBool_bfoRule_iterate`, `bfo_fixed_point_iff`, `exists_bfoRule_ne_of_not_isHomogeneous`, `not_bfo_fixed_point_even_witness`, `bfoRule_eq_true_of_false`, `bfoRule_eq_false_of_true`, `hasD78b_step_hasD56r`, `hasD911_step_values` |
| [`SwitchDynamics.lean`](Papers/arxiv_2501_08684/SwitchDynamics.lean) | Sec. 3 (`sec:dyn_switches`): Lemmas `lem:t1t2`–`lem:t9t12`, Prop. `thm:c` | `hasPat`, `originOffset`, `switchOrigin`, `hasSwitch_switchOrigin_of_hasSwitch`, `injOn_switchOrigin`, `switchCount_bfoRule_le`, `switchCount_bfoRule_iterate_antitone`, `lem_t1t2`–`lem_t9t12`, `bfo_switch_dynamics` |
| [`OrderedBlocks.lean`](Papers/arxiv_2501_08684/OrderedBlocks.lean) | Sec. 4 (`sec:main_theorem`): Def. `def:OB`, Lemmas `lem:OB`, `lem:alter`, `lem:D56`, `lem:longer`, Props. `thm:5-12`, `lem:snakes`, Cor. `cor:snakes` | `ConstantSwitches`, `IsOrderedBlock`, `IsMaximalOrderedBlock`, `orderedBlock_length_le_of_odd`, `NoForbiddenPatterns`, `AlwaysNoForbidden`, `orderedBlock_step`, `no_010101_of_noForbidden`, `no_001100_of_noForbidden`, `maximalOrderedBlock_not_end_0011`, `maximalOrderedBlock_not_end_11_step`, `no_orderedBlock_of_alwaysNoForbidden`, `no_forbidden_box_domains_of_alwaysNoForbidden` |
| [`MainTheorem.lean`](Papers/arxiv_2501_08684/MainTheorem.lean) | Sec. 4 (`thm:5-12`–`main`), Sec. 2 (`fig:ts-diagram` right column) | `constantSwitches_no_forbidden_patterns`, `constantSwitches_alwaysNoForbidden`, `thm_5_12`, `lem_alter`, `lem_D56`, `lem_longer`, `prop_snakes`, `cor_snakes`, `constantSwitches_iff_isHomogeneous`, `bfo_eventually_isHomogeneous`, `bfo_solves_parity_problem`, `origBfoLocalRule`, `origBfo_period_13_fig1`, `not_solvesParityProblem_origBfoLocalRule` |

## Building

```bash
lake build
```
