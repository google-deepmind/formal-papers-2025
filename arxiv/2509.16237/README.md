# parSAT: Parallel Solving of Floating-Point Satisfiability (`arXiv:2509.16237`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations of Markus Krahl, Matthias Güdemann, and Stefan Wallentowitz, *"parSAT: Parallel Solving of Floating-Point Satisfiability"* (`arXiv:2509.16237`, DOI `10.4204/EPTCS.427.8`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *parSAT: Parallel Solving of Floating-Point Satisfiability*
- **Author(s)**: Markus Krahl, Matthias Güdemann, Stefan Wallentowitz
- **Copyright**: Copyright © 2025 Markus Krahl, Matthias Güdemann, Stefan Wallentowitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16237 (`arXiv:2509.16237v1`); DOI: https://doi.org/10.4204/EPTCS.427.8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, properties, and proofs in Sections 3, 4.1–4.3, and 5.4 of `arXiv:2509.16237`:

- **IEEE-754 binary formats, order, widening, and RNE arithmetic**: Bit-faithful representation `IEEE754 eb sb` (`Float32 = IEEE754 8 24`, `Float64 = IEEE754 11 53`), exact rational and extended-real semantics, IEEE-754 comparisons with signed zeros, infinities, and NaN payloads, exact `Float32 → Float64` widening (`main.tex:235-238, 453-461`), and computable round-to-nearest-ties-to-even (`RNE`) arithmetic `{+, -, *, /}`.
- **Bit-difference distance `θ` and negation-aware comparison distance `d`**: Equations (13)–(17) (`eq:theta`, `eq:theta-prop1`–`eq:theta-prop4`), Equations (3)–(12) (`eq:d-eq`–`eq:d-not-geq`), and the IEEE-754 NaN counterexample showing why syntactic negation rewriting fails (`main.tex:300-308`).
- **`L_{FP-SMT}` syntax, De Morgan + CNF translation `F_{CD}`, and objective `G`**: Mutually inductive floating-point SMT formulas (including arbitrary-arity interpreted functions and `ite`), Equation (1) (`eq:f-cnf`) lowered into canonical `Cslib.Logic.PL.CNF` (from `CslibFrontier.Logics.Propositional.CNF`), Equation (2) (`eq:f-opt`), complete proofs of Requirements **R(1)**, **R(2)**, and **R(3)** (`main.tex:253-261, 360-364`), NaN root preservation (`main.tex:362-364`), and multi-assertion conjunction (`main.tex:445-451`).
- **IEEE-754 `Float64`-valued evaluation of `G`**: Unconditional `Float64` soundness for **R(2)**, a concrete 18-literal `(+∞) * 0 = NaN` overflow counterexample to unshort-circuited `Float64` **R(1)**/**R(3)**, and an exact short-circuiting repair restoring **R(1)**–**R(3)** unconditionally in `Float64`.
- **Parallel GO portfolio, SMT solver combination, and Listing 1 (`ExP(1)`)**: Soundness and bounded-budget incompleteness of the parallel global-optimization portfolio (`main.tex:378-390, 474-485`), soundness and completeness preservation of the concurrent parSAT + SMT solver combination (`main.tex:849-856`), and bit-exact IEEE-754 binary32 verification of Listing 1 (`ExP(1)`, `main.tex:509-564`).

Sections 5.1–5.3 (`main.tex:578-839`) report empirical solver benchmarks and timings and contain no mathematical theorems.

## Main Results

All declarations live in namespace `Papers.arxiv_2509_16237`.

| Paper reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §3, §4.1: IEEE-754 `Float32`/`Float64` and exact widening (`235-238`, `453-461`) | `IEEE754`, `Float32`, `Float64`, `IEEE754.toDouble`, `IEEE754.toDouble_toRat`, `IEEE754.toDouble_toEReal`, `IEEE754.toDouble_fpEq`, `IEEE754.toDouble_fpLt`, `IEEE754.toDouble_fpLe` |
| §3: `L_{FP-SMT}` syntax and RNE semantics (`263-275`) | `ArithOp`, `BoolExpr`, `FPExpr`, `evalBool`, `evalFP`, `Satisfies`, `IsSatisfiable`, `IEEE754.roundRNE`, `IEEE754.fpAdd`, `IEEE754.fpSub`, `IEEE754.fpMul`, `IEEE754.fpDiv` |
| Eq. (1) `eq:f-cnf`: De Morgan + CNF `F_{CD}` (`277-287`) | `CompAtom`, `toCNF`, `eval_toCNF` |
| Eq. (2) `eq:f-opt`: Objective function `G` (`289-297`) | `litObjective`, `clauseObjective`, `cnfObjective`, `objective`, `multiAssertObjective` |
| §3: NaN breaks syntactic negation rewriting (`300-308`) | `nan_negation_rewriting_fails` |
| Eqs. (3)–(12) `eq:d-eq`–`eq:d-not-geq`: Comparison distance `d` (`314-332`) | `compDistNat`, `compDist`, `compDist_nonneg`, `compDist_eq_zero_iff` |
| Eqs. (13)–(17) `eq:theta`, `eq:theta-prop1`–`eq:theta-prop4`: Distance `θ` (`334-358`) | `thetaNat`, `theta`, `theta_nonneg`, `theta_eq_zero_imp_fpEq`, `theta_eq_zero_iff_fpEq`, `theta_symm`, `theta_pos_of_isNaN`, `theta_posZero_negZero` |
| §3: Requirements **R(1)**, **R(2)**, **R(3)** and NaN roots (`253-261`, `360-364`) | `objective_nonneg`, `satisfies_of_objective_eq_zero`, `objective_eq_zero_of_satisfies`, `objective_eq_zero_iff`, `exists_root_iff_isSatisfiable`, `nan_assignment_root_preserved` |
| §4.1: Multi-assertion sum (`445-451`) | `multiAssertObjective_nonneg`, `multiAssertObjective_eq_zero_iff` |
| §4.1: `Float64`-valued evaluation of `G` (`440-466`) | `objectiveFP`, `satisfies_of_objectiveFP_eq_zero`, `objectiveFP_overflow_counterexample`, `objectiveFPShortCircuit`, `objectiveFPShortCircuit_nonneg`, `objectiveFPShortCircuit_eq_zero_iff` |
| §3, §4.2: Parallel GO portfolio soundness and incompleteness (`378-390`, `474-485`) | `goThreadSearch`, `parSATPortfolio`, `parSATPortfolio_sound`, `parSATPortfolio_never_unsat`, `parSATPortfolio_sat_of_thread_finds`, `parSATPortfolio_incomplete_witness` |
| §5.4: Concurrent parSAT + SMT solver combination (`849-856`) | `combineParSATWithSMT`, `combineParSATWithSMT_sound_sat`, `combineParSATWithSMT_sound_unsat`, `combineParSATWithSMT_complete_of_smt_decides`, `combineParSATWithSMT_solves_smt_timeout` |
| §4.3: Listing 1 (`lst:smt-equation`) and **ExP(1)** (`509-564`) | `exA`, `exXs`, `exYs`, `exMaxY`, `exT`, `exFormula`, `exT_at_negTwo`, `exFormula_satisfied_at_negTwo`, `exT_at_posZero`, `exFormula_not_satisfied_at_posZero` |
| Non-vacuity witness for full `L_{FP-SMT}` | `fullLanguage_nonvacuity_witness` |

## Formalization Notes

1. **IEEE-754 `Float64` overflow in Equation (2) (`eq:f-opt`, `main.tex:292-297`, `main.tex:360-361`, `main.tex:456-466`, `arXiv:2509.16237`)**:
   - Over exact real (or natural-number) arithmetic (`objective`, `objectiveNat`), Requirements **R(1)**, **R(2)**, and **R(3)** hold unconditionally (`objective_nonneg`, `satisfies_of_objective_eq_zero`, `objective_eq_zero_of_satisfies`).
   - In Section 4.1 (`main.tex:456-466`), parSAT generates an executable `double`-precision (`Float64`) objective function evaluating Equation (2) directly. We prove that **R(2)** still holds unconditionally under direct left-to-right IEEE-754 `Float64` evaluation (`satisfies_of_objectiveFP_eq_zero`), because every falsified literal has distance at least `1.0` and cannot underflow to `0.0`.
   - However, without short-circuiting a clause upon encountering a `0.0` literal, the left-to-right `Float64` product of 17 falsified literals with distance `≥ 2^63` (specifically `+0.0 == -∞`, where `θ(+0.0, -∞) ≥ 2^63`) overflows past `2^1024` to `+∞`, and multiplying by a subsequent satisfied literal (`+0.0 == +0.0`, distance `0.0`) produces `(+∞) * 0.0 = NaN` in IEEE-754 arithmetic. On this 18-literal disjunction (`overflowCounterexampleFormula`), the formula is satisfied and `objective = 0`, yet `objectiveFP` evaluates to `NaN`, so neither `objectiveFP ≥ 0` (**R(1)**) nor `objectiveFP == 0` (**R(3)**) holds (`objectiveFP_overflow_counterexample`).
   - Short-circuiting each clause on zero (`objectiveFPShortCircuit`) eliminates `(+∞) * 0.0` and restores **R(1)**, **R(2)**, and **R(3)** unconditionally in IEEE-754 `Float64` arithmetic (`objectiveFPShortCircuit_nonneg`, `objectiveFPShortCircuit_eq_zero_iff`).
2. **IEEE-754 numerical equality vs. bit-pattern identity in Equation (15) (`eq:theta-prop2`, `main.tex:353-354`, `arXiv:2509.16237`)**:
   - Equation (15) writes `θ(f₁, f₂) = 0 → f₁ = f₂`. Under IEEE-754 semantics, `+0.0` and `-0.0` have distinct bit representations (`posZero ≠ negZero`) yet satisfy `+0.0 == -0.0` (`fpEq_posZero_negZero`) and `θ(+0.0, -0.0) = 0` (`theta_posZero_negZero`). Accordingly, `theta_eq_zero_imp_fpEq` and `theta_eq_zero_iff_fpEq` establish the exact characterization with respect to IEEE-754 numerical equality `IEEE754.fpEq`.

## Modules

- `Papers/arxiv_2509_16237.lean`: Top-level re-export umbrella.
- `Papers/arxiv_2509_16237/IEEE754.lean`: Bit-faithful `IEEE754 eb sb`, `Float32`, `Float64`, exact `toRat`/`toEReal` semantics, IEEE-754 comparisons, and exact `Float32 → Float64` widening `toDouble`.
- `Papers/arxiv_2509_16237/IEEE754Arith.lean`: Computable IEEE-754 `RNE` rounding and arithmetic (`+`, `-`, `*`, `/`) with non-underflow and overflow lemmas.
- `Papers/arxiv_2509_16237/Distance.lean`: Bit-difference distance `θ` (Equations 13–17), negation-aware comparison distance `d` (Equations 3–12), NaN counterexample, and `Float64` distance invariants.
- `Papers/arxiv_2509_16237/Language.lean`: `L_{FP-SMT}` syntax and semantics, De Morgan + CNF translation `F_{CD}` on `Cslib.Logic.PL.CNF` (Equation 1), objective `G` (Equation 2), Requirements **R(1)**–**R(3)**, NaN root preservation, and multi-assertion conjunction.
- `Papers/arxiv_2509_16237/FPArithmeticEval.lean`: Direct and short-circuiting `Float64` evaluation of `G`, unconditional `Float64` **R(2)** soundness, and the 18-literal `(+∞) * 0 = NaN` overflow counterexample.
- `Papers/arxiv_2509_16237/PortfolioAndExample.lean`: Parallel GO portfolio soundness and incompleteness, parSAT + SMT solver combination, exact binary32 verification of Listing 1 (`ExP(1)`), and full-language non-vacuity witnesses.

### Upstream Reuse

- `CslibFrontier.Logics.Propositional.CNF`: `Cslib.Logic.PL.CNF`, `Clause`, `Literal`, and evaluation lemmas (`CNF.eval`, `Clause.eval`, `Literal.eval`) for the CNF representation `F_{CD}`.
- `Mathlib`: `EReal`, `ℚ`, `ℝ`, `BitVec` / `Nat.log` / `Int.floor` arithmetic, and `List` order/algebra lemmas.
