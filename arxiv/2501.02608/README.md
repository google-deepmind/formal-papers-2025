# Revisiting DRUP-based Interpolants with CaDiCaL 2.0 (`arXiv:2501.02608`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Revisiting DRUP-based Interpolants with CaDiCaL 2.0*
- **Author(s)**: Basel Khouri, Yakir Vizel
- **Copyright**: Copyright © 2025 Basel Khouri, Yakir Vizel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02608 (`arXiv:2501.02608v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical foundations and algorithmic correctness theorems of Basel Khouri and Yakir Vizel, *"Revisiting DRUP-based Interpolants with CaDiCaL 2.0"* (`arXiv:2501.02608`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are built directly on canonical upstream propositional logic carriers from `Cslib` (`Cslib.Logic.PL.Proposition`) and `CslibFrontier` (`Cslib.Logic.PL.{Literal, Clause, CNF}`, `Clause.resolvent`, `CNF.Derives`, `CNF.IsProof`, `CNF.Derivation`, `CNF.unitPropagate`, `CNF.IsInterpolant`, and `CNF.IsProof.exists_interpolant`). Experimental benchmark measurements on HWMCC'19 and HWMCC'20 (Section 4 of `main.tex`) are empirical software evaluations and are outside the theorem scope.

## Modules

- `Papers/arxiv_2501_02608/Defs.lean`: Clauses, non-tautology, subsumption, symmetric resolution, resolution derivations, trivial/chain resolution (`TVR`), chain derivations, derivation witnesses, unit propagation, Reverse Unit Propagation (Definition 1), DRUP proofs and `k`-active clause databases, Craig interpolants, `N`-colored CNFs (Definition 2), variable min/max colors, striped CNFs, sequence interpolants, and clause color ranges.
- `Papers/arxiv_2501_02608/UnitPropagation.lean`: Operational unit propagation traces with reason clauses, pluggable `UnitSelectionStrategy` (standard, core-prioritized, and color-ordered propagation), confluence/order-independence of UP, computable conflict analysis (`analyzeConflictTail`), Lemma 1 ([21]) (`G ⊢_UP c ↔ G ⊢_TVR c`), equivalence with `Cslib.Logic.PL.CNF.unitPropagate`, formalization-note counterexamples, and non-uniqueness of chain derivation witnesses.
- `Papers/arxiv_2501_02608/DRUP.lean`: Exact `k`-active clause characterization, computable forward DRUP validator, subsumption lowering, backward proof trimming (`trimDRUP`) with UNSAT core extraction, forward proof replay (`replayCore`) with topological reporting and clause color-range bounds, DRUP refutation soundness, and lowering to `CNF.Derivation`, `CNF.IsProof`, and `DerivationWitness`.
- `Papers/arxiv_2501_02608/Interpolation.lean`: McMillan's binary Craig interpolation and `N`-colored sequence interpolation over resolution and DRUP refutations, linear-size Boolean circuit interpolation via `CslibFrontier`, soundness of single-step and iterated proof minimization (`Minimizer`), and an unconditional 3-color striped BMC joint non-vacuity witness.
- `Papers/arxiv_2501_02608.lean`: Top-level umbrella module exporting all four submodules.

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2501_02608.*`) |
| :--- | :--- |
| Resolution rule & soundness (`main.tex:197-198`) | `resolveOn`, `eval_resolveOn`, `eval_cons_resolveOn` |
| Resolution derivation (`main.tex:200`) | `IsResolutionDerivation`, `isResolutionDerivation_iff_isProof_reverse` |
| Trivial / chain resolution (`main.tex:201-202`) | `ChainResolves`, `DerivesTVRExact`, `DerivesTVR` |
| Chain derivation & derivation witness (`main.tex:203-212`) | `IsChainDerivation`, `DerivationWitness`, `isDRUPRefutation_exists_derivationWitness` |
| Unit clause, UP, conflict (`main.tex:214-215`) | `IsUnitClause`, `IsFalsifiedClause`, `UPDerives`, `UPConflict`, `UPReasonTrace`, `runUPWithStrategy_isSome_iff` |
| Definition 1 (RUP) (`main.tex:221-223`) | `HasRUP`, `rup_sound`, `checkRUP_eq_true_iff`, `hasRUP_iff_nil_mem_unitPropagate_dedup` |
| Lemma 1 ([21]) (`G ⊢_UP c ↔ G ⊢_TVR c`, `main.tex:227-229`) | `rup_iff_derivesTVR`, `rup_nil_iff_derivesTVRExact`, `exists_rup_not_derivesTVRExact`, `exists_tautology_rup_not_derivesTVR` |
| DRUP format, `k`-active clauses & forward validation (`main.tex:231-235`) | `DRUPStep`, `activeBefore`, `mem_activeBefore_nil_iff`, `IsValidDRUP`, `IsDRUPRefutation`, `validateDRUPRefutation_eq_true_iff`, `isDRUPRefutation_not_satisfiable` |
| Craig interpolant & resolution extraction (`main.tex:238-245`) | `IsCraigInterpolant`, `mcmillan_isCraigInterpolant`, `drup_exists_craigInterpolant`, `drup_exists_circuit_interpolant` |
| Definition 2 (`N`-Colored CNF) & variable colors (`main.tex:247-262`) | `ColoredCNF`, `ColoredCNF.minColor`, `ColoredCNF.maxColor` |
| Sequence interpolant for striped CNF (`main.tex:264-273`) | `ColoredCNF.IsStriped`, `IsGeneralSequenceInterpolant`, `IsSequenceInterpolant`, `seqInterpolantOfDerivation_isSequenceInterpolant`, `drup_exists_sequenceInterpolant` |
| Clause color range (`Range = (κ_↓, κ_↑)`, `main.tex:308`) | `ClauseRange`, `computeReplayRanges`, `computeReplayRangesAux_spec` |
| Backward trimming (`trim()`) & UNSAT core (`main.tex:333-344, 385-387`) | `trimDRUP`, `trimDRUP_coreOriginal_subset`, `trimDRUP_isValidCoreProof`, `trimDRUP_extracts_unsat_core` |
| Forward replay (`replay()` / `ResolutionProofIterator`, `main.tex:345-362, 394`) | `ReplayStep`, `replayCore`, `replayCore_topological` |
| Proof-space exploration, core-prioritized & color-ordered UP (`main.tex:363-368`) | `coreFirstUnitStrategy`, `colorOrderedUnitStrategy`, `colorOrdered_conflict_iff`, `exists_distinct_chain_derivations` |
| `Minimizer` & iterated proof minimization (`main.tex:371-387, 396-398`) | `minimizer_craigInterpolant_sound`, `minimizer_sequenceInterpolant_sound`, `iteratedMinimizer_sound` |
| Joint non-vacuity witness (3-color striped BMC + DRUP deletion) | `bmcWitness`, `bmcDRUPProof`, `bmcWitness_joint_nonvacuity` |

## Formalization Notes

1. **Subsumption and non-tautology in Lemma 1 ([21]) (`main.tex:227-229`, `arXiv:2501.02608`)**:
   - The paper states $G \vdash_{\mathrm{UP}} c \iff G \vdash_{\mathrm{TVR}} c$ for a CNF formula $G$ and clause $c$, following the standing clause convention on `main.tex:198` (clauses do not contain complementary literals) and the subsumption remark on `main.tex:231` ("checking that each clause is subsumed (using UP) by prior clauses").
   - In Lean, two literal boundary cases clarify the exact equivalence:
     - **Subsumption (`DerivesTVR` vs. `DerivesTVRExact`)**: Without allowing subsumption (`∃ c', DerivesTVRExact G c' ∧ Subsumes c' c`), exact trivial resolution fails even for non-tautological clauses over $\mathrm{Var}(G)$. `Papers.arxiv_2501_02608.exists_rup_not_derivesTVRExact` proves under standard Lean axioms that $G = \{\{x_0\}, \{x_1, x_2\}\}$ and $c = \{x_0, x_1\}$ satisfy `HasRUP G c` while `¬ DerivesTVRExact G c`.
     - **Tautological clauses**: When $c$ contains complementary literals, $\neg c$ immediately causes a UP conflict regardless of $G$. `Papers.arxiv_2501_02608.exists_tautology_rup_not_derivesTVR` proves under standard Lean axioms that $G = \emptyset$ and $c = \{x_0, \neg x_0\}$ satisfy `HasRUP G c` while `¬ DerivesTVR G c`.
   - With `NonTaut c` and subsumptive trivial resolution `DerivesTVR`, `Papers.arxiv_2501_02608.rup_iff_derivesTVR` establishes the sharp bidirectional equivalence `HasRUP G c ↔ DerivesTVR G c`, and `Papers.arxiv_2501_02608.rup_nil_iff_derivesTVRExact` establishes the exact equality `HasRUP G [] ↔ DerivesTVRExact G []` for the empty clause.
2. **Chain pivot count notation (`main.tex:202`, `arXiv:2501.02608`)**:
   - Line 202 writes a $k$-clause chain $\alpha_1, \dots, \alpha_k \vdash_{\mathrm{TVR}}^{\vec{x}} \alpha$ with $\vec{x} = (x_1, \dots, x_k)$. A linear resolution chain over $k \ge 1$ premise clauses performs $k - 1$ resolution steps and therefore uses $k - 1$ distinct pivots (`ChainResolves.length_eq : chain.length = pivots.length + 1`).
