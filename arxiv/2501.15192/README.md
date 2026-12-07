# A Polynomial-Time Algorithm for the Automatic Baire Property (`arXiv:2501.15192`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A polynomial-time algorithm for the automatic Baire property*
- **Author(s)**: Ludwig Staiger
- **Copyright**: Copyright © 2025 Ludwig Staiger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15192 (`arXiv:2501.15192`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Ludwig Staiger's paper *A polynomial-time algorithm for the automatic Baire property* (`arXiv:2501.15192`) in Lean 4, built on `Mathlib`, `Cslib` (`Cslib.Automata.DA`, `Cslib.ωSequence`, `Cslib.ωLanguage`), and `CslibFrontier` (`Cslib.Complexity.L`, `Cslib.Complexity.NL`, `Cslib.Complexity.STCON`, `Cslib.Complexity.StronglyConnected`, and `Turing.MultiTapeTM.ComputableInPolyTime`).

Every definition, lemma, property, theorem, corollary, complexity bound, and algorithmic construction in the compiled source (`main.tex`) is formalized without `sorry`, `admit`, or `native_decide`, depending strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules

- `Papers/arxiv_2501_15192.lean`: top-level entrypoint re-exporting all submodules.
- `Papers/arxiv_2501_15192/CantorSpace.lean`: Cantor space `X^ω`, prefix operators, nowhere dense and meagre sets, `Σ₂`/`Π₂` hierarchy, Definition 1 (`def.Baire`), and Theorem 7 (the Baire property of Borel sets).
- `Papers/arxiv_2501_15192/AutomataLoops.lean`: deterministic Muller and Büchi languages on `Cslib.Automata.DA`, loop set `LOOP_A`, Lemma 1 (`l.boolop`), prefix-free regular languages `U_s` and `V_{(s; Z)}`, and Lemma 2 (`l.decomp`).
- `Papers/arxiv_2501_15192/SCCDensity.lean`: `SCC_A`, terminal SCCs `SCC_A^t`, condensation order `↦`, Property 3 (`pro.scc`), Theorem 4 (`th.termloop`), Lemma 5 (`l.open`), and Lemma 6 (`l.meagre`).
- `Papers/arxiv_2501_15192/AutomaticBaire.lean`: Theorem 10 (`th.maxloop`), Definition 2 (`def.ABaire`), Theorem 8 (`th.finkel`), Corollary 9 (`c.finkel`), and optimality of `Σ₂` on `{0, 1}^* · 0^ω`.
- `Papers/arxiv_2501_15192/FinAutomata.lean`: finite deterministic automata carriers (`FinDA`, `FinMuller`, `FinBuchi`), canonical bit-string encodings, and Lemma 11 (`l.SW`) part 1 (`Z ⊆ Z' ∈ L ⊆ NL`).
- `Papers/arxiv_2501_15192/ComplexityNL.lean`: Lemma 11 (`l.SW`) part 2 (`Z ∈ LOOP_A ∈ NL`).
- `Papers/arxiv_2501_15192/PolyTimeRaw.lean`: raw polynomial-time reachability closure, terminal SCC extraction, and Sections 4.1 and 4.2 constructions with `ComputableInPolyTime` certificates.
- `Papers/arxiv_2501_15192/Algorithms.lean`: reachability and terminal SCC characterization, quotient automaton `A₁`, and Section 4.1 Muller construction correctness and polynomial-time computability.
- `Papers/arxiv_2501_15192/BuchiAlgorithms.lean`: Section 4.2 weak-Büchi and quadratic-size Büchi construction correctness, polynomial-time computability, and the concrete joint non-vacuity witness `witness_nontrivial_automatic_baire`.

## Main Results

All declarations below live in `namespace Papers.arxiv_2501_15192`.

| Source Item (`main.tex`) | Lean Declaration | Summary |
| --- | --- | --- |
| Sec. 1.2 (lines 139–140) | `isNowhereDense_of_isPi2_isMeagre` | Every meagre `Π₂` (`G_δ`) subset of `X^ω` is nowhere dense. |
| Sec. 2.1 (lines 162–167) | `mem_loopSet_iff`, `mem_loopSet_iff_induced` | Graph-theoretic characterization of `LOOP_A`. |
| Lemma 1 (`l.boolop`, lines 181–192) | `mullerLang_boolOp`, `mullerLang_le_iff` | Boolean operations and inclusion on Muller languages reduce to table operations on `LOOP_A`. |
| Lemma 2 (`l.decomp`, lines 214–222) | `mullerLang_eq_iSup_decomp` | `L(A, T) = ⋃_{Z ∈ T ∩ LOOP_A} U_{s_Z} · V_{(s_Z; Z)}^ω`. |
| Property 3 (`pro.scc`, lines 254–263) | `scc_closed_between`, `terminalScc_closed` | Condensation convexity and closure of terminal SCCs under all transitions. |
| Theorem 4 (`th.termloop`, lines 267–277) | `dense_loopCompleting_omegaPow_of_mem_terminalScc`, `isNowhereDense_loopCompleting_omegaPow_of_not_mem_terminalScc` | `V_{(s; Z)}^ω` is dense when `Z ∈ SCC_A^t` and nowhere dense when `Z ∉ SCC_A^t`. |
| Lemma 5 (`l.open`, lines 294–299) | `mullerLang_powerset_terminalScc`, `isOpen_mullerLang_powerset_terminalScc` | For `Z ∈ SCC_A^t`, `L(A, 2^Z) = U_Z · X^ω` is open. |
| Lemma 6 (`l.meagre`, lines 300–303) | `isMeagre_mullerLang_of_disjoint_terminalScc` | If `T ∩ SCC_A^t = ∅`, then `L(A, T)` is meagre. |
| Definition 1 (`def.Baire`, lines 321–325) | `HasBaireProperty`, `hasBaireProperty_iff_baireMeasurableSet` | Baire property (`F Δ E` meagre for open `E`), equivalent to Mathlib's `BaireMeasurableSet`. |
| Theorem 7 (Sec. 2.3, lines 328–330) | `borel_hasBaireProperty` | Every Borel subset of `X^ω` has the Baire property. |
| Definition 2 (`def.ABaire`, lines 333–338) | `HasAutomaticBaireProperty` | Regular open `E` and regular meagre `F'` with `F Δ E ⊆ F'`. |
| Theorem 8 (`th.finkel`, lines 340–342) | `isMullerRegular_hasAutomaticBaireProperty` | Every regular `ω`-language fulfils the automatic Baire property. |
| Corollary 9 (`c.finkel`, lines 379–383) | `exists_automaticBaire_sigma2` | `E` is regular open and `F'` is a regular meagre `Σ₂`-set. |
| Sec. 2.3 remark (lines 384–388) | `eventuallyZero_no_pi2_automaticBaire` | Optimality of `Σ₂`: `{0, 1}^* · 0^ω` admits no `Π₂` meagre error set `F'`. |
| Theorem 10 (`th.maxloop`, lines 416–422) | `exists_buchi_of_maximal_loops`, `buchiLang_maxLoopBuchiOfLists` | Muller table with `T ∩ LOOP_A ⊆ SCC_A` converts to a deterministic Büchi automaton of size `≤ |S| + |S|² ≤ 2 |S|²`. |
| Lemma 11 (`l.SW`, lines 530–534) | `subsetProblem_mem_L`, `subsetProblem_mem_NL`, `loopProblem_mem_NL` | `Z ⊆ Z'` and `Z ∈ LOOP_A` are decidable in `Cslib.Complexity.NL`. |
| Sec. 4.1 (lines 536–593) | `baireMullerConstruction`, `baireMullerConstruction_polyTime`, `baireMullerConstruction_spec` | Polynomial-time construction of Muller automata `(A₁, T₁)` and `(A₂, T₂)` with `L(A, T) Δ L(A₁, T₁) ⊆ L(A₂, T₂)ᶜ`. |
| Sec. 4.2 (lines 595–616) | `baireBuchiConstruction`, `baireBuchiConstruction_polyTime`, `baireBuchiConstruction_spec`, `IsWeakBuchi` | Polynomial-time construction of weak Büchi `(B₁, T₁)` and quadratic-size Büchi `(B₂, T₂)` (`|S₂| = |S| + |S|² ≤ 2 |S|²`). |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2501.15192`), two minor edge-case omissions in informal prose definitions were observed and resolved so that all downstream results hold uniformly:

1. **Path containment inside `Z` in the characterization of `LOOP_A` (`main.tex`, Section 2.1, lines 162–167, `arXiv:2501.15192`)**:
   The informal description states that `Z ∈ LOOP_A` if `Z` is reachable from `s₀` and every pair `s, s' ∈ Z` is connected by a nonempty word `w ∈ X^+` with `δ(s, w) = s'`, without explicitly requiring intermediate states along `w` to remain in `Z`. Without that condition, non-contiguous subsets of a larger cycle satisfy the condition while never occurring as `Inf(A; ξ)` for any infinite run `ξ`. This is witnessed by `Papers.arxiv_2501_15192.loop_characterization_requires_staying_in_Z` (a 3-state cycle `0 → 1 → 2 → 0` with `Z = {0, 2}`). Adding the natural induced-subgraph requirement `∀ w' <+: w, δ(s, w') ∈ Z` yields the exact equivalences `Papers.arxiv_2501_15192.mem_loopSet_iff` and `Papers.arxiv_2501_15192.mem_loopSet_iff_induced`, which support all subsequent results including Lemma 2 and Lemma 11.

2. **Nonempty proper prefixes in `V_{(s; Z)}` for singleton loops (`main.tex`, Section 2.1, lines 199–203, `arXiv:2501.15192`)**:
   Condition (2) defining the `(s; Z)`-loop-completing words `V_{(s; Z)}` requires that no proper prefix `v'' ⊂ v` satisfies `{δ(s, v') : v' ⊑ v''} = Z`. When `|Z| = 1` (i.e. `Z = {s}`), the empty prefix `v'' = []` is a proper prefix of every nonempty word `v` and already satisfies `{δ(s, v') : v' ⊑ []} = {s} = Z`, which forces `V_{(s; {s})} = ∅` and breaks Lemma 2 and Theorem 4.1 on singleton loops. This is witnessed by `Papers.arxiv_2501_15192.loopCompleting_empty_prefix_singleton_counterexample` on a 1-state automaton over `Fin 2`. Restricting condition (2) to nonempty proper prefixes `v'' ≠ []` preserves prefix-freeness (`isPrefixFree_loopCompleting`), regularity (`isRegular_loopCompleting`), Lemma 2 (`mullerLang_eq_iSup_decomp`), and Theorem 4 (`dense_loopCompleting_omegaPow_of_mem_terminalScc`, `isNowhereDense_loopCompleting_omegaPow_of_not_mem_terminalScc`) uniformly across all loops including `|Z| = 1`.
