# Failure Divergence Refinement for Event-B (`arXiv:2505.19069`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Failure divergence refinement for Event-B*
- **Author(s)**: Sebastian Stock, Michael Leuschel, Atif Mashkoor
- **Copyright**: Copyright © 2025 Sebastian Stock, Michael Leuschel, Atif Mashkoor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19069 (`arXiv:2505.19069v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the Event-B failure divergence refinement framework, trace-equivalence
theorems, coupled state-space checking characterization, and concrete machine examples from
Stock, Leuschel, and Mashkoor (*Failure divergence refinement for Event-B*, `arXiv:2505.19069`,
Sections 2–4 and Appendix A) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

An Event-B machine state space `(S, E, δ, I)` is represented directly on top of `Cslib.LTS S E`
equipped with an initial state set `init : Set S`, reusing `Cslib.LTS.MTr`, `Cslib.LTS.traces`,
`Cslib.LTS.outgoingLabels`, `Cslib.LTS.Deterministic`, `Cslib.ωSequence`, and
`Cslib.LTS.OmegaExecution`. All mathematical definitions (Definitions 1–13), Propositions 1 and 2,
the coupled state-space exploration criterion behind Algorithm 1, and the paper's vending-machine,
CSP internal-choice, and nondeterminism examples are formalized without `sorry`. The empirical
ProB runtime evaluation and third-party industrial case studies (Section 5, Tables 1–2) are
outside the scope of this formalization.

## Module Structure

- `Papers/arxiv_2505_19069/Defs.lean`: Event-B machines (`Machine`), event refinement mappings
  (`EventMapping`), concealment/renaming on finite and infinite traces, enabled/refused events,
  stable states, failure traces, abstract refusals (`absRefusal`), divergence (`Machine.divergence`
  and `Machine.divergence_star_eq_univ`), trace/failure/divergence refinement (`TraceRefines`,
  `FailureRefines`, `TraceDivergenceRefines`, `FailureDivergenceRefines`), and event determinism
  (`EventDeterministic`).
- `Papers/arxiv_2505_19069/Refinement.lean`: Proofs of Proposition 1
  (`convergence_induces_stable_states`), trace refinement from failure divergence refinement
  (`FailureDivergenceRefines.traceRefines`), finite-state König's lemma for infinite traces
  (`mem_infTraces_of_forall_take_mem_traces`), Proposition 2
  (`failureDivergenceRefines_preserves_traces` and
  `failureDivergenceRefines_implies_trace_equivalence`), soundness/completeness of the coupled
  state-space exploration criterion (`coupledFDCheck_sound`, `coupledFDCheck_complete`,
  `coupledFDCheck_iff_failureDivergenceRefines`), and the executable counterexample-producing DFS
  for Algorithm 1 (`isDivergentBool`, `alg1PairOK`, `alg1DFS`,
  `alg1DFS_eq_none_iff_coupledFDCheck`, `alg1DFS_sound`, `alg1DFS_counterexample_spec`).
- `Papers/arxiv_2505_19069/Examples.lean`: Concrete vending machine refinement (`vendingAbstract`,
  `vendingConcrete`, `vendingMapping`, `vending_trace_equivalence`, `vending_nonvacuity_witness`,
  `vendingConcrete_alg1DFS_eq_none`), the `lst:vending2` literal-guard counterexample
  (`vendingConcreteLiteral_not_failureRefines`, `vendingConcreteLiteral_alg1DFS_counterexample`),
  the nondeterminism vs. event-determinism example (`nondetAbstract`, `nondetConcrete`,
  `detAbstract`, `nondet_trace_not_preserved`, `nondet_not_coupledFDCheck`), and the CSP
  internal-choice example (`cspInternalChoice_example`).
- `Papers/arxiv_2505_19069/Sharpness.lean`: Sharpness witnesses for the standing hypotheses in
  Propositions 1 and 2 (`sharpness_divergence_free` for `divergence_C = ∅`,
  `sharpness_finite_concrete` for `Finite S_C`, `sharpness_concrete_init_nonempty` for
  `C.init.Nonempty`, and `sharpness_finite_abstract_infTraces` for `Finite S_A`).

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2505_19069.*`) | Notes |
| :--- | :--- | :--- |
| Def. 1 `def:machine` (L258–266) | `Machine` | Extends `Cslib.LTS S E` with `init : Set S` |
| Def. 2 `def:ref` (L293–305) | `EventMapping`, `EventMapping.newEvents`, `EventMapping.psi`, `EventMapping.psi_surjective` | Encodes `𝒩_C` and surjective `ψ_{C,A} : E_C \ 𝒩_C ↠ E_A` |
| Def. 3 `eq:trace` (L322–334) | `Machine.traces` | Uses `Cslib.LTS.traces` / `Cslib.LTS.MTr` |
| Def. 4 `def:renaming` (L358–370) | `EventMapping.concealRename`, `EventMapping.concealRenameSet` | Exact recursive clauses verified in `concealRename_{nil,cons_new,cons_visible}` |
| Def. 5 `def:trace_ref` (L373–376) | `TraceRefines` | `τ_{C,A}(traces(C)) ⊆ traces(A)` |
| Def. 6 `eq:definition_enabled` (L401–406) | `Machine.enabled`, `Machine.refusal` | Directly uses `Cslib.LTS.outgoingLabels` |
| Def. 7 `eq:definition_stable` (L412–420) | `Machine.stable` | No outgoing transition in `𝒩_C`; `stable ∅ = univ` |
| Def. 8 `eq:definition_failure` (L423–425) | `Machine.failures` | Pairs `(σ, refusal(s))` over runs ending in `s ∈ stable` |
| Def. 9 `def:absRefusals` (L439–443) | `EventMapping.absRefusal` | Invariant under removing `𝒩_C` (`absRefusal_diff_newEvents`) |
| Def. 10 `def:failure_trace_ref` (L446–448) | `FailureRefines` | Maps every `(σ, X) ∈ failure(C)` to `(τ(σ), AbsRefusal(X)) ∈ failure(A)` |
| Def. 11 `eq:definition_convergent` (L466–476) | `Machine.divergence`, `TraceDivergenceRefines`, `FailureDivergenceRefines` | Nonempty `𝒩_C`-cycles (see Formalization Notes) |
| Prop. 1 `def:prop:convergence_induces_stable_states` (L479–490) | `convergence_induces_stable_states`, `exists_stable_of_divergence_empty` | Proved assuming only `Finite S_C` (generalizes `Finite S_A`) |
| Def. 12 `def:evdet` (L628–631) | `Machine.EventDeterministic`, `Machine.eventDeterministic_of_deterministic` | Unique refusal per abstract trace; implied by `Cslib.LTS.Deterministic` |
| Def. 13 `def:infi_traces` (L641–647) | `Machine.infTraces` | Built on `Cslib.ωSequence` and `Cslib.LTS.OmegaExecution` |
| Prop. 2 `def:prop:mainProp` (L651–657) | `failureDivergenceRefines_preserves_traces`, `failureDivergenceRefines_implies_trace_equivalence` | Assumes `C.init.Nonempty` (see Formalization Notes); forward inclusions generalize to `Finite S_C` |
| Alg. 1 `alg:algB` (L697–754) | `CoupledStep`, `CoupledReachable`, `CoupledFDCheck`, `coupledFDCheck_sound`, `coupledFDCheck_complete`, `coupledFDCheck_iff_failureDivergenceRefines`, `coupledReachable_finite`, `alg1DFS`, `alg1DFS_eq_none_iff_coupledFDCheck`, `alg1DFS_sound`, `alg1DFS_counterexample_spec` | Executable DFS and relational criterion; soundness, completeness (deterministic `A`), counterexample traces, and finite-state termination |
| Examples (`lst:vending`, `lst:vending2`, L162–251, 336–463) | `vendingAbstract`, `vendingConcrete`, `vendingMapping`, `vending_trace_equivalence`, `vending_nonvacuity_witness`, `vendingConcrete_alg1DFS_eq_none`, `vendingConcreteLiteral_not_failureRefines`, `vendingConcreteLiteral_alg1DFS_counterexample` | Exact 10 and 29 states matching Table 1 |
| Examples (`lst:nondet`, `lst:concrete`, `lst:evdet`, L503–623) | `nondetAbstract`, `nondetConcrete`, `detAbstract`, `nondet_failureDivergenceRefines`, `nondetAbstract_not_eventDeterministic`, `nondet_trace_not_preserved`, `nondet_not_coupledFDCheck`, `detAbstract_eventDeterministic`, `cspInternalChoice_example` | Nondeterminism and CSP internal-choice counterexamples |

## Formalization Notes

- **Vending machine listing `lst:vending2` (`main.tex:214`, `arXiv:2505.19069`)**: In the printed
  Event-B listing `lst:vending2` (`main.tex:211-217`), the event `insert_coin` includes the
  guard `selectedDrink = none`. Under that literal guard, after executing `insert_coin` followed
  by `select_drink`, the stable concrete state `(soda = 2, water = 1, coin = 1, selected = soda)`
  refuses `insert_coin`, yielding `AbsRefusal(X) = {insert_coin, restock}` rather than
  `{restock}` (whereas the abstract machine `lst:vending` enables `insert_coin` after
  `insert_coin`). The public theorems `Papers.arxiv_2505_19069.vendingConcreteLiteral_not_failureRefines`
  and `Papers.arxiv_2505_19069.vendingConcreteLiteral_alg1DFS_counterexample` verify under standard
  Lean axioms that the literal listing does not satisfy `FailureRefines` against `lst:vending`
  and produces a counterexample trace pair under `alg1DFS`. Removing `selectedDrink = none` from
  the guard of `insert_coin` yields `vendingConcrete`, which has the exact 29 reachable states
  reported for `vend_conc` in Table 1 (`main.tex:791`, with 45 LTS transitions; ProB's 47
  transitions in Table 1 include initialization/setup steps), matches the failure-trace
  calculations in the example at `main.tex:450-463`, and satisfies full failure divergence
  refinement and finite/infinite trace equivalence (`vendingConcrete_failureDivergenceRefines`,
  `vending_trace_equivalence`, `vendingConcrete_alg1DFS_eq_none`).
- **Divergence definition (`eq:definition_convergent`, `main.tex:471`, `arXiv:2505.19069`)**:
  The displayed formula writes `σ ∈ 𝒩_C*` for a skip-event loop `s ⇒^σ s`, whereas the prose
  immediately following clarifies that a divergent state admits a cycle of `skip`-refining events;
  allowing the empty sequence `σ = []` makes every state trivially divergent, as verified in
  `Machine.divergence_star_eq_univ`. We formalize `divergence` using nonempty sequences (`σ ≠ []`).
- **Abstract refusal remark (`def:absRefusals`, `main.tex:442`, `arXiv:2505.19069`)**: The prose
  remark notes `X ∩ 𝒩_C = ∅` for a stable state's refusal set `X`, whereas under Definition 6 and
  Definition 7 stability implies `enabled(s) ∩ 𝒩_C = ∅`, i.e., `𝒩_C ⊆ refusal(s)`. As shown in
  `EventMapping.absRefusal_diff_newEvents`, `AbsRefusal(X)` is identical whether `𝒩_C` is kept in
  or removed from `X` because `ψ_{C,A}` has domain `E_C \ 𝒩_C`.
- **Proposition 2 initial-state nonemptiness (`def:prop:mainProp`, `main.tex:651-657`,
  `arXiv:2505.19069`)**: In Event-B (`main.tex:340, 693, 843`), `INITIALISATION` implicitly
  establishes a nonempty initial state set (`|I_C| = 1` in Section 4/5). In our general `Machine`
  carrier where `init : Set S` may be empty, `FailureDivergenceRefines` holds vacuously whenever
  `C.init = ∅`, so `C.init.Nonempty` is required for `traces_subset_of_failureDivergenceRefines`,
  `infTraces_subset_of_failureDivergenceRefines`, `failureDivergenceRefines_preserves_traces`, and
  `failureDivergenceRefines_implies_trace_equivalence` (and proved sharp in
  `sharpness_concrete_init_nonempty`). Note also that the forward inclusions require only
  `Finite S_C`, generalizing the finite-`S_A` assumption in `main.tex:653`.
- **Algorithm 1 pseudocode (`alg:algB`, `main.tex:697-754`, `arXiv:2505.19069`)**: The printed
  pseudocode contains minor transcription slips (`trans_a` for `trans_c` at `main.tex:710`,
  collecting enabled events before `AbsRefusals` at `main.tex:744-746`, returning
  `s_c ∈ divergence_C` rather than `s_c ∉ divergence_C` at `main.tex:748`, and vacuously passing
  an empty `res` set at `main.tex:727-728` when no abstract transition matches `ψ_{C,A}(e_c)`).
  In `Refinement.lean` we formalize both the relational exploration criterion (`CoupledFDCheck`)
  and the computable counterexample-producing DFS (`alg1DFS`), proving exact equivalence
  (`alg1DFS_eq_none_iff_coupledFDCheck`), soundness (`coupledFDCheck_sound`, `alg1DFS_sound`),
  counterexample trace correctness (`alg1DFS_counterexample_spec`), and finite-state termination
  (`coupledReachable_finite`). Completeness (`coupledFDCheck_complete`) assumes `A` is a
  deterministic LTS (`A.toLTS.Deterministic`, sharp by `nondet_not_coupledFDCheck`) with singleton
  initial sets `C.init = {c₀}` and `A.init = {a₀}`. Because Algorithm 1 explores only pairs
  reachable from `(c₀, a₀)` while `FailureDivergenceRefines` requires `C.divergence r.newEvents = ∅`
  over all `s : S_C`, `coupledFDCheck_iff_failureDivergenceRefines` additionally assumes
  `∀ s : S_C, C.CanReachInit s` (while `coupledFDCheck_sound` and `alg1DFS_sound` directly yield
  the sharp reachable non-divergence conclusion `∀ s, C.CanReachInit s → s ∉ C.divergence r.newEvents`).
