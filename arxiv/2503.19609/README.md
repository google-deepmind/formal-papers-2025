# Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation Proofs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, intermediate languages, nanopass
transformations, determinacy invariants, forward simulations, and theorems from
*Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation Proofs*
(`arXiv:2503.19609`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation Proofs*
- **Author(s)**: Jérémy Thibault, Joseph Lenormand, Catalin Hritcu
- **Copyright**: Copyright © 2025 J. Thibault, J. Lenormand, and C. Hrițcu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2503.19609 (`arXiv:2503.19609v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The formalization models every intermediate language (Levels 1–4) and the stateful
compartmentalized imperative source language `CS` (Level 5) as labelled transition systems
using `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`), with silent internal steps
modeled via `Cslib.HasTau`, `Cslib.LTS.saturate`, `Cslib.LTS.SMTr`, and
`Cslib.LTS.mapLabel` (`Cslib.Foundations.Semantics.LTS.{HasTau,MapHom}`). Every pass
`(b)–(e)` is verified using `Cslib.LTS.IsSimulation` and `Cslib.LTS.IsSimulation.traces_subset`
(`Cslib.Foundations.Semantics.LTS.{Simulation,TraceEq}`).

### Module Structure

- `Papers/arxiv_2503_19609/SecureCompilation.lean` — Abstract `CompilationChain`, Definitions 1
  (`SatisfiesRSP`) and 2 (`SatisfiesRFrSP`), `SatisfiesRFrSP.toRSP`, and the Figure 1 proof
  technique (`satisfiesRFrSP_of_proof_technique`).
- `Papers/arxiv_2503_19609/EventsAndTrees.lean` — Cross-compartment events (`Event`, `Trace`),
  compartment-local observable projections (`LocalEvent`, `projectEvent`, `projectTrace`),
  abstract stacks (`CallStack`, `LocalStack`, `wfStackTrace`), well-formed trace sets
  (`WfTrace`, `WfTraceSet`), call-return trees (`Tree`, `Branches`), determinacy invariants
  (`uniqueCurrentTree`, `DeterministicTree`, `AlternatingTree`, `AllEdgesTree`), and tree
  construction (`addTraceToTree`, `treeOfTraceList`) with full preservation proofs.
- `Papers/arxiv_2503_19609/ForwardSimulation.lean` — `StepLabel` with `Cslib.HasTau`,
  `ProducesTrace`, `ProducesVisibleTrace`, `producesVisibleTrace_iff_exists_mTr_filter`,
  `correct_step_of_fwd_sim`, and `correct_step_of_weak_fwd_sim`.
- `Papers/arxiv_2503_19609/TreeLevels.lean` — Levels (1), (2), and (3) (`lts1`, `lts2`, `lts3`)
  and passes `(a)`, `(b)`, and `(c)` (`passA`, `passB`, `passC`), `UniqueLocsTree`, Lemma 1
  (`correct_init`), and Lemmas 2–4 for passes `(b)` and `(c)`.
- `Papers/arxiv_2503_19609/Flattened.lean` — Level (4) flattened rule lists (`Rule`, `Prog4`,
  `State4`, `lts4`), Pass `(d)` (`flattenTree`, `passD`), Listing 7 uniqueness predicates
  (`UniquenessIn`, `incomingCalls`, `incomingReturns`, `outgoingEvents`), the tree-to-flattened
  uniqueness theorem (`wfProg4_passD`), and Lemmas 2–4 for Pass `(d)`.
- `Papers/arxiv_2503_19609/SourceLang.lean` — Level (5) stateful compartmentalized source
  language `CS` (`Expr`, `Stmt`, `Cont`, `CSFrame`, `CSState`, `SourceProg`,
  `PartialSourceProg`, `linkSource`, `CSStep`, `lts5`), Pass `(e)` code generation
  (`switchIncomingCalls`, `switchIncomingReturns`, `switchOutgoing`, `codegenComp`, `passE`),
  Listing 8 simulation invariants (`MatchConcreteStacks`, `MatchMem`, `MatchSync`,
  `MatchStates`), and Lemmas 2–4 for Pass `(e)`.
- `Papers/arxiv_2503_19609/BackTranslation.lean` — End-to-end pipeline `backTranslate`,
  context/program decomposition (`backTranslateCtx`, `backTranslateProg`,
  `backTranslate_eq_linkSource`), Theorem 1 (`correct_back_translation`),
  `multi_trace_back_translation`, and concrete intended-domain witnesses (`fig2_witness`,
  `threeComp_multiCaller_witness`, `treePassBChain_satisfiesRFrSP_and_RSP`).
- `Papers/arxiv_2503_19609.lean` — Root entry point re-exporting all submodules.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2503_19609` |
| :--- | :--- |
| Definition 1 (`def:rsp`, §2) | `CompilationChain.SatisfiesRSP` |
| Definition 2 (`def:rfrsp`, §3.1) | `CompilationChain.SatisfiesRFrSP` |
| Figure 1 (`fig:proof-technique`, §3.1) | `CompilationChain.satisfiesRFrSP_of_proof_technique`, `CompilationChain.SatisfiesRFrSP.toRSP`, `multi_trace_back_translation` |
| Theorem 1 (`thm:correct-bt`, §3.3) | `correct_back_translation`, `exists_concrete_run_backTranslate`, `backTranslate_eq_linkSource` |
| Lemma 1 (`lemma:correct-init`, §3.3) | `correct_init`, `wfProg1_passA` |
| Lemma 2 (`lemma:correct-step`, §3.3) | `correct_step_of_fwd_sim`, `correct_step_of_weak_fwd_sim`, `correct_step_b`, `correct_step_c`, `correct_step_d`, `correct_step_e` |
| Lemma 3 (`lemma:fwd-sim-ini`, §5.1) | `fwd_sim_init_b`, `fwd_sim_init_c`, `fwd_sim_init_d`, `fwd_sim_init_e` |
| Lemma 4 (`lemma:fwd-sim`, §5.1) | `fwd_sim_b`, `fwd_sim_c`, `fwd_sim_d`, `fwd_sim_e` |
| Listing 2 (`lst:tree-type`, §4.1) | `Tree`, `Branches` |
| Listing 3 (`lst:unique-current-tree`, §4.1) | `uniqueCurrentTree`, `uniqueCurrentBranches` |
| Listing 4 (`lst:deterministic-tree`, §4.1) | `DeterministicTree`, `DeterministicBranches`, `NotInBranches` |
| Figure 4 (`fig:basis-step`, §4.1) | `Step1`, `lts1` |
| Stack rules (`S-Step-Stack-Call/Return`, §4.1) | `Step3`, `lts3` |
| Listing 5 (`lst:initialization-functions`, §4.1) | `addTraceToTree`, `addTraceToBranch`, `treeOfTraceList` |
| Listing 6 (`lst:wf-stack-trace`, §5.2) | `wfStackTrace`, `wfTraceAux` |
| Listing 7 (`lst:uniqueness-flat`, §5.2) | `UniquenessIn`, `incomingCalls`, `incomingReturns`, `outgoingEvents`, `WfProg4`, `wfProg4_passD` |
| Listing 8 (`lst:invariant`, §5.2) | `MatchConcreteStacks`, `MatchMem`, `MatchSync`, `MatchStates` |
| Figure 2 (`fig:ex-tree`, §3.2) | `fig2Trace1`, `fig2Trace2`, `fig2Trace3`, `fig2_witness` |

## Design Notes

- **Compartment-local observable projections & multi-procedure generality**: Following
  Section 5 and Listing 6 of `arXiv:2503.19609`, events carry procedure identifiers
  `ProcId` (`Event.call curComp proc arg nextComp`). Each compartment's call-return tree
  branches on its compartment-local observable projection (`LocalEvent`: `outCall`, `inCall`,
  `outRet`, `inRet`), and Pass `(c)` annotates nodes with compartment-local stack snapshots
  (`LocalStack`) while Level (3) and Level (4) semantics enforce the global cross-compartment
  call stack (`CallStack`). This handles arbitrary numbers of compartments, multiple procedures
  per compartment, and distinct callers invoking the same context procedure with identical
  arguments at different global call-stack depths (witnessed by `threeComp_multiCaller_witness`).
- **Concrete trace-free source semantics**: Level (5) (`CS`) executes purely on compartment
  code, private memory slots (`slotLoc = 0`, `slotIsCall = 1`, `slotRes = 2`), continuations,
  and a concrete call stack without any trace oracle in the state. The composed pipeline
  `backTranslate` factors explicitly as `linkSource mainComp defaultProc P'_m C_S`
  (`backTranslate_eq_linkSource`), where the partial context `C_S` is shared across all traces
  `m ∈ S`.
