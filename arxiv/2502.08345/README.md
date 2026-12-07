# Formalization of *The Queue Automaton Revisited* (`arXiv:2502.08345`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jos C. M. Baeten and Bas Luttik, *The Queue Automaton Revisited* (`arXiv:2502.08345`).

All 13 definitions, 6 examples, 2 lemmas, 5 theorems, 2 corollaries, Figure `infbranch`, and the converse remark of Theorem 5 from the compiled source (`main.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero megatheorem axioms. One discrepancy in the literal Example 6 specification (`main.tex:941-945`) is proved via a compiling counterexample theorem and documented in `## Formalization Notes`; Theorem 5 itself is nevertheless proved verbatim using the literal Example 6 queue specification `Q^{io}`.

## Source & Attribution

- **Title**: *The Queue Automaton Revisited*
- **Author(s)**: Jos C. M. Baeten, Bas Luttik
- **Copyright**: Copyright © 2025 Jos C. M. Baeten, Bas Luttik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08345 (`arXiv:2502.08345v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Example 6 (`main.tex:941-945`, `arXiv:2502.08345`)**: The finite recursive specification given in Example 6 is
  $$Q^{io} \mathrel{\dot{=}} \mathbf{1} + o!\varepsilon.Q^{io} + \sum_{d \in \mathcal{D}} i?d.\tau_{\mathcal{C}}\bigl(\partial_{\ell}(Q^{i\ell} \parallel (\mathbf{1} + o!d.Q^{\ell o}))\bigr),$$
  with 6 variables $Q^{io}, Q^{i\ell}, Q^{\ell o}, Q^{o\ell}, Q^{\ell i}, Q^{oi}$ and data set $\mathcal{D} \cup \{\varepsilon\}$. Because the sub-process $Q^{\ell o}$ retains the $o!\varepsilon.Q^{\ell o}$ summand on the external output port $o$, it can fire $o!\varepsilon$ even while the upstream component $Q^{i\ell}$ still holds unread data. Specifically, for every finite non-empty data set $\mathcal{D}$ and $d_0 \in \mathcal{D}$, the trace $[i?d_0, i?d_0, o!d_0, o!\varepsilon]$ is accepted by `queueBCPSpec` from $Q^{io}$, whereas neither Example 3 FIFO queue automaton (`fifoQueueAlwaysTerm` nor `fifoQueueEmptyTerm`) accepts this trace (after $[i?d_0, i?d_0, o!d_0]$ the queue holds $[d_0] \neq \varepsilon$). This is formally verified under standard Lean axioms by `Papers.arxiv_2502_08345.example6_queueSpec_not_branchingBisim_example3` (with ground witness `Papers.arxiv_2502_08345.nonvacuity_example6_bool`).
  - **Impact on Theorem 5 (`main.tex:949-965`)**: Theorem 5 (`Papers.arxiv_2502_08345.executable_regular_comm_queue`) still holds verbatim using the **literal** Example 6 specification $Q^{io}$. In our formalization of Theorem 5, the regular control process $q$ caches the queue head and uses an explicit sentinel symbol $\$ \in \mathcal{D} \cup \{\$\}$ for empty-queue detection instead of synchronizing on $o?\varepsilon$. Since $q$ never offers $o?\varepsilon$, the encapsulation operator $\partial_o$ blocks all spurious $o!\varepsilon$ transitions of $Q^{io}$, while $Q^{io}$ faithfully realizes FIFO enqueue (`i?d`) and dequeue (`o!d`) for all $d \in \mathcal{D} \cup \{\$\}$.
- **Theorem 4 (Part 1, `main.tex:924-926`)**: Rather than appealing to an external theorem from `[BBR10]`, `Papers.arxiv_2502_08345.bcp_isExecutable` proves executability of arbitrary finite `BCP_τ` specifications (including unguarded recursion) directly under standard Lean axioms by building a primitive-recursive Hilbert derivation verifier for Figure `fig:semantics-tspseq`, compiling it via Mathlib's `Turing.PartrecToTM2` into a 6-stack reactive automaton (`Effective.lean`), and simulating the reactive multi-stack automaton on a single queue automaton (`MultiStack.lean`) and reactive Turing machine (`RTMEquiv.lean`).

## Modules

Root export module: `Papers/arxiv_2502_08345.lean`. All declarations live in `namespace Papers.arxiv_2502_08345`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_08345/LTS.lean` | Definitions 1–4 (`ActTau`, `TermLTS`, `ProcessGraph`, strong/branching bisimulation, inertness, determinism), Theorem 1, process quotients, regularity, language invariance |
| `Papers/arxiv_2502_08345/QueueAutomaton.lean` | Definitions 5–8 (`QueueHead`, `QATransition`, `QueueAutomaton`, normal form), Lemma 1 (`exists_noAny_branchingBisim`), Lemma 2 (`exists_normalForm_branchingBisim`) |
| `Papers/arxiv_2502_08345/TwoQueue.lean` | Definition 9 (`TwoQueueAutomaton`) and Theorem 2 (`exists_oneQueue_branchingBisim`) |
| `Papers/arxiv_2502_08345/RTM.lean` | Definitions 10–11 (`ReactiveTuringMachine`, `IsExecutable`, `IsComputableLanguage`) and Theorem 3 (RTM → QA direction) |
| `Papers/arxiv_2502_08345/RTMEquiv.lean` | Theorem 3 (QA → RTM direction and full equivalence), Corollary 1, Definition 12 (`IOAction`, `PerformsComputation`, `ComputesFunction`) |
| `Papers/arxiv_2502_08345/Examples.lean` | Examples 1–5 (`ww`, `a^n b^n c^n`, FIFO queues, `f(w)=ww`, binary comparison) and Figure `infbranch` |
| `Papers/arxiv_2502_08345/MultiStack.lean` | Reactive multi-stack automata simulated up to branching bisimilarity by one-queue automata |
| `Papers/arxiv_2502_08345/Effective.lean` | Executability of primitive-recursively presented process graphs via Mathlib's `Turing.PartrecToTM2` |
| `Papers/arxiv_2502_08345/BCP.lean` | Definition 13 (`BCPAct`, `BCPExpr`, `BCPSpec`), Figure `fig:semantics-tspseq` (`BCPTerm`, `BCPStep`), Theorem 4 Part 1 (`bcp_isExecutable`), Corollary 2 |
| `Papers/arxiv_2502_08345/QueueSpec.lean` | Example 6 (`QueuePort`, `QueueVar`, `queueBCPSpec`) and counterexample `example6_queueSpec_not_branchingBisim_example3` |
| `Papers/arxiv_2502_08345/BCPTheorems.lean` | Theorem 5 (`executable_regular_comm_queue`), converse (`regular_comm_queue_isExecutable`), Theorem 4 Part 2 & full equivalence (`isExecutable_iff_bcp`), non-vacuity witnesses |

## Upstream Reuse

- **Cslib**: `Cslib.LTS` (extended by `TermLTS`), `Cslib.HasTau`, `Cslib.LTS.τSTr` (underlying `TermLTS.TauSteps`), `Cslib.LTS.Deterministic` (extended by `TermLTS.IsDeterministic`).
- **Mathlib**: `Language` (`Mathlib.Computability.Language`), `Turing.Tape` and `Turing.Dir` (`Mathlib.Computability.TuringMachine`), `Turing.ToPartrec.Code` and `Primrec` (`Mathlib.Computability.PartrecCode`), and `Turing.PartrecToTM2` (`Mathlib.Computability.TMToPartrec`).

## Paper-to-Lean Correspondence

| Source Item (`main.tex` line) | Lean Declaration(s) in `Papers.arxiv_2502_08345` |
| :--- | :--- |
| Definition 1 (`308`) | `ActTau`, `TermLTS`, `ProcessGraph`, `TermLTS.MultiStep`, `TermLTS.Reachable`, `ProcessGraph.language` |
| Definition 2 (`345`) | `TermLTS.IsStrongBisim`, `TermLTS.StrongBisim`, `ProcessGraph.StrongBisim` |
| Definition 3 (`363`) | `TermLTS.IsBranchingBisim`, `TermLTS.BranchingBisim`, `TermLTS.IsInert`, `ProcessGraph.BranchingBisim`, `ProcessGraph.Process`, `ProcessGraph.IsRegular` |
| Theorem 1 (`389`) | `TermLTS.strongBisim_equivalence`, `TermLTS.branchingBisim_equivalence` |
| Definition 4 (`403`) | `TermLTS.IsDeterministic`, `ProcessGraph.IsDeterministic` |
| Definition 5 (`414`) | `QueueHead`, `QATransition`, `QueueAutomaton` |
| Definition 6 (`437`) | `QueueAutomaton.stepQueue`, `QueueAutomaton.toProcessGraph` |
| Definition 7 (`457`) | `QueueAutomaton.language`, `QueueAutomaton.process` |
| Example 1 (`463`, Fig. `fig:ww`) | `wwQueueAutomaton`, `wwQueueAutomaton_language` |
| Example 2 (`492`, Fig. `fig:anbncn`) | `anbncnQueueAutomaton`, `anbncnQueueAutomaton_language` |
| Example 3 (`519`, Fig. `fig:queue`) | `fifoQueueAlwaysTerm`, `fifoQueueEmptyTerm`, `fifoQueueAlwaysTerm_isNormalForm`, `fifoQueueEmptyTerm_isNormalForm`, `fifoQueueEmptyTerm_tau_inert` |
| Lemma 1 (`564`) | `QueueAutomaton.HasNoAnyTransitions`, `QueueAutomaton.exists_noAny_branchingBisim` |
| Definition 8 (`579`) | `QueueAutomaton.IsSingletonEnqueue`, `QueueAutomaton.IsSeparateDequeue`, `QueueAutomaton.IsNormalForm` |
| Lemma 2 (`585`) | `QueueAutomaton.exists_normalForm_branchingBisim` |
| Definition 9 (`601`) | `TwoQueueTransition`, `TwoQueueAutomaton`, `TwoQueueAutomaton.toProcessGraph` |
| Theorem 2 (`623`) | `TwoQueueAutomaton.exists_oneQueue_branchingBisim` |
| Definition 10 (`654`) | `RTMTransition`, `ReactiveTuringMachine`, `ReactiveTuringMachine.toProcessGraph`, `ReactiveTuringMachine.language` |
| Definition 11 (`679`) | `IsExecutable`, `IsComputableLanguage`, `IsQueueAutomatonProcess`, `IsQueueAutomatonLanguage` |
| Theorem 3 (`694`) | `ReactiveTuringMachine.exists_queueAutomaton_branchingBisim`, `QueueAutomaton.exists_rtm_branchingBisim`, `isExecutable_iff_isQueueAutomatonProcess` |
| Corollary 1 (`726`) | `isComputableLanguage_iff_isQueueAutomatonLanguage`, `corollary1_executable_and_computable` |
| Definition 12 (`732`) | `IOAction`, `QueueAutomaton.PerformsComputation`, `QueueAutomaton.ComputesFunction` |
| Example 4 (`742`, Fig. `fig:fwww`) | `dupFuncQA`, `dupFuncQA_deterministic`, `dupFuncQA_computes` |
| Example 5 (`777`, Fig. `fig:comp`) | `CompSym`, `compareQA`, `compareQA_no_tau`, `compareQA_deterministic`, `compareQA_compares` |
| Figure `infbranch` (`836`) | `infBranchQA`, `infBranchQA_quotient_infinitely_branching` |
| Definition 13 (`852`, Fig. `fig:semantics-tspseq`) | `BCPAct`, `BCPExpr`, `BCPSpec`, `BCPTerm`, `BCPStep`, `BCPSpec.toProcessGraph` |
| Theorem 4 (`924`) | `bcp_isExecutable`, `executable_exists_bcp`, `isExecutable_iff_bcp` |
| Corollary 2 (`928`) | `bcp_par_encap_abstr_isExecutable` |
| Example 6 (`941`) | `QueuePort`, `QueueVar`, `queueEqOf`, `queueBCPSpec`, `example6_queueSpec_not_branchingBisim_example3` |
| Theorem 5 (`949`) & converse (`965`) | `executable_regular_comm_queue`, `regular_comm_queue_isExecutable` |
