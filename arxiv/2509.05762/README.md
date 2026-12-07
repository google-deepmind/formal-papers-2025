# Scalable Learning of One-Counter Automata via State-Merging Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the definitions, passive- and active-learning algorithms, correctness proofs, and worked examples from *Scalable Learning of One-Counter Automata via State-Merging Algorithms* (`arXiv:2509.05762v1`).

## Source & Attribution

- **Title**: *Scalable Learning of One-Counter Automata via State-Merging Algorithms*
- **Author(s)**: Shibashis Guha, Anirban Majumdar, Prince Mathew, A. V. Sreejith
- **Copyright**: Copyright © 2025 Shibashis Guha, Anirban Majumdar, Prince Mathew, A. V. Sreejith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05762 (`arXiv:2509.05762v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2509_05762` under `Papers/arxiv_2509_05762/` and are exported through [Papers/arxiv_2509_05762.lean](Papers/arxiv_2509_05762/). The formalization proves every mathematical definition, algorithm, lemma, claim, theorem, and worked example in Sections 2–4 of `arXiv:2509.05762v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 of the paper reports empirical benchmark evaluations (plots and runtime statistics) and contains no formal theorems.

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2509_05762/Defs.lean) | Counter sign (`counterSign`), counter operations (`ZeroCounterOp`, `CounterOp`), length-lexicographic order (`llex`, `pairLlex`), prefix closure (`prefixes`), labeled sample sets (`SampleSet`), `DROCA` (Definition 1), and `VOCA` (Definition 2) with counter-invariance (`VOCA.ce?_eq_visiblyCounter`). |
| [PartialDFA.lean](Papers/arxiv_2509_05762/PartialDFA.lean) | Partial deterministic finite automata (`PartialDFA`), `Cslib` `Acceptor` instance, `Mathlib.Computability.DFA` bridges (`toDFA`, `ofDFA`), homomorphisms, deterministic congruences (`Congruence`), quotients, and the third isomorphism theorem for iterated state merges (`quotientMergeEquiv`). |
| [RPNI.lean](Papers/arxiv_2509_05762/RPNI.lean) | Prefix tree acceptor (`pta`), length-lexicographically ordered state-pair schedule (`rpniPairList`), Algorithm 1 (`rpni`), quotient homomorphism (`rpniHom_isQuotientHom`), and termination and sample consistency (`rpni_consistent`). |
| [OPNI.lean](Papers/arxiv_2509_05762/OPNI.lean) | Counter-action tuples (`ActionTuple`), similarity (`ActionTuple.Similar`), encryption (`enc`, `encWord`), enriched sample construction (`enrichedSample`), Algorithm 2 (`opniDFA`, `constructOCA`, `opni`), Lemma 1 (`lemma_properties`), Lemma 2 (`lemma_key_zero`, `lemma_key_pos`), well-definedness of `ConstructOCA` (`opniDFA_action_unique`), Claim 1 (`claim_ce`), Lemma 3 (`lemma_construct_droca`), Theorem 1 (`theorem_opni_correct`), and the VOCA passive-learning specialization (`opniVoca`, `theorem_opniVoca_correct`). |
| [ActiveLearning.lean](Papers/arxiv_2509_05762/ActiveLearning.lean) | Observation tables (`ObservationTable`), `d`-closedness and `d`-consistency (`ObservationTable.IsDClosed`, `ObservationTable.IsDConsistent`), target-DROCA tables (`DROCA.obsTable`), bounded-row cardinality bound (`distinctBoundedRows_card_le`), Procedure 3 (`OCA-L*`) inner-loop termination (`ocaLStar_innerLoop_terminates`), OPNI hypothesis consistency (`ocaLStar_hypothesis_consistent`), counterexample novelty (`ocaLStar_counterexample_not_mem`), partial correctness (`ocaLStar_sound`), and VOCA observation tables (`VocaObservationTable`). |
| [Examples.lean](Papers/arxiv_2509_05762/Examples.lean) | Formalized worked examples (Example 1, Example 2, Figures 1–4), joint non-vacuity witnesses (`theorem_opni_correct_witness`, `ocaLStar_exDroca_witness`, `theorem_opniVoca_correct_witness`), and compiling witnesses for the formalization notes below (`exDrocaTable_three_rows_not_is1Closed`, `exVoca_not_accepts_nil_and_a`). |

### Upstream Library Reuse

- `Mathlib.Data.List.Shortlex`: `List.Shortlex`, `List.shortlex_def`, and `List.Shortlex.wf` directly define the length-lexicographic order `llex` (`<_llex`) and its well-foundedness.
- `Mathlib.Computability.DFA`: `DFA`, `DFA.eval`, and `DFA.accepts` are bridged explicitly to `PartialDFA` via `PartialDFA.toDFA` / `PartialDFA.ofDFA` (`PartialDFA.accepts_toDFA`, `PartialDFA.language_ofDFA`).
- `Cslib.Computability.Automata.Acceptors.Acceptor`: `Acceptor` instances are provided for `DROCA`, `VOCA`, and `PartialDFA`.

## Correspondence with `arXiv:2509.05762v1`

| Paper item (`arXiv:2509.05762v1`) | Lean declaration(s) in `Papers.arxiv_2509_05762` |
| :--- | :--- |
| Definition 1: DROCA (Section 2) | `DROCA`, `DROCA.stepConfig`, `DROCA.run`, `DROCA.ce`, `DROCA.Accepts`, `DROCA.ConsistentWith` |
| Definition 2: VOCA (Section 2) | `VisiblyKind`, `visiblyCounter`, `VOCA`, `VOCA.run?`, `VOCA.ce?`, `VOCA.Accepts`, `VOCA.ce?_eq_visiblyCounter` |
| Length-lexicographic order `<_llex` (Section 2) | `llex`, `pairLlex`, `llex_iff_factor`, `llex_wf`, `pairLlex_wf` |
| Algorithm 1: RPNI (Section 2.1) | `pta`, `rpniPairList`, `rpniMergeStep`, `rpni`, `rpni_consistent` |
| Counter actions, similarity `~`, encryption `Enc` (Section 3) | `ActionTuple`, `ActionTuple.Similar`, `act`, `SignedLetter`, `EnrichedLetter`, `enc`, `encWord`, `enrichedSample` |
| Example 1 (Section 3) | `opniExampleSample`, `opniExampleCe`, `example1_act_a`, `example1_enc_ab` |
| Algorithm 2: OPNI (Section 3) | `opniDFA`, `constructOCA`, `opni` |
| Lemma 1 (Section 3) | `lemma_properties` |
| Lemma 2 (Section 3) | `lemma_key_zero`, `lemma_key_pos` |
| `ConstructOCA` well-definedness (Section 3) | `opniDFA_action_unique`, `constructOCA_delta0_of_step`, `constructOCA_delta1_of_step` |
| Claim 1 (Section 3) | `claim_ce` |
| Lemma 3 (Section 3) | `lemma_construct_droca` |
| Example 2 & Figures 1–2 (Section 3) | `example2_similarity`, `opniExampleOutputDroca`, `opniExampleOutputDroca_consistent`, `theorem_opni_correct_witness` |
| Theorem 1 (Section 3) | `theorem_opni_correct` |
| VOCA passive learning specialization (Sections 3–4) | `vocaEncodedSample`, `opniVoca`, `theorem_opniVoca_correct`, `theorem_opniVoca_correct_witness` |
| `d`-closed & `d`-consistent observation table (Section 4; Definition 5 in Mathew et al.) | `ObservationTable`, `ObservationTable.row`, `ObservationTable.IsDClosed`, `ObservationTable.IsDConsistent`, `VocaObservationTable` |
| Figure 3 (Section 4: DROCA & observation table) | `exDroca`, `exDroca_accepts_iff`, `exDrocaTable`, `exDrocaTable_is1Closed_and_is1Consistent`, `ocaLStar_exDroca_witness` |
| Figure 4 (Section 4: VOCA & observation table) | `exVoca`, `exVoca_accepts_iff`, `exVocaTable`, `exVocaTable_is1Closed_and_is1Consistent` |
| Procedure 3: `OCA-L*` (Section 4) | `distinctBoundedRows_card_le`, `ocaLStar_innerLoop_terminates`, `ocaLStar_hypothesis_consistent`, `ocaLStar_counterexample_not_mem`, `ocaLStarRound`, `ocaLStarRun`, `ocaLStar_sound` |

## Formalization Notes

All main definitions, lemmas, claim, and theorems in Sections 2–4 of `arXiv:2509.05762v1` formalize faithfully as stated. Two minor discrepancies were observed in the captions of the illustrative Figures 3 and 4 in Section 4:

1. **Figure 4 (VOCA example, Section 4 of `arXiv:2509.05762v1`)**: The caption states that the drawn VOCA recognizes `{a^n b^m | m ≤ n}`. However, in the diagram, the initial state `q_0` is non-accepting and only `q_1` is accepting (matching `Memb(ε) = Memb(a) = 0` in the companion observation table). Consequently, the drawn VOCA rejects `ε` and `a` and recognizes `{a^n b^m | 1 ≤ m ≤ n}`. This is formally witnessed by `Papers.arxiv_2509_05762.exVoca_not_accepts_nil_and_a` and `Papers.arxiv_2509_05762.exVoca_accepts_iff`.
2. **Figure 3 (DROCA observation table, Section 4 of `arXiv:2509.05762v1`)**: The caption lists `R = {ε, a, b}`, whereas the rendered table body includes the fourth row `ab`, giving `R = {ε, a, b, ab}`. With only the three rows `{ε, a, b}`, the observation table for `exDroca` is not `1`-closed (the extension `ba` has counter value `0 ≤ 1` and its row matches none of `ε`, `a`, or `b`), as formally witnessed by `Papers.arxiv_2509_05762.exDrocaTable_three_rows_not_is1Closed`. Including the rendered fourth row `ab` yields a `1`-closed and `1`-consistent table (`Papers.arxiv_2509_05762.exDrocaTable_is1Closed_and_is1Consistent`).
