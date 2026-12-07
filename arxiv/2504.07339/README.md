# Undecidability of the Emptiness Problem for Weak Models of Distributed Computing (`arXiv:2504.07339`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Principato, Esparza, and Czerner's paper *"Undecidability of the Emptiness Problem for Weak Models of Distributed Computing"* (`arXiv:2504.07339`), proving the undecidability of the emptiness problem for all six non-trivial distributed automaton equivalence classes (`DAf`, `DAF`, `dAf`, `dAF`, `Daf`, `DaF`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Undecidability of the Emptiness Problem for Weak Models of Distributed Computing*
- **Author(s)**: Flavio T. Principato, Javier Esparza, Philipp Czerner
- **Copyright**: \Copyright{Flavio T. Principato, Javier Esparza, and Philipp Czerner}
- **Source**: https://arxiv.org/abs/2504.07339 (`arXiv:2504.07339v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Initialization condition (`SF-init`) in Construction `cstr:snowball` and Lemma `lem:sf_nerror` (`main.tex:499`, `main.tex:578-583`, `arXiv:2504.07339`)**:
  In `cstr:snowball` (`main.tex:499`), the initialization transition `SF-init` permits a marked vertex `(\circ, n, d, s)` to become active `(n, d, s)` under the exclusive-or guard `(s = 1) \oplus (\mathcal{N}_v^C(\circ, *, *, 1) \ge 2)`. The accompanying prose (`main.tex:503-506`) explains that this check is intended to enforce that no two adjacent vertices start holding a snowball. Under the literal exclusive-or condition, however, a vertex with `s = 1` passes whenever it has at most one snowball-holding neighbour, which allows two adjacent snowball holders on a 3-cycle (`SFNCG`). Specifically, on the 3-vertex cycle `Papers.arxiv_2504_07339.sfCycle3Counterexample` with vertex labels `0 \mapsto (0, +1, 1)`, `1 \mapsto (1, -1, 1)`, and `2 \mapsto (2, +1, 0)`, every vertex satisfies `SF-init`, no `\bot` state ever arises along the synchronous run, and the run remains fixed in active states forever without accepting, even though the graph is an `SFNCG` rather than an `SFNLG`.
  - **Compiling disproof of the literal `SF-init` formulation**: `Papers.arxiv_2504_07339.snowballMachineRaw_counterexample_sf_nerror` (in `SnowballCore.lean`, proved strictly under standard Lean axioms) certifies that `sfCycle3Counterexample` is a finite connected `SFNCG` (not an `SFNLG`) whose synchronous run under the literal machine `snowballMachineRaw` (`sfMachine false`) never visits `\bot` and is not accepting.
  - **Sharp repair and downstream preservation**: `Papers.arxiv_2504_07339.snowballMachine` (`sfMachine true`) strengthens the `s = 1` branch of `SF-init` to require `\mathcal{N}_v^C(\circ, *, *, 1) = 0` (matching the intended alternating-snowball bipartition of `main.tex:503-506, 595-606`), while keeping the `s = 0` branch unchanged (`\mathcal{N}_v^C(\circ, *, *, 1) \ge 2`). Under `snowballMachine`, `lem_sf_nerror` (`Snowball.lean`) holds in full generality, `lem_sf_error` (`SnowballCore.lean`) and `lem_sf_existence` (`SnowballHarmonious.lean`) hold for both `snowballMachine` and `snowballMachineRaw`, and `thm_reduction` / `emptiness_undecidable` hold unconditionally for `Daf` and `DaF`.

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2504_07339` and are exported via `Papers/arxiv_2504_07339.lean`.

| Source item (`main.tex`) | Lean 4 declaration(s) | Module |
| :--- | :--- | :--- |
| Preliminaries: graphs, TMs, distributed machines & automata (`main.tex:166-235`) | `LabelledGraph`, `TuringMachine`, `DistributedMachine`, `Scheduler`, `stdScheduler`, `RestrictedAutomaton`, `DistributedAutomaton`, `AutomatonClass`, `EquivClass` | `Defs.lean` |
| Proposition `prop:sync` (`main.tex:243-246`) | `liberalToSync`, `syncToLiberal`, `liberalToSync_spec`, `syncToLiberal_spec`, `prop_sync` | `Sync.lean` |
| Theorem `thm:reduction` (`main.tex:257-261`) | `reduceTM`, `thm_reduction`, `encodeReduction`, `primrec_encodeReduction`, `encodeReduction_isValid`, `not_languageEmpty_encodeReduction_iff`, `emptiness_undecidable`, `not_computablePred_emptiness`, `not_computablePred_valid_and_empty` | `Reduction.lean` |
| Lemma `lem:intersection` (`main.tex:266-270`) | `prodStableMachine`, `prodHaltMachine`, `intersectAutomaton`, `lem_intersection`, `lem_intersection_full` | `Intersection.lean` |
| Tape families `NLG`, `NCG`, `NQLG`, `SFNLG`, `SFNCG` (`main.tex:306, 312, 318, 347`) | `IsNLG`, `IsNCG`, `IsNQLG`, `SFLabel`, `IsSFNLG`, `IsSFNCG`, `nlgAut`, `nlgAut_spec`, `nqlgAut`, `nqlgAut_spec` | `GraphFamilies.lean`, `GraphRecognizers.lean` |
| Head simulation `A^H` (`main.tex:283, 309`) | `headMachine`, `headMachine_path_spec`, `headAutNQLG`, `headAutNQLG_spec`, `headAutNLG`, `headAutNLG_spec`, `headAutSFNLG`, `headAutSFNLG_spec` | `HeadSimCore.lean`, `HeadSim.lean` |
| Construction `pre_cstr:snowball` / `cstr:snowball` (`main.tex:358-389, 473-540`) | `SFState`, `sfMachine`, `snowballMachineRaw`, `snowballMachine`, `snowballAut`, `snowballAut_spec` | `SnowballCore.lean`, `Snowball.lean` |
| Lemma `lem:sf_error` (`main.tex:547-552`) | `lem_sf_error` (both `snowballMachineRaw` and `snowballMachine`) | `SnowballCore.lean` |
| Lemma `lem:sf_nerror` (`main.tex:578-583`) | `snowballMachineRaw_counterexample_sf_nerror` (disproof for literal `SF-init`), `lem_sf_nerror` (proved for repaired `snowballMachine`) | `SnowballCore.lean`, `Snowball.lean` |
| Definition `def:snowball_harmonious` (`main.tex:651-662`) | `lWord`, `rWord`, `harmoniousGraphLift`, `harmoniousGraph`, `harmoniousGraphLift_isSFNLG` | `SnowballHarmonious.lean` |
| Lemma `lem:sf_existence` (`main.tex:664-667`) | `lem_sf_existence`, `harmoniousGraphLift_mem_snowballAut` (both `snowballMachineRaw` and `snowballMachine`) | `SnowballHarmonious.lean` |

## Architecture and Modules

- `Papers/arxiv_2504_07339.lean`: umbrella module exporting all 17 submodules.
- `Defs.lean`: core definitions for finite connected labelled graphs, right-infinite-tape Turing machines (with left-edge clamping at cell `0`), distributed machines, standard schedulers (synchronous, liberal, exclusive; weak and strong fairness), and class liftings.
- `Intersection.lean`: product constructions (`prodStableMachine`, `prodHaltMachine`) and `lem_intersection`.
- `Sync.lean`: modulo-3 alpha-synchronizers (`syncStableMachine`, `syncHaltMachine`) and `prop_sync`.
- `GraphFamilies.lean` & `GraphRecognizers.lean`: `NLG`/`NCG`/`NQLG`/`SFNLG`/`SFNCG`, mod-3 local validity dichotomy, and the `DA$f` / `dA$f` recognizers `nlgAut` and `nqlgAut`.
- `SnowballCore.lean`, `Snowball.lean`, `SnowballHarmonious.lean`: Snowball Fight! machine (`snowballMachineRaw` and repaired `snowballMachine`), `C_3` counterexample, `lem_sf_error`, `lem_sf_nerror`, `snowballAut`, harmonious words `l_n, r_n`, and `lem_sf_existence`.
- `HeadSimCore.lean` & `HeadSim.lean`: `da$f` TM head-simulation automaton with embedded base-`b` ripple-carry step counter (ensuring rejection on non-halting runs within `m` cells) and its `NQLG`/`NLG`/`SFNLG` specializations.
- `TM0Bridge.lean`, `EncodedProd.lean`, `EncodedSync.lean`, `FoldedEncode.lean`, `DetHead.lean`, `EncodedHead.lean`: end-to-end primitive-recursive encoding pipeline bridging `CslibFrontier`'s universal single-tape Turing machine `Turing.TM0.Universal.M₀'` to `EncodedMachine` truth tables via folded right-infinite simulation and deterministic state-indexed head simulation.
- `Reduction.lean`: `reduceTM`, `thm_reduction`, `encodeReduction`, `primrec_encodeReduction`, `emptiness_undecidable`, `not_computablePred_emptiness`, `not_computablePred_valid_and_empty`, and concrete non-degenerate non-vacuity witnesses (`haltTM`, `loopTM`, `diamondNQLG`, `witness_thm_reduction`, `witness_snowballAut`).

## Upstream Dependencies

- **`Mathlib`**: `SimpleGraph`, `ZMod`, `Computability.Halting` (`ComputablePred.halting_problem`), `Computability.Primrec`, `Computability.TuringMachine.PostTuringMachine`.
- **`CslibFrontier`**: `CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal` (`Turing.TM0.Universal.M₀'`, `input`, `primrec_input`, `eval_dom_iff`).
