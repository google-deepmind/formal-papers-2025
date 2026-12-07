# On Some Classes of Reversible 2-Head Automata (`arXiv:2507.15317`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Benedek Nagy and Walaa Yasin, *"On some Classes of Reversible 2-head Automata"* (`arXiv:2507.15317`, EPTCS 422). All definitions, lemmas, propositions, theorems, and examples from the compiled paper (`main.tex`) are formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On some Classes of Reversible 2-head Automata*
- **Author(s)**: Benedek Nagy, Walaa Yasin
- **Copyright**: Copyright © 2025 Benedek Nagy, Walaa Yasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15317 (`arXiv:2507.15317v1`); DOI: https://doi.org/10.4204/EPTCS.422.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Mathlib.Computability.Language`: `Language`, `Language.reverse`, complementation (`ᶜ`).
- `Mathlib.Computability.ContextFreeGrammar`: `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `ContextFreeGrammar.Derives`, `ContextFreeGrammar.language`.
- `Mathlib.Computability.DFA`: `DFA`, `Language.IsRegular`.

## Module Overview

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2507_15317/Defs.lean` | Definitions 1–7, `TwoHeadAutomaton`, full-tape `Config`, `Step`/`ConfigStep`, language classes (`2detLIN`, `2revLIN`, `2rev1LIN`, `2CrevLIN`, `LIN`, `LDLL`), and benchmark languages. |
| `Papers/arxiv_2507_15317/BasicProperties.lean` | Theorems 1–4, Lemmas 1–2, `DFA` embedding into `2detLIN`, and counterexample witnesses for literal edge cases in Theorems 1–3. |
| `Papers/arxiv_2507_15317/OneLimited.lean` | Table 1, Theorems 5–6, palindrome membership in `2rev1LIN`, and counterexample witnesses for edge cases in Theorem 5. |
| `Papers/arxiv_2507_15317/WcbnSeparation.lean` | Lemma 3 (`L_{wcb^n} ∉ 2rev1LIN`) and Theorem 7 (`2rev1LIN ⊂ 2revLIN`). |
| `Papers/arxiv_2507_15317/Complete.lean` | Proposition 1, Theorems 8–11, Lemma 4 (`L_{ba} ∉ 2CrevLIN`), complementation and reversal closures, and `V* ∈ 2CrevLIN`. |
| `Papers/arxiv_2507_15317/Grammars.lean` | Theorem 12 (`LDLL ⊂ 2detLIN`), Proposition 2 (`L_{ab} ∈ LDLL`), and Figure 1 separation `L_{ab+ac} ∈ 2detLIN \ LDLL`. |
| `Papers/arxiv_2507_15317/Summary.lean` | Regularity of `L_{ab}`, full proper hierarchy `2CrevLIN ⊂ 2rev1LIN ⊂ 2revLIN ⊂ 2detLIN`, and joint non-vacuity witnesses. |

## Paper-to-Lean Correspondence

All declarations live inside `namespace Papers.arxiv_2507_15317`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Module | Status |
| --- | --- | --- | --- |
| Definition 1 (`main.tex:105–112`): 2-head finite automaton | `TwoHeadAutomaton`, `Config`, `TwoHeadAutomaton.Step`, `TwoHeadAutomaton.Reaches`, `TwoHeadAutomaton.accepts` | `Defs.lean` | Exact |
| Definition 2 (`main.tex:123–125`): Deterministic 2-head automaton (D-2H) | `TwoHeadAutomaton.IsDeterministic`, `twoDetLIN` | `Defs.lean` | Exact |
| Theorem 1 (`main.tex:130–139`): Characterization of D-2H | `isDeterministic_iff`, `isDeterministic_iff_labelsDisjoint`, `theorem1_literal_counterexample` | `BasicProperties.lean` | Repaired (see Notes) |
| Definition 3 (`main.tex:149–151`): Backward deterministic 2-head automaton | `TwoHeadAutomaton.IsBackwardDeterministic` | `Defs.lean` | Exact |
| Theorem 2 (`main.tex:153–171`): Characterization of backward determinism | `isBackwardDeterministic_iff_headTagged`, `isBackwardDeterministic_iff_labelsDisjoint`, `theorem2_literal_counterexample`, `theorem2_lambda_counterexample` | `BasicProperties.lean` | Repaired (see Notes) |
| Lemma 1 (`main.tex:177–183`): Reversal via head swapping | `TwoHeadAutomaton.swapHeads`, `accepts_swapHeads`, `exists_swapHeads_accepts_reverse` | `Defs.lean`, `BasicProperties.lean` | Exact |
| Definition 4 (`main.tex:187–189`): Reversible 2-head automaton (R-2H) | `TwoHeadAutomaton.IsReversible`, `twoRevLIN` | `Defs.lean` | Exact |
| Theorem 3 (`main.tex:191–202`): Characterization of R-2H among D-2H | `isReversible_iff_of_isDeterministic`, `theorem3_literal_counterexample` | `BasicProperties.lean` | Repaired (see Notes) |
| Lemma 2 (`main.tex:204–228`): `L_{ab} ∉ 2revLIN` | `langAB_not_mem_twoRevLIN` | `BasicProperties.lean` | Exact |
| Regular ⊆ `2detLIN` (`main.tex:230`) | `ofDFA`, `accepts_ofDFA`, `isRegular_subset_twoDetLIN` | `BasicProperties.lean` | Exact |
| Theorem 4 (`main.tex:232–239`): `2revLIN ⊂ 2detLIN` | `twoRevLIN_subset_twoDetLIN`, `langAB_mem_twoDetLIN`, `twoRevLIN_ssubset_twoDetLIN` | `BasicProperties.lean` | Exact |
| Definition 5 (`main.tex:256–260`): Left deterministic linear grammar (LDLG) | `IsLinearGrammar`, `IsLeftDeterministicLinear`, `linLang`, `ldll` | `Defs.lean` | Exact |
| Definition 6 (`main.tex:274–281`): 1-limited 2-head automaton (R1-2H) | `TwoHeadAutomaton.IsOneLimited`, `TwoHeadAutomaton.IsReversibleOneLimited`, `twoRev1LIN` | `Defs.lean` | Exact |
| Table 1 & Theorem 5 (`main.tex:287–320`): 7-class state partition of R1-2H | `HeadDir`, `StateClass`, `stateClass`, `theorem_state_classification`, `theorem5_initial_accepting_counterexample`, `theorem5_trivial_automaton_counterexample` | `OneLimited.lean` | Repaired (see Notes) |
| Theorem 6 (`main.tex:327–337`): Characterization of reversibility for 1-limited automata | `isReversible_of_isOneLimited_iff` | `OneLimited.lean` | Exact |
| Palindromes ∈ `2rev1LIN` (`main.tex:58, 468`) | `palindromes`, `palindromes_mem_twoRev1LIN` | `Defs.lean`, `OneLimited.lean` | Exact |
| Lemma 3 (`main.tex:341–343`): `L_{wcb^n} ∉ 2rev1LIN` | `langWcbn_not_mem_twoRev1LIN` | `WcbnSeparation.lean` | Exact |
| Theorem 7 (`main.tex:346–354`): `2rev1LIN ⊂ 2revLIN` | `twoRev1LIN_subset_twoRevLIN`, `langWcbn_mem_twoRevLIN`, `twoRev1LIN_ssubset_twoRevLIN` | `WcbnSeparation.lean` | Exact |
| Definition 7 (`main.tex:360–364`): Complete reversible 2-head automaton (RC-2H) | `TwoHeadAutomaton.IsComplete`, `TwoHeadAutomaton.IsReversibleComplete`, `twoCrevLIN` | `Defs.lean` | Exact |
| Proposition 1 (`main.tex:369–401`): Every RC-2H automaton is 1-limited | `isOneLimited_of_isComplete`, `step_some_some_eq_empty_of_isReversibleComplete`, `isReversibleOneLimited_of_isReversibleComplete` | `Complete.lean` | Exact |
| Theorem 8 (`main.tex:408–413`): Strong connectivity of RC-2H state graph | `complete_reversible_graphReaches_symm`, `complete_reversible_stronglyConnected` | `Complete.lean` | Exact |
| Lemma 4 (`main.tex:416–423`): `L_{ba} ∉ 2CrevLIN` | `langBA_not_mem_twoCrevLIN` | `Complete.lean` | Exact |
| Theorem 9 (`main.tex:425–432`): `2CrevLIN ⊂ 2rev1LIN` and `2CrevLIN ⊂ 2revLIN` | `twoCrevLIN_subset_twoRev1LIN`, `twoCrevLIN_subset_twoRevLIN`, `langBA_mem_twoRev1LIN`, `twoCrevLIN_ssubset_twoRev1LIN`, `twoCrevLIN_ssubset_twoRevLIN` | `Complete.lean` | Exact |
| Theorem 10 (`main.tex:435–440`): Closure of `2CrevLIN` under complementation | `accepts_compl_of_isComplete`, `twoCrevLIN_closed_compl` | `Complete.lean` | Exact |
| Theorem 11 (`main.tex:444–449`): Closure of all four classes under reversal | `twoDetLIN_closed_reverse`, `twoRevLIN_closed_reverse`, `twoRev1LIN_closed_reverse`, `twoCrevLIN_closed_reverse` | `Complete.lean` | Exact |
| Theorem 12 (`main.tex:457–459`): `LDLL ⊂ 2detLIN` | `ldll_subset_twoDetLIN`, `langBinarySep_mem_twoDetLIN`, `langBinarySep_not_mem_ldll`, `ldll_ssubset_twoDetLIN` | `Grammars.lean` | Exact |
| Proposition 2 (`main.tex:463–464`): `L_{ab} ∈ LDLL` (and regular) | `langAB_mem_ldll`, `langAB_isRegular`, `exists_isRegular_not_mem_twoRevLIN` | `Grammars.lean`, `Summary.lean` | Exact |
| Figure 1 (`main.tex:468–514`): Hierarchy and example languages | `univ_mem_twoCrevLIN`, `langABAC_mem_twoDetLIN`, `langABAC_not_mem_ldll`, `proper_hierarchy`, `nonvacuity_proper_hierarchy_fin3`, `nonvacuity_trim_complete_reversible` | `Complete.lean`, `Grammars.lean`, `Summary.lean` | Exact |

## Formalization Notes

During formalization of `arXiv:2507.15317`, four literal statements in the source text required minor side-condition clarifications or boundary adjustments to hold as stated. For each case, we commit a compiling counterexample theorem under standard Lean axioms showing why the literal wording fails, together with the repaired characterization used throughout the rest of the formalization. No downstream result in the paper is affected.

1. **Theorem 1 (`main.tex:130–139`, `arXiv:2507.15317`) — distinct-transition guard in Conditions 3 and 4.**
   Conditions 3 and 4 state that whenever `δ(q, (a, λ)) ≠ ∅` (resp. `δ(q, (λ, a)) ≠ ∅`), every nonempty transition `δ(q, (c, d)) ≠ ∅` must satisfy `c ≠ a` and `c ≠ λ` (resp. `d ≠ a` and `d ≠ λ`), without excluding the transition `(c, d) = (a, λ)` (resp. `(c, d) = (λ, a)`) itself. Taken literally, applying Condition 3 to `(c, d) = (a, λ)` forces `a ≠ a`, making every 1-limited transition impossible even on a trim 1-state D-2H automaton.
   - Counterexample: `Papers.arxiv_2507_15317.theorem1_literal_counterexample` (`BasicProperties.lean`).
   - Repaired characterization: `Papers.arxiv_2507_15317.isDeterministic_iff` (adds `(c ≠ some a ∨ d ≠ none)` in Condition 3 and `(c ≠ none ∨ d ≠ some a)` in Condition 4, giving an exact `↔` characterization).

2. **Theorem 2 (`main.tex:153–171`, `arXiv:2507.15317`) — head-tagged predecessors and `λ`-freeness.**
   The statement writes the predecessor uniqueness condition on untagged pairs `(q, w) ⇒ (q', w')` for `w ∈ {a w', w' b, a w' b}`. At `w' = λ`, however, `a w' = a` and `w' b = b` both have length 1, so `w₂ = λ · b = b` can trigger a head-1 transition `(b, λ)` rather than a head-2 transition `(λ, b)`, creating a spurious second predecessor even for the 1-state complete reversible (`RC-2H`) automaton accepting `Bool*`. The proof in `main.tex:159` explicitly refers to which head performed each move. In addition, the `←` direction relies on the standing `λ`-freeness convention (`main.tex:121`).
   - Counterexamples: `Papers.arxiv_2507_15317.theorem2_literal_counterexample` (untagged wording fails on a trim 1-state `RC-2H` automaton) and `Papers.arxiv_2507_15317.theorem2_lambda_counterexample` (`(λ, λ)` transition breaks backward determinism).
   - Repaired characterization: `Papers.arxiv_2507_15317.isBackwardDeterministic_iff_headTagged` (for any `λ`-free automaton, exact `↔` with `HeadTaggedPredecessors`) and `Papers.arxiv_2507_15317.isBackwardDeterministic_iff_labelsDisjoint`.

3. **Theorem 3 (`main.tex:191–202`, `arXiv:2507.15317`) — sharp sufficient condition for reversibility of D-2H automata.**
   The literal statement claims that a D-2H automaton is reversible if any two transitions `δ(q₁, (a, b)) = q₂` and `δ(q₃, (c, d)) = q₂` satisfy `(a ≠ c ∨ b ≠ d) ∧ |ad| ≥ 1 ∧ |bc| ≥ 1`. Even restricted to distinct transitions `(q₁, a, b) ≠ (q₃, c, d)`, this condition is insufficient: when `a = c ∈ V`, `b = λ`, and `d ∈ V`, we have `b ≠ d`, `|ad| = 2 ≥ 1`, and `|bc| = 1 ≥ 1`, yet both transitions can reach the same configuration `([a], q₁, [], [d])` from distinct predecessors `([], q₀, [a], [d])` and `([], q₁, [a, d], [])`.
   - Counterexample: `Papers.arxiv_2507_15317.theorem3_literal_counterexample` (a trim 2-state D-2H automaton over `Bool` satisfying the literal condition that is not reversible).
   - Repaired characterization: `Papers.arxiv_2507_15317.isReversible_iff_of_isDeterministic` (exact `↔` via `LabelsDisjoint a b c d`: either both left symbols are distinct letters in `V`, or both right symbols are distinct letters in `V`).

4. **Theorem 5 (`main.tex:300–320`, `arXiv:2507.15317`) — accepting initial state `q₀ ∈ F` and nontriviality.**
   The proof (`main.tex:308`) assumes all states are reachable and useful (`IsTrim`), and the Table 1 caption (`main.tex:288`) excludes the trivial 1-state automaton with no transitions accepting `{λ}`, whose sole state lies in `Q_{∅, ∅}`. Furthermore, `main.tex:304` lists the six classes `{Q_{→,→}, Q_{→,←}, Q_{→,∅}, Q_{←,→}, Q_{←,←}, Q_{←,∅}}` for every final state `q ∈ F`, which omits `Q_{∅,→}` and `Q_{∅,←}` when the initial state `q₀` is itself accepting and has no incoming transitions.
   - Counterexamples: `Papers.arxiv_2507_15317.theorem5_initial_accepting_counterexample` (a trim 2-state `R1-2H` automaton accepting `{λ, a}` with `q₀ ∈ F` in `Q_{∅,→}`) and `Papers.arxiv_2507_15317.theorem5_trivial_automaton_counterexample` (the trim 1-state transitionless `R1-2H` automaton accepting `{λ}` with `q₀ ∈ Q_{∅,∅}`).
   - Repaired statement: `Papers.arxiv_2507_15317.theorem_state_classification` (for any trim `R1-2H` automaton accepting at least one nonempty word, the six accepting-state classes hold for every `q ∈ F \ {q₀}`, `q₀` lies in the six initial-state classes, every non-initial non-accepting state lies in the four interior classes, and the total number of realized state classes is at most 7).
