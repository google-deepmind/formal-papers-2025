# On Propositional Program Equivalence (extended abstract)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tobias Kappé's *"On Propositional Program Equivalence
(extended abstract)"* (`arXiv:2507.07480`), proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom or megatheorem
axioms.

## Source & Attribution

- **Title**: *On Propositional Program Equivalence (extended abstract)*
- **Author(s)**: Tobias Kappé
- **Copyright**: Copyright © 2025 Tobias Kappé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07480 (`arXiv:2507.07480v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse (`Mathlib` and `Cslib`)

All formalization declarations live in `namespace Papers.arxiv_2507_07480` and build directly on
canonical upstream carriers rather than re-implementing them:

- `Mathlib.Algebra.Order.Kleene` (`KleeneAlgebra`, `KStar`, `IdemSemiring`): instantiated on both
  the syntactic KAT quotient `KATQuot` and the guarded-string language algebra `GuardedLangAlg`,
  and used polymorphically for the matrix Kleene star construction in `MatrixKleene.lean`.
- `Mathlib.Data.PFun` (`PFun`, `PFun.fix`, `PFun.graph'`): direct partial-function semantics for
  GKAT (`pfunSem`), proven equivalent to functional relational semantics
  (`pfunSem_graph'_eq_gkatRelSem`).
- `Mathlib.Computability.RegularExpressions` and `Mathlib.Computability.Language`
  (`RegularExpression`, `matches'`, `matchEpsilon`, `Language`): Figure 7 transition semantics,
  bisimilarity, counterexamples, and Milner's equational system in `ProcessAlgebra.lean`.
- `Cslib.Foundations.Semantics.LTS.Bisimulation` (`Cslib.LTS`, `Cslib.LTS.HomBisimilarity`,
  `Cslib.LTS.IsHomBisimulation`): both GKAT bisimilarity (`GKATBisimilar` on `gkatLTS`) and
  regular-expression bisimilarity (`RegBisimilar` on `regLTS`).

## Module Structure

- `Papers/arxiv_2507_07480.lean`: Root module re-exporting all 10 submodules.
- `Papers/arxiv_2507_07480/Defs.lean`: Core syntax (`BExp`, `KATExp`, `GExp`), relational
  semantics (`RelInterp`, `relSem`), guarded strings and fusion (`GuardedString`, `fusion`,
  `fusionStar`, `guardLang`), automata (`GSAutomaton`, `DetGSAutomaton`, Figures 2 and 5), and
  GKAT skip predicate (`skipTest`).
- `Papers/arxiv_2507_07480/KATSemantics.lean`: Guarded-string and relational adequacy for KAT and
  GKAT, `PFun` partial-function semantics, Figure 2 determinism, and separation from classical
  determinism.
- `Papers/arxiv_2507_07480/KATAxioms.lean`: Figure 3 KAT axioms (`KATEquiv`), `KleeneAlgebra`
  quotient (`KATQuot`), soundness, and Figure 1 tree-traversal equivalence in KAT.
- `Papers/arxiv_2507_07480/MatrixKleene.lean`: Matrix Kleene star (`matrixStar`), Conway–Kozen
  least solutions of linear systems (`linearSystem_leastSolution`), Figure 2 linear-system
  verification, and `GuardedLangAlg`.
- `Papers/arxiv_2507_07480/KATAutomata.lean`: Finite guarded-string automata (`FinGSA`), pure-test
  epsilon elimination (`epsElim`), inductive automaton construction (`ofKATExp`), and the
  Kozen–Smith round-trip theorem (`ofKATExp_val`).
- `Papers/arxiv_2507_07480/KATCompleteness.lean`: Determinization (`determinize`), homomorphism
  invariance, finite-support restriction, and Kozen–Smith completeness for arbitrary test and
  action types (`kat_complete`, `guardLang_eq_iff_katEquiv`, `forall_relSem_eq_iff_katEquiv`).
- `Papers/arxiv_2507_07480/GKATOperational.lean`: Figure 6 operational semantics (`GKATAccept`,
  `GKATStep`, `gkatAutomaton`), determinism, linear state-space bound (`gkatReach_card_le`),
  Figure 5 inexpressibility (`badAutomaton_not_gkat_expressible`), `Cslib.LTS` bisimilarity
  (`GKATBisimilar`), `p · 0 ≁ 0`, and Footnote 4 analysis.
- `Papers/arxiv_2507_07480/GKATAxioms.lean`: Figure 4 GKAT axiomatizations (`GKATBisimBase`,
  `GKATBisimEquivUA`, `GKATEquivBase`, `GKATEquivUFP`, `GKATLeLFP`, `GKATEquivUA`), soundness for
  bisimilarity and guarded-string semantics, and unguarded-UFP counterexample
  (`unguarded_ufp_unsound`).
- `Papers/arxiv_2507_07480/GKATCompleteness.lean`: Syntactic GKAT derivations (`gkat_loop_post_guard`,
  `gkat_inf_loop_eq_zero`, `tripleLoop_gkatEquivUFP_singleLoop`), Schmid et al. bisimilarity
  completeness (`gkatBisimEquivUA_complete`, `gkatBisimilar_iff_gkatBisimEquivUA`), and Smolka
  et al. language completeness (`gkatEquivUA_complete`, `gkatGuardLang_eq_iff_gkatEquivUA`).
- `Papers/arxiv_2507_07480/ProcessAlgebra.lean`: Figure 7 operational rules (`RegTerm`, `RegStep`),
  adequacy against Mathlib's `RegularExpression.matches'`, `Cslib.LTS` bisimilarity
  (`RegBisimilar`), left-distributivity and right-annihilation counterexamples, and Milner's
  equational system (`MilnerEquiv`, `milnerEquiv_sound`).

## Source-to-Lean Claim Map

All references point to compiled `main.tex` (`arXiv:2507.07480v1`).
All declarations live in `namespace Papers.arxiv_2507_07480`.

| Paper section / item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §1 `if` negation & `while` unrolling (`L67, L82`) | `ite_not_katEquiv`, `while_unroll_katEquiv` |
| §1 Figure 1 tree-traversal equivalence (`L140, L189–191, L227, L363`) | `tripleLoop_katEquiv_singleLoop`, `tripleLoop_guardLang_eq_singleLoop`, `tripleLoop_relSem_eq_singleLoop`, `tripleLoop_gkatEquivUFP_singleLoop` |
| §2 KAT syntax, relational semantics, test laws (`L157–225`) | `BExp`, `KATExp`, `RelInterp`, `relSem`, `relSem_test_subset_id`, `relSem_test_mul`, `relSem_mul_ne_inter_counterexample`, `relSem_ite` |
| §2 Guarded strings, fusion, KAT adequacy (`L230–266`) | `GuardedString`, `fusion`, `fusionStar`, `guardLang`, `relSem_eq_biUnion_evalGS`, `guardLang_eq_iff_forall_relSem_eq` |
| §2 Figure 3 KAT axioms & soundness (`L293–336`) | `KATEquiv`, `KATQuot`, `katEquiv_sound`, `katLe_sound`, `katEquiv_relSem` |
| §2 Figure 2 automaton, linear systems, least solution (`L270–291, L345–353`) | `GSAutomaton`, `exampleAutomaton`, `matrixStar`, `linearSystem_leastSolution`, `exampleAutomaton_system_leastSolution` |
| §2 Kozen–Smith round-trip & completeness (`L337, L354`) | `FinGSA`, `epsElim`, `ofKATExp_val`, `ofKATExp_lang`, `determinize_val`, `kat_complete`, `guardLang_eq_iff_katEquiv`, `forall_relSem_eq_iff_katEquiv` |
| §3 GKAT syntax, embedding, functional & `PFun` semantics (`L360–380`) | `GExp`, `GExp.toKAT`, `gkatRelSem_isFunctional`, `pfunSem`, `pfunSem_graph'_eq_gkatRelSem`, `gkatGuardLang_eq_iff_forall_functional_relSem_eq`, `gkatGuardLang_eq_iff_forall_pfunSem_eq` |
| §3 GKAT determinism vs. classical determinism (`L383–385`) | `GSAutomaton.IsDeterministic`, `DetGSAutomaton`, `exampleAutomaton_isDeterministic`, `classicallyDeterministic_not_implies_deterministic` |
| §3 Linear state-space bound (`L389`) | `gkatReach`, `gkatReach_card_le` |
| §3.1 Figure 4 GKAT axioms, `UFP`, `LFP`, `UA`, soundness & unguarded-`UFP` counterexample (`L392–465`) | `GKATBisimBase`, `GKATEquivBase`, `GKATEquivUFP`, `GKATLeLFP`, `GKATEquivUA`, `gkatEquivBase_sound`, `gkatEquivUFP_sound`, `gkatLeLFP_sound`, `gkatEquivUA_sound`, `unguarded_ufp_unsound` |
| §3.1 Smolka et al. completeness of Figure 4 + `UA` (`L465, L577`) | `gkatEquivUA_complete`, `gkatGuardLang_eq_iff_gkatEquivUA`, `forall_functional_relSem_eq_iff_gkatEquivUA`, `forall_pfunSem_eq_iff_gkatEquivUA` |
| §3.2 Figure 5 automaton determinism & GKAT inexpressibility (`L469–486`) | `badAutomaton`, `badAutomaton_isDeterministic`, `badAutomaton_not_gkat_expressible` |
| §3.3 Figure 6 GKAT operational semantics & adequacy (`L511–564`) | `GKATAccept`, `GKATStep`, `gkatAutomaton`, `gkatAutomaton_isDeterministic`, `gkatAutomaton_lang_eq` |
| §3.3 Post-guard & infinite-loop laws (`L567`) | `gkat_loop_post_guard`, `gkat_inf_loop_eq_zero` |
| §3.3 GKAT bisimilarity, `p · 0 ≁ 0`, Footnote 4, and Schmid et al. completeness (`L570–577`) | `gkatLTS`, `GKATBisimilar`, `gkatBisimilar_implies_guardLang_eq`, `not_gkatBisimilar_act_zero_zero`, `oneSided_gkatBisim_relates_zero_one`, `isThreeWayForward_iff_isGKATBisim`, `gkatBisimEquivUA_sound`, `gkatBisimEquivUA_complete`, `gkatBisimilar_iff_gkatBisimEquivUA` |
| §4 Figure 7 regular-expression operational rules & adequacy (`L593–666`) | `RegTerm`, `RegStep`, `RegAccepts`, `regTerm_iff_matchEpsilon`, `regAccepts_iff_mem_matches'` |
| §4 Regular-expression bisimilarity, counterexamples & Milner's system (`L672–677`) | `regLTS`, `RegBisimilar`, `regBisimilar_implies_matches'_eq`, `reg_left_distrib_counterexample`, `reg_right_zero_counterexample`, `MilnerEquiv`, `milnerEquiv_sound` |

## Formalization Notes

The following minor source-level notes were identified in `main.tex`
(`arXiv:2507.07480v1`) and resolved directly in the formalization:

1. **Test intersection identity scope (`main.tex:220`)**: The remark writes
   $\llbracket b \cdot c \rrbracket_I = \llbracket b \rrbracket_I \cap \llbracket c \rrbracket_I$
   for $b, c \in \mathrm{Exp}$ rather than $b, c \in \mathrm{BExp}$. For arbitrary KAT
   expressions, sequential composition does not coincide with relation intersection: we prove a
   concrete counterexample on a 2-state relational interpretation (`Fin 2`) in
   `Papers.arxiv_2507_07480.relSem_mul_ne_inter_counterexample` (under standard Lean axioms),
   alongside the true test-level identity `Papers.arxiv_2507_07480.relSem_test_mul` for
   `b c : BExp T`.
2. **Footnote 4 one-sided bisimulation clause (`main.tex:571-573`)**: Footnote 4 states that in
   the deterministic setting it suffices to check only one direction of the two bisimulation
   clauses (forward acceptance preservation and forward transition preservation). Without also
   preserving rejection (the third deterministic outcome), the literal two-clause one-sided
   relation relates `0` to `1`, as witnessed by
   `Papers.arxiv_2507_07480.oneSided_gkatBisim_relates_zero_one` (using `IsOneSidedGKATBisim`),
   even though `0` and `1` have different guarded languages. Including forward preservation of
   all three deterministic outcomes (acceptance, rejection, and stepping, formalized as
   `IsThreeWayForwardGKATBisim`) restores exact equivalence with two-way GKAT bisimulation,
   proved in `Papers.arxiv_2507_07480.isThreeWayForward_iff_isGKATBisim`.
3. **Minor notation typos in compiled LaTeX (`main.tex:199, 400, 463`)**: At `main.tex:199`,
   $\tau(t) \subseteq T$ is a typographical slip for $\tau(t) \subseteq S$ (matching
   `main.tex:206`). In Figure 4 (`main.tex:400`), the skew-associativity axiom omits $g$ on
   the left-hand side of $(e +_b f) +_c g \equiv e +_{b \cdot c} (f +_c g)$. At `main.tex:463`,
   the right-hand side of the single-variable unique-solution rule writes $e^{(b)}$ for
   $e^{(b)} \cdot f$ (matching the full rule stated at `main.tex:451`). Each formal definition and
   axiom uses the mathematically intended statement.
