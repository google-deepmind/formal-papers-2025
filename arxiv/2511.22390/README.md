# Modal Logic for Simulation, Refinement, and Mutual Ignorance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the semantics, Hilbert proof systems, soundness, syntactic reductions, and
completeness theorems from *Modal Logic for Simulation, Refinement, and Mutual Ignorance*
(`arXiv:2511.22390v1`).

## Formalization Notes

- **Mutual factual ignorance model and domain size**: Section 2 introduces epistemic models as having
  nonempty countable state sets and immediately notes that $M^\circ = (\mathcal{P}(P), R^\circ, V^\circ)$
  is uncountable when $P$ is countably infinite while still treating $M^\circ$ as a semantic
  witness for refinement and simulation quantification. Accordingly, `KripkeModel P A` models
  arbitrary nonempty state domains `State : Type u` (which includes finite, countable, canonical,
  disjoint-union, and $M^\circ$ domains uniformly within universe `u`), and the counterexamples
  `not_valid_sml_MK` and `not_valid_sq4_without_consistency` witness failure directly on the
  one-state finite model `KripkeModel.isolatedModel ∅` (and `exists_nontrivial_proofSystem_witnesses`
  exhibits nontrivial countable-atom, finite-agent witnesses over `Bool`).
- **Simulation McKinsey discrepancy**: See Section 1 below for the counterexample
  (`not_satisfies_sml_MK_box_dia_top`, `not_valid_sml_MK`) and repaired validity under
  mutual-simulation invariance (`valid_sml_MK_of_mutualSim_invariant`).
- **Cover normal form for agents with no diamonds**: In the reduction proofs of Section 4.3,
  conjuncts of the form $\Box_a \Theta_a$ with no accompanying $\Diamond_a \chi$ conjuncts split as
  $\nabla_a \emptyset \vee \nabla_a \{\Theta_a\}$ (handling states with zero vs. at least one
  $a$-successor), and cover clauses containing **ML**-inconsistent constituents are omitted without
  changing semantic equivalence; both details are proved formally in
  `exists_coverNormalForm_consistent`.

This file records statement discrepancies identified while formalizing the compiled source of
Hans van Ditmarsch, Tim French, Rustam Galimullin, and Louwe B. Kuijer, *Modal Logic for
Simulation, Refinement, and Mutual Ignorance* (`arXiv:2511.22390`, `SimTARK.tex`; EPTCS 437,
2025, pp. 379–398, `doi:10.4204/EPTCS.437.30`).

### 1. Simulation McKinsey Schema (`SimTARK.tex`, Section 3, `propSIMform`, item 4, lines 545–568)

### Compiled source statement
In Section 3 (`propSIMform`, item 4), the paper states that the simulation McKinsey schema
$$[\rightrightarrows]\langle\rightrightarrows\rangle\varphi \to \langle\rightrightarrows\rangle[\rightrightarrows]\varphi \qquad (\mathbf{MK}^{\rightrightarrows})$$
is valid on the class $\mathbf{K}$ of all Kripke models for arbitrary formulas $\varphi$, reasoning
that $M^\circ$ is a maximal simulation with no simulations beyond itself.

### Note
Although every pointed model $M_s$ is simulated by $M^\circ_{V(s)}$ (`simulates_originModel`), the
mutual factual ignorance model $M^\circ$ is not bisimulation-maximal among its simulations in
$\mathbf{K}$: augmenting any model (including $M^\circ$) with a fresh dead-end $a$-successor
produces a simulation that is mutually simulative with $M^\circ$ yet not bisimilar to it.
Consequently, for $\varphi = \Box_a \Diamond_a \top \in \mathcal{L}^\Box$:

1. Every pointed Kripke model $M_1, s_1$ is simulated by its reflexive closure
   `reflexiveClosureModel M₁` at $s_1$ (keeping the same finite or countable state domain), where
   $\Box_a \Diamond_a \top$ holds. Hence $M_s \models [\rightrightarrows]\langle\rightrightarrows\rangle(\Box_a \Diamond_a \top)$
   at every pointed model $M_s$.
2. Every pointed Kripke model $M_1, s_1$ is simulated by `addDeadEndModel M₁ a` at `some s₁`
   (adding one dead-end $a$-successor, again preserving finiteness and countability), where
   $\Box_a \Diamond_a \top$ fails. Hence $M_s \not\models \langle\rightrightarrows\rangle[\rightrightarrows]\,(\Box_a \Diamond_a \top)$
   at every pointed model $M_s$.

Thus $\mathbf{MK}^{\rightrightarrows}$ fails at every pointed Kripke model (including finite models
and $M^\circ$) for $\varphi = \Box_a \Diamond_a \top$, whenever $P$ and $A$ are nonempty.

### Lean counterexample and amended statement
In `Papers/arxiv_2511_22390/Semantics.lean`:

- **Counterexample**: `Papers.arxiv_2511_22390.not_satisfies_sml_MK_box_dia_top` shows that for any
  nonempty atom type `P`, any agent `a : A`, and any pointed Kripke model `(M, s)`,
  `¬ Satisfies M s (((Formula.box a (Formula.dia a Formula.top)).smlDia.smlBox).imp ((Formula.box a (Formula.dia a Formula.top)).smlBox.smlDia))`;
  `Papers.arxiv_2511_22390.not_valid_sml_MK` deduces that the schema is not valid (witnessed on
  the one-state finite model `KripkeModel.isolatedModel ∅`).
- **Amended validity**: `Papers.arxiv_2511_22390.valid_sml_MK_of_mutualSim_invariant` proves that
  $[\rightrightarrows]\langle\rightrightarrows\rangle\varphi \to \langle\rightrightarrows\rangle[\rightrightarrows]\varphi$
  is valid whenever $\varphi$ is invariant under mutual simulation (i.e.
  `Simulates M s M' s' → Simulates M' s' M s → (Satisfies M s φ ↔ Satisfies M' s' φ)`).
  As immediate corollaries, `Papers.arxiv_2511_22390.valid_sml_MK_of_isNegFormula` and
  `Papers.arxiv_2511_22390.valid_sml_MK_of_isPropFormula` establish $\mathbf{MK}^{\rightrightarrows}$
  for all formulas in the negative fragment $\mathcal{L}^\Box_-$ and the propositional fragment
  $\mathcal{L}_0$.
- The other three items of `propSIMform` (**T**$^{\rightrightarrows}$, **4**$^{\rightrightarrows}$,
  and **CR**$^{\rightrightarrows}$), as well as all four refinement validities including
  $\mathbf{MK}^{\leftleftarrows}$ (`valid_rml_MK`, where the isolated one-point model is genuinely
  bisimulation-atomic under refinement), hold as stated and are proved unconditionally in
  `Papers/arxiv_2511_22390/Semantics.lean`.

## Source & Attribution

- **Title**: Modal Logic for Simulation, Refinement, and Mutual Ignorance
- **Authors**: Hans van Ditmarsch, Tim French, Rustam Galimullin, and Louwe B. Kuijer
- **Copyright**: Copyright © 2025 H. van Ditmarsch, T. French, R. Galimullin & L.B. Kuijer
  (retained by the authors under the license below; as recorded via the EPTCS `copyright` and
  `creativecommons` document options in `SimTARK.tex`).
- **Source**: [https://arxiv.org/abs/2511.22390](https://arxiv.org/abs/2511.22390)
  (`arXiv:2511.22390`, compiled source `SimTARK.tex`), published in *Theoretical Aspects of
  Rationality and Knowledge 2025 (TARK 2025)*, EPTCS 437, 2025, pp. 379–398,
  DOI: [10.4204/EPTCS.437.30](https://doi.org/10.4204/EPTCS.437.30).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties
  (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2511_22390/` and
  the accompanying `README.md` are an AI-generated Lean 4 formalization adapted from the source
  preprint, translating its definitions, Hilbert systems, semantic results, and proofs into
  machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Section-to-Module Mapping

| Paper Section (`SimTARK.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Languages, fragments, modal depth; Section 4.1: substitution & tautologies | `Papers/arxiv_2511_22390/Syntax.lean` | `Formula`, `Formula.cover`, `Formula.IsPropFormula`, `Formula.IsBasicModal`, `Formula.IsRmlFormula`, `Formula.IsSmlFormula`, `Formula.IsOmlFormula`, `Formula.IsNegFormula`, `Formula.modalDepth`, `Formula.substAtom`, `Formula.IsPropTautology` |
| Section 2: Structures, Semantics, two-agent example; Section 3: Refinement, Simulation (`propSIMform`), Negative fragment, Mutual Factual Ignorance (`prop:MI2ref`) | `Papers/arxiv_2511_22390/Semantics.lean` | `KripkeModel`, `KripkeModel.originModel`, `KripkeModel.isolatedModel`, `IsSimulation`, `IsRefinement`, `IsBisimulation`, `Simulates`, `Refines`, `Bisimilar`, `Refines.confluent`, `Simulates.confluent`, `Satisfies`, `Valid`, `Satisfiable`, `valid_rml_T`, `valid_rml_4`, `valid_rml_CR`, `valid_rml_MK`, `valid_sml_T`, `valid_sml_4`, `valid_sml_CR`, `not_valid_sml_MK`, `valid_sml_MK_of_mutualSim_invariant`, `Simulates.satisfies_of_isNegFormula`, `originModel_refines`, `valid_of_originModel_rmlBox`, `KripkeModel.twoAgentExampleModel` |
| Section 2: Worked refinement/simulation and two-agent examples; Sections 3–4: consistency & non-vacuity witnesses | `Papers/arxiv_2511_22390/Examples.lean` | `KripkeModel.refinementExM`, `KripkeModel.refinementExM'`, `KripkeModel.refinementExM''`, `KripkeModel.refinementExM'''`, `not_submodel_refinementExM''_M`, `KripkeModel.twoAgentOriginCopyModel`, `twoAgentExampleModel_knows_p_and_uncertain`, `not_derivesML_bot`, `not_derivesRML_bot`, `not_derivesOML_bot`, `not_derivesSML_bot`, `not_derivesROSML_bot`, `exists_nontrivial_proofSystem_witnesses` |
| Section 4.1: Proof Systems (**ML**, **RML**, **OML**, **SML**, **ROSML**), **AR** and origin necessitation derivations | `Papers/arxiv_2511_22390/ProofSystems.lean` | `conjAgents`, `DerivesML`, `ConsistentML`, `DerivesRML`, `DerivesOML`, `DerivesSML`, `DerivesROSML`, `DerivesRML.ar`, `DerivesOML.originNec`, modular inclusions `toRML`/`toOML`/`toSML`/`toROSML` |
| Section 4.1–4.2: Soundness and canonical-model completeness of **ML** | `Papers/arxiv_2511_22390/MLCompleteness.lean` | `DerivesML.sound`, `IsConsSetML`, `IsMaxConsML`, `exists_isMaxConsML`, `canonicalModelML`, `truthLemma_canonicalModelML`, `consistentML_iff_satisfiable`, `DerivesML.complete` |
| Section 4.1: Unguarded **SQ4** counterexample; Section 4.2: Soundness (`prop:RMLsoundness`, `prop:OMLsoundness`, `prop:SMLsoundness`, `prop:ROSMLsoundness`) | `Papers/arxiv_2511_22390/Soundness.lean` | `DerivesRML.sound`, `DerivesOML.sound`, `DerivesSML.sound`, `DerivesROSML.sound`, `not_valid_sq4_without_consistency` |
| Section 4.3: Completeness of **RML** (`prop:RMLComplete`) and **SML** (`prop:SMLComplete`) | `Papers/arxiv_2511_22390/ReductionRMLSML.lean` | `exists_dnf_basicModal`, `exists_coverNormalForm_consistent`, `exists_basicModal_rmlDia`, `exists_basicModal_smlDia`, `DerivesRML.complete`, `derivesRML_iff_valid`, `DerivesSML.complete`, `derivesSML_iff_valid` |
| Section 4.3: Completeness of **OML** (`prop:OMLComplete`) and **ROSML** (`prop:ROSMLComplete`) | `Papers/arxiv_2511_22390/Completeness.lean` | `Formula.unifyAgent`, `DerivesOML.origin_iff_unifyAgent`, `exists_propFormula_originBox`, `DerivesOML.complete`, `derivesOML_iff_valid`, `exists_basicModal_rosml`, `DerivesROSML.complete`, `derivesROSML_iff_valid`, `DerivesSML.toROSML` |

## Building

```bash
lake build
```
