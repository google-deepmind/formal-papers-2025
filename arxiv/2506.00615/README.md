# An Incremental Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing
`JoLLI.tex` (`arXiv:2506.00615v2`). Every counterexample and repair
below is formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing nonemptiness hypothesis (or redundant singleton union) in Algorithm 1 and Theorems 2 & 4

- **Location**: Algorithm 1 line 9 (`JoLLI.tex:191`), Theorem 2 (`JoLLI.tex:198-208`), Appendix A.1
  Theorem 4 (`JoLLI.tex:438-444`), and Appendix A.2 (`JoLLI.tex:468-476`).
- **Note**: Algorithm 1 sets
  $\mathcal{N}' \Leftarrow \mathcal{N} \cup \mathcal{N}_{\mathrm{ext}} \cup \{\{n + 1\}\}$
  unconditionally, and neither Section 3.4, Algorithm 1 (`\Require`), Theorem 2, nor Theorem 4
  states $S_{n+1} \neq \emptyset$ as a hypothesis. In the proof of Theorem 2 (`JoLLI.tex:207`),
  the text invokes *"since $S_{n+1} \neq \emptyset$ by assumption"*, while the proof of Theorem 4
  (`JoLLI.tex:443`) states *"Finally, $\{n+1\}$ is included whenever $S_{n+1} \neq \emptyset$, as
  required"*, which differs from the unconditional union in line 9 of Algorithm 1. Under the
  standing hypotheses of Section 3, an utterance can be a contradiction such as $U_{n+1} = p \land
  \neg p$, giving $S_{n+1} = \nu(U_{n+1}) = \emptyset$; in that case $\{n+1\} \in \mathcal{N}'$
  whereas $\{n+1\} \notin \mathcal{N}(\mathcal{S}')$.
- **Counterexample**: `Papers.arxiv_2506_00615.incrementalNerveUpdate_ne_dialogueNerve_contradiction`
  shows that appending $U_4 = p \land \neg p$ to the Section 6 worked dialogue `exampleFamily` on
  the finite nonempty semantic space $X = \{1, 2, 3\}$ (`Fin 3`) yields an output of
  `incrementalNerveUpdate` strictly different from `dialogueNerve (Fin.snoc exampleFamily ...)`.
- **Sharp characterization and repairs**:
  1. `Papers.arxiv_2506_00615.incrementalNerveUpdate_eq_dialogueNerve_iff` proves that literal
     Algorithm 1 matches $\mathcal{N}(\mathcal{S}')$ if and only if $S_{n+1}$ is nonempty, and
     `Papers.arxiv_2506_00615.incrementalNerveUpdate_eq_dialogueNerve` proves correctness under
     the sharp hypothesis `S_new.Nonempty`.
  2. `Papers.arxiv_2506_00615.dialogueNerve_snoc_eq_old_union_ext` proves that omitting the extra
     unconditional union $\cup \{\{n + 1\}\}$ (returning $\mathcal{N}_{\mathrm{old}} \cup
     \mathcal{N}_{\mathrm{ext}}$ directly, since $\emptyset \in \mathcal{N}$ already generates
     $\{n + 1\}$ whenever $S_{n+1} \neq \emptyset$ and $X \neq \emptyset$) gives exact equality
     with $\mathcal{N}(\mathcal{S}')$ unconditionally for every $S_{n+1} \subseteq X$.

### 2. Negative nerve prose description ("simplicial complex" and "minimal" subsets)

- **Location**: Definition 2 and following sentence (`JoLLI.tex:135-142`).
- **Note**: Definition 2 defines the negative nerve set-theoretically as
  $\mathcal{N}^{-}(\mathcal{S}) = \{\tau \subseteq \{1, \ldots, n\} \mid \bigcap_{i \in \tau}
  S_i = \emptyset\}$ (used consistently in Section 6.2 `JoLLI.tex:269` and Appendix A.3
  `JoLLI.tex:496`), but describes it in prose as a *"simplicial complex"* and writes that it
  *"catalogs all minimal inconsistent groups of utterances"*. In fact, $\mathcal{N}^{-}(\mathcal{S})$
  is upward-closed (`Papers.arxiv_2506_00615.isUpperSet_negativeNerve`), not downward-closed in
  general, and it contains all inconsistent subsets rather than only minimal ones.
- **Counterexamples**: On the paper's own Section 6 worked example (`exampleFamily` on
  $X = \{1, 2, 3\}$), `Papers.arxiv_2506_00615.not_isLowerSet_negativeNerve_exampleFamily`
  proves that $\mathcal{N}^{-}(\mathcal{S})$ fails downward closure ($\{0, 2\} \in
  \mathcal{N}^{-}(\mathcal{S})$ while $\{0\} \notin \mathcal{N}^{-}(\mathcal{S})$), and
  `Papers.arxiv_2506_00615.exists_nonminimal_mem_negativeNerve_exampleFamily` shows that it
  contains the non-minimal inconsistent superset $\{0, 1, 2\} \supsetneq \{0, 2\}$.
- **Formalization note**: We formalize Definition 2 using its exact set-theoretic formula
  (`Papers.arxiv_2506_00615.negativeNerve`), prove its dual upward closure
  (`Papers.arxiv_2506_00615.negativeNerve_upward_closed`), and identify the minimal nonempty
  inconsistent subsets with the minimal non-faces of the canonical nerve complex via
  `Papers.arxiv_2506_00615.isMinimalNonFace_dialogueNerveComplex_iff` (uniquely $\{0, 2\}$ in
  the worked example, `Papers.arxiv_2506_00615.isMinimalNonFace_exampleFamily_iff`).

## Source & Attribution

- **Title**: *An Incremental Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete Spaces*
- **Author(s)**: Andreu Ballús Santacana
- **Copyright**: Copyright © 2025 Andreu Ballús Santacana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.00615 (`arXiv:2506.00615v2`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2506.00615v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It covers all mathematical definitions, lemmas, theorems, algorithmic specifications, complexity bounds, and worked examples from the paper, together with two minor statement-discrepancy counterexamples and repairs documented in `## Formalization Notes`:

1. **Propositional Dialogue Language and Discrete Topological Semantics (Section 3)**:
   - Syntax of the propositional language $\mathcal{L}$ generated from atomic propositions by $\neg, \land, \lor$ (`Formula`) and recursive interpretation (`Formula.eval`).
   - Discrete semantic spaces and semantic atlases $(X, \nu)$ (`SemanticAtlas`), openness of all interpreted formulas in the discrete topology (`SemanticAtlas.isOpen_interp`, `SemanticAtlas.interpOpens` into `TopologicalSpace.Opens X`), and unique determination by atomic valuations (`SemanticAtlas.ext_atom`).
   - Point satisfaction $x \models \phi$ (`SemanticAtlas.Satisfies`), consistency of formula sets $\bigcap_{\phi \in \Phi} \nu(\phi) \neq \emptyset$ (`SemanticAtlas.IsConsistent`), logical consequence $\bigcap_{\phi \in \Phi} \nu(\phi) \subseteq \nu(\psi)$ (`SemanticAtlas.Entails`), interpreted utterance families $S_i = \nu(U_i)$ (`SemanticAtlas.utteranceFamily`), and selected utterance sets (`utteranceSet`).

2. **Dialogue Nerve, Negative Nerve, and the Flag Condition (Section 4 and Appendix A.1 Lemma 3)**:
   - Simplex intersections $S_\sigma = \bigcap_{i \in \sigma} S_i$ (`simplexInter`), the dialogue nerve $\mathcal{N}(\mathcal{S})$ (`dialogueNerve`, Definition 1), canonical simplicial complex realizations via `PreAbstractSimplicialComplex.nerve` (`dialogueNerveComplex`, `dialogueNerveAbstractComplex`), and the negative nerve $\mathcal{N}^{-}(\mathcal{S})$ (`negativeNerve`, Definition 2).
   - Complementarity and partition duality between the dialogue nerve and the negative nerve (`mem_negativeNerve_iff_not_mem_dialogueNerve`, `disjoint_dialogueNerve_negativeNerve`, `dialogueNerve_union_negativeNerve`, `card_dialogueNerve_add_card_negativeNerve`), and identification of minimal nonempty inconsistent subsets with `PreAbstractSimplicialComplex.IsMinimalNonFace` (`isMinimalNonFace_dialogueNerveComplex_iff`).
   - Downward closure of the dialogue nerve (`dialogueNerve_downward_closed`, `isLowerSet_dialogueNerve`, Lemma 1 and Appendix A.1 Lemma 3) and dual upward closure of the negative nerve (`negativeNerve_upward_closed`, `isUpperSet_negativeNerve`).
   - Explicit three-set counterexample $S_1 = \{1, 2\}$, $S_2 = \{2, 3\}$, $S_3 = \{1, 3\}$ in $X = \{1, 2, 3\}$ (`flagCounterexampleFamily`, realized by `flagCounterexampleAtlas`) refuting the flag complex property (`PreAbstractSimplicialComplex.IsFlag` and `AbstractSimplicialComplex.IsFlag`) in `not_isFlag_dialogueNerveComplex_flagCounterexample` and `not_isFlag_dialogueNerveAbstractComplex_flagCounterexample` (Remark 1).

3. **Incremental Nerve Update Algorithm, Queries, and Worked Example (Sections 5–6 and Appendix A)**:
   - Literal specification of Algorithm 1 (`incrementalNerveOld`, `incrementalNerveExt`, `incrementalNerveUpdate`) appending a new utterance set $S_{n+1}$ to an $n$-utterance family.
   - Unconditional correctness of the repaired update $\mathcal{N}_{\mathrm{old}} \cup \mathcal{N}_{\mathrm{ext}}$ (`dialogueNerve_snoc_eq_old_union_ext`), correctness of literal Algorithm 1 under the sharp nonemptiness condition $S_{n+1} \neq \emptyset$ (`incrementalNerveUpdate_eq_dialogueNerve`, `incrementalNerveUpdate_eq_dialogueNerve_iff`, Theorem 2 and Appendix A.1 Theorem 4), and explicit counterexample when appending a contradictory utterance $p \land \neg p$ (`incrementalNerveUpdate_ne_dialogueNerve_contradiction`; see `## Formalization Notes`).
   - Soundness and completeness of consistency, inconsistency, and entailment queries (`isConsistent_utteranceSet_iff_mem_dialogueNerve`, `not_isConsistent_utteranceSet_iff_mem_negativeNerve`, `entails_utteranceSet_iff_simplexInter_subset`, Section 5.4).
   - Cardinality and step-growth bounds $|\mathcal{N}(\mathcal{S})| \le 2^n$, equality criterion $|\mathcal{N}(\mathcal{S})| = 2^n \iff \bigcap_{i=1}^n S_i \neq \emptyset$, and $|\mathcal{N}_{\mathrm{ext}}| \le |\mathcal{N}|$ (`card_dialogueNerve_le`, `card_dialogueNerve_eq_two_pow_iff`, `card_incrementalNerveExt_le`, `card_dialogueNerve_snoc_le`, Section 5.5 and Section 6.5).
   - Verification of the worked dialogue $U_1 = p$, $U_2 = q$, $U_3 = \neg p$ on $X = \{1, 2, 3\}$ across Steps 1–3 (`dialogueNerve_exampleFamily1`, `dialogueNerve_exampleFamily2`, `dialogueNerve_exampleFamily`), stepwise Algorithm 1 verification (`incrementalNerveUpdate_exampleFamily1`, `incrementalNerveUpdate_exampleFamily2`), negative nerve (`negativeNerve_exampleFamily`, `not_isLowerSet_negativeNerve_exampleFamily`, `exists_nonminimal_mem_negativeNerve_exampleFamily`, `isMinimalNonFace_exampleFamily_iff`), and consistency/entailment queries (`example_inconsistent_first_third`, `example_entails_first_second_and`, Section 6 and Appendix A.2–A.3).

4. **Semantic Ranking and Probabilistic Extensions (Section 7 and Appendix A.2)**:
   - Subset and formula probabilities (`setProb`, `formulaProb`) formulated directly on `PMF` and bridged to real-valued distributions (`ProbabilityTheory.IsProbDist`) via `setProb_toPMF`.
   - Consistent worlds $W_A = \bigcap_{i \in A} S_i$ (`consistentWorlds`) and improbability ranking $-\log \mu(\nu(\psi))$ (`setImprobability`, `improbability`) defined via `InformationTheory.surprisal`, including anti-monotonicity and the upper bound $-\log \mu(\nu(\psi)) \le -\log \mu(W_A)$ for all logical consequences $\psi$ of $A$ (`improbability_le_of_entails`).
   - Verification of the worked probabilistic ranking example with $\mu(1) = 0.2$, $\mu(2) = 0.5$, $\mu(3) = 0.3$ (`exampleWeight`, `isProbDist_exampleWeight`, `examplePMF`) and asserted utterances $A = \{U_1, U_2\}$ on consequences $\psi_1 = p \land q$, $\psi_2 = q$, $\psi_3 = p \lor q$, including exact probabilities, exact improbabilities, verified decimal bounds (`examplePMF_improbability_psi1_approx`, `examplePMF_improbability_psi2_approx`), strict ranking (`examplePMF_improbability_strict_ranking`), and maximality (`examplePMF_improbability_le_psi1_of_entails`).

Note: Sections 6.3, 7.4, and Appendix A.2 also include illustrative Wolfram Language reference code listings; the mathematical algorithms and worked-example outputs computed by those listings are formalized directly in Lean 4 above.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 & Section 6.1 (Preliminaries and Core Syntax/Semantics) | `Papers/arxiv_2506_00615/Defs.lean` | `Formula`, `Formula.eval`, `SemanticAtlas`, `SemanticAtlas.isOpen_interp`, `SemanticAtlas.interpOpens`, `SemanticAtlas.Satisfies`, `SemanticAtlas.IsConsistent`, `SemanticAtlas.Entails`, `SemanticAtlas.utteranceFamily`, `utteranceSet`, `ExampleAtom` |
| Section 4 & Appendix A.1 Lemma 3 (Dialogue Nerve and Negative Nerve) | `Papers/arxiv_2506_00615/DialogueNerve.lean` | `simplexInter`, `dialogueNerve`, `dialogueNerveComplex`, `dialogueNerveAbstractComplex`, `negativeNerve`, `isMinimalNonFace_dialogueNerveComplex_iff`, `dialogueNerve_downward_closed`, `isLowerSet_dialogueNerve`, `negativeNerve_upward_closed`, `flagCounterexampleFamily`, `not_isFlag_dialogueNerveComplex_flagCounterexample`, `not_isFlag_dialogueNerveAbstractComplex_flagCounterexample` |
| Section 5 & Appendix A.1 Theorem 4 (Incremental Nerve Construction and Algorithm) | `Papers/arxiv_2506_00615/IncrementalAlgorithm.lean` | `incrementalNerveOld`, `incrementalNerveExt`, `incrementalNerveUpdate`, `dialogueNerve_snoc_eq_old_union_ext`, `incrementalNerveUpdate_eq_dialogueNerve`, `incrementalNerveUpdate_eq_dialogueNerve_iff`, `incrementalNerveUpdate_ne_dialogueNerve_contradiction`, `isConsistent_utteranceSet_iff_mem_dialogueNerve`, `entails_utteranceSet_iff_simplexInter_subset`, `card_dialogueNerve_le` |
| Section 6 & Appendix A.2–A.3 (Worked Example) | `Papers/arxiv_2506_00615/IncrementalAlgorithm.lean` | `exampleAtlas`, `exampleUtterances`, `exampleFamily`, `dialogueNerve_exampleFamily1`, `dialogueNerve_exampleFamily2`, `dialogueNerve_exampleFamily`, `incrementalNerveUpdate_exampleFamily1`, `incrementalNerveUpdate_exampleFamily2`, `negativeNerve_exampleFamily`, `not_isLowerSet_negativeNerve_exampleFamily`, `isMinimalNonFace_exampleFamily_iff`, `example_inconsistent_first_third`, `example_entails_first_second_and` |
| Section 7 & Appendix A.2 (Semantic Ranking and Probabilistic Extensions) | `Papers/arxiv_2506_00615/SemanticRanking.lean` | `setProb`, `setProb_toPMF`, `formulaProb`, `consistentWorlds`, `setImprobability`, `improbability`, `improbability_le_of_entails`, `examplePMF`, `examplePMF_improbability_psi1_approx`, `examplePMF_improbability_psi2_approx`, `examplePMF_improbability_strict_ranking`, `examplePMF_improbability_le_psi1_of_entails` |
