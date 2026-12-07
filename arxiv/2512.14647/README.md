# A Semantics for Belief in Simplicial Complexes (`arXiv:2512.14647v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in Simplicial
Complexes"*, `arXiv:2512.14647v2` (`AIML26Submission6.25.26.tex`; *Electronic Proceedings in
Theoretical Computer Science* 447, 2026, pp. 173–188, DOI `10.4204/EPTCS.447.10`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Semantics for Belief in Simplicial Complexes*
- **Author(s)**: Adam Bjorndahl, Philip Sink
- **Copyright**: Copyright © 2026 Adam Bjorndahl, Philip Sink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14647 (`arXiv:2512.14647v2`); DOI: https://doi.org/10.4204/EPTCS.447.10; EPTCS 447, 2026, pp. 173-188
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section documents two minor technical notes against the active source of
`arXiv:2512.14647v2` (`AIML26Submission6.25.26.tex`) together with a clarification of the
node-covering condition for Axiom $\mathsf{D}$, along with their compiling Lean 4 witnesses and
amended formulations inside `namespace Papers.arxiv_2512_14647`.

---

### 1. Skewed Accessibility Difference Condition for $\tilde{R}_b$ and $\tilde{Q}_b$ (Section 5, Proof of Theorem 5.1, lines 888–889)

- **Compiled source location (`arXiv:2512.14647v2`)**:
  `AIML26Submission6.25.26.tex`, Section 5, proof of Theorem 5.1, lines 888–889.
- **Note**:
  In the construction of the proper relational belief model $\tilde{\mathcal{N}}$ on
  $\tilde{W} = W^2$ via a bijection $g \colon W \to \mathbb{R}$ and a distinguished agent
  $b \in Ag$, the displayed definitions of $\tilde{R}_b$ and $\tilde{Q}_b$ on lines 888–889 read:
  $$(w,u) \tilde{R}_{b} (w',u') \iff g(u) - g(w) = g(u') - g(w) \text{ and } w R_{b} w',$$
  $$(w,u) \tilde{Q}_{b} (w',u') \iff g(u) - g(w) = g(u') - g(w) \text{ and } w Q_{b} w',$$
  printing $g(w)$ instead of $g(w')$ on the right-hand side of the difference equation (whereas
  Section 4, lines 583 and 621, gives the intended difference $g(y) - g(x) = g(y') - g(x')$).
  Taken literally with $g(w)$ on both sides, $-g(w)$ cancels to $g(u) = g(u')$, which by
  injectivity of $g$ reduces to $u = u'$; hence $\tilde{R}_b$ takes the same unskewed form as
  $\tilde{R}_a$ for $a \neq b$ (lines 883–884), and $\tilde{\mathcal{N}}$ fails to be proper
  whenever $\mathcal{N}$ is not proper.
- **Lean 4 witness**:
  - `Papers.arxiv_2512_14647.unskewedTypoRel_iff_snd_eq_and_rel`,
    `Papers.arxiv_2512_14647.not_isProper_unskewedTypoFrame_of_not_isProper`, and
    `Papers.arxiv_2512_14647.not_isProper_unskewedTypoFrame_fig1Frame`
    (`Papers/arxiv_2512_14647/SimplicialSetsAndErrata.lean`): for any injective $g \colon W \to G$
    into an additive group $G$, the literal condition $g(u) - g(w) = g(u') - g(w)$ is equivalent to
    $u = u'$, and the resulting frame on $\tilde{W} = W^2$ fails properness for any improper base
    frame $\mathcal{N}$ (demonstrated concretely on the three-agent frame of Figure 1).
- **Formalized statement**:
  - `Papers.arxiv_2512_14647.skewRel`, `RelationalModel.isProper_skewModel`,
    `RelationalModel.isProper_skewModelEquiv`, `RelationalBeliefModel.isProper_skewBeliefModel`,
    and `RelationalBeliefModel.isProper_skewBeliefModelEquiv`
    (`Papers/arxiv_2512_14647/SkewProperization.lean`): using the intended skewed difference
    condition $g(u) - g(w) = g(u') - g(w')$, $\tilde{\mathcal{N}}$ is proper whenever $|Ag| \ge 2$
    (`[Nontrivial Ag]`) and first-coordinate projection is a surjective bounded morphism preserving
    all formulas of $\mathcal{L}_{KB}(Ag)$.

---

### 2. Multi-Agent Hypothesis ($|Ag| \ge 2$) for Properization and Completeness (Section 2, line 247; Section 4, Propositions 4.2 and 4.4 and Theorem 4.5; Section 5, Theorem 5.1)

- **Compiled source location (`arXiv:2512.14647v2`)**:
  `AIML26Submission6.25.26.tex`, Section 2, line 247 (`Let $Ag$ be a finite set of agents`),
  Section 4, Propositions 4.2 and 4.4 (lines 586–592 and 625–631) and Theorem 4.5 (lines 659–669),
  and Section 5, Theorem 5.1 (lines 800–804).
- **Note**:
  Section 2 defines $Ag$ merely as a finite set of agents, and Propositions 4.2 and 4.4, Theorem
  4.5, and Theorem 5.1 are stated for general $Ag$ without explicitly assuming $|Ag| \ge 2$ (though
  the proofs of Propositions 4.2 and 4.4 invoke an agent $i > 1$ distinct from $i = 1$). When
  $|Ag| = 1$ (e.g., $Ag = \mathrm{Unit}$), any proper relational frame satisfies
  $w R_a w' \implies w = w'$ (and $w R_a w' \iff w = w'$ when reflexive), and in any single-agent
  simplicial (or simplicial belief) model every facet has a single vertex so
  $\pi_a(X) = \pi_a(Y) \iff X = Y$. Consequently, every proper single-agent relational model and
  every single-agent simplicial belief model validates $P \to K_a P$ and $P \to B_a P$. However, a
  two-world single-agent introspective relational belief model with universal
  $R_{()} = Q_{()} = W \times W$ satisfies all $\mathsf{FULL}$ axioms (and node-covering upon
  translation, except for the $|Ag| = 1$ collapse) yet refutes both $P \to K_{()} P$ and
  $P \to B_{()} P$, so neither a surjective bounded morphism from a proper relational model nor a
  complete single-agent simplicial belief semantics for $\mathsf{FULL}$ exists when $|Ag| = 1$.
  (Similarly, when $|Ag| = 0$, properness forces $|W| \le 1$.)
- **Lean 4 witness**:
  - `Papers.arxiv_2512_14647.rel_iff_eq_of_isProper_of_unique`,
    `Papers.arxiv_2512_14647.eq_of_rel_of_isProper_of_unique`,
    `Papers.arxiv_2512_14647.subsingleton_of_isProper_of_isEmpty`,
    `Papers.arxiv_2512_14647.valid_var_imp_know_of_isProper_of_unique`,
    `Papers.arxiv_2512_14647.valid_var_imp_know_of_isProper_of_unique'`,
    `Papers.arxiv_2512_14647.SimplicialModel.valid_var_imp_know_of_unique`,
    `Papers.arxiv_2512_14647.SimplicialBeliefModel.valid_var_imp_know_of_unique`, and
    `Papers.arxiv_2512_14647.SimplicialBeliefModel.valid_var_imp_believe_of_unique`
    (`Papers/arxiv_2512_14647/SimplicialSetsAndErrata.lean`).
  - `Papers.arxiv_2512_14647.twoWorldSingleAgentModel`,
    `Papers.arxiv_2512_14647.isIntrospective_twoWorldSingleAgentModel`,
    `Papers.arxiv_2512_14647.not_valid_var_imp_believe_twoWorldSingleAgentModel`,
    `Papers.arxiv_2512_14647.not_exists_proper_boundedMorphism_twoWorldSingleAgentModel`,
    `Papers.arxiv_2512_14647.not_exists_proper_boundedMorphism_twoWorldEmptyAgentModel`,
    `Papers.arxiv_2512_14647.not_exists_proper_refl_boundedMorphism_twoWorldSingleAgentModel`,
    `Papers.arxiv_2512_14647.not_exists_simplicialBeliefModel_same_valid_twoWorldSingleAgentModel`,
    `Papers.arxiv_2512_14647.not_fullTheorem_var_imp_believe`,
    `Papers.arxiv_2512_14647.not_complete_full_single_agent`,
    `Papers.arxiv_2512_14647.not_complete_full_single_agent_perspectiveSerial`, and
    `Papers.arxiv_2512_14647.not_complete_full_single_agent_nodeCovering`
    (`Papers/arxiv_2512_14647/SimplicialSetsAndErrata.lean`): refutes Theorem 4.5 for arbitrary
    proper models (with or without reflexivity) and refutes completeness of $\mathsf{FULL}$ in
    Theorem 5.1 when $|Ag| = 1$ (even under `IsNodeCovering`, over countably infinite `P = ℕ`).
- **Formalized statement**:
  - In `Papers/arxiv_2512_14647/SkewProperization.lean`, the properness lemmas for Proposition 4.2
    (`RelationalModel.isProper_finiteSkewModel`, `RelationalModel.isProper_skewModelEquiv`) and
    Proposition 4.4 (`RelationalModel.isProper_skewModel`, `RelationalModel.isProper_properize`),
    as well as the belief-model counterparts (`RelationalBeliefModel.isProper_skewBeliefModel`,
    `RelationalBeliefModel.isProper_skewBeliefModelEquiv`, `RelationalBeliefModel.isProper_properize`),
    carry the explicit `∃ a : Ag, a ≠ b` ($|Ag| \ge 2$) hypothesis, and the summary properization
    theorems for Theorem 4.5 (`RelationalModel.exists_proper_surjective_boundedMorphism`,
    `RelationalBeliefModel.exists_proper_surjective_boundedMorphism`) carry `[Nontrivial Ag]`.
  - All completeness theorems for Theorem 5.1 in `Papers/arxiv_2512_14647/Completeness.lean`
    (`fullDerivable_iff_semanticallyEntailsNodeCovering`,
    `fullTheorem_iff_validInAllNodeCoveringModels`, `fullDerivable_iff_semanticallyEntails`,
    `fullTheorem_iff_validInAllSimplicialBeliefModels`,
    `fullDerivable_of_forall_simplicialBeliefModel`) carry the explicit multi-agent hypothesis
    `[Nontrivial Ag]` ($|Ag| \ge 2$).

---

### 3. Perspective-Covering Condition for Axiom $\mathsf{D}$ (Section 2, lines 326–330; Section 5, lines 960–962)

- **Compiled source location (`arXiv:2512.14647v2`)**:
  `AIML26Submission6.25.26.tex`, Section 2, lines 326–330, and Section 5, proof of Theorem 5.1,
  lines 960–962.
- **Note**:
  Requiring only that each $S_a \subseteq S$ be a nonempty UCF subcomplex does not ensure that
  every $a$-perspective in $\mathcal{F}(S)$ appears in $\mathcal{F}(S_a)$, which would allow
  vacuous satisfaction of $B_a \bot$ and falsification of Axiom $\mathsf{D}$
  ($B_a \varphi \to \neg B_a \neg \varphi$). In `arXiv:2512.14647v2`
  (`AIML26Submission6.25.26.tex`, lines 326–330), the authors ensure consistency of beliefs by
  including the explicit node-covering condition: *"for every $a$-colored node $n$, there is
  $X \in \mathcal{F}(S_a)$ such that $n \in X$,"* and verify it in the completeness proof at lines
  960–962.
- **Formalization**:
  - `Papers.arxiv_2512_14647.SimplicialBeliefModel.IsNodeCovering`
    (`Papers/arxiv_2512_14647/SimplicialValidity.lean`) formalizes the exact condition at lines
    326–330 (`∀ a n, M.color n = a → ∃ X ∈ M.beliefFacets a, n ∈ X`).
  - `SimplicialBeliefModel.IsNodeCovering.isPerspectiveSerial`,
    `SimplicialBeliefModel.IsNodeCovering.valid_believe_D`, and
    `SimplicialBeliefModel.isPerspectiveSerial_iff_active_nodeCovering` prove that `IsNodeCovering`
    implies `IsPerspectiveSerial` (and matches it on all active nodes appearing in facets of $S$),
    ensuring soundness of Axiom $\mathsf{D}$ (`FullTheorem.valid_simplicialBeliefModel_of_isNodeCovering`).
  - `RelationalBeliefModel.isNodeCovering_toSimplicialBeliefModel`
    (`Papers/arxiv_2512_14647/SimplicialTranslation.lean`) and
    `isNodeCovering_canonicalSimplicialBeliefModel` (`Papers/arxiv_2512_14647/Completeness.lean`)
    verify lines 960–962, yielding `fullDerivable_iff_semanticallyEntailsNodeCovering` and
    `fullTheorem_iff_validInAllNodeCoveringModels` (for $|Ag| \ge 2$).
  - The boundary witnesses `nonSerialBeliefCounterexample`
    (`Papers/arxiv_2512_14647/SimplicialValidity.lean`),
    `not_isNodeCovering_nonSerialBeliefCounterexample`, and
    `not_sound_full_all_simplicialBeliefModels` (`Papers/arxiv_2512_14647/SimplicialSetsAndErrata.lean`)
    are retained as verified statements about the unguarded `SimplicialBeliefModel` carrier lacking
    the `IsNodeCovering` hypothesis.

## Mathematical Scope

This formalization covers all active mathematical definitions, propositions, lemmas, theorems,
examples, figures, and related-work comparisons in Sections 1–6 of `arXiv:2512.14647v2`
(`AIML26Submission6.25.26.tex`, excluding `\commentout{...}` draft passages) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms. All paper
declarations are encapsulated inside `namespace Papers.arxiv_2512_14647` and built on canonical
shared carriers for downward-closed simplicial complexes (`LowerSet (Set N)` with `LowerSet.IsFacet`,
`LowerSet.facets`, `LowerSet.exists_subset_isFacet`, and `LowerSet.empty_mem_iff_ne_bot`) and
relational Kripke frames (`SetRel W W` with `SetRel.succ`, `SetRel.IsSerial`,
`SetRel.IsEuclidean`, and `SetRel.IsFrameBoundedMorphism`).

1. **Core Syntax, Models, and Shared Types (`Papers/arxiv_2512_14647/Defs.lean`)**:
   - Concrete finite vertex/agent/world types (`IntroVertex`, `FigAgent`, `FigWorld` with scoped
     `Fintype`/`Inhabited`/`Nonempty`/`Nontrivial` instances), agent projections (`proj`), the
     Uniquely Colored Facets condition (`IsUCF`), facet generation (`IsFacetGenerated`), simplicial
     frames (`SimplicialFrame`), languages $\mathcal{L}_K(Ag)$ (`EpistemicFormula`) and
     $\mathcal{L}_{KB}(Ag)$ (`Formula`, `EpistemicFormula.toFormula`), simplicial models
     (`SimplicialModel`, `SimplicialBeliefModel`), relational frames and models (`RelationalFrame`,
     `RelationalModel`, `RelationalBeliefFrame`, `RelationalBeliefModel`, and their
     `IsBoundedMorphism` predicates), the Hilbert system $\mathsf{FULL}$ (`FullTheorem`,
     `FullDerivable`), and Section 6 model structures (`SimplicialSetBeliefModel`, `KaSCBeliefModel`,
     `SimpBelModel`).

2. **Simplicial Validity, Proposition 2.1, and Perspective Covering
   (`Papers/arxiv_2512_14647/SimplicialValidity.lean`)**:
   - The introductory four-vertex simplicial complex (`introComplex`, `facets_introComplex`, Section
     1).
   - Facet cardinality $|X| = |Ag|$ under UCF (`IsUCF.ncard_facet_eq`), facet inclusion
     $\mathcal{F}(S_a) \subseteq \mathcal{F}(S)$ (`IsUCF.facets_subset_facets`), and simplicial
     knowledge satisfaction (`SimplicialModel.Satisfies`, $\mathsf{S5}$ validity).
   - Simplicial belief satisfaction (`SimplicialBeliefModel.Satisfies`), non-factivity outside
     $\mathcal{F}(S_a)$ (`satisfies_believe_var_and_not_var_of_val_eq_beliefFacets`,
     `serialFalseBeliefExample`, `isNodeCovering_serialFalseBeliefExample`,
     `not_valid_believe_T_serialFalseBeliefExample`), **Proposition 2.1**
     (`valid_believe_believe_imp_of_beliefComplex_eq`,
     `valid_believe_believe_imp_of_beliefFacets_eq`), $\mathsf{S5}$ / $\mathsf{K45}$ / bridge
     validities, the node-covering condition (`IsNodeCovering`), perspective-seriality
     characterization of Axiom $\mathsf{D}$ (`IsPerspectiveSerial`,
     `isPerspectiveSerial_iff_forall_valid_not_believe_bot`), and `nonSerialBeliefCounterexample`.

3. **Relational Semantics and Bounded Morphisms (`Papers/arxiv_2512_14647/RelationalSemantics.lean`)**:
   - Introspective frames (`RelationalFrame.IsIntrospective`, `isIntrospective_iff_isRefl_isSymm_isTrans`),
     equivalence classes (`equivClass`), $\mathsf{S5}$ and $\mathsf{KD45}$ bridge validities for
     `RelationalModel` and `RelationalBeliefModel`, constancy characterization
     (`bel_iff_rel_and_bel_self`, `exists_bel_self_in_equivClass`), and bounded-morphism invariance
     of satisfaction and validity (`IsBoundedMorphism.satisfies_iff`,
     `IsBoundedMorphism.valid_iff_of_surjective`).

4. **Simplicial Translation (`Papers/arxiv_2512_14647/SimplicialTranslation.lean`)**:
   - The relational simplicial frame (`RelNode`, `RelationalFrame.relComplex`,
     `RelationalFrame.worldFacet`), **Proposition 3.1** (`isUCF_relComplex`), and kernel equality
     $f(w) = f(w') \iff \forall a \in Ag, [w]_a = [w']_a$ (`worldFacet_eq_iff`).
   - Properness (`RelationalFrame.IsProper`, `injective_worldFacet_iff_isProper`) and **Theorem
     3.2** (Section 3, `RelationalModel.satisfies_toSimplicialModel_iff`,
     `RelationalModel.valid_toSimplicialModel_iff`).
   - Belief subcomplexes $\mathcal{F}(S_{\mathcal{N}, a}) = \{F \in \mathcal{F}(S_{\mathcal{N}})
     \mid f^{-1}(F) Q_a f^{-1}(F)\}$ (`RelationalBeliefFrame.relBeliefComplex`), automatic
     node-covering and perspective-seriality
     (`RelationalBeliefModel.isNodeCovering_toSimplicialBeliefModel`,
     `RelationalBeliefModel.isPerspectiveSerial_toSimplicialBeliefModel`), and **Lemma 5.2**
     (Section 5, `RelationalBeliefModel.satisfies_toSimplicialBeliefModel_iff`,
     `RelationalBeliefModel.valid_toSimplicialBeliefModel_iff`).

5. **Skew Properization: Propositions 4.1–4.4 and Theorem 4.5
   (`Papers/arxiv_2512_14647/SkewProperization.lean`)**:
   - Finite diagonal slices $\tilde{W}_\ell = \{(w_j, w_k) \mid k - j \equiv_m \ell\}$
     (**Proposition 4.1**, lines 567–569: `finiteDiagonalSlice`,
     `finiteDiagonalSlice_partition_and_bijOn`) and finite skew properization
     (**Propositions 4.2–4.3**, lines 586–595: `RelationalModel.finiteSkewModel`,
     `isProper_finiteSkewModel`, `isBoundedMorphism_fst_finiteSkewModel`).
   - General group diagonal slices (`diagonalSlice`, `pairwiseDisjoint_diagonalSlice`,
     `iUnion_diagonalSlice`, `bijOn_fst_diagonalSlice`, **Proposition 4.4**, lines 625–631).
   - Skewed relations (`skewRel`) preserving transitivity, Euclideaness, seriality, reflexivity,
     and symmetry (**Theorem 4.5**, `RelationalModel.skewModel`,
     `isProper_skewModel`, `isBoundedMorphism_fst_skewModel`,
     `RelationalModel.exists_proper_surjective_boundedMorphism`), extended to knowledge-and-belief
     models (`RelationalBeliefModel.skewBeliefModel`, `skewBeliefModelEquiv`, canonical
     `properize` over `W → ℤ`, and `RelationalBeliefModel.exists_proper_surjective_boundedMorphism`
     under `[Nontrivial Ag]`).

6. **Hilbert System $\mathsf{FULL}$ and Lindenbaum's Lemma
   (`Papers/arxiv_2512_14647/FullCalculus.lean`)**:
   - Deduction theorem (`fullDerivable_insert_iff`), finitary compactness
     (`fullDerivable_iff_exists_finset`), soundness for relational, `IsNodeCovering`, and
     perspective-serial simplicial belief models (`FullTheorem.valid_relationalBeliefModel`,
     `FullTheorem.valid_simplicialBeliefModel`,
     `FullTheorem.valid_simplicialBeliefModel_of_isNodeCovering`), maximal $\mathsf{FULL}$-consistent
     sets (`IsFullConsistent`, `IsMaxFullConsistent`), and Lindenbaum's lemma
     (`exists_isMaxFullConsistent_subset`).

7. **Canonical Model and Completeness: Theorem 5.1 (`Papers/arxiv_2512_14647/Completeness.lean`)**:
   - Canonical relational belief model (`CanonicalWorld`, `canonicalBeliefModel`), constancy of
     $Q_a$ on $R_a$-classes (`canonicalBel_const_on_canonicalRel`), Truth Lemma
     (`satisfies_canonicalBeliefModel_iff`), properized canonical translation
     (`canonicalProperBeliefModel`, `canonicalSimplicialBeliefModel`,
     `isNodeCovering_canonicalSimplicialBeliefModel`), and **Theorem 5.1**
     (`fullDerivable_iff_semanticallyEntailsNodeCovering`,
     `fullTheorem_iff_validInAllNodeCoveringModels`, `fullDerivable_iff_semanticallyEntails`,
     `fullTheorem_iff_validInAllSimplicialBeliefModels`,
     `fullDerivable_of_forall_simplicialBeliefModel`) under `[Nontrivial Ag]` ($|Ag| \ge 2$).

8. **Concrete Models in Figures 1–3 (`Papers/arxiv_2512_14647/Figures.lean`)**:
   - **Figure 1** (Section 3, `fig1Frame`, `fig1Model`): non-proper 3-agent model
     (`eq_top_of_equivalence_of_fig1Bel_sub`, `not_isProper_fig1Frame`).
   - **Figure 2** (Section 4, `fig2Frame`, `fig2Model`): 9-world properized
     model over `ZMod 3` with surjective bounded morphism onto Figure 1 (`isProper_fig2Frame`,
     `isBoundedMorphism_fst_fig2Model`) and all individual arrow verifications.
   - **Figure 3** (Section 4, `fig3Model`): 9-facet simplicial belief model
     verifying `isNodeCovering_fig3Model` and the purple
     ($\mathcal{F}(S_a) \cap \mathcal{F}(S_b) \setminus \mathcal{F}(S_c)$), orange
     ($\mathcal{F}(S_a) \cap \mathcal{F}(S_c) \setminus \mathcal{F}(S_b)$), and black facet
     classifications (`purple_facet_mem_beliefFacets_fig3Model`,
     `orange_facet_mem_beliefFacets_fig3Model`, `black_facet_not_mem_beliefFacets_fig3Model`).

9. **Simplicial Sets (Figure 4) and Boundary Witnesses
   (`Papers/arxiv_2512_14647/SimplicialSetsAndErrata.lean`)**:
   - **Figure 4** (Section 6, `SimplicialSetBeliefModel.Satisfies`,
     `fig4Model`, `satisfies_fig4Model_iff`): 3-vertex multi-facet simplicial-set model simulating
     Figure 1.
   - Formalized witnesses for the Section 5 unskewed-difference printing typo (`unskewedTypoRel`,
     `not_isProper_unskewedTypoFrame_fig1Frame`), unguarded Axiom $\mathsf{D}$ failure without
     `IsNodeCovering` (`not_sound_full_all_simplicialBeliefModels`), and the $|Ag| \le 1$
     degeneracies (`SimplicialBeliefModel.valid_var_imp_believe_of_unique`,
     `twoWorldSingleAgentModel`, `not_exists_proper_boundedMorphism_twoWorldSingleAgentModel`,
     `not_exists_proper_boundedMorphism_twoWorldEmptyAgentModel`,
     `not_exists_simplicialBeliefModel_same_valid_twoWorldSingleAgentModel`,
     `not_fullTheorem_var_imp_believe`, `not_complete_full_single_agent`,
     `not_complete_full_single_agent_perspectiveSerial`,
     `not_complete_full_single_agent_nodeCovering`).

10. **Related-Work Comparisons: `[KaSC]` and `[SimpBel]`
    (`Papers/arxiv_2512_14647/RelatedWorkKaSC.lean` & `RelatedWorkSimpBel.lean`)**:
    - Perspective-shift models (`KaSCBeliefModel`, van Ditmarsch, Goubault, Ledent, and Rajsbaum):
      $\mathsf{KD45}$ validity (`isShiftSerial_of_forall_mem_facets`), refutation of
      $K_a \varphi \to B_a \varphi$ (`kaSCCounterexample`), frame-validity equivalence
      (`valid_know_imp_believe_forall_val_iff_hasKnowImpliesBeliefContainment`), and collapse of
      belief to knowledge (`hasKnowImpliesBeliefContainment_iff_shift_eq_id_on_color`,
      `satisfies_believe_iff_know_of_hasKnowImpliesBeliefContainment`,
      `satisfies_believe_iff_know_of_forall_val_valid_know_imp_believe`).
    - Multiplicity-ordered non-UCF models (`SimpBelModel`, Cachin, Lehnherr, and Studer):
      extended-natural multiplicity `colorMult : ℕ∞` via `Set.encard` (preventing finite truncation
      on infinite non-UCF facets; `colorMult_eq_top_iff_infinite`, `not_leMult_of_infinite_of_finite`),
      primary (`Satisfies`) and minimum-multiplicity (`SatisfiesMin`) belief semantics, concrete
      non-UCF witness (`nonUCFSimpBelExample`), UCF collapse theorems (`colorMult_eq_one_of_isUCF`,
      `satisfies_believe_iff_know_of_isUCF`, `satisfiesMin_believe_iff_know_of_isUCF`), and
      three-desiderata separation (`exists_simplicialBeliefModel_three_desiderata`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2512.14647v2`) | Lean 4 Module |
|:--- |:--- |
| Core structures, syntax, & concrete types | [`Papers/arxiv_2512_14647/Defs.lean`](Papers/arxiv_2512_14647/Defs.lean) |
| Section 1 & Section 2 (Proposition 2.1, `IsNodeCovering`, Axiom $\mathsf{D}$) | [`Papers/arxiv_2512_14647/SimplicialValidity.lean`](Papers/arxiv_2512_14647/SimplicialValidity.lean) |
| Sections 3 & 5 relational frames, models, & bounded morphisms | [`Papers/arxiv_2512_14647/RelationalSemantics.lean`](Papers/arxiv_2512_14647/RelationalSemantics.lean) |
| Section 3: Proposition 3.1 & Theorem 3.2 (simplicial translation) | [`Papers/arxiv_2512_14647/SimplicialTranslation.lean`](Papers/arxiv_2512_14647/SimplicialTranslation.lean) |
| Section 5: Lemma 5.2 (belief simplicial translation) | [`Papers/arxiv_2512_14647/SimplicialTranslation.lean`](Papers/arxiv_2512_14647/SimplicialTranslation.lean) |
| Section 4 (Propositions 4.1–4.4, Theorem 4.5) & Section 5 belief properization | [`Papers/arxiv_2512_14647/SkewProperization.lean`](Papers/arxiv_2512_14647/SkewProperization.lean) |
| Section 5: $\mathsf{FULL}$ calculus, soundness, & Lindenbaum | [`Papers/arxiv_2512_14647/FullCalculus.lean`](Papers/arxiv_2512_14647/FullCalculus.lean) |
| Section 5: Theorem 5.1 canonical model & completeness | [`Papers/arxiv_2512_14647/Completeness.lean`](Papers/arxiv_2512_14647/Completeness.lean) |
| Section 3 Figure 1 & Section 4 Figures 2–3 | [`Papers/arxiv_2512_14647/Figures.lean`](Papers/arxiv_2512_14647/Figures.lean) |
| Section 6 Figure 4 & boundary witnesses | [`Papers/arxiv_2512_14647/SimplicialSetsAndErrata.lean`](Papers/arxiv_2512_14647/SimplicialSetsAndErrata.lean) |
| Section 6: comparison with `[KaSC]` | [`Papers/arxiv_2512_14647/RelatedWorkKaSC.lean`](Papers/arxiv_2512_14647/RelatedWorkKaSC.lean) |
| Section 6: comparison with `[SimpBel]` & desiderata separation | [`Papers/arxiv_2512_14647/RelatedWorkSimpBel.lean`](Papers/arxiv_2512_14647/RelatedWorkSimpBel.lean) |
| Top-level umbrella export | [`Papers/arxiv_2512_14647.lean`](Papers/arxiv_2512_14647/) |
