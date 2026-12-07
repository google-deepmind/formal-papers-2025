# Notes on Ultrafilter Extensions of Almost Bounded Structures (`arXiv:2502.09451`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded
structures"* (`arXiv:2502.09451`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451v2`, https://arxiv.org/abs/2502.09451).

All discrepancies below are local or typographical and are resolved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) without affecting the paper's main theorems
(Theorems 2.11, 2.15, 2.19, 2.21, Corollary 2.20, and Proposition 2.24).

### 1. Example 2.16, Claim 2.17 (`main.tex:766-798`, `arXiv:2502.09451v2`)

- **Source statement**: Claim 2.17 (`main.tex:766-768`) asserts that the modal formula
  $\varphi:= \bigl(p \land \neg q \land \Box(p \land q \to \Box(p \land q)) \land
  \Diamond(p \land q)\bigr) \to \Box(p \land q)$ locally corresponds to condition $(\ast\ast)$
  (`Papers.arxiv_2502_09451.HasStarStar`).
- **Note**: The $(\Leftarrow)$ direction holds
  (`Papers.arxiv_2502_09451.hasStarStar_imp_local_phi`), whereas the $(\Rightarrow)$ proof in
  Case (B) (`main.tex:790-797`) overlooks that $w$ can belong to $R[X_n]$ when every successor in
  $R[w]$ reaches $w$ along a directed walk inside $R[w]$, which forces $p \land q$ back to $w$ and
  prevents the antecedent $p \land \neg q$ from holding at $w$. On the 3-element frame
  $\{0, 1, 2\}$ with $R = \{(0, 1), (1, 0), (0, 2), (2, 1)\}$, world $0$ is irreflexive and has no
  directed walk from $1$ to $2$ inside $R[0] = \{1, 2\}$, so $(\ast)$ and $(\ast\ast)$ fail at
  $0$, yet $\varphi$ is locally valid at $0$.
- **Formalization (`ModalNonPreservation.lean`)**: Counterexample and refutation proved in
  `Papers.arxiv_2502_09451.claim_phi_converse_counterexample` and
  `Papers.arxiv_2502_09451.not_forall_local_phi_imp_hasStarStar`; exact second-order local
  correspondent (`Papers.arxiv_2502_09451.HasPhiCorrespondent`: every $u \in R[w]$ either reaches
  $w$ or reaches every $v \in R[w]$ by a directed walk whose non-final vertices lie in $R[w]$)
  proved in `Papers.arxiv_2502_09451.phi_local_correspondence_iff`.

### 2. Example 2.16, Claim 2.18 (`main.tex:799-807`, `arXiv:2502.09451v2`)

- **Source statement**: `main.tex:799-804` considers any almost bounded frame
  $\mathcal{A} = \langle A, R \rangle$ (with degree bound $n$ outside $R_\infty$) in which every
  node of infinite out-degree satisfies $(\ast\ast)$ and some node $w \in A$ of infinite
  out-degree satisfies $|R[w] \cap R[v]| < \aleph_0$ for every $v \in R[w]$, claiming both
  $\mathcal{A} \Vdash \mathsf{Alt}_n \lor \varphi$ and
  $\mathcal{A}^{\mathrm{ue}} \not\Vdash \mathsf{Alt}_n \lor \varphi$.
- **Discrepancies**:
  1. **Missing disjointness $R[w] \cap R^{-1}[\{w\}] = \emptyset$ in the second half**:
     `main.tex:806` infers $\mathcal{A}^{\mathrm{ue}}, \pi_w \not\Vdash \varphi$ from failure of
     $(\ast)$ at $\pi_w$ via the converse direction of Claim 2.17. Without
     $R[w] \cap R^{-1}[\{w\}] = \emptyset$, on $\mathbb{N}$ with
     $R = \{(0, m), (m, 0), (m, m + 1), (m + 1, m) \mid m \ge 1\}$
     (`Papers.arxiv_2502_09451.symmetricStarRayRel`), we have $R_\infty = \{0\}$, degree bound
     $n \ge 3$ outside $R_\infty$, $(\ast\ast)$ on all of $R_\infty$, and $R[0] \cap R[v]$ finite
     for every $v \in R[0]$, yet every $u \in R^{\mathrm{ue}}[\pi_0]$ satisfies
     $(u, \pi_0) \in R^{\mathrm{ue}}$ (so $\varphi$ holds at $\pi_0$) and every $u \ne \pi_0$ has
     out-degree at most $3 \le n$ in $R^{\mathrm{ue}}$ (so $\mathsf{Alt}_n$ holds at $u$), giving
     $\mathcal{A}^{\mathrm{ue}} \Vdash \mathsf{Alt}_n \lor \varphi$.
  2. **Assuming $(\ast\ast)$ only at nodes of infinite out-degree rather than all of $R_\infty$ in
     the first half**: a node $x \in R_\infty$ can have infinite in-degree and finite out-degree
     $n + 1$ while failing `HasPhiCorrespondent`. On
     `Papers.arxiv_2502_09451.infInDegreeFanRel`, every node of infinite out-degree satisfies
     $(\ast\ast)$ and $w = 0$ also satisfies $R[0] \cap R^{-1}[\{0\}] = \emptyset$, yet node
     $1 \in R_\infty$ has infinite in-degree and $n + 1$ dead-end successors, falsifying
     $\mathsf{Alt}_n \lor \varphi$ on $\mathcal{A}$.
- **Formalization (`ModalNonPreservation.lean`)**: Counterexamples and refutations proved in
  `Papers.arxiv_2502_09451.claim_alt_or_phi_ue_counterexample_without_disjoint`,
  `Papers.arxiv_2502_09451.not_claim_alt_or_phi_ue_without_disjoint`,
  `Papers.arxiv_2502_09451.claim_alt_or_phi_base_counterexample_infOutDegree_only`, and
  `Papers.arxiv_2502_09451.not_claim_alt_or_phi_base_of_infOutDegree_only`; amended statement
  assuming $(\ast\ast)$ on all `infDegreeNodes R` and `Disjoint (R.succ w) (R.pred {w})` proved in
  `Papers.arxiv_2502_09451.claim_alt_or_phi_not_preserved` and instantiated on $\mathbb{N}$ in
  `Papers.arxiv_2502_09451.exists_concrete_almostBounded_modal_nonpreservation`.

### 3. Example 2.23 (`main.tex:908-912`, `arXiv:2502.09451v2`)

- **Source statement**: For $\mathcal{A} = \langle A \uplus B, \mathrm{id}_A \rangle$ with
  $|A| = \aleph_0 < |B|$ and any regular ultrapower $\mathcal{A}^*$ with
  $|\mathcal{A}^*| = |\mathrm{Uf}(A \uplus B)|$, `main.tex:908-910` compares the $2^{2^{\aleph_0}}$
  reflexive points of $\mathcal{A}^{\mathrm{ue}}$ against at least $2^{2^{|B|}}$ reflexive points
  of $\mathcal{A}^*$ to conclude $\mathcal{A}^{\mathrm{ue}} \not\cong \mathcal{A}^*$.
- **Note**: Under standard Lean axioms, $\aleph_0 < |B|$ implies only
  $2^{2^{\aleph_0}} \le 2^{2^{|B|}}$. Whenever $2^{2^{|B|}} = 2^{2^{\aleph_0}}$ (in particular
  whenever $2^{|B|} = 2^{\aleph_0}$, which is consistent at $|B| = \aleph_1$), every regular
  ultrapower over an index set $I$ with $|I| = 2^{\aleph_0}$ satisfies
  $|\mathcal{A}^*| = 2^{2^{\aleph_0}} = |\mathrm{Uf}(A \uplus B)|$, and Theorem 2.21
  (`Papers.arxiv_2502_09451.thm_sat_ue`, `Papers.arxiv_2502_09451.thm_sat_ultrapower`) together
  with Chang–Keisler uniqueness
  (`Papers.arxiv_2502_09451.isSaturated_nonempty_equiv_of_elementarilyEquivalent`) yields an
  isomorphism $\mathcal{A}^{\mathrm{ue}} \cong \mathcal{A}^*$. Taking $|B| \ge 2^{2^{\aleph_0}}$
  (or more generally $2^{2^{\aleph_0}} < 2^{2^{|B|}}$) restores non-isomorphism unconditionally.
- **Formalization (`NeighborhoodCardinality.lean`)**: Repaired non-isomorphism under
  $2^{2^{\aleph_0}} < 2^{2^{|B|}}$ proved in `Papers.arxiv_2502_09451.example_ex2` (and for
  $|B| \ge 2^{2^{\aleph_0}}$ in `Papers.arxiv_2502_09451.example_ex2_isEmpty_equiv_of_le`);
  conditional isomorphism when $2^{2^{|B|}} = 2^{2^{\aleph_0}}$ or $2^{|B|} = 2^{\aleph_0}$ proved
  in `Papers.arxiv_2502_09451.example_ex2_nonempty_equiv_of_two_pow_two_pow_eq`,
  `Papers.arxiv_2502_09451.example_ex2_nonempty_equiv_of_two_pow_eq`, and
  `Papers.arxiv_2502_09451.not_forall_example_ex2_isEmpty_equiv_of_two_pow_eq`; exact
  characterization proved in `Papers.arxiv_2502_09451.example_ex2_forall_isEmpty_equiv_iff`.

### 4. Typographical Formula Corrections (`main.tex:356` and `main.tex:1072`, `arXiv:2502.09451v2`)

- **Section 1.2(c) (`main.tex:356`)**: The first-order sentence separating
  $\mathcal{A}_\alpha = \langle \alpha, \le \rangle$ from $\mathcal{A}_\alpha^{\mathrm{ue}}$ for
  limit ordinals $\alpha \ge \omega^2$ is printed as $\exists x\,\forall y\,(Rxy \to Rxy)$, which
  is a tautology on nonempty carriers. The intended sentence expressing existence of a final
  cluster element is $\exists x\,\forall y\, R(y, x)$, formalized as
  `Papers.arxiv_2502_09451.existsGreatestGraphSentence` in `OrdinalFrames.lean`
  (`Papers.arxiv_2502_09451.not_elementarilyEquivalent_ordinalLeRel_ultrafilterExtension`).
- **Example 3.1 (`main.tex:1072`)**: For the directed-triangle sentence
  $\varphi := \exists x\,\exists y\,\exists z\,(R(x, y) \land R(y, z) \land R(x, z))$,
  `main.tex:1072` prints "$\mathcal{A}^{\mathrm{ue}} \not\models \varphi$" in place of the intended
  "$\mathcal{A}^{\mathrm{ue}} \models \varphi$" witnessing $\mathcal{A} \not\equiv
  \mathcal{A}^{\mathrm{ue}}$, formalized in `Counterexamples.lean` as
  `Papers.arxiv_2502_09451.not_ex31Carrier_realize_triangleSentence`,
  `Papers.arxiv_2502_09451.ultrafilter_ex31Carrier_realize_triangleSentence`, and
  `Papers.arxiv_2502_09451.not_ex31Carrier_elementarilyEquivalent_ultrafilter`.

## Source & Attribution

- **Title**: *Notes on ultrafilter extensions of almost bounded structures*
- **Author(s)**: Zalán Molnár
- **Copyright**: Copyright © 2025 Zalán Molnár (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09451 (`arXiv:2502.09451v2`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the definitions, observations, lemmas, propositions, theorems,
corollaries, and counterexamples in `arXiv:2502.09451v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), including a direct proof (via finite filtrations) for limit
ordinals $\alpha \ge \omega^2$ in Section 1.2(c), along with formal counterexamples and repaired
statements for local source discrepancies in Examples 2.16 and 2.23 (see `## Formalization Notes`).

### Shared Library Prerequisite

- [`PaperLib/Logic/Modal/UltrafilterExtension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/Modal/UltrafilterExtension.lean):
  Kripke ultrafilter extensions $R^{\mathrm{ue}}$ on `Ultrafilter W`, modal frame validity and
  frame logics $\Lambda(\mathcal{F})$, invariance under Kripke frame isomorphisms, and
  monotonicity of frame logics under ultrafilter extensions.

### Paper Modules (`Papers.arxiv_2502_09451`)

1. [`BoundedStructures.lean`](Papers/arxiv_2502_09451/BoundedStructures.lean) — Definition 1.1 (`IsBoundedWith`,
   `IsAlmostBoundedWith`, `IsBounded`, `IsAlmostBounded`), edge decomposition $R = S \uplus P$
   (`boundedPart`, `infEdges`), distinguishing sets (`exists_distinguishing_sets`), finite balls
   (`reachBall`, `reachOmega`), and ultrafilter roads (Definition 2.5 and Proposition 2.6:
   `UeRoad`, `UeRoad.eval`, `nonempty_ueRoad_of_reachIn`, `UeRoad.mem_eval`).
2. [`LocalLos.lean`](Papers/arxiv_2502_09451/LocalLos.lean) — De Bruijn–Erdős finite-color compactness
   (`colorable_of_forall_induce`), Observation 2.1 (`observation_ue_refl_iff`), pointed
   $P$-isomorphisms (Definition 2.7: `PointedPBallIso`, `PointedPOmegaIso`), Fact 2.8
   (`fact_local_los_bounded`), and Lemma 2.9 (`lemma_local_los_almost_bounded`).
3. [`CoherentDecomposition.lean`](Papers/arxiv_2502_09451/CoherentDecomposition.lean) — Decomposed language
   $L_{\{S, P, d_w\}_{w \in R_\infty}}$ (`decomposedLang`), structures $\mathcal{A}^\circ$,
   $\mathcal{A}^\flat$, $\mathcal{A}^\sharp$, Proposition 2.2 (`prop_iso_ue`,
   `prop_iso_ultrapower`), Proposition 2.3 (`lem_transfer_ultrapower`, `lem_transfer_ue`), and
   Proposition 2.4 (`prop_transfer`).
4. [`NeighborhoodTypes.lean`](Papers/arxiv_2502_09451/NeighborhoodTypes.lean) — $S$-road formulas $\psi_n$
   (`roadFormula`), ball-isomorphism formulas $\chi_n$ (`ballTypeFormula`), and complete
   neighborhood types $\mathrm{tp}(u)$ (`ballType`, `realize_ballType_iff_nonempty_pointedPOmegaIso`).
5. [`RegularUltrapowers.lean`](Papers/arxiv_2502_09451/RegularUltrapowers.lean) — $\kappa$-regular and
   $\aleph_1$-incomplete ultrafilters (`IsRegularUltrafilter`, `IsAlephOneIncomplete`),
   countable type realization (`IsAlephOneIncomplete.exists_realize_of_countable`), and
   bounded-degree preservation in ultrapowers (`IsBoundedWith.ultrapowerRel_isBoundedWith`).
6. [`ComponentCounting.lean`](Papers/arxiv_2502_09451/ComponentCounting.lean) — Generalized ball formulas
   (`generalBallFormula`, `realize_generalBallFormula_iff`) and neighborhood counting in regular
   ultrapowers (Lemma 2.10: `lemma_26_i`, `lemma_26_ii`, `lemma_26_iii`).
7. [`ElementaryExtensions.lean`](Papers/arxiv_2502_09451/ElementaryExtensions.lean) — Component-swapping automorphisms
   (`swapOmegaComponentEquiv`) and Theorem 2.11 (`thm_almost_bounded`:
   $\mathcal{A} \preceq \mathcal{A}^{\mathrm{ue}} \preceq \mathcal{A}^*$ for $2^\lambda$-regular
   ultrapowers).
8. [`Counterexamples.lean`](Papers/arxiv_2502_09451/Counterexamples.lean) — Proposition 2.12
   (`not_nonempty_elementaryEmbedding_ultrafilter_nat_ultrapower`,
   `not_isElementary_mapGraphEmbedding_natUltrapower`), Proposition 2.14 for Saveliev's
   ultrafilter extension (`not_nonempty_elementaryEmbedding_saveliev_nat_ultrapower`), and
   Example 3.1 (`not_ex31Carrier_elementarilyEquivalent_ultrafilter`).
9. [`DecomposedTranslation.lean`](Papers/arxiv_2502_09451/DecomposedTranslation.lean) — Canonical bijection between
   infinite-degree vertices (`infDegreeNodesEquivOfElementary`) and reindexing of decomposed
   structures (`reindexDecomposedStructure`).
10. [`ElementaryPreservationHelpers.lean`](Papers/arxiv_2502_09451/ElementaryPreservationHelpers.lean) — Preservation
    of $(S, k)$-balls (`map_reachBall_eq`) and non-principal neighborhood realization under
    `Ultrafilter.map`.
11. [`ElementaryPreservation.lean`](Papers/arxiv_2502_09451/ElementaryPreservation.lean) — Theorem 2.15
    (`thm_cor_elementary_same_univ`, `thm_cor_elementary`, `thm_cor_elementary_equiv`:
    $\mathcal{A}_0 \preceq \mathcal{A}_1 \implies \mathcal{A}_0^{\mathrm{ue}} \preceq
    \mathcal{A}_1^{\mathrm{ue}}$ for almost bounded structures).
12. [`ModalNonPreservation.lean`](Papers/arxiv_2502_09451/ModalNonPreservation.lean) — Example 2.16 (Claims 2.17–2.18):
    local frame correspondence of $\mathsf{Alt}_n$ (`altFormula_local_correspondence`) and
    $\varphi$ (`phi_local_correspondence_iff`, `claim_phi_converse_counterexample`,
    `not_forall_local_phi_imp_hasStarStar`), non-preservation of $\mathsf{Alt}_n \vee \varphi$
    under ultrafilter extensions (`claim_alt_or_phi_not_preserved`,
    `exists_concrete_almostBounded_modal_nonpreservation`), and counterexamples to both unguarded
    halves of Claim 2.18 (`claim_alt_or_phi_ue_counterexample_without_disjoint`,
    `claim_alt_or_phi_base_counterexample_infOutDegree_only`).
13. [`DecomposedEquiv.lean`](Papers/arxiv_2502_09451/DecomposedEquiv.lean) — First-order definability translation
    (`decomposedToGraphBoundedFormula`) yielding `exists_decomposed_equiv_of_graph_equiv`.
14. [`PointedBisimulation.lean`](Papers/arxiv_2502_09451/PointedBisimulation.lean) — Surjective finite-support valuation
    bisimulations from pointed $\omega$-neighborhood isomorphisms (`frameLogic_subset_of_pOmegaSystem`).
15. [`ModalLogicsCore.lean`](Papers/arxiv_2502_09451/ModalLogicsCore.lean) — Modal frame-logic equality
    $\Lambda(\mathcal{A}_1^{\mathrm{ue}}) = \Lambda(\mathcal{A}_2^*)$ under decomposed
    elementary equivalence (`frameLogic_ue_eq_ultrapower_of_decomposed_equiv`).
16. [`ModalLogics.lean`](Papers/arxiv_2502_09451/ModalLogics.lean) — Preservation of almost-boundedness under
    ultrafilter extensions (`IsAlmostBoundedWith.ultrafilterExtension`), Theorem 2.19
    (`thm_almost_modal`: $\Lambda(\mathcal{A}^{\mathrm{ue}}) =
    \Lambda((\mathcal{A}^{\mathrm{ue}})^{\mathrm{ue}}) = \Lambda(\mathcal{A}^*)$), and
    Corollary 2.20 (`cor_elem_equiv_modal_logic_eq`).
17. [`OrdinalFrames.lean`](Papers/arxiv_2502_09451/OrdinalFrames.lean) — Section 1.2(c): direct proof via
    finite filtrations that for limit ordinals $\alpha \ge \omega^2$,
    $\mathcal{A}_\alpha \not\equiv \mathcal{A}_\alpha^{\mathrm{ue}}$
    (`not_elementarilyEquivalent_ordinalLeRel_ultrafilterExtension`) and
    $\Lambda(\mathcal{A}_\alpha) = \Lambda(\mathcal{A}_\alpha^{\mathrm{ue}})$
    (`frameLogic_ordinalLeRel_eq_ultrafilterExtension`, specialized at $\alpha = \omega^2$).
18. [`SaturatedUniqueness.lean`](Papers/arxiv_2502_09451/SaturatedUniqueness.lean) — Chang–Keisler uniqueness of
    elementarily equivalent saturated models of equal cardinality
    (`isSaturated_nonempty_equiv_of_elementarilyEquivalent`).
19. [`Saturation.lean`](Papers/arxiv_2502_09451/Saturation.lean) — Theorem 2.21 (`thm_sat_ue`:
    $(2^{2^{\aleph_0}})$-saturation of $\mathcal{A}^{\mathrm{ue}}$; `thm_sat_ultrapower`:
    $(2^\kappa)$-saturation of $\kappa$-regular ultrapowers $\mathcal{A}^*$) and Corollary 2.22
    (`cor_countable_ultrapower_iso`, `cor_countable_ultrapower_iso_of_mk_eq`).
20. [`NeighborhoodCardinality.lean`](Papers/arxiv_2502_09451/NeighborhoodCardinality.lean) — Example 2.23
    (`example_ex2`, `example_ex2_isEmpty_equiv_of_le`, `example_ex2_nonempty_equiv_of_two_pow_eq`,
    `example_ex2_forall_isEmpty_equiv_iff`) and Proposition 2.24 (`prop_3_4_6`,
    `prop_3_4_6_iInf`).
