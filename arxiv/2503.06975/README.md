# Formalization of `arXiv:2503.06975v1`: A Window to the Bruhat Order on the Affine Symmetric Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A window to the Bruhat order on the affine symmetric group*
- **Author(s)**: Salim Rostam
- **Copyright**: Copyright © 2025 Salim Rostam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06975 (`arXiv:2503.06975v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a Lean 4 formalization of all compiled definitions, lemmas, propositions,
theorems, and corollaries in Sections 1–3, the Introduction (Propositions A–B and Theorem C), and
Appendix A of Salim Rostam, *A window to the Bruhat order on the affine symmetric group*
(`arXiv:2503.06975v1`, `main.tex`).

- **Axioms**: Every theorem is proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.
- **Canonical carriers**: Partitions are modeled using `Mathlib`'s `YoungDiagram`; addable/removable
  nodes, cores, rim-hook removals, Maya-set abaci, and charged beta sets reuse `TauCeti` and
  `PaperLib` (`YoungDiagram.IsAddable`, `YoungDiagram.addCell`, `YoungDiagram.IsCorner`,
  `YoungDiagram.erase`, `YoungDiagram.IsCore`, `YoungDiagram.shiftedBetaSet`, `Abacus.IsMayaSet`,
  `YoungDiagram.rimHookCells`, `YoungDiagram.removeRimHook`); the affine symmetric group and
  strong Bruhat order reuse `AlgebraicGeometry.Parahoric.AffinePerm`, `CoxeterMatrix`,
  `CoxeterSystem`, `CoxeterSystem.BruhatLE`, `CoxeterSystem.BruhatPoset`, and
  `CoxeterSystem.minimalCosetRep`.
- **Source discrepancies**: Three local discrepancies in `arXiv:2503.06975v1` (the $i = 0$ lower index
  in Proposition A, the non-cyclic commutation and $e = 2$ braid relations in Section 2.1, and the
  lattice wording in Appendix A's `proposition:lattices`) are documented in
  [Formalization Notes](#formalization-notes) with formal counterexamples and sharp repairs.

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv-2503.06975.lean` | Umbrella | Re-exports all seven modules |
| `Papers/arxiv-2503.06975/AbacusCore.lean` | Section 1 (`main.tex:337-492`) | Addable/removable nodes, abaci, charge, charged residues, `e`-cores |
| `Papers/arxiv-2503.06975/AffineSymmCoxeter.lean` | Section 2.1 (`main.tex:508-556`) | Affine symmetric group, window notation, inversion length, Coxeter system, presentation errata |
| `Papers/arxiv-2503.06975/CoreAction.lean` | Section 2.2 & Prop. A (`main.tex:295-298, 560-646`) | Action on charged `e`-cores, order-preservation lemmas, runner formula, Prop. A erratum and repair |
| `Papers/arxiv-2503.06975/GrassmannianBruhat.lean` | Sections 2.3–2.4 (`main.tex:702-952`) | Affine Grassmannians $\mathrm{GA}^c$, projections $w^{(c)}$, bijection with `e`-cores, Deodhar lifting, Lascoux's theorem |
| `Papers/arxiv-2503.06975/BruhatWindowAbacus.lean` | Sections 3.1–3.2 & Prop. B (`main.tex:302-304, 958-1195`) | Deodhar product criterion, Bruhat order on $\widetilde{\mathfrak{S}}_e$, inductive abacus procedure |
| `Papers/arxiv-2503.06975/RimHookProcedure.lean` | Section 3.3 & Thm. C (`main.tex:308-319, 1217-1352`) | First-column deletion, rim-hook abacus dictionary, main inductive partition procedure |
| `Papers/arxiv-2503.06975/MultiCoreAppendix.lean` | Appendix A (`main.tex:1446-1590`) | Jacon--Lecouvey $(e, \underline{\mathsf{c}})$-cores, diagonal action, left-descent criterion, bijection, poset isomorphism repair, non-lattice disproofs |

## Main Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2503_06975`.

- **Section 1 (Partitions, abaci, cores)**:
  - `lemma:rem_add_inodes_inclusion` (`main.tex:369-376`): `isCorner_of_le_of_isCorner`, `mem_or_isAddable_of_le_of_isAddable`
  - `definition:abacus` (`main.tex:388-391`): `PaperIsAbacus`, `paperIsAbacus_iff_isMayaSet`
  - `lemma:inodes_abacus` (`main.tex:446-449`): `isAddable_iff_abacus`, `isCorner_iff_abacus`
  - `proposition:add_inode_abacus` (`main.tex:454-461`): `hasAddableRes_iff_abacus`, `hasRemovableRes_iff_abacus`
  - `definition:core` (`main.tex:466-469`): `isCore_iff_shiftedBetaSet_sub_mem`
  - `proposition:cores_AR` (`main.tex:475-478`): `not_hasAddableRes_and_hasRemovableRes`
- **Section 2 (Affine symmetric group, action on cores, affine Grassmannians, Lascoux's theorem)**:
  - Coxeter system (`main.tex:515-528`): `affineCoxeterMatrix`, `affCoxeterSystem` (errata in `coxeterPresentation_comm_counterexample`, `coxeterPresentation_braid_two_counterexample`, `coxeterPresentation_two_infinite_order`)
  - `lemma:w(i)_congr` (`main.tex:530-533`): `window_zmod_injective`, `windowNotation`
  - `lemma:length(ws_i)` (`main.tex:550-556`): `isRightDescent_affCoxeterSystem_iff`, `length_mul_simple_lt_iff`
  - `lemma:action_si_inclusion` (`main.tex:591-597`): `affAct_simple_le_iff_of_not_hasAddableRes`, `affAct_simple_le_iff_of_not_hasRemovableRes`
  - `lemma:mixed` (`main.tex:612-618`): `affAct_simple_le_left_iff`
  - `proposition:abacus_w` (`main.tex:628-634`) & `propositionintro` (`main.tex:295-298`): `shiftedBetaSet_affAct_bot`, `shiftedBetaSet_affAct_bot_Icc`, `propositionIntro_repaired` (counterexample in `propositionIntro_counterexample`, `propositionIntro_ne`)
  - `definition:GA`, `lemma:GA_reduced_expression`, `lemma:siw_GA` (`main.tex:708-731`): `GA`, `mem_GA_iff_wordProd_last`, `mem_GA_simple_mul`
  - `proposition:representative`, `definion:w^c`, `proposition:action_w_wcharge`, `proposition:charact_GA` (`main.tex:740-768`): `existsUnique_minimalCosetRep_mul`, `projGA`, `affAct_eq_affAct_projGA`, `mem_GA_iff_strictMono`
  - `proposition:addable_node_siw`, `corollary:GA_cores_bij`, `proposition:removable_node_siw` (`main.tex:801-876`): `hasAddableRes_affAct_bot_iff`, `gaEquivCore`, `affAct_bot_bijective_on_GA`, `hasRemovableRes_affAct_bot_iff`
  - `lemma:deodhar`, `theorem:lascoux` (`main.tex:899-915`): `deodhar_lifting_bruhatLE`, `lascoux_bruhatLE_iff`
- **Section 3 (Strong Bruhat order on $\widetilde{\mathfrak{S}}_e$ and inductive procedures)**:
  - `proposition:deodhar_Ji`, `corollary:lascoux_whole` (`main.tex:967-981`): `deodhar_minimalCosetRep_bruhatLE_iff`, `affCoxeter_minimalCosetRep_bruhatLE_iff`, `bruhatLE_iff_forall_affAct_le`
  - `definition:procedure`, `proposition:procedure_grassmannian`, `proposition:procedure`, Proposition B (`main.tex:302-304, 996-1183`): `abacusWindowSeq`, `abacusProcedure`, `gaAbacusRec_of_isCore`, `gaAbacusRec_of_abacus_isCore`, `shiftedBetaSet_affAct_bot_eq_abacusWindowSeq`, `shiftedBetaSet_affAct_bot_eq_abacusProcedure`
  - `lemma:procedure_two_moves` (`main.tex:1222-1229`): `procedure_two_moves`
  - `lemma:number_nodes_rimhook_first_column` (`main.tex:1274-1277`): `colLen_removeRimHook_add_card_colZero`
  - `proposition:remove_hook_abacus` (`main.tex:1287-1294`): `shiftedBetaSet_removeRimHook`, `exists_removeRimHook_of_abacus_move`, `exists_rimHook_iff_abacus`
  - `lemma:move_leftmost` (`main.tex:1302-1305`): `card_rimHookCells_colZero_eq_one_iff`
  - `theorem:procedure_partitions` & `theoremintro` (Theorem C, `main.tex:308-319, 1325-1336`): `theorem_procedure_partitions`, `dropFirstCol_eq_affAct_of_isMin_addedRimHook`
- **Appendix A (Generalised cores of Jacon--Lecouvey)**:
  - Definition & note (`main.tex:1451-1459`): `IsMultiCore`, `isMultiCore_iff_chain`, `isCore_of_isMultiCore`
  - `lemma:mempty_escore` (`main.tex:1461-1464`): `isMultiCore_bot`, `isMultiCore_bot_of_endpoints`
  - Diagonal action (`main.tex:1473-1475`): `multiAffAct`, `isMultiCore_multiAffAct`, `multiCoreMulAction`
  - `lemma:addable_noremovable_escores` (`main.tex:1484-1491`): `not_hasRemovableRes_of_multiHasAddableRes`, `not_hasAddableRes_of_multiHasRemovableRes`, `not_multiHasAddableRes_and_multiHasRemovableRes`
  - `proposition:length_addable` (`main.tex:1521-1531`): `length_simple_mul_lt_iff_multiHasRemovableRes`, `length_lt_simple_mul_iff_multiHasAddableRes`, `multiHasAddableRes_or_multiHasRemovableRes`
  - Bijection corollary (`main.tex:1571-1573`): `multiAffAct_bot_bijective`, `affEquivMultiCore`
  - `proposition:lattices` (`main.tex:1585-1589`): poset isomorphism repair in `affOrderIsoMultiCore`, `affEquivMultiCore_le_iff`; non-lattice disproofs in `not_exists_isLUB_bruhat_simples`, `not_exists_isGLB_bruhat_simples`, `not_exists_isLUB_multiCore_simples`, `not_exists_isGLB_multiCore_simples`, `not_exists_lattice_bruhatPoset`, `not_exists_lattice_bruhatPartialOrder`, `not_exists_lattice_multiCore`

## Formalization Notes

This document records verified discrepancies found in the compiled LaTeX source
(`main.tex`, `arXiv:2503.06975v1`) of Salim Rostam,
*A window to the Bruhat order on the affine symmetric group*, together with formal
counterexamples (proved under standard Lean axioms) and the corresponding repairs used in
`Papers/arxiv-2503.06975/`.

### 1. Introductory Abacus Formula (`propositionintro`, `main.tex:295-298`)

- **Compiled statement (`arXiv:2503.06975v1`, `main.tex:295-298`)**:
  $$A_0 = \bigsqcup_{i = 0}^{e-1} \bigl(w(i) + e\mathbb{Z}_{< 0}\bigr).$$
- **Discrepancy**: The index range $i \in \{0, \dots, e-1\}$ shifts the abacus down by one
  position relative to the paper's definition of the $0$-charged abacus of $\emptyset_0$ as
  $\mathbb{Z}_{\le 0}$ (`main.tex:418-420`) and relative to Proposition `proposition:abacus_w`
  (`main.tex:628-634`), which correctly indexes by $i \in \{1, \dots, e\}$. For the identity
  element $w = 1$ and any $e \ge 2$, the $0$-charged abacus of $1 \cdot \emptyset_0 = \emptyset_0$
  is $\mathbb{Z}_{\le 0}$, which contains $0$, whereas
  $\bigsqcup_{i = 0}^{e-1} (i + e\mathbb{Z}_{< 0}) = \mathbb{Z}_{< 0}$ does not contain $0$.
- **Formal counterexamples** (in `Papers/arxiv-2503.06975/CoreAction.lean`):
  - `Papers.arxiv_2503_06975.propositionIntro_counterexample`
  - `Papers.arxiv_2503_06975.propositionIntro_ne`
- **Repair**: Replace the index range $\{0, \dots, e-1\}$ by $\{1, \dots, e\}$ (matching
  `proposition:abacus_w` at $\mathsf{c} = 0$):
  $$A_0 = \bigsqcup_{i = 1}^{e} \bigl(w(i) + e\mathbb{Z}_{< 0}\bigr).$$
  Formalized in `Papers.arxiv_2503_06975.propositionIntro_repaired` and
  `Papers.arxiv_2503_06975.pairwiseDisjoint_propositionIntro_repaired`.

### 2. Coxeter Presentation of $\widetilde{\mathfrak{S}}_e$ (`main.tex:515-522`)

- **Compiled statement (`arXiv:2503.06975v1`, `main.tex:515-522`)**: Under the paper's standing
  assumption $e \ge 2$, the defining relations of $\widetilde{\mathfrak{S}}_e$ on generators
  $s_0, \dots, s_{e-1}$ are stated as:
  $$s_i^2 = 1, \qquad s_i s_j = s_j s_i \text{ for } |i - j| \ge 2, \qquad s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}$$
  (with indices modulo $e$ in the third relation).
- **Discrepancy**:
  1. For every $e \ge 3$, the non-cyclic condition $|i - j| \ge 2$ includes the pair
     $(i, j) = (0, e - 1)$, which is adjacent modulo $e$; the corresponding affine permutations
     do not commute ($s_0 s_{e-1} \ne s_{e-1} s_0$). The commutation relation requires cyclic
     non-adjacency ($i - j \not\equiv \pm 1 \pmod e$).
  2. For $e = 2$, the affine symmetric group $\widetilde{\mathfrak{S}}_2$ is the infinite
     dihedral group generated by $s_0, s_1$: $s_0 s_1$ has infinite order and
     $s_0 s_1 s_0 \ne s_1 s_0 s_1$. Thus the braid relation holds only for $e \ge 3$.
- **Formal counterexamples** (in `Papers/arxiv-2503.06975/AffineSymmCoxeter.lean`):
  - `Papers.arxiv_2503_06975.coxeterPresentation_comm_counterexample` (all $e \ge 3$)
  - `Papers.arxiv_2503_06975.coxeterPresentation_braid_two_counterexample` ($e = 2$)
  - `Papers.arxiv_2503_06975.coxeterPresentation_two_infinite_order` ($e = 2$)
- **Repair**: Use the standard affine type $\widetilde{A}_{e-1}$ Coxeter matrix: $m(i, i) = 1$;
  for $e = 2$ and $i \ne j$, $m(i, j) = \infty$ (encoded as `0` in `CoxeterMatrix`); for
  $e \ge 3$, $m(i, j) = 3$ when $i - j \equiv \pm 1 \pmod e$ and $m(i, j) = 2$ otherwise.
  Formalized in `Papers.arxiv_2503_06975.affineCoxeterMatrix` and
  `Papers.arxiv_2503_06975.affCoxeterSystem`.

### 3. Lattice Claim in `proposition:lattices` (`main.tex:1585-1589`, `main.tex:324`)

- **Compiled statement (`arXiv:2503.06975v1`, `main.tex:1585-1589`)**:
  "Recall that $\underline{\mathsf{c}} = (0, 1, \dots, e-1)$. The lattice $\widetilde{\mathfrak{S}}_e$
  for the Bruhat order is isomorphic to the lattice of $(e, \underline{\mathsf{c}})$-cores for the
  order given by the inclusions of multi-Young diagrams."
- **Discrepancy**: For every $e \ge 2$, the strong Bruhat order on $\widetilde{\mathfrak{S}}_e$
  is a partially ordered set, not a lattice (neither a join-semilattice nor a meet-semilattice).
  Specifically, the simple reflections $s_0$ and $s_1$ satisfy $s_0 s_1 \ne s_1 s_0$, and both
  $s_0 s_1$ and $s_1 s_0$ have length $2$ and lie above both $s_0$ and $s_1$. Any common upper
  bound $u$ below both $s_0 s_1$ and $s_1 s_0$ would have length $2$ and therefore equal both
  $s_0 s_1$ and $s_1 s_0$, a contradiction. Hence $\{s_0, s_1\}$ has no least upper bound and
  $\{s_0 s_1, s_1 s_0\}$ has no greatest lower bound in $(\widetilde{\mathfrak{S}}_e, \le)$.
  Transporting via the order isomorphism, the poset of $(e, (0, \dots, e-1))$-cores under
  componentwise Young diagram inclusion likewise lacks joins and meets and admits no compatible
  lattice structure for any $e \ge 2$.
- **Formal counterexamples** (in `Papers/arxiv-2503.06975/MultiCoreAppendix.lean`):
  - `Papers.arxiv_2503_06975.affSimple_zero_mul_one_ne_one_mul_zero`
  - `Papers.arxiv_2503_06975.not_exists_isLUB_bruhat_simples`
  - `Papers.arxiv_2503_06975.not_exists_isGLB_bruhat_simples`
  - `Papers.arxiv_2503_06975.not_exists_isLUB_multiCore_simples`
  - `Papers.arxiv_2503_06975.not_exists_isGLB_multiCore_simples`
  - `Papers.arxiv_2503_06975.not_exists_lattice_bruhatPoset`
  - `Papers.arxiv_2503_06975.not_exists_lattice_bruhatPartialOrder`
  - `Papers.arxiv_2503_06975.not_exists_lattice_multiCore`
- **Repair**: State the result as an isomorphism of partially ordered sets (`OrderIso`) between
  $(\widetilde{\mathfrak{S}}_e, \le_{\mathrm{Bruhat}})$ and the poset of
  $(e, (0, \dots, e-1))$-cores ordered by componentwise Young diagram inclusion. Formalized in
  `Papers.arxiv_2503_06975.affOrderIsoMultiCore` and
  `Papers.arxiv_2503_06975.affEquivMultiCore_le_iff`.
