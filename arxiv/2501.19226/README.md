# What is Connectivity? (`arXiv:2501.19226`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *What is Connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and
Bernardus A. Wessels (`arXiv:2501.19226`), inside `namespace Papers.arxiv_2501_19226` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies and typographical notes encountered while
formalizing *What is Connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and Bernardus A.
Wessels (`arXiv:2501.19226`, `main.tex`, DOI:
`10.1007/s10485-025-09840-0`). Every item below is accompanied by a machine-checked counterexample
to the literal wording on canonical carriers inside `namespace Papers.arxiv_2501_19226`, together
with the sharp intended formulation proved under standard Lean axioms.

---

### 1. Section 2, Example `\label{exaG}` (`main.tex`, lines 415–421) — Condition `(i)` on `y = x`

- **Source text (`main.tex`, line 417):** For a finite poset $X$, condition `(i)` of the four-way
  equivalence reads:
  > *(i) For every element $x$ of $X$ there is exactly one element $y$ of $X$ such that
  > $x \leqslant y$ and $\{z \mid x < z < y\} = \varnothing$.*
- **Note and counterexample (`TypicalConnectivity.lean`):** For every $x \in X$, taking $y = x$
  always satisfies $x \leqslant x$ and $\{z \mid x < z < x\} = \varnothing$, while any upper cover
  $x \lessdot z$ supplies a second distinct witness $y = z$. Consequently, the literal wording of
  `(i)` holds on a finite poset $X$ if and only if $X$ is an antichain
  (`forall_existsUnique_le_Ioo_eq_empty_iff_forall_le_eq`). On the two-element chain `Bool`
  (`false < true`), conditions `(ii)`, `(iii)`, and `(iv)` hold whereas literal `(i)` fails at
  `x = false` (`bool_ici_isChain_and_not_literal_exaG_i`).
- **Amended formulation (`TypicalConnectivity.lean`):** Requiring each element $x$ to have at most
  one upper cover (`∀ x : X, Subsingleton {y : X // x ⋖ y}`, equivalently
  `∀ x : X, ∃! y : X, (IsMax x ∧ y = x) ∨ x ⋖ y`, `forall_existsUnique_max_or_covBy_iff_forall_subsingleton_covBy`)
  restores the four-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` on all finite posets
  (`downwardRootedForest_tfae`).

---

### 2. Section 3, Example `\label{exaJ}` (`main.tex`, lines 620–637) — `k`-Connected Subsets of Size `≤ k`

- **Source text (`main.tex`, lines 621 & 636):** Line 621 defines a connected subset of a graph to
  be $k$-connected *"if it remains connected (and hence nonempty) after removing up to $k - 1$
  vertices"*, and line 636 states that in the 7-vertex double-diamond graph *"there are two
  $2$-connected sets: the two diamonds."*
- **Note and counterexample (`KConnectedGraphExample.lean`):** Without the standard graph-theoretic
  cardinality guard $|C| > k$ (e.g., Diestel), deleting one vertex from any adjacent pair $\{u, v\}$
  leaves a singleton, which is nonempty and connected; hence every 2-element edge subset $\{u, v\}$
  also satisfies the literal $k = 2$ deletion condition (`isKVertexConnected_two_pair_of_adj`).
- **Amended formulation (`KConnectedGraphExample.lean`):** Both the connectivity-lattice property
  and the failure of `(CL0)` and `(CL1)` on the double-diamond graph hold directly for the literal
  deletion predicate `IsKVertexConnected` (`isConnectivity_setOf_isKVertexConnected`,
  `not_isCl0_setOf_isKVertexConnected`, `not_isCl1_isKVertexConnected_two_doubleDiamondGraph`).
  Adding the cardinality guard `2 < S.card` isolates `{leftDiamond, rightDiamond}` as the exact set
  of $2$-connected subsets (`setOf_isKVertexConnected_two_doubleDiamondGraph_card_gt_two`).

---

### 3. Section 3, Join-Closure `Σ C` (`main.tex`, lines 746–747) — Unconditional `(CL1)` on `(Σ C, C)`

- **Source text (`main.tex`, lines 746–747):** For a subset $\mathcal{C} \subseteq L$ of a complete
  lattice $L$ and $\Sigma\mathcal{C}$ the complete lattice of joins of subsets of $\mathcal{C}$ in
  $L$, the third bullet states:
  > *`(CL2)` and hence `(CL1½)` and `(CL1)` will always hold for $(\Sigma\mathcal{C}, \mathcal{C})$
  > and so, the pair $(L, \mathcal{C})$ is a connectivity lattice with $0 \neq \mathcal{C}$ if and
  > only if $(\Sigma\mathcal{C}, \mathcal{C})$ is a Serra connectivity lattice.*
- **Note and counterexample (`GeneralConnectivity.lean`):** Conditions `(CL2)` and `(CL1½)` hold
  unconditionally for `(sigmaSpan C, sigmaSpanConn C)` (`isCl2_sigmaSpanConn`,
  `isCl1Half_sigmaSpanConn`), whereas Theorem `\label{thmS}` deduces `(CL1)` from `(CL1½)` only
  when $\mathcal{C}$ is a connectivity (`IsConnectivity.isCl1_sigmaSpanConn`). For an arbitrary
  subset $\mathcal{C} \subseteq L$, `(CL1)` need not hold on $(\Sigma\mathcal{C}, \mathcal{C})$: in
  the six-element complete lattice `SixElemPreconnLattice` with hollow-node subset
  `hollowSet = {.n2, .n3, .n4, .n6}`, one has `sigmaSpan hollowSet = Set.univ`
  (`sigmaSpan_hollowSet`), while `{.n3, .n4}` has lower bound `.n2 ≠ ⊥` and join `.n5 ∉ hollowSet`,
  refuting `IsCl1 (sigmaSpanConn hollowSet)` (`not_isCl1_sigmaSpanConn_hollowSet`). (Also on line
  747, `$0 \neq \mathcal{C}$` is a typographical slip for `$0 \notin \mathcal{C}$`.)
- **Amended formulation (`GeneralConnectivity.lean`):** Under `IsConnectivity C`, `(CL1)` holds for
  `sigmaSpanConn C` (`IsConnectivity.isCl1_sigmaSpanConn`), and because both sides of the
  concluding equivalence entail `IsConnectivity C`, the equivalence `(IsConnectivity C ∧ ⊥ ∉ C) ↔
  IsSerraConnectivity (sigmaSpanConn C)` holds unconditionally
  (`isConnectivity_and_bot_notMem_iff_isSerraConnectivity_sigmaSpanConn`).

---

### 4. Section 4, Product Lattice Example (`main.tex`, lines 838–839) — Totally Disconnected Hausdorff Spaces

- **Source text (`main.tex`, lines 838–839):**
  > *This means that the product of the lattice of closed sets of a non-discrete Hausdorff space
  > (Example `\ref{exaE}`) and of $M_3$ or $N_5$ (Example `\ref{exaF}`) gives a lattice in which
  > `(E1–4)` are all different.*
- **Note and counterexample (`ElementConditions.lean`):** When $X = \mathbb{Q}$ with the Euclidean
  topology, $X$ is Hausdorff and non-discrete, yet totally disconnected, so its non-empty connected
  closed subsets are singletons (`(E1)`, `(E2)`, and `(E3)` all coincide on $\mathrm{Closeds}(\mathbb{Q})$).
  Because `(E2)` and `(E3)` also select the same elements in both $M_3$ and $N_5$, conditions `(E2)`
  and `(E3)` coincide in $\mathrm{Closeds}(\mathbb{Q}) \times M_3$ and
  $\mathrm{Closeds}(\mathbb{Q}) \times N_5$
  (`closeds_rat_prod_diamondM3_setOf_isCondE2_eq_setOf_isCondE3`,
  `closeds_rat_prod_pentagonN5_setOf_isCondE2_eq_setOf_isCondE3`,
  `exists_nonDiscrete_t2Space_closeds_prod_condE2_eq_condE3`).
- **Amended formulation (`ElementConditions.lean`):** For any $T_1$ (in particular Hausdorff)
  topological space $X$, the four subsets cut out by `(E1)`–`(E4)` in
  $\mathrm{Closeds}(X) \times M_3$ (or $\mathrm{Closeds}(X) \times N_5$) are pairwise distinct if
  and only if $X$ admits a connected closed subset that is not a subsingleton
  (`closeds_prod_diamondM3_condE_pairwise_ne_iff`, `closeds_prod_pentagonN5_condE_pairwise_ne_iff`),
  instantiated unconditionally on $X = \mathbb{R}$ (`closeds_real_prod_diamondM3_condE_pairwise_ne`,
  `closeds_real_prod_pentagonN5_condE_pairwise_ne`).

---

### 5. Section 4, Theorem `\label{thmX}` (`main.tex`, lines 917–926) — Atomistic vs. Atomic Complete Lattices

- **Source text (`main.tex`, lines 915–926):** Line 915 discusses complete lattices in which
  *"every element is a join of atoms"*, and Theorem `\label{thmX}` (line 917) states that *"For an
  atomic complete lattice $L$"*, `(i)` $L$ is an absolute connectivity lattice, `(ii)` absolutely
  connected elements in $L$ coincide with atoms, and `(iii)` $L$ is a Boolean algebra are
  equivalent.
- **Note and counterexample (`AtomicDivisibilityExamples.lean`):** In standard order-theoretic
  terminology (e.g., Picado–Pultr `\cite{picado_pultr_2012}`, Mathlib's `IsAtomic`), a lattice is
  *atomic* when every non-bottom element lies above an atom, whereas a lattice in which every
  element is a join of atoms is *atomistic* (`IsAtomistic`). Under the weaker hypothesis
  `IsAtomic L` alone, the 3-element chain `Fin 3` (`0 < 1 < 2`) is an atomic complete lattice and
  an absolute connectivity lattice (`absolutelyConnectedSet (Fin 3) = {1, 2}`), yet `2` is
  absolutely connected without being an atom and `Fin 3` admits no Boolean algebra structure
  (`fin_three_isAtomic_and_isAbsoluteConnectivity_not_atoms_not_booleanAlgebra`).
- **Amended formulation (`AtomicDivisibilityExamples.lean`):** Under `IsAtomistic L` (matching line
  915's join-of-atoms condition), `(i)`, `(ii)`, and `(iii)` — together with complete atomic
  Boolean algebra structure — are equivalent (`isAtomistic_absoluteConnectivity_tfae`); moreover,
  under `IsAtomic L`, `(iii)` still implies `IsAtomistic L` and hence `(i)` and `(ii)`
  (`isAtomistic_of_isAtomic_of_booleanAlgebra`).

---

### 6. Section 5, "Taxonomy of connectivity" (`main.tex`, line 1006) — Omission of "not"

- **Source text (`main.tex`, line 1006):**
  > *every taxonomic group that does come with a reference to an example is the union of the
  > taxonomic groups below it.*
- **Note and counterexample (`TaxonomyAdjunctions.lean`):** As explained in the caption of Figure
  `\label{figA}` (line 991), example labels mark taxonomic groups containing an example that does
  *not* fall into any strictly lower group, so line 1006 omits the word *"not"*. Indeed,
  `TaxonomyClass.absolute` carries example references in Figure `\label{figA}` and holds on
  `(Bool, {true})`, whereas its sole strictly lower group `TaxonomyClass.empty` is empty
  (`absolute_matches_singleton_true_bool_and_not_exists_lt`).
- **Amended formulation (`TaxonomyAdjunctions.lean`):** Every taxonomic group in Figure
  `\label{figA}` that does *not* carry an example reference (`connectivity`, `wellFounded`,
  `saturated`, and `empty`) is the exact union of the taxonomic groups strictly below it
  (`TaxonomyClass.matches_iff_exists_lt_of_unlabelled`).

---

### 7. Section 5, "Higher connectivity" (`main.tex`, lines 1064–1071) — Connected Multicolimits vs. Single Local Joins

- **Source text (`main.tex`, lines 1064–1071):** Specializing Börger (1989), Theorem 1.2 to a
  subset $\mathcal{C}$ of a poset $P$, line 1064 states that `(i)`, `(ii)`, and `(iii)` are
  equivalent *"when every connected subset $X$ of $P$ having an upper bound has a local join"* (with
  typographical $\mathcal{A}$ and $P$ in place of $\mathcal{C}$ on lines 1068–1070).
- **Note and counterexample (`HigherConnectivity.lean`):** Requiring only *some* local join for
  each bounded-above connected subset (`∀ X, IsOrderConnected X → BddAbove X → ∃ x, IsLocalJoin X x`)
  does not yield `(ii) ⇒ (i)` or `(iii) ⇒ (i)`. In the seven-element poset `SevenElemLocalJoinPoset`,
  every nonempty bounded-above subset admits a local join
  (`sevenElemLocalJoinPoset_forall_bddAbove_exists_isLocalJoin`), and `subC = {.p0, .a1, .a2, .x1}`
  satisfies both `(ii)` and `(iii)` while failing multicoreflectivity `(i)`
  (`exists_poset_has_localJoin_and_closed_not_multicoreflective`), because `{.p0, .a1, .a2}` has a
  maximal local join `.x1` incomparable with its upper bound `.py` and no local join below `.py`.
- **Amended formulation (`HigherConnectivity.lean`):** Unconditionally on any poset $P$,
  `(i) ⇒ (ii) ⇒ (iii)` holds (`IsMulticoreflective.isSinkOrthogonallyClosed`,
  `IsSinkOrthogonallyClosed.isLocalJoinClosedConnected`). Specializing Börger's connected
  *multicolimits* faithfully to posets requires a local join of $X$ below *every* upper bound $y$
  of $X$ (`HasConnectedMulticolimits P`, equivalently `∀ y : P, IsChainmail (Set.Iic y)`,
  `hasConnectedMulticolimits_iff_forall_Iic_isChainmail`), under which `(i) ↔ (ii) ↔ (iii)` holds
  (`borger_poset_tfae`).

## Source & Attribution

- **Title**: *What is Connectivity?*
- **Author(s)**: Jean F. Du Plessis, Zurab Janelidze, Bernardus A. Wessels
- **Copyright**: Copyright © 2025 Jean F. Du Plessis, Zurab Janelidze, Bernardus A. Wessels (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19226 (`arXiv:2501.19226v2`); DOI: https://doi.org/10.1007/s10485-025-09840-0; Appl Categor Struct 34, 18 (2026) (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero custom axioms, zero `megatheorem` dependencies, and zero unproved
  conjecture or preprint hypotheses.
- **Shared library prerequisites**: Built on `Mathlib` (order theory, frames, complete atomic
  Boolean algebras, general topology, simple graphs, hypergraphs, and category theory) together
  with `PaperLib.Order.CompleteLattice.Divisibility` (`Nat.DvdOrder` for the natural-number
  divisibility complete lattice), `PaperLib.Combinatorics.SimpleGraph.RootedTree`,
  `PaperLib.Order.CompleteLattice.CompleteIrreducible`,
  `PaperLib.Order.FreeLattice.Projective` (`Lattice.DiamondM3`), and
  `PaperLib.Order.Lattice.IteratedOrdinalSum`.
- **Non-theorem computational figure/table boundary**: Every definition, theorem, corollary,
  mathematical example, Hasse-diagram witness, taxonomic classification, and categorical adjunction
  in `main.tex` is formalized. The sole non-theorem item outside
  scope is the computer-generated visual catalog and logarithmic OEIS count plot/table of connected
  chainmails up to `n = 10` in Section 1 (Figures `\label{fig:chainmail_table}` and
  `\label{tab:chml_counts}`, OEIS A374073).
- **Formalization notes and statement discrepancies**: Minor statement discrepancies and
  typographical notes in the source preprint (each accompanied by a compiling counterexample and
  adjusted formulation) are documented in `## Formalization Notes`; in addition, Example `\label{exaY}`
  (`WithTop L`) records the tacit `[Nontrivial L]` assumption excluding the one-element lattice
  (`isWellFoundedConnectivity_withTopLift_iff_nontrivial`).

## Module Map

| Module | Lines | Mathematical Content (`main.tex`) |
|:--- | ---: |:--- |
| `Papers/arxiv_2501_19226.lean` | 109 | Top-level umbrella re-exporting all paper modules. |
| `Papers/arxiv_2501_19226/Defs.lean` | 1,332 | Foundational definitions: mails, chainmails, exteriors `Exterior`, `(CS0)`–`(CS2')`, `(CL0)`–`(CL3)`, `(E1)`–`(E4)`, categories `JLat`/`Chm`/`Con`, poset sinks/local joins, and finite witness carriers (`DiamondM3`, `PentagonN5`, `SevenElemChainmail`, `SixElemPreconnLattice`, `SevenElemLocalJoinPoset`). |
| `Papers/arxiv_2501_19226/Chainmails.lean` | 1,305 | Section 1: mail and order-connected characterizations of chainmails, principal upper-set completeness, graph/hypergraph/topological/path chainmails, component decomposition, subchainmails, and exteriors `𝓓(Γ)`. |
| `Papers/arxiv_2501_19226/TypicalConnectivity.lean` | 1,321 | Section 2: Börger connectivity spaces, downward-growing rooted-forest posets, non-representability of `SevenElemChainmail`, Serra connections and `(CL1')`, typical connectivity, and Galois characterizations. |
| `Papers/arxiv_2501_19226/GeneralConnectivity.lean` | 1,150 | Section 3 (general theory): `connComponents`, `connKernel`, subchainmail Galois characterization, unique component dominance, kernel connectivities, `(CL1)` characterization, saturated/well-founded/degenerate/Serra/separated/absolute connectivities, and join-closures `Σ C` (`sigmaSpan`). |
| `Papers/arxiv_2501_19226/PreconnectivityExamples.lean` | 641 | Section 3 examples: hollow nodes in `SixElemPreconnLattice`, closed rectangles in `[0, 1] × [0, 1]`, antichain connectivities, open-set kernel connectivities, and singleton-complement connectivities. |
| `Papers/arxiv_2501_19226/KConnectedGraphExample.lean` | 460 | Section 3 example: `k`-vertex-connected graph subsets (`IsKVertexConnected`) and failure of `(CL0)` and `(CL1)` on `doubleDiamondGraph`. |
| `Papers/arxiv_2501_19226/TaxonomicExamples.lean` | 840 | Section 3 examples: `WithTop L` extensions, topological connected subsets, principal lower sets of rooted forests, and separated/well-founded antichains (`diamondM3WithTopAtoms`). |
| `Papers/arxiv_2501_19226/ElementConditions.lean` | 1,245 | Section 4 (Part I): implication diamond for `(E1)`–`(E4)` and join-primality/irreducibility bridges, equivalence in frames, closed-set lattices, `M₃` and `N₅`, and product lattices `Closeds X × M₃` / `Closeds X × N₅`. |
| `Papers/arxiv_2501_19226/AbsoluteConnectivity.lean` | 1,200 | Section 4 (Part II): typical connectivity of `absolutelyConnectedSet L`, Serra containment and characterization of absolute connectivity, locally connected frames and spaces, equivalence of `(E1)`–`(E4)` in absolute connectivity lattices, closed-set absolute connectivity, chainmail exteriors, isomorphism-class bijection, and universal Galois characterization of connectivities. |
| `Papers/arxiv_2501_19226/AtomicDivisibilityExamples.lean` | 891 | Section 4 (Part III): typical connectivity of `(E1)` elements, natural-number divisibility lattice `Nat.DvdOrder`, totally mail-disconnected chainmails and complete atomic Boolean algebras, atomistic complete lattices, non-distributive 11-element exterior `Exterior SevenElemChainmail` (`\label{exaAA}`, Figure `\label{figB}`), and adjoined-bottom lattices `WithBot L`. |
| `Papers/arxiv_2501_19226/TaxonomyAdjunctions.lean` | 949 | Figure `\label{figA}` and Section 5.1: 15-element complete lattice `TaxonomyClass`, meet-to-intersection theorem, dual connectivity of taxonomic extensions, internal union decompositions, ten connectivity adjunction characterizations, and separation witnesses. |
| `Papers/arxiv_2501_19226/ConnectivityCategories.lean` | 883 | Section 5.2–5.4: projections `π₁`, `π₂`, functors `Δ`, `𝓓`, adjunctions `π₁ ⊣ Δ` and `𝓓 ⊣ π₂`, categorical equivalence `AbsCon ≌ Chm` recovering `\label{corA}`, atom chainmails of complete atomic Boolean algebras, and connectivity posets inside chainmail exteriors. |
| `Papers/arxiv_2501_19226/HigherConnectivity.lean` | 918 | Section 5.5: poset sinks, sink orthogonality, multicoreflectivity, local joins, `SevenElemLocalJoinPoset` counterexample, and Börger's multicoreflectivity equivalence under `HasConnectedMulticolimits`. |

## Highlighted Results

- **Chainmail characterizations & exterior completeness (`Chainmails.lean`):**
  `isChainmail_iff_forall_isMail_exists_isLUB`,
  `isChainmail_iff_forall_isOrderConnected_exists_isLUB`,
  `isChainmail_iff_forall_ici_completeLattice`,
  `exteriorOrderIsoLowerSubchainmail`, `exterior_completeLattice_iff_isChainmail`.
- **Galois characterizations of typical & general connectivity (`TypicalConnectivity.lean`, `GeneralConnectivity.lean`):**
  `isTypicalConnectivity_iff_exists_galoisConnection`,
  `exists_galoisConnection_connAdjLeft_iff_isConnectivity`,
  `isConnectivity_iff_forall_existsUnique_connComponents`, `isKernelConnectivity_tfae`,
  `IsWellFoundedConnectivity.isTypicalConnectivity_iff_not_isKernelConnectivity`,
  `isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity`.
- **Frames, absolute connectivity & chainmail duality (`ElementConditions.lean`, `AbsoluteConnectivity.lean`, `AtomicDivisibilityExamples.lean`):**
  `frame_condE_tfae`, `absolutelyConnectedSet_isTypicalConnectivity`,
  `isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_forall_sSup`,
  `isLocallyConnectedFrame_opens_iff_locallyConnectedSpace`,
  `IsAbsoluteConnectivity.condE_tfae`, `exterior_isAbsoluteConnectivity`,
  `absConLatIsoEquivChmIso`, `isConnectivity_iff_exists_isAbsoluteConnectivity_galoisConnection`,
  `dvdOrder_isSerraConnectivity_setOf_isCondE1`, `isAtomistic_absoluteConnectivity_tfae`.
- **Taxonomy, categorical adjunctions & higher connectivity (`TaxonomyAdjunctions.lean`, `ConnectivityCategories.lean`, `HigherConnectivity.lean`):**
  `TaxonomyClass.matches_sInf_iff_of_isPreconnectivity`,
  `TaxonomyClass.isConnectivity_dual_range_preconnectivityExtension`,
  `projLatAdjDegenCon`, `exteriorAdjProjChm`, `absConEquivalenceChm`,
  `connectivityPosetOrderIsoExteriorConnectivity`, `borger_poset_tfae`.
