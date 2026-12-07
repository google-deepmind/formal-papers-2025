# A Characterization of Locally Ordered Ternary Relations in Terms of Digraphs (`arXiv:2509.11956v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guillermo Gamboa Quintero, Martín Matamala, and Juan Pablo Peña,
*A characterization of locally ordered ternary relations in terms of digraphs* (`arXiv:2509.11956v1`).

## Formalization Notes

All references below refer to the compiled source `one_line.tex` in `arXiv:2509.11956v1`. Every note below has an explicit, verified counterexample in Lean under standard Lean axioms.

1. **Formula for $\mathcal{B}_d$ on $D_{p, p}$ (`one_line.tex`, line 294)**:
   - **Note**: The displayed second union lists
     $$\{v_i v_j u_i,\; v_i u_j u_i,\; u_i v_j v_i,\; v_i u_j u_i \mid i, j \in \mathbb{Z}_p,\, i \neq j\},$$
     repeating $v_i u_j u_i$ in place of $u_i u_j v_i$.
   - **Counterexample (`DuplicatedCycle.lean`)**: `Papers.arxiv_2509_11956.duplicatedCycleDigraph_three_u0_u1_v0` proves that on $D_{3, 3}$, the triple $(u_0, u_1, v_0)$ satisfies `(duplicatedCycleDigraph 3).quasimetricBetweenness` while lying outside the literal displayed union.
   - **Formalization note**: `quasimetricBetweenness_duplicatedCycleDigraph_set_eq` restores $u_i u_j v_i$ and establishes the exact set equality for all $p \ge 2$.

2. **Induced subdigraph hypothesis for $D_{p, p}$ (`one_line.tex`, lines 274 and 302, Theorem 3)**:
   - **Note**: Both the remark at line 274 ("any strongly connected subdigraph of $D_{p,p}$ defines a quasimetric space with only one line") and the statement of Theorem 3 omit the requirement that the strongly connected subdigraph of $D_{p, p}$ be *induced* (although the proof at lines 336–337 constructs an induced subdigraph $D^*$).
   - **Counterexample (`DuplicatedCycle.lean`)**: `Papers.arxiv_2509_11956.nonInducedSubdigraphD33` is a 5-vertex strongly connected spanning subdigraph of `(duplicatedCycleDigraph 3).induce (standardSubdigraphSet 3 {0, 1})` (`isStronglyConnected_nonInducedSubdigraphD33`, `nonInducedSubdigraphD33_le_induce`, `nonInducedSubdigraphD33_ne_induce`) whose quasimetric betweenness fails both **B'** (`not_hasUniqueLine_quasimetricBetweenness_nonInducedSubdigraphD33`, with $v_0 \notin \overrightarrow{u_1 u_0}$) and **F** (`exists_not_shift_or_symm_nonInducedSubdigraphD33`, at $(u_0, u_1, v_0)$).
   - **Formalization note**: `quasimetricBetweenness_induce_postulates`, `locallyOrdered_characterization`, and `bcdf2_and_not_isSymmetricEnds_iff_relIso_induced_duplicatedCycle` state the induced subdigraph `(duplicatedCycleDigraph p).induce W`.

3. **Finiteness hypothesis in Theorem 3 (`one_line.tex`, line 302)**:
   - **Note**: The introductory sentence on line 297 specifies "over a finite set $V$", and Section 3 (line 344) notes that the general infinite case remains open, whereas the formal statement of Theorem 3 on line 302 writes "on a set $V$" without explicitly assuming $V$ is finite.
   - **Counterexample (`Characterization.lean`)**: `Papers.arxiv_2509_11956.not_exists_duplicatedCycle_relIso_intCycle` shows that `intCycleOrder` on $\mathbb{Z}$ satisfies `{B, C, D, F, 2}` (in fact it is a strict cycle order) and violates **A**, yet is not isomorphic to `H.quasimetricBetweenness` for any `p : ℕ`, `W : Set (ZMod p × Bool)`, and strongly connected subdigraph `H` of `(duplicatedCycleDigraph p).induce W`.
   - **Formalization note**: `locallyOrdered_characterization` and `bcdf2_and_not_isSymmetricEnds_iff_relIso_induced_duplicatedCycle` carry `[Finite V]`.

4. **Definition of maximal geodesic circuit (`one_line.tex`, line 312, proof of Theorem 3)**:
   - **Note**: Line 312 characterizes a maximal geodesic circuit $C : x_0, \dots, x_{p-1}$ solely by consecutive triples $x_{i-1} x_i x_{i+1} \in \mathcal{B}$ and maximality ($\forall a \notin C,\, x_i a x_{i+1} \notin \mathcal{B}$), asserting that this implies $x_i x_{i+1} x_s \in \mathcal{B}$ for $s \notin \{i, i + 1\}$.
   - **Counterexample (`Characterization.lean`)**: `Papers.arxiv_2509_11956.windingTwoCircuitZMod5_counterexample` shows that on `zmodCycleOrder 5` (which satisfies `{B, C, D, E, F, 2}`), the bijective winding-number-2 map $i \mapsto 2i$ on $\mathbb{Z}_5$ satisfies all consecutive triples and is vacuously maximal, yet fails $(x_0, x_1, x_3) = (0, 2, 1) \in \mathcal{B}_{\mathbb{Z}_5}$.
   - **Formalization note**: Consistent with Section 3 (line 344, "maximal cycle order"), `Characterization.lean` defines `IsEmbeddedCycleOrder` and `IsMaximalCycleCircuit` and proves `exists_isMaximalCycleCircuit`.

5. **Distinctness assumption in `{C', B'} \implies F` (`one_line.tex`, lines 162–164)**:
   - **Note**: Lines 162–163 assert that **C'** and **B'** imply **F**, tacitly invoking **D** (pairwise distinctness) when applying **B'** to $\overrightarrow{ba}$ and excluding $c \in \{a, b\}$.
   - **Counterexample (`LocallyOrdered.lean`)**: `Papers.arxiv_2509_11956.isLeftAsymm_hasUniqueLine_nonStrictLeftAsymmUniqueLineFin2` shows that `{(0, 1, 1)}` on `Fin 2` satisfies **C'** (`IsLeftAsymm`) and **B'** (`HasUniqueLine`) while violating **D** (`IsStrictTriple`) and **F** (`IsFlipOrShift`).
   - **Formalization note**: `isFlipOrShift_of_isStrictTriple_of_isLeftAsymm_of_hasUniqueLine` assumes **D**, **C'**, and **B'**.

6. **Distinctness guards in Postulate 9 and Property G (`one_line.tex`, lines 170 and 192)**:
   - **Note**: Line 170 writes Postulate **9** as $\forall a, b, c, x \in V,\, abc \in \mathcal{B} \implies abx \in \mathcal{B} \lor xbc$ (omitting $x \neq b$ and $\in \mathcal{B}$), and line 192 writes Property **G** in Proposition 1 as $\forall a, b, c, d \in V,\, abc \notin \mathcal{B} \implies bac \in \mathcal{B} \lor acb \in \mathcal{B}$ (with unused $d$ and omitting pairwise distinctness of $a, b, c$).
   - **Counterexamples (`LocallyOrdered.lean`)**: Even on `zmodCycleOrder 3` (which satisfies all of `{B, C, D, E, F, 2, 9}`), `not_unrestricted_axiom9_zmodCycleOrder_three` refutes the unguarded Postulate **9** at $(a, b, c, x) = (0, 1, 2, 1)$, and `not_unrestricted_propG_zmodCycleOrder_three` refutes the unguarded Property **G** at $a = b = c = 0$.
   - **Formalization note**: `Order.Betweenness.IsPointSplit` includes `x ≠ b` (shown equivalent to four pairwise distinct points under **D** in `IsStrictTriple.isPointSplit_iff_distinct`), and `swap_left_or_swap_right_of_bcdf` includes `a ≠ b`, `b ≠ c`, and `a ≠ c`.

## Source & Attribution

- **Title**: *A characterization of locally ordered ternary relations in terms of digraphs*
- **Author(s)**: Guillermo Gamboa Quintero, Martín Matamala, Juan Pablo Peña
- **Copyright**: Copyright © 2025 Guillermo Gamboa Quintero, Martín Matamala, Juan Pablo Peña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11956 (`arXiv:2509.11956v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and counterexample in the compiled preprint (`one_line.tex`, lines 1–349) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- All paper-specific declarations live inside `namespace Papers.arxiv_2509_11956`.
- Foundational results cited by the paper (Huntington–Kline linear-order representation, Huntington circular-order duality, Menger's quasimetric betweenness laws, and Shepperd's pre-betweenness theorem) are proved from scratch under standard Lean axioms in `PaperLib/Order/Interval/Betweenness/`.
- Theorem 3 is stated for finite carriers (`[Finite V]`), using induced strongly connected subdigraphs of $D_{p, p}$ (with `3 ≤ p ≤ |V| ≤ 2p` when **A** fails) and simple graphs $P_{|V|}$ or $C_4$ when **A** holds, matching the proof construction in `one_line.tex`; Section 3's open question for arbitrary infinite sets `V` is left open, and `not_exists_duplicatedCycle_relIso_intCycle` records the infinite `ℤ` counterexample to the finite $D_{p, p}$ formulation.
- Concrete statement adjustments and minor quantifier/formula notes in `arXiv:2509.11956v1` are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2509_11956`)

- [`Papers/arxiv_2509_11956.lean`](Papers/arxiv_2509_11956/): Top-level module re-exporting all paper modules.
- [`Papers/arxiv_2509_11956/LocallyOrdered.lean`](Papers/arxiv_2509_11956/LocallyOrdered.lean): Postulate **F** (`IsFlipOrShift`), unique-line implications (`B ∧ F ⟹ B'`, `D ∧ C' ∧ B' ⟹ F`) and sharpness counterexamples (`nonFlipOrShiftUniqueLineFin3`, `nonStrictLeftAsymmUniqueLineFin2`), Proposition 1 (**L**, **G**, **C'**, **3**, **2'**, **3'**), symmetric vs. cyclic 3-set dichotomy, Theorem 2 (`{B, C, D, F, 9} ⟹ A ∨ E` and `IsBetweenness ∨ IsStrictCycleOrder`), and complete independence models for `{B, C, D, F, 2}` and `{B, C, D, F, 9}`.
- [`Papers/arxiv_2509_11956/DuplicatedCycle.lean`](Papers/arxiv_2509_11956/DuplicatedCycle.lean): Directed $p$-cycle `cycleDigraph p`, duplicated cycle digraph $D_{p, p}$ (`duplicatedCycleDigraph p`) on `ZMod p × Bool`, exact shortest-path distances and quasimetric betweenness characterization, strongly connected induced subdigraphs covering all fibers (`CoversAllFibers`, `standardSubdigraphSet`) and their satisfaction of `{B', B, C, C', D, 2, F}`, and the 5-vertex non-induced strongly connected subdigraph counterexample `nonInducedSubdigraphD33`.
- [`Papers/arxiv_2509_11956/Characterization.lean`](Papers/arxiv_2509_11956/Characterization.lean): Embedded cycle orders (`IsEmbeddedCycleOrder`), maximal cycle circuits (`IsMaximalCycleCircuit`), the winding-number-2 circuit `windingTwoCircuitZMod5` on `ZMod 5`, one-point cycle extension and existence of maximal cycle circuits, twin-fiber uniqueness and explicit `RelIso` onto an induced subdigraph of $D_{p, p}$, Theorem 3 (`locallyOrdered_characterization`, `bcdf2_and_not_isSymmetricEnds_iff_relIso_induced_duplicatedCycle`), the infinite counterexample `not_exists_duplicatedCycle_relIso_intCycle`, and the 5-vertex mixed witness `duplicatedCycleFiveVertexWitness`.

### Reusable Foundational Modules (`PaperLib/Order/Interval/Betweenness/`)

- [`PaperLib/Order/Interval/Betweenness/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Interval/Betweenness/Defs.lean): Ternary relation isomorphism `RelIso`, postulates **A**–**E**, **B'**, **1**, **2**, **3**, **2'**, **3'**, **9**, composite classes (`IsBetweenness`, `IsPreBetweenness`, `IsPseudometricBetweenness`, `IsStrictCycleOrder`), closed segments, and Chen–Chvátal lines.
- [`PaperLib/Order/Interval/Betweenness/Cyclic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Interval/Betweenness/Cyclic.lean): Duality between `IsStrictCycleOrder` and `CircularOrder`, modular cycle order `zmodCycleOrder p`, and finite cycle-order classification.
- [`PaperLib/Order/Interval/Betweenness/Linear.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Interval/Betweenness/Linear.lean): Huntington–Kline linear-order representation theorem (`isBetweenness_iff_exists_linearOrder`), uniqueness up to reversal, and Postulate **9** characterizations.
- [`PaperLib/Order/Interval/Betweenness/Quasimetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Interval/Betweenness/Quasimetric.lean): Quasimetrics, symmetric metrics, Menger's betweenness postulates, `SimpleGraph.metricBetweenness`, `Digraph.quasimetricBetweenness`, and explicit $P_n$ / $C_4$ realizations.
- [`PaperLib/Order/Interval/Betweenness/Shepperd.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Interval/Betweenness/Shepperd.lean): Shepperd's pre-betweenness theorem (`IsPreBetweenness.isBetweenness_or_relIso_cycleGraph_four`, `IsPreBetweenness.exists_simpleGraph_metricBetweenness_eq`) and finite postulate-independence witnesses.
