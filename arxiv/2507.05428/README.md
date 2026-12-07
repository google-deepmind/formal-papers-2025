# An order-theoretic circuit syntax and characterisation of the concept lattice

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Tein van der Lugt
- **Title**: *An order-theoretic circuit syntax and characterisation of the concept lattice*
- **e-Print**: [arXiv:2507.05428](https://arxiv.org/abs/2507.05428) (`arXiv:2507.05428v1`, primary category `quant-ph`, cross-listed `cs.LO`, `math.CO`)
- **Source license**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (see `SOURCE_LICENSE.txt`)
- **Lean namespace**: `Papers.arxiv_2507_05428`

## Formalization Notes

The following two minor typographical discrepancies appear in the compiled text of Tein van der Lugt, *"An order-theoretic circuit syntax and characterisation of the concept lattice"*, `arXiv:2507.05428v1` (which numbers definitions, examples, propositions, theorems, and corollaries sequentially as `1..35`).

---

### 1. Equivalence classes in Example 11

- **Source location**: `sections/circuit-morphisms.tex`, line 23 (Example 11 in Section 2, `arXiv:2507.05428v1`).
- **Note**: For the 4-element poset $P = \{p, q, r, s\}$ with $p < q$ and $r < s$ incomparable chains, the text states that *"the order $\leq_\theta$ defined by the equivalence relation $\theta$ with equivalence classes $\{p\}, \{r, s\}, \{q\}$ is not transitive."* With equivalence classes $\{p\}, \{r, s\}, \{q\}$, the quotient relation $\leq_\theta$ consists of the 2-element chain $\{p\} \leq_\theta \{q\}$ (since $p < q$) together with the isolated element $\{r, s\}$ (since $r < s$ are merged into one class and no comparability holds between $\{r, s\}$ and $\{p\}$ or $\{q\}$), so $\leq_\theta$ is transitive. Merging one element from each chain—specifically the equivalence classes $\{p\}, \{q, r\}, \{s\}$—produces $\{p\} \leq_\theta \{q, r\} \leq_\theta \{s\}$ while $\{p\} \not\leq_\theta \{s\}$, which fails transitivity as intended.
- **Lean verification**:
  - Counterexample to the literal printed partition `{p}, {r, s}, {q}`: `Papers.arxiv_2507_05428.twoChain_paperClasses_transitive` in [`MorphismFactorization.lean`](Papers/arxiv_2507_05428/MorphismFactorization.lean).
  - Amended statement for the partition `{p}, {q, r}, {s}`: `Papers.arxiv_2507_05428.twoChain_nonTransitive_example` in [`MorphismFactorization.lean`](Papers/arxiv_2507_05428/MorphismFactorization.lean).

---

### 2. Output map formula in the Remark after Definition 24

- **Source location**: `sections/faithful-circuits.tex`, line 150 (Remark following Definition 24 in Section 3.1, `arXiv:2507.05428v1`).
- **Note**: When equipping the extent-closure lattice $\latt{A}$ with the input and output maps induced by the isomorphism $\pi_A : \latt{G} \to \latt{A}$, $v \mapsto \alpha_v$, the text writes $\mu_{\latt{A}} \coloneqq \pi_A \circ \mu_{\latt{G}} = C(\{-\})$. Here $C : \mathcal{P}(A) \to \mathcal{P}(B)$ denotes the upper polar map on subsets of $A$, whereas $\mu_{\latt{G}}(b) = \langle P(\{b\}), CP(\{b\}) \rangle$ has first component $P(\{b\}) \subseteq A$ for $b \in B$. Thus $\pi_A \circ \mu_{\latt{G}} = P(\{-\})$.
- **Lean verification**:
  - Counterexample to the literal formula $\pi_A \circ \mu_{\latt{G}} = C(\{-\})$ on `A = B = Bool` with `G x y := x = false ∧ y = true`: `Papers.arxiv_2507_05428.extentCloseds_outputMap_ne_upperPolar` in [`ConceptCircuit.lean`](Papers/arxiv_2507_05428/ConceptCircuit.lean).
  - Repaired circuit and isomorphism: `Papers.arxiv_2507_05428.extentClosedsCircuit` and `Papers.arxiv_2507_05428.conceptCircuitIsoExtentCloseds` in [`ConceptCircuit.lean`](Papers/arxiv_2507_05428/ConceptCircuit.lean), where `(extentClosedsCircuit G).outputMap b` is `⟨lowerPolar G {b}, ...⟩` (`P({b})`).

## Source & Attribution

This Lean 4 formalization—including all `.lean` modules under `Papers/arxiv-2507.05428/` and the accompanying documentation files `README.md`—is an AI-generated adapted work derived from:

- **Title**: *An order-theoretic circuit syntax and characterisation of the concept lattice*
- **Author**: Tein van der Lugt
- **Copyright**: Copyright © 2025 Tein van der Lugt
- **Identifier & URL**: `arXiv:2507.05428v1` ([https://arxiv.org/abs/2507.05428](https://arxiv.org/abs/2507.05428))
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))

In accordance with Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0, both the original work and this adapted formalization are provided as-is without warranties of any kind. Modifications consist of translating and proving the paper's mathematical definitions, propositions, theorems, corollaries, and examples in Lean 4. No endorsement by the original author is implied.

## Scope

All definitions, propositions, theorems, corollaries, and concrete examples in Sections 1–3 (`\longversiontrue` active in `arXiv:2507.05428v1`, covering all formalizable mathematical content of the paper; Section 4 consists of closing remarks and future directions) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

General order-theoretic prerequisites cited in the paper are formalized in universe-polymorphic `PaperLib` modules:
- [`PaperLib/Order/Hom/CompatibleCongruence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Hom/CompatibleCongruence.lean): quotient relations on posets, compatible congruences (`Order.IsCompatibleCongruence`), Sturm's kernel characterization, and Sturm–Wille finite atomic quotient decomposition (`Order.AtomicQuotientChain`).
- [`PaperLib/Order/CompleteLattice/ContextClosure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/CompleteLattice/ContextClosure.lean): extent and intent closure operators (`Order.extentClosure`, `Order.intentClosure`), the three-way concept lattice isomorphism triangle on `Mathlib`'s `Concept α β r`, and dense generating map reconstruction (`Concept.orderIsoOfDenseMaps`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (First definitions) | [`Circuit.lean`](Papers/arxiv_2507_05428/Circuit.lean) | `Circuit`, `Circuit.IsFinite`, `CircuitHom`, `CircuitEmbedding`, `CircuitIso`, `circuitIso_iff_bijective_embedding_eq`, `Circuit.Le`, `instPreorderCircuit`, `SyntacticallyEquiv`, `Circuit.pastInputs`, `Circuit.futureOutputs`, `CircuitHom.pastInputs_subset`, `CircuitHom.futureOutputs_subset`, `exampleDiagramCircuit`, `bipartiteNoInteraction_lt_bipartiteInteraction`, `syntacticallyEquiv_notIso` |
| Section 2 (Circuit morphisms) | [`MorphismFactorization.lean`](Papers/arxiv_2507_05428/MorphismFactorization.lean) | `Circuit.quotient`, `Circuit.quotientProj`, `Circuit.quotientLift`, `CircuitHom.ker`, `CircuitHom.quotientFactor`, `CircuitHom.quotientFactor_injective`, `Circuit.AtomicQuotientChain`, `Circuit.exists_atomicQuotientChain`, `Circuit.addIsolated`, `Circuit.IsWireAddition`, `Circuit.withInputOutput`, `CircuitHom.exists_injective_threeStep_factorization`, `CircuitHom.exists_fourStep_factorization`, `CircuitHom.exists_finite_atomic_factorization`, `CircuitHom.compFourStep`, `Circuit.RewriteChain`, `exists_circuitHom_iff_fourStep_factorization`, `exists_circuitHom_iff_rewriteChain`, `nonCompatibleThreeChain`, `twoChain_nonTransitive_example`, `bipartite_convexClasses_not_compatible`, `deco_rewrite_chain_steps` |
| Section 3 & Subsection 3.1 (Connectivity & the concept lattice) | [`ConceptCircuit.lean`](Papers/arxiv_2507_05428/ConceptCircuit.lean) | `Circuit.connectivity`, `CircuitHom.connectivity_le`, `Circuit.connectivity_monotone`, `conceptCircuit`, `extentClosedsCircuit`, `intentClosedsDualCircuit`, `conceptCircuitIsoExtentCloseds_trans`, `conceptCircuit_input_le_iff`, `conceptCircuit_le_output_iff`, `conceptCircuit_eq_biSup_inputMap`, `conceptCircuit_eq_biInf_outputMap`, `conceptCircuit_end_eq_id`, `Circuit.IsCompleteLattice`, `incomingJoinHom`, `incomingMeetHom`, `completeLattice_admits_incoming_hom`, `toConceptCircuitHom`, `conceptCircuit_has_incoming_hom`, `conceptCircuit_hom_isEmbedding`, `conceptCircuitHomToEmbedding`, `conceptCircuit_unique_iso`, `main_conceptCircuit_characterisation`, `le_conceptCircuit_iff`, `galoisConnection_connectivity_conceptCircuit`, `isCircuitIso_conceptCircuit_iff_dense`, `cccClassical_lt_cccDiamond`, `cccDiamondIsoConceptCircuit`, `latticeExampleIsoConceptCircuit` |
| Subsection 3.2 (The basic circuit) | [`BasicCircuit.lean`](Papers/arxiv_2507_05428/BasicCircuit.lean) | `basicLeft`, `basicRight`, `BasicGate`, `basicInputMap`, `basicOutputMap`, `basicCircuit`, `basicCircuit_connectivity`, `basicCircuit_end_eq_id`, `naiveDisjointUnionCircuit`, `naiveDisjointUnionCircuit_nontrivial_end_exists`, `fromBasicCircuitHom`, `basicCircuit_has_outgoing_hom`, `basicCircuit_hom_isEmbedding`, `basicCircuitHomToEmbedding`, `basicCircuit_unique_iso`, `main_basicCircuit_characterisation`, `basicCircuit_le_iff`, `galoisConnection_basicCircuit_connectivity`, `connectivity_eq_iff_sandwich`, `basicCircuit_cccRelation_lt_conceptCircuit`, `primitiveExampleIsoBasicCircuit` |
| Root re-export | [`../arxiv-2507.05428.lean`](Papers/arxiv_2507_05428/) | Publicly re-exports all four modules above |
