# Exact Quantum Circuit Optimization is co-NQP-hard (`arXiv:2510.16420v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Husted Kjelstrøm, Andreas Pavlogiannis, and Jaco van de Pol,
*"Exact Quantum Circuit Optimization is co-NQP-hard"* (`arXiv:2510.16420v1`), inside
`namespace Papers.arxiv_2510_16420` (modules under `Papers/arxiv_2510_16420/`).

## Source & Attribution

- **Title**: *Exact Quantum Circuit Optimization is co-NQP-hard*
- **Author(s)**: Adam Husted Kjelstrøm, Andreas Pavlogiannis, Jaco van de Pol
- **Copyright**: Copyright © 2026 Adam Husted Kjelstrøm, Andreas Pavlogiannis, Jaco van de Pol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16420 (`arXiv:2510.16420v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Reuse

The formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Quantum circuit semantics & uniform families**: `Cslib.Quantum.{Gate, PlacedGate, Circuit, Qubits, ket, place, unitaryEquiv}`, `Cslib.Quantum.Gate.{hadamard, cnot, toffoli, phaseT}`, `Cslib.Quantum.UniformCircuitFamily` (`CslibFrontier.Computability.Circuit.Quantum.*`).
- **Counting & complexity classes**: `Cslib.Complexity.{CeqP, coCeqP, SharpP, GapP, PromiseProblem, PolyTimeHard, PolyTimeComplete, HardUnder}`, `Cslib.Complexity.acceptCount`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.Logic.PL.CNF` (`CslibFrontier.Computability.Complexity.*`, `CslibFrontier.Logics.Propositional.CNF.*`).

The paper-specific formalization is organized into 12 submodules under `Papers/arxiv_2510_16420/`:

1. `QuantumResources.lean` — Circuit equivalence up to global phase, multi-controlled gates, Clifford/Clifford+T/`{H, TOF}` gate sets, superposition, entanglement, non-affine support, and count/depth resource measures.
2. `CliffordAffine.lean` — Full proof of the Dehaene–De Moor (2003) quadratic-phase affine-support theorem for arbitrary Clifford circuits (`clifford_affine_support`, `not_generatesNonAffineCorrelation_of_forall_clifford`).
3. `ComplexityClasses.lean` — `NQP`, `coNQP`, `PromiseNQP`, `PromiseCoNQP`, `CoNQPHard`, `CoNQPComplete`, Yamakami–Yao's `NQP = co-C=P` / `coNQP = C=P` (`coNQP_eq_CeqP`), and Wagner's `co-NQP`-completeness of `IsBalancedCNF` (`IsBalancedCNF_coNQPComplete`).
4. `DeutschJozsaGadget.lean` — Semantic analysis of `DJ(φ)`, `DJ_G(G, φ)` (Lemma 1), the all-inputs counterexample witness on balanced inputs, and the commutator repair (`commutatorGadgetGate`, `repairedSemanticCircuit`).
5. `PureHTOFSynthesis.lean` — Pure `{H, TOF}` syntax (`HTOFGate`, `HTOFCircuit`), Barenco Lemma 7.2 dirty-ancilla multi-controlled NOT (`mcxDirty`), and 6-qubit polarity balancing (`balPoly`, `extPred`).
6. `CNFReduction.lean` — Dirty-ancilla clause togglers (`clauseToggle`) and flat balanced-binary-tree dirty-ancilla AND combinators (`treeFlat`, `treeRec`).
7. `ReductionCircuit.lean` — Full pure `{H, TOF}` reduction circuit `reductionCircuitHTOF φ` with exact matrix equality to `repairedSemanticCircuit (extPred φ)` on all qubits (`reductionCircuitHTOF_isIdentity_of_balanced`, `reductionCircuitHTOF_resources_of_not_balanced`).
8. `ReductionPolyTime.lean` — Multi-tape Turing machine polynomial-time computability of `reductionCircuitHTOF` (`computableInPolyTime_reductionCircuitHTOF`).
9. `GateSets.lean` — Finite gate sets (`FiniteGateSet`), syntactic circuits (`CircuitDesc`), well-formedness, unitary trace criterion (`isIdentityCircuit_iff_normSq_trace_eq`), cyclotomic `ℤ[ω]` algebra (`omega8`, `normSq_cyclotomic8`), exact dyadic gate sets (`FiniteGateSet.IsExactDyadic`), and stateless Feynman path verifier (`pathVerifier`, `pathCoeff`).
10. `IdentityUpperBound.lean` — Proof of Tanaka's `co-NQP` upper bound (`isIdentityLang_mem_coNQP`) for every exact dyadic finite gate set via GapP Feynman path summation and `ℤ[√2]` linear independence.
11. `ConcreteGateSets.lean` — Concrete `{H, TOF}` and Clifford+T (`{S, H, CX, T}`) gate sets, exact dyadic presentations over `ℤ[1/2, e^{iπ/4}]`, and the exact 24-gate Clifford+T Toffoli decomposition (`cliffordTToffoliDesc`).
12. `MainTheorems.lean` — Ancilla-preserving gate-set compilation (`FiniteGateSet.ImplementsHAndTOF`, `compileHTOF`), **Theorem 1**, and **Corollary 1** (total, non-identity, non-Clifford, superposition, and entanglement count/depth optimization, plus concrete `T`/`H`/`CX` over Clifford+T and `H`/`TOF` over `{H, TOF}` for arbitrary input gate sets `A`).

## Paper-to-Lean 1:1 Declaration Map

| Paper Item | Source Reference | Lean Declaration(s) |
|---|---|---|
| Circuit equivalence `C ≡ C'` & identity `C ≡ I` | Sec. 2 (`sections_definitions.tex:29`) | `CircuitEquiv`, `IsIdentityCircuit` |
| Multi-controlled gate `Λ^k G` | Sec. 2 (`sections_definitions.tex:30`) | `multiControlled` |
| Clifford, Clifford+T, `{H, TOF}` gate sets | Sec. 2 (`sections_definitions.tex:35-53`) | `phaseS`, `cliffordGateSet`, `cliffordTGateSet`, `htofGateSet` |
| Non-Clifford & non-affine correlation (Dehaene–De Moor) | Sec. 2 (`sections_definitions.tex:47-59`) | `IsCliffordGate`, `IsAffineSupport`, `HasNonAffineCorrelation`, `CircuitGeneratesNonAffineCorrelation`, `clifford_affine_support`, `not_generatesNonAffineCorrelation_of_forall_clifford` |
| Superposition states & gates | Sec. 2 (`sections_definitions.tex:61-67`) | `IsSuperpositionState`, `GateGeneratesSuperposition`, `CircuitGeneratesSuperposition`, `hadamard_generatesSuperposition`, `not_generatesSuperposition_cnot`, `not_generatesSuperposition_toffoli`, `not_generatesSuperposition_phaseT`, `not_generatesSuperposition_phaseS`, `not_generatesSuperposition_of_forall_not` |
| Entanglement states & gates | Sec. 2 (`sections_definitions.tex:69-76`) | `IsProductState`, `GateGeneratesEntanglement`, `CircuitGeneratesEntanglement`, `cnot_generatesEntanglement`, `toffoli_generatesEntanglement`, `not_generatesEntanglement_hadamard`, `not_generatesEntanglement_phaseT`, `not_generatesEntanglement_phaseS`, `not_generatesEntanglement_of_forall_not` |
| Balanced predicates & `IsBalanced` | Sec. 2 (`sections_definitions.tex:78-83,111-113`) | `IsBalancedPred`, `IsBalancedCNF`, `IsBalancedCNF_ceqPComplete`, `IsBalancedCNF_coNQPComplete` |
| `NQP`, `co-NQP`, and `co-NQP = C=P` | Sec. 2 (`sections_definitions.tex:94-108`) | `NQP`, `coNQP`, `PromiseNQP`, `PromiseCoNQP`, `NQP_eq_coCeqP`, `coNQP_eq_CeqP` |
| Deutsch–Jozsa subroutine `DJ(φ)` | Sec. 3 (`sections_lower_bounds.tex:6-25`) | `djGate`, `djGate_apply`, `djGate_mul_self`, `djBeta`, `djBeta_eq_zero_iff` |
| Lemma 1 (`DJ_G(G, φ)` evaluation & balanced behavior) | Sec. 3 (`sections_lower_bounds.tex:52-58`) | `djGadgetGate`, `lemma_DJ_gadget_eval`, `lemma_DJ_gadget_balanced_on_allOnes`, `lemma_DJ_gadget_balanced_counterexample`, `commutatorGadgetGate_eq_one_of_balanced` |
| `PromiseIsIdentity(A)` | Sec. 1 (`sections_introduction.tex:47-52`) | `PromiseIsIdentity` |
| Tanaka `co-NQP` upper bound | Sec. 1, 4 (`sections_introduction.tex:64`) | `isIdentityLang_mem_coNQP` |
| **Theorem 1** (`PromiseIsIdentity(A)` is `co-NQP`-hard / complete) | Sec. 1, 4 (`sections_introduction.tex:58-61`) | `theorem_1_promiseIsIdentity_coNQPHard`, `theorem_1_promiseIsIdentity_coNQPComplete`, `theorem_1_htof_coNQPComplete`, `theorem_1_cliffordT_coNQPComplete` |
| Resource count & depth optimization | Sec. 1 (`sections_introduction.tex:17,74-85`) | `resourceCount`, `resourceDepth`, `OptResourceCount`, `OptResourceDepth` |
| **Corollary 1** (i) all-gates & non-identity count/depth | Sec. 1 (`sections_abstract.tex:6`, `sections_introduction.tex:35,74-85`) | `corollary_1_totalCount_coNQPHard`, `corollary_1_totalDepth_coNQPHard`, `corollary_1_nonIdentityCount_coNQPHard`, `corollary_1_nonIdentityDepth_coNQPHard` |
| **Corollary 1** (ii) non-Clifford count/depth | Sec. 1 (`sections_introduction.tex:74-85`) | `corollary_1_nonCliffordCount_coNQPHard`, `corollary_1_nonCliffordDepth_coNQPHard` |
| **Corollary 1** (iii) superposition count/depth | Sec. 1 (`sections_introduction.tex:74-85`) | `corollary_1_superpositionCount_coNQPHard`, `corollary_1_superpositionDepth_coNQPHard` |
| **Corollary 1** (iv) entanglement count/depth | Sec. 1 (`sections_introduction.tex:74-85`) | `corollary_1_entanglementCount_coNQPHard`, `corollary_1_entanglementDepth_coNQPHard` |
| Concrete examples: `T`/`H`/`CX` (Clifford+T) & `H`/`TOF` (`{H, TOF}`) | Sec. 1 (`sections_introduction.tex:26-27,87-88`) | `not_isCliffordGate_phaseT`, `not_isCliffordGate_toffoli`, `corollary_1_tCount_cliffordT_of_implementsHAndTOF`, `corollary_1_tDepth_cliffordT_of_implementsHAndTOF`, `corollary_1_hCount_cliffordT_of_implementsHAndTOF`, `corollary_1_hDepth_cliffordT_of_implementsHAndTOF`, `corollary_1_cxCount_cliffordT_of_implementsHAndTOF`, `corollary_1_cxDepth_cliffordT_of_implementsHAndTOF`, `corollary_1_hCount_htof_of_implementsHAndTOF`, `corollary_1_hDepth_htof_of_implementsHAndTOF`, `corollary_1_tofCount_htof_of_implementsHAndTOF`, `corollary_1_tofDepth_htof_of_implementsHAndTOF`, `corollary_1_tCount_cliffordT_coNQPHard`, `corollary_1_tDepth_cliffordT_coNQPHard`, `corollary_1_hCount_htof_coNQPHard`, `corollary_1_hDepth_htof_coNQPHard` |

## Formalization Notes

1. **Lemma 1 on all inputs vs. `|1^n⟩ |x⟩` and the commutator repair**:
   In `sections_lower_bounds.tex:52-58`, Lemma 1 analyzes the action of `DJ_G(G, φ)` on input states
   `|1^n⟩ |x⟩` and concludes that if `φ` is balanced then `DJ_G(G, φ) ≡ I`. On `|1^n⟩ |x⟩`, the
   intermediate amplitude on `|1^n⟩` is indeed `β = S(1^n, 1^n) = 0`, so `DJ_G(G, φ)` acts as the
   identity on every state of the form `|1^n⟩ |x⟩` (`lemma_DJ_gadget_balanced_on_allOnes`).
   However, on *other* computational basis inputs `|a⟩ |x⟩` with `a ≠ 1^n`, the intermediate
   amplitude `S(a, 1^n)` is a non-trivial Walsh–Hadamard coefficient of `φ`, which is nonzero for
   some `a` by Parseval's identity whenever `φ` is balanced; consequently, for any non-identity
   unitary `G` and any balanced `φ` on `n ≥ 1` variables, `DJ_G(G, φ)` is **not** equivalent to
   the identity on all inputs (`djGadgetGate_not_isIdentityGate`, with concrete 1-variable witness
   `lemma_DJ_gadget_balanced_counterexample`).

   Happily, **Theorem 1 and Corollary 1 remain completely true** and admit a clean, direct
   repaired construction in the exact same framework: replacing `Q = DJ_G(G, φ)` by the group
   commutator `C = [Λ^n K, Q] = (Λ^n K) · Q · (Λ^n K) · Q` for a self-inverse auxiliary gate `K`
   (`commutatorGadgetGate`). When `φ` is balanced, `Q` fixes the `|1^n⟩`-register subspace
   pointwise (`lemma_DJ_gadget_balanced_on_allOnes`) and therefore commutes with `Λ^n K` on **all**
   `2^(n+m)` basis states, making `C = I` identically (`commutatorGadgetGate_eq_one_of_balanced`).
   When `φ` is unbalanced (`β ≠ 0`), evaluating `C` on `|1^n⟩ |x⟩` still yields the exact
   superposition and non-affine correlation separation (`supCommutator_amplitudes`,
   `naCommutator_action`, `repairedSemanticCircuit_promise_no_of_not_balanced`). Moreover, using
   Barenco et al. Lemma 7.2 dirty-ancilla multi-controlled NOT synthesis (`mcxDirty`) and 6
   polarity-balancing qubits (`balPoly`), the entire reduction compiles in polynomial time into
   pure `{H, TOF}` with exact all-inputs unitary equivalence and no clean-ancilla assumption
   (`reductionCircuitHTOF_matrix_eq`).

2. **Exact dyadic hypothesis for the `co-NQP` upper bound**:
   The `co-NQP`-hardness of `PromiseIsIdentity A` (`theorem_1_promiseIsIdentity_coNQPHard`) and
   all optimization lower bounds of Corollary 1 hold unconditionally for **every** finite gate set
   `A` implementing `H` and `TOF` (and any target gate set `B`). For the matching `co-NQP` upper
   bound (`isIdentityLang_mem_coNQP`, `theorem_1_promiseIsIdentity_coNQPComplete`), we formalize
   Tanaka's exact non-identity test explicitly via a `FiniteGateSet.IsExactDyadic` presentation
   over `ℤ[1/2, e^{iπ/4}]` (which holds for `{H, TOF}` via `htofFiniteGateSetIsExactDyadic` and
   for Clifford+T via `cliffordTFiniteGateSetIsExactDyadic`), reflecting the standard
   algebraic-amplitude requirement underlying exact `NQP` / `C=P` simulation.

3. **Ancilla-preserving `H`/`TOF` implementations & all-gates vs. non-identity count/depth**:
   `FiniteGateSet.ImplementsHAndTOF` supports arbitrary constant ancilla counts (`hAnc`, `tofAnc`)
   whose ancilla qubits are restored on all inputs (`H ⊗ I_{hAnc}` and `TOF ⊗ I_{tofAnc}` up to
   global phase, generalizing the ancilla-free case `hAnc = tofAnc = 0`), with `compileHTOF`
   appending `max hAnc tofAnc` shared ancilla wires. Both the all-gates (`fun _ => True`) and
   non-identity (`isNonIdentityGate`) readings of Corollary 1(i) are formalized (`corollary_1_totalCount_coNQPHard`,
   `corollary_1_totalDepth_coNQPHard`, `corollary_1_nonIdentityCount_coNQPHard`,
   `corollary_1_nonIdentityDepth_coNQPHard`), alongside full concrete instantiations over
   Clifford+T (`T`, `H`, `CX`) and `{H, TOF}` (`H`, `TOF`) for arbitrary input gate sets `A`.
