# Tight bounds on depth-2 QAC-circuits computing parity (`arXiv:2504.06433v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Tight bounds on depth-2 QAC-circuits computing parity* (`arXiv:2504.06433v1`). All declarations live in `namespace Papers.arxiv_2504_06433` and build cleanly with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatizations.

## Source & Attribution

- **Title**: *Tight bounds on depth-2 QAC-circuits computing parity*
- **Author(s)**: Daniel Padé, Stephen Fenner, Daniel Grier, Thomas Thierauf (listed in arXiv metadata as Stephen Fenner, Daniel Grier, Daniel Padé, Thomas Thierauf)
- **Copyright**: Copyright © 2025 Daniel Padé, Stephen Fenner, Daniel Grier, Thomas Thierauf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06433 (`arXiv:2504.06433v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Open Conjecture

Every compiled definition, construction, lemma, corollary, theorem, claim, remark, and tightness example in `main.tex` (`arXiv:2504.06433v1`) is formalized and proved in `Papers/arxiv_2504_06433/`:

- **Main lower bound (Theorem 6.1, Claim 6.9)**: For every $n \ge 4$ ($n > 3$) and arbitrary ancilla count $m \in \mathbb{N}$, no depth-2 $\mathrm{QAC}$-circuit computes $\oplus_n$ (even uncleanly): `qac_depth_two_not_computes_parity`.
- **Tightness witness ($n = 3$)**: An explicit 4-qubit, 0-ancilla depth-2 $\mathrm{QAC}$-circuit computing $\oplus_3$: `exists_depth_two_qac_computes_parity_three`.
- **Generalizations (Remarks 6.10–6.11 following Theorem 6.1)**: Extended to arbitrary initial ancilla states $|\alpha\rangle$ such that $|0^{n+1}\rangle \otimes |\alpha\rangle$ separates across $\{T, T_1 \cup T_2\}$ and $\{T \cup T_1, T_2\}$ (`qac_depth_two_not_alphaComputes_of_tripartition`, `cPhase_depth_two_not_alphaComputes_of_tripartition`), and to arbitrary nontrivial controlled-phase gates $G_\eta$ with $\|\eta\| = 1$, $\eta \ne 1$ (`cPhase_depth_two_not_computes_parity`).
- **Clean simulation corollaries**: No depth-2 $\mathrm{QAC}$-circuit cleanly simulates $\oplus_n$ (`qac_depth_two_not_cleanlySimulates_parityGate`) or $F_k$ (`qac_depth_two_not_cleanlySimulates_fanoutGate`) for $n, k \ge 4$.
- **Section 6.1 depth-3 impossible topology**: The 6-qubit depth-3 $\mathrm{QAC}$ topology (layer 1: $\{0, 1, 2\}, \{3, 4, 5\}$; layer 2: $\{1, 2, 3\}$; layer 3: $\{0, 1\}, \{2, 3, 4\}$) cannot cleanly simulate any classical reversible function, $\oplus_5$, or $F_5$ unless the middle $\{1, 2, 3\}$ gate simplifies on the post-layer-1.5 state (`qac_depth_three_six_qubit_separates_middle_gate_simplifies`, `qac_depth_three_six_qubit_cleanlySimulates_middle_gate_simplifies`, `qac_depth_three_six_qubit_cleanlySimulates_parityGate`, `qac_depth_three_six_qubit_cleanlySimulates_fanoutGate`).
- **Open conjecture (Conjecture 1.1)**: Defined as canonical `Prop` predicates `QACCannotSimulateFanoutConjecture` (polynomial-ancilla formulation) and `QACArbitraryAncillaCannotSimulateFanoutConjecture` (arbitrary-ancilla formulation), with `qacArbitraryAncilla_implies_polyAncilla` and unconditional depth-2 impossibility proofs (`qac_depth_two_cannot_simulate_fanout_family`, `qac_depth_two_cannot_simulate_fanout_poly_family`).
- **Formalization notes**: Three localized discrepancies in `main.tex` proof steps and prose are repaired and witnessed by explicit standard-Lean-axioms counterexamples; see [Formalization Notes](#formalization-notes).

## Canonical Upstream Carriers

- `PaperLib.LinearAlgebra.QuantumInformation.{Defs,Basic,PauliGroup}` (`QubitSpace`, `ket`, `IsNormalizedState`, `bitFlip`, Pauli / Hadamard / CNOT operators)
- `PaperLib.Algebra.MvPolynomial.Supported` and `TauCeti.Algebra.MvPolynomial.Variables` (`specializeCompl`, variable support lemmas)
- `Mathlib.*` (`EuclideanSpace`, `MvPolynomial`, `LinearMap`, `Matrix.unitaryGroup`, `UniqueFactorizationMonoid`, `IsWeightedHomogeneous`)

## Module Map

Umbrella entrypoint: [`Papers/arxiv_2504_06433.lean`](Papers/arxiv_2504_06433/).

| Module | Contents | Primary Source Reference |
| :--- | :--- | :--- |
| [`QubitRegisters.lean`](Papers/arxiv_2504_06433/QubitRegisters.lean) | `SubQubitSpace`, `ketTensor`, `ketTensorUniv`, `polyState₁`/`polyState₂`/`polyState₄`, `cPhaseGate`/`czGate`, `paritySubspace`, `exists_pureParity_inner_allOnes_eq_zero` | Sections 2.2–2.3, 4, 5 (parity subspace definition, Lemma 5.3) |
| [`CircuitLayers.lean`](Papers/arxiv_2504_06433/CircuitLayers.lean) | `SingleQubitGate`, `gatePauliY`, `IsSemiclassical`, `fanoutGate`, `parityGate`, `toffoliGate`, `CPhaseLayer`, `CZLayer`, `restrict`, `erase` | Sections 2.2, 4, 6 |
| [`QuantumCircuits.lean`](Papers/arxiv_2504_06433/QuantumCircuits.lean) | `QACCircuit`, `CPhaseQACCircuit`, `CleanlySimulates`, `Computes`, `WeaklyComputes`, `alphaComputes_parityBool_pureParity`, `exists_depth_two_qac_computes_parity_three` | Sections 2.2 (Definitions 2.5 and 2.7), 5, 6 |
| [`IndecomposableFactors.lean`](Papers/arxiv_2504_06433/IndecomposableFactors.lean) | `IsConstPoly`, `IsMultilinearPoly`, `DependsOnVar`, `IsJustifyingAssignment`, `IsDecomposablePoly`, `IsIndecomposablePoly` | Section 2.1 |
| [`ShpilkaVolkovich.lean`](Papers/arxiv_2504_06433/ShpilkaVolkovich.lean) | `varPartition`, unique indecomposable factorization, `exists_justifyingAssignment`, `shpilka_volkovich`, `indecomposable_of_justifying_eval_eq_zero` | Sections 2.1, 3 (Lemma 3.1, Corollary 3.2) |
| [`BlockHelpers.lean`](Papers/arxiv_2504_06433/BlockHelpers.lean) | Block-homogeneity preservation (`isIndecomposablePoly_of_block_homog_map`), `exists_one_two_three_linear_ne_zero`, bilinear projection helpers | Section 3 |
| [`DiagBlockIrreducibility.lean`](Papers/arxiv_2504_06433/DiagBlockIrreducibility.lean) | `indecomposable_two_block_diag`, `indecomposable_three_block_diag` (repaired `r ∈ {1,2,3}` branch), `indecomposable_four_block_diag` | Section 3 (Lemmas 3.3, 3.4, and 3.5) |
| [`PolynomialIndecomposability.lean`](Papers/arxiv_2504_06433/PolynomialIndecomposability.lean) | `indecomposable_two_block_sub`, `indecomposable_three_block_sub`, `indecomposable_four_block_sub`, `lemma_3_4_zero_specialization_counterexample` | Section 3 (Lemmas 3.6, 3.7, and 3.8) |
| [`StateSeparation.lean`](Papers/arxiv_2504_06433/StateSeparation.lean) | `SeparatesAt`, `IsSSeparable`, `IsSEntangled`, `CPhaseDisappearsOn`, `CPhaseSimplifiesTo`, `cPhaseGate_eq_cPhaseGate_iff_forall`, `cPhaseGate_no_zero_divisors` | Section 4 (Definitions 4.1 and 4.2, Lemma 4.6) |
| [`EntanglementLemma.lean`](Papers/arxiv_2504_06433/EntanglementLemma.lean) | `cPhaseGate_entanglement`, `czGate_entanglement`, `cPhaseGate_simplify_of_separatesAt`, `czGate_simplify_of_separatesAt`, Section 4 counterexamples | Section 4 (Lemmas 4.3 and 4.4, Remark 4.5) |
| [`ParityCircuitReduction.lean`](Papers/arxiv_2504_06433/ParityCircuitReduction.lean) | `gatePhase`, `pruneUnitPhases`, target wire invariance, `cPhase_alphaComputes_parityBool_pureParity`, `embedInputState` | Section 6 (`G_\eta` circuit helpers) |
| [`TargetProjectionBridges.lean`](Papers/arxiv_2504_06433/TargetProjectionBridges.lean) | `targetZeroProj`, `subTargetZeroProj`, `CPhaseLayer.clusterAt`, `bitstringIso`, `exists_subParity_inner_allOnes_eq_zero` | Sections 2.2, 5 (Lemma 5.3) |
| [`ParitySimulationBridges.lean`](Papers/arxiv_2504_06433/ParitySimulationBridges.lean) | `cleanlySimulates_parityGate_implies_computes`, `cleanlySimulates_fanoutGate_iff_parityGate` | Section 2.2 (Hadamard fanout/parity conjugation and clean-to-computes bridge) |
| [`ParityDepthReduction.lean`](Papers/arxiv_2504_06433/ParityDepthReduction.lean) | `qac_depth_one_not_weaklyComputes_parity`, `qac_exists_depth_pred_of_passThrough_or_no_multiqubit`, `qac_depth_two_target_gate_and_not_passThrough` (+ `CPhaseQACCircuit` variants) | Section 6 (Lemmas 6.2, 6.5, and 6.6) |
| [`DepthTwoStructure.lean`](Papers/arxiv_2504_06433/DepthTwoStructure.lean) | `not_cPhaseSimplifiesTo_of_not_mem_zero`, `qac_layer_one_not_touch_three_inputs`, `qac_layer_one_target_connects_at_most_one_input` (+ `CPhaseQACCircuit` variants) | Section 6 (Lemmas 6.7 and 6.8) |
| [`DepthTwoLowerBound.lean`](Papers/arxiv_2504_06433/DepthTwoLowerBound.lean) | `cPhase_depth_two_claim_simplify_to_T`, `qac_depth_two_not_alphaComputes_of_tripartition`, `qac_depth_two_not_computes_parity`, clean parity/fanout corollaries, §6.1 depth-3 impossible-topology theorems, `QACCannotSimulateFanoutConjecture` | Sections 1 (Conjecture 1.1) and 6–6.1 (Theorem 6.1, Claim 6.9, Remarks 6.10–6.11) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2504_06433
lake exe axioms --module Papers.arxiv_2504_06433
```

## Formalization Notes

During the formalization of `main.tex` (`arXiv:2504.06433v1`), three localized proof-step and prose discrepancies were identified, explicitly witnessed by standard-Lean-axioms counterexample theorems in `namespace Papers.arxiv_2504_06433`, and repaired so that every downstream theorem holds in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Zero Specialization in the Three-Block Irreducibility Proof (Lemma 3.4)

- **Source location**: `main.tex:657-661` (`arXiv:2504.06433v1`).
- **Discrepancy**: In the proof of the three-block diagonal irreducibility lemma (Lemma 3.4), the case analysis picks $r \in \{0, 1, 2\}$ and selects $r = 0$ whenever $d_{\mathbf{1}, v_0} \ne 0$ (where $u_0 \ne \mathbf{1}$ and $d_{u_0, v_0} \ne 0$). When $v_0 \ne \mathbf{1}$, this sets the assignment coordinate $w_{\mathbf{1}} = b_{\mathbf{1}}(0) = 0$, annihilating the rank-one perturbation $-\alpha c_{\mathbf{1}} d_{\mathbf{1}, \mathbf{1}} x_{\mathbf{1}} z_{\mathbf{1}} w_{\mathbf{1}}$ in $P(\mathbf{x}, \mathbf{z}, \mathbf{b}(0))$ and collapsing $P'$ to the decomposable product $T_1(\mathbf{x}) \cdot T_2(\mathbf{z}, \mathbf{b}(0))$.
- **Counterexample witness**: `Papers.arxiv_2504_06433.lemma_3_4_zero_specialization_counterexample` (`PolynomialIndecomposability.lean`), satisfying all hypotheses of Lemma 3.4 together with $d_{\mathbf{1}, v_0} \ne 0$ and $\exists u_0 \ne \mathbf{1},\, d_{u_0, v_0} \ne 0$ (`main.tex:635`), using $k = m = n = 1$, $c \equiv 1$, $d \equiv 1$, $\alpha = 2$, and $v_0 = \mathrm{false}$.
- **Repair**: In `Papers.arxiv_2504_06433.indecomposable_three_block_diag` (`DiagBlockIrreducibility.lean`), `exists_one_two_three_linear_ne_zero` (`BlockHelpers.lean`) chooses $r \in \{1, 2, 3\}$ rather than $\{0, 1, 2\}$, guaranteeing $b_{\mathbf{1}}(r) = r \ne 0$, $d_{\mathbf{1}}(r) \ne 0$, and $d_{u_0}(r) \ne 0$. Rescaling $\alpha' = \alpha \cdot b_{\mathbf{1}}(r) \cdot d_{\mathbf{1},\mathbf{1}} / d_{\mathbf{1}}(r) \ne 0$ preserves the two-block normal form required for `indecomposable_two_block_diag`. (The theorem statement of Lemma 3.4 itself holds as stated.)

---

### 2. Prose Characterization of $\mathrm{C}_S Z$ Simplification (`main.tex:1035`)

- **Source location**: Section 4 prose following Definition 4.2, `main.tex:1035` (`arXiv:2504.06433v1`).
- **Discrepancy**: Line 1035 states that $\mathrm{C}_S Z$ simplifies to $\mathrm{C}_T Z$ on $\lvert\psi\rangle$ ($T \subsetneq S$) if and only if $\langle x \mid \psi\rangle = 0$ for every computational basis state $\lvert x\rangle$ where $x$ has a $0$ in some position in $S \setminus T$ (equivalently, that $\lvert\psi\rangle$ factors out $\lvert 1\rangle$ on each qubit in $S \setminus T$). In fact, computational basis states $x$ that already contain a $0$ in $T$ receive phase $+1$ from both $\mathrm{C}_S Z$ and $\mathrm{C}_T Z$, so $\langle x \mid \psi\rangle$ can be nonzero when $x$ has $0$s in both $T$ and $S \setminus T$.
- **Counterexample witness**: `Papers.arxiv_2504_06433.simplification_prose_converse_counterexample` (`EntanglementLemma.lean`), on the normalized 2-qubit Bell state $\frac{1}{\sqrt{2}}(\lvert 00\rangle + \lvert 11\rangle)$ with $S = \{0, 1\}$, $T = \{0\}$, and $x = 00$: `CZSimplifiesTo {0, 1} {0} ψ` holds, yet $x_1 = \mathrm{false}$ and $\langle 00 \mid \psi\rangle \ne 0$.
- **Repair**: The exact necessary and sufficient condition—vanishing of $\langle x \mid \psi\rangle$ for every bitstring $x$ equal to $1$ on all positions in $T$ and having at least one $0$ in $S$ (equivalently in $S \setminus T$)—is formalized in `Papers.arxiv_2504_06433.cPhaseGate_eq_cPhaseGate_iff_forall` (`StateSeparation.lean`). Notice this sharper condition does not affect Lemma 4.3 or Lemma 4.4 because whenever $p \in S$ prevents simplification to $S \setminus \{p\}$, there exists a basis term with $0$ at $p$ (which suffices for the polynomial irreducibility hypotheses).

---

### 3. Non-$S$ Variables in Case (2) of the Entanglement Lemma (Lemma 4.3)

- **Source location**: Proof of Lemma 4.3, `main.tex:1266` (`arXiv:2504.06433v1`).
- **Discrepancy**: Line 1266 states that Case (2) ($\ell_1 = \lvert A \cap D \cap S\rvert = 0$, $m_1 = \lvert B \cap C \cap S\rvert > 0$) and Case (4) ($\ell_1 = m_1 = 0$) are completely analogous to Case (1) by invoking Lemmas 3.7 and 3.6 instead of Lemma 3.8. However, when $(A \cap D) \setminus S \ne \emptyset$ ($\ell_2 > 0$), the unprojected four-block polynomial `polyState₄` of $\mathrm{C}_S Z(\lvert\psi\rangle)$ still contains the linear $\mathbf{y}$-variables indexed by $A \cap D$, and can itself factor into a nonconstant polynomial in $\mathbf{y}$ times a factor in $(\mathbf{x}, \mathbf{z}, \mathbf{w})$ even when $\mathrm{C}_S Z$ does not simplify on $\lvert\psi\rangle$. Consequently, applying Lemma 3.7 directly requires first projecting away the non-$S$ variables within $(A \cap D) \setminus S$ (and similarly any empty-$S$ blocks) while preserving $\{C, D\}$-factor separability.
- **Counterexample witness**: `Papers.arxiv_2504_06433.entanglement_case2_extra_vars_decomposable_counterexample` (`EntanglementLemma.lean`), on $r = 4$ qubits with $S = \{0, 2, 3\}$, $A = \{0, 1\}$, $B = \{2, 3\}$, $C = \{0, 2\}$, $D = \{1, 3\}$, and the uniform 4-qubit product state $\lvert +\rangle^{\otimes 4}$: `¬ CZSimplifiesOn S ψ`, yet `polyState₄` of `czGate S ψ` is decomposable (`IsDecomposablePoly`).
- **Repair**: In `EntanglementLemma.lean` (`cPhaseGate_entanglement` via `subcubeFourPoly_case2_contradiction` and `subcubeFourPoly_case4_contradiction`), the non-$S$ blocks are first collapsed by block-preserving linear combinations constructed via `exists_bilinear_three_ne_zero` (`BlockHelpers.lean`). Because the algebra homomorphism preserves weighted block-homogeneity, it maps any putative $\{C, D\}$-product factorization to a nontrivial variable-disjoint factorization of the reduced three-block (`indecomposable_three_block_sub`) or two-block (`indecomposable_two_block_sub`) polynomial, completing the proof of Lemma 4.3 without additional hypotheses.
