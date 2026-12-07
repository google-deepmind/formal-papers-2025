# Any Clifford+T circuit can be controlled with constant T-depth overhead (`arXiv:2512.24982v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Isaac H. Kim and Tuomas Laakkonen, *Any Clifford+T circuit can be controlled with constant T-depth overhead* (`arXiv:2512.24982v1`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Any Clifford+T circuit can be controlled with constant T-depth overhead*
- **Author(s)**: Isaac H. Kim, Tuomas Laakkonen
- **Copyright**: Copyright © 2025 Isaac H. Kim, Tuomas Laakkonen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24982v1 (`arXiv:2512.24982v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **`Cslib.Quantum`** (`CslibFrontier.Computability.Circuit.Quantum.*`): `Circuit`, `PlacedGate`, `Gate`, `Gate.hadamard`, `Gate.not`, `Gate.pauliZ`, `Gate.phaseS`, `Gate.phaseT`, `Gate.cnot`, `Gate.toffoli`, `Circuit.IsOver`, `Circuit.matrix`, `Circuit.mapWires`, `place`, `wire1`, `wire2`, `wire3`.
- **`PaperLib`** (`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`): `InformationTheory.Coding.PauliOp`, `PauliOp.ofLocalFactors`, `PauliOp.toMatrix`.
- **`Mathlib`**: `GaloisField`, `Matrix.charpoly`, `Matrix.minpoly_dvd_charpoly`, `Module.finrank`, `LinearMap.ker`, `Polynomial.irreducible`, `Nat.clog`, `Real.logb`, `Real.pi_lt_d4`, `unitaryGroup`.

## Main Results Mapping

All declarations live in `namespace Papers.arxiv_2512_24982` and are re-exported by [Papers/arxiv_2512_24982.lean](Papers/arxiv_2512_24982/).

| Source result (`arXiv:2512.24982v1`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (Section 3.1, Generalized Jordan Normal Form) | `generalized_jordan_normal_form` | `RationalCanonicalForm.lean` |
| Lemma 1 (Section 3.1, controlled companion matrix) | `controlled_companion_matrix` | `CompanionCNOT.lean` |
| Lemma 2 (Section 3.1, controlled `(x+1)^d` companion matrix) | `controlled_xp1_companion` | `CompanionCNOT.lean` |
| Theorem 2 (Section 3.1, approximately optimal Toffoli-count) | `controlled_cnot_toffoliCount`, `controlled_cnot_approx_optimal` | `ControlledCNOT.lean`, `Optimality.lean` |
| Lemma 3 (Section 3.2, toggle detection for Hermitian unitaries) | `toggle_hermitian_borrowed`, `toggle_hermitian_no_ancilla` | `ToggleDetection.lean` |
| Lemma 4 (Section 3.2, controlled cyclic shift depth) | `controlled_cyclic_shift_depth` | `ControlledCNOTDepth.lean` |
| Theorem 3 (Section 3.2, constant Toffoli-depth without ancillas) | `controlled_cnot_constant_depth` | `ControlledCNOTDepth.lean` |
| Theorem 4 (Section 3.3, Toffoli-depth 1 with `2n - 1` clean ancillas) | `controlled_cnot_depth_one`, `controlled_cnot_depth_one_of_rcf` | `DepthOneCNOT.lean`, `DepthOneCNOTReduced.lean` |
| Lemma 5 (Section 4.1, controlled `S`-layer depth) | `controlled_phaseS_layer_depth`, `controlled_phaseS_layer_borrowed` | `ControlledPhaseLayers.lean` |
| Theorem 5 (Section 4.1, controlled Clifford circuits) | `controlled_clifford_constant_depth`, `controlled_clifford_constant_depth_tight` | `ControlledClifford.lean` |
| Lemma 6 (Section 4.2, controlled `T`-layer depth) | `controlled_phaseT_layer_depth`, `controlled_phaseT_layer_borrowed` | `ControlledTLayer.lean` |
| Theorem 6 (Section 4.2, controlled Clifford+T circuits) | `controlled_cliffordT_constant_overhead` | `ControlledCliffordT.lean` |
| Selinger (2013) `T`-depth-1 Toffoli (Sections 3.3, 5.1–5.2) | `circuitSelingerToffoli`, `selinger_toffoli_tDepth_one` | `SelingerToffoli.lean` |
| Section 5.1 catalysis | `catalysis_precision_bound`, `exists_primitive_poly_zmod2`, `catalystVec_norm_sq`, `catalystVec_is_eigenvector`, `catalysis_phase_kickback` | `Applications.lean` |
| Section 5.2 permutation / swap test | `cnotUnitary_permGL_apply`, `controlled_permutation_depth_one` | `Applications.lean` |
| Section 6 order-`2^k` footnote | `gl_zmod2_order_pow_two_bound`, `symplectic_order_pow_two_bound` | `Applications.lean` |
| Lemma 7 (Appendix A, no `X`/`Y` control stabilizers) | `no_x_stabilizers` | `Optimality.lean` |
| Lemma 8 (Appendix A, generalized stabilizer count) | `card_genStab_controlled_cnot`, `finrank_genStabSubspace_controlled_cnot` (see Formalization Notes) | `Optimality.lean` |
| Lemma 9 (Appendix A, `(x+1)^d` blocks vs. eigenspace dimension) | `eigenblocks_eq_finrank_ker` | `RationalCanonicalForm.lean` |
| Theorem 7 (Appendix A, factor-`3/2` approximate optimality) | `controlled_cnot_toffoli_lower_bound`, `controlled_cnot_toffoli_lower_bound_no_ancilla`, `controlled_cnot_toffoli_lower_bound_borrowed` | `Optimality.lean` |
| Theorem 8 (Appendix A, approximate optimality of depth constructions) | `depth_constructions_approx_optimal` | `Optimality.lean` |
| Joint non-vacuity witnesses | `witness_nontrivial_cnot_three_qubit`, `witness_nontrivial_cliffordT_four_qubit` | `Applications.lean` |

## Module Structure

All modules reside under `Papers/arxiv_2512_24982/`:

- `Defs.lean` — Gate sets (`cnotGateSet`, `cliffordGateSet`, `cliffordToffoliGateSet`, `cliffordTGateSet`, `tOnlySet`, `toffoliOnlySet`), `controlledUnitary`, `cnotUnitary`, clean/borrowed ancilla semantics, and `ImplementsWithXMeasurement`.
- `RationalCanonicalForm.lean` — Primary rational canonical form over arbitrary fields (Theorem 1), Pascal-matrix similarity for `(X + 1)^d` companion blocks, and eigenvalue-1 eigenspace counting (Lemma 9).
- `CircuitDepth.lean` — Subset-filtered `gateCount` and `gateDepth` (`toffoliCount`, `tCount`, `toffoliDepth`, `tDepth`), parallel-composition depth bounds, and layered Clifford+T decomposition.
- `CompanionCNOT.lean` — Controlled SWAP and controlled companion-matrix CNOT circuits (Lemmas 1–2) and permutation/reversal matrices in `GL_n(𝔽₂)`.
- `ControlledCNOT.lean` — Block-diagonal controlled CNOT construction achieving `n - c` Toffoli gates (Theorem 2).
- `MeasurementAssisted.lean` — `X`-basis measurement uncomputation identities and Hadamard/diagonal circuit matrix lemmas.
- `SymplecticClifford.lean` — Binary symplectic group `Sp(2n, 𝔽₂)` and `SL`/`GL` Bruhat/transvection decompositions over `𝔽₂`.
- `ToggleDetection.lean` — Constant-depth toggle-detection gadgets for commuting involutions with borrowed ancillas and without ancillas (Lemma 3).
- `DepthOneCNOT.lean` & `DepthOneCNOTReduced.lean` — Measurement-assisted Toffoli-depth-1 controlled CNOT circuits with `2n - 1` ancillas and `n` Toffolis (Theorem 4) and reduced `(n - c')`-block variant.
- `CliffordAction.lean` & `ControlledCNOTDepth.lean` — Constant-depth controlled cyclic shift (Lemma 4) and Toffoli-depth-`≤ 12`, Toffoli-count-`≤ 2n` controlled CNOT circuits without ancillas (Theorem 3).
- `CliffordTCompile.lean` — Exact compilation of Toffoli and `CCZ` gates into `cliffordTGateSet` (`T`-count `7`, `T`-depth `≤ 3`) and phase-gate identities.
- `CliffordCanonicalForm.lean` — Canonical Clifford decomposition (`-H-C-P-C-P-C-H-P-C-P-C-`) over `cliffordGateSet` realizing any symplectic Clifford action up to Pauli/global phase.
- `PauliBasis.lean` & `StabilizerNullity.lean` — `n`-qubit Pauli basis orthogonality, unitary Pauli function `unitaryPauliFn`, generalized stabilizers `genStab`, and unitary stabilizer nullity subadditivity (`ν(U) ≤ 3 · toffoliCount(W)` with clean or borrowed ancillas).
- `ControlledPhaseLayers.lean` — Constant-depth controlled `S`-layer and disjoint `CZ`-layer constructions (Lemma 5).
- `Optimality.lean` — Lower-bound proof via unitary stabilizer nullity (Lemmas 7–8, Theorems 7–8, and the combined factor-of-`3/2` optimality in Theorem 2).
- `ControlledClifford.lean` — Constant `T`-depth, linear `T`-count controlled Clifford circuits with no ancillas (Theorem 5, both the paper's `≤ 280` bound and the tighter `≤ 67` bound).
- `ControlledTLayer.lean` & `ControlledCliffordT.lean` — Constant-depth controlled `T`-layer (Lemma 6) and controlled Clifford+T compilation with `T`-depth `≤ 336d + 67` and `T`-count `≤ 106t + 37n` without ancillas (Theorem 6).
- `SelingerToffoli.lean` — Exact Selinger (2013) `T`-depth-1, `T`-count-7 Toffoli construction using `4` clean ancillas.
- `Applications.lean` — Section 5.1 universal rotation catalysis, Section 5.2 `T`-depth-1 controlled permutations, Section 6 footnote order-`2^k` bounds in `GL_n(𝔽₂)` and `Sp(2n, 𝔽₂)`, and non-degenerate 3-qubit and 4-qubit joint witnesses.

## Formalization Notes

- **Boundary hypothesis in Lemma 8 (Appendix A, `arXiv:2512.24982v1`)**: Lemma 8 states that for any CNOT circuit $C$, the controlled circuit $c(C)$ has exactly $2^{2\lambda + 1}$ generalized stabilizers, where $\lambda$ is the number of linearly independent eigenvectors of the parity matrix of $C$ over $\mathbb{F}_2$. The proof invokes Lemma 7 (Appendix A), which explicitly assumes $C \neq I$, but this hypothesis is omitted from the statement of Lemma 8. When $C = I$ on $n$ target qubits, $c(I) = I_{n+1}$ stabilizes all $4^{n+1} = 2^{2n + 2}$ Pauli strings, whereas $\lambda = \dim_{\mathbb{F}_2} \ker(I_n + I_n) = n$ yields $2^{2\lambda + 1} = 2^{2n + 1}$ (missing the Pauli strings with $X$ or $Y$ on the control qubit). This boundary case is recorded formally under standard Lean axioms by `Papers.arxiv_2512_24982.counterexample_eigenstabs_identity` (all $n$) and `Papers.arxiv_2512_24982.counterexample_eigenstabs_identity_one` ($n = 1$: $16 \neq 8$), while `Papers.arxiv_2512_24982.card_genStab_controlled_cnot` establishes the exact $2^{2\lambda + 1}$ count under the sharp hypothesis `hA : A ≠ 1`. All downstream results (Theorems 7, 2, and 8) hold unconditionally for every $A \in GL_n(\mathbb{F}_2)$, since for $A = I$ the number of $(X+1)$-blocks equals $n$ and the Toffoli lower bound reduces to $0$.

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2512_24982
lake exe axioms --module Papers.arxiv_2512_24982
lake exe runLinter --no-build
```
