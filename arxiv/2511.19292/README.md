# Efficient Equivalent of Shallow Quantum Hashing (`arXiv:2511.19292`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Efficient Equivalent of Shallow Quantum Hashing* by Ilnar Zinnatullin and Alexander Vasiliev (`arXiv:2511.19292v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Efficient Equivalent of Shallow Quantum Hashing*
- **Author(s)**: Ilnar Zinnatullin, Alexander Vasiliev
- **Copyright**: Copyright © 2025 Ilnar Zinnatullin, Alexander Vasiliev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19292 (`arXiv:2511.19292v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2511_19292` and build directly on the canonical quantum circuit model from `CslibFrontier.Computability.Circuit.Quantum` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.controlled`) and `Mathlib`:

- [Preliminaries.lean](Papers/arxiv_2511_19292/Preliminaries.lean) — Section 2: additive characters on `ZMod q`, `ε`-biased sets (`bias`, `IsEpsBiased`, shift invariance `bias_shift`, cosine-sum bound `abs_sum_cos_div_card_le_of_isEpsBiased`), single-qubit `y`-rotation `ryGate` (`R_y(θ)`), multi-qubit controlled gates `multiControlled`, ASAP parallel-layer circuit depth `circuitDepth`, and quantum hashing collision resistance (`IsEpsOrthogonal`, `IsEpsResistant`, `CollisionResistanceEquiv`).
- [SingleQubitHash.lean](Papers/arxiv_2511_19292/SingleQubitHash.lean) — Section 3: tensor-product states, single-qubit amplitude-form quantum hashing `singleQubitHash` (`ψ_S`) and circuit `singleQubitHashCircuit`, Lemma 1 (`scalar_product_singleQubitHash`), and Lemma 2 (`exists_collisionResistant_singleQubitHash` and `exists_finset_collisionResistant_singleQubitHash`) proved from first principles via the exact character-sum second moment `∑_{a ∈ ZMod q} cos²(π a x / q) = q / 2`.
- [ShallowHash.lean](Papers/arxiv_2511_19292/ShallowHash.lean) — Section 4: MSB-first binary encoding `bitsOfFin`, block-diagonal controlled unitaries `blockDiagGate`, uniformly controlled rotation circuit `ucrCircuit` (Fig. 3), shallow decomposition `shallowUcrCircuit` (Fig. 4), Lemma 3 (`shallow_ucr_circuit_equiv`), amplitude-form and shallow quantum hashing circuits (`standardHashCircuit`, `shallowHashCircuit`, `shallowHash`), and Lemma 4 (`scalar_product_shallowHash`).
- [EquivalentCircuit.lean](Papers/arxiv_2511_19292/EquivalentCircuit.lean) — Section 5: `(n + 1)`-qubit single-qubit equivalent hash `equivSingleQubitHash` and depth-`1` circuit `equivSingleQubitCircuit` (Fig. 6), Lemma 5 (`shallowHash_inner_eq_equivSingleQubitHash`, `shallowHash_collisionResistanceEquiv`, and modular-sum variant `shallowHash_collisionResistanceEquiv_modSum`), Corollary 1 (`shallowHashCircuit_collisionResistanceEquiv_singleQubit`), and concrete non-degenerate non-vacuity witness `nonvacuity_witness_mod5`.
- [arxiv_2511_19292.lean](Papers/arxiv_2511_19292/) — package root importing all four modules.

## Formalized Results

| Source item (`arXiv:2511.19292v1`) | Lean 4 declaration(s) |
| :--- | :--- |
| Section 2, bias shift invariance | `Papers.arxiv_2511_19292.bias_shift` |
| Section 2, cosine bound for `ε`-biased sets | `Papers.arxiv_2511_19292.abs_sum_cos_div_card_le_bias`, `abs_sum_cos_div_card_le_of_isEpsBiased` |
| Section 3, Lemma 1 (inner product of single-qubit quantum hash) | `Papers.arxiv_2511_19292.scalar_product_singleQubitHash`, `norm_inner_singleQubitHash` |
| Section 3, Lemma 2 (`O(log q)` collision-resistant single-qubit hash) | `Papers.arxiv_2511_19292.exists_collisionResistant_singleQubitHash`, `exists_finset_collisionResistant_singleQubitHash` |
| Section 4, Lemma 3 (equivalence of Figs. 3 and 4) | `Papers.arxiv_2511_19292.shallow_ucr_circuit_equiv`, `shallowHashCircuit_equiv_ucr` |
| Section 4, Lemma 4 (inner product of shallow quantum hash) | `Papers.arxiv_2511_19292.scalar_product_shallowHash` |
| Section 5, Lemma 5 (collision-resistance equivalence, Eqs. (4)–(5)) | `Papers.arxiv_2511_19292.shallowHash_inner_eq_equivSingleQubitHash`, `shallowHash_collisionResistanceEquiv`, `shallowHash_collisionResistanceEquiv_modSum` |
| Section 5, Corollary 1 (depth-`1` single-qubit circuit equivalence, Figs. 5 and 6) | `Papers.arxiv_2511_19292.shallowHashCircuit_collisionResistanceEquiv_singleQubit`, `equivSingleQubitCircuit_depth`, `equivSingleQubitCircuit_isOver_ry` |
| Non-vacuity witness (`q = 5`, `n = 2`, `3` qubits, `ε = 1 / 4`, and `1 / 2`-biased `{0, 1} ⊂ ZMod 3`) | `Papers.arxiv_2511_19292.nonvacuity_witness_mod5` |

## Formalization Notes

- **Canonical `ZMod q` representatives and modular invariance**: In `singleQubitHash`, `shallowHash`, and `equivSingleQubitHash`, elements of `ZMod q` are evaluated via their canonical integer representatives `ZMod.val ∈ {0, …, q - 1}`. With canonical integer differences and sums, the signed inner-product identities of Lemmas 1, 4, and 5 hold verbatim. We additionally prove `norm_inner_singleQubitHash`, `standardHashState_linearComb_eq_shallowHash`, and `shallowHash_collisionResistanceEquiv_modSum`, establishing that the state `shallowHash`, the inner-product moduli `|⟨· | ·⟩|`, and `ε`-collision resistance are invariant under reducing `x₁ - x₂`, `f(S, j)`, and `∑_{l=0}^{n-1} s_l` modulo `q`.
- **Register width of amplitude-form and shallow quantum hashing**: Amplitude-form hashing (Eq. (1), Fig. 2) and shallow hashing (Fig. 5) act on `n + 1` qubits (`n = log₂ d` control qubits together with `1` target rotation qubit), matching the circuits in Sections 4–5 and the `(n + 1)`-qubit equivalent single-qubit circuit (Fig. 6).
- **Parameter families vs. strict subsets in Lemma 2**: Lemma 2 is proved both for `n`-element parameter tuples `Fin n → ZMod q` across all `q ≥ 2` and all `ε > 0` (`exists_collisionResistant_singleQubitHash`), and for strict duplicate-free subsets `Fin n ↪ ZMod q` of size `O(log q)` across all sufficiently large `q ≥ q₀(ε)` (`exists_finset_collisionResistant_singleQubitHash`).
- **Self-contained proof of Lemma 2**: In the source paper, the existence step of Lemma 2 refers to Vasiliev (2023, Lemma 2). Here it is proved directly under standard Lean axioms via the exact character-sum second moment `sum_cos_sq_zmod_eq` and an averaging argument over parameter tuples and injections.
