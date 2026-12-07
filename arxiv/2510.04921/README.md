# Improved Clifford operations in constant commutative depth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard Cleve, Zhiqian Ding, and Luke Schaeffer, *"Improved Clifford operations in constant commutative depth"* (`arXiv:2510.04921`).

Every definition, lemma, theorem, corollary, and appendix result in the compiled paper is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_04921`.

## Source & Attribution

- **Title**: *Improved Clifford operations in constant commutative depth*
- **Author(s)**: Richard Cleve, Zhiqian Ding, Luke Schaeffer
- **Copyright**: Copyright © 2025 Richard Cleve, Zhiqian Ding, Luke Schaeffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04921 (`arXiv:2510.04921v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Results

1. **Prefix Sum in constant commutative depth and `Θ(n log n)` size (Section 3, Theorem 1, Appendices A–B)**:
   - Exploits the Ladner–Fischer factorization `P = R · L`, proves the Hadamard/anti-transpose conjugation symmetry `R = H^{⊗n} rev · L⁻¹ · rev H^{⊗n}` (Lemma 1), and proves exact/asymptotic `Θ(n log n)` Hamming-weight bounds on `L, R, L⁻¹, R⁻¹` and their pruned submatrices for arbitrary even `n` (Lemma 2, Appendix A).
   - Constructs a commutative-depth-15 circuit for `P ⊕ P` (Section 3.2) and derives an in-place commutative-depth-16 circuit for even `n` and commutative-depth-17 circuit for odd `n` with gate count `Θ(n log n)` (Theorem 1, Section 3.3, Appendix B).

2. **Arbitrary Linear and Clifford Operations in Constant Commutative Depth (Section 4.1–4.2)**:
   - Proves Thompson's commutator theorem over `𝔽₂` for all `n ≥ 3`: every `M ∈ GL(n, 𝔽₂)` is a single group commutator `P Q P⁻¹ Q⁻¹` (Theorem 2).
   - Proves the invertible upper-left block lemma (Lemma 3) and Schur complement block factorization (Lemma 4).
   - Constructs a commutative-depth-10 CNOT circuit for any `2m × 2m` invertible binary matrix with invertible top-left `m × m` block (`m ≥ 3`, Theorem 3), and a commutative-depth-11 CNOT circuit for an arbitrary `M ∈ GL(2m, 𝔽₂)` for all `m` (Corollary 1).
   - Proves the Bravyi–Maslov 6-layer Clifford decomposition `S–CNOT–CZ–S–CZ–S` (Theorem 4) via symplectic action on Pauli strings, yielding a commutative-depth-16 circuit with no ancillas for any `2m`-qubit Clifford unitary (Corollary 2).

3. **Counting Lower Bounds (Section 4.3)**:
   - Proves exact cardinality formulas and explicit lower bounds for `GL(n, 𝔽₂)`, `Sp(2n, 𝔽₂)`, and the projective Clifford group `CliffordQuot n`.
   - Proves that some linear operation on `n` bits requires CNOT commutative depth `≥ 4` for `n ≥ 14` (Theorem 5).
   - Proves that some Clifford operation on `n` qubits requires commutative depth `≥ 4` over standard Clifford gates, generalized CNOT gates (`n ≥ 29`), and generalized CNOT + SWAP gates (Theorem 6).
   - Proves the depth–size tradeoff for all `n`: some `n`-qubit Clifford operation requires either commutative depth `d ≥ n / 5` or at least `n² / (2 (1 + log₂ d))` two-qubit gates; in particular, any `O(1)` commutative-depth circuit family requires `Ω(n²)` gates (Final Theorem).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2.1, Commutative depth (L299–338) | `IsCommutingLayer`, `LayeredCircuit`, `LayeredCircuit.{depth,size,twoQubitSize,matrix,eval}` | `Defs` |
| Section 2.2, Linear permutations & Prefix Sum `P` (L339–373) | `linearPermUnitary`, `prefixSumMatrix`, `prefixSumGL`, `prefixSumUnitary` | `LinearOps`, `PrefixSum` |
| Section 2.3–2.4, Linear additions & `M ⊕ M⁻¹` (L374–467) | `lowerAddGL`, `upperAddGL`, `lowerAddLayer`, `upperAddLayer`, `blockDiag_mul_inv_eq_add_layers`, `blockDiag_inv_mul_eq_add_layers`, `blockDiag_mul_inv_eq_upper_layers`, `blockDiag_inv_mul_eq_upper_layers` | `LinearOps` |
| Theorem 1 (`thm:prefix-sum`, L221) | `thm_prefix_sum_even`, `thm_prefix_sum_odd`, `thm_prefix_sum` | `PrefixSumCircuit` |
| Lemma 1, Section 3.1 (L704) | `ladnerR_eq_hadamard_conj_ladnerL`, `ladnerL_eq_hadamard_conj_ladnerR` | `PrefixSum` |
| Lemma 2, Section 3.1 & Appendix A (L723, L1172–1265) | `matrixWeight_ladnerL`, `matrixWeight_ladnerR`, `matrixWeight_ladnerL_le`, `matrixWeight_ladnerLInv_le`, `matrixWeight_ladnerRInv_le`, `matrixWeight_prunedL_le`, `matrixWeight_prunedR_eq`, `matrixWeight_prunedLInv_le`, `matrixWeight_prunedRInv_eq`, `matrixWeight_prunedL_ge` | `PrefixSum` |
| Appendix A Lemma (anti-transpose, L1261) | `antiTranspose_eq_rev_mul_transpose_mul_rev`, `hadamardAll_conj_rev_inv_rev` | `LinearOps` |
| Section 3.2, `P ⊕ P` in depth 15 (L729–823) | `prefixSumDoubleCircuit`, `depth_prefixSumDoubleCircuit`, `matrix_prefixSumDoubleCircuit`, `size_prefixSumDoubleCircuit_le`, `size_prefixSumDoubleCircuit_ge` | `PrefixSumDouble` |
| Section 3.3 & Appendix B, arbitrary even/odd `n` (L824–855, L1268–1386) | `prunedL`, `prunedR`, `prunedRGL_mul_prunedLGL`, `prefixSumTwoOddCircuit`, `prefixSumFourMulCircuit` | `PrefixSum`, `PrefixSumCircuit` |
| Lemma 3 (`lem:invertible_upper_block_2`, L862) | `lem_invertible_upper_block`, `lem_invertible_upper_block_lt` | `LinearCircuits` |
| Lemma 4 (`lem:schur`, L891) | `lem_schur`, `lem_schur_zmod2` | `LinearCircuits` |
| Theorem 2 (`thm:commutator`, L917) | `thm_commutator`, `thm_commutator_mat` | `Thompson` |
| Theorem 3 (`thm:ten_layers`, L923) | `thm_ten_layers` | `LinearCircuits` |
| Corollary 1 (`cor:main_linear`, L1048) | `cor_main_linear` | `LinearCircuits` |
| Theorem 4 (`thm:decompose_clifford`, L1060) | `thm_decompose_clifford` | `CliffordDecomp` |
| Corollary 2 (`cor:main_clifford`, L1065) | `cor_main_clifford` | `CliffordDecomp` |
| Theorem 5 (`thm:lower_bound_linear`, L1076) | `thm_lower_bound_linear_explicit`, `thm_lower_bound_linear` | `LowerBoundsLinear` |
| Theorem 6 (`thm:lower_bound_clifford`, L1101) | `thm_lower_bound_clifford_explicit`, `thm_lower_bound_clifford`, `thm_lower_bound_clifford_standard`, `thm_lower_bound_clifford_with_swap` | `LowerBounds` |
| Final Theorem, depth–size tradeoff (L1124–1155) | `thm_clifford_depth_size_tradeoff`, `cor_clifford_const_depth_size` | `LowerBounds` |

## Module Structure

- `Papers/arxiv_2510_04921.lean` — Root entry point re-exporting all submodules with non-degenerate example witnesses.
- `Papers/arxiv_2510_04921/Defs.lean` — Commutative layers (`IsCommutingLayer`), layered circuits (`LayeredCircuit`), gate sets (`cnotGateSet`, `cliffordGateSet`, `generalizedCliffordGateSet`), generalized CNOT gates `C(P, Q)`, projective equality (`UpToPhase`), and Clifford unitaries (`IsCliffordUnitary`).
- `Papers/arxiv_2510_04921/LinearOps.lean` — Linear permutation unitaries (`linearPermUnitary`), lower/upper addition layers, block-diagonal `M ⊕ M⁻¹` decompositions, transversal Hadamard layers, and anti-transpose identities.
- `Papers/arxiv_2510_04921/PrefixSum.lean` — Prefix sum matrix `P`, Ladner–Fischer factors `L, R` and inverses, Hadamard conjugation symmetry (Lemma 1), sparsity/weight bounds (Lemma 2, Appendix A), and pruned submatrices for arbitrary even sizes (Appendix B).
- `Papers/arxiv_2510_04921/PrefixSumDouble.lean` — Commutative-depth-15 construction for `P ⊕ P` and `Θ(n log n)` gate count bounds.
- `Papers/arxiv_2510_04921/PrefixSumCircuit.lean` — In-place Prefix Sum circuits for arbitrary even (`depth = 16`) and odd (`depth = 17`) qubit counts (Theorem 1).
- `Papers/arxiv_2510_04921/ThompsonKrylov.lean` — Krylov/companion matrix reductions, Jordan blocks over `𝔽₂`, and small base commutator witnesses.
- `Papers/arxiv_2510_04921/ThompsonCompanion.lean` — Commutator decomposition of companion matrices of degree `≥ 3` over `𝔽₂`.
- `Papers/arxiv_2510_04921/ThompsonBlocks.lean` — Block-coupling commutator decompositions for rational canonical form components over `𝔽₂`.
- `Papers/arxiv_2510_04921/Thompson.lean` — Full proof of Thompson's commutator theorem for `GL(n, 𝔽₂)` (`n ≥ 3`, Theorem 2).
- `Papers/arxiv_2510_04921/LinearCircuits.lean` — Invertible upper-left block lemma (Lemma 3), Schur complement factorization (Lemma 4), depth-10 (Theorem 3), and depth-11 (Corollary 1) linear circuits.
- `Papers/arxiv_2510_04921/CliffordSymplectic.lean` — Pauli string algebra, symplectic representation `IsSymplectic`, single-qubit Clifford layers, and CZ graph layers.
- `Papers/arxiv_2510_04921/CliffordDecomp.lean` — Symplectic factorization, Bravyi–Maslov 6-layer Clifford decomposition (Theorem 4), and depth-16 Clifford circuits (Corollary 2).
- `Papers/arxiv_2510_04921/CliffordQuot.lean` — Projective Clifford group quotient `CliffordQuot n` and exact cardinality equivalence `|Sp(2n, 𝔽₂)| · 4ⁿ`.
- `Papers/arxiv_2510_04921/CountingBounds.lean` — Exact cardinalities and explicit lower bounds for `GL(n, 𝔽₂)`, `Sp(2n, 𝔽₂)`, and `CliffordQuot n`.
- `Papers/arxiv_2510_04921/LowerBoundsLinear.lean` — Commutative CNOT layer counting and depth `≥ 4` lower bound for linear operations (Theorem 5).
- `Papers/arxiv_2510_04921/LowerBoundsHelpers.lean` — Axis-to-`Z` single-qubit Clifford conjugations, single-qubit Clifford layer closure, and CZ edge matrix algebra.
- `Papers/arxiv_2510_04921/LowerBoundsCommute.lean` — Structural decomposition of commuting generalized CNOT + single-qubit layers and multi-layer telescoping into single-qubit and CZ layers.
- `Papers/arxiv_2510_04921/LowerBounds.lean` — Commutative depth `≥ 4` lower bounds for Clifford operations (Theorem 6, with and without SWAP gates) and the depth–size tradeoff theorem (Final Theorem).

## Upstream Libraries Reused

- **Cslib** (`Cslib.Quantum.*`, `Cslib.BitString`): `Gate`, `PlacedGate`, `Circuit`, `Qubits`, `pauliString`, `pauliXPow`, `pauliZPow`, `sum_pauliTwirl`, `unitaryEquiv`, `ket`, `signVal`.
- **Mathlib**: `Matrix`, `GL`, `unitaryGroup`, `ZMod 2`, `Polynomial`, `Subgroup.closure`, `Equiv.Perm`, `Fintype`, `Finset`, `Real.logb`, `Real.exp`.
