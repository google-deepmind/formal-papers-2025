# Breaking a 5-Bit Elliptic Curve Key using a 133-Qubit Quantum Computer (`arXiv:2507.10592`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Breaking a 5-Bit Elliptic Curve Key using a 133-Qubit Quantum Computer*
- **Author(s)**: Steve Tippeconnic
- **Copyright**: Copyright © 2025 Steve Tippeconnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10592 (`arXiv:2507.10592v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 the mathematical derivation, gate-level quantum circuit
construction, Fourier interference analysis, and classical modular-inversion post-processing from
Sections 1–11 and the Qiskit circuit specification of Steve Tippeconnic's preprint
(`arXiv:2507.10592`). All theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers the noiseless mathematical model of the algorithm for general `n`-bit
order-`2 ^ n` cyclic elliptic-curve subgroups (`n ≥ 1`, `3n` qubits) and specializes to the
paper's `5`-bit (`15`-qubit, `N = 32`, `k = 7`) instance, instantiated on a concrete order-`32`
elliptic curve `y² = x³ + x` over `𝔽₃₁`. Empirical hardware telemetry on `ibm_torino` (physical
qubit calibration, transpiled gate depth `67,428`, shot histograms, and visualization plots) lies
outside the mathematical theorem scope.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2507_10592` and are re-exported by
`Papers/arxiv_2507_10592.lean`:

- **`Papers/arxiv_2507_10592/GroupEncoding.lean`** (`arXiv:2507.10592`, Section 1):
  - `cyclicSubgroupEncoding` and `ellipticSubgroupEncoding`: additive group isomorphism
    `ZMod N ≃+ AddSubgroup.zmultiples P` on Mathlib's `WeierstrassCurve.Affine.Point` and
    TauCeti's `TauCeti.PointedWeierstrassCurve.exactOrder`.
  - `cyclicSubgroupEncoding_add`, `linearComb_eq_zmod_smul`, `nsmul_eq_sum_testBit`: modular
    addition law `(x • P) + (y • P) = ((x + y) % N) • P`, public-key linear combination
    `a • P + b • (k • P) = (a + k * b) • P`, and bitwise binary decomposition.
  - `ellipticCurve31`, `generatorP31`, `publicKeyQ31`, `addOrderOf_generatorP31`,
    `pointedCurve31_mem_exactOrder`, `seven_smul_generatorP31`: concrete nonsingular elliptic
    curve `y² = x³ + x` over `ZMod 31` with generator `P = (6, 6)` of exact order `32` and
    `Q = 7 • P = (12, 29)`.
- **`Papers/arxiv_2507_10592/ShorCore.lean`** (`arXiv:2507.10592`, Sections 3–10):
  - `twoRegQFT`, `ecdlpOracleUnitary`, `shorSuperpositionState`, `shorOracleState`,
    `shorFinalState`, `shorOutcome`, `ridgeFinset`: register-level Shor ECDLP states and marginal
    measurement distribution on `Cslib.Quantum.qft`, `onFirst`, `onSecond`, `measure`, and
    `Cslib.Probability.PMF.uniformOfFinset`.
  - `interference_char_sum_of_unit`, `shorFinalState_apply_of_one`,
    `norm_shorFinalState_apply_sq_of_one`, `shorOutcome_eq_uniformOfFinset`: exact Fourier
    character-sum interference, point-register phase independence, and uniform measurement
    distribution over the `N`-element ridge `{(u, k * u)}`.
  - `recoverKey_eq_of_ridge`, `shorOutcome_recover_prob`, `shorOutcome_recover_prob_pow_two`,
    `iidShots`, `shorOutcome_multiShot_recover_prob_pow_two`,
    `paperRecoverKey_eq_of_add_mul_eq_zero`, `zmod_inv_inv_of_coprime`,
    `paper_reported_postprocessing_arithmetic`: classical modular-inversion recovery, exact
    single-shot recovery probability `φ(N) / N` (`1 / 2` for `N = 2 ^ n`, `n ≥ 1`), `S`-shot
    independent recovery probability `1 - (1 / 2) ^ S`, and verification of the reported `ZMod 32`
    arithmetic rows (`(1, 9) → 7`, `(11, 3) → 7`, `(25, 1) → 7`, etc.).
- **`Papers/arxiv_2507_10592/Circuit.lean`** (`arXiv:2507.10592`, Sections 2–7 & Qiskit
  implementation):
  - `bitsToZMod`, `bitRev`, `threeRegEquiv`, `hadamardLayerCirc`, `addConstGate`,
    `ctrlAddConstGate`, `ecdlpOracleCirc`, `qftGate`, `qftNoSwapsGate`, `shorEcdlpCirc`,
    `shorEcdlpNoSwapsCirc`, `parseNoSwapsAB`: genuine `3n`-qubit (`15`-qubit for `n = 5`)
    gate-level circuits in `Cslib.Quantum.Circuit (3 * n)` matching the paper's Hadamards,
    bitwise controlled constant-adders, and both standard and `do_swaps=False` QFTs.
  - `hadamardLayerCirc_run_zero_apply`, `ecdlpOracleCirc_eval_ket`,
    `shorOracleCirc_run_zero_apply`, `shorEcdlpCirc_run_zero_apply`,
    `shorEcdlpCirc_measure_eq_shorOutcome`, `shorEcdlpNoSwapsCirc_bitRev_measure_eq`: exact
    amplitude and measurement-distribution equivalence with `ShorCore`.
- **`Papers/arxiv_2507_10592/Main.lean`**:
  - `publicKeyIndex`, `shor_ecdlp_end_to_end`, `shor_ecdlp_5bit_concrete_witness`: end-to-end
    `n`-bit elliptic-curve key recovery theorem (constructing the oracle strictly from the public
    point `Q`) and its unconditional `5`-bit (`15`-qubit) instantiation on `ellipticCurve31`.
  - `paper_interference_identity_false`, `paper_interference_witness_values`,
    `paper_interference_rescaled_ridge_false`, `paper_reported_pairs_zero_prob_under_spec`,
    `paper_code_qIdx_23_ridge_and_zero_prob`, `paper_swapped_oracle_matches_step10`,
    `paper_swapped_oracle_32_examples`: compiling formalization-note counterexamples and companion
    repaired formulations.

## Formalization Notes

During formalization of `arXiv:2507.10592`, three statement discrepancies between the preprint's
formulas/code and the exact noiseless Fourier analysis were identified and formally verified under
standard Lean axioms:

1. **Interference normalization and Fourier-dual ridge equation (`arXiv:2507.10592`,
   Sections 8–10).**
   For the oracle `f(a, b) = (a + k * b) mod 32` (Section 5) and positive-phase QFT
   `e^{2πi (a u + b v) / 32}` (Section 7), substituting `a ≡ p - k * b (mod 32)` into
   `a * u + b * v` gives `p * u + b * (v - k * u)`. Consequently:
   - The normalized character sum `(1 / 32) ∑_{a + k b ≡ 0} e^{2πi (a u + b v) / 32}` equals
     `1` when `v - k * u ≡ 0 (mod 32)` and `0` otherwise (`interference_char_sum_zero`), while
     the post-QFT state amplitude has prefactor `1 / 32²` and evaluates to
     `(1 / 32) e^{2πi p u / 32} δ_{v ≡ k u}` (`shorFinalState_apply_of_one`), yielding marginal
     measurement probability `(1 / 32) δ_{v ≡ k u}` (`shorOutcome_apply_of_one`).
   - By contrast, the literal equation in Section 8 writes
     `(1 / 32) ∑_{a, b} e^{2πi (a u + b v) / 32} δ_{a + k b ≡ 0} = (1 / 32) δ_{u + k v ≡ 0}`
     and Section 9 identifies the ridge as `u + k * v ≡ 0 (mod 32)` rather than the dual
     orthogonal complement `v - k * u ≡ 0 (mod 32)`. Both the literal identity and its rescaled
     amplitude form are disproved at `k = 7` by `Papers.arxiv_2507_10592.paper_interference_identity_false`,
     `Papers.arxiv_2507_10592.paper_interference_witness_values`, and
     `Papers.arxiv_2507_10592.paper_interference_rescaled_ridge_false` (at `(1, 9)`, where
     `1 + 7 * 9 ≡ 0`, the true amplitude is `0`, while at `(1, 7)` the true sum is `1` and true
     probability is `1 / 32`).
   - Under the stated oracle `f(a, b) = a + 7b mod 32`, all three pairs reported as recovering
     `k = 7` (`(1, 9)`, `(11, 3)`, `(25, 1)` in Section 10 and the Results section) have exact
     ideal measurement probability `0` (`Papers.arxiv_2507_10592.paper_reported_pairs_zero_prob_under_spec`).
   - **Repaired formulation:** On the true ridge `v = k * u`, key recovery uses
     `recoverKey u v = v * u⁻¹` for `gcd(u, N) = 1` (`recoverKey_eq_of_ridge`,
     `shor_ecdlp_end_to_end`). Conversely, if the oracle instead computes
     `f_swap(a, b) = k * a - b mod N`, then the ideal distribution concentrates uniformly on
     `u + k * v = 0`, matching Step 10's `paperRecoverKey u v = (-u) * v⁻¹` and giving
     probability `1 / 32` to `(1, 9)`, `(11, 3)`, and `(25, 1)`
     (`Papers.arxiv_2507_10592.paper_swapped_oracle_matches_step10`,
     `Papers.arxiv_2507_10592.paper_swapped_oracle_32_examples`).

2. **Subgroup index parameter `Q_IDX = 23` vs `7` (`arXiv:2507.10592`, Section 1 & Qiskit
   script).**
   Under the Section 1 encoding `m • P ↦ m (mod 32)` with `P_IDX = 1`, the public point
   `Q = 7 • P` has index `7 (mod 32)`, whereas Section 1 and the Qiskit script set `Q_IDX = 23`
   (which is `7⁻¹ mod 32`, since `7 * 23 = 161 ≡ 1 (mod 32)`;
   `Papers.arxiv_2507_10592.paper_qIdx_23_ne_seven`).
   For the implemented oracle `f(a, b) = a + 23b mod 32`, the ideal QFT measurement ridge is
   `v ≡ 23u ↔ u ≡ 7v (mod 32)`: on every invertible outcome of that ridge, `u * v⁻¹ = 7`, while
   the script's formula `(-u) * v⁻¹` evaluates to `25 = -7 ≠ 7`, and the three reported pairs
   `(1, 9)`, `(11, 3)`, `(25, 1)` still have ideal probability `0`
   (`Papers.arxiv_2507_10592.paper_code_qIdx_23_ridge_and_zero_prob`).

3. **Bitstring register slicing between execution and plotting scripts (`arXiv:2507.10592`,
   Qiskit execution & plotting scripts).**
   The main execution script parses `a` from the lower 5 characters `k[N_Q:]` and `b` from the
   upper 5 characters `k[:N_Q]`, whereas the standalone plotting script parses
   `(k[:N_Q], k[N_Q:])`, reversing the register pair. `Circuit.lean` formalizes
   the main execution script's `QFT(n, do_swaps=False)` + endian-flip convention (`parseNoSwapsAB`)
   and proves exact equivalence to the standard QFT circuit
   (`shorEcdlpNoSwapsCirc_bitRev_measure_eq`).
