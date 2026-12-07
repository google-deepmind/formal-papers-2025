# Gotta Hash 'Em All! Accelerating Hash Functions for Zero-Knowledge Proof Applications (`arXiv:2501.18780`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gotta Hash 'Em All! Accelerating Hash Functions for Zero-Knowledge Proof Applications*
- **Author(s)**: Nojan Sheybani, Tengkai Gong, Anees Ahmed, Nges Brian Njungle, Michel Kinsy, Farinaz Koushanfar
- **Copyright**: Copyright © 2025 Nojan Sheybani, Tengkai Gong, Anees Ahmed, Nges Brian Njungle, Michel Kinsy, Farinaz Koushanfar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18780 (`arXiv:2501.18780v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes the algebraic constructions, cryptographic algorithms, and deterministic security reductions appearing in the source paper (`arXiv:2501.18780v2`, `main.tex`, Sections 2, 3, and 5), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Power maps, low-degree equivalence, and Algorithm 1** (`Section 2.2`, `main.tex:134-140`; `Section 5.3`, `main.tex:346-364`): finite-field power-map bijectivity characterization, low-degree equivalence `y = x^{1/d} ↔ y^d = x`, BN254 prime-field exponent parameters, right-to-left square-and-multiply correctness, equivalence with `Turing.MultiTapeTM.powMod`, round-count `O(n)` bounds, and 1-multiplier vs. 2-multiplier utilization accounting.
- **Fast reciprocal LUT division and mixed-radix `Decomp` / `Comp`** (`Section 5.1`, `main.tex:332-335`; `Section 3.3`, `main.tex:273-275`; `Section 5.2`, `main.tex:339-344`): exactness of ceiling-rounded reciprocal LUT division `(x * ⌈2^k / s⌉) >>> k = x / s` (including the BN254 shift `k = 508`), mixed-radix `Decomp`/`Comp` bijection, and exact equivalence of LUT-division `Decomp` with exact integer division.
- **ZK-friendly permutations (`RescuePrime_π`, `Griffin_π`, `RC_π`) and MDS diffusion** (`Section 3`, `main.tex:164-278`): superregular MDS matrix invertibility, branch number `≥ m + 1`, `TauCeti.IsMDS` systematic-code bridge, explicit `3 × 3` Cauchy MDS matrices for all primes `p ≥ 6`, exact bijectivity and explicit inverses for Rescue-Prime, Horst-Griffin, and 7-round Reinforced Concrete (including the exact `↔` bijectivity characterization of `Bricks`), and concrete non-degenerate witnesses at state size `m = 3`.
- **Sponge construction and Merkle tree commitments** (`Section 5.4`, `main.tex:368-377`; `Section 2.3`, `main.tex:146-161`): finite-field sponge instantiations built directly on `Cslib.Crypto.Sponge` with bad-event collision reduction and capacity-collision extension, 1:1 recalls of upstream Merkle tree completeness and computational position binding from `Cslib.Crypto`, and depth-`d` finite-field Merkle tree completeness and end-to-end Sponge collision reduction instantiated with `RescuePrime`, `Griffin`, and `RC`.

Section 6 (`main.tex:418-437`) reports empirical Vivado FPGA synthesis metrics (Virtex Ultrascale+ LUT, DSP, power, and amortized latency/throughput benchmarks compared against Rust CPU implementations); those experimental hardware measurements are outside the scope of mathematical formalization.

## Modules

- `Papers/arxiv_2501_18780.lean`: umbrella re-export module for `Papers.arxiv_2501_18780`.
- `Papers/arxiv_2501_18780/PowerMap.lean`: BN254 parameters, power-map bijectivity and low-degree equivalence, repaired Algorithm 1, complexity/multiplier counts, and literal-`MSB` counterexamples.
- `Papers/arxiv_2501_18780/FastDivision.lean`: ceiling-rounded LUT division exactness, BN254 `k = 508` specialization, floor-truncation counterexample, mixed-radix `Decomp`/`Comp` bijection, and prime-field subfield clarification.
- `Papers/arxiv_2501_18780/Permutations.lean`: MDS matrices, branch number `m + 1`, `TauCeti.IsMDS` bridge, Cauchy `3 × 3` MDS construction, Rescue-Prime, Griffin (literal `m ≥ 4` counterexample and Horst repair), Reinforced Concrete (`Bricks`, `Bars`, 7-round `RC_π`), and non-degenerate witnesses.
- `Papers/arxiv_2501_18780/SpongeMerkle.lean`: `Cslib.Crypto.Sponge` finite-field sponge instantiations, `Cslib.Crypto` Merkle tree recalls, depth-`d` finite-field Merkle tree proofs, and an end-to-end depth-2 (4-leaf) witness matching Figure 1.

## Upstream Declarations Reused

- `Turing.MultiTapeTM.powMod` and `Turing.MultiTapeTM.powMod_of_ne_zero` (`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod`).
- `TauCeti.IsMDS` and `TauCeti.isMDS_iff_forall_ncard_support_gt` (`PaperLib.InformationTheory.Coding.SingletonBound`), plus `hammingNorm` (`Mathlib.InformationTheory.Hamming`) and `TauCeti.hammingNorm_sumElim` (`TauCeti.InformationTheory.Hamming`).
- `Cslib.Crypto.Sponge.hashBlocks`, `Cslib.Crypto.Sponge.absorb`, `Cslib.Crypto.Sponge.take_hashBlocks`, `Cslib.Crypto.Sponge.badEvent_of_out_eq`, `Cslib.Crypto.Sponge.absorb_eq_of_capacity_eq`, `Cslib.Crypto.Sponge.ImageCollision`, `Cslib.Crypto.Sponge.ZeroCapacity`, and `Cslib.Crypto.Sponge.IsInput` (`CslibFrontier.Crypto.Primitives.Hash.Sponge`).
- `Cslib.Crypto.merkleRoot`, `Cslib.Crypto.merklePath`, `Cslib.Crypto.merkleVerify`, `Cslib.Crypto.length_merklePath`, `Cslib.Crypto.merkleVerify_merklePath`, `Cslib.Crypto.isCollision_of_merkleVerify`, and `Cslib.Crypto.merklePositionBinding_of_hashFamily` (`CslibFrontier.Crypto.Computational.MerkleTree.Binding`).

## Formalization Notes

Three statement discrepancies in the source paper (`arXiv:2501.18780v2`, `main.tex`) were identified, documented with compiling counterexample theorems under standard Lean axioms, and paired with sharp repairs:

1. **Algorithm 1 bit-test direction (Section 5.3, Algorithm 1, `main.tex:358`)**: Line 4 of Algorithm 1 tests `MSB(d_{inv})` while line 6 shifts right (`d_{inv} ← d_{inv} >> 1`) and line 5 squares `base ← base × base`. Under either a dynamic-width `MSB` interpretation (`Papers.arxiv_2501_18780.squareAndMultiplyMsb_eq`, returning `x ^ (2 ^ Nat.size e - 1)`) or a fixed-`n`-bit register `MSB` interpretation (`Papers.arxiv_2501_18780.squareAndMultiplyFixedMsb_eq`, returning `x` or `1`), the stated postcondition `y = x^{d_{inv}} mod p` fails; concrete counterexamples over `ZMod 5` at `x = 2, d_{inv} = 2` are proved in `Papers.arxiv_2501_18780.squareAndMultiplyMsb_counterexample` and `Papers.arxiv_2501_18780.squareAndMultiplyFixedMsb_counterexample`. Replacing `MSB` with the least-significant-bit test `LSB` (`e % 2 = 1`) restores exact correctness (`Papers.arxiv_2501_18780.squareAndMultiply_eq_pow`) and bridges directly to `Turing.MultiTapeTM.powMod` (`Papers.arxiv_2501_18780.squareAndMultiplyNat_eq_powMod`).
2. **Reciprocal LUT rounding in fast division (`main.tex:334`, Section 5.1)**: Section 5.1 writes the precomputed lookup entry as `D / s_i` and evaluates `(x × (D / s_i)) >> 508` without specifying rounding direction. If `D / s_i` is truncated to the integer floor `⌊2^k / s_i⌋`, the formula underestimates exact quotients at every positive multiple of any divisor `s_i ∤ 2^k` (`Papers.arxiv_2501_18780.fastDivFloor_self_eq_zero`), e.g. `fastDivFloor 508 3 3 = 0 ≠ 1 = 3 / 3` (`Papers.arxiv_2501_18780.fastDivFloor_bn254_counterexample`). Rounding the precomputed reciprocal up to `⌈2^k / s_i⌉ = (2^k + s_i - 1) / s_i` yields exact division for all `x * (s_i - 1) < 2^k` (`Papers.arxiv_2501_18780.fastDivCeil_eq_div`), covering all `x < 2^254` and `1 ≤ s_i ≤ 2^254` at `k = 508` (`Papers.arxiv_2501_18780.fastDivCeil_bn254`).
3. **Griffin nonlinear layer `otherwise` branch for state size `m ≥ 4` (`main.tex:226`, Section 3)**: The piecewise formula in `main.tex:220-228` writes `y_i = G(x_{i-1}, y_0, y_1)` for `i ≥ 3`, omitting the input coordinate `x_i`. As proved in `Papers.arxiv_2501_18780.griffinNonlinearLiteral_not_injective`, this map fails injectivity for every prime `p`, every state size `m ≥ 4`, and every function `G` (since `x_{m-1}` never enters the output). For the state size `m = 3` implemented throughout the paper (`main.tex:382`), the `otherwise` branch is never reached, and the Horst repair multiplying `x_i` by the irreducible quadratic factor evaluated at `L_i(y_0, y_1, x_{i-1})` yields an explicit bijection for all `m` (`Papers.arxiv_2501_18780.griffinNonlinearPerm`, `Papers.arxiv_2501_18780.griffinPerm`).
