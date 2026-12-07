# Kernel-Based Dequantization of Variational QML without Random Fourier Features

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan Sweke, Seongwook Shin, and Elies Gil-Fuster,
*Kernel-based dequantization of variational QML without Random Fourier Features*
(`arXiv:2503.23931`).

## Source & Attribution

- **Title**: *Kernel-based dequantization of variational QML without Random Fourier Features*
- **Author(s)**: Ryan Sweke, Seongwook Shin, Elies Gil-Fuster
- **Copyright**: Copyright © 2025 Ryan Sweke, Seongwook Shin, Elies Gil-Fuster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23931 (`arXiv:2503.23931v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Variational quantum machine learning (QML) models defined by Hamiltonian data-encoding
parameterized quantum circuits (PQCs) realize finite Fourier series on a symmetric Cartesian
product frequency grid `Ω̃_D = Ω̃^(1)_D × ⋯ × Ω̃^(d)_D ⊂ ℝ^d`, whose cardinality grows
exponentially in `d`. Every such PQC model belongs to the reproducing kernel Hilbert space
(RKHS) of any positive-definite PQC-inspired kernel `K_{(Ω_D, A)}`, and in particular of any
reweighted kernel `K_{(D, w)}` induced by a strictly non-zero weighting `w` on `Ω_D`.

Sweke, Shin, and Gil-Fuster show that whenever `w` is induced from a symmetric Matrix Product
State (MPS) weighting `w̃_s` of bond dimension `D`, the complex exponential feature map
`|φ^(2)_{(D, w)}(x)⟩` admits an exact MPS representation of bond dimension at most `2 D`.
Consequently, `K_{(D, w)}(x, x')` equals the exact ratio of two MPS inner-product contractions
evaluated in `O(d D^3 M̃_max)` arithmetic operations—without Random Fourier Features—and
equivalently realizes an Entangled Tensor Kernel (ETK) with a diagonal Matrix Product Operator
(MPO) core tensor of bond dimension at most `4 D^2`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2503_23931` and are exported through the
umbrella module [`Papers/arxiv_2503_23931.lean`](Papers/arxiv_2503_23931/):

- [`Defs.lean`](Papers/arxiv_2503_23931/Defs.lean) — Symmetric frequency grids (`SymmetricFreqGrid`), mirror-pair
  splittings (`FreqSplitting`), Hamiltonian data-encoding strategies (`DataEncodingStrategy`),
  PQC architectures and expectation models (`PQCArchitecture`, `pqcModel`), feature maps
  (`phiOmega`, `phiOne`, `phiTwo`), PQC-inspired and reweighted kernels (`pqcKernel`,
  `reweightedKernel`), open-boundary MPS/MPO structures (`MPS`, `MPO`), edge-bond-bond
  transfer-matrix contraction (`MPS.innerContract`), and ETK evaluation (`etkEval`).
- [`PQC.lean`](Papers/arxiv_2503_23931/PQC.lean) — Unitarity and real-valuedness of PQC models, spectral Cartesian
  frequency grid (`DataEncodingStrategy.toSymmetricFreqGrid`), Fourier representation
  (`pqcModel_fourier_rep`), linear representation in `phiOmega` (`pqcModel_eq_inner_phiOmega`),
  positive-semidefiniteness and exact RKHS characterization (`rkhs_contains_linear_of_posDef`,
  `rkhs_mem_linear`, `pqcModel_mem_rkhs`), and cosine/real/complex reweighted kernel identities
  (`reweightedKernel_eq_sum_cos`, `reweightedKernel_eq_inner_phiOne`,
  `reweightedKernel_eq_inner_phiTwo`).
- [`MPS.lean`](Papers/arxiv_2503_23931/MPS.lean) — MPS algebra (`MPS.rankOne`, `MPS.scale`, `MPS.add`, `MPS.hadamard`,
  `MPS.map`, `MPS.mulLocalVec`, `MPS.flip`), exactness of transfer-matrix contraction
  (`MPS.innerContract_eq_sum`), symmetric MPS weightings and symmetrization (`MPS.symmetrize`,
  `MPS.symmetrize_isSymmetricWeighting`, `symmetrize_not_always_nonzero`), the bond-dimension-2
  zero-boost MPS (`zeroBoostMPS`), the exact norm identity `⟨B^{w̃_s} | B^{w̃_s}⟩ = 2 ‖w‖_2^2`
  (`weightedMPS_innerContract_self`), the feature-map MPS correspondence
  (`featureMPS_matches_phiTwo`), and the exact contraction ratio formula
  (`reweightedKernel_eq_mpsContract_div`).
- [`Complexity.lean`](Papers/arxiv_2503_23931/Complexity.lean) — Arithmetic-circuit complexity bounds for
  **Observation 1** (`exists_kernel_arithCircuit`, `exists_normSq_arithCircuit`,
  `exists_poly_kernel_arithCircuit`), exact realization of `MPS.innerContract` as a
  `Cslib.Circuits.Frontier.TensorNetwork.contraction` (`mpsInnerNetwork`,
  `mpsInnerNetwork_contraction`), Section 6 diagonal-MPO ETK representation
  (`kernelDiagonalMPO`, `kernelDiagonalMPO_isDiagonal`, `kernelDiagonalMPO_maxBondDim_le`,
  `reweightedKernel_eq_etkEval`), and an unconditional non-degenerate `d = 2, D = 2, |Ω̃_D| = 9`
  joint non-vacuity witness (`joint_nonvacuity_witness`).

## Paper-to-Lean Correspondence

| Source (`main.tex`) | Formalized Declaration (`Papers.arxiv_2503_23931.*`) |
|---|---|
| §2.1, Eqs. (1)–(2): PQC model & Fourier series | `pqcModel`, `pqcModel_fourier_rep` |
| §2.2, Eqs. (3)–(7): Trigonometric feature map `φ_Ω` & linearity | `phiOmega`, `fourier_eq_inner_phiOmega`, `pqcModel_eq_inner_phiOmega` |
| §2.2, Eq. (8): General PQC-inspired kernel `K_{(Ω, A)}` | `pqcKernel`, `pqcKernel_posSemidef` |
| §2.3, Eqs. (9)–(10): Reweighted kernel `K_{(D, w)}` (normalized, shift-invariant) | `reweightedKernel`, `weightMatrix_posDef`, `reweightedKernel_eq_sum_cos`, `reweightedKernel_self`, `reweightedKernel_shift_invariant` |
| §2.3, Eqs. (11)–(13): Alternative real `φ^(1)` and complex `φ^(2)` feature maps | `phiOne`, `phiTwo`, `reweightedKernel_eq_inner_phiOne`, `reweightedKernel_eq_inner_phiTwo` |
| §2.4: Exact RKHS characterization & containment of all PQC models | `rkhs_contains_linear_of_posDef`, `rkhs_mem_linear`, `pqcModel_mem_rkhs` |
| §2.7, Eqs. (15)–(20): Cartesian product frequency grid & exponential size `≥ M̃_min^d` | `DataEncodingStrategy.toSymmetricFreqGrid`, `DataEncodingStrategy.mem_fullSet_toSymmetricFreqGrid`, `SymmetricFreqGrid.card_fullSet_ge_pow`, `exists_splitting_of_grid` |
| §3, Eq. (21) & lines 415–437: Symmetric MPS weightings & index-flip symmetrization | `MPS.IsSymmetricWeighting`, `MPS.inducedWeight`, `MPS.symmetrize`, `MPS.symmetrize_flip`, `MPS.symmetrize_maxBondDim_le`, `MPS.symmetrize_isSymmetricWeighting`, `symmetrize_not_always_nonzero` |
| §4, Eqs. (26)–(27): Local Fourier vectors `|ψ^(j)_D(x)⟩` & tensor product | `localFourierVec`, `prod_localFourierVec` |
| §4, Eqs. (28)–(34): Zero-boost MPS `C`, copy tensor `δ`, weighted MPS `B^{w̃_s}` | `zeroBoostMPS`, `zeroBoostMPS_eval`, `zeroBoostMPS_maxBondDim_le`, `MPS.copyTensor`, `MPS.hadamard`, `weightedMPS`, `weightedMPS_eval`, `weightedMPS_maxBondDim_le` |
| §4, Eqs. (35)–(38): Normalization contraction `TNL15` (`2 ‖w‖_2^2`) | `MPS.innerContract_eq_sum`, `weightedMPS_innerContract_self`, `weightedMPS_innerContract_self_pos` |
| §4, Eqs. (39)–(42): Feature-map MPS `Φ^{w̃_s}(x)` & kernel contraction ratio | `featureMPS`, `featureMPS_matches_phiTwo`, `reweightedKernel_eq_mpsContract_div`, `reweightedKernel_eq_re_mpsContract_div` |
| §4, Observation 1 (`obs:eff_contract`, lines 529–543): `O(d D^3 M̃_max)` exact contraction | `exists_kernel_arithCircuit`, `exists_normSq_arithCircuit`, `exists_poly_kernel_arithCircuit`, `mpsInnerNetwork_contraction` |
| §6, lines 560–568: Entangled Tensor Kernel with diagonal MPO core | `kernelDiagonalMPO`, `kernelDiagonalMPO_isDiagonal`, `kernelDiagonalMPO_maxBondDim_le`, `reweightedKernel_eq_etkEval` |
| Non-vacuity witness (`d = 2, D = 2, |Ω̃_D| = 9`) | `joint_nonvacuity_witness` |

## Upstream Library Reuse

- **Mathlib**: `RKHS`, `RKHS.OfKernel`, `RKHS.kerFun`, `RKHS.equiv`
  (`Mathlib.Analysis.InnerProductSpace.Reproducing`), Hermitian spectral theorem
  (`Mathlib.Analysis.Matrix.Spectrum`), matrix exponentials
  (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`), positive-definite matrices
  (`Mathlib.LinearAlgebra.Matrix.PosDef`), unitary group (`Mathlib.LinearAlgebra.UnitaryGroup`).
- **TauCeti**: `TauCeti.positiveDefiniteKernelOperator`,
  `TauCeti.posSemidef_positiveDefiniteKernelOperator`
  (`TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov`).
- **Cslib**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Synthesis`,
  `Cslib.Circuits.Synthesis.exists_circuit` (`Cslib.Computability.Circuit.Basic`,
  `Cslib.Computability.Circuit.Synthesis`).
- **CslibFrontier**: `Cslib.Circuits.arithSignature`, `Cslib.Circuits.arithInterpretation`,
  `Cslib.Circuits.Frontier.TensorNetwork`, `Cslib.Circuits.Frontier.TensorNetwork.contraction`
  (`CslibFrontier.Computability.Circuit.Arithmetic`,
  `CslibFrontier.Computability.Circuit.Frontier.TensorNetwork`).

## Formalization Notes

- **Section 3 additive symmetrization non-vanishing condition (`main.tex:431–437`,
  `arXiv:2503.23931`)**: Section 3 defines a *weighting* `w̃` of `Ω̃_D` as a tensor with all
  components strictly non-zero (`main.tex:415`) and remarks that any MPS weighting `w̃` can be
  symmetrized via the index-flip operator `π(k) = -k` at the cost of at most doubling the bond
  dimension (`2 D`, corresponding to additive symmetrization `(w̃[ω_k] + w̃[ω_{-k}]) / 2` or
  `w̃[ω_k] + w̃[ω_{-k}]`, since entrywise squaring/multiplication would square the bond dimension
  to `D^2`). While additive symmetrization always produces a mirror-symmetric MPS of bond
  dimension at most `2 D` (`Papers.arxiv_2503_23931.MPS.symmetrize_flip`,
  `Papers.arxiv_2503_23931.MPS.symmetrize_maxBondDim_le`), strict non-vanishing of `w̃` alone
  does not prevent cancellation `w̃[ω_k] + w̃[ω_{-k}] = 0` when mirror-pair entries carry opposite
  signs. We prove the concrete `d = 1` counterexample
  `Papers.arxiv_2503_23931.symmetrize_not_always_nonzero` (where `w̃(-1) = -1, w̃(0) = 1,
  w̃(1) = 1` vanishes under both normalized and unnormalized additive symmetrization), and we
  prove the sharp sufficient condition `∀ k, A.eval k + A.eval (flipIdx k) ≠ 0`
  (`Papers.arxiv_2503_23931.MPS.symmetrize_isSymmetricWeighting`) together with its positive
  weighting corollary (`Papers.arxiv_2503_23931.MPS.symmetrize_isSymmetricWeighting_of_pos`).
  All downstream results in Section 4 (including Observation 1) and Section 6 take any
  symmetric MPS weighting directly (`MPS.IsSymmetricWeighting`) and are completely unaffected.
