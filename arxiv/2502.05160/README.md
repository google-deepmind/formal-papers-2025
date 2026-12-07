# Formalization of `arXiv:2502.05160`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A parameter study for LLL and BKZ with application to shortest vector problems*
- **Author(s)**: Tobias Köppl, René Zander, Louis Henkel, Nikolay Tcholtchev
- **Copyright**: Copyright © 2025 Tobias Köppl, René Zander, Louis Henkel, Nikolay Tcholtchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05160 (`arXiv:2502.05160v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, algebraic reductions, lattice-basis
invariance properties, and worst-case LLL and BKZ shortest-vector approximation bounds presented in
`arXiv:2502.05160` (*A parameter study for LLL and BKZ with application to shortest vector
problems*), together with the exact analytic properties of the sigmoid recovery-probability model
used to compute the `50%` key-length thresholds in Figures 1–2. All formal proofs are verified in
Lean 4 (`v4.36.0`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building directly on canonical carriers in `Mathlib` and `CslibFrontier`
(`Cslib.rotMatrix`, `Cslib.Negacyclic`, `Matrix.toeplitz`, `Cslib.Crypto.InKernelLattice`,
`Cslib.Crypto.SVP.IsSolution`, `ZLattice.minimum`, `ZLattice.covolume`,
`Cslib.Algorithms.LatticeReduction.IsReduced`, and `Cslib.Algorithms.LatticeReduction.lllWith`).

Section 4 of `arXiv:2502.05160` (`main.tex:220-301`) reports empirical `fpylll` benchmark runs,
runtimes, and fitted curves on randomly sampled LWE instances; those experimental measurements and
hardware benchmarks are outside the scope of deductive proof, while the exact mathematical formulas
accompanying them (the secret/error search-space cardinality `(2B + 1)^{2m}` and the `50%`
threshold `n = ρ / σ` of the sigmoid model `p_{ρ, σ}(n) = 1 - (1 + exp(ρ - σ n))⁻¹`) are
formalized in full. For the Bai–Galbraith kernel lattice in Section 2 Step (1) (`main.tex:171`),
where `(A | I_m | -t)` has dimensions `m × (2m + 1)`, `baiGalbraithLattice` uses the
dimensionally matching column-vector congruence `(A | I_m | -t) x ≡ 0 (mod q)` (equivalently
`x^T (A | I_m | -t)^T ≡ 0 (mod q)`), consistent with `y = (s | e | 1)^T ∈ Λ` (`main.tex:175`) and
the basis matrix `B` (`main.tex:182`). For the BKZ bound in Section 3 (`main.tex:213-216`),
`bkz_first_vector_bound` uses the standard squared Hermite constant
`γ_β = sup_L λ₁(L)² / det(L)^{2/β}` (`γ_2 = 2 / √3`, recovering the `δ = 1` LLL bound
`(4/3)^((n - 1)/2)` at `β = 2`) for exact `β`-BKZ reduced bases (`IsBKZReduced β 1 b`, `n ≥ 1`,
`β ≥ 2`).

## Module Structure & Source Correspondence

Entrypoint: `Papers/arxiv_2502_05160.lean` (`namespace Papers.arxiv_2502_05160`).

| Source location (`main.tex`) | Mathematical content | Lean module & declarations |
| :--- | :--- | :--- |
| Section 2 (`main.tex:145-155`) | Negacyclic Toeplitz blocks `A_{ij}`, Toeplitz diagonal invariance, cyclic-shift column structure, `k × k` block matrix `A` | `MLWE.lean`: `negacyclicBlock`, `negacyclicBlock_isToeplitz`, `toeplitz_negacyclicToeplitzGen`, `negacyclicBlock_col_spec`, `negacyclicBlockMatrix` |
| Section 2, `eq:LWE1` (`main.tex:156-165`) | LWE system `t = A s + e` in `ℤ_q^{kn}` and equivalence with Module-LWE over `ℤ_q[X]/(X^n + 1)` (`Cslib.Negacyclic`) | `MLWE.lean`: `packBlockVec`, `negacyclicBlockMatrix_mulVec_packBlockVec`, `lwe_eq_iff_negacyclic_module`, `negacyclicBlockMatrix_one_block` |
| Section 4.1 (`main.tex:156, 223, 232`) | Cardinality of bounded secret/error search space `{-B, …, B}^m × {-B, …, B}^m` independent of `q` (`25^n` for `B = 2`) | `MLWE.lean`: `boundedIntSet`, `card_boundedIntSet_pair`, `card_boundedIntSet_pair_two` |
| Section 2, Step (1) (`main.tex:169-177`) | Bai–Galbraith `q`-ary kernel lattice `Λ` and membership of target vector `y = (s \| e \| 1)^T` | `BaiGalbraith.lean`: `baiGalbraithParityMatrix`, `baiGalbraithLattice`, `baiGalbraithTarget`, `baiGalbraithTarget_mem_lattice` |
| Section 2, Step (2), `eq:LWE2` (`main.tex:179-185`) | Basis matrix `B = [[I_m, -A^T, 0], [0, q I_m, 0], [0, t^T, 1]]`, `det B = q^m`, row span `= Λ`, linear independence, covolume `q^m` | `BaiGalbraith.lean`: `baiGalbraithBasisMatrix`, `det_baiGalbraithBasisMatrix`, `span_rows_baiGalbraithBasisMatrix_eq`, `linearIndependent_rows_baiGalbraithBasisMatrix`, `covolume_baiGalbraithRealLattice` |
| Section 2, Step (3), `eq:LWE3` (`main.tex:187-196`) | Transpose equivalence `z^T B = y^T ↔ y = B^T z`, exact SVP minimizer existence, target norm bound `λ₁(Λ_ℝ) ≤ √(2m B₀² + 1)`, unique-SVP secret/error recovery, concrete `q = 71` witness | `BaiGalbraith.lean`: `vecMul_eq_iff_transpose_mulVec`, `exists_baiGalbraith_svp_minimizer`, `minimum_baiGalbraithRealLattice_le_target`, `minimum_baiGalbraithRealLattice_le_of_bounded`, `recover_secret_of_unique_svp`, `baiGalbraith_nonvacuity` |
| Section 3 (`main.tex:202`) | Lattice `Λ(B)`, unimodular invariance `Λ(B U) = Λ(B)` for `U ∈ GL_n(ℤ)` (`det U = ±1`), infinitely many bases for `n > 1` (and sharpness at `n = 1`) | `LatticeReduction.lean`: `latticeSpan`, `unimodularTransform`, `isUnit_intMatrix_iff_det_eq_pm_one`, `latticeSpan_unimodularTransform`, `linearIndependent_unimodularTransform_iff`, `infinite_bases_of_one_lt_dim`, `eq_or_eq_neg_of_dim_one` |
| Section 3 & Abstract (`main.tex:108, 204-211, 230`) | `γ`-SVP (`Cslib.Crypto.SVP.IsSolution`), LLL bound `‖b₁‖ ≤ (δ - 1/4)^((1 - n) / 2) λ₁(Λ)`, executable `lllWith` guarantee (including `δ = 0.99` on Bai–Galbraith bases), and basis-containment success criterion | `LatticeReduction.lean`: `lll_first_vector_bound`, `lllWith_solves_svp`, `lll_baiGalbraith_delta99`, `basis_contains_target_solves_svp` |
| Section 3 (`main.tex:213-217`) | Hermite's constant `γ_β` (`1 ≤ γ_β ≤ β`, `γ_1 = 1`), orthogonal block projection, `(β, δ)`-BKZ reduction, `(2, δ)`-BKZ ⇒ `δ`-LLL, exact BKZ bound `‖b₁‖ ≤ γ_β^((n - 1) / (β - 1)) λ₁(Λ)`, non-orthogonal `ℝ³` witness | `LatticeReduction.lean`: `hermiteConstant`, `one_le_hermiteConstant`, `hermiteConstant_le_dim`, `hermiteConstant_one`, `orthProjPrefix`, `projectedBlockLattice`, `IsBKZReduced`, `IsBKZReduced.toIsReduced_two`, `bkz_first_vector_bound`, `bkz_nonvacuity` |
| Section 4.1, Figures 1–2 (`main.tex:234-244`) | Sigmoid curve `p_{ρ, σ}(x) = 1 - (1 + exp(ρ - σ x))⁻¹`, range `(0, 1)`, strict antitonicity, and `50%` threshold `p_{ρ, σ}(x) ≥ 1/2 ↔ x ≤ ρ / σ` | `SigmoidModel.lean`: `sigmoidSuccessProb`, `sigmoidSuccessProb_mem_Ioo`, `sigmoidSuccessProb_strictAnti`, `sigmoidSuccessProb_ge_half_iff`, `sigmoidSuccessProb_isGreatest_half`, `sigmoidSuccessProb_fig1_thresholds` |
