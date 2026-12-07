# On Complex Eigenvalues of a Real Nonsymmetric Matrix (`arXiv:2503.18501`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Andy Wathen's paper *"On complex eigenvalues of a real nonsymmetric matrix"* (`arXiv:2503.18501`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On complex eigenvalues of a real nonsymmetric matrix*
- **Author(s)**: Andy Wathen
- **Copyright**: Copyright © 2025 Andy Wathen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18501 (`arXiv:2503.18501`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all theoretical results, constructions, and examples from Section 1 (*Eigenvalues, Inertia and Bounds*) and Section 2 (*Factorisation*, including Examples 1, 2, and 3) of `arXiv:2503.18501` (`arXiv:2503.18501v1`, 2025-03-24).

## Formalization Inventory

### Root Module
- `Papers/arxiv_2503_18501.lean` — exports all modules in `namespace Papers.arxiv_2503_18501`.

### Section 1 — Eigenvalues, Inertia and Bounds (`Papers/arxiv_2503_18501/Bounds.lean`)
- **Symmetric Pencils & Spectral Correspondence**:
  - `homotopyPencil`, `posHomotopyPencil`, `homotopyPencil_zero`, `homotopyPencil_one`, `isSymm_homotopyPencil`, `continuous_homotopyPencil`: continuous real symmetric matrix pencils `θ • W + (1 - θ) • T⁻¹` and `φ • W + (1 - φ) • (-T⁻¹)`.
  - `eigenspace_homotopyPencil_eq`, `eigenspace_posHomotopyPencil_eq`, `hasEigenvalue_iff_not_isUnit_sub`, `inertia_inv_eq_self`: correspondence between singular parameters `θ ∈ (0, 1)` and negative/positive real eigenvalues of `B = T * W`, together with inertia preservation under matrix inversion.
- **Lemma 1.1 & Corollary 1.2 (Negative Eigenvalue Multiplicity Bounds)**:
  - `exists_neg_eigenvalue_of_inertia_ne`: if `B = T * W` is invertible with `T` and `W` real symmetric and `T.inertia ≠ W.inertia`, then `B` has at least one negative real eigenvalue.
  - `natAbs_sub_eq_of_inertia`, `neg_eigenvalues_geom_le`, `neg_eigenvalues_alg_le`: for `T.inertia = (p, n, 0)` and `W.inertia = (p', n', 0)`, the geometric and algebraic multiplicities of negative real eigenvalues of `B` are at least `|p - p'| = |n - n'|`.
- **Corollary 1.3 (Positive Eigenvalue Multiplicity Bounds)**:
  - `natAbs_sub_cross_eq_of_inertia`, `pos_eigenvalues_geom_le`, `pos_eigenvalues_alg_le`: applying the negative-eigenvalue bounds to `-B = (-T) * W` shows that the geometric and algebraic multiplicities of positive real eigenvalues of `B` are at least `|n - p'| = |p - n'|`.
- **Proposition 1.4 & Corollary 1.5 (Inertia Bounds from Non-Real Eigenvalues)**:
  - `inertia_pos_bounds_of_nonreal_eigenvalues`, `nonreal_eigenvalues_eq_two_mul_conjugate_pairs`, `inertia_right_factor_pos_bounds_of_nonreal_eigenvalues`: if `B ∈ ℝ^{m×m}` is invertible with `m - s` non-real complex eigenvalues (forming `(m - s) / 2` conjugate pairs), then both `T` and `W` satisfy
    $$\frac{1}{2}m - \frac{1}{2}s \le p \le \frac{1}{2}m + \frac{1}{2}s.$$
- **Corollary 1.6 & Remark 1.7 (All Non-Real Eigenvalues & Tightness)**:
  - `inertia_eq_half_dim_of_all_nonreal_eigenvalues`: when `s = 0` (all `m` eigenvalues are non-real), `m` is even and `T.inertia = (m / 2, m / 2, 0) = W.inertia`.
  - `inertia_bounds_all_real_and_tightness_witness`: when `s = m`, `0 ≤ p ≤ m`, with tightness witnessed by `1 = A * A⁻¹` for any invertible real symmetric matrix `A`.

### Section 2 — Symmetric Factorizations & Examples (`Papers/arxiv_2503_18501/Factorization.lean`, `Papers/arxiv_2503_18501/Examples.lean`)
- **Jordan & Real Jordan Symmetric Factorizations (`Factorization.lean`)**:
  - `jordanNormalMatrix_eq_symm_mul_symm`, `exists_symm_factorization_of_jordanNormal`: decomposition `J = Y * symJ` of any Jordan normal matrix into symmetric reversal and Hankel factors, yielding `B = T * W` with `T = S⁻¹ Y S⁻ᵀ` and `W = Sᵀ symJ S`.
  - `inertia_reversal_eq`, `inertia_symJordanFactor_of_pos`, `inertia_symJordanFactor_of_neg`: exact inertias `((l + 1) / 2, l / 2, 0)` and `(l / 2, (l + 1) / 2, 0)` via homotopy invariance along invertible symmetric pencils.
  - `realComplexBlock_eq_reversal_mul_sym`, `inertia_symComplexBlock_eq`, `inertia_symComplexJordanFactor_eq`: `2 × 2` real complex-conjugate block identity and exact inertia `(l, l, 0)` of the `2l × 2l` symmetric complex-Jordan factor whenever `a ^ 2 + b ^ 2 ≠ 0`.
  - `exists_real_symm_factorization`, `exists_real_symm_factorization_with_inertia`: existence of a real symmetric factorization `B = T * W` for every real square matrix `B`, together with exact block-sum inertia formulas for `T` and `W`.
- **Examples 1, 2, and 3 (`Examples.lean`)**:
  - `real_diagonalizable_posDef_factorization`, `real_diagonalizable_factorization_of_mul`, `real_diagonalizable_exists_factorization_with_pos_inertia` (**Example 1**): positive definite factorization `T = S Sᵀ`, `W = S⁻ᵀ Λ S⁻¹`, symmetric positive definite square root `T^{1/2}` with `T^{-1/2} B T^{1/2} = T^{1/2} W T^{1/2}` symmetric, `T⁻¹`-self-adjointness, and arbitrary inertia `(p, m - p, 0)` via diagonal splittings.
  - `single_jordanBlock_even_inertia_eq_half`, `not_converse_all_nonreal_of_half_inertia` (**Example 2**): single real Jordan block of even size `2k` giving `T.inertia = (k, k, 0) = W.inertia` while all eigenvalues are real, giving a counterexample to the converse of Corollary 1.6.
  - `exampleThreeJordan`, `exampleThreeLeftFactor`, `exampleThreeRightFactor`, `exampleThree_factorization_and_inertia`, `exampleThree_all_nonreal_eigenvalues` (**Example 3**): explicit `6 × 6` real Jordan factorization with simple conjugate pair `c ± i d` and double non-semisimple conjugate pair `a ± i b`, verifying `Y * symJ = J`, `T.inertia = (3, 3, 0) = W.inertia`, the complex characteristic polynomial, and non-reality of all 6 complex eigenvalues when `b ≠ 0` and `d ≠ 0`.
