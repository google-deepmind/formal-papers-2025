module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Cutforth, Tiffany Fan, Tony Zahtila,
   Alireza Doostan, Eric Darve, "Bi-fidelity Interpolative Decomposition for Multimodal Data",
   arXiv:2509.12243 (v1), https://arxiv.org/abs/2509.12243. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MaximalSubdeterminant
public import Papers.arxiv_2509_12243.DeterministicID

import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular-Value Error Bounds and Counterexamples for Bi-Fidelity Interpolative Decomposition

This module formalizes under standard Lean axioms the single-fidelity singular-value error theory
of interpolative decompositions (ID) and the counterexample to the literal Frobenius Appendix B
bound, connecting rank-`r` truncated singular-value approximations to bounded-coefficient column
skeleton reconstructions:

1. **Column-injection factorizations and interpolation residual multipliers**: right-hand column
   basis extraction `colBasisMatrix`, residual transfer matrix `idErrorFactor`, exact low-rank
   perturbation factorization `idApprox L J C - L = (L - L₀) * idErrorFactor J C` whenever
   `IsExactID L₀ J C`, vanishing on basis columns, and sharp Frobenius and spectral `ℓ₂`
   operator-norm bounds on `idErrorFactor J C` for any bounded interpolation rule `IsInterpRule J C`
   (`‖idErrorFactor J C‖_F ≤ √((r + 1)(N - r))` and
   `‖idErrorFactor J C‖_{2 → 2} ≤ √(r(N - r) + 1)`).
2. **Exact rank-at-most-`r` ID extension and Gu–Eisenstat / Martinsson–Rokhlin–Tygert bounds**:
   extension of exact bounded-entry interpolative decompositions from `A.rank = k ≤ r` to `Fin r`
   whenever `r ≤ card n`, unconditional existence of an interpolation rule `(J, C_L)` for any
   `L : Matrix m (Fin N) ℝ` and `r ≤ N` simultaneously achieving the spectral `ℓ₂` bound
   `√(r(N - r) + 1) σ_{r + 1}(L)`, the single-singular-value Frobenius bound
   `√((r + 1)(N - r)) σ_{r + 1}(L)`, and the Eckart–Young tail Frobenius bound
   `√(r(N - r) + 1) (∑_{j ≥ r} σ_{j + 1}(L)²)^{1/2}`, together with Moore–Penrose least-squares
   Frobenius dominance via `(skeletonMatrix L J)⁺ * L`.
3. **Counterexample to the literal Frobenius singular-value bound on `3 × 3` full-rank data**:
   for `H = I₃ + 1 1ᵀ` (`H.rank = 3 > 1 = r`, singular values `(4, 1, 1)`), `T = I₃` (`IsUnit T`,
   `‖T⁻¹‖₂ = 1`), and `L = T * H = H`, every column choice `J : Fin 1 → Fin 3` and every
   coefficient matrix `C_L : Matrix (Fin 1) (Fin 3) ℝ` satisfy
   `‖idApprox L J C_L - L‖_F² ≥ 11 / 3 > 3`, strictly exceeding `√(1(3 - 1) + 1) σ₂(L) = √3`, while
   the optimal rule `J₀ = 0`, `C₀ = [1, 5/6, 5/6]` satisfies `IsInterpRule J₀ C₀`, attains
   Frobenius error `√(11 / 3)`, and satisfies the spectral `ℓ₂` bound `≤ √3`.

The repaired spectral and Frobenius bi-fidelity error bounds derived from these results live in
`Papers.«arxiv-2509.12243».BifidelityMRTBounds`.

## Main declarations

- Perturbation operators & norm bounds: `Papers.«arxiv-2509.12243».colBasisMatrix`,
  `Papers.«arxiv-2509.12243».idErrorFactor`,
  `Papers.«arxiv-2509.12243».idApprox_sub_eq_mul_idErrorFactor`,
  `Papers.«arxiv-2509.12243».idApprox_sub_eq_sub_mul_idErrorFactor`,
  `Papers.«arxiv-2509.12243».frobenius_norm_idErrorFactor_le`,
  `Papers.«arxiv-2509.12243».l2_opNorm_idErrorFactor_le`,
  `Papers.«arxiv-2509.12243».l2_opNorm_idApprox_sub_le_of_isInterpolativeDecomp`,
  `Papers.«arxiv-2509.12243».frobenius_idApprox_sub_le_opNorm_of_isInterpolativeDecomp`,
  `Papers.«arxiv-2509.12243».frobenius_idApprox_sub_le_frobenius_of_isInterpolativeDecomp`.
- Low-fidelity ID existence & least-squares dominance:
  `Papers.«arxiv-2509.12243».exists_isInterpolativeDecomp_of_rank_le`,
  `Papers.«arxiv-2509.12243».exists_interpRule_spectral_and_frobenius_sigma_bounds`,
  `Papers.«arxiv-2509.12243».exists_interpRule_spectral_frobenius_and_tail_bounds`,
  `Papers.«arxiv-2509.12243».frobenius_idApprox_sub_le_sqrt_mul_mrt_of_l2_opNorm`,
  `Papers.«arxiv-2509.12243».frobenius_idApprox_pinv_mul_le`,
  `Papers.«arxiv-2509.12243».idApprox_pinv_mul_submatrix_basis_eq`.
- Counterexample to literal Frobenius single-singular-value bound:
  `Papers.«arxiv-2509.12243».counterexampleMatrixH`,
  `Papers.«arxiv-2509.12243».counterexampleOptBasis`,
  `Papers.«arxiv-2509.12243».counterexampleOptCoeff`,
  `Papers.«arxiv-2509.12243».rank_counterexampleMatrixH`,
  `Papers.«arxiv-2509.12243».singularValues_counterexampleMatrixH`,
  `Papers.«arxiv-2509.12243».frobenius_sq_idApprox_counterexampleMatrixH_ge`,
  `Papers.«arxiv-2509.12243».isInterpRule_counterexampleOpt`,
  `Papers.«arxiv-2509.12243».frobenius_idApprox_counterexampleOpt_eq`,
  `Papers.«arxiv-2509.12243».l2_opNorm_idApprox_counterexampleOpt_le`,
  `Papers.«arxiv-2509.12243».exists_counterexample_appendixB_frobenius_eq_B6`.
- Repaired spectral and Frobenius bi-fidelity bounds: live in
  `Papers.«arxiv-2509.12243».BifidelityMRTBounds`.

## Source correspondence

- `sections/A-appendix.tex`, Appendix B (lines 86–90, Eq. (B.6)) and
  P. G. Martinsson, V. Rokhlin, M. Tygert, "A randomized algorithm for the decomposition of
  matrices", *Appl. Comput. Harmon. Anal.* 30(1), 47–68 (2011), Lemma 3.2 (following M. Gu and
  S. C. Eisenstat, *SIAM J. Sci. Comput.* 17(4), 848–869, 1996):
  - Single-fidelity spectral and Frobenius ID bounds:
    `exists_interpRule_spectral_and_frobenius_sigma_bounds`,
    `exists_interpRule_spectral_frobenius_and_tail_bounds`.
  - Counterexample to literal Frobenius Eq. (B.6):
    `exists_counterexample_appendixB_frobenius_eq_B6`.
  - Repaired spectral and Frobenius bi-fidelity Eq. (B.6): live in
    `Papers.«arxiv-2509.12243».BifidelityMRTBounds`.

## Formalization Notes

- **Appendix B, lines 86–89, Eq. (B.6) (`arXiv:2509.12243v1`, `sections/A-appendix.tex`)**:
  Line 86 cites Martinsson, Rokhlin, and Tygert (2011) as giving the Frobenius bound
  `‖L̂ - L‖_F ≤ √(r(N - r) + 1) σ_{r + 1}(L)`, and combines it with Eq. (B.5) to state
  `‖Ĥ - H‖_F ≤ ‖T⁻¹‖₂ √(r(N - r) + 1) σ_{r + 1}(L)` in Eq. (B.6). In Martinsson, Rokhlin, and
  Tygert (2011, Lemma 3.2), the bound `√(r(N - r) + 1) σ_{r + 1}(L)` is established for the
  spectral `ℓ₂` operator norm `‖L̂ - L‖₂`, rather than the Frobenius norm `‖L̂ - L‖_F`. In the
  Frobenius norm, both `‖L̂ - L‖_F ≤ √(r(N - r) + 1) σ_{r + 1}(L)` and Eq. (B.6) fail already for
  `M_L = M_H = N = 3`, `r = 1`, `T = I₃`, and `H = I₃ + 1 1ᵀ` (`H.rank = 3 > r`, singular values
  `(4, 1, 1)` so `σ₂(L) = 1`, `‖T⁻¹‖₂ = 1`), where every column index `J : Fin 1 → Fin 3` and
  every `1 × 3` matrix `C_L` satisfy `‖Ĥ - H‖_F = ‖L̂ - L‖_F ≥ √(11 / 3) > √3`
  (`exists_counterexample_appendixB_frobenius_eq_B6`). Replacing `‖·‖_F` by the spectral `ℓ₂`
  norm restores the exact `√(r(N - r) + 1) σ_{r + 1}(L)` factor, while in the Frobenius norm the
  bound holds either with single-singular-value factor `√((r + 1)(N - r)) σ_{r + 1}(L)` or with
  the Eckart–Young singular-value tail `(∑_{j ≥ r} σ_{j + 1}(L)²)^{1/2}`; see
  `Papers.«arxiv-2509.12243».BifidelityMRTBounds`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2509_12243

/-! ### 1. Column-Injection Factorizations and Interpolation Residual Multipliers -/

section PerturbationOperators

/-- Right-hand column-extraction matrix `P_J : Matrix n r ℝ` associated with `J : r → n`, with
entry `(i, l)` equal to `1` when `i = J l` and `0` otherwise, so `A * colBasisMatrix J` extracts
`skeletonMatrix A J`. -/
@[nolint defsWithUnderscore]
abbrev colBasisMatrix {n r : Type*} [DecidableEq n] (J : r → n) : Matrix n r ℝ :=
  Matrix.colBasisMatrix J

/-- Definitional formula for `colBasisMatrix`. -/
theorem colBasisMatrix_def {n r : Type*} [DecidableEq n] (J : r → n) :
    colBasisMatrix J = Matrix.of fun i l ↦ if i = J l then 1 else 0 :=
  Matrix.colBasisMatrix_def J

/-- Entrywise evaluation of `colBasisMatrix`. -/
theorem colBasisMatrix_apply {n r : Type*} [DecidableEq n] (J : r → n) (i : n) (l : r) :
    colBasisMatrix J i l = if i = J l then 1 else 0 :=
  Matrix.colBasisMatrix_apply J i l

/-- Right multiplication by `colBasisMatrix J` extracts `skeletonMatrix A J`. -/
theorem mul_colBasisMatrix {m n r : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (J : r → n) :
    A * colBasisMatrix J = skeletonMatrix A J :=
  Matrix.mul_colBasisMatrix A J

/-- Right-operator representation `idApprox A J C = A * (colBasisMatrix J * C)`. -/
theorem idApprox_eq_mul_colBasisMatrix_mul {m n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    idApprox A J C = A * (colBasisMatrix J * C) :=
  Matrix.idApprox_eq_mul_colBasisMatrix_mul A J C

/-- Right-hand interpolation residual multiplier `colBasisMatrix J * C - 1 : Matrix n n ℝ`, which
maps any matrix `A` to its single-fidelity ID residual `idApprox A J C - A`. -/
@[nolint defsWithUnderscore]
abbrev idErrorFactor {n r : Type*} [Fintype r] [DecidableEq n] (J : r → n) (C : Matrix r n ℝ) :
    Matrix n n ℝ :=
  Matrix.idErrorFactor J C

/-- Definitional formula for `idErrorFactor`. -/
theorem idErrorFactor_def {n r : Type*} [Fintype r] [DecidableEq n] (J : r → n)
    (C : Matrix r n ℝ) :
    idErrorFactor J C = colBasisMatrix J * C - 1 :=
  Matrix.idErrorFactor_def J C

/-- Entrywise expansion of `idErrorFactor J C`. -/
theorem idErrorFactor_apply {n r : Type*} [Fintype r] [DecidableEq n] (J : r → n)
    (C : Matrix r n ℝ) (i j : n) :
    idErrorFactor J C i j =
      (∑ l : r, if i = J l then C l j else 0) - (1 : Matrix n n ℝ) i j :=
  Matrix.idErrorFactor_apply J C i j

/-- Universal right-multiplier identity `idApprox A J C - A = A * idErrorFactor J C`. -/
theorem idApprox_sub_eq_mul_idErrorFactor {m n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    idApprox A J C - A = A * idErrorFactor J C :=
  Matrix.idApprox_sub_eq_mul_idErrorFactor A J C

/-- Any matrix `L₀` reconstructed without error by `(J, C)` is annihilated on the right by
`idErrorFactor J C`. -/
theorem mul_idErrorFactor_eq_zero_of_isExactID {m n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] {L₀ : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} (hExact : IsExactID L₀ J C) :
    L₀ * idErrorFactor J C = 0 :=
  Matrix.mul_idErrorFactor_eq_zero_of_isExactID hExact

/-- Perturbation identity for single-fidelity ID residuals: if `IsExactID L₀ J C`, then
`idApprox L J C - L = (L - L₀) * idErrorFactor J C`. -/
theorem idApprox_sub_eq_sub_mul_idErrorFactor {m n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (L : Matrix m n ℝ) {L₀ : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ}
    (hExact : IsExactID L₀ J C) :
    idApprox L J C - L = (L - L₀) * idErrorFactor J C :=
  Matrix.idApprox_sub_eq_sub_mul_idErrorFactor L hExact

/-- Whenever `J` is injective and `C.submatrix id J = 1`, every selected basis column `J l₀` of
`idErrorFactor J C` vanishes identically. -/
theorem idErrorFactor_apply_basis_col {n r : Type*} [Fintype r] [DecidableEq r] [DecidableEq n]
    {J : r → n} (hJ : Function.Injective J) {C : Matrix r n ℝ} (hC : C.submatrix id J = 1)
    (i : n) (l₀ : r) :
    idErrorFactor J C i (J l₀) = 0 :=
  Matrix.idErrorFactor_apply_basis_col hJ hC i l₀

/-- On any non-basis column `j` (`∀ l, j ≠ J l`) and basis row `J l`, `idErrorFactor J C (J l) j`
equals `C l j` whenever `J` is injective. -/
theorem idErrorFactor_apply_basis_row_nonbasis_col {n r : Type*} [Fintype r] [DecidableEq n]
    {J : r → n} (hJ : Function.Injective J) (C : Matrix r n ℝ) (l : r) {j : n}
    (hj : ∀ l' : r, j ≠ J l') :
    idErrorFactor J C (J l) j = C l j :=
  Matrix.idErrorFactor_apply_basis_row_nonbasis_col hJ C l hj

/-- On any non-basis row `i` (`∀ l, i ≠ J l`), `idErrorFactor J C i j` equals `-1` if `i = j` and
`0` otherwise. -/
theorem idErrorFactor_apply_nonbasis_row {n r : Type*} [Fintype r] [DecidableEq n]
    (J : r → n) (C : Matrix r n ℝ) {i : n} (hi : ∀ l : r, i ≠ J l) (j : n) :
    idErrorFactor J C i j = if i = j then -1 else 0 :=
  Matrix.idErrorFactor_apply_nonbasis_row J C hi j

/-- Squared Frobenius norm bound on `idErrorFactor J C` for any bounded interpolation rule
`IsInterpRule J C`: `‖idErrorFactor J C‖_F² ≤ (card r + 1) * (card n - card r)`. -/
theorem frobenius_norm_idErrorFactor_sq_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} (hRule : IsInterpRule J C) :
    ‖idErrorFactor J C‖ ^ 2 ≤
      (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) :=
  Matrix.frobenius_norm_idErrorFactor_sq_le hRule

/-- Frobenius norm bound on `idErrorFactor J C` for any bounded interpolation rule
`IsInterpRule J C`: `‖idErrorFactor J C‖_F ≤ √((card r + 1) * (card n - card r))`. -/
theorem frobenius_norm_idErrorFactor_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} (hRule : IsInterpRule J C) :
    ‖idErrorFactor J C‖ ≤
      Real.sqrt (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) :=
  Matrix.frobenius_norm_idErrorFactor_le hRule

/-- Spectral `ℓ₂` operator-norm bound on `idErrorFactor J C` for any bounded interpolation rule
`IsInterpRule J C`: `‖idErrorFactor J C‖_{2 → 2} ≤ √(card r * (card n - card r) + 1)`. -/
theorem l2_opNorm_idErrorFactor_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} (hRule : IsInterpRule J C) :
    ‖(idErrorFactor J C).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) :=
  Matrix.l2_opNorm_idErrorFactor_le hRule

/-- Spectral perturbation bound for any exact bounded-entry ID `(J, C)` of a reference matrix `L₀`:
`‖idApprox L J C - L‖_{2 → 2} ≤ √(card r * (card n - card r) + 1) * ‖L - L₀‖_{2 → 2}`. -/
theorem l2_opNorm_idApprox_sub_le_of_isInterpolativeDecomp {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] (L : Matrix m n ℝ) {L₀ : Matrix m n ℝ}
    {J : r → n} {C : Matrix r n ℝ} (hID : IsInterpolativeDecomp L₀ J C) :
    ‖(idApprox L J C - L).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) *
        ‖(L - L₀).toEuclideanLin.toContinuousLinearMap‖ :=
  Matrix.l2_opNorm_idApprox_sub_le_of_isInterpolativeDecomp L hID

/-- Mixed spectral-to-Frobenius perturbation bound for an exact bounded-entry ID `(J, C)` of `L₀`:
`‖idApprox L J C - L‖_F ≤ √((card r + 1) * (card n - card r)) * ‖L - L₀‖_{2 → 2}`. -/
theorem frobenius_idApprox_sub_le_opNorm_of_isInterpolativeDecomp {m n r : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] (L : Matrix m n ℝ) {L₀ : Matrix m n ℝ}
    {J : r → n} {C : Matrix r n ℝ} (hID : IsInterpolativeDecomp L₀ J C) :
    ‖idApprox L J C - L‖ ≤
      Real.sqrt (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) *
        ‖(L - L₀).toEuclideanLin.toContinuousLinearMap‖ :=
  Matrix.frobenius_idApprox_sub_le_opNorm_of_isInterpolativeDecomp L hID

/-- Frobenius-to-Frobenius perturbation bound for an exact bounded-entry ID `(J, C)` of `L₀`:
`‖idApprox L J C - L‖_F ≤ √(card r * (card n - card r) + 1) * ‖L - L₀‖_F`. -/
theorem frobenius_idApprox_sub_le_frobenius_of_isInterpolativeDecomp {m n r : Type*} [Fintype m]
    [Fintype n] [Fintype r] [DecidableEq r] (L : Matrix m n ℝ) {L₀ : Matrix m n ℝ}
    {J : r → n} {C : Matrix r n ℝ} (hID : IsInterpolativeDecomp L₀ J C) :
    ‖idApprox L J C - L‖ ≤
      Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) * ‖L - L₀‖ :=
  Matrix.frobenius_idApprox_sub_le_frobenius_of_isInterpolativeDecomp L hID

end PerturbationOperators

/-! ### 2. Rank-At-Most-`r` Extension and Singular-Value ID Error Bounds -/

section SingularValueIDBounds

/-- Every real matrix `A : Matrix m n ℝ` of rank at most `r` with `r ≤ Fintype.card n` admits an
exact `r`-column interpolative decomposition `(J, C)` with distinct basis columns, identity
restriction `C.submatrix id J = 1`, and entrywise bound `|C i j| ≤ 1`. -/
theorem exists_isInterpolativeDecomp_of_rank_le {m n : Type*} [Fintype n] {r : ℕ}
    (A : Matrix m n ℝ) (hRank : A.rank ≤ r) (hr : r ≤ Fintype.card n) :
    ∃ (J : Fin r → n) (C : Matrix (Fin r) n ℝ), IsInterpolativeDecomp A J C :=
  Matrix.exists_isInterpolativeDecomp_of_rank_le A hRank hr

/-- Simultaneous spectral `ℓ₂`, single-singular-value Frobenius, and Eckart–Young tail Frobenius
interpolative decomposition bounds: for any real matrix `L : Matrix m (Fin N) ℝ` and `r ≤ N`,
there exist `J : Fin r → Fin N` and `C_L : Matrix (Fin r) (Fin N) ℝ` satisfying `IsInterpRule J C_L`
together with all three singular-value approximation bounds. -/
theorem exists_interpRule_spectral_frobenius_and_tail_bounds {m : Type*} [Fintype m] {r N : ℕ}
    (L : Matrix m (Fin N) ℝ) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C_L ∧
        ‖(idApprox L J C_L - L).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * (L.toEuclideanLin).singularValues r ∧
        ‖idApprox L J C_L - L‖ ≤
          Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) * (L.toEuclideanLin).singularValues r ∧
        ‖idApprox L J C_L - L‖ ≤
          Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
            Real.sqrt (∑ j ∈ Finset.univ.filter
                (fun j : Fin (min N (Fintype.card m)) ↦ r ≤ (j : ℕ)),
              ((L.toEuclideanLin).singularValues j) ^ 2) :=
  Matrix.exists_interpRule_spectral_frobenius_and_tail_bounds L hr

/-- Simultaneous spectral `ℓ₂` and sharp single-singular-value Frobenius interpolative
decomposition existence: for every `L : Matrix m (Fin N) ℝ` and `r ≤ N`, there exist
`J : Fin r → Fin N` and `C_L : Matrix (Fin r) (Fin N) ℝ` satisfying `IsInterpRule J C_L`,
`‖idApprox L J C_L - L‖_{2 → 2} ≤ √(r(N - r) + 1) σ_{r + 1}(L)`, and
`‖idApprox L J C_L - L‖_F ≤ √((r + 1)(N - r)) σ_{r + 1}(L)`. -/
theorem exists_interpRule_spectral_and_frobenius_sigma_bounds {m : Type*} [Fintype m] {r N : ℕ}
    (L : Matrix m (Fin N) ℝ) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C_L ∧
        ‖(idApprox L J C_L - L).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * (L.toEuclideanLin).singularValues r ∧
        ‖idApprox L J C_L - L‖ ≤
          Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) * (L.toEuclideanLin).singularValues r :=
  Matrix.exists_interpRule_spectral_and_frobenius_sigma_bounds L hr

private lemma frobenius_norm_sq_eq_sum_sq_real {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private lemma frobenius_norm_le_sqrt_card_mul_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    ‖M‖ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have h1 : ‖(1 : Matrix n n ℝ)‖ = Real.sqrt (Fintype.card n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_sq_real]
    have hdiag : ∀ i : n, ∑ j : n, (1 : Matrix n n ℝ) i j ^ 2 = 1 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hdiag]
  calc ‖M‖ = ‖M * (1 : Matrix n n ℝ)‖ := by rw [Matrix.mul_one]
    _ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖(1 : Matrix n n ℝ)‖ :=
        Matrix.frobenius_norm_mul_le_opNorm_mul M 1
    _ = Real.sqrt (Fintype.card n : ℝ) * ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
        rw [h1, mul_comm]

/-- Any `(J, C_L)` satisfying the spectral single-fidelity bound
`‖idApprox L J C_L - L‖_{2 → 2} ≤ √(r(N - r) + 1) σ_{r + 1}(L)` also satisfies the `√N`-inflated
Frobenius bound `‖idApprox L J C_L - L‖_F ≤ √N * √(r(N - r) + 1) * σ_{r + 1}(L)`. -/
theorem frobenius_idApprox_sub_le_sqrt_mul_mrt_of_l2_opNorm {m : Type*} [Fintype m] {r N : ℕ}
    (L : Matrix m (Fin N) ℝ) (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ)
    (hspec : ‖(idApprox L J C_L - L).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * (L.toEuclideanLin).singularValues r) :
    ‖idApprox L J C_L - L‖ ≤
      Real.sqrt (N : ℝ) * Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
        (L.toEuclideanLin).singularValues r := by
  calc ‖idApprox L J C_L - L‖
      ≤ Real.sqrt (N : ℝ) * ‖(idApprox L J C_L - L).toEuclideanLin.toContinuousLinearMap‖ := by
        simpa only [Fintype.card_fin] using
          frobenius_norm_le_sqrt_card_mul_l2_opNorm (idApprox L J C_L - L)
    _ ≤ Real.sqrt (N : ℝ) *
          (Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * (L.toEuclideanLin).singularValues r) :=
        mul_le_mul_of_nonneg_left hspec (Real.sqrt_nonneg _)
    _ = Real.sqrt (N : ℝ) * Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
          (L.toEuclideanLin).singularValues r := (mul_assoc _ _ _).symm

/-- Moore–Penrose least-squares Frobenius dominance for fixed basis columns `J`: replacing any
interpolation matrix `C` by `(skeletonMatrix L J).pinv * L` never increases the Frobenius
reconstruction residual `‖idApprox L J · - L‖_F`. -/
theorem frobenius_idApprox_pinv_mul_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (L : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    ‖idApprox L J ((skeletonMatrix L J).pinv * L) - L‖ ≤ ‖idApprox L J C - L‖ :=
  Matrix.frobenius_idApprox_pinv_mul_le L J C

/-- The Moore–Penrose least-squares interpolation matrix `(skeletonMatrix L J).pinv * L` reproduces
every selected skeleton column of `L` without error on `J`. -/
theorem idApprox_pinv_mul_submatrix_basis_eq {m n r : Type*} [Fintype m] [Fintype r]
    (L : Matrix m n ℝ) (J : r → n) :
    (idApprox L J ((skeletonMatrix L J).pinv * L)).submatrix id J = skeletonMatrix L J :=
  Matrix.idApprox_pinv_mul_submatrix_basis_eq L J

end SingularValueIDBounds

/-! ### 3. Counterexample to the Literal Frobenius Single-Singular-Value Bound -/

section Counterexample

/-- Explicit `3 × 3` symmetric full-rank counterexample matrix `H = I₃ + 1 1ᵀ` with diagonal
entries `2` and off-diagonal entries `1`, singular values `(4, 1, 1)`, and rank `3`. -/
@[expose, nolint defsWithUnderscore]
def counterexampleMatrixH : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional formula for `counterexampleMatrixH`. -/
theorem counterexampleMatrixH_def :
    counterexampleMatrixH = 1 + Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

/-- Entrywise evaluation of `counterexampleMatrixH`. -/
@[simp, grind =]
theorem counterexampleMatrixH_apply (i j : Fin 3) :
    counterexampleMatrixH i j = (if i = j then 1 else 0) + 1 := by
  simp [counterexampleMatrixH_def, Matrix.one_apply]

/-- Optimal `1`-column basis selector `J₀ = fun _ ↦ 0` for `counterexampleMatrixH`. -/
@[expose, nolint defsWithUnderscore]
def counterexampleOptBasis : Fin 1 → Fin 3 := fun _ ↦ 0

/-- Definitional formula for `counterexampleOptBasis`. -/
theorem counterexampleOptBasis_def : counterexampleOptBasis = fun _ ↦ 0 := rfl

/-- Entrywise evaluation of `counterexampleOptBasis`. -/
@[simp, grind =]
theorem counterexampleOptBasis_apply (l : Fin 1) : counterexampleOptBasis l = 0 := rfl

/-- Optimal `1 × 3` bounded interpolation matrix `[1, 5/6, 5/6]` minimizing the Frobenius residual
for `counterexampleMatrixH` on basis column `0`. -/
@[nolint defsWithUnderscore]
noncomputable def counterexampleOptCoeff : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![(1 : ℝ), 5 / 6, 5 / 6]]

/-- Definitional formula for `counterexampleOptCoeff`. -/
theorem counterexampleOptCoeff_def :
    counterexampleOptCoeff = Matrix.of ![![(1 : ℝ), 5 / 6, 5 / 6]] := by rfl

/-- Restriction of `counterexampleOptCoeff` to `counterexampleOptBasis` is `1`. -/
@[simp, grind =]
theorem counterexampleOptCoeff_submatrix_basis :
    counterexampleOptCoeff.submatrix id counterexampleOptBasis = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [counterexampleOptCoeff_def]

/-- `counterexampleMatrixH` has determinant `4` and matrix rank `3`. -/
theorem rank_counterexampleMatrixH : counterexampleMatrixH.rank = 3 := by
  have hdet : counterexampleMatrixH.det = 4 := by
    simp [Matrix.det_fin_three]
    norm_num
  have hle : counterexampleMatrixH.rank ≤ 3 := by
    simpa only [Fintype.card_fin] using counterexampleMatrixH.rank_le_card_width
  have hge : 3 ≤ counterexampleMatrixH.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨(Equiv.refl (Fin 3)).toEmbedding, (Equiv.refl (Fin 3)).toEmbedding, ?_⟩
    have hsub : counterexampleMatrixH.submatrix (Equiv.refl (Fin 3)).toEmbedding
        (Equiv.refl (Fin 3)).toEmbedding = counterexampleMatrixH := by ext; rfl
    rw [hsub, hdet]
    norm_num
  exact le_antisymm hle hge

/-- Exact singular values `(4, 1, 1)` of `counterexampleMatrixH`: index `0` equals `4`, index `1`
equals `1`, and index `2` equals `1`. -/
theorem singularValues_counterexampleMatrixH :
    (counterexampleMatrixH.toEuclideanLin).singularValues 0 = 4 ∧
      (counterexampleMatrixH.toEuclideanLin).singularValues 1 = 1 ∧
      (counterexampleMatrixH.toEuclideanLin).singularValues 2 = 1 := by
  let a : ℝ := (Real.sqrt 3)⁻¹
  let b : ℝ := (Real.sqrt 2)⁻¹
  let c : ℝ := (Real.sqrt 6)⁻¹
  have ha : a ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hb : b ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc : c ^ 2 = 1 / 6 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![a, b, c], ![a, -b, c], ![a, 0, -2 * c]]
  have hQQt : Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [ha, hb, hc] <;> norm_num
  have hU_mem : Q ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQQt
  let U : Matrix.unitaryGroup (Fin 3) ℝ := ⟨Q, hU_mem⟩
  let V : Matrix.unitaryGroup (Fin 3) ℝ := star U
  let d : Fin 3 → ℝ := ![(4 : ℝ), 1, 1]
  have hd_nonneg : ∀ i : Fin 3, 0 ≤ d i := fun i ↦ by fin_cases i <;> simp [d]
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hfac : counterexampleMatrixH =
      (U : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal d * (V : Matrix (Fin 3) (Fin 3) ℝ) := by
    change counterexampleMatrixH = Q * Matrix.diagonal d * Qᵀ
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [Q, d] <;> ring_nf <;> simp only [ha, hb, hc] <;> norm_num
  have h0 := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    counterexampleMatrixH d hd_nonneg hd_anti U V hfac 0
  have h1 := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    counterexampleMatrixH d hd_nonneg hd_anti U V hfac 1
  have h2 := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    counterexampleMatrixH d hd_nonneg hd_anti U V hfac 2
  exact ⟨by simpa [d] using h0, by simpa [d] using h1, by simpa [d] using h2⟩

/-- Universal squared Frobenius lower bound: for **every** column index map `J : Fin 1 → Fin 3`
and **every** `1 × 3` coefficient matrix `C_L` (without any entrywise bound assumption),
`11 / 3 ≤ ‖idApprox counterexampleMatrixH J C_L - counterexampleMatrixH‖_F ^ 2`. -/
theorem frobenius_sq_idApprox_counterexampleMatrixH_ge (J : Fin 1 → Fin 3)
    (C_L : Matrix (Fin 1) (Fin 3) ℝ) :
    (11 : ℝ) / 3 ≤ ‖idApprox counterexampleMatrixH J C_L - counterexampleMatrixH‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_real]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, idApprox_apply, Fin.sum_univ_one]
  generalize hk : J 0 = k
  fin_cases k <;> simp <;>
    nlinarith [sq_nonneg (C_L 0 0 - 1), sq_nonneg (C_L 0 1 - 1), sq_nonneg (C_L 0 2 - 1),
      sq_nonneg (C_L 0 0 - 5 / 6), sq_nonneg (C_L 0 1 - 5 / 6), sq_nonneg (C_L 0 2 - 5 / 6)]

/-- `(counterexampleOptBasis, counterexampleOptCoeff)` is a valid bounded interpolation rule
(`Function.Injective`, identity restriction on basis column `0`, and entries in `[-1, 1]`). -/
theorem isInterpRule_counterexampleOpt :
    IsInterpRule counterexampleOptBasis counterexampleOptCoeff := by
  rw [isInterpRule_iff]
  refine ⟨Function.injective_of_subsingleton _, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [counterexampleOptCoeff_def]
  · intro i j
    fin_cases i; fin_cases j <;> simp [counterexampleOptCoeff_def] <;> norm_num

/-- `(counterexampleOptBasis, counterexampleOptCoeff)` attains the exact minimum Frobenius residual
`√(11 / 3)` on `counterexampleMatrixH`. -/
theorem frobenius_idApprox_counterexampleOpt_eq :
    ‖idApprox counterexampleMatrixH counterexampleOptBasis counterexampleOptCoeff -
        counterexampleMatrixH‖ = Real.sqrt (11 / 3) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [frobenius_norm_sq_eq_sum_sq_real]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, idApprox_apply, Fin.sum_univ_one,
    counterexampleOptBasis_apply, counterexampleOptCoeff_def]
  simp
  norm_num

/-- While violating the literal Frobenius bound `√3`, `(counterexampleOptBasis,
counterexampleOptCoeff)` satisfies the spectral `ℓ₂` operator-norm bound `≤ √(8 / 3) ≤ √3`. -/
theorem l2_opNorm_idApprox_counterexampleOpt_le :
    ‖(idApprox counterexampleMatrixH counterexampleOptBasis counterexampleOptCoeff -
        counterexampleMatrixH).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((1 * (3 - 1) + 1 : ℕ) : ℝ) *
        (counterexampleMatrixH.toEuclideanLin).singularValues 1 := by
  rw [singularValues_counterexampleMatrixH.2.1, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.sub_apply, idApprox_apply, Fin.sum_univ_one, counterexampleOptBasis_apply,
    counterexampleOptCoeff_def, LinearMap.coe_toContinuousLinearMap', WithLp.ofLp_toLp]
  simp only [counterexampleMatrixH_apply, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hnonneg1 : 0 ≤ (v.ofLp 0) ^ 2 := sq_nonneg _
  have hnonneg2 : 0 ≤ (v.ofLp 1 - v.ofLp 2) ^ 2 := sq_nonneg _
  have hnonneg3 : 0 ≤ (v.ofLp 1 + v.ofLp 2) ^ 2 := sq_nonneg _
  push_cast
  nlinarith

private lemma opNorm_one_fin_three :
    ‖(1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  have hid : (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    ext x i
    simp
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
      simp [EuclideanSpace.single] at h0⟩
  rw [hid, ContinuousLinearMap.norm_id]

/-- Counterexample on genuine `3 × 3` full-rank standing-assumption matrices (`M_L = M_H = 3`,
`N = 3`, `r = 1`, `H.rank = 3 > r`, `IsUnit T`, `L = T * H`) demonstrating that for **every**
column selector `J : Fin 1 → Fin 3` and **every** `1 × 3` interpolation matrix `C_L`, both the
single-fidelity Frobenius residual `‖idApprox L J C_L - L‖_F` and the bi-fidelity Frobenius
residual `‖bifidelityApprox (skeletonMatrix H J) C_L - H‖_F` are at least `√(11 / 3)` and
strictly exceed `‖T⁻¹‖₂ * √(1 * (3 - 1) + 1) * σ₂(L) = √3`, while an explicit bounded
interpolation rule `(J₀, C₀)` achieves `√(11 / 3)`. -/
theorem exists_counterexample_appendixB_frobenius_eq_B6 :
    ∃ (T H : Matrix (Fin 3) (Fin 3) ℝ),
      let L := T * H
      H.rank = 3 ∧ 1 < H.rank ∧ IsUnit T ∧
        (L.toEuclideanLin).singularValues 1 = 1 ∧
        ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
        (∀ (J : Fin 1 → Fin 3) (C_L : Matrix (Fin 1) (Fin 3) ℝ),
          (11 : ℝ) / 3 ≤ ‖idApprox L J C_L - L‖ ^ 2 ∧
          Real.sqrt ((1 * (3 - 1) + 1 : ℕ) : ℝ) * (L.toEuclideanLin).singularValues 1 <
            ‖idApprox L J C_L - L‖ ∧
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
              Real.sqrt ((1 * (3 - 1) + 1 : ℕ) : ℝ) * (L.toEuclideanLin).singularValues 1 <
            ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖) ∧
        ∃ (J₀ : Fin 1 → Fin 3) (C₀ : Matrix (Fin 1) (Fin 3) ℝ),
          IsInterpRule J₀ C₀ ∧
          ‖idApprox L J₀ C₀ - L‖ = Real.sqrt (11 / 3) ∧
          ‖bifidelityApprox (skeletonMatrix H J₀) C₀ - H‖ = Real.sqrt (11 / 3) ∧
          Real.sqrt 3 < Real.sqrt (11 / 3) := by
  refine ⟨1, counterexampleMatrixH, ?_⟩
  dsimp only
  rw [Matrix.one_mul, inv_one]
  have hsig1 : (counterexampleMatrixH.toEuclideanLin).singularValues 1 = 1 :=
    singularValues_counterexampleMatrixH.2.1
  have hnorm1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 :=
    opNorm_one_fin_three
  have hsqrt_lt : Real.sqrt 3 < Real.sqrt (11 / 3) := by
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨rank_counterexampleMatrixH, by rw [rank_counterexampleMatrixH]; omega, isUnit_one,
    hsig1, hnorm1, ?_, counterexampleOptBasis, counterexampleOptCoeff,
    isInterpRule_counterexampleOpt, frobenius_idApprox_counterexampleOpt_eq, ?_, hsqrt_lt⟩
  · intro J C_L
    have hsq := frobenius_sq_idApprox_counterexampleMatrixH_ge J C_L
    have hlt_id : Real.sqrt ((1 * (3 - 1) + 1 : ℕ) : ℝ) *
        (counterexampleMatrixH.toEuclideanLin).singularValues 1 <
        ‖idApprox counterexampleMatrixH J C_L - counterexampleMatrixH‖ := by
      rw [hsig1, mul_one]
      have h3 : ((1 * (3 - 1) + 1 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_lt_sqrt (by norm_num) (lt_of_lt_of_le (by norm_num : (3 : ℝ) < 11 / 3) hsq)
    have hbif_eq : bifidelityApprox (skeletonMatrix counterexampleMatrixH J) C_L =
        idApprox counterexampleMatrixH J C_L := by
      rw [bifidelityApprox_def, idApprox_def]
    refine ⟨hsq, hlt_id, ?_⟩
    rw [hnorm1, one_mul, hbif_eq]
    exact hlt_id
  · rw [bifidelityApprox_def, ← idApprox_def]
    exact frobenius_idApprox_counterexampleOpt_eq

end Counterexample

end Papers.arxiv_2509_12243
