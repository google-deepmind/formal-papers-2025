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

public import Papers.arxiv_2509_12243.InterpolativeErrorBounds
public import Papers.arxiv_2509_12243.LinearOperatorID

import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Repaired Spectral and Frobenius Bi-Fidelity Singular-Value Error Bounds

This module formalizes under standard Lean axioms the repaired spectral `ℓ₂` and Frobenius-norm
bi-fidelity singular-value error bounds for linear low-fidelity operators `L = T * H` with
invertible `T : Matrix m m ℝ`, completing the analysis of Appendix B (lines 86–90,
Eq. (B.6)) of Cutforth, Fan, Zahtila, Doostan, and Darve (`arXiv:2509.12243v1`):

1. **Conditional bi-fidelity transfer bounds**: lifting single-fidelity spectral `ℓ₂` or Frobenius
   error bounds on `L = T * H` through `‖T⁻¹‖_{2 → 2}`
   (`l2_opNorm_bifidelityApprox_sub_le_of_mrt_id` and
   `frobenius_bifidelityApprox_sub_le_of_id_bound`).
2. **Unconditional bi-fidelity ID and least-squares existence bounds**: simultaneous existence of
   a bounded interpolation rule `(J, C_L)` (`IsInterpRule J C_L`) constructed purely from `T * H`
   achieving the spectral `ℓ₂` bound `‖T⁻¹‖₂ √(r(N - r) + 1) σ_{r + 1}(T * H)`, the sharp
   single-singular-value Frobenius bound `‖T⁻¹‖₂ √((r + 1)(N - r)) σ_{r + 1}(T * H)`, and the
   Eckart–Young tail Frobenius bound `‖T⁻¹‖₂ √(r(N - r) + 1) (∑_{j ≥ r} σ_{j + 1}(T * H)²)^{1/2}`,
   along with Moore–Penrose least-squares dominance, parametric `deterministicBifidelityID` snapshot
   bounds, `Matrix.matrixSingularValue` bridge, and a strict non-degenerate `3 × 3` witness.

## Main declarations

- `Papers.«arxiv-2509.12243».l2_opNorm_bifidelityApprox_sub_le_of_mrt_id`,
  `Papers.«arxiv-2509.12243».frobenius_bifidelityApprox_sub_le_of_id_bound`,
  `Papers.«arxiv-2509.12243».exists_interpRule_bifidelity_bounds`,
  `Papers.«arxiv-2509.12243».exists_bifidelity_l2_opNorm_le_mrt_bound`,
  `Papers.«arxiv-2509.12243».frobenius_bifidelityApprox_pinv_mul_le`,
  `Papers.«arxiv-2509.12243».exists_basis_pinv_bifidelity_frobenius_bound`,
  `Papers.«arxiv-2509.12243».exists_interpRule_deterministicBifidelityID_bounds`,
  `Papers.«arxiv-2509.12243».exists_interpRule_bifidelity_matrixSingularValue_bounds`,
  `Papers.«arxiv-2509.12243».exists_strict_approx_bifidelity_mrt_witness_fin_three`.

## Source correspondence

- `sections/A-appendix.tex`, Appendix B (lines 86–90, Eq. (B.6)) and
  P. G. Martinsson, V. Rokhlin, M. Tygert, "A randomized algorithm for the decomposition of
  matrices", *Appl. Comput. Harmon. Anal.* 30(1), 47–68 (2011), Lemma 3.2:
  - Spectral `ℓ₂` bi-fidelity bound: `l2_opNorm_bifidelityApprox_sub_le_of_mrt_id`,
    `exists_bifidelity_l2_opNorm_le_mrt_bound`.
  - Sharp single-singular-value and Eckart–Young tail Frobenius bi-fidelity bounds:
    `frobenius_bifidelityApprox_sub_le_of_id_bound`, `exists_interpRule_bifidelity_bounds`,
    `frobenius_bifidelityApprox_pinv_mul_le`, `exists_basis_pinv_bifidelity_frobenius_bound`,
    `exists_interpRule_deterministicBifidelityID_bounds`,
    `exists_interpRule_bifidelity_matrixSingularValue_bounds`.
  - Non-degenerate `3 × 3` strict-approximation witness:
    `exists_strict_approx_bifidelity_mrt_witness_fin_three`.

## Formalization Notes

- **Appendix B, lines 86–89, Eq. (B.6) (`arXiv:2509.12243v1`, `sections/A-appendix.tex`)**:
  Eq. (B.6) combines `‖Ĥ - H‖_F ≤ ‖T⁻¹‖₂ ‖L̂ - L‖_F` with a literal Frobenius transcription of
  Martinsson, Rokhlin, and Tygert (2011, Lemma 3.2), `‖L̂ - L‖_F ≤ √(r(N - r) + 1) σ_{r + 1}(L)`,
  to state `‖Ĥ - H‖_F ≤ ‖T⁻¹‖₂ √(r(N - r) + 1) σ_{r + 1}(L)`. As proved in
  `Papers.«arxiv-2509.12243».exists_counterexample_appendixB_frobenius_eq_B6`
  (`InterpolativeErrorBounds`), the literal Frobenius bound fails on `3 × 3` full-rank matrices.
  This module provides both repaired forms: the exact `√(r(N - r) + 1) σ_{r + 1}(T * H)` bound in
  the spectral `ℓ₂` operator norm (`exists_bifidelity_l2_opNorm_le_mrt_bound`) and the valid
  Frobenius bounds with single-singular-value factor `√((r + 1)(N - r))` and with the Eckart–Young
  tail `(∑_{j ≥ r} σ_{j + 1}(T * H)²)^{1/2}` (`exists_interpRule_bifidelity_bounds`,
  `exists_basis_pinv_bifidelity_frobenius_bound`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2509_12243

/-! ### 1. Repaired Spectral and Frobenius Bi-Fidelity Error Bounds -/

section RepairedBifidelityBounds

/-- Conditional spectral `ℓ₂` bi-fidelity error bound: for invertible `T : Matrix m m ℝ` and
`L = T * H`, any `(J, C_L)` satisfying the spectral single-fidelity bound
`‖idApprox (T * H) J C_L - T * H‖_{2 → 2} ≤ √(r(N - r) + 1) σ_{r + 1}(T * H)` satisfies
`‖bifidelityApprox (skeletonMatrix H J) C_L - H‖_{2 → 2} ≤
‖T⁻¹‖_{2 → 2} * √(r(N - r) + 1) * σ_{r + 1}(T * H)`. -/
theorem l2_opNorm_bifidelityApprox_sub_le_of_mrt_id {m : Type*} [Fintype m] [DecidableEq m]
    {r N : ℕ} {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m (Fin N) ℝ)
    (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ)
    (hMRT : ‖(idApprox (T * H) J C_L - T * H).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * ((T * H).toEuclideanLin).singularValues r) :
    ‖(bifidelityApprox (skeletonMatrix H J) C_L - H).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * ((T * H).toEuclideanLin).singularValues r := by
  calc ‖(bifidelityApprox (skeletonMatrix H J) C_L - H).toEuclideanLin.toContinuousLinearMap‖
      ≤ ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          ‖(idApprox (T * H) J C_L - T * H).toEuclideanLin.toContinuousLinearMap‖ :=
        l2_opNorm_sub_highFidelity_le_inv_opNorm_mul hT H J C_L
    _ ≤ ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          (Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
            ((T * H).toEuclideanLin).singularValues r) :=
        mul_le_mul_of_nonneg_left hMRT (norm_nonneg _)
    _ = ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
            ((T * H).toEuclideanLin).singularValues r :=
        (mul_assoc _ _ _).symm

/-- Conditional Frobenius bi-fidelity error bound: for invertible `T : Matrix m m ℝ`, any upper
bound `B` on the low-fidelity Frobenius residual `‖idApprox (T * H) J C_L - T * H‖_F` yields
`‖bifidelityApprox (skeletonMatrix H J) C_L - H‖_F ≤ ‖T⁻¹‖_{2 → 2} * B`. -/
theorem frobenius_bifidelityApprox_sub_le_of_id_bound {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r] {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m n ℝ)
    (J : r → n) (C_L : Matrix r n ℝ) {B : ℝ}
    (hB : ‖idApprox (T * H) J C_L - T * H‖ ≤ B) :
    ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ≤
      ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ * B :=
  (frobenius_sub_highFidelity_le_inv_opNorm_mul hT H J C_L).trans
    (mul_le_mul_of_nonneg_left hB (norm_nonneg _))

/-- Unconditional simultaneous bi-fidelity ID existence: given invertible `T : Matrix m m ℝ`,
`H : Matrix m (Fin N) ℝ`, and `hr : r ≤ N`, there exist `J : Fin r → Fin N` and
`C_L : Matrix (Fin r) (Fin N) ℝ` (constructed purely from `L = T * H`) satisfying
`IsInterpRule J C_L` together with the spectral `ℓ₂` bound, the sharp single-singular-value
Frobenius bound, and the Eckart–Young tail Frobenius bound on the bi-fidelity error. -/
theorem exists_interpRule_bifidelity_bounds {m : Type*} [Fintype m] [DecidableEq m] {r N : ℕ}
    {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m (Fin N) ℝ) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C_L ∧
        ‖(bifidelityApprox (skeletonMatrix H J) C_L - H).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * ((T * H).toEuclideanLin).singularValues r ∧
        ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) * ((T * H).toEuclideanLin).singularValues r ∧
        ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
              Real.sqrt (∑ j ∈ Finset.univ.filter
                  (fun j : Fin (min N (Fintype.card m)) ↦ r ≤ (j : ℕ)),
                (((T * H).toEuclideanLin).singularValues j) ^ 2) := by
  obtain ⟨J, C_L, hRule, hspec, hfrob_sig, hfrob_tail⟩ :=
    exists_interpRule_spectral_frobenius_and_tail_bounds (T * H) hr
  refine ⟨J, C_L, hRule, l2_opNorm_bifidelityApprox_sub_le_of_mrt_id hT H J C_L hspec, ?_, ?_⟩
  · simpa only [mul_assoc] using frobenius_bifidelityApprox_sub_le_of_id_bound hT H J C_L hfrob_sig
  · simpa only [mul_assoc] using
      frobenius_bifidelityApprox_sub_le_of_id_bound hT H J C_L hfrob_tail

/-- Spectral `ℓ₂` bi-fidelity existence corollary: for invertible `T : Matrix m m ℝ`,
`H : Matrix m (Fin N) ℝ`, and `hr : r ≤ N`, there exists a bounded interpolation rule `(J, C_L)`
such that `‖bifidelityApprox (skeletonMatrix H J) C_L - H‖_{2 → 2} ≤
‖T⁻¹‖_{2 → 2} * √(r(N - r) + 1) * σ_{r + 1}(T * H)`. -/
theorem exists_bifidelity_l2_opNorm_le_mrt_bound {m : Type*} [Fintype m] [DecidableEq m] {r N : ℕ}
    {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m (Fin N) ℝ) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C_L ∧
        ‖(bifidelityApprox (skeletonMatrix H J) C_L - H).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * ((T * H).toEuclideanLin).singularValues r := by
  obtain ⟨J, C_L, hRule, hspec, -, -⟩ := exists_interpRule_bifidelity_bounds hT H hr
  exact ⟨J, C_L, hRule, hspec⟩

/-- Moore–Penrose least-squares bi-fidelity Frobenius bound: for any invertible `T`, basis `J`, and
candidate coefficient matrix `C_L`, using the low-fidelity least-squares coefficients
`(skeletonMatrix (T * H) J).pinv * (T * H)` satisfies
`‖bifidelityApprox (skeletonMatrix H J) ((skeletonMatrix (T * H) J).pinv * (T * H)) - H‖_F ≤
‖T⁻¹‖_{2 → 2} * ‖idApprox (T * H) J C_L - T * H‖_F`. -/
theorem frobenius_bifidelityApprox_pinv_mul_le {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r] {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m n ℝ)
    (J : r → n) (C_L : Matrix r n ℝ) :
    ‖bifidelityApprox (skeletonMatrix H J)
        ((skeletonMatrix (T * H) J).pinv * (T * H)) - H‖ ≤
      ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖idApprox (T * H) J C_L - T * H‖ :=
  frobenius_bifidelityApprox_sub_le_of_id_bound hT H J
    ((skeletonMatrix (T * H) J).pinv * (T * H)) (frobenius_idApprox_pinv_mul_le (T * H) J C_L)

/-- Existence of `r` distinct basis columns `J : Fin r → Fin N` for which the unregularized
low-fidelity Moore–Penrose least-squares rule `C_ls = (skeletonMatrix (T * H) J).pinv * (T * H)`
simultaneously satisfies both repaired Frobenius bi-fidelity bounds (single-singular-value and
Eckart–Young tail). -/
theorem exists_basis_pinv_bifidelity_frobenius_bound {m : Type*} [Fintype m] [DecidableEq m]
    {r N : ℕ} {T : Matrix m m ℝ} (hT : IsUnit T) (H : Matrix m (Fin N) ℝ) (hr : r ≤ N) :
    ∃ J : Fin r → Fin N,
      Function.Injective J ∧
        ‖bifidelityApprox (skeletonMatrix H J)
            ((skeletonMatrix (T * H) J).pinv * (T * H)) - H‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) *
              ((T * H).toEuclideanLin).singularValues r ∧
        ‖bifidelityApprox (skeletonMatrix H J)
            ((skeletonMatrix (T * H) J).pinv * (T * H)) - H‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
              Real.sqrt (∑ j ∈ Finset.univ.filter
                  (fun j : Fin (min N (Fintype.card m)) ↦ r ≤ (j : ℕ)),
                (((T * H).toEuclideanLin).singularValues j) ^ 2) := by
  obtain ⟨J, C_L, hRule, -, hfrob_sig, hfrob_tail⟩ :=
    exists_interpRule_spectral_frobenius_and_tail_bounds (T * H) hr
  refine ⟨J, (isInterpRule_iff.mp hRule).1, ?_, ?_⟩
  · calc ‖bifidelityApprox (skeletonMatrix H J)
            ((skeletonMatrix (T * H) J).pinv * (T * H)) - H‖
        ≤ ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖idApprox (T * H) J C_L - T * H‖ :=
          frobenius_bifidelityApprox_pinv_mul_le hT H J C_L
      _ ≤ ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) *
              ((T * H).toEuclideanLin).singularValues r := by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left hfrob_sig (norm_nonneg _)
  · calc ‖bifidelityApprox (skeletonMatrix H J)
            ((skeletonMatrix (T * H) J).pinv * (T * H)) - H‖
        ≤ ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖idApprox (T * H) J C_L - T * H‖ :=
          frobenius_bifidelityApprox_pinv_mul_le hT H J C_L
      _ ≤ ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
              Real.sqrt (∑ j ∈ Finset.univ.filter
                  (fun j : Fin (min N (Fintype.card m)) ↦ r ≤ (j : ℕ)),
                (((T * H).toEuclideanLin).singularValues j) ^ 2) := by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left hfrob_tail (norm_nonneg _)

/-- Parametric snapshot form of the repaired bi-fidelity singular-value bounds for
`deterministicBifidelityID`: if `dataMatrix vL pts = T * dataMatrix vH pts` with `IsUnit T` and
`r ≤ N`, there exists a bounded interpolation rule `(J, C_L)` computed from `dataMatrix vL pts`
exact on basis snapshots `pts ∘ J` and satisfying both spectral and Frobenius bounds. -/
theorem exists_interpRule_deterministicBifidelityID_bounds {ξ m : Type*} [Fintype m]
    [DecidableEq m] {r N : ℕ} (vL vH : ξ → m → ℝ) (pts : Fin N → ξ) {T : Matrix m m ℝ}
    (hT : IsUnit T) (hLH : dataMatrix vL pts = T * dataMatrix vH pts) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C_L ∧
        (∀ l : Fin r, (deterministicBifidelityID vH pts J C_L).col (J l) = vH (pts (J l))) ∧
        ‖(deterministicBifidelityID vH pts J C_L -
            dataMatrix vH pts).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
              ((dataMatrix vL pts).toEuclideanLin).singularValues r ∧
        ‖deterministicBifidelityID vH pts J C_L - dataMatrix vH pts‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) *
              ((dataMatrix vL pts).toEuclideanLin).singularValues r := by
  obtain ⟨J, C_L, hRule, hspec, hfrob, -⟩ :=
    exists_interpRule_bifidelity_bounds hT (dataMatrix vH pts) hr
  rw [← hLH] at hspec hfrob
  refine ⟨J, C_L, hRule,
    deterministicBifidelityID_col_basis vH pts J (isInterpRule_iff.mp hRule).2.1, ?_, ?_⟩
  · simpa only [deterministicBifidelityID_def] using hspec
  · simpa only [deterministicBifidelityID_def] using hfrob

/-- Bridge to `Matrix.matrixSingularValue` on `Fin M × Fin N` matrices: for invertible
`T : Matrix (Fin M) (Fin M) ℝ`, `H : Matrix (Fin M) (Fin N) ℝ`, and `hr : r ≤ N`, there exists a
bounded interpolation rule `(J, C_L)` simultaneously satisfying the spectral `ℓ₂` and sharp
Frobenius bi-fidelity bounds expressed via `(T * H).matrixSingularValue r`. -/
theorem exists_interpRule_bifidelity_matrixSingularValue_bounds {M r N : ℕ}
    {T : Matrix (Fin M) (Fin M) ℝ} (hT : IsUnit T) (H : Matrix (Fin M) (Fin N) ℝ) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C_L : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C_L ∧
        ‖(bifidelityApprox (skeletonMatrix H J) C_L - H).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * (T * H).matrixSingularValue r ∧
        ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) * (T * H).matrixSingularValue r := by
  obtain ⟨J, C_L, hRule, hspec, hfrob, -⟩ := exists_interpRule_bifidelity_bounds hT H hr
  rw [← Matrix.matrixSingularValue_eq_singularValues] at hspec hfrob
  exact ⟨J, C_L, hRule, hspec, hfrob⟩

/-- Non-degenerate `3 × 3` witness with non-identity invertible operator `T = diag(2, 3, 1)` and
full-rank `H` (`H.rank = 3 > 1 = r`) having strictly positive `(r + 1)`-st low-fidelity singular
value and strictly positive bi-fidelity residual simultaneously satisfying both repaired spectral
and Frobenius bounds. -/
theorem exists_strict_approx_bifidelity_mrt_witness_fin_three :
    ∃ (T H : Matrix (Fin 3) (Fin 3) ℝ) (J : Fin 1 → Fin 3) (C_L : Matrix (Fin 1) (Fin 3) ℝ),
      IsUnit T ∧ T ≠ 1 ∧ H.rank = 3 ∧ IsInterpRule J C_L ∧
        0 < ((T * H).toEuclideanLin).singularValues 1 ∧
        0 < ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ∧
        ‖(bifidelityApprox (skeletonMatrix H J) C_L - H).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt ((1 * (3 - 1) + 1 : ℕ) : ℝ) * ((T * H).toEuclideanLin).singularValues 1 ∧
        ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ ≤
          ‖T⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (((1 + 1) * (3 - 1) : ℕ) : ℝ) *
              ((T * H).toEuclideanLin).singularValues 1 := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 3, 1]
  let H : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hT_unit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit ?_
    simp [T, Matrix.det_diagonal, Fin.prod_univ_three]
  have hT_ne_one : T ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [T] at h00
  have hH_rank : H.rank = 3 := by
    simp [H, Fintype.card_fin]
  obtain ⟨J, C_L, hRule, hspec, hfrob, -⟩ :=
    exists_interpRule_bifidelity_bounds hT_unit H (by decide : 1 ≤ 3)
  have hTH : T * H = Matrix.diagonal ![(2 : ℝ), 3, 1] := by simp [T, H]
  have hsig1 : ((T * H).toEuclideanLin).singularValues 1 = 2 := by
    rw [hTH]
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 1, 0], ![1, 0, 0], ![0, 0, 1]]
    have hPPt : P * Pᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
    have hP_mem : P ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hPPt
    let U : Matrix.unitaryGroup (Fin 3) ℝ := ⟨P, hP_mem⟩
    let d : Fin 3 → ℝ := ![(3 : ℝ), 2, 1]
    have hd_nn : ∀ i : Fin 3, 0 ≤ d i := fun i ↦ by fin_cases i <;> simp [d]
    have hd_anti : Antitone d := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢; norm_num
    have hfac : Matrix.diagonal ![(2 : ℝ), 3, 1] =
        (U : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal d *
          ((star U : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
      change Matrix.diagonal ![(2 : ℝ), 3, 1] = P * Matrix.diagonal d * Pᵀ
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [P, d]
    simpa [d] using
      Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
        (Matrix.diagonal ![(2 : ℝ), 3, 1]) d hd_nn hd_anti U (star U) hfac 1
  have hres_pos : 0 < ‖bifidelityApprox (skeletonMatrix H J) C_L - H‖ := by
    rw [norm_pos_iff]
    intro hzero
    have heq : bifidelityApprox (skeletonMatrix H J) C_L = H := sub_eq_zero.mp hzero
    have hrank_le : H.rank ≤ 1 :=
      (Matrix.rank_le_iff_exists_eq_mul H 1).mpr ⟨skeletonMatrix H J, C_L, by
        rw [← bifidelityApprox_def, heq]⟩
    omega
  exact ⟨T, H, J, C_L, hT_unit, hT_ne_one, hH_rank, hRule, by linarith, hres_pos, hspec, hfrob⟩

end RepairedBifidelityBounds

end Papers.arxiv_2509_12243
