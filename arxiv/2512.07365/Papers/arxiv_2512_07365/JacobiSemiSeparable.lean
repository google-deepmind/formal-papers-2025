module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles,
   "On semi-separability and differentiation matrices", arXiv:2512.07365,
   https://arxiv.org/abs/2512.07365 (2025-12-08). Original paper copyright (c) 2025
   Arieh Iserles, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07365.JacobiDiffMatrix
public import Papers.arxiv_2512_07365.SemiSeparableProducts

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-2 Semi-Separability of the Jacobi Differentiation Matrix and Its Square

Formalizes Section 1.3 (line 135) and Section 3 (Theorem 3.1, Footnote 3, and lines 427–454)
of Arieh Iserles, *On semi-separability and differentiation matrices* (`arXiv:2512.07365v1`),
constructing the explicit rank-2 skew-symmetric semi-separable generator of `jacobiDiffMatrix α β`,
proving exact semi-separable rank `2` (and `Matrix.IsOffDiagSemiseparable 2` but not `1`) for all
`0 < α` and `0 < β`, proving rank-1 parity blocks for ultraspherical parameters `α = β`,
establishing sharp Stirling-asymptotic summability and partial-sum convergence criteria (`1 < α`,
`1 < β`, and `2 < α + β`) for Eq. `(3.4)` and entrywise convergence of `𝒟²` (with direct
refutation at `(α, β) = (1, 1)`), proving the infinite-dimensional Parseval inner-product formula
and negative semidefiniteness of every finite principal submatrix of `𝒟²`, and recording the
Footnote-3 skew-symmetry and semidefiniteness power laws for `𝒟_N`.

## Main declarations

* `Papers.arxiv_2512_07365.jacobiDiffGenA1`, `Papers.arxiv_2512_07365.jacobiDiffGenB1`,
  `Papers.arxiv_2512_07365.jacobiDiffGenA2`, `Papers.arxiv_2512_07365.jacobiDiffGenB2`,
  `Papers.arxiv_2512_07365.jacobiDiffGen`,
  `Papers.arxiv_2512_07365.toMatrix_jacobiDiffGen`,
  `Papers.arxiv_2512_07365.isSemiSeparableRankLe_jacobiDiffMatrix`,
  `Papers.arxiv_2512_07365.isSemiSeparableExactRank_jacobiDiffMatrix`,
  `Papers.arxiv_2512_07365.isOffDiagSemiseparable_jacobiDiffMatrix`,
  `Papers.arxiv_2512_07365.not_isOffDiagSemiseparable_one_jacobiDiffMatrix`: explicit rank-2
  skew-symmetric generator representation, exact semi-separable rank `2`, and canonical
  `Matrix.IsOffDiagSemiseparable 2` (and `¬ Matrix.IsOffDiagSemiseparable 1`) characterization of
  `jacobiDiffMatrix α β` for all `0 < α` and `0 < β`.
* `Papers.arxiv_2512_07365.jacobiDiffGenB1_sq`,
  `Papers.arxiv_2512_07365.jacobiDiffGenB2_sq`,
  `Papers.arxiv_2512_07365.jacobiDiffGenB1_mul_B2`,
  `Papers.arxiv_2512_07365.jacobiDiffGenB1_sq_isEquivalent`,
  `Papers.arxiv_2512_07365.jacobiDiffGenB2_sq_isEquivalent`,
  `Papers.arxiv_2512_07365.abs_jacobiDiffGenB1_mul_B2_isEquivalent`,
  `Papers.arxiv_2512_07365.summable_jacobiDiffGenB1_sq_iff`,
  `Papers.arxiv_2512_07365.summable_jacobiDiffGenB2_sq_iff`,
  `Papers.arxiv_2512_07365.summable_jacobiDiffGenB1_mul_B2_iff`,
  `Papers.arxiv_2512_07365.partialSumConverges_jacobiDiffGenB1_sq_iff`,
  `Papers.arxiv_2512_07365.partialSumConverges_jacobiDiffGenB2_sq_iff`,
  `Papers.arxiv_2512_07365.not_summable_jacobiDiffGenB1_sq_one`: closed-form Gamma ratios,
  Stirling asymptotic equivalences `~ (1 / 2) n ^ (1 - 2 * β)` / `(1 / 2) n ^ (1 - 2 * α)` /
  `(1 / 2) n ^ (1 - (α + β))`, exact `iff` summability and partial-sum convergence thresholds
  `1 < β`, `1 < α`, and `2 < α + β`, and divergence witness at `(α, β) = (1, 1)`.
* `Papers.arxiv_2512_07365.infMatrixMulConverges_jacobiDiffMatrix`,
  `Papers.arxiv_2512_07365.infMatrixMulSummable_jacobiDiffMatrix`,
  `Papers.arxiv_2512_07365.infMatrixMulConverges_jacobiDiffMatrix_iff`,
  `Papers.arxiv_2512_07365.infMatrixMulSummable_jacobiDiffMatrix_iff`,
  `Papers.arxiv_2512_07365.not_infMatrixMulConverges_jacobiDiffMatrix_one`,
  `Papers.arxiv_2512_07365.not_infMatrixMulSummable_jacobiDiffMatrix_one`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrixSqGen`,
  `Papers.arxiv_2512_07365.toMatrix_jacobiDiffMatrixSqGen`,
  `Papers.arxiv_2512_07365.isSemiSeparableRankLe_jacobiDiffMatrix_sq`,
  `Papers.arxiv_2512_07365.isOffDiagSemiseparable_jacobiDiffMatrix_sq`,
  `Papers.arxiv_2512_07365.infMatrixMul_jacobiDiffMatrix_eq_neg_inner`,
  `Papers.arxiv_2512_07365.posSemidef_neg_infMatrixMul_jacobiDiffMatrix_submatrix`,
  `Papers.arxiv_2512_07365.posSemidef_neg_infMatrixMul_jacobiDiffMatrix_trunc`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrixTrunc`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrixTrunc_transpose`,
  `Papers.arxiv_2512_07365.posSemidef_neg_jacobiDiffMatrixTrunc_sq`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrixTrunc_pow_odd_transpose`,
  `Papers.arxiv_2512_07365.posSemidef_neg_jacobiDiffMatrixTrunc_pow_four_mul_add_two`,
  `Papers.arxiv_2512_07365.posSemidef_jacobiDiffMatrixTrunc_pow_four_mul`: sharp `iff`
  (`1 < α ∧ 1 < β`) for both conditional and unconditional entrywise convergence of `𝒟²` and
  refutation at `(1, 1)`, explicit rank-4 semi-separable generator and
  `Matrix.IsOffDiagSemiseparable 4` bound for `𝒟²`, infinite Parseval Gram identity `-⟪φ_m', φ_n'⟫`
  and negative semidefiniteness of every finite principal submatrix of `𝒟²`, and Footnote-3
  skew-symmetry and semidefiniteness power laws for `𝒟_N`.
* `Papers.arxiv_2512_07365.jacobiDiffMatrix_self_eq_rank_one_of_lt_of_odd`,
  `Papers.arxiv_2512_07365.rank_submatrix_jacobiDiffMatrix_self_le_one_of_parity`: ultraspherical
  (`α = β`) odd-parity rank-1 factorization and parity-block submatrix rank bound `≤ 1`
  (Section 1.3, line 135).

## Source correspondence

* `SemiSeparability_paper.tex` (`arXiv:2512.07365v1`, Section 1.3 and Section 3):
  - Line 135 (Section 1.3): `jacobiDiffMatrix_self_eq_rank_one_of_lt_of_odd` and
    `rank_submatrix_jacobiDiffMatrix_self_le_one_of_parity`.
  - Lines 331–344 (Theorem 3.1): `jacobiDiffGenA1` through
    `not_isOffDiagSemiseparable_one_jacobiDiffMatrix`.
  - Line 346 (Footnote 3): `jacobiDiffMatrixTrunc_pow_odd_transpose`,
    `posSemidef_neg_jacobiDiffMatrixTrunc_pow_four_mul_add_two`, and
    `posSemidef_jacobiDiffMatrixTrunc_pow_four_mul`.
  - Lines 427–454 (Eq. `(3.4)` and conclusion of Section 3): `jacobiDiffGenB1_sq` through
    `posSemidef_neg_jacobiDiffMatrixTrunc_sq`.

## Formalization Notes

* In Theorem 3.1 (lines 334–339), inheriting the omitted `n!` factor from Eq. `(2.2)` and the
  sign error from Eq. `(2.11)`, the paper writes `1 / m!` in `𝐚_m^{[1]}, 𝐚_m^{[2]}`, omits
  `√(n!)` in `𝐛_n^{[1]}, 𝐛_n^{[2]}`, and reverses the signs of `𝐚_m^{[1]}` and `𝐚_m^{[2]}`;
  repaired in `jacobiDiffGenA1`, `jacobiDiffGenB1`, `jacobiDiffGenA2`, `jacobiDiffGenB2`, and
  `toMatrix_jacobiDiffGen`.
* In Eq. `(3.4)` (lines 433–453), omitting `n!` in `𝐛_n^{[1]}, 𝐛_n^{[2]}` made the series in
  Eq. `(3.4)` appear to be entire hypergeometric series converging for all `α, β > 0`. With the
  true orthonormalization constants `κ_n`, Stirling's asymptotic `Γ(n + 1 + s) ~ n^s n!` yields
  `(𝐛_n^{[1]})² ~ (1 / 2) n^{1 - 2β}`, `(𝐛_n^{[2]})² ~ (1 / 2) n^{1 - 2α}`, and
  `|𝐛_n^{[1]} 𝐛_n^{[2]}| ~ (1 / 2) n^{1 - (α + β)}`, so convergence of Eq. `(3.4)` and entrywise
  convergence (both conditional and unconditional) of `𝒟²` hold if and only if `1 < α` and
  `1 < β` (`summable_jacobiDiffGenB1_sq_iff`, `summable_jacobiDiffGenB2_sq_iff`,
  `summable_jacobiDiffGenB1_mul_B2_iff`, `infMatrixMulConverges_jacobiDiffMatrix_iff`,
  `infMatrixMulSummable_jacobiDiffMatrix_iff`), and fail at `(α, β) = (1, 1)`
  (`not_summable_jacobiDiffGenB1_sq_one`, `not_infMatrixMulConverges_jacobiDiffMatrix_one`,
  `not_infMatrixMulSummable_jacobiDiffMatrix_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_07365

open Asymptotics Filter Matrix
open scoped Matrix Nat Topology

section RankTwoGenerator

/-- First left generator sequence `𝐚_m^{[1]}` of `jacobiDiffMatrix α β`. -/
@[nolint defsWithUnderscore]
def jacobiDiffGenA1 (α β : ℝ) (m : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m / (2 * Real.sqrt (m ! : ℝ))) *
    Real.sqrt ((2 * (m : ℝ) + α + β + 1) *
      Real.Gamma ((m : ℝ) + β + 1) * Real.Gamma ((m : ℝ) + α + β + 1) /
      Real.Gamma ((m : ℝ) + α + 1))

/-- First right generator sequence `𝐛_n^{[1]}` of `jacobiDiffMatrix α β`. -/
@[nolint defsWithUnderscore]
def jacobiDiffGenB1 (α β : ℝ) (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ n * Real.sqrt (n ! : ℝ) / 2) *
    Real.sqrt ((2 * (n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + α + 1) /
      (Real.Gamma ((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + α + β + 1)))

/-- Second left generator sequence `𝐚_m^{[2]}` of `jacobiDiffMatrix α β`. -/
@[nolint defsWithUnderscore]
def jacobiDiffGenA2 (α β : ℝ) (m : ℕ) : ℝ :=
  -(1 / (2 * Real.sqrt (m ! : ℝ))) *
    Real.sqrt ((2 * (m : ℝ) + α + β + 1) *
      Real.Gamma ((m : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + α + β + 1) /
      Real.Gamma ((m : ℝ) + β + 1))

/-- Second right generator sequence `𝐛_n^{[2]}` of `jacobiDiffMatrix α β`. -/
@[nolint defsWithUnderscore]
def jacobiDiffGenB2 (α β : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (n ! : ℝ) / 2) *
    Real.sqrt ((2 * (n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + β + 1) /
      (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + β + 1)))

/-- Rank-2 skew-symmetric semi-separable generator of `jacobiDiffMatrix α β`. -/
@[nolint defsWithUnderscore]
def jacobiDiffGen (α β : ℝ) : SemiSeparableGen ℕ ℝ 2 :=
  SemiSeparableGen.skewSymm
    ![jacobiDiffGenA1 α β, jacobiDiffGenA2 α β]
    ![jacobiDiffGenB1 α β, jacobiDiffGenB2 α β]

private lemma jacobiDiffGen_upper_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (hmn : m < n) :
    jacobiDiffGenA1 α β m * jacobiDiffGenB1 α β n +
      jacobiDiffGenA2 α β m * jacobiDiffGenB2 α β n =
      jacobiDiffMatrix α β m n := by
  rw [jacobiDiffMatrix_eq_of_lt hα hβ hmn]
  dsimp only [jacobiDiffGenA1, jacobiDiffGenB1, jacobiDiffGenA2, jacobiDiffGenB2]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFm : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  have hFn : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  have hSm : 0 < 2 * (m : ℝ) + α + β + 1 := by linarith
  have hSn : 0 < 2 * (n : ℝ) + α + β + 1 := by linarith
  have hGm : 0 < Real.Gamma ((m : ℝ) + α + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGn : 0 < Real.Gamma ((n : ℝ) + α + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hAm : 0 < Real.Gamma ((m : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hAn : 0 < Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hBm : 0 < Real.Gamma ((m : ℝ) + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hBn : 0 < Real.Gamma ((n : ℝ) + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - m) := by
    rw [← pow_add, show m + n = (n - m) + 2 * m by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  repeat rw [Real.sqrt_div (by positivity)]
  repeat rw [Real.sqrt_mul (by positivity)]
  repeat rw [Real.sqrt_div (by positivity)]
  calc ((-1 : ℝ) ^ m / (2 * Real.sqrt (m ! : ℝ))) *
        (Real.sqrt (2 * (m : ℝ) + α + β + 1) * Real.sqrt (Real.Gamma ((m : ℝ) + β + 1)) *
          Real.sqrt (Real.Gamma ((m : ℝ) + α + β + 1)) /
          Real.sqrt (Real.Gamma ((m : ℝ) + α + 1))) *
        ((-1 : ℝ) ^ n * Real.sqrt (n ! : ℝ) / 2 *
          (Real.sqrt (2 * (n : ℝ) + α + β + 1) * Real.sqrt (Real.Gamma ((n : ℝ) + α + 1)) /
            (Real.sqrt (Real.Gamma ((n : ℝ) + β + 1)) *
              Real.sqrt (Real.Gamma ((n : ℝ) + α + β + 1))))) +
      -(1 / (2 * Real.sqrt (m ! : ℝ))) *
        (Real.sqrt (2 * (m : ℝ) + α + β + 1) * Real.sqrt (Real.Gamma ((m : ℝ) + α + 1)) *
          Real.sqrt (Real.Gamma ((m : ℝ) + α + β + 1)) /
          Real.sqrt (Real.Gamma ((m : ℝ) + β + 1))) *
        (Real.sqrt (n ! : ℝ) / 2 *
          (Real.sqrt (2 * (n : ℝ) + α + β + 1) * Real.sqrt (Real.Gamma ((n : ℝ) + β + 1)) /
            (Real.sqrt (Real.Gamma ((n : ℝ) + α + 1)) *
              Real.sqrt (Real.Gamma ((n : ℝ) + α + β + 1)))))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n) * (1 / 4 : ℝ) *
          (Real.sqrt (n ! : ℝ) / Real.sqrt (m ! : ℝ) *
            (Real.sqrt (Real.Gamma ((m : ℝ) + α + β + 1)) /
              Real.sqrt (Real.Gamma ((n : ℝ) + α + β + 1))) *
            Real.sqrt (2 * (n : ℝ) + α + β + 1) * Real.sqrt (2 * (m : ℝ) + α + β + 1)) *
          (Real.sqrt (Real.Gamma ((n : ℝ) + α + 1)) * Real.sqrt (Real.Gamma ((m : ℝ) + β + 1)) /
            (Real.sqrt (Real.Gamma ((m : ℝ) + α + 1)) *
              Real.sqrt (Real.Gamma ((n : ℝ) + β + 1)))) -
        (1 / 4 : ℝ) *
          (Real.sqrt (n ! : ℝ) / Real.sqrt (m ! : ℝ) *
            (Real.sqrt (Real.Gamma ((m : ℝ) + α + β + 1)) /
              Real.sqrt (Real.Gamma ((n : ℝ) + α + β + 1))) *
            Real.sqrt (2 * (n : ℝ) + α + β + 1) * Real.sqrt (2 * (m : ℝ) + α + β + 1)) *
          (Real.sqrt (Real.Gamma ((m : ℝ) + α + 1)) * Real.sqrt (Real.Gamma ((n : ℝ) + β + 1)) /
            (Real.sqrt (Real.Gamma ((n : ℝ) + α + 1)) *
              Real.sqrt (Real.Gamma ((m : ℝ) + β + 1)))) := by ring
    _ = -(1 / 4 : ℝ) *
          (Real.sqrt (n ! : ℝ) / Real.sqrt (m ! : ℝ) *
            (Real.sqrt (Real.Gamma ((m : ℝ) + α + β + 1)) /
              Real.sqrt (Real.Gamma ((n : ℝ) + α + β + 1))) *
            Real.sqrt (2 * (n : ℝ) + α + β + 1) * Real.sqrt (2 * (m : ℝ) + α + β + 1)) *
          (Real.sqrt (Real.Gamma ((m : ℝ) + α + 1)) * Real.sqrt (Real.Gamma ((n : ℝ) + β + 1)) /
            (Real.sqrt (Real.Gamma ((n : ℝ) + α + 1)) *
              Real.sqrt (Real.Gamma ((m : ℝ) + β + 1))) -
          (-1 : ℝ) ^ (n - m) *
            (Real.sqrt (Real.Gamma ((n : ℝ) + α + 1)) * Real.sqrt (Real.Gamma ((m : ℝ) + β + 1)) /
              (Real.sqrt (Real.Gamma ((m : ℝ) + α + 1)) *
                Real.sqrt (Real.Gamma ((n : ℝ) + β + 1))))) := by
        rw [hpow]; ring

/-- For all `0 < α` and `0 < β`, the matrix assembled from the rank-2 skew-symmetric generator
`jacobiDiffGen α β` equals `jacobiDiffMatrix α β`. -/
theorem toMatrix_jacobiDiffGen {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (jacobiDiffGen α β).toMatrix = jacobiDiffMatrix α β := by
  ext m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, Fin.sum_univ_two]
    simpa [jacobiDiffGen] using jacobiDiffGen_upper_eq hα hβ hmn
  · rw [SemiSeparableGen.toMatrix_apply_diag, jacobiDiffMatrix_diag hα hβ m]
    simp [jacobiDiffGen]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, Fin.sum_univ_two]
    have hsym := jacobiDiffMatrix_symm hα hβ m n
    have hupper := jacobiDiffGen_upper_eq hα hβ hnm
    simp only [jacobiDiffGen, SemiSeparableGen.skewSymm_lowerRow,
      SemiSeparableGen.skewSymm_lowerCol, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith

/-- For all `0 < α` and `0 < β`, `jacobiDiffMatrix α β` is semi-separable of submatrix rank at
most `2`. -/
theorem isSemiSeparableRankLe_jacobiDiffMatrix {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsSemiSeparableRankLe 2 (jacobiDiffMatrix α β) := by
  rw [← toMatrix_jacobiDiffGen hα hβ]
  exact (jacobiDiffGen α β).isSemiSeparableRankLe_toMatrix

/-- For all `0 < α` and `0 < β`, `jacobiDiffMatrix α β` is semi-separable of exact submatrix rank
`2`: its `2 × 2` strictly upper submatrix on rows `{0, 1}` and columns `{2, 3}` has strictly
negative determinant. -/
theorem isSemiSeparableExactRank_jacobiDiffMatrix {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsSemiSeparableExactRank 2 (jacobiDiffMatrix α β) := by
  rw [isSemiSeparableExactRank_succ_iff]
  refine ⟨isSemiSeparableRankLe_jacobiDiffMatrix hα hβ, fun h1 ↦ ?_⟩
  let rows : Fin 2 → ℕ := ![0, 1]
  let cols : Fin 2 → ℕ := ![2, 3]
  have hsep : (∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i) :=
    Or.inl fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hdet := Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp
    (h1 2 2 rows cols hsep) (.refl (Fin 2)) (.refl (Fin 2))
  rw [Matrix.det_fin_two] at hdet
  change jacobiDiffMatrix α β 0 2 * jacobiDiffMatrix α β 1 3 -
    jacobiDiffMatrix α β 0 3 * jacobiDiffMatrix α β 1 2 = 0 at hdet
  have h02 : jacobiDiffMatrix α β 0 2 =
      jacobiDiffGenA1 α β 0 * jacobiDiffGenB1 α β 2 +
        jacobiDiffGenA2 α β 0 * jacobiDiffGenB2 α β 2 := by
    rw [← toMatrix_jacobiDiffGen hα hβ,
      SemiSeparableGen.toMatrix_apply_of_lt _ (by decide : 0 < 2), Fin.sum_univ_two]
    simp [jacobiDiffGen]
  have h13 : jacobiDiffMatrix α β 1 3 =
      jacobiDiffGenA1 α β 1 * jacobiDiffGenB1 α β 3 +
        jacobiDiffGenA2 α β 1 * jacobiDiffGenB2 α β 3 := by
    rw [← toMatrix_jacobiDiffGen hα hβ,
      SemiSeparableGen.toMatrix_apply_of_lt _ (by decide : 1 < 3), Fin.sum_univ_two]
    simp [jacobiDiffGen]
  have h03 : jacobiDiffMatrix α β 0 3 =
      jacobiDiffGenA1 α β 0 * jacobiDiffGenB1 α β 3 +
        jacobiDiffGenA2 α β 0 * jacobiDiffGenB2 α β 3 := by
    rw [← toMatrix_jacobiDiffGen hα hβ,
      SemiSeparableGen.toMatrix_apply_of_lt _ (by decide : 0 < 3), Fin.sum_univ_two]
    simp [jacobiDiffGen]
  have h12 : jacobiDiffMatrix α β 1 2 =
      jacobiDiffGenA1 α β 1 * jacobiDiffGenB1 α β 2 +
        jacobiDiffGenA2 α β 1 * jacobiDiffGenB2 α β 2 := by
    rw [← toMatrix_jacobiDiffGen hα hβ,
      SemiSeparableGen.toMatrix_apply_of_lt _ (by decide : 1 < 2), Fin.sum_univ_two]
    simp [jacobiDiffGen]
  rw [h02, h13, h03, h12] at hdet
  have hfac : (jacobiDiffGenA1 α β 0 * jacobiDiffGenA2 α β 1 -
      jacobiDiffGenA2 α β 0 * jacobiDiffGenA1 α β 1) *
      (jacobiDiffGenB1 α β 2 * jacobiDiffGenB2 α β 3 -
        jacobiDiffGenB2 α β 2 * jacobiDiffGenB1 α β 3) = 0 := by
    linear_combination hdet
  have ha1_pos : ∀ k : ℕ, 0 < Real.sqrt ((2 * (k : ℝ) + α + β + 1) *
      Real.Gamma ((k : ℝ) + β + 1) * Real.Gamma ((k : ℝ) + α + β + 1) /
      Real.Gamma ((k : ℝ) + α + 1)) := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (by linarith)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))
  have ha2_pos : ∀ k : ℕ, 0 < Real.sqrt ((2 * (k : ℝ) + α + β + 1) *
      Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma ((k : ℝ) + α + β + 1) /
      Real.Gamma ((k : ℝ) + β + 1)) := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (by linarith)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))
  have hb1_pos : ∀ k : ℕ, 0 < Real.sqrt ((2 * (k : ℝ) + α + β + 1) *
      Real.Gamma ((k : ℝ) + α + 1) /
      (Real.Gamma ((k : ℝ) + β + 1) * Real.Gamma ((k : ℝ) + α + β + 1))) := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith)
      (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))
  have hb2_pos : ∀ k : ℕ, 0 < Real.sqrt ((2 * (k : ℝ) + α + β + 1) *
      Real.Gamma ((k : ℝ) + β + 1) /
      (Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma ((k : ℝ) + α + β + 1))) := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith)
      (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))
  have hA10 : 0 < jacobiDiffGenA1 α β 0 := by
    dsimp only [jacobiDiffGenA1]; rw [pow_zero]; positivity [ha1_pos 0]
  have hA11 : jacobiDiffGenA1 α β 1 < 0 := by
    dsimp only [jacobiDiffGenA1]; rw [pow_one]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (ha1_pos 1)
  have hA20 : jacobiDiffGenA2 α β 0 < 0 := by
    dsimp only [jacobiDiffGenA2]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (ha2_pos 0)
  have hA21 : jacobiDiffGenA2 α β 1 < 0 := by
    dsimp only [jacobiDiffGenA2]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (ha2_pos 1)
  have hB12 : 0 < jacobiDiffGenB1 α β 2 := by
    dsimp only [jacobiDiffGenB1]
    rw [show (-1 : ℝ) ^ (2 : ℕ) = 1 by norm_num]
    positivity [hb1_pos 2]
  have hB13 : jacobiDiffGenB1 α β 3 < 0 := by
    dsimp only [jacobiDiffGenB1]
    rw [show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num]
    exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by norm_num [Nat.factorial]) (by norm_num))
      (hb1_pos 3)
  have hB22 : 0 < jacobiDiffGenB2 α β 2 := by
    dsimp only [jacobiDiffGenB2]; positivity [hb2_pos 2]
  have hB23 : 0 < jacobiDiffGenB2 α β 3 := by
    dsimp only [jacobiDiffGenB2]; positivity [hb2_pos 3]
  have hfac1 : jacobiDiffGenA1 α β 0 * jacobiDiffGenA2 α β 1 -
      jacobiDiffGenA2 α β 0 * jacobiDiffGenA1 α β 1 < 0 := by
    have t1 : jacobiDiffGenA1 α β 0 * jacobiDiffGenA2 α β 1 < 0 :=
      mul_neg_of_pos_of_neg hA10 hA21
    have t2 : 0 < jacobiDiffGenA2 α β 0 * jacobiDiffGenA1 α β 1 :=
      mul_pos_of_neg_of_neg hA20 hA11
    linarith
  have hfac2 : 0 < jacobiDiffGenB1 α β 2 * jacobiDiffGenB2 α β 3 -
      jacobiDiffGenB2 α β 2 * jacobiDiffGenB1 α β 3 := by
    have t1 : 0 < jacobiDiffGenB1 α β 2 * jacobiDiffGenB2 α β 3 := mul_pos hB12 hB23
    have t2 : jacobiDiffGenB2 α β 2 * jacobiDiffGenB1 α β 3 < 0 :=
      mul_neg_of_pos_of_neg hB22 hB13
    linarith
  exact (mul_neg_of_neg_of_pos hfac1 hfac2).ne hfac

/-- For all `0 < α` and `0 < β`, `jacobiDiffMatrix α β` is two-sided off-diagonal semiseparable
of rank `2` in the canonical `PaperLib` sense (`Matrix.IsOffDiagSemiseparable 2`). -/
theorem isOffDiagSemiseparable_jacobiDiffMatrix {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Matrix.IsOffDiagSemiseparable 2 (jacobiDiffMatrix α β) := by
  rw [← toMatrix_jacobiDiffGen hα hβ]
  exact (jacobiDiffGen α β).isOffDiagSemiseparable_toMatrix

/-- For all `0 < α` and `0 < β`, `jacobiDiffMatrix α β` is not off-diagonal semiseparable of rank
`1`. -/
theorem not_isOffDiagSemiseparable_one_jacobiDiffMatrix {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ Matrix.IsOffDiagSemiseparable 1 (jacobiDiffMatrix α β) := by
  intro h
  have h1 := isSemiSeparableRankLe_of_isOffDiagSemiseparable h
  have h2 := isSemiSeparableExactRank_jacobiDiffMatrix hα hβ
  rw [isSemiSeparableExactRank_succ_iff] at h2
  exact h2.2 h1

end RankTwoGenerator

section GeneratorSummabilityAndSquare

/-- Closed-form Gamma ratio for `(𝐛_n^{[1]})²` when `0 < α` and `0 < β`. -/
theorem jacobiDiffGenB1_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (jacobiDiffGenB1 α β n) ^ 2 =
      (1 / 4 : ℝ) * (((n ! : ℝ) * (2 * (n : ℝ) + α + β + 1) *
        Real.Gamma ((n : ℝ) + α + 1)) /
        (Real.Gamma ((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + α + β + 1))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFn : (0 : ℝ) ≤ (n ! : ℝ) := Nat.cast_nonneg _
  have hnum : 0 ≤ (2 * (n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + α + 1) /
      (Real.Gamma ((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + α + β + 1)) :=
    div_nonneg (mul_nonneg (by linarith) (Real.Gamma_pos_of_pos (by linarith)).le)
      (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le)
  dsimp only [jacobiDiffGenB1]
  rw [mul_pow, div_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow,
    Real.sq_sqrt hFn, Real.sq_sqrt hnum]
  ring

/-- Closed-form Gamma ratio for `(𝐛_n^{[2]})²` when `0 < α` and `0 < β`. -/
theorem jacobiDiffGenB2_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (jacobiDiffGenB2 α β n) ^ 2 =
      (1 / 4 : ℝ) * (((n ! : ℝ) * (2 * (n : ℝ) + α + β + 1) *
        Real.Gamma ((n : ℝ) + β + 1)) /
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + β + 1))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFn : (0 : ℝ) ≤ (n ! : ℝ) := Nat.cast_nonneg _
  have hnum : 0 ≤ (2 * (n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + β + 1) /
      (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + β + 1)) :=
    div_nonneg (mul_nonneg (by linarith) (Real.Gamma_pos_of_pos (by linarith)).le)
      (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le)
  dsimp only [jacobiDiffGenB2]
  rw [mul_pow, div_pow, Real.sq_sqrt hFn, Real.sq_sqrt hnum]
  ring

/-- Closed-form Gamma ratio for `𝐛_n^{[1]} * 𝐛_n^{[2]}` when `0 < α` and `0 < β`. -/
theorem jacobiDiffGenB1_mul_B2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    jacobiDiffGenB1 α β n * jacobiDiffGenB2 α β n =
      (-1 : ℝ) ^ n * (1 / 4 : ℝ) *
        (((n ! : ℝ) * (2 * (n : ℝ) + α + β + 1)) / Real.Gamma ((n : ℝ) + α + β + 1)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFn : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hS : 0 < 2 * (n : ℝ) + α + β + 1 := by linarith
  have hA : 0 < Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hB : 0 < Real.Gamma ((n : ℝ) + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hAB : 0 < Real.Gamma ((n : ℝ) + α + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  dsimp only [jacobiDiffGenB1, jacobiDiffGenB2]
  repeat rw [Real.sqrt_div (by positivity)]
  repeat rw [Real.sqrt_mul (by positivity)]
  set fn := Real.sqrt (n ! : ℝ)
  set sn := Real.sqrt (2 * (n : ℝ) + α + β + 1)
  set an := Real.sqrt (Real.Gamma ((n : ℝ) + α + 1))
  set bn := Real.sqrt (Real.Gamma ((n : ℝ) + β + 1))
  set abn := Real.sqrt (Real.Gamma ((n : ℝ) + α + β + 1))
  have hfn_sq : fn * fn = (n ! : ℝ) := Real.mul_self_sqrt hFn.le
  have hsn_sq : sn * sn = 2 * (n : ℝ) + α + β + 1 := Real.mul_self_sqrt hS.le
  have habn_sq : abn * abn = Real.Gamma ((n : ℝ) + α + β + 1) := Real.mul_self_sqrt hAB.le
  have han_ne : an ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hbn_ne : bn ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  have habn_ne : abn ≠ 0 := (Real.sqrt_pos.mpr hAB).ne'
  calc ((-1 : ℝ) ^ n * fn / 2) * (sn * an / (bn * abn)) *
        ((fn / 2) * (sn * bn / (an * abn)))
      = (-1 : ℝ) ^ n * (1 / 4 : ℝ) *
          ((fn * fn) * (sn * sn) * (an * bn) / ((an * bn) * (abn * abn))) := by ring
    _ = (-1 : ℝ) ^ n * (1 / 4 : ℝ) *
          (((n ! : ℝ) * (2 * (n : ℝ) + α + β + 1)) / Real.Gamma ((n : ℝ) + α + β + 1)) := by
        rw [hfn_sq, hsn_sq, habn_sq]
        field_simp [han_ne, hbn_ne, habn_ne]

private lemma gamma_natCast_add_isEquivalent (s : ℝ) :
    (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + s + 1)) ~[atTop] fun n : ℕ ↦ (n : ℝ) ^ s * (n ! : ℝ) := by
  have h := Real.isEquivalent_Gamma_natCast_add_one_add s
  refine h.congr_left ?_
  filter_upwards with n
  ring_nf

private lemma two_mul_natCast_add_isEquivalent (c : ℝ) :
    (fun n : ℕ ↦ 2 * (n : ℝ) + c) ~[atTop] fun n : ℕ ↦ 2 * (n : ℝ) := by
  apply isEquivalent_of_tendsto_one
  have hlim : Tendsto (fun n : ℕ ↦ 1 + (c / 2) * (1 / (n : ℝ))) atTop
      (𝓝 (1 + (c / 2) * 0)) :=
    tendsto_const_nhds.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c / 2))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Pi.div_apply]
  field_simp [hn']

/-- Stirling asymptotic equivalence `(𝐛_n^{[1]})² ~ (1 / 2) n^{1 - 2β}` as `n → ∞`. -/
theorem jacobiDiffGenB1_sq_isEquivalent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (fun n : ℕ ↦ (jacobiDiffGenB1 α β n) ^ 2) ~[atTop]
      fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * β) := by
  have hnum : (fun n : ℕ ↦ (n ! : ℝ) * (2 * (n : ℝ) + α + β + 1) *
      Real.Gamma ((n : ℝ) + α + 1)) ~[atTop]
      fun n : ℕ ↦ (n ! : ℝ) * (2 * (n : ℝ)) * ((n : ℝ) ^ α * (n ! : ℝ)) := by
    have h1 : (fun n : ℕ ↦ (n ! : ℝ)) ~[atTop] fun n : ℕ ↦ (n ! : ℝ) := IsEquivalent.refl
    have h2 := h1.mul (two_mul_natCast_add_isEquivalent (α + β + 1))
    refine (h2.mul (gamma_natCast_add_isEquivalent α)).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply]
    ring
  have hden : (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + α + β + 1)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ β * (n ! : ℝ)) * ((n : ℝ) ^ (α + β) * (n ! : ℝ)) := by
    refine ((gamma_natCast_add_isEquivalent β).mul
      (gamma_natCast_add_isEquivalent (α + β))).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply]
    ring_nf
  have hc : (fun _ : ℕ ↦ (1 / 4 : ℝ)) ~[atTop] fun _ : ℕ ↦ (1 / 4 : ℝ) := IsEquivalent.refl
  have hmain : (fun n : ℕ ↦ (jacobiDiffGenB1 α β n) ^ 2) ~[atTop]
      fun n : ℕ ↦ (1 / 4 : ℝ) *
        (((n ! : ℝ) * (2 * (n : ℝ)) * ((n : ℝ) ^ α * (n ! : ℝ))) /
          (((n : ℝ) ^ β * (n ! : ℝ)) * ((n : ℝ) ^ (α + β) * (n ! : ℝ)))) := by
    refine (hc.mul (hnum.div hden)).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply, Pi.div_apply]
    exact (jacobiDiffGenB1_sq hα hβ n).symm
  refine hmain.congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hb : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hnpos β).ne'
  have hab : (n : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos hnpos (α + β)).ne'
  have hpow : (n : ℝ) * (n : ℝ) ^ α / ((n : ℝ) ^ β * (n : ℝ) ^ (α + β)) =
      (n : ℝ) ^ (1 - 2 * β) := by
    rw [show (n : ℝ) * (n : ℝ) ^ α = (n : ℝ) ^ (1 + α) by
        rw [Real.rpow_add hnpos, Real.rpow_one],
      ← Real.rpow_add hnpos, ← Real.rpow_sub hnpos]
    congr 1
    ring
  calc (1 / 4 : ℝ) *
        (((n ! : ℝ) * (2 * (n : ℝ)) * ((n : ℝ) ^ α * (n ! : ℝ))) /
          (((n : ℝ) ^ β * (n ! : ℝ)) * ((n : ℝ) ^ (α + β) * (n ! : ℝ))))
      = (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ α / ((n : ℝ) ^ β * (n : ℝ) ^ (α + β))) := by
          field_simp [hfn, hb, hab]; norm_num
    _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * β) := by rw [hpow]

/-- Stirling asymptotic equivalence `(𝐛_n^{[2]})² ~ (1 / 2) n^{1 - 2α}` as `n → ∞`. -/
theorem jacobiDiffGenB2_sq_isEquivalent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (fun n : ℕ ↦ (jacobiDiffGenB2 α β n) ^ 2) ~[atTop]
      fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α) := by
  have hnum : (fun n : ℕ ↦ (n ! : ℝ) * (2 * (n : ℝ) + α + β + 1) *
      Real.Gamma ((n : ℝ) + β + 1)) ~[atTop]
      fun n : ℕ ↦ (n ! : ℝ) * (2 * (n : ℝ)) * ((n : ℝ) ^ β * (n ! : ℝ)) := by
    have h1 : (fun n : ℕ ↦ (n ! : ℝ)) ~[atTop] fun n : ℕ ↦ (n ! : ℝ) := IsEquivalent.refl
    have h2 := h1.mul (two_mul_natCast_add_isEquivalent (α + β + 1))
    refine (h2.mul (gamma_natCast_add_isEquivalent β)).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply]
    ring
  have hden : (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + β + 1)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ α * (n ! : ℝ)) * ((n : ℝ) ^ (α + β) * (n ! : ℝ)) := by
    refine ((gamma_natCast_add_isEquivalent α).mul
      (gamma_natCast_add_isEquivalent (α + β))).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply]
    ring_nf
  have hc : (fun _ : ℕ ↦ (1 / 4 : ℝ)) ~[atTop] fun _ : ℕ ↦ (1 / 4 : ℝ) := IsEquivalent.refl
  have hmain : (fun n : ℕ ↦ (jacobiDiffGenB2 α β n) ^ 2) ~[atTop]
      fun n : ℕ ↦ (1 / 4 : ℝ) *
        (((n ! : ℝ) * (2 * (n : ℝ)) * ((n : ℝ) ^ β * (n ! : ℝ))) /
          (((n : ℝ) ^ α * (n ! : ℝ)) * ((n : ℝ) ^ (α + β) * (n ! : ℝ)))) := by
    refine (hc.mul (hnum.div hden)).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply, Pi.div_apply]
    exact (jacobiDiffGenB2_sq hα hβ n).symm
  refine hmain.congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have ha : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hnpos α).ne'
  have hab : (n : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos hnpos (α + β)).ne'
  have hpow : (n : ℝ) * (n : ℝ) ^ β / ((n : ℝ) ^ α * (n : ℝ) ^ (α + β)) =
      (n : ℝ) ^ (1 - 2 * α) := by
    rw [show (n : ℝ) * (n : ℝ) ^ β = (n : ℝ) ^ (1 + β) by
        rw [Real.rpow_add hnpos, Real.rpow_one],
      ← Real.rpow_add hnpos, ← Real.rpow_sub hnpos]
    congr 1
    ring
  calc (1 / 4 : ℝ) *
        (((n ! : ℝ) * (2 * (n : ℝ)) * ((n : ℝ) ^ β * (n ! : ℝ))) /
          (((n : ℝ) ^ α * (n ! : ℝ)) * ((n : ℝ) ^ (α + β) * (n ! : ℝ))))
      = (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ β / ((n : ℝ) ^ α * (n : ℝ) ^ (α + β))) := by
          field_simp [hfn, ha, hab]; norm_num
    _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α) := by rw [hpow]

/-- Stirling asymptotic equivalence `|𝐛_n^{[1]} * 𝐛_n^{[2]}| ~ (1 / 2) n^{1 - (α + β)}` as
`n → ∞`. -/
theorem abs_jacobiDiffGenB1_mul_B2_isEquivalent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (fun n : ℕ ↦ |jacobiDiffGenB1 α β n * jacobiDiffGenB2 α β n|) ~[atTop]
      fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (α + β)) := by
  have h1 : (fun n : ℕ ↦ (n ! : ℝ)) ~[atTop] fun n : ℕ ↦ (n ! : ℝ) := IsEquivalent.refl
  have hnum : (fun n : ℕ ↦ (n ! : ℝ) * (2 * (n : ℝ) + α + β + 1)) ~[atTop]
      fun n : ℕ ↦ (n ! : ℝ) * (2 * (n : ℝ)) := by
    refine (h1.mul (two_mul_natCast_add_isEquivalent (α + β + 1))).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply]
    ring
  have hc : (fun _ : ℕ ↦ (1 / 4 : ℝ)) ~[atTop] fun _ : ℕ ↦ (1 / 4 : ℝ) := IsEquivalent.refl
  have hmain : (fun n : ℕ ↦ |jacobiDiffGenB1 α β n * jacobiDiffGenB2 α β n|) ~[atTop]
      fun n : ℕ ↦ (1 / 4 : ℝ) *
        (((n ! : ℝ) * (2 * (n : ℝ))) / ((n : ℝ) ^ (α + β) * (n ! : ℝ))) := by
    refine (hc.mul (hnum.div (gamma_natCast_add_isEquivalent (α + β)))).congr_left ?_
    filter_upwards with n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnonneg : 0 ≤ (1 / 4 : ℝ) *
        (((n ! : ℝ) * (2 * (n : ℝ) + α + β + 1)) / Real.Gamma ((n : ℝ) + α + β + 1)) :=
      mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)).le)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [jacobiDiffGenB1_mul_B2 hα hβ n, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg hnonneg]
    ring_nf
  refine hmain.congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hab : (n : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos hnpos (α + β)).ne'
  have hpow : (n : ℝ) / (n : ℝ) ^ (α + β) = (n : ℝ) ^ (1 - (α + β)) := by
    have h1n : (n : ℝ) ^ (1 : ℝ) = (n : ℝ) := Real.rpow_one (n : ℝ)
    calc (n : ℝ) / (n : ℝ) ^ (α + β)
        = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (α + β) := by rw [h1n]
      _ = (n : ℝ) ^ (1 - (α + β)) := (Real.rpow_sub hnpos 1 (α + β)).symm
  calc (1 / 4 : ℝ) * (((n ! : ℝ) * (2 * (n : ℝ))) / ((n : ℝ) ^ (α + β) * (n ! : ℝ)))
      = (1 / 2 : ℝ) * ((n : ℝ) / (n : ℝ) ^ (α + β)) := by field_simp [hfn, hab]; norm_num
    _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (α + β)) := by rw [hpow]

private lemma summable_half_mul_nat_rpow_iff (p : ℝ) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ p) ↔ p < -1 := by
  rw [← Real.summable_nat_rpow]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left (1 / 2 : ℝ)⟩
  have h2 := h.mul_left (2 : ℝ)
  simpa [mul_assoc] using h2

/-- For `0 < α` and `0 < β`, `∑' n, (𝐛_n^{[1]})²` converges if and only if `1 < β`. -/
theorem summable_jacobiDiffGenB1_sq_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Summable (fun n : ℕ ↦ (jacobiDiffGenB1 α β n) ^ 2) ↔ 1 < β := by
  rw [(jacobiDiffGenB1_sq_isEquivalent hα hβ).summable_iff_nat,
    summable_half_mul_nat_rpow_iff]
  constructor <;> intro h <;> linarith

/-- For `0 < α` and `0 < β`, `∑' n, (𝐛_n^{[2]})²` converges if and only if `1 < α`. -/
theorem summable_jacobiDiffGenB2_sq_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Summable (fun n : ℕ ↦ (jacobiDiffGenB2 α β n) ^ 2) ↔ 1 < α := by
  rw [(jacobiDiffGenB2_sq_isEquivalent hα hβ).summable_iff_nat,
    summable_half_mul_nat_rpow_iff]
  constructor <;> intro h <;> linarith

/-- For `0 < α` and `0 < β`, `∑' n, 𝐛_n^{[1]} * 𝐛_n^{[2]}` converges unconditionally in `ℝ` if and
only if `2 < α + β`. -/
theorem summable_jacobiDiffGenB1_mul_B2_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Summable (fun n : ℕ ↦ jacobiDiffGenB1 α β n * jacobiDiffGenB2 α β n) ↔ 2 < α + β := by
  rw [← summable_abs_iff, (abs_jacobiDiffGenB1_mul_B2_isEquivalent hα hβ).summable_iff_nat,
    summable_half_mul_nat_rpow_iff]
  constructor <;> intro h <;> linarith

/-- For `0 < α` and `0 < β`, partial sums of `(𝐛_n^{[1]})²` converge conditionally if and only
if `1 < β`. -/
theorem partialSumConverges_jacobiDiffGenB1_sq_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    PartialSumConverges (fun n : ℕ ↦ (jacobiDiffGenB1 α β n) ^ 2) ↔ 1 < β := by
  rw [partialSumConverges_iff_summable_of_nonneg (fun n ↦ sq_nonneg _),
    summable_jacobiDiffGenB1_sq_iff hα hβ]

/-- For `0 < α` and `0 < β`, partial sums of `(𝐛_n^{[2]})²` converge conditionally if and only
if `1 < α`. -/
theorem partialSumConverges_jacobiDiffGenB2_sq_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    PartialSumConverges (fun n : ℕ ↦ (jacobiDiffGenB2 α β n) ^ 2) ↔ 1 < α := by
  rw [partialSumConverges_iff_summable_of_nonneg (fun n ↦ sq_nonneg _),
    summable_jacobiDiffGenB2_sq_iff hα hβ]

/-- At the Legendre parameters `(α, β) = (1, 1)`, the series `∑' n, (𝐛_n^{[1]})²` diverges. -/
theorem not_summable_jacobiDiffGenB1_sq_one :
    ¬ Summable (fun n : ℕ ↦ (jacobiDiffGenB1 1 1 n) ^ 2) := by
  rw [summable_jacobiDiffGenB1_sq_iff (by norm_num) (by norm_num)]
  norm_num

private lemma jacobiDiffGen_pair_summable {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (k ℓ : Fin 2) :
    Summable fun n : ℕ ↦ (jacobiDiffGen α β).upperCol k n * (jacobiDiffGen α β).lowerRow ℓ n := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hαβ : 2 < α + β := by linarith
  have h11 : Summable fun n : ℕ ↦ (jacobiDiffGenB1 α β n) ^ 2 :=
    (summable_jacobiDiffGenB1_sq_iff hα0 hβ0).mpr hβ
  have h22 : Summable fun n : ℕ ↦ (jacobiDiffGenB2 α β n) ^ 2 :=
    (summable_jacobiDiffGenB2_sq_iff hα0 hβ0).mpr hα
  have h12 : Summable fun n : ℕ ↦ jacobiDiffGenB1 α β n * jacobiDiffGenB2 α β n :=
    (summable_jacobiDiffGenB1_mul_B2_iff hα0 hβ0).mpr hαβ
  fin_cases k <;> fin_cases ℓ
  · simpa [jacobiDiffGen, sq] using h11
  · simpa [jacobiDiffGen] using h12
  · simpa [jacobiDiffGen, mul_comm] using h12
  · simpa [jacobiDiffGen, sq] using h22

private lemma jacobiDiffGen_pair_converges {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (k ℓ : Fin 2) :
    PartialSumConverges fun n : ℕ ↦
      (jacobiDiffGen α β).upperCol k n * (jacobiDiffGen α β).lowerRow ℓ n :=
  partialSumConverges_of_summable (jacobiDiffGen_pair_summable hα hβ k ℓ)

/-- Entrywise conditional partial-sum convergence of the infinite-dimensional matrix square `𝒟²`
of `jacobiDiffMatrix α β` whenever `1 < α` and `1 < β`. -/
theorem infMatrixMulConverges_jacobiDiffMatrix {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    InfMatrixMulConverges (jacobiDiffMatrix α β) (jacobiDiffMatrix α β) := by
  rw [← toMatrix_jacobiDiffGen (by linarith) (by linarith)]
  exact (jacobiDiffGen α β).infMatrixMulConverges_of_semiSeparableGen
    (jacobiDiffGen_pair_converges hα hβ)

/-- Entrywise summability of the infinite-dimensional matrix square `𝒟²` of `jacobiDiffMatrix α β`
whenever `1 < α` and `1 < β`. -/
theorem infMatrixMulSummable_jacobiDiffMatrix {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    InfMatrixMulSummable (jacobiDiffMatrix α β) (jacobiDiffMatrix α β) := by
  rw [← toMatrix_jacobiDiffGen (by linarith) (by linarith)]
  exact (jacobiDiffGen α β).infMatrixMulSummable_of_semiSeparableGen
    (jacobiDiffGen_pair_summable hα hβ)

private lemma rpow_lt_neg_one_of_isEquivalent_odd_summable {f : ℕ → ℝ} {p : ℝ}
    (hf : f ~[atTop] fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ p)
    (hsum : Summable fun j : ℕ ↦ f (2 * j + 1)) :
    p < -1 := by
  have ht : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ by omega) fun b ↦ ⟨b, by omega⟩
  have hf_odd : (fun j : ℕ ↦ f (2 * j + 1)) ~[atTop]
      fun j : ℕ ↦ (1 / 2 : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ^ p :=
    hf.comp_tendsto ht
  have hratio : (fun j : ℕ ↦ ((2 * j + 1 : ℕ) : ℝ) ^ p) ~[atTop]
      fun j : ℕ ↦ (2 : ℝ) ^ p * (j : ℝ) ^ p := by
    apply isEquivalent_of_tendsto_one
    have h0 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / (j : ℝ))) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    rw [mul_zero] at h0
    have hbase : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / (2 * (j : ℝ))) atTop (𝓝 1) := by
      simpa [one_div, mul_comm, mul_left_comm] using tendsto_const_nhds.add h0
    have hrpow : Tendsto (fun j : ℕ ↦ ((1 : ℝ) + 1 / (2 * (j : ℝ))) ^ p) atTop
        (𝓝 ((1 : ℝ) ^ p)) :=
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hbase
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hjne : (j : ℝ) ≠ 0 := hjpos.ne'
    have h2j : (0 : ℝ) < 2 * (j : ℝ) := by positivity
    have h1j : (0 : ℝ) < 1 + 1 / (2 * (j : ℝ)) := by positivity
    have hcast : ((2 * j + 1 : ℕ) : ℝ) = (2 * (j : ℝ)) * (1 + 1 / (2 * (j : ℝ))) := by
      push_cast
      field_simp [hjne]
    simp only [Pi.div_apply]
    rw [hcast, Real.mul_rpow h2j.le h1j.le, Real.mul_rpow zero_le_two hjpos.le]
    have h2ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
    have hjrne : (j : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hjpos p).ne'
    field_simp [h2ne, hjrne]
  have hc : (fun _ : ℕ ↦ (1 / 2 : ℝ)) ~[atTop] fun _ : ℕ ↦ (1 / 2 : ℝ) := IsEquivalent.refl
  have heq : (fun j : ℕ ↦ f (2 * j + 1)) ~[atTop]
      fun j : ℕ ↦ ((1 / 2 : ℝ) * (2 : ℝ) ^ p) * (j : ℝ) ^ p :=
    (hf_odd.trans (hc.mul hratio)).congr_right
      (Filter.Eventually.of_forall fun j ↦ by simp only [Pi.mul_apply]; ring)
  have hsum' : Summable fun j : ℕ ↦ ((1 / 2 : ℝ) * (2 : ℝ) ^ p) * (j : ℝ) ^ p :=
    (heq.summable_iff_nat).mp hsum
  have hcpos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ p := by positivity
  have hsum'' : Summable fun j : ℕ ↦ (j : ℝ) ^ p :=
    (hsum'.mul_left (((1 / 2 : ℝ) * (2 : ℝ) ^ p)⁻¹)).congr fun j ↦ by
      field_simp [hcpos.ne']
  exact Real.summable_nat_rpow.mp hsum''

private lemma jacobiDiffGenA1_zero_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < jacobiDiffGenA1 α β 0 := by
  dsimp only [jacobiDiffGenA1]
  rw [pow_zero]
  have hs : 0 < Real.sqrt ((2 * ((0 : ℕ) : ℝ) + α + β + 1) *
      Real.Gamma (((0 : ℕ) : ℝ) + β + 1) * Real.Gamma (((0 : ℕ) : ℝ) + α + β + 1) /
      Real.Gamma (((0 : ℕ) : ℝ) + α + 1)) := by
    simp only [Nat.cast_zero, mul_zero, zero_add]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (by linarith)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))
  positivity

private lemma jacobiDiffGenA2_zero_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    jacobiDiffGenA2 α β 0 < 0 := by
  dsimp only [jacobiDiffGenA2]
  have hs : 0 < Real.sqrt ((2 * ((0 : ℕ) : ℝ) + α + β + 1) *
      Real.Gamma (((0 : ℕ) : ℝ) + α + 1) * Real.Gamma (((0 : ℕ) : ℝ) + α + β + 1) /
      Real.Gamma (((0 : ℕ) : ℝ) + β + 1)) := by
    simp only [Nat.cast_zero, mul_zero, zero_add]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (by linarith)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hs

private lemma jacobiDiffGenB1_odd_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (j : ℕ) :
    jacobiDiffGenB1 α β (2 * j + 1) < 0 := by
  dsimp only [jacobiDiffGenB1]
  have hn : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfac : 0 < Real.sqrt (((2 * j + 1)! : ℝ)) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (2 * j + 1).factorial_pos)
  have hs : 0 < Real.sqrt ((2 * ((2 * j + 1 : ℕ) : ℝ) + α + β + 1) *
      Real.Gamma (((2 * j + 1 : ℕ) : ℝ) + α + 1) /
      (Real.Gamma (((2 * j + 1 : ℕ) : ℝ) + β + 1) *
        Real.Gamma (((2 * j + 1 : ℕ) : ℝ) + α + β + 1))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))
  rw [(Odd.neg_one_pow ⟨j, rfl⟩ : (-1 : ℝ) ^ (2 * j + 1) = -1)]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hfac) two_pos) hs

private lemma jacobiDiffGenB2_odd_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (j : ℕ) :
    0 < jacobiDiffGenB2 α β (2 * j + 1) := by
  dsimp only [jacobiDiffGenB2]
  have hn : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs : 0 < Real.sqrt ((2 * ((2 * j + 1 : ℕ) : ℝ) + α + β + 1) *
      Real.Gamma (((2 * j + 1 : ℕ) : ℝ) + β + 1) /
      (Real.Gamma (((2 * j + 1 : ℕ) : ℝ) + α + 1) *
        Real.Gamma (((2 * j + 1 : ℕ) : ℝ) + α + β + 1))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))
  positivity

private lemma gt_one_of_summable_zero_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h00 : Summable fun k : ℕ ↦ jacobiDiffMatrix α β 0 k * jacobiDiffMatrix α β k 0) :
    1 < α ∧ 1 < β := by
  have hsq : Summable fun k : ℕ ↦ (jacobiDiffMatrix α β 0 k) ^ 2 := by
    have hcongr : (fun k : ℕ ↦ -(jacobiDiffMatrix α β 0 k * jacobiDiffMatrix α β k 0)) =
        fun k : ℕ ↦ (jacobiDiffMatrix α β 0 k) ^ 2 := by
      ext k
      have hsym := jacobiDiffMatrix_symm hα hβ k 0
      have hk0 : jacobiDiffMatrix α β k 0 = -jacobiDiffMatrix α β 0 k := by linarith
      rw [hk0]
      ring
    rw [← hcongr]
    exact h00.neg
  have hodd : Summable fun j : ℕ ↦ (jacobiDiffMatrix α β 0 (2 * j + 1)) ^ 2 :=
    hsq.comp_injective fun _ _ hab ↦ by omega
  have h0_odd : ∀ j : ℕ, jacobiDiffMatrix α β 0 (2 * j + 1) =
      jacobiDiffGenA1 α β 0 * jacobiDiffGenB1 α β (2 * j + 1) +
        jacobiDiffGenA2 α β 0 * jacobiDiffGenB2 α β (2 * j + 1) := fun j ↦ by
    rw [← toMatrix_jacobiDiffGen hα hβ,
      SemiSeparableGen.toMatrix_apply_of_lt _ (by omega : 0 < 2 * j + 1), Fin.sum_univ_two]
    simp [jacobiDiffGen]
  have ha1_pos := jacobiDiffGenA1_zero_pos hα hβ
  have ha2_neg := jacobiDiffGenA2_zero_neg hα hβ
  have ht1_neg : ∀ j : ℕ, jacobiDiffGenA1 α β 0 * jacobiDiffGenB1 α β (2 * j + 1) < 0 :=
    fun j ↦ mul_neg_of_pos_of_neg ha1_pos (jacobiDiffGenB1_odd_neg hα hβ j)
  have ht2_neg : ∀ j : ℕ, jacobiDiffGenA2 α β 0 * jacobiDiffGenB2 α β (2 * j + 1) < 0 :=
    fun j ↦ mul_neg_of_neg_of_pos ha2_neg (jacobiDiffGenB2_odd_pos hα hβ j)
  have hb1_odd : Summable fun j : ℕ ↦ (jacobiDiffGenB1 α β (2 * j + 1)) ^ 2 := by
    have hscaled : Summable fun j : ℕ ↦
        (jacobiDiffGenA1 α β 0) ^ 2 * (jacobiDiffGenB1 α β (2 * j + 1)) ^ 2 :=
      Summable.of_nonneg_of_le (fun j ↦ by positivity)
        (fun j ↦ by
          have h1 := ht1_neg j
          have h2 := ht2_neg j
          rw [h0_odd j]
          nlinarith)
        hodd
    exact (hscaled.mul_left (((jacobiDiffGenA1 α β 0) ^ 2)⁻¹)).congr fun j ↦ by
      field_simp [ha1_pos.ne']
  have hb2_odd : Summable fun j : ℕ ↦ (jacobiDiffGenB2 α β (2 * j + 1)) ^ 2 := by
    have hscaled : Summable fun j : ℕ ↦
        (jacobiDiffGenA2 α β 0) ^ 2 * (jacobiDiffGenB2 α β (2 * j + 1)) ^ 2 :=
      Summable.of_nonneg_of_le (fun j ↦ by positivity)
        (fun j ↦ by
          have h1 := ht1_neg j
          have h2 := ht2_neg j
          rw [h0_odd j]
          nlinarith)
        hodd
    exact (hscaled.mul_left (((jacobiDiffGenA2 α β 0) ^ 2)⁻¹)).congr fun j ↦ by
      field_simp [ha2_neg.ne]
  have hβ_lt := rpow_lt_neg_one_of_isEquivalent_odd_summable
    (jacobiDiffGenB1_sq_isEquivalent hα hβ) hb1_odd
  have hα_lt := rpow_lt_neg_one_of_isEquivalent_odd_summable
    (jacobiDiffGenB2_sq_isEquivalent hα hβ) hb2_odd
  exact ⟨by linarith, by linarith⟩

/-- Sharp necessary and sufficient threshold for entrywise conditional partial-sum convergence of
the infinite-dimensional matrix square `𝒟²` of `jacobiDiffMatrix α β` (`0 < α`, `0 < β`):
`InfMatrixMulConverges 𝒟 𝒟` holds if and only if `1 < α ∧ 1 < β`. -/
theorem infMatrixMulConverges_jacobiDiffMatrix_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    InfMatrixMulConverges (jacobiDiffMatrix α β) (jacobiDiffMatrix α β) ↔ 1 < α ∧ 1 < β := by
  refine ⟨fun h ↦ ?_, fun ⟨hα1, hβ1⟩ ↦ infMatrixMulConverges_jacobiDiffMatrix hα1 hβ1⟩
  have h00_conv : PartialSumConverges fun k : ℕ ↦
      jacobiDiffMatrix α β 0 k * jacobiDiffMatrix α β k 0 :=
    (infMatrixMulConverges_iff.mp h) 0 0
  have h00_nonpos : ∀ k : ℕ, jacobiDiffMatrix α β 0 k * jacobiDiffMatrix α β k 0 ≤ 0 := fun k ↦ by
    have hsym := jacobiDiffMatrix_symm hα hβ k 0
    have hk0 : jacobiDiffMatrix α β k 0 = -jacobiDiffMatrix α β 0 k := by linarith
    rw [hk0]
    nlinarith [sq_nonneg (jacobiDiffMatrix α β 0 k)]
  exact gt_one_of_summable_zero_zero hα hβ
    ((partialSumConverges_iff_summable_of_nonpos h00_nonpos).mp h00_conv)

/-- Sharp necessary and sufficient threshold for entrywise summability of the infinite-dimensional
matrix square `𝒟²` of `jacobiDiffMatrix α β` (`0 < α`, `0 < β`): `InfMatrixMulSummable 𝒟 𝒟` holds
if and only if `1 < α ∧ 1 < β`. -/
theorem infMatrixMulSummable_jacobiDiffMatrix_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    InfMatrixMulSummable (jacobiDiffMatrix α β) (jacobiDiffMatrix α β) ↔ 1 < α ∧ 1 < β :=
  ⟨fun h ↦ gt_one_of_summable_zero_zero hα hβ ((infMatrixMulSummable_iff.mp h) 0 0),
    fun ⟨hα1, hβ1⟩ ↦ infMatrixMulSummable_jacobiDiffMatrix hα1 hβ1⟩

/-- At the Legendre parameters `(α, β) = (1, 1)`, the infinite-dimensional matrix square `𝒟²` does
not converge entrywise in the sense of partial sums. -/
theorem not_infMatrixMulConverges_jacobiDiffMatrix_one :
    ¬ InfMatrixMulConverges (jacobiDiffMatrix 1 1) (jacobiDiffMatrix 1 1) := by
  rw [infMatrixMulConverges_jacobiDiffMatrix_iff zero_lt_one zero_lt_one]
  norm_num

/-- At the Legendre parameters `(α, β) = (1, 1)`, the infinite-dimensional matrix square `𝒟²` is
not entrywise summable. -/
theorem not_infMatrixMulSummable_jacobiDiffMatrix_one :
    ¬ InfMatrixMulSummable (jacobiDiffMatrix 1 1) (jacobiDiffMatrix 1 1) := by
  rw [infMatrixMulSummable_jacobiDiffMatrix_iff zero_lt_one zero_lt_one]
  norm_num

/-- Explicit rank-4 semi-separable generator for the infinite-dimensional matrix square `𝒟²` of
`jacobiDiffMatrix α β`. -/
@[nolint defsWithUnderscore]
def jacobiDiffMatrixSqGen (α β : ℝ) : SemiSeparableGen ℕ ℝ 4 :=
  (jacobiDiffGen α β).mulNat (jacobiDiffGen α β)

/-- For all `1 < α` and `1 < β`, the matrix assembled from the rank-4 generator
`jacobiDiffMatrixSqGen α β` equals `infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β)`. -/
theorem toMatrix_jacobiDiffMatrixSqGen {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    (jacobiDiffMatrixSqGen α β).toMatrix =
      infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β) := by
  rw [← toMatrix_jacobiDiffGen (by linarith) (by linarith)]
  exact (jacobiDiffGen α β).toMatrix_mulNat (jacobiDiffGen_pair_converges hα hβ)

/-- For all `1 < α` and `1 < β`, the infinite-dimensional matrix square `𝒟²` is semi-separable of
submatrix rank at most `4`. -/
theorem isSemiSeparableRankLe_jacobiDiffMatrix_sq {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    IsSemiSeparableRankLe 4 (infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β)) := by
  rw [← toMatrix_jacobiDiffMatrixSqGen hα hβ]
  exact (jacobiDiffMatrixSqGen α β).isSemiSeparableRankLe_toMatrix

/-- For all `1 < α` and `1 < β`, the infinite-dimensional matrix square `𝒟²` is two-sided
off-diagonal semiseparable of rank `4` in the canonical `PaperLib` sense. -/
theorem isOffDiagSemiseparable_jacobiDiffMatrix_sq {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    Matrix.IsOffDiagSemiseparable 4
      (infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β)) := by
  rw [← toMatrix_jacobiDiffMatrixSqGen hα hβ]
  exact (jacobiDiffMatrixSqGen α β).isOffDiagSemiseparable_toMatrix

/-- Parseval inner-product representation `(𝒟²)_{m, n} = -⟪φ_m', φ_n'⟫_{L²(-1, 1)}` of the
infinite-dimensional matrix square `𝒟²` for all `1 < α` and `1 < β`. -/
theorem infMatrixMul_jacobiDiffMatrix_eq_neg_inner {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (m n : ℕ) :
    infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β) m n =
      -inner ℝ (jacobiWFunctionDerivLp hα hβ m) (jacobiWFunctionDerivLp hα hβ n) := by
  have hsum : Summable fun k : ℕ ↦ jacobiDiffMatrix α β m k * jacobiDiffMatrix α β k n := by
    have hcongr : (fun k : ℕ ↦ jacobiDiffMatrix α β m k * jacobiDiffMatrix α β k n) =
        fun k : ℕ ↦ -(jacobiDiffMatrix α β m k * jacobiDiffMatrix α β n k) := by
      ext k
      have hsym := jacobiDiffMatrix_symm (by linarith : 0 < α) (by linarith : 0 < β) k n
      have hkn : jacobiDiffMatrix α β k n = -jacobiDiffMatrix α β n k := by linarith
      rw [hkn, mul_neg]
    rw [hcongr]
    exact (summable_jacobiDiffMatrix_mul_row hα hβ m n).neg
  rw [infMatrixMul_apply_of_summable hsum, tsum_jacobiDiffMatrix_mul_eq_neg_inner hα hβ m n]

/-- For all `1 < α`, `1 < β`, and any finite index family `idx : ι → ℕ`, the negated finite
principal submatrix `-((𝒟²).submatrix idx idx)` is positive semidefinite (i.e., every finite
principal submatrix of `𝒟²` is negative semidefinite, being the negated Gram matrix of
`φ_{idx i}'` in `L²(-1, 1)`). -/
theorem posSemidef_neg_infMatrixMul_jacobiDiffMatrix_submatrix {α β : ℝ}
    (hα : 1 < α) (hβ : 1 < β) {ι : Type*} [Finite ι] (idx : ι → ℕ) :
    (-((infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β)).submatrix
      idx idx)).PosSemidef := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let M : Matrix ι ι ℝ :=
    -((infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β)).submatrix idx idx)
  let g : ι → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    fun i ↦ jacobiWFunctionDerivLp hα hβ (idx i)
  have hM : ∀ i j : ι, M i j = inner ℝ (g i) (g j) := fun i j ↦ by
    simp only [M, g, Matrix.neg_apply, submatrix_apply,
      infMatrixMul_jacobiDiffMatrix_eq_neg_inner hα hβ, neg_neg]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact (hM j i).trans ((real_inner_comm (g i) (g j)).trans (hM i j).symm)
  · have hquad : star x ⬝ᵥ M.mulVec x =
        inner ℝ (∑ i : ι, x i • g i) (∑ j : ι, x j • g j) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, hM, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (g i) (g j)]
      ring
    rw [hquad]
    exact real_inner_self_nonneg

/-- For all `1 < α`, `1 < β`, and `N : ℕ`, the negated `N × N` leading principal submatrix of
the infinite-dimensional matrix square `𝒟²` is positive semidefinite (i.e., every finite leading
principal submatrix of `𝒟²` is negative semidefinite, being the negated Gram matrix of
`φ_0', ..., φ_{N-1}'` in `L²(-1, 1)`). -/
theorem posSemidef_neg_infMatrixMul_jacobiDiffMatrix_trunc {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (N : ℕ) :
    (-((infMatrixMul (jacobiDiffMatrix α β) (jacobiDiffMatrix α β)).submatrix
      (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ))).PosSemidef :=
  posSemidef_neg_infMatrixMul_jacobiDiffMatrix_submatrix hα hβ Fin.val

/-- The `N × N` leading principal truncation `𝒟_N` of `jacobiDiffMatrix α β`. -/
@[nolint defsWithUnderscore]
def jacobiDiffMatrixTrunc (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (jacobiDiffMatrix α β).submatrix Fin.val Fin.val

/-- Every `N × N` leading principal truncation `𝒟_N` of `jacobiDiffMatrix α β` (`0 < α`, `0 < β`)
is skew-symmetric. -/
theorem jacobiDiffMatrixTrunc_transpose {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    (jacobiDiffMatrixTrunc α β N)ᵀ = -jacobiDiffMatrixTrunc α β N := by
  ext i j
  have h := jacobiDiffMatrix_symm hα hβ i.val j.val
  simp only [jacobiDiffMatrixTrunc, Matrix.transpose_apply, Matrix.neg_apply, submatrix_apply]
  linarith

/-- For all `0 < α`, `0 < β`, and `N : ℕ`, `-(𝒟_N ^ 2)` is positive semidefinite (so every finite
leading principal truncation `𝒟_N ^ 2` is negative semidefinite). -/
theorem posSemidef_neg_jacobiDiffMatrixTrunc_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    (-(jacobiDiffMatrixTrunc α β N ^ 2)).PosSemidef :=
  posSemidef_neg_sq_of_skewSymm (jacobiDiffMatrixTrunc_transpose hα hβ N)

/-- Every odd power `𝒟_N ^ (2 * n + 1)` of the finite truncation `𝒟_N` (`0 < α`, `0 < β`) is
skew-symmetric (Footnote 3). -/
theorem jacobiDiffMatrixTrunc_pow_odd_transpose {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N n : ℕ) :
    (jacobiDiffMatrixTrunc α β N ^ (2 * n + 1))ᵀ = -(jacobiDiffMatrixTrunc α β N ^ (2 * n + 1)) :=
  transpose_pow_odd_of_skewSymm (jacobiDiffMatrixTrunc_transpose hα hβ N) n

/-- For all `0 < α`, `0 < β`, and `N, n : ℕ`, `-(𝒟_N ^ (4 * n + 2))` is positive semidefinite
(so `𝒟_N ^ (4 * n + 2)` is negative semidefinite; Footnote 3). -/
theorem posSemidef_neg_jacobiDiffMatrixTrunc_pow_four_mul_add_two {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (N n : ℕ) :
    (-(jacobiDiffMatrixTrunc α β N ^ (4 * n + 2))).PosSemidef :=
  posSemidef_neg_pow_four_mul_add_two_of_skewSymm (jacobiDiffMatrixTrunc_transpose hα hβ N) n

/-- For all `0 < α`, `0 < β`, and `N, n : ℕ`, `𝒟_N ^ (4 * n)` is positive semidefinite
(Footnote 3). -/
theorem posSemidef_jacobiDiffMatrixTrunc_pow_four_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (N n : ℕ) :
    (jacobiDiffMatrixTrunc α β N ^ (4 * n)).PosSemidef :=
  posSemidef_pow_four_mul_of_skewSymm (jacobiDiffMatrixTrunc_transpose hα hβ N) n

end GeneratorSummabilityAndSquare

section UltrasphericalParityRankOne

/-- For ultraspherical parameters `α = β` (`0 < α`), every superdiagonal entry (`m < n`) with
opposite parity `Odd (m + n)` factors as the single rank-1 product
`(2 * jacobiDiffGenA2 α α m) * jacobiDiffGenB2 α α n`. -/
theorem jacobiDiffMatrix_self_eq_rank_one_of_lt_of_odd {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (hmn : m < n) (hodd : Odd (m + n)) :
    jacobiDiffMatrix α α m n = (2 * jacobiDiffGenA2 α α m) * jacobiDiffGenB2 α α n := by
  have hupper : jacobiDiffMatrix α α m n =
      jacobiDiffGenA1 α α m * jacobiDiffGenB1 α α n +
        jacobiDiffGenA2 α α m * jacobiDiffGenB2 α α n := by
    rw [← toMatrix_jacobiDiffGen hα hα, SemiSeparableGen.toMatrix_apply_of_lt _ hmn,
      Fin.sum_univ_two]
    simp [jacobiDiffGen]
  have ha : jacobiDiffGenA1 α α m = -((-1 : ℝ) ^ m) * jacobiDiffGenA2 α α m := by
    dsimp only [jacobiDiffGenA1, jacobiDiffGenA2]
    ring
  have hb : jacobiDiffGenB1 α α n = (-1 : ℝ) ^ n * jacobiDiffGenB2 α α n := by
    dsimp only [jacobiDiffGenB1, jacobiDiffGenB2]
    ring
  rw [hupper, ha, hb]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add, hodd.neg_one_pow]
  calc -((-1 : ℝ) ^ m) * jacobiDiffGenA2 α α m * ((-1 : ℝ) ^ n * jacobiDiffGenB2 α α n) +
        jacobiDiffGenA2 α α m * jacobiDiffGenB2 α α n
      = (1 - (-1 : ℝ) ^ m * (-1 : ℝ) ^ n) * jacobiDiffGenA2 α α m * jacobiDiffGenB2 α α n := by
          ring
    _ = (2 * jacobiDiffGenA2 α α m) * jacobiDiffGenB2 α α n := by
          rw [hpow]
          ring

/-- For ultraspherical parameters `α = β` (`0 < α`), every strictly upper or strictly lower
submatrix whose row and column indices have opposite parities (even rows and odd columns, or odd
rows and even columns) has rank at most `1` (Section 1.3, line 135). -/
theorem rank_submatrix_jacobiDiffMatrix_self_le_one_of_parity {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (rows : Fin m → ℕ) (cols : Fin n → ℕ)
    (hsep : (∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i))
    (hpar : (∀ i, Even (rows i)) ∧ (∀ j, Odd (cols j)) ∨
      (∀ i, Odd (rows i)) ∧ (∀ j, Even (cols j))) :
    ((jacobiDiffMatrix α α).submatrix rows cols).rank ≤ 1 := by
  have hodd : ∀ i j, Odd (rows i + cols j) := fun i j ↦ by
    rcases hpar with ⟨he, ho⟩ | ⟨ho, he⟩
    · exact (he i).add_odd (ho j)
    · exact (ho i).add_even (he j)
  rw [Matrix.rank_le_iff_exists_eq_mul]
  rcases hsep with hlt | hgt
  · refine ⟨Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ 2 * jacobiDiffGenA2 α α (rows i),
      Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ jacobiDiffGenB2 α α (cols j), ?_⟩
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    exact jacobiDiffMatrix_self_eq_rank_one_of_lt_of_odd hα (hlt i j) (hodd i j)
  · refine ⟨Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ -jacobiDiffGenB2 α α (rows i),
      Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ 2 * jacobiDiffGenA2 α α (cols j), ?_⟩
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    have hsym := jacobiDiffMatrix_symm hα hα (rows i) (cols j)
    have hodd' : Odd (cols j + rows i) := by
      rw [add_comm]
      exact hodd i j
    have hent := jacobiDiffMatrix_self_eq_rank_one_of_lt_of_odd hα (hgt i j) hodd'
    rw [hent] at hsym
    linarith

end UltrasphericalParityRankOne

end Papers.arxiv_2512_07365
