module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_04575.SpectralMatrices

import Mathlib.Analysis.Convex.Continuous
import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Finite `L × L` Matrix Truncations, Approximate Kernel Matrices, and Frobenius Scaling

Formalization under standard Lean axioms of the finite `L × L` truncated spectral matrix `K̄^H`,
the approximate four-matrix product `K̃^H` (including the unified extended formulas for all
`H ∈ (0, 1)` and the strict inequality `K̃^H ≠ K̄^H` for `H ≠ 1 / 2`), and the `T^{2H + 1}`
Frobenius squared norm scaling from Konstantin A. Rybakov, *On Approximate Representation of
Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- **Finite `L × L` truncations & approximate kernel matrices**: `truncMatrix`,
  `truncMatrix_apply`, `approxKernelMatrix`, `approxKernelMatrix_of_lt_half`,
  `approxKernelMatrix_half`, `approxKernelMatrix_of_gt_half`,
  `approxKernelMatrix_half_eq_truncMatrix`, `approxKernelMatrixA`, `approxKernelMatrixB`,
  `approxKernelMatrixA_of_lt_half`, `approxKernelMatrixB_of_gt_half`,
  `approxKernelMatrixA_half`, `approxKernelMatrixB_half`,
  `approxKernelMatrixA_half_eq_approxKernelMatrixB_half`,
  `approxKernelMatrix_ne_truncMatrix_witness`, `approxKernelMatrix_ne_truncMatrix_witness_of_pos`,
  `approxKernelMatrix_eq_truncMatrix_zero`, `exists_approxKernelMatrix_eq_truncMatrix_of_ne_half`.
- **Frobenius squared norm & `T^{2H + 1}` scaling**: `frobeniusNormSq`, `frobeniusNormSq_apply`,
  `frobeniusNormSq_nonneg`, `frobeniusNormSq_eq_zero_iff`, `frobeniusNormSq_sub_comm`,
  `mulPowerMatrix_mul_scale`, `rlFracMatrix_mul_scale`, `approxKernelMatrix_mul_scale`,
  `approxKernelMatrixA_mul_scale`, `approxKernelMatrixB_mul_scale`,
  `frobeniusNormSq_truncMatrix_fbmKernelMatrix_mul_scale`,
  `frobeniusNormSq_approxKernelMatrix_mul_scale`,
  `frobeniusNormSq_approxKernelMatrixA_mul_scale`,
  `frobeniusNormSq_approxKernelMatrixB_mul_scale`,
  `frobeniusNormSq_trunc_sub_approx_mul_scale`,
  `frobeniusNormSq_trunc_sub_approxA_mul_scale`,
  `frobeniusNormSq_trunc_sub_approxB_mul_scale`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 5 (Eqs. (25)–(28), lines 433–445, 466, 537, and 563–575).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. Finite `L × L` Matrix Truncations & Approximate Kernel Matrices -/

section TruncatedMatrices

/-- Leading `L × L` finite truncation `M̄` of an infinite matrix `M : ℕ → ℕ → ℝ`
(Section 5, line 435). -/
@[expose] def truncMatrix (M : ℕ → ℕ → ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦ M i.1 j.1

/-- Definitional formula for `truncMatrix`. -/
theorem truncMatrix_def (M : ℕ → ℕ → ℝ) (L : ℕ) :
    truncMatrix M L = Matrix.of fun i j ↦ M i.1 j.1 := rfl

@[simp, grind =] theorem truncMatrix_apply (M : ℕ → ℕ → ℝ) (L : ℕ) (i j : Fin L) :
    truncMatrix M L i j = M i.1 j.1 := rfl

private lemma truncMatrix_smul (c : ℝ) (M : ℕ → ℕ → ℝ) (L : ℕ) :
    truncMatrix (fun i j ↦ c * M i j) L = c • truncMatrix M L := by
  ext i j; simp

private lemma truncMatrix_one_of_kronecker {M : ℕ → ℕ → ℝ}
    (hM : ∀ i j : ℕ, M i j = if i = j then 1 else 0) (L : ℕ) :
    truncMatrix M L = 1 := by
  ext i j; simp [hM i.1 j.1, Matrix.one_apply, Fin.ext_iff]

/-- Approximate `L × L` spectral kernel matrix `K̃^H` (Eq. (25),
lines 436–444). -/
@[expose] def approxKernelMatrix (H T : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  if H < 1 / 2 then
    fbmKernelConst H •
      (truncMatrix (rlFracMatrix (2 * H) T) L *
        truncMatrix (mulPowerMatrix (1 / 2 - H) T) L *
        truncMatrix (rlFracMatrix (1 / 2 - H) T) L *
        truncMatrix (mulPowerMatrix (H - 1 / 2) T) L)
  else if 1 / 2 < H then
    fbmKernelConst H •
      (truncMatrix (rlFracMatrix 1 T) L *
        truncMatrix (mulPowerMatrix (H - 1 / 2) T) L *
        truncMatrix (rlFracMatrix (H - 1 / 2) T) L *
        truncMatrix (mulPowerMatrix (1 / 2 - H) T) L)
  else
    truncMatrix (rlFracMatrix 1 T) L

/-- Definitional formula for `approxKernelMatrix`. -/
theorem approxKernelMatrix_def (H T : ℝ) (L : ℕ) :
    approxKernelMatrix H T L =
      if H < 1 / 2 then
        fbmKernelConst H •
          (truncMatrix (rlFracMatrix (2 * H) T) L *
            truncMatrix (mulPowerMatrix (1 / 2 - H) T) L *
            truncMatrix (rlFracMatrix (1 / 2 - H) T) L *
            truncMatrix (mulPowerMatrix (H - 1 / 2) T) L)
      else if 1 / 2 < H then
        fbmKernelConst H •
          (truncMatrix (rlFracMatrix 1 T) L *
            truncMatrix (mulPowerMatrix (H - 1 / 2) T) L *
            truncMatrix (rlFracMatrix (H - 1 / 2) T) L *
            truncMatrix (mulPowerMatrix (1 / 2 - H) T) L)
      else
        truncMatrix (rlFracMatrix 1 T) L := rfl

/-- Evaluation of `approxKernelMatrix` for `H < 1 / 2` (Eq. (25)). -/
theorem approxKernelMatrix_of_lt_half {H : ℝ} (hH : H < 1 / 2) (T : ℝ) (L : ℕ) :
    approxKernelMatrix H T L =
      fbmKernelConst H •
        (truncMatrix (rlFracMatrix (2 * H) T) L *
          truncMatrix (mulPowerMatrix (1 / 2 - H) T) L *
          truncMatrix (rlFracMatrix (1 / 2 - H) T) L *
          truncMatrix (mulPowerMatrix (H - 1 / 2) T) L) := by
  simp only [approxKernelMatrix_def, hH, ↓reduceIte]

/-- Evaluation of `approxKernelMatrix` at `H = 1 / 2` (line 444). -/
theorem approxKernelMatrix_half (T : ℝ) (L : ℕ) :
    approxKernelMatrix (1 / 2) T L = truncMatrix (rlFracMatrix 1 T) L := by
  simp [approxKernelMatrix_def]

/-- Evaluation of `approxKernelMatrix` for `1 / 2 < H` (Eq. (25)). -/
theorem approxKernelMatrix_of_gt_half {H : ℝ} (hH : 1 / 2 < H) (T : ℝ) (L : ℕ) :
    approxKernelMatrix H T L =
      fbmKernelConst H •
        (truncMatrix (rlFracMatrix 1 T) L *
          truncMatrix (mulPowerMatrix (H - 1 / 2) T) L *
          truncMatrix (rlFracMatrix (H - 1 / 2) T) L *
          truncMatrix (mulPowerMatrix (1 / 2 - H) T) L) := by
  simp only [approxKernelMatrix_def, hH, not_lt_of_gt hH, ↓reduceIte]

/-- At `H = 1 / 2`, `K̃^{1/2} = K̄^{1/2}` for `0 < T` (line 444). -/
theorem approxKernelMatrix_half_eq_truncMatrix {T : ℝ} (hT : 0 < T) (L : ℕ) :
    approxKernelMatrix (1 / 2) T L = truncMatrix (fbmKernelMatrix (1 / 2) T) L := by
  rw [approxKernelMatrix_half]
  ext i j
  simp only [truncMatrix_apply, fbmKernelMatrix_half_eq hT,
    rlFracMatrix_one_eq_rlIntegralOneMatrix hT]

/-- Unified extended approximate kernel matrix
`K̃^H = a_H P̄^{-2H} Ā^{1/2-H} P̄^{-(1/2-H)} Ā^{H-1/2}` for all `H ∈ (0, 1)`
(Eq. (27), line 566). -/
@[expose] def approxKernelMatrixA (H T : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  fbmKernelConst H •
    (truncMatrix (rlFracMatrix (2 * H) T) L *
      truncMatrix (mulPowerMatrix (1 / 2 - H) T) L *
      truncMatrix (rlFracMatrix (1 / 2 - H) T) L *
      truncMatrix (mulPowerMatrix (H - 1 / 2) T) L)

/-- Definitional formula for `approxKernelMatrixA`. -/
theorem approxKernelMatrixA_def (H T : ℝ) (L : ℕ) :
    approxKernelMatrixA H T L =
      fbmKernelConst H •
        (truncMatrix (rlFracMatrix (2 * H) T) L *
          truncMatrix (mulPowerMatrix (1 / 2 - H) T) L *
          truncMatrix (rlFracMatrix (1 / 2 - H) T) L *
          truncMatrix (mulPowerMatrix (H - 1 / 2) T) L) := rfl

/-- Unified extended approximate kernel matrix
`K̃^H = a_H P̄^{-1} Ā^{H-1/2} P̄^{-(H-1/2)} Ā^{1/2-H}` for all `H ∈ (0, 1)`
(Eq. (28), line 570). -/
@[expose] def approxKernelMatrixB (H T : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  fbmKernelConst H •
    (truncMatrix (rlFracMatrix 1 T) L *
      truncMatrix (mulPowerMatrix (H - 1 / 2) T) L *
      truncMatrix (rlFracMatrix (H - 1 / 2) T) L *
      truncMatrix (mulPowerMatrix (1 / 2 - H) T) L)

/-- Definitional formula for `approxKernelMatrixB`. -/
theorem approxKernelMatrixB_def (H T : ℝ) (L : ℕ) :
    approxKernelMatrixB H T L =
      fbmKernelConst H •
        (truncMatrix (rlFracMatrix 1 T) L *
          truncMatrix (mulPowerMatrix (H - 1 / 2) T) L *
          truncMatrix (rlFracMatrix (H - 1 / 2) T) L *
          truncMatrix (mulPowerMatrix (1 / 2 - H) T) L) := rfl

/-- For `H < 1 / 2`, `approxKernelMatrixA` agrees with `approxKernelMatrix`. -/
theorem approxKernelMatrixA_of_lt_half {H : ℝ} (hH : H < 1 / 2) (T : ℝ) (L : ℕ) :
    approxKernelMatrixA H T L = approxKernelMatrix H T L :=
  (approxKernelMatrix_of_lt_half hH T L).symm

/-- For `1 / 2 < H`, `approxKernelMatrixB` agrees with `approxKernelMatrix`. -/
theorem approxKernelMatrixB_of_gt_half {H : ℝ} (hH : 1 / 2 < H) (T : ℝ) (L : ℕ) :
    approxKernelMatrixB H T L = approxKernelMatrix H T L :=
  (approxKernelMatrix_of_gt_half hH T L).symm

/-- At `H = 1 / 2`, `approxKernelMatrixA (1 / 2) T L = truncMatrix (rlFracMatrix 1 T) L`
for `0 < T` (line 575). -/
theorem approxKernelMatrixA_half {T : ℝ} (hT : 0 < T) (L : ℕ) :
    approxKernelMatrixA (1 / 2) T L = truncMatrix (rlFracMatrix 1 T) L := by
  rw [approxKernelMatrixA_def, fbmKernelConst_half, one_smul,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    truncMatrix_one_of_kronecker (mulPowerMatrix_zero hT) L,
    truncMatrix_one_of_kronecker (rlFracMatrix_zero hT) L, mul_one, mul_one, mul_one]

/-- At `H = 1 / 2`, `approxKernelMatrixB (1 / 2) T L = truncMatrix (rlFracMatrix 1 T) L`
for `0 < T` (line 575). -/
theorem approxKernelMatrixB_half {T : ℝ} (hT : 0 < T) (L : ℕ) :
    approxKernelMatrixB (1 / 2) T L = truncMatrix (rlFracMatrix 1 T) L := by
  rw [approxKernelMatrixB_def, fbmKernelConst_half, one_smul,
    show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    truncMatrix_one_of_kronecker (mulPowerMatrix_zero hT) L,
    truncMatrix_one_of_kronecker (rlFracMatrix_zero hT) L, mul_one, mul_one, mul_one]

/-- At `H = 1 / 2`, both extended formulas coincide for `0 < T` (line 575). -/
theorem approxKernelMatrixA_half_eq_approxKernelMatrixB_half {T : ℝ} (hT : 0 < T) (L : ℕ) :
    approxKernelMatrixA (1 / 2) T L = approxKernelMatrixB (1 / 2) T L := by
  rw [approxKernelMatrixA_half hT L, approxKernelMatrixB_half hT L]

private lemma gamma_three_halves_mul_gamma_five_fourths_sq_lt :
    Real.Gamma (3 / 2) * Real.Gamma (5 / 4) ^ 2 < 56 / 75 := by
  have hG12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]; ring
  have hG54 : Real.Gamma (5 / 4) = (1 / 4) * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hbeta_eq : Real.Gamma (1 / 4) * Real.Gamma (1 / 4) / Real.Gamma (1 / 2) =
      ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ) := by
    have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := 1 / 4) (β := 1 / 4 - 1)
      (a := 0) (x := 1) (by norm_num) (by norm_num) zero_lt_one
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    have hG : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hcongr : (∫ τ in Set.Ioo (0 : ℝ) 1,
          ((1 - τ) ^ (1 / 4 - 1 : ℝ) / Real.Gamma (1 / 4)) • (τ - 0) ^ (1 / 4 - 1 : ℝ)) =
        (Real.Gamma (1 / 4))⁻¹ *
          ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        simp only [sub_zero, smul_eq_mul, show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]; ring
    rw [hcongr, sub_zero, sub_add_cancel,
      show (1 / 4 : ℝ) + (1 / 4 - 1) + 1 = 1 / 2 by norm_num,
      show (1 / 4 : ℝ) + (1 / 4 - 1) = -1 / 2 by norm_num, Real.one_rpow, mul_one] at hrl
    calc Real.Gamma (1 / 4) * Real.Gamma (1 / 4) / Real.Gamma (1 / 2)
        = Real.Gamma (1 / 4) * (Real.Gamma (1 / 4) / Real.Gamma (1 / 2)) := by ring
      _ = Real.Gamma (1 / 4) * ((Real.Gamma (1 / 4))⁻¹ *
            ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ)) := by rw [hrl]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hG, one_mul]
  have hsymm : (∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ)) =
      2 * ∫ τ in Set.Ioo (0 : ℝ) (1 / 2), (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ) := by
    have hint : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ))
        volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        ((MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow (α := 1 / 4) (γ := 1 / 4)
          (by norm_num) (by norm_num) zero_lt_one).congr_fun
          (fun _ _ ↦ by simp only [sub_zero, show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num])
          measurableSet_Ioo)
    have hhalf : (∫ τ in Set.Ioo (1 / 2 : ℝ) 1, (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ)) =
        ∫ τ in Set.Ioo (0 : ℝ) (1 / 2), (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ (1 - x) ^ (-3 / 4 : ℝ) * x ^ (-3 / 4 : ℝ)) 1 (a := (0 : ℝ)) (b := 1 / 2)
      rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), ← hsub]
      refine intervalIntegral.integral_congr fun x _ ↦ by rw [sub_sub_cancel, mul_comm]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (Set.uIcc_subset_uIcc (a₁ := 0) (b₁ := 1 / 2) (a₂ := 0) (b₂ := 1)
          (by norm_num) (by norm_num)))
        (hint.mono_set (Set.uIcc_subset_uIcc (a₁ := 1 / 2) (b₁ := 1) (a₂ := 0) (b₂ := 1)
          (by norm_num) (by norm_num))),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hhalf, two_mul]
  have hpoly_bound : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (1 - τ) ^ (-3 / 4 : ℝ) ≤ 1 + (3 / 4 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2 := by
    intro τ hτ
    have h1τ : 0 < 1 - τ := by linarith [hτ.2]
    have hq : 0 < 1 + (3 / 4 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2 := by positivity [hτ.1.le]
    have hpow4 : ((1 - τ) ^ (-3 / 4 : ℝ)) ^ (4 : ℕ) = ((1 - τ) ^ (3 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast ((1 - τ) ^ (-3 / 4 : ℝ)) 4, ← Real.rpow_mul h1τ.le,
        show (-3 / 4 : ℝ) * (4 : ℕ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1τ.le,
        Real.rpow_natCast]
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg h1τ.le _) hq.le (by norm_num : 4 ≠ 0), hpow4,
      inv_le_iff_one_le_mul₀ (pow_pos h1τ 3)]
    let x : ℝ := 2 * τ; let y : ℝ := 1 - 2 * τ
    have hx : 0 ≤ x := by dsimp [x]; linarith [hτ.1]
    have hy : 0 ≤ y := by dsimp [y]; linarith [hτ.2]
    have hid : 32768 * ((1 - τ) ^ 3 * (1 + (3 / 4 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2) ^ 4 - 1) =
        5648 * x ^ 11 + 78592 * x ^ 10 * y + 422360 * x ^ 9 * y ^ 2 +
          1218808 * x ^ 8 * y ^ 3 + 2143457 * x ^ 7 * y ^ 4 + 2427622 * x ^ 6 * y ^ 5 +
          1793228 * x ^ 5 * y ^ 6 + 840712 * x ^ 4 * y ^ 7 + 228608 * x ^ 3 * y ^ 8 +
          27648 * x ^ 2 * y ^ 9 := by dsimp [x, y]; ring
    have hnonneg :
        0 ≤ 32768 * ((1 - τ) ^ 3 * (1 + (3 / 4 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2) ^ 4 - 1) := by
      rw [hid]; positivity
    linarith
  have hint_le : (∫ τ in Set.Ioo (0 : ℝ) (1 / 2), (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ)) ≤
      (67 / 15 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
    have hdom : IntegrableOn (fun τ : ℝ ↦
        τ ^ (-3 / 4 : ℝ) + (3 / 4 : ℝ) * τ ^ (1 / 4 : ℝ) + (3 / 2 : ℝ) * τ ^ (5 / 4 : ℝ))
        (Set.Ioo (0 : ℝ) (1 / 2)) :=
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).add
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _)).add
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _)
    have hlhs_int : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ))
        (Set.Ioo (0 : ℝ) (1 / 2)) :=
      ((MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow (α := 1 / 4) (γ := 1 / 4)
        (by norm_num) (by norm_num) zero_lt_one).congr_fun
        (fun _ _ ↦ by simp only [sub_zero, show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num])
        measurableSet_Ioo).mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
    have hmono : (∫ τ in Set.Ioo (0 : ℝ) (1 / 2), (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ)) ≤
        ∫ τ in Set.Ioo (0 : ℝ) (1 / 2),
          (τ ^ (-3 / 4 : ℝ) + (3 / 4 : ℝ) * τ ^ (1 / 4 : ℝ) + (3 / 2 : ℝ) * τ ^ (5 / 4 : ℝ)) := by
      refine setIntegral_mono_on hlhs_int hdom measurableSet_Ioo fun τ hτ ↦ ?_
      have hp1 : τ * τ ^ (-3 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one τ]
        rw [← Real.rpow_add hτ.1]; congr 1; norm_num
      have hp2 : τ ^ 2 * τ ^ (-3 / 4 : ℝ) = τ ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ.1]; congr 1; norm_num
      calc (1 - τ) ^ (-3 / 4 : ℝ) * τ ^ (-3 / 4 : ℝ)
          ≤ (1 + (3 / 4 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2) * τ ^ (-3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (hpoly_bound τ hτ) (Real.rpow_nonneg hτ.1.le _)
        _ = τ ^ (-3 / 4 : ℝ) + (3 / 4 : ℝ) * (τ * τ ^ (-3 / 4 : ℝ)) +
              (3 / 2 : ℝ) * (τ ^ 2 * τ ^ (-3 / 4 : ℝ)) := by ring
        _ = _ := by rw [hp1, hp2]
    have hi (r : ℝ) (hr : -1 < r) :
        (∫ τ in Set.Ioo (0 : ℝ) (1 / 2), τ ^ r) = (1 / 2 : ℝ) ^ (r + 1) / (r + 1) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]
    have hint_r (r : ℝ) (hr : -1 < r) :
        IntegrableOn (fun τ : ℝ ↦ τ ^ r) (Set.Ioo (0 : ℝ) (1 / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
        (intervalIntegral.intervalIntegrable_rpow' hr)
    have hint12 :
        IntegrableOn (fun τ : ℝ ↦ τ ^ (-3 / 4 : ℝ) + (3 / 4 : ℝ) * τ ^ (1 / 4 : ℝ))
          (Set.Ioo (0 : ℝ) (1 / 2)) :=
      (hint_r (-3 / 4) (by norm_num)).add ((hint_r (1 / 4) (by norm_num)).const_mul _)
    have heval : (∫ τ in Set.Ioo (0 : ℝ) (1 / 2),
        (τ ^ (-3 / 4 : ℝ) + (3 / 4 : ℝ) * τ ^ (1 / 4 : ℝ) + (3 / 2 : ℝ) * τ ^ (5 / 4 : ℝ))) =
        (67 / 15 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [integral_add hint12 ((hint_r (5 / 4) (by norm_num)).const_mul _),
        integral_add (hint_r (-3 / 4) (by norm_num)) ((hint_r (1 / 4) (by norm_num)).const_mul _),
        integral_const_mul, integral_const_mul,
        hi (-3 / 4) (by norm_num), hi (1 / 4) (by norm_num), hi (5 / 4) (by norm_num),
        show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num,
        show (1 / 4 : ℝ) + 1 = 1 + (1 / 4 : ℝ) by norm_num,
        show (5 / 4 : ℝ) + 1 = 2 + (1 / 4 : ℝ) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one, Real.rpow_two]
      ring
    linarith
  have hhalf_rpow : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) < 8409 / 10000 := by
    rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : 4 ≠ 0), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    norm_num
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hG12_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hbeta_bound : Real.Gamma (1 / 4) ^ 2 <
      Real.Gamma (1 / 2) * (2 * ((67 / 15 : ℝ) * (8409 / 10000))) := by
    rw [sq, ← div_lt_iff₀' hG12_pos, hbeta_eq, hsymm]
    nlinarith [hint_le, hhalf_rpow]
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  calc Real.Gamma (3 / 2) * Real.Gamma (5 / 4) ^ 2
      = (1 / 32) * (Real.sqrt Real.pi * Real.Gamma (1 / 4) ^ 2) := by rw [hG32, hG54]; ring
    _ < (1 / 32) * (Real.sqrt Real.pi *
          (Real.Gamma (1 / 2) * (2 * ((67 / 15 : ℝ) * (8409 / 10000))))) := by
        have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        nlinarith [hbeta_bound]
    _ = (1 / 16) * ((67 / 15 : ℝ) * (8409 / 10000)) * Real.pi := by
        rw [hG12]; linear_combination
          ((1 / 16 : ℝ) * ((67 / 15 : ℝ) * (8409 / 10000))) * hsq_pi
    _ < 56 / 75 := by nlinarith [hpi]

/-- Concrete witness that `K̃^H ≠ K̄^H` at `H = 1 / 4`, `T = 1`, `L = 1`
(Section 5, line 444). -/
theorem approxKernelMatrix_ne_truncMatrix_witness :
    approxKernelMatrix (1 / 4) 1 1 ≠ truncMatrix (fbmKernelMatrix (1 / 4) 1) 1 := by
  intro heq
  have h00 : approxKernelMatrix (1 / 4) 1 1 0 0 =
      truncMatrix (fbmKernelMatrix (1 / 4) 1) 1 0 0 := congrFun (congrFun heq 0) 0
  have hpow (α : ℝ) (hα : -1 < α) : mulPowerMatrix α 1 0 0 = 1 / (α + 1) := by
    rw [mulPowerMatrix_eq_sum hα zero_lt_one 0 0, Nat.zero_add, Finset.range_one,
      Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, powerLegendreCoeff_eq_sum hα zero_lt_one 0,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, hatLegendreCoeff_def]
    norm_num
  have hrl (β : ℝ) (hβ : -1 < β) :
      rlFracMatrix β 1 0 0 = 1 / (Real.Gamma (β + 1) * (β + 1)) := by
    rw [rlFracMatrix_eq_sum hβ zero_lt_one 0 0, Nat.zero_add, Finset.range_one,
      Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, powerLegendreCoeff_eq_sum hβ zero_lt_one 0,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, hatLegendreCoeff_def]
    norm_num; ring
  have hlhs : approxKernelMatrix (1 / 4) 1 1 0 0 =
      fbmKernelConst (1 / 4) *
        (128 / 225 / (Real.Gamma (3 / 2) * Real.Gamma (5 / 4))) := by
    rw [approxKernelMatrix_of_lt_half (by norm_num : (1 / 4 : ℝ) < 1 / 2) 1 1]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, truncMatrix_apply, Fin.val_zero, smul_eq_mul]
    rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
      show (1 / 4 : ℝ) - 1 / 2 = -1 / 4 by norm_num,
      hrl (1 / 2) (by norm_num), hpow (1 / 4) (by norm_num),
      hrl (1 / 4) (by norm_num), hpow (-1 / 4) (by norm_num)]
    have hG1_ne : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG2_ne : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG1_ne, hG2_ne]; norm_num; ring
  have hrhs : truncMatrix (fbmKernelMatrix (1 / 4) 1) 1 0 0 =
      fbmKernelConst (1 / 4) * (Real.Gamma (5 / 4) * (16 / 21)) := by
    simp only [truncMatrix_apply, Fin.val_zero]
    rw [fbmKernelMatrix_eq_sum (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      zero_lt_one 0 0, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero,
      powerLegendreCoeff_eq_sum (by norm_num : (-1 : ℝ) < 1 / 4 + 1 / 2) zero_lt_one 0,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, hatLegendreCoeff_def]
    norm_num [show (3 / 2 : ℝ) - 4⁻¹ = 5 / 4 by norm_num]; ring
  rw [hlhs, hrhs] at h00
  have ha_ne : fbmKernelConst (1 / 4) ≠ 0 :=
    (fbmKernelConst_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).ne'
  have hcancel : 128 / 225 / (Real.Gamma (3 / 2) * Real.Gamma (5 / 4)) =
      Real.Gamma (5 / 4) * (16 / 21) := (mul_eq_mul_left_iff.mp h00).resolve_right ha_ne
  have hG1_ne : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2_ne : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod : Real.Gamma (3 / 2) * Real.Gamma (5 / 4) ^ 2 = 56 / 75 := by
    field_simp [hG1_ne, hG2_ne] at hcancel; linarith
  linarith [gamma_three_halves_mul_gamma_five_fourths_sq_lt]

end TruncatedMatrices

/-! ### 2. Frobenius Squared Norm and `T^{2H + 1}` Scaling -/

section FrobeniusScaling

/-- Squared Euclidean (Frobenius) norm `‖M‖² = ∑_{i, j} M_{ij}²` of an `L × L` real matrix
(Section 5, line 466). -/
@[expose] def frobeniusNormSq {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, (M i j) ^ 2

/-- Definitional formula for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    frobeniusNormSq M = ∑ i : Fin L, ∑ j : Fin L, (M i j) ^ 2 := rfl

@[simp, grind =] theorem frobeniusNormSq_apply {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    frobeniusNormSq M = ∑ i : Fin L, ∑ j : Fin L, (M i j) ^ 2 := rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusNormSq M = 0` if and only if `M = 0`. -/
theorem frobeniusNormSq_eq_zero_iff {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (M i b)).mp hi j (Finset.mem_univ j))
  · rintro rfl
    simp [frobeniusNormSq_apply]

/-- Symmetry `‖A - B‖² = ‖B - A‖²` of the squared Frobenius distance. -/
theorem frobeniusNormSq_sub_comm {L : ℕ} (A B : Matrix (Fin L) (Fin L) ℝ) :
    frobeniusNormSq (A - B) = frobeniusNormSq (B - A) := by
  simp only [frobeniusNormSq_apply, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobeniusNormSq_smul {L : ℕ} (c : ℝ) (M : Matrix (Fin L) (Fin L) ℝ) :
    frobeniusNormSq (c • M) = c ^ 2 * frobeniusNormSq M := by
  simp only [frobeniusNormSq_apply, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma powerLegendre_sum_mul_scale {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i j : ℕ)
    (c : ℕ → ℝ) :
    Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k / T ^ k) * c k * powerLegendreCoeff (α + (k : ℝ)) T i =
      T ^ α * (Real.sqrt ((2 * (j : ℝ) + 1) / 1) * ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k / 1 ^ k) * c k * powerLegendreCoeff (α + (k : ℝ)) 1 i) := by
  rw [div_one, Real.sqrt_div (by positivity), Finset.mul_sum (s := Finset.range (j + 1)),
    mul_left_comm (T ^ α) (Real.sqrt (2 * (j : ℝ) + 1)),
    Finset.mul_sum (s := Finset.range (j + 1)), Finset.mul_sum (s := Finset.range (j + 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [powerLegendreCoeff_mul_scale (by linarith [Nat.cast_nonneg (α := ℝ) k]) hT,
    Real.rpow_add hT, Real.rpow_add hT, Real.rpow_natCast]
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  have hTsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hTpow : T ^ α * T ^ (1 / 2 : ℝ) / Real.sqrt T = T ^ α := by
    rw [Real.sqrt_eq_rpow, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hT _).ne']
  rw [← hTpow]; field_simp [hTk, hTsqrt]; rw [Real.sqrt_eq_rpow]; ring

/-- Time-scaling law `A_{ij}^α(T) = T^α A_{ij}^α(1)` for `-1 < α` and `0 < T`. -/
theorem mulPowerMatrix_mul_scale {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i j : ℕ) :
    mulPowerMatrix α T i j = T ^ α * mulPowerMatrix α 1 i j := by
  rw [mulPowerMatrix_eq_sum hα hT i j, mulPowerMatrix_eq_sum hα zero_lt_one i j]
  simpa using powerLegendre_sum_mul_scale hα hT i j (fun _ ↦ 1)

/-- Time-scaling law `P_{ij}^{-β}(T) = T^β P_{ij}^{-β}(1)` for `-1 < β` and `0 < T`. -/
theorem rlFracMatrix_mul_scale {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) (i j : ℕ) :
    rlFracMatrix β T i j = T ^ β * rlFracMatrix β 1 i j := by
  rw [rlFracMatrix_eq_sum hβ hT i j, rlFracMatrix_eq_sum hβ zero_lt_one i j,
    mul_assoc (1 / Real.Gamma (β + 1)), mul_assoc (1 / Real.Gamma (β + 1))]
  have hrewrite (S : ℝ) :
      (Real.sqrt ((2 * (j : ℝ) + 1) / S) * ∑ k ∈ Finset.range (j + 1),
        hatLegendreCoeff j k * (k ! : ℝ) / (S ^ k * risingFactorial (β + 1) k) *
          powerLegendreCoeff (β + (k : ℝ)) S i) =
      Real.sqrt ((2 * (j : ℝ) + 1) / S) * ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k / S ^ k) * ((k ! : ℝ) / risingFactorial (β + 1) k) *
          powerLegendreCoeff (β + (k : ℝ)) S i := by
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrewrite T, hrewrite 1,
    powerLegendre_sum_mul_scale hβ hT i j (fun k ↦ (k ! : ℝ) / risingFactorial (β + 1) k)]
  ring

private lemma truncMatrix_rlFrac_scale {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) (L : ℕ) :
    truncMatrix (rlFracMatrix β T) L = T ^ β • truncMatrix (rlFracMatrix β 1) L := by
  rw [← truncMatrix_smul]; congr 1; ext i j; exact rlFracMatrix_mul_scale hβ hT i j

private lemma truncMatrix_mulPower_scale {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (L : ℕ) :
    truncMatrix (mulPowerMatrix α T) L = T ^ α • truncMatrix (mulPowerMatrix α 1) L := by
  rw [← truncMatrix_smul]; congr 1; ext i j; exact mulPowerMatrix_mul_scale hα hT i j

/-- Time-scaling law `K̃^H(T) = T^{H + 1 / 2} K̃^H(1)` for `H ∈ (0, 1)` and `0 < T`. -/
theorem approxKernelMatrix_mul_scale {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (L : ℕ) :
    approxKernelMatrix H T L = T ^ (H + 1 / 2) • approxKernelMatrix H 1 L := by
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · rw [approxKernelMatrix_of_lt_half hlt T L, approxKernelMatrix_of_lt_half hlt 1 L,
      truncMatrix_rlFrac_scale (by linarith) hT L,
      truncMatrix_mulPower_scale (by linarith) hT L,
      truncMatrix_rlFrac_scale (by linarith) hT L,
      truncMatrix_mulPower_scale (by linarith) hT L]
    have hexp : T ^ (2 * H) * T ^ (1 / 2 - H) * T ^ (1 / 2 - H) * T ^ (H - 1 / 2) =
        T ^ (H + 1 / 2) := by
      rw [← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; rw [← hexp]; ring
  · rw [approxKernelMatrix_half T L, approxKernelMatrix_half 1 L,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      truncMatrix_rlFrac_scale (by norm_num : (-1 : ℝ) < 1) hT L, Real.rpow_one]
  · rw [approxKernelMatrix_of_gt_half hgt T L, approxKernelMatrix_of_gt_half hgt 1 L,
      truncMatrix_rlFrac_scale (by norm_num) hT L,
      truncMatrix_mulPower_scale (by linarith) hT L,
      truncMatrix_rlFrac_scale (by linarith) hT L,
      truncMatrix_mulPower_scale (by linarith) hT L]
    have hexp : T ^ (1 : ℝ) * T ^ (H - 1 / 2) * T ^ (H - 1 / 2) * T ^ (1 / 2 - H) =
        T ^ (H + 1 / 2) := by
      rw [← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; rw [← hexp]; ring

private lemma truncMatrix_fbmKernelMatrix_mul_scale {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (L : ℕ) :
    truncMatrix (fbmKernelMatrix H T) L =
      T ^ (H + 1 / 2) • truncMatrix (fbmKernelMatrix H 1) L := by
  rw [← truncMatrix_smul]; congr 1; ext i j
  exact fbmKernelMatrix_mul_scale hH0 hH1 hT i j

private lemma rpow_half_sq {T : ℝ} (hT : 0 < T) (H : ℝ) :
    (T ^ (H + 1 / 2)) ^ 2 = T ^ (2 * H + 1) := by
  rw [← Real.rpow_natCast (T ^ (H + 1 / 2)) 2, ← Real.rpow_mul hT.le, Nat.cast_ofNat]
  congr 1; ring

/-- **`T^{2H + 1}` scaling of `‖K̄^H‖²`** (Section 5, line 537):
for `H ∈ (0, 1)` and `0 < T`, `‖K̄^H(T)‖² = T^{2H + 1} ‖K̄^H(1)‖²`. -/
theorem frobeniusNormSq_truncMatrix_fbmKernelMatrix_mul_scale {H T : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) =
      T ^ (2 * H + 1) * frobeniusNormSq (truncMatrix (fbmKernelMatrix H 1) L) := by
  rw [truncMatrix_fbmKernelMatrix_mul_scale hH0 hH1 hT L, frobeniusNormSq_smul,
    rpow_half_sq hT H]

/-- **`T^{2H + 1}` scaling of `‖K̃^H‖²`** (Section 5, line 537):
for `H ∈ (0, 1)` and `0 < T`, `‖K̃^H(T)‖² = T^{2H + 1} ‖K̃^H(1)‖²`. -/
theorem frobeniusNormSq_approxKernelMatrix_mul_scale {H T : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    frobeniusNormSq (approxKernelMatrix H T L) =
      T ^ (2 * H + 1) * frobeniusNormSq (approxKernelMatrix H 1 L) := by
  rw [approxKernelMatrix_mul_scale hH0 hH1 hT L, frobeniusNormSq_smul, rpow_half_sq hT H]

/-- **`T^{2H + 1}` scaling of `‖K̄^H - K̃^H‖²`** (Section 5, line 537):
for `H ∈ (0, 1)` and `0 < T`, `‖K̄^H(T) - K̃^H(T)‖² = T^{2H + 1} ‖K̄^H(1) - K̃^H(1)‖²`. -/
theorem frobeniusNormSq_trunc_sub_approx_mul_scale {H T : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrix H T L) =
      T ^ (2 * H + 1) *
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H 1) L - approxKernelMatrix H 1 L) := by
  rw [truncMatrix_fbmKernelMatrix_mul_scale hH0 hH1 hT L,
    approxKernelMatrix_mul_scale hH0 hH1 hT L, ← smul_sub, frobeniusNormSq_smul,
    rpow_half_sq hT H]

/-- Time-scaling law `K̃_A^H(T) = T^{H + 1 / 2} K̃_A^H(1)` for `H ∈ (0, 1)` and `0 < T`
(Eq. (27), line 566). -/
theorem approxKernelMatrixA_mul_scale {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (L : ℕ) :
    approxKernelMatrixA H T L = T ^ (H + 1 / 2) • approxKernelMatrixA H 1 L := by
  rw [approxKernelMatrixA_def, approxKernelMatrixA_def,
    truncMatrix_rlFrac_scale (by linarith) hT L,
    truncMatrix_mulPower_scale (by linarith) hT L,
    truncMatrix_rlFrac_scale (by linarith) hT L,
    truncMatrix_mulPower_scale (by linarith) hT L]
  have hexp : T ^ (2 * H) * T ^ (1 / 2 - H) * T ^ (1 / 2 - H) * T ^ (H - 1 / 2) =
      T ^ (H + 1 / 2) := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; rw [← hexp]; ring

/-- Time-scaling law `K̃_B^H(T) = T^{H + 1 / 2} K̃_B^H(1)` for `H ∈ (0, 1)` and `0 < T`
(Eq. (28), line 570). -/
theorem approxKernelMatrixB_mul_scale {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (L : ℕ) :
    approxKernelMatrixB H T L = T ^ (H + 1 / 2) • approxKernelMatrixB H 1 L := by
  rw [approxKernelMatrixB_def, approxKernelMatrixB_def,
    truncMatrix_rlFrac_scale (by norm_num) hT L,
    truncMatrix_mulPower_scale (by linarith) hT L,
    truncMatrix_rlFrac_scale (by linarith) hT L,
    truncMatrix_mulPower_scale (by linarith) hT L]
  have hexp : T ^ (1 : ℝ) * T ^ (H - 1 / 2) * T ^ (H - 1 / 2) * T ^ (1 / 2 - H) =
      T ^ (H + 1 / 2) := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; rw [← hexp]; ring

/-- **`T^{2H + 1}` scaling of `‖K̃_A^H‖²`** (Eq. (27), line 537). -/
theorem frobeniusNormSq_approxKernelMatrixA_mul_scale {H T : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    frobeniusNormSq (approxKernelMatrixA H T L) =
      T ^ (2 * H + 1) * frobeniusNormSq (approxKernelMatrixA H 1 L) := by
  rw [approxKernelMatrixA_mul_scale hH0 hH1 hT L, frobeniusNormSq_smul, rpow_half_sq hT H]

/-- **`T^{2H + 1}` scaling of `‖K̃_B^H‖²`** (Eq. (28), line 537). -/
theorem frobeniusNormSq_approxKernelMatrixB_mul_scale {H T : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    frobeniusNormSq (approxKernelMatrixB H T L) =
      T ^ (2 * H + 1) * frobeniusNormSq (approxKernelMatrixB H 1 L) := by
  rw [approxKernelMatrixB_mul_scale hH0 hH1 hT L, frobeniusNormSq_smul, rpow_half_sq hT H]

/-- **`T^{2H + 1}` scaling of `‖K̄^H - K̃_A^H‖²`** (Eq. (27)). -/
theorem frobeniusNormSq_trunc_sub_approxA_mul_scale {H T : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrixA H T L) =
      T ^ (2 * H + 1) *
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H 1) L - approxKernelMatrixA H 1 L) := by
  rw [truncMatrix_fbmKernelMatrix_mul_scale hH0 hH1 hT L,
    approxKernelMatrixA_mul_scale hH0 hH1 hT L, ← smul_sub, frobeniusNormSq_smul,
    rpow_half_sq hT H]

/-- **`T^{2H + 1}` scaling of `‖K̄^H - K̃_B^H‖²`** (Eq. (28)). -/
theorem frobeniusNormSq_trunc_sub_approxB_mul_scale {H T : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrixB H T L) =
      T ^ (2 * H + 1) *
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H 1) L - approxKernelMatrixB H 1 L) := by
  rw [truncMatrix_fbmKernelMatrix_mul_scale hH0 hH1 hT L,
    approxKernelMatrixB_mul_scale hH0 hH1 hT L, ← smul_sub, frobeniusNormSq_smul,
    rpow_half_sq hT H]

/-- Concrete witness that `K̃^H ≠ K̄^H` at `(H, L) = (1 / 4, 1)` for every `0 < T`
(Section 5, line 444). -/
theorem approxKernelMatrix_ne_truncMatrix_witness_of_pos {T : ℝ} (hT : 0 < T) :
    approxKernelMatrix (1 / 4) T 1 ≠ truncMatrix (fbmKernelMatrix (1 / 4) T) 1 := by
  rw [approxKernelMatrix_mul_scale (by norm_num) (by norm_num) hT 1,
    truncMatrix_fbmKernelMatrix_mul_scale (by norm_num) (by norm_num) hT 1]
  intro h
  apply approxKernelMatrix_ne_truncMatrix_witness
  have hc : T ^ ((1 / 4 : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  exact smul_right_injective (Matrix (Fin 1) (Fin 1) ℝ) hc h

/-- Degenerate `L = 0` equality `K̃^H = K̄^H` for all `H` and `T`. -/
theorem approxKernelMatrix_eq_truncMatrix_zero (H T : ℝ) :
    approxKernelMatrix H T 0 = truncMatrix (fbmKernelMatrix H T) 0 := by
  ext i; exact Fin.elim0 i

/-- **Counterexample to universal `K̃^H ≠ K̄^H` for `H ≠ 1 / 2`**: at `L = 1`, for every `0 < T`
there exists `H ∈ (0, 1 / 2)` (hence `H ≠ 1 / 2`) with `K̃^H = K̃_A^H = K̄^H`
(`Rybakov_arXiv_v3.tex`, line 444). -/
theorem exists_approxKernelMatrix_eq_truncMatrix_of_ne_half {T : ℝ} (hT : 0 < T) :
    ∃ H : ℝ, 0 < H ∧ H < 1 / 2 ∧
      approxKernelMatrix H T 1 = truncMatrix (fbmKernelMatrix H T) 1 ∧
      approxKernelMatrixA H T 1 = truncMatrix (fbmKernelMatrix H T) 1 := by
  let g : ℝ → ℝ := fun H ↦
    Real.Gamma (2 * H + 2) * Real.Gamma (5 / 2 - H) ^ 2 - (H + 3 / 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 4)) := by
    have hG : ContinuousOn Real.Gamma (Set.Ioi 0) :=
      ConvexOn.continuousOn isOpen_Ioi Real.convexOn_Gamma
    have h1 : ContinuousOn (fun H : ℝ ↦ Real.Gamma (2 * H + 2)) (Set.Icc 0 (1 / 4)) :=
      hG.comp (by fun_prop) fun H hH ↦ Set.mem_Ioi.mpr (by linarith [hH.1])
    have h2 : ContinuousOn (fun H : ℝ ↦ Real.Gamma (5 / 2 - H)) (Set.Icc 0 (1 / 4)) :=
      hG.comp (by fun_prop) fun H hH ↦ Set.mem_Ioi.mpr (by linarith [hH.2])
    exact (h1.mul (h2.pow 2)).sub (by fun_prop)
  have hg_zero : 0 < g 0 := by
    dsimp [g]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
    have hG52 : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [mul_zero, zero_add, sub_zero, hG2, hG52, one_mul, mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    linarith
  have hg_quarter : g (1 / 4) < 0 := by
    dsimp [g]
    have hG52 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG94 : Real.Gamma (9 / 4) = (5 / 4) * Real.Gamma (5 / 4) := by
      rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [show 2 * (1 / 4 : ℝ) + 2 = 5 / 2 by norm_num,
      show (5 / 2 : ℝ) - 1 / 4 = 9 / 4 by norm_num,
      show (1 / 4 : ℝ) + 3 / 2 = 7 / 4 by norm_num, hG52, hG94]
    have hbound := gamma_three_halves_mul_gamma_five_fourths_sq_lt
    nlinarith
  obtain ⟨H, hH_mem, hgH⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hg_cont ⟨hg_quarter.le, hg_zero.le⟩
  have hH0 : 0 < H := lt_of_le_of_ne hH_mem.1 (fun h0 ↦ by rw [← h0] at hgH; linarith)
  have hH_half : H < 1 / 2 := lt_of_le_of_lt hH_mem.2 (by norm_num)
  have hH1 : H < 1 := lt_trans hH_half (by norm_num)
  have hpow (α : ℝ) (hα : -1 < α) : mulPowerMatrix α 1 0 0 = 1 / (α + 1) := by
    rw [mulPowerMatrix_eq_sum hα zero_lt_one 0 0, Nat.zero_add, Finset.range_one,
      Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, powerLegendreCoeff_eq_sum hα zero_lt_one 0,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, hatLegendreCoeff_def]
    norm_num
  have hrl (β : ℝ) (hβ : -1 < β) :
      rlFracMatrix β 1 0 0 = 1 / (Real.Gamma (β + 1) * (β + 1)) := by
    rw [rlFracMatrix_eq_sum hβ zero_lt_one 0 0, Nat.zero_add, Finset.range_one,
      Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, powerLegendreCoeff_eq_sum hβ zero_lt_one 0,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, hatLegendreCoeff_def]
    norm_num; ring
  have h1_00 : approxKernelMatrix H 1 1 0 0 = truncMatrix (fbmKernelMatrix H 1) 1 0 0 := by
    have hG2H : Real.Gamma (2 * H + 1) * (2 * H + 1) = Real.Gamma (2 * H + 2) := by
      conv_rhs =>
        rw [show 2 * H + 2 = (2 * H + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
      ring
    have hG32H : (3 / 2 - H) * Real.Gamma (3 / 2 - H) = Real.Gamma (5 / 2 - H) := by
      conv_rhs =>
        rw [show (5 / 2 : ℝ) - H = (3 / 2 - H) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hG12H : Real.Gamma (1 / 2 - H + 1) * (1 / 2 - H + 1) = Real.Gamma (5 / 2 - H) := by
      rw [show (1 / 2 : ℝ) - H + 1 = 3 / 2 - H by ring, mul_comm, hG32H]
    have hlhs : approxKernelMatrix H 1 1 0 0 =
        fbmKernelConst H /
          (Real.Gamma (2 * H + 2) * Real.Gamma (5 / 2 - H) * (3 / 2 - H) * (H + 1 / 2)) := by
      rw [approxKernelMatrix_of_lt_half hH_half 1 1]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, truncMatrix_apply, Fin.val_zero, smul_eq_mul]
      rw [hrl (2 * H) (by linarith), hpow (1 / 2 - H) (by linarith),
        hrl (1 / 2 - H) (by linarith), hpow (H - 1 / 2) (by linarith),
        hG2H, hG12H, show (1 / 2 : ℝ) - H + 1 = 3 / 2 - H by ring,
        show H - 1 / 2 + 1 = H + 1 / 2 by ring]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hrhs : truncMatrix (fbmKernelMatrix H 1) 1 0 0 =
        fbmKernelConst H * Real.Gamma (3 / 2 - H) / ((H + 1 / 2) * (H + 3 / 2)) := by
      simp only [truncMatrix_apply, Fin.val_zero]
      rw [fbmKernelMatrix_eq_sum hH0 hH1 zero_lt_one 0 0, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton]
      simp only [Nat.cast_zero, add_zero,
        powerLegendreCoeff_eq_sum (by linarith : (-1 : ℝ) < H + 1 / 2) zero_lt_one 0,
        Nat.zero_add, Finset.range_one, Finset.sum_singleton, hatLegendreCoeff_def,
        Nat.choose_self, Nat.cast_one, pow_zero, one_mul, mul_one,
        Nat.factorial_zero, risingFactorial_zero, Real.one_rpow, div_one]
      have hsqrt1 : Real.sqrt (2 * (0 : ℝ) + 1) = 1 := by norm_num
      rw [hsqrt1, tsub_self, pow_zero, show H + 1 / 2 + 1 = H + 3 / 2 by ring]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hg_eq : Real.Gamma (2 * H + 2) * Real.Gamma (5 / 2 - H) ^ 2 = H + 3 / 2 :=
      sub_eq_zero.mp hgH
    have hden1 : Real.Gamma (2 * H + 2) * Real.Gamma (5 / 2 - H) * (3 / 2 - H) * (H + 1 / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
        (Real.Gamma_pos_of_pos (by linarith)).ne') (by linarith)) (by linarith)
    have hden2 : (H + 1 / 2) * (H + 3 / 2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    rw [hlhs, hrhs, div_eq_div_iff hden1 hden2]
    calc fbmKernelConst H * ((H + 1 / 2) * (H + 3 / 2))
        = fbmKernelConst H * (H + 1 / 2) *
            (Real.Gamma (2 * H + 2) * Real.Gamma (5 / 2 - H) ^ 2) := by rw [hg_eq]; ring
      _ = fbmKernelConst H * (H + 1 / 2) *
            (Real.Gamma (2 * H + 2) * Real.Gamma (5 / 2 - H) *
              ((3 / 2 - H) * Real.Gamma (3 / 2 - H))) := by rw [← hG32H]; ring
      _ = fbmKernelConst H * Real.Gamma (3 / 2 - H) *
            (Real.Gamma (2 * H + 2) * Real.Gamma (5 / 2 - H) *
              (3 / 2 - H) * (H + 1 / 2)) := by ring
  have h1 : approxKernelMatrix H 1 1 = truncMatrix (fbmKernelMatrix H 1) 1 := by
    ext i j
    fin_cases i; fin_cases j
    exact h1_00
  have hT_eq : approxKernelMatrix H T 1 = truncMatrix (fbmKernelMatrix H T) 1 := by
    rw [approxKernelMatrix_mul_scale hH0 hH1 hT 1,
      truncMatrix_fbmKernelMatrix_mul_scale hH0 hH1 hT 1, h1]
  refine ⟨H, hH0, hH_half, hT_eq, ?_⟩
  rw [approxKernelMatrixA_of_lt_half hH_half T 1, hT_eq]

end FrobeniusScaling

end Papers.arxiv_2503_04575
