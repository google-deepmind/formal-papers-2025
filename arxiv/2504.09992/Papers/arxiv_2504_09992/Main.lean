module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zipeng Wang and Kenan Zhang, "Weighted inequality of integral operators induced by Hardy
kernels", arXiv:2504.09992 (v1), https://arxiv.org/abs/2504.09992. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09992.Defs

import Papers.arxiv_2504_09992.Sufficiency
import Papers.arxiv_2504_09992.Necessity

/-!
# Main Characterization for Weighted Hardy-Kernel Operators on the Unit Disk

Combines the necessity (`Papers.arxiv_2504_09992.Necessity`) and sufficiency
(`Papers.arxiv_2504_09992.Sufficiency`) results to formalize the main theorems of Zipeng Wang
and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy kernels*
(`arXiv:2504.09992v1`):

1. **Theorem 1.1**: `isBoundedHardyKernelOp_iff_hardyKernelWeightChar_lt_top`
   characterizes $L^p(\omega)$ boundedness of the Hardy-kernel integral operator $K_\alpha$ for
   doubling weights $\omega$ and $\sigma = \omega^{1 - p'}$ by finiteness of the characteristic
   $[\omega]_{p,\alpha} < \infty$.
2. **Remark 1.1**: `isBoundedHardyKernelOp_iff_of_hasReverseDoubling` combines unconditional
   same-box necessity (requiring only `IsDiskWeight ω`, without doubling) with sufficiency under
   reverse doubling of $\omega$ and $\sigma$;
   `isBoundedHardyKernelOp_iff_of_isDoubling_and_hasReverseDoubling` retains the doubling
   specialization for $\omega$.
3. **Guo–Wang conjecture ($\alpha = 1, p = 2$)**: `isBoundedHardyKernelOp_one_two_iff`
   confirms Guo and Wang's conjecture under doubling of $\omega$ and $\omega^{-1}$.
4. **Joint non-vacuity**: `hardyKernelWeightChar_quadraticDiskWeight_lt_top` and
   `isBoundedHardyKernelOp_quadraticDiskWeight` verify that all hypotheses of Theorem 1.1
   hold jointly on the non-constant radial weight $\omega_{\mathrm{quad}}(z) = 1 + \|z\|^2$ for
   every $0 < \alpha \le 2$ and every conjugate pair $1 < p, p' < \infty$.

## Main declarations

* `Papers.arxiv_2504_09992.isBoundedHardyKernelOp_iff_hardyKernelWeightChar_lt_top`
* `Papers.arxiv_2504_09992.isBoundedHardyKernelOp_iff_of_hasReverseDoubling`
* `Papers.arxiv_2504_09992.isBoundedHardyKernelOp_iff_of_isDoubling_and_hasReverseDoubling`
* `Papers.arxiv_2504_09992.isBoundedHardyKernelOp_one_two_iff`
* `Papers.arxiv_2504_09992.hardyKernelWeightChar_quadraticDiskWeight_lt_top`
* `Papers.arxiv_2504_09992.isBoundedHardyKernelOp_quadraticDiskWeight`

## Source correspondence

* Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy
  kernels*, `arXiv:2504.09992v1`: Section 1 (Theorem 1.1, Remark 1.1, and Guo–Wang conjecture).
  See `README.md#formalization-notes` for the Section 2.1 necessity transition from shifted
  Carleson boxes $Q_J$ to same-box $Q_I$ without doubling, witnessed by
  `exists_isDiskWeight_shiftedChar_lt_top_and_hardyKernelWeightChar_eq_top`.
-/

public section

namespace Papers.arxiv_2504_09992

open Complex MeasureTheory Metric Set
open scoped ENNReal NNReal

private lemma ae_mem_ball_diskArea : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  simpa using ae_mem_ball_diskArea_restrict Set.univ

/-- **Theorem 1.1**: Let `α > 0`, `1 < p, p' < ∞` with `1 / p + 1 / p' = 1`
(`p.HolderConjugate p'`), `ω` be a weight on the unit disk `ball (0 : ℂ) 1`, and
`σ = dualDiskWeight p' ω`. Suppose both `ω` and `σ` are doubling weights (`IsDoublingDiskWeight`).
Then `hardyKernelOp α` is bounded on `L^p(ω)` (`IsBoundedHardyKernelOp α p ω`) if and only if
`hardyKernelWeightChar p p' α ω < ∞`. -/
theorem isBoundedHardyKernelOp_iff_hardyKernelWeightChar_lt_top {α p p' : ℝ} (hα : 0 < α)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDoublingDiskWeight ω)
    (hσ : IsDoublingDiskWeight (dualDiskWeight p' ω)) :
    IsBoundedHardyKernelOp α p ω ↔ hardyKernelWeightChar p p' α ω < ∞ :=
  ⟨hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp hα hp (isDoublingDiskWeight_iff.mp hω).1,
   isBoundedHardyKernelOp_of_isDoublingDiskWeight hα hp hω hσ⟩

/-- **Remark 1.1 (unconditional necessity + reverse-doubling sufficiency)**: when `ω` and
`dualDiskWeight p' ω` satisfy reverse doubling (`HasReverseDoubling`),
`IsBoundedHardyKernelOp α p ω` holds if and only if `hardyKernelWeightChar p p' α ω < ∞` (with
the necessity direction holding for any `IsDiskWeight ω` via
`hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp`, without requiring doubling or reverse
doubling). -/
theorem isBoundedHardyKernelOp_iff_of_hasReverseDoubling {α p p' : ℝ} (hα : 0 < α)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : HasReverseDoubling ω)
    (hσ : HasReverseDoubling (dualDiskWeight p' ω)) :
    IsBoundedHardyKernelOp α p ω ↔ hardyKernelWeightChar p p' α ω < ∞ :=
  ⟨hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp hα hp (hasReverseDoubling_iff.mp hω).1,
   isBoundedHardyKernelOp_of_hasReverseDoubling hα hp hω hσ⟩

/-- **Remark 1.1 (doubling + reverse-doubling specialization)**: when `ω` is doubling and
`dualDiskWeight p' ω` satisfies reverse doubling, `IsBoundedHardyKernelOp α p ω` holds if and
only if `hardyKernelWeightChar p p' α ω < ∞` (immediate specialization of
`isBoundedHardyKernelOp_iff_of_hasReverseDoubling`). -/
theorem isBoundedHardyKernelOp_iff_of_isDoubling_and_hasReverseDoubling {α p p' : ℝ} (hα : 0 < α)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDoublingDiskWeight ω)
    (hσ : HasReverseDoubling (dualDiskWeight p' ω)) :
    IsBoundedHardyKernelOp α p ω ↔ hardyKernelWeightChar p p' α ω < ∞ :=
  isBoundedHardyKernelOp_iff_of_hasReverseDoubling hα hp hω.hasReverseDoubling hσ

/-- **Confirmation of Guo and Wang's conjecture (`p = 2, α = 1`, Section 1)**: for doubling disk
weights `ω` and `dualDiskWeight 2 ω` (`z ↦ (ω z)⁻¹`), `hardyKernelOp 1` is bounded on `L^2(ω)`
if and only if `hardyKernelWeightChar 2 2 1 ω < ∞`. -/
theorem isBoundedHardyKernelOp_one_two_iff {ω : ℂ → ℝ} (hω : IsDoublingDiskWeight ω)
    (hσ : IsDoublingDiskWeight (dualDiskWeight 2 ω)) :
    IsBoundedHardyKernelOp 1 2 ω ↔ hardyKernelWeightChar 2 2 1 ω < ∞ :=
  isBoundedHardyKernelOp_iff_hardyKernelWeightChar_lt_top zero_lt_one
    { inv_add_inv_eq_inv := by norm_num, left_pos := by norm_num, right_pos := by norm_num } hω hσ

/-- For `α ≤ 2` and `p.HolderConjugate p'`, the non-constant radial weight
`quadraticDiskWeight z = 1 + ‖z‖ ^ 2` has finite Hardy-kernel characteristic
`hardyKernelWeightChar p p' α quadraticDiskWeight < ∞`. -/
theorem hardyKernelWeightChar_quadraticDiskWeight_lt_top {α p p' : ℝ} (hα2 : α ≤ 2)
    (hp : p.HolderConjugate p') :
    hardyKernelWeightChar p p' α quadraticDiskWeight < ∞ := by
  have hp0 : 0 < p := hp.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  have hω : IsDiskWeight quadraticDiskWeight :=
    (isDoublingDiskWeight_iff.mp isDoublingDiskWeight_quadraticDiskWeight).1
  have hσ : IsDiskWeight (dualDiskWeight p' quadraticDiskWeight) :=
    (isDoublingDiskWeight_iff.mp
      (isDoublingDiskWeight_dualDiskWeight_quadraticDiskWeight hp.symm.lt)).1
  rw [hardyKernelWeightChar_def]
  refine lt_of_le_of_lt
    (iSup_le fun a ↦ iSup_le fun len ↦ iSup_le fun hlen0 ↦ iSup_le fun hlen1 ↦ ?_)
    (ENNReal.ofReal_lt_top (r := 2))
  have hω_le : weightedDiskMeasure quadraticDiskWeight (carlesonSquare a len) ≤
      ENNReal.ofReal 2 * diskArea (carlesonSquare a len) := by
    rw [weightedDiskMeasure_apply _ measurableSet_carlesonSquare,
      ← setLIntegral_const (carlesonSquare a len) (ENNReal.ofReal 2)]
    refine setLIntegral_mono_ae aemeasurable_const
      (Filter.Eventually.mono ae_mem_ball_diskArea fun z hz _ ↦ ?_)
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    exact ENNReal.ofReal_le_ofReal (by rw [quadraticDiskWeight_apply]; nlinarith [norm_nonneg z])
  have hσ_le : (weightedDiskMeasure (dualDiskWeight p' quadraticDiskWeight)
        (carlesonSquare a len)) ^ (p - 1) ≤
      (diskArea (carlesonSquare a len)) ^ (p - 1) := by
    refine ENNReal.rpow_le_rpow ?_ hp1.le
    rw [weightedDiskMeasure_apply _ measurableSet_carlesonSquare,
      ← setLIntegral_one (carlesonSquare a len)]
    refine setLIntegral_mono_ae aemeasurable_const
      (Filter.Eventually.mono ae_mem_ball_diskArea fun z _ _ ↦ ?_)
    have hq_ge : 1 ≤ quadraticDiskWeight z := by
      rw [quadraticDiskWeight_apply]; linarith [sq_nonneg ‖z‖]
    rw [dualDiskWeight_def]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos zero_lt_one hq_ge
      (sub_nonpos.mpr hp.symm.lt.le)).trans_eq (Real.one_rpow _)) |>.trans_eq ENNReal.ofReal_one
  have harea_pos : 0 < diskArea (carlesonSquare a len) := diskArea_carlesonSquare_pos hlen0 hlen1
  have harea_ne_top : diskArea (carlesonSquare a len) ≠ ∞ := measure_ne_top _ _
  have harea_le_one : diskArea (carlesonSquare a len) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [ENNReal.div_le_iff (ENNReal.rpow_pos harea_pos harea_ne_top).ne'
    (ENNReal.rpow_ne_top_of_ne_zero harea_pos.ne' harea_ne_top)]
  calc weightedDiskMeasure quadraticDiskWeight (carlesonSquare a len) *
        (weightedDiskMeasure (dualDiskWeight p' quadraticDiskWeight)
          (carlesonSquare a len)) ^ (p - 1)
      ≤ (ENNReal.ofReal 2 * diskArea (carlesonSquare a len)) *
          (diskArea (carlesonSquare a len)) ^ (p - 1) :=
        mul_le_mul' hω_le hσ_le
    _ = ENNReal.ofReal 2 * (diskArea (carlesonSquare a len)) ^ p := by
        rw [mul_assoc]; congr 1
        nth_rw 1 [← ENNReal.rpow_one (diskArea (carlesonSquare a len))]
        rw [← ENNReal.rpow_add _ _ harea_pos.ne' harea_ne_top, add_sub_cancel]
    _ ≤ ENNReal.ofReal 2 * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
        refine mul_le_mul_right
          (ENNReal.rpow_le_rpow_of_exponent_ge harea_le_one (by nlinarith)) _

/-- **Joint non-vacuity witness**: for every `0 < α ≤ 2` and `p.HolderConjugate p'`, the
non-constant radial weight `quadraticDiskWeight z = 1 + ‖z‖ ^ 2` satisfies all hypotheses of
Theorem 1.1 (`isDoublingDiskWeight_quadraticDiskWeight`,
`isDoublingDiskWeight_dualDiskWeight_quadraticDiskWeight`, and
`hardyKernelWeightChar_quadraticDiskWeight_lt_top`), hence `IsBoundedHardyKernelOp α p
quadraticDiskWeight` holds. -/
theorem isBoundedHardyKernelOp_quadraticDiskWeight {α p p' : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    (hp : p.HolderConjugate p') :
    IsBoundedHardyKernelOp α p quadraticDiskWeight :=
  (isBoundedHardyKernelOp_iff_hardyKernelWeightChar_lt_top hα hp
    isDoublingDiskWeight_quadraticDiskWeight
    (isDoublingDiskWeight_dualDiskWeight_quadraticDiskWeight hp.symm.lt)).mpr
    (hardyKernelWeightChar_quadraticDiskWeight_lt_top hα2 hp)

end Papers.arxiv_2504_09992
