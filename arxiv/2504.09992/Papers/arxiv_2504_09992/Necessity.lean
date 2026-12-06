module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zipeng Wang and Kenan Zhang, "Weighted inequality of integral operators induced by Hardy
kernels", arXiv:2504.09992 (v1), https://arxiv.org/abs/2504.09992. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09992.Defs

import Papers.arxiv_2504_09992.NecessityAux
import Papers.arxiv_2504_09992.Sufficiency
import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Necessity of the One-Weight Condition for Hardy-Kernel Operators

Formalizes Section 2.1 (the necessity proof) of Zipeng Wang and Kenan Zhang, *Weighted inequality
of integral operators induced by Hardy kernels* (`arXiv:2504.09992v1`):

1. Lower bound on $|(K_\alpha g)(z)|$ for non-negative functions $g$ supported in a small
   Carleson box $Q_I$ and points $z$ in a shifted box $Q_J$ of equal length $|J| = |I|$
   (`hardyKernelOp_lowerBound_shiftedBox` and `exists_shiftedBox_hardyKernelOp_lowerBound`).
2. Unconditional necessity (without doubling or reverse-doubling assumptions): boundedness of
   $K_\alpha$ on $L^p(\omega)$ implies `diskArea`-integrability of the dual weight
   $\sigma = \omega^{1 - p'}$ (`IsDiskWeight (dualDiskWeight p' ω)`) and finiteness of the
   shifted-box Carleson supremum
   `integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp`.
3. Unconditional same-box necessity (`hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp`):
   boundedness of $K_\alpha$ on $L^p(\omega)$ for any `IsDiskWeight ω` (without doubling or
   reverse-doubling assumptions) implies $[\omega]_{p,\alpha} < \infty$, proved via two-way
   shifted-box testing for $\alpha \ge 2$ and angular-median splitting for $0 < \alpha < 2$.

For the explicit counterexample
(`exists_isDiskWeight_shiftedChar_lt_top_and_hardyKernelWeightChar_eq_top`)
showing that without doubling, the one-way shifted-box Carleson bound alone does not imply
$[\omega]_{p,\alpha} < \infty$, see `Papers.arxiv_2504_09992.Counterexample`.

## Main declarations

* `Papers.arxiv_2504_09992.hardyKernelOp_lowerBound_shiftedBox`
* `Papers.arxiv_2504_09992.exists_shiftedBox_hardyKernelOp_lowerBound`
* `Papers.arxiv_2504_09992.integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp`
* `Papers.arxiv_2504_09992.hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp`

## Source correspondence

* Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy
  kernels*, `arXiv:2504.09992v1`: Section 1 (Theorem 1.1, Remark 1.1) and Section 2.1
  (Lemma 2.1). See `README.md#formalization-notes` for the Section 2.1 shifted-box vs. same-box
  necessity analysis.
-/

public section

namespace Papers.arxiv_2504_09992

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

private lemma ae_mem_ball_diskArea : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  simpa using ae_mem_ball_diskArea_restrict Set.univ

/-! ### 1. Kernel lower bound on shifted Carleson boxes (Lemma 2.1) -/

private lemma four_mul_abs_le_norm_exp_two_pi_I_sub' {t₁ t₂ : ℝ} (hd : |t₁ - t₂| ≤ 1 / 2) :
    4 * |t₁ - t₂| ≤ ‖Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂)‖ := by
  rw [show Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂) =
      Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * I) *
        (Complex.exp (I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> (push_cast; ring),
    norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * (t₁ - t₂) / 2 = Real.pi * (t₁ - t₂) by ring]
  have hsin : |Real.sin (Real.pi * (t₁ - t₂))| = Real.sin (Real.pi * |t₁ - t₂|) := by
    rcases le_total 0 (t₁ - t₂) with h0 | h0
    · rw [abs_of_nonneg h0] at hd ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos]))
    · rw [abs_of_nonpos h0] at hd ⊢
      rw [show Real.pi * (t₁ - t₂) = -(Real.pi * -(t₁ - t₂)) by ring, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr h0)) (by nlinarith [Real.pi_pos]))
  rw [Real.norm_eq_abs, abs_mul, abs_two, hsin]
  have hpi : Real.pi * |t₁ - t₂| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hpi
  linarith [show 2 / Real.pi * (Real.pi * |t₁ - t₂|) = 2 * |t₁ - t₂| by
    field_simp [Real.pi_ne_zero]]

private noncomputable def carlesonCenter (a len : ℝ) : ℂ :=
  ((1 - len / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ))

private lemma carlesonCenter_mem_ball {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    carlesonCenter a len ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, carlesonCenter, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith),
    show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
      ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one]
  linarith

private lemma norm_carlesonCenter_sub_le {a len : ℝ} (hlen1 : len ≤ 1) {w : ℂ}
    (hw : w ∈ carlesonSquare a len) :
    ‖carlesonCenter a len - w‖ ≤ 5 * len := by
  obtain ⟨t₂, ht₂, hw_exp⟩ := mem_circleArc_iff.mp hw.2.1
  have hwn_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hwn_ge : 1 - len ≤ ‖w‖ := by linarith [hw.2.2]
  have hlen0 : 0 < len := by linarith [ht₂.1, ht₂.2]
  have hrad : |1 - len / 2 - ‖w‖| ≤ len / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hang : |a + len / 2 - t₂| ≤ len / 2 := abs_le.mpr ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
  have hdecomp : carlesonCenter a len - w =
      ((1 - len / 2 - ‖w‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) +
        (‖w‖ : ℂ) * (Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) - argProj w) := by
    have hw_eq : w = (‖w‖ : ℂ) * argProj w := (norm_mul_argProj_eq' w).symm
    calc carlesonCenter a len - w
        = ((1 - len / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) -
            (‖w‖ : ℂ) * argProj w := by dsimp [carlesonCenter]; rw [← hw_eq]
      _ = ((1 - len / 2 - ‖w‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) +
            (‖w‖ : ℂ) * (Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) - argProj w) := by
          push_cast; ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
      ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg w),
    show ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I =
      2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) by push_cast; ring,
    hw_exp]
  have hexp_le : ‖Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) -
      Complex.exp (2 * Real.pi * I * (t₂ : ℂ))‖ ≤ 4 * len := by
    have hpi : 2 * Real.pi * |a + len / 2 - t₂| ≤ 8 * (len / 2) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) hang (abs_nonneg _) (by norm_num)
    exact (norm_exp_two_pi_I_sub_le (a + len / 2) t₂).trans (by linarith)
  nlinarith [norm_nonneg w]

private lemma shiftedBox_norm_one_sub_mul_star_bounds {d : ℕ} (hd : 3 ≤ d) {a len : ℝ}
    (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / (8 * ((d : ℝ) + 1))) {z w : ℂ}
    (hz : z ∈ carlesonSquare (a + (d : ℝ) * len) len) (hw : w ∈ carlesonSquare a len) :
    3 * ((d : ℝ) - 1) * len ≤ ‖1 - z * star w‖ ∧
      ‖1 - z * star w‖ ≤ (2 + 8 * ((d : ℝ) + 1)) * len := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlen1 : len ≤ 1 := hlen_hi.trans (by
    rw [div_le_one (by positivity)]; linarith)
  have hlen_small : len ≤ 1 / 32 := hlen_hi.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨t₁, ht₁, hz_exp⟩ := mem_circleArc_iff.mp hz.2.1
  obtain ⟨t₂, ht₂, hw_exp⟩ := mem_circleArc_iff.mp hw.2.1
  have ht_lo : ((d : ℝ) - 1) * len ≤ t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
  have ht_hi : t₁ - t₂ ≤ ((d : ℝ) + 1) * len := by linarith [ht₁.2, ht₂.1]
  have ht_half : |t₁ - t₂| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by nlinarith)]
    have h1 : ((d : ℝ) + 1) * len ≤ 1 / 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((d : ℝ) + 1))).mp hlen_hi
      linarith
    linarith
  have harg_lo : 4 * ((d : ℝ) - 1) * len ≤ ‖argProj z - argProj w‖ := by
    rw [hz_exp, hw_exp]
    have h4 := four_mul_abs_le_norm_exp_two_pi_I_sub' ht_half
    rw [abs_of_nonneg (by nlinarith)] at h4
    linarith
  have harg_hi : ‖argProj z - argProj w‖ ≤ 8 * ((d : ℝ) + 1) * len := by
    rw [hz_exp, hw_exp]
    have h2pi := norm_exp_two_pi_I_sub_le t₁ t₂
    rw [abs_of_nonneg (by nlinarith)] at h2pi
    have hpi : 2 * Real.pi * (t₁ - t₂) ≤ 8 * (((d : ℝ) + 1) * len) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) ht_hi (by nlinarith) (by norm_num)
    linarith
  have hzn_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hwn_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hzn_ge : 31 / 32 ≤ ‖z‖ := by linarith [hz.2.2]
  have hwn_ge : 31 / 32 ≤ ‖w‖ := by linarith [hw.2.2]
  refine ⟨?_, ?_⟩
  · have hsq := norm_one_sub_mul_star_sq_eq' z w
    have hzw_ge : (31 / 32 : ℝ) ^ 2 ≤ ‖z‖ * ‖w‖ := by nlinarith
    have harg_sq : (4 * ((d : ℝ) - 1) * len) ^ 2 ≤ ‖argProj z - argProj w‖ ^ 2 :=
      (sq_le_sq₀ (by nlinarith) (norm_nonneg _)).mpr harg_lo
    have htot : (3 * ((d : ℝ) - 1) * len) ^ 2 ≤ ‖1 - z * star w‖ ^ 2 := by
      nlinarith [sq_nonneg (1 - ‖z‖ * ‖w‖), sq_nonneg ‖argProj z - argProj w‖,
        sq_nonneg ((d : ℝ) - 1), sq_nonneg len]
    nlinarith [norm_nonneg (1 - z * star w)]
  · have h1mr : 1 - ‖z‖ * ‖w‖ ≤ 2 * len := by nlinarith [hz.2.2, hw.2.2, norm_nonneg z]
    have hzw_le1 : ‖z‖ * ‖w‖ ≤ 1 :=
      (mul_le_mul hzn_lt.le hwn_lt.le (norm_nonneg w) zero_le_one).trans_eq (mul_one 1)
    have hsq := norm_one_sub_mul_star_sq_eq' z w
    have harg_sq : ‖argProj z - argProj w‖ ^ 2 ≤ (8 * ((d : ℝ) + 1) * len) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr harg_hi
    have h1mr_sq : (1 - ‖z‖ * ‖w‖) ^ 2 ≤ (2 * len) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by positivity)).mpr h1mr
    have htot : ‖1 - z * star w‖ ^ 2 ≤ ((2 + 8 * ((d : ℝ) + 1)) * len) ^ 2 := by
      have hmul : ‖z‖ * ‖w‖ * ‖argProj z - argProj w‖ ^ 2 ≤ 1 * (8 * ((d : ℝ) + 1) * len) ^ 2 :=
        mul_le_mul hzw_le1 harg_sq (sq_nonneg _) zero_le_one
      nlinarith [sq_nonneg len, hd_real]
    exact (sq_le_sq₀ (norm_nonneg (1 - z * star w)) (by positivity)).mp htot

private lemma norm_one_sub_mul_star_comm (z w : ℂ) :
    ‖1 - z * star w‖ = ‖1 - w * star z‖ := by
  have h : star (1 - z * star w) = 1 - w * star z := by
    simp [mul_comm]
  rw [← norm_star (1 - z * star w), h]

private lemma norm_hardyKernel_sub_carlesonCenter_le {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 3 ≤ d)
    (hd_large : 80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) ≤ 3 * ((d : ℝ) - 1))
    {a_g a_z len : ℝ} (hsym : a_z = a_g + (d : ℝ) * len ∨ a_g = a_z + (d : ℝ) * len)
    (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / (8 * ((d : ℝ) + 1)))
    {z w : ℂ} (hz : z ∈ carlesonSquare a_z len) (hw : w ∈ carlesonSquare a_g len) :
    ‖hardyKernel α z w - hardyKernel α z (carlesonCenter a_g len)‖ ≤
      (1 / 2) * ‖hardyKernel α z (carlesonCenter a_g len)‖ := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlen1 : len ≤ 1 := hlen_hi.trans (by rw [div_le_one (by positivity)]; linarith)
  set c := carlesonCenter a_g len
  have hc_ball : c ∈ ball (0 : ℂ) 1 := carlesonCenter_mem_ball hlen0 hlen1
  have hcw : ‖c - w‖ ≤ 5 * len := norm_carlesonCenter_sub_le hlen1 hw
  have hzw_lo : 3 * ((d : ℝ) - 1) * len ≤ ‖1 - z * star w‖ := by
    rcases hsym with rfl | rfl
    · exact (shiftedBox_norm_one_sub_mul_star_bounds hd hlen0 hlen_hi hz hw).1
    · rw [norm_one_sub_mul_star_comm z w]
      exact (shiftedBox_norm_one_sub_mul_star_bounds hd hlen0 hlen_hi hw hz).1
  have hzw_pos : 0 < ‖1 - z * star w‖ := lt_of_lt_of_le (by positivity) hzw_lo
  have h6len : 6 * len ≤ ‖1 - z * star w‖ := by nlinarith
  let ξ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * c
  have hξ_ball : ∀ t ∈ Icc (0 : ℝ) 1, ξ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff]; dsimp [ξ]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    have hcn : ‖c‖ < 1 := mem_ball_zero_iff.mp hc_ball
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hwn
    · calc (1 - t) * ‖w‖ + t * ‖c‖ < (1 - t) * 1 + t * 1 :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hwn.le (by linarith [ht.2]))
            (mul_lt_mul_of_pos_left hcn ht0)
        _ = 1 := by ring
  have hξ_sub : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 6) * ‖1 - z * star w‖ ≤ ‖1 - z * star (ξ t)‖ ∧
        ‖1 - z * star (ξ t)‖ ≤ 2 * ‖1 - z * star w‖ := fun t ht ↦ by
    have hdiff : (1 - z * star (ξ t)) - (1 - z * star w) =
        -((t : ℂ) * z * star (c - w)) := by
      dsimp [ξ]; rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_sub]
      push_cast; ring
    have hdn : ‖(1 - z * star (ξ t)) - (1 - z * star w)‖ ≤ 5 * len := by
      rw [hdiff, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1, norm_star]
      have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz.1).le
      calc t * ‖z‖ * ‖c - w‖ ≤ 1 * 1 * (5 * len) :=
            mul_le_mul (mul_le_mul ht.2 hzn (norm_nonneg z) zero_le_one) hcw
              (norm_nonneg _) (by positivity)
        _ = 5 * len := by ring
    refine ⟨?_, ?_⟩
    · have h1 := norm_sub_norm_le (1 - z * star w) (1 - z * star (ξ t))
      rw [norm_sub_rev] at hdn; linarith
    · have h1 := norm_sub_norm_le (1 - z * star (ξ t)) (1 - z * star w)
      linarith
  have hc_bounds := hξ_sub 1 ⟨zero_le_one, le_rfl⟩
  have hξ1 : ξ 1 = c := by simp [ξ]
  rw [hξ1] at hc_bounds
  let u : ℝ → ℂ := fun t ↦ (1 - z * star w) - (t : ℂ) * (z * star (c - w))
  have hu_eq : ∀ t : ℝ, u t = 1 - z * star (ξ t) := fun t ↦ by
    dsimp [u, ξ]; rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_sub]
    push_cast; ring
  let φ : ℝ → ℂ := fun t ↦ u t ^ (-(α : ℂ))
  have hφ0 : φ 0 = hardyKernel α z w := by
    simp [φ, u, hardyKernel_eq_cpow_neg]
  have hφ1 : φ 1 = hardyKernel α z c := by
    simp [φ, hu_eq 1, hξ1, hardyKernel_eq_cpow_neg]
  let M : ℝ := (1 / 2) * ‖hardyKernel α z c‖
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ
        (-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star (c - w)))) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hu_deriv : HasDerivAt u (-(z * star (c - w))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (z * star (c - w)))
          ((1 : ℂ) * (z * star (c - w))) t :=
        Complex.ofRealCLM.hasDerivAt.mul_const _
      convert (hasDerivAt_const t (1 - z * star w)).sub h1 using 1; ring
    have hslit : u t ∈ Complex.slitPlane := by
      rw [hu_eq t]
      exact Or.inl (re_one_sub_mul_star_pos hz.1 (ball_subset_closedBall (hξ_ball t ht)))
    have hcpow := ((hasDerivAt_id (u t)).cpow_const (c := -(α : ℂ)) hslit).comp t hu_deriv
    convert hcpow.hasDerivWithinAt using 1
    · rfl
    · dsimp [id]; ring
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star (c - w)))‖ ≤ M := fun t ht ↦ by
    have hu_ne : u t ≠ 0 := by
      rw [hu_eq t]
      exact Complex.slitPlane_ne_zero (Or.inl (re_one_sub_mul_star_pos hz.1
        (ball_subset_closedBall (hξ_ball t ht))))
    rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le,
      Complex.norm_cpow_of_ne_zero hu_ne, norm_mul, norm_star]
    have hre : (-(α : ℂ) - 1).re = -α - 1 := by simp
    have him : (-(α : ℂ) - 1).im = 0 := by simp
    simp only [hre, him, mul_zero, Real.exp_zero, div_one]
    rw [hu_eq t]
    obtain ⟨hξ_lo, _⟩ := hξ_sub t ht
    have hrpow_le : ‖1 - z * star (ξ t)‖ ^ (-α - 1) ≤
        ((1 / 6) * ‖1 - z * star w‖) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hξ_lo (by linarith)
    have hrpow_eq : ((1 / 6) * ‖1 - z * star w‖) ^ (-α - 1) =
        (6 : ℝ) ^ (α + 1) * (‖1 - z * star w‖⁻¹ * ‖1 - z * star w‖ ^ (-α)) := by
      rw [Real.mul_rpow (by positivity) hzw_pos.le,
        show (1 / 6 : ℝ) ^ (-α - 1) = (6 : ℝ) ^ (α + 1) by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          congr 1; ring,
        show -α - 1 = (-1 : ℝ) + -α by ring, Real.rpow_add hzw_pos, Real.rpow_neg_one]
    have hlen_div : len * ‖1 - z * star w‖⁻¹ ≤ (3 * ((d : ℝ) - 1))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hzw_pos]
      have h1 := mul_le_mul_of_nonneg_left hzw_lo
        (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 3 * ((d : ℝ) - 1)))
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h1
    have hzw_le_c : ‖1 - z * star w‖ ^ (-α) ≤ (2 : ℝ) ^ α * ‖hardyKernel α z c‖ := by
      rw [norm_hardyKernel_of_mem_ball hz.1 hc_ball]
      have h1 := Real.rpow_le_rpow_of_nonpos
        (norm_pos_iff.mpr (Complex.slitPlane_ne_zero
          (Or.inl (re_one_sub_mul_star_pos hz.1 (ball_subset_closedBall hc_ball)))))
        hc_bounds.2 (neg_nonpos.mpr hα.le)
      rw [Real.mul_rpow (by positivity) hzw_pos.le, Real.rpow_neg (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ α)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2
    have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz.1).le
    calc α * ‖1 - z * star (ξ t)‖ ^ (-α - 1) * (‖z‖ * ‖c - w‖)
        ≤ α * (((1 / 6) * ‖1 - z * star w‖) ^ (-α - 1)) * (1 * (5 * len)) := by
          gcongr
      _ = 5 * α * (6 : ℝ) ^ (α + 1) * (len * ‖1 - z * star w‖⁻¹) * ‖1 - z * star w‖ ^ (-α) := by
          rw [hrpow_eq]; ring
      _ ≤ 5 * α * (6 : ℝ) ^ (α + 1) * (3 * ((d : ℝ) - 1))⁻¹ *
            ((2 : ℝ) ^ α * ‖hardyKernel α z c‖) := by
          gcongr
      _ = (5 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / (3 * ((d : ℝ) - 1))) *
            ‖hardyKernel α z c‖ := by
          rw [div_eq_mul_inv]; ring
      _ ≤ M := by
          dsimp [M]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [hφ0, hφ1, zero_sub, norm_neg, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  exact hmvt

private lemma hardyKernelOp_lowerBound_shiftedBox_twoWay {α : ℝ} (hα : 0 < α) :
    ∃ (d : ℕ) (θ₀ C₁ : ℝ), 3 ≤ d ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 < C₁ ∧
      ∀ (a_g a_z len : ℝ),
        (a_z = a_g + (d : ℝ) * len ∨ a_g = a_z + (d : ℝ) * len) →
        0 < len → len ≤ θ₀ →
        ∀ {g : ℂ → ℝ}, Integrable g diskArea →
          (∀ w ∈ carlesonSquare a_g len, 0 ≤ g w) →
          (∀ᵐ w ∂diskArea, w ∉ carlesonSquare a_g len → g w = 0) →
          ∀ z ∈ carlesonSquare a_z len,
            C₁ * ((diskArea (carlesonSquare a_g len)).toReal ^ (α / 2))⁻¹ *
              ∫ w, g w ∂diskArea ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  let d : ℕ := max 3 (⌈80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3⌉₊ + 1)
  have hd : 3 ≤ d := le_max_left 3 _
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_large : 80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) ≤ 3 * ((d : ℝ) - 1) := by
    have hceil := Nat.le_ceil (80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3)
    have hge : (⌈80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3⌉₊ + 1 : ℕ) ≤ d := le_max_right 3 _
    have hgeR : (⌈80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3⌉₊ : ℝ) + 1 ≤ d := by
      exact_mod_cast hge
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hceil]
  let θ₀ : ℝ := 1 / (8 * ((d : ℝ) + 1))
  let C₁ : ℝ := (1 / 2) * (7 + 8 * ((d : ℝ) + 1)) ^ (-α)
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  have hθ₀_le : θ₀ ≤ 1 := by dsimp [θ₀]; rw [div_le_one (by positivity)]; linarith
  refine ⟨d, θ₀, C₁, hd, hθ₀_pos, hθ₀_le, by dsimp [C₁]; positivity,
    fun a_g a_z len hsym hlen0 hlen_hi {g} hg_int hg_nn hg_supp z hz ↦ ?_⟩
  have hlen1 : len ≤ 1 := hlen_hi.trans hθ₀_le
  set c := carlesonCenter a_g len
  have hc_ball : c ∈ ball (0 : ℂ) 1 := carlesonCenter_mem_ball hlen0 hlen1
  have hdecomp : hardyKernelOp α (fun w ↦ (g w : ℂ)) z =
      ((∫ w, g w ∂diskArea : ℝ) : ℂ) * hardyKernel α z c +
        ∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hz.1).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z c) diskArea :=
      (Complex.ofRealCLM.integrable_comp hg_int).mul_const _
    have hsub_eq : ∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea =
        ∫ w, ((g w : ℂ) * hardyKernel α z w - (g w : ℂ) * hardyKernel α z c) ∂diskArea :=
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
    rw [hardyKernelOp_def, hsub_eq, integral_sub h1 h2, integral_mul_const,
      integral_complex_ofReal]
    ring
  have hg_ae_nn : 0 ≤ᵐ[diskArea] g := by
    filter_upwards [hg_supp] with w hw
    by_cases hwm : w ∈ carlesonSquare a_g len
    · exact hg_nn w hwm
    · simp [hw hwm]
  have hint_nn : 0 ≤ ∫ w, g w ∂diskArea := integral_nonneg_of_ae hg_ae_nn
  have herr_le : ‖∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea‖ ≤
      (1 / 2) * ‖hardyKernel α z c‖ * ∫ w, g w ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hz.1).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z c) diskArea :=
      (Complex.ofRealCLM.integrable_comp hg_int).mul_const _
    have hint_diff :
        Integrable (fun w ↦ (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c)) diskArea :=
      (h1.sub h2).congr (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hint_diff.norm (hg_int.const_mul _) ?_
    filter_upwards [hg_supp] with w hw
    by_cases hwm : w ∈ carlesonSquare a_g len
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn w hwm)]
      rw [mul_comm (g w)]
      exact mul_le_mul_of_nonneg_right
        (norm_hardyKernel_sub_carlesonCenter_le hα hd hd_large hsym hlen0 hlen_hi hz hwm)
        (hg_nn w hwm)
    · simp [hw hwm]
  have hmain_norm : ‖((∫ w, g w ∂diskArea : ℝ) : ℂ) * hardyKernel α z c‖ =
      ‖hardyKernel α z c‖ * ∫ w, g w ∂diskArea := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hint_nn, mul_comm]
  have hrev : (1 / 2) * ‖hardyKernel α z c‖ * ∫ w, g w ∂diskArea ≤
      ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
    rw [hdecomp]
    have htri := norm_sub_norm_le
      (((∫ w, g w ∂diskArea : ℝ) : ℂ) * hardyKernel α z c)
      (-∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea)
    rw [sub_neg_eq_add, norm_neg, hmain_norm] at htri
    linarith
  have hker_lo : (7 + 8 * ((d : ℝ) + 1)) ^ (-α) *
      ((diskArea (carlesonSquare a_g len)).toReal ^ (α / 2))⁻¹ ≤ ‖hardyKernel α z c‖ := by
    have hw_ex : ∃ w, w ∈ carlesonSquare a_g len := ⟨c, hc_ball, by
      dsimp [c, carlesonCenter]
      rw [argProj_mul_ofReal (Complex.exp_ne_zero _) (by linarith),
        show 2 * (Real.pi : ℂ) * I * ((a_g + len / 2 : ℝ) : ℂ) =
          ((2 * Real.pi * (a_g + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
        argProj_exp_mul_I]
      exact mem_circleArc_iff.mpr
        ⟨a_g + len / 2, ⟨by linarith, by linarith⟩, by congr 1; push_cast; ring⟩, by
      dsimp [c, carlesonCenter]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        show 2 * (Real.pi : ℂ) * I * ((a_g + len / 2 : ℝ) : ℂ) =
          ((2 * Real.pi * (a_g + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]; linarith⟩
    obtain ⟨w₀, hw₀⟩ := hw_ex
    have hzw₀_hi : ‖1 - z * star w₀‖ ≤ (2 + 8 * ((d : ℝ) + 1)) * len := by
      rcases hsym with rfl | rfl
      · exact (shiftedBox_norm_one_sub_mul_star_bounds hd hlen0 hlen_hi hz hw₀).2
      · rw [norm_one_sub_mul_star_comm z w₀]
        exact (shiftedBox_norm_one_sub_mul_star_bounds hd hlen0 hlen_hi hw₀ hz).2
    have hzc_hi : ‖1 - z * star c‖ ≤ (7 + 8 * ((d : ℝ) + 1)) * len := by
      have hdiff : 1 - z * star c = (1 - z * star w₀) - z * star (c - w₀) := by
        rw [star_sub]; ring
      have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz.1).le
      rw [hdiff]
      refine (norm_sub_le (1 - z * star w₀) (z * star (c - w₀))).trans ?_
      rw [norm_mul, norm_star]
      nlinarith [norm_carlesonCenter_sub_le hlen1 hw₀, norm_nonneg (c - w₀)]
    have hzc_pos : 0 < ‖1 - z * star c‖ := norm_pos_iff.mpr
      (Complex.slitPlane_ne_zero
        (Or.inl (re_one_sub_mul_star_pos hz.1 (ball_subset_closedBall hc_ball))))
    obtain ⟨harea_lo, _⟩ :=
      len_sq_le_toReal_diskArea_carlesonSquare_and_le (a := a_g) hlen0.le hlen1
    have harea_pos : 0 < (diskArea (carlesonSquare a_g len)).toReal :=
      lt_of_lt_of_le (sq_pos_of_pos hlen0) harea_lo
    have harea_rpow : (diskArea (carlesonSquare a_g len)).toReal ^ (α / 2) ≥ len ^ α := by
      have hr := Real.rpow_le_rpow (sq_nonneg len) harea_lo (by positivity : 0 ≤ α / 2)
      rwa [← Real.rpow_natCast len 2, ← Real.rpow_mul hlen0.le,
        show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring] at hr
    rw [norm_hardyKernel_of_mem_ball hz.1 hc_ball]
    calc (7 + 8 * ((d : ℝ) + 1)) ^ (-α) *
          ((diskArea (carlesonSquare a_g len)).toReal ^ (α / 2))⁻¹
        ≤ (7 + 8 * ((d : ℝ) + 1)) ^ (-α) * (len ^ α)⁻¹ := by
          gcongr
      _ = ((7 + 8 * ((d : ℝ) + 1)) * len) ^ (-α) := by
          rw [Real.mul_rpow (by positivity) hlen0.le, Real.rpow_neg (by positivity),
            Real.rpow_neg hlen0.le]
      _ ≤ ‖1 - z * star c‖ ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hzc_pos hzc_hi (neg_nonpos.mpr hα.le)
  calc C₁ * ((diskArea (carlesonSquare a_g len)).toReal ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea
      = ((1 / 2) * ((7 + 8 * ((d : ℝ) + 1)) ^ (-α) *
          ((diskArea (carlesonSquare a_g len)).toReal ^ (α / 2))⁻¹)) * ∫ w, g w ∂diskArea := by
        dsimp [C₁]; ring
    _ ≤ ((1 / 2) * ‖hardyKernel α z c‖) * ∫ w, g w ∂diskArea := by
        gcongr
    _ ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := hrev

/-- **Lemma 2.1 (uniform small-box form)**: for every `α > 0`, there exist an integer shift
`d ≥ 3`, a threshold `θ₀ ∈ (0, 1)`, and a constant `C₁ > 0` depending only on `α` such that for
every `a ∈ ℝ`, every `0 < len ≤ θ₀`, every `diskArea`-integrable `g : ℂ → ℝ` that is
non-negative on `carlesonSquare a len` and vanishes almost everywhere outside it, and every
`z ∈ carlesonSquare (a + d * len) len`,
`‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ ≥`
`C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea`. -/
theorem hardyKernelOp_lowerBound_shiftedBox {α : ℝ} (hα : 0 < α) :
    ∃ (d : ℕ) (θ₀ C₁ : ℝ), 3 ≤ d ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 < C₁ ∧
      ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
        ∀ {g : ℂ → ℝ}, Integrable g diskArea →
          (∀ w ∈ carlesonSquare a len, 0 ≤ g w) →
          (∀ᵐ w ∂diskArea, w ∉ carlesonSquare a len → g w = 0) →
          ∀ z ∈ carlesonSquare (a + (d : ℝ) * len) len,
            C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ *
              ∫ w, g w ∂diskArea ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  obtain ⟨d, θ₀, C₁, hd, hθ₀_pos, hθ₀_le, hC₁_pos, hbd⟩ :=
    hardyKernelOp_lowerBound_shiftedBox_twoWay hα
  exact ⟨d, θ₀, C₁, hd, hθ₀_pos, hθ₀_le, hC₁_pos,
    fun a len hlen0 hlen_hi g hg_int hg_nn hg_supp z hz ↦
      hbd a (a + (d : ℝ) * len) len (Or.inl rfl) hlen0 hlen_hi hg_int hg_nn hg_supp z hz⟩

/-- **Lemma 2.1 (existential form)**: for every `α > 0`, there exist Carleson boxes
`carlesonSquare a len` and `carlesonSquare b len` of equal normalized length `0 < len ≤ 1` and a
constant `C₁ > 0` depending only on `α` such that for every `diskArea`-integrable `g : ℂ → ℝ`
supported and non-negative on `carlesonSquare a len` and every `z ∈ carlesonSquare b len`,
`‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ ≥`
`C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea`. -/
theorem exists_shiftedBox_hardyKernelOp_lowerBound {α : ℝ} (hα : 0 < α) :
    ∃ (a b len C₁ : ℝ), 0 < len ∧ len ≤ 1 ∧ 0 < C₁ ∧
      ∀ {g : ℂ → ℝ}, Integrable g diskArea →
        (∀ w ∈ carlesonSquare a len, 0 ≤ g w) →
        (∀ᵐ w ∂diskArea, w ∉ carlesonSquare a len → g w = 0) →
        ∀ z ∈ carlesonSquare b len,
          C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ *
            ∫ w, g w ∂diskArea ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  obtain ⟨d, θ₀, C₁, _, hθ₀_pos, hθ₀_le, hC₁_pos, hbd⟩ := hardyKernelOp_lowerBound_shiftedBox hα
  exact ⟨0, (d : ℝ) * θ₀, θ₀, C₁, hθ₀_pos, hθ₀_le, hC₁_pos, fun hg_int hg_nn hg_supp z hz ↦ by
    have hz' : z ∈ carlesonSquare (0 + (d : ℝ) * θ₀) θ₀ := by simpa using hz
    exact hbd 0 θ₀ hθ₀_pos le_rfl hg_int hg_nn hg_supp z hz'⟩

/-! ### 2. Unconditional necessity: integrability of `σ` and shifted-box bound -/

private lemma hardyKernelOp_ball_lowerBound_of_small_radius {α : ℝ} (hα : 0 < α) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∃ c₀ > (0 : ℝ),
      ∀ {g : ℂ → ℝ}, Integrable g diskArea →
        (∀ w ∈ ball (0 : ℂ) 1, 0 ≤ g w) →
        ∀ z ∈ ball (0 : ℂ) r₀,
          c₀ * ∫ w, g w ∂diskArea ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  let r₀ : ℝ := min (1 / 2) (1 / (4 * (2 : ℝ) ^ (α + 1) * max α 1))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_lt : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, 1 / 2, by norm_num, fun {g} hg_int hg_nn z hz ↦ ?_⟩
  have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzn.trans hr₀_lt)
  have hker_diff : ∀ w ∈ ball (0 : ℂ) 1, ‖hardyKernel α z w - 1‖ ≤ 1 / 2 := fun w hw ↦ by
    have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hzw : ‖z * star w‖ ≤ r₀ := by
      rw [norm_mul, norm_star]; nlinarith [norm_nonneg z, norm_nonneg w]
    let ξ : ℝ → ℂ := fun t ↦ (t : ℂ) * w
    have hξ_ball : ∀ t ∈ Icc (0 : ℝ) 1, ξ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff]; dsimp [ξ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hwn
    let u : ℝ → ℂ := fun t ↦ 1 - (t : ℂ) * (z * star w)
    have hu_eq : ∀ t : ℝ, u t = 1 - z * star (ξ t) := fun t ↦ by
      dsimp [u, ξ]; rw [map_mul, Complex.conj_ofReal]; ring
    let φ : ℝ → ℂ := fun t ↦ u t ^ (-(α : ℂ))
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ
          (-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star w))) (Icc (0 : ℝ) 1) t := by
      intro t ht
      have hu_d : HasDerivAt u (-(z * star w)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (z * star w)) ((1 : ℂ) * (z * star w)) t :=
          Complex.ofRealCLM.hasDerivAt.mul_const _
        convert (hasDerivAt_const t (1 : ℂ)).sub h1 using 1; ring
      have hslit : u t ∈ Complex.slitPlane := by
        rw [hu_eq t]
        exact Or.inl (re_one_sub_mul_star_pos hzb (ball_subset_closedBall (hξ_ball t ht)))
      have hcpow := ((hasDerivAt_id (u t)).cpow_const (c := -(α : ℂ)) hslit).comp t hu_d
      convert hcpow.hasDerivWithinAt using 1
      · rfl
      · dsimp [id]; ring
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star w))‖ ≤ 1 / 2 := fun t ht ↦ by
      have hu_ne : u t ≠ 0 := by
        rw [hu_eq t]; exact Complex.slitPlane_ne_zero
          (Or.inl (re_one_sub_mul_star_pos hzb (ball_subset_closedBall (hξ_ball t ht))))
      rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le,
        Complex.norm_cpow_of_ne_zero hu_ne]
      have hre : (-(α : ℂ) - 1).re = -α - 1 := by simp
      have him : (-(α : ℂ) - 1).im = 0 := by simp
      simp only [hre, him, mul_zero, Real.exp_zero, div_one]
      rw [hu_eq t]
      have hlo : 1 / 2 ≤ ‖1 - z * star (ξ t)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (z * star (ξ t))
        rw [norm_one] at h1
        have h2 : ‖z * star (ξ t)‖ ≤ r₀ := by
          dsimp [ξ]; rw [norm_mul, map_mul, Complex.conj_ofReal, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1, Complex.norm_conj]
          calc ‖z‖ * (t * ‖w‖) ≤ ‖z‖ * (1 * ‖w‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w))
                  (norm_nonneg z)
            _ = ‖z * star w‖ := by rw [one_mul, norm_mul, norm_star]
            _ ≤ r₀ := hzw
        have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
        linarith
      have hrpow_le : ‖1 - z * star (ξ t)‖ ^ (-α - 1) ≤ (2 : ℝ) ^ (α + 1) := by
        refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo (by linarith)).trans_eq ?_
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
      have hr₀_α : r₀ ≤ 1 / (4 * (2 : ℝ) ^ (α + 1) * α) :=
        (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) (by
          have := le_max_left α 1; gcongr))
      calc α * ‖1 - z * star (ξ t)‖ ^ (-α - 1) * ‖z * star w‖
          ≤ α * (2 : ℝ) ^ (α + 1) * (1 / (4 * (2 : ℝ) ^ (α + 1) * α)) := by
            gcongr; exact hzw.trans hr₀_α
        _ = 1 / 4 := by field_simp
        _ ≤ 1 / 2 := by norm_num
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hφ0 : φ 0 = 1 := by simp [φ, u, Complex.one_cpow]
    have hφ1 : φ 1 = hardyKernel α z w := by simp [φ, u, hardyKernel_eq_cpow_neg]
    rw [hφ0, hφ1, norm_sub_rev, zero_sub, norm_neg, Real.norm_of_nonneg zero_le_one,
      mul_one] at hmvt
    exact hmvt
  have hdecomp : hardyKernelOp α (fun w ↦ (g w : ℂ)) z =
      ((∫ w, g w ∂diskArea : ℝ) : ℂ) +
        ∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hzb).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ)) diskArea := Complex.ofRealCLM.integrable_comp hg_int
    have hsub_eq : ∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea =
        ∫ w, ((g w : ℂ) * hardyKernel α z w - (g w : ℂ)) ∂diskArea :=
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
    rw [hardyKernelOp_def, hsub_eq, integral_sub h1 h2, integral_complex_ofReal]; ring
  have hg_ae_nn : 0 ≤ᵐ[diskArea] g := ae_mem_ball_diskArea.mono hg_nn
  have hint_nn : 0 ≤ ∫ w, g w ∂diskArea := integral_nonneg_of_ae hg_ae_nn
  have herr_le : ‖∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea‖ ≤
      (1 / 2) * ∫ w, g w ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hzb).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ)) diskArea := Complex.ofRealCLM.integrable_comp hg_int
    have hint_diff : Integrable (fun w ↦ (g w : ℂ) * (hardyKernel α z w - 1)) diskArea :=
      (h1.sub h2).congr (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hint_diff.norm (hg_int.const_mul _)
      (ae_mem_ball_diskArea.mono fun w hw ↦ ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn w hw), mul_comm (g w)]
    exact mul_le_mul_of_nonneg_right (hker_diff w hw) (hg_nn w hw)
  rw [hdecomp]
  have htri := norm_sub_norm_le (((∫ w, g w ∂diskArea : ℝ) : ℂ))
    (-∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea)
  rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hint_nn] at htri
  linarith

/-- **Unconditional necessity (without doubling or reverse doubling)**: if `0 < α`,
`p.HolderConjugate p'`, `IsDiskWeight ω`, and `IsBoundedHardyKernelOp α p ω`, then:
1. the dual weight `dualDiskWeight p' ω` is `diskArea`-integrable (hence `IsDiskWeight`), and
2. there exist `d ≥ 3`, `θ₀ ∈ (0, 1]`, and `C₂ ≥ 0` such that the shifted-box inequality
   `|Q_{a + d·len, len}|_ω · |Q_{a, len}|_σ^{p - 1} ≤ C₂ · |Q_{a, len}|^{pα/2}`
   holds for all `a ∈ ℝ` and `0 < len ≤ θ₀`. -/
theorem integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp {α p p' : ℝ}
    (hα : 0 < α) (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (hbd : IsBoundedHardyKernelOp α p ω) :
    Integrable (dualDiskWeight p' ω) diskArea ∧
      ∃ (d : ℕ) (θ₀ C₂ : ℝ), 3 ≤ d ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 ≤ C₂ ∧
        ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
          weightedDiskMeasure ω (carlesonSquare (a + (d : ℝ) * len) len) *
            (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
              ENNReal.ofReal C₂ * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
  have hp0 : 0 < p := hp.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set σ : ℂ → ℝ := dualDiskWeight p' ω
  have hσ_meas : Measurable σ := measurable_dualDiskWeight hω.measurable
  have hσ_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < σ z := fun _ hz ↦ dualDiskWeight_pos hω.forall_pos hz
  obtain ⟨A, hA0, hA_spec⟩ := isBoundedWeightedHardyKernelOp_iff.mp
    ((isBoundedHardyKernelOp_iff_weighted hp hω).mp hbd)
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω
  have hσ_int : Integrable σ diskArea := by
    obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, c₀, hc₀_pos, hball⟩ :=
      hardyKernelOp_ball_lowerBound_of_small_radius hα
    have hω_r₀_pos : 0 < (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal := by
      refine ENNReal.toReal_pos
        (weightedDiskMeasure_pos_of_diskArea_pos hω.measurable hω.forall_pos ?_).ne'
        (measure_ne_top _ _)
      rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr (ball_subset_ball hr₀_lt.le), Complex.volume_ball,
        ← ENNReal.ofReal_pow hr₀_pos.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
      positivity
    let gN : ℕ → ℂ → ℝ := fun N ↦ (ball (0 : ℂ) 1).indicator (fun w ↦ min (σ w) ((N : ℝ) + 1))
    let fN : ℕ → ℂ → ℂ := fun N w ↦ (((σ w)⁻¹ * gN N w : ℝ) : ℂ)
    have hgN_meas : ∀ N, Measurable (gN N) := fun N ↦
      (hσ_meas.min measurable_const).indicator isOpen_ball.measurableSet
    have hgN_nn : ∀ N w, 0 ≤ gN N w := fun N w ↦ by
      dsimp [gN]; by_cases hw : w ∈ ball (0 : ℂ) 1
      · simp only [Set.indicator_of_mem hw]; exact le_min (hσ_pos w hw).le (by positivity)
      · simp [hw]
    have hgN_le_σ : ∀ N, ∀ w ∈ ball (0 : ℂ) 1, gN N w ≤ σ w := fun N w hw ↦ by
      simp [gN, hw]
    have hgN_int : ∀ N, Integrable (gN N) diskArea := fun N ↦
      Integrable.of_bound (hgN_meas N).aestronglyMeasurable ((N : ℝ) + 1)
        (Filter.Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (hgN_nn N w)]; dsimp [gN]
          by_cases hw : w ∈ ball (0 : ℂ) 1
          · simp only [Set.indicator_of_mem hw]; exact min_le_right _ _
          · simp only [Set.indicator_of_notMem hw]; positivity)
    have hgN_pos : ∀ N, 0 < ∫ w, gN N w ∂diskArea := fun N ↦ by
      rw [integral_pos_iff_support_of_nonneg (hgN_nn N) (hgN_int N)]
      have hsub : ball (0 : ℂ) 1 ⊆ Function.support (gN N) := fun w hw ↦ by
        simp only [Function.mem_support, ne_eq, gN, Set.indicator_of_mem hw]
        exact (lt_min (hσ_pos w hw) (by positivity)).ne'
      exact lt_of_lt_of_le (by rw [diskArea_ball]; exact one_pos) (measure_mono hsub)
    let M₀ : ℝ := (2 * A / c₀) ^ (p / (p - 1)) *
      (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ^ (-(1 / (p - 1)))
    have hIN_le : ∀ N, ∫ w, gN N w ∂diskArea ≤ M₀ := fun N ↦ by
      set IN : ℝ := ∫ w, gN N w ∂diskArea
      have hIN_pos : 0 < IN := hgN_pos N
      have hfN_meas : Measurable (fN N) :=
        Complex.measurable_ofReal.comp (hσ_meas.inv.mul (hgN_meas N))
      have hfN_bd : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (σ w)⁻¹ * gN N w ∧ (σ w)⁻¹ * gN N w ≤ 1 :=
        fun w hw ↦ ⟨mul_nonneg (inv_nonneg.mpr (hσ_pos w hw).le) (hgN_nn N w), by
          rw [inv_mul_le_iff₀ (hσ_pos w hw), mul_one]; exact hgN_le_σ N w hw⟩
      have hfN_lint : ∫⁻ w, ‖fN N w‖ₑ ^ p ∂weightedDiskMeasure σ ≤ ENNReal.ofReal IN := by
        rw [weightedDiskMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
          hσ_meas.ennreal_ofReal.aemeasurable (hfN_meas.eNorm.pow_const p).aemeasurable,
          show IN = ∫ w, gN N w ∂diskArea from rfl,
          ofReal_integral_eq_lintegral_ofReal (hgN_int N)
            (Filter.Eventually.of_forall (hgN_nn N))]
        refine lintegral_mono_ae (ae_mem_ball_diskArea.mono fun w hw ↦ ?_)
        obtain ⟨hlo, hhi⟩ := hfN_bd w hw
        have hnorm : ‖fN N w‖ = (σ w)⁻¹ * gN N w := by
          dsimp [fN]; rw [Complex.norm_real, Real.norm_of_nonneg hlo]
        rw [Pi.mul_apply, ← ofReal_norm, hnorm,
          ENNReal.ofReal_rpow_of_nonneg hlo hp0.le,
          ← ENNReal.ofReal_mul (hσ_pos w hw).le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc σ w * ((σ w)⁻¹ * gN N w) ^ p
            ≤ σ w * ((σ w)⁻¹ * gN N w) ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hlo hhi zero_le_one
                hp.lt.le) (hσ_pos w hw).le
          _ = gN N w := by
              rw [Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ (hσ_pos w hw).ne', one_mul]
      have hfN_lp : MemLp (fN N) (ENNReal.ofReal p) (weightedDiskMeasure σ) := by
        refine memLp_iff.mpr ?_
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
          hfN_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (hfN_lint.trans_lt ENNReal.ofReal_lt_top).ne
      have heLp_pow : (eLpNorm (fN N) (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p ≤
          ENNReal.ofReal IN := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
          hfN_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        exact hfN_lint
      let γ : ℝ := (c₀ / 2) * IN
      have hγ_pos : 0 < γ := by dsimp [γ]; positivity
      have hweak := weakType_weightedHardyKernelOp hp0 hA0 hA_spec hfN_lp hγ_pos
      have hball_sub : ball (0 : ℂ) r₀ ⊆ {z | γ < ‖weightedHardyKernelOp α σ (fN N) z‖} :=
        fun z hz ↦ by
          have hop_eq : weightedHardyKernelOp α σ (fN N) z =
              hardyKernelOp α (fun w ↦ (gN N w : ℂ)) z := by
            rw [weightedHardyKernelOp_eq_hardyKernelOp_mul]
            refine hardyKernelOp_congr_ae (ae_mem_ball_diskArea.mono fun w hw ↦ ?_) z
            dsimp [fN]
            rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (hσ_pos w hw).ne', one_mul]
          change γ < ‖weightedHardyKernelOp α σ (fN N) z‖; rw [hop_eq]
          have hlo := hball (hgN_int N) (fun w hw ↦ hgN_nn N w) z hz
          dsimp [γ]; nlinarith
      have hmeas_le : ENNReal.ofReal (γ ^ p) * weightedDiskMeasure ω (ball (0 : ℂ) r₀) ≤
          ENNReal.ofReal (A ^ p) * ENNReal.ofReal IN :=
        ((mul_le_mul_right (measure_mono hball_sub) _).trans hweak).trans
          (mul_le_mul_right heLp_pow _)
      have hreal_le : γ ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ≤ A ^ p * IN := by
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top) hmeas_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hIN_pos.le] at htr
      have hIN_pow : IN ^ (p - 1) * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ≤
          (2 * A / c₀) ^ p := by
        have h1 : ((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
            (IN ^ (p - 1) * IN) ≤ A ^ p * IN := by
          have hp_split : IN ^ (p - 1) * IN = IN ^ p := by
            rw [← Real.rpow_add_one hIN_pos.ne', sub_add_cancel]
          calc ((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
                (IN ^ (p - 1) * IN)
              = ((c₀ / 2) * IN) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal := by
                  rw [hp_split, Real.mul_rpow (by positivity) hIN_pos.le]; ring
            _ ≤ A ^ p * IN := hreal_le
        have h2 : ((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
            IN ^ (p - 1) ≤ A ^ p :=
          le_of_mul_le_mul_right (by linarith) hIN_pos
        calc IN ^ (p - 1) * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal
            = (((c₀ / 2) ^ p)⁻¹) *
                (((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
                  IN ^ (p - 1)) := by
                field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < c₀ / 2) p).ne']
          _ ≤ (((c₀ / 2) ^ p)⁻¹) * A ^ p := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * A / c₀) ^ p := by
                rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) hA0]
                congr 1; field_simp
      have hIN_rpow : IN ^ (p - 1) ≤
          (2 * A / c₀) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ^ (-1 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hIN_pow (inv_nonneg.mpr hω_r₀_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hω_r₀_pos.ne', mul_one, ← Real.rpow_neg_one] at hm
      have hr := Real.rpow_le_rpow (by positivity) hIN_rpow (one_div_nonneg.mpr hp1.le)
      rwa [← Real.rpow_mul hIN_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul ENNReal.toReal_nonneg,
        show p * (1 / (p - 1)) = p / (p - 1) by ring,
        show (-1 : ℝ) * (1 / (p - 1)) = -(1 / (p - 1)) by ring] at hr
    have hlint_σ : ∫⁻ w, ENNReal.ofReal (σ w) ∂diskArea ≤ ENNReal.ofReal M₀ := by
      have hmono : Monotone (fun N w ↦ ENNReal.ofReal (gN N w)) := fun m n hmn w ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [gN]; by_cases hw : w ∈ ball (0 : ℂ) 1
        · simp only [Set.indicator_of_mem hw]
          exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hmn 1)
        · simp [hw]
      have hsup : (fun w ↦ ⨆ N, ENNReal.ofReal (gN N w)) =ᵐ[diskArea]
          fun w ↦ ENNReal.ofReal (σ w) := ae_mem_ball_diskArea.mono fun w hw ↦ by
        refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hgN_le_σ N w hw)) ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (σ w)
        refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
        simp only [gN, Set.indicator_of_mem hw, le_min_iff, le_rfl, true_and]; linarith
      rw [← lintegral_congr_ae hsup,
        lintegral_iSup (fun N ↦ (hgN_meas N).ennreal_ofReal) hmono]
      refine iSup_le fun N ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hgN_int N)
        (Filter.Eventually.of_forall (hgN_nn N))]
      exact ENNReal.ofReal_le_ofReal (hIN_le N)
    exact ⟨hσ_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_mem_ball_diskArea.mono fun _ hw ↦ (hσ_pos _ hw).le)).mpr
      (hlint_σ.trans_lt ENNReal.ofReal_lt_top)⟩
  have hσ_wt : IsDiskWeight σ := hω.dualDiskWeight hσ_int
  obtain ⟨d, θ₀, C₁, hd, hθ₀_pos, hθ₀_le, hC₁_pos, hbox⟩ := hardyKernelOp_lowerBound_shiftedBox hα
  refine ⟨hσ_int, d, θ₀, (2 * A / C₁) ^ p, hd, hθ₀_pos, hθ₀_le, by positivity,
    fun a len hlen0 hlen_hi ↦ ?_⟩
  have hlen1 : len ≤ 1 := hlen_hi.trans hθ₀_le
  have hAI_pos : 0 < (diskArea (carlesonSquare a len)).toReal :=
    ENNReal.toReal_pos (diskArea_carlesonSquare_pos hlen0 hlen1).ne' (measure_ne_top _ _)
  simpa [ENNReal.ofReal_toReal (measure_ne_top diskArea _)] using
    weakType_box_testing hp hω hσ_wt hA0 hA_spec measurableSet_carlesonSquare
      carlesonSquare_subset_ball hC₁_pos hAI_pos (hbox a len hlen0 hlen_hi)

/-! ### 3. Unconditional same-box necessity (two-way testing and angular-median split) -/

private lemma sameBox_le_of_two_le_alpha {α p p' : ℝ} (hα : 2 ≤ α) (hp : p.HolderConjugate p')
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) (hσ_wt : IsDiskWeight (dualDiskWeight p' ω))
    (hbd : IsBoundedHardyKernelOp α p ω) :
    ∃ (θ₀ M_small : ℝ), 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 ≤ M_small ∧
      ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
        weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
            ENNReal.ofReal M_small * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
  have hα0 : 0 < α := by linarith
  have hp0 : 0 < p := hp.pos
  obtain ⟨A, hA0, hA_spec⟩ := isBoundedWeightedHardyKernelOp_iff.mp
    ((isBoundedHardyKernelOp_iff_weighted hp hω).mp hbd)
  obtain ⟨d, θ₀, C₁, _, hθ₀_pos, hθ₀_le, hC₁_pos, hbox⟩ :=
    hardyKernelOp_lowerBound_shiftedBox_twoWay hα0
  let C₂ : ℝ := (2 * A / C₁) ^ p
  refine ⟨θ₀, C₂ ^ 2, hθ₀_pos, hθ₀_le, by positivity, fun a len hlen0 hlen_hi ↦ ?_⟩
  have hlen1 : len ≤ 1 := hlen_hi.trans hθ₀_le
  set QI : Set ℂ := carlesonSquare a len
  set QJ : Set ℂ := carlesonSquare (a + (d : ℝ) * len) len
  let boxTerm : Set ℂ → ℝ≥0∞ := fun S ↦
    weightedDiskMeasure ω S * (weightedDiskMeasure (dualDiskWeight p' ω) S) ^ (p - 1)
  change boxTerm QI ≤ ENNReal.ofReal (C₂ ^ 2) * (diskArea QI) ^ (p * α / 2)
  have hAI_pos : 0 < (diskArea QI).toReal :=
    ENNReal.toReal_pos (diskArea_carlesonSquare_pos hlen0 hlen1).ne' (measure_ne_top _ _)
  have hAI_eq_AJ : diskArea QJ = diskArea QI := by
    dsimp [QJ, QI]
    rw [diskArea_carlesonSquare hlen0.le hlen1, diskArea_carlesonSquare hlen0.le hlen1]
  have h1 := weakType_box_testing hp hω hσ_wt hA0 hA_spec
    measurableSet_carlesonSquare carlesonSquare_subset_ball hC₁_pos hAI_pos
    (Q_dst := QJ) (fun hg_int hg_nn hg_supp z hz ↦
      hbox a (a + (d : ℝ) * len) len (Or.inl rfl) hlen0 hlen_hi hg_int hg_nn hg_supp z hz)
  have h2 := weakType_box_testing hp hω hσ_wt hA0 hA_spec
    measurableSet_carlesonSquare carlesonSquare_subset_ball hC₁_pos
    (by rw [hAI_eq_AJ]; exact hAI_pos)
    (Q_src := QJ) (Q_dst := QI) (fun hg_int hg_nn hg_supp z hz ↦
      hbox (a + (d : ℝ) * len) a len (Or.inr rfl) hlen0 hlen_hi hg_int hg_nn hg_supp z hz)
  rw [ENNReal.ofReal_toReal (measure_ne_top diskArea QI)] at h1
  rw [hAI_eq_AJ, ENNReal.ofReal_toReal (measure_ne_top diskArea QI)] at h2
  have hQ_pos : 0 < diskArea QI := diskArea_carlesonSquare_pos hlen0 hlen1
  have hQ_ne_top : diskArea QI ≠ ∞ := measure_ne_top _ _
  have hQ_le_one : diskArea QI ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hexp_le : (diskArea QI) ^ (p * α / 2) * (diskArea QI) ^ (p * α / 2) ≤
      (diskArea QI) ^ (p * α / 2) * (diskArea QI) ^ p := by
    rw [← ENNReal.rpow_add _ _ hQ_pos.ne' hQ_ne_top, ← ENNReal.rpow_add _ _ hQ_pos.ne' hQ_ne_top]
    exact ENNReal.rpow_le_rpow_of_exponent_ge hQ_le_one (by nlinarith)
  have hprod : boxTerm QI * boxTerm QJ ≤
      (ENNReal.ofReal (C₂ ^ 2) * (diskArea QI) ^ (p * α / 2)) * (diskArea QI) ^ p := by
    calc boxTerm QI * boxTerm QJ
        = (weightedDiskMeasure ω QJ *
              (weightedDiskMeasure (dualDiskWeight p' ω) QI) ^ (p - 1)) *
            (weightedDiskMeasure ω QI *
              (weightedDiskMeasure (dualDiskWeight p' ω) QJ) ^ (p - 1)) := by
              dsimp [boxTerm]; ring
      _ ≤ (ENNReal.ofReal C₂ * (diskArea QI) ^ (p * α / 2)) *
            (ENNReal.ofReal C₂ * (diskArea QI) ^ (p * α / 2)) := mul_le_mul' h1 h2
      _ = (ENNReal.ofReal C₂ * ENNReal.ofReal C₂) *
            ((diskArea QI) ^ (p * α / 2) * (diskArea QI) ^ (p * α / 2)) := by ring
      _ ≤ ENNReal.ofReal (C₂ ^ 2) * ((diskArea QI) ^ (p * α / 2) * (diskArea QI) ^ p) := by
            rw [← ENNReal.ofReal_mul (by positivity), sq]; exact mul_le_mul_right hexp_le _
      _ = (ENNReal.ofReal (C₂ ^ 2) * (diskArea QI) ^ (p * α / 2)) * (diskArea QI) ^ p := by ring
  have hholder : (diskArea QI) ^ p ≤ boxTerm QJ := by
    rw [← hAI_eq_AJ]
    exact diskArea_carlesonSquare_rpow_le_weightedDiskMeasure_mul_dual hp hω (a + (d : ℝ) * len) len
  have hpow_pos : (diskArea QI) ^ p ≠ 0 := (ENNReal.rpow_pos hQ_pos hQ_ne_top).ne'
  have hpow_ne_top : (diskArea QI) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hQ_pos.ne' hQ_ne_top
  have hmul_inv := mul_le_mul_left ((mul_le_mul_right hholder _).trans hprod) ((diskArea QI) ^ p)⁻¹
  rwa [mul_assoc, ENNReal.mul_inv_cancel hpow_pos hpow_ne_top, mul_one,
    mul_assoc, ENNReal.mul_inv_cancel hpow_pos hpow_ne_top, mul_one] at hmul_inv

/-- **Unconditional necessity of `[\omega]_{p,\alpha} < \infty` (Remark 1.1, "only if" part)**:
if `0 < α`, `p.HolderConjugate p'`, `IsDiskWeight ω`, and `IsBoundedHardyKernelOp α p ω`
(without requiring doubling or reverse doubling), then `hardyKernelWeightChar p p' α ω < ∞`. -/
theorem hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp {α p p' : ℝ} (hα : 0 < α)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (hbd : IsBoundedHardyKernelOp α p ω) :
    hardyKernelWeightChar p p' α ω < ∞ := by
  have hp0 : 0 < p := hp.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  obtain ⟨hσ_int, _⟩ :=
    integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp hα hp hω hbd
  have hσ_wt : IsDiskWeight (dualDiskWeight p' ω) := hω.dualDiskWeight hσ_int
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω
  have _ : IsFiniteMeasure (weightedDiskMeasure (dualDiskWeight p' ω)) :=
    isFiniteMeasure_weightedDiskMeasure hσ_wt
  obtain ⟨θ₀, M_small, hθ₀_pos, _, _, hsmall⟩ :
      ∃ (θ₀ M_small : ℝ), 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 ≤ M_small ∧
        ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
          weightedDiskMeasure ω (carlesonSquare a len) *
            (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
              ENNReal.ofReal M_small * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
    rcases lt_or_ge α 2 with hα2 | hα2
    · exact sameBox_le_of_lt_two_alpha hα hα2 hp hω hσ_wt hbd
    · exact sameBox_le_of_two_le_alpha hα2 hp hω hσ_wt hbd
  let M_large : ℝ := (weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
    (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1) *
    (θ₀ ^ 2) ^ (-(p * α / 2))
  let M : ℝ := max M_small M_large
  refine lt_of_le_of_lt (hardyKernelWeightChar_le_iff.mpr fun a len hlen0 hlen1 ↦ ?_)
    (ENNReal.ofReal_lt_top (r := M))
  rcases le_or_gt len θ₀ with hlen_sm | hlen_lg
  · exact (hsmall a len hlen0 hlen_sm).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left M_small M_large)) _)
  · have hω_le : weightedDiskMeasure ω (carlesonSquare a len) ≤
        ENNReal.ofReal (weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal :=
      (measure_mono carlesonSquare_subset_ball).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hσ_le : (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
        ENNReal.ofReal ((weightedDiskMeasure (dualDiskWeight p' ω)
          (ball (0 : ℂ) 1)).toReal ^ (p - 1)) := by
      have hm : weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len) ≤
          ENNReal.ofReal (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal :=
        (measure_mono carlesonSquare_subset_ball).trans_eq
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      exact (ENNReal.rpow_le_rpow hm hp1.le).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp1.le)
    have harea_lo : ENNReal.ofReal (θ₀ ^ 2) ≤ diskArea (carlesonSquare a len) := by
      obtain ⟨hlo, _⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le (a := a) hlen0.le hlen1
      rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea (carlesonSquare a len))]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ hθ₀_pos.le hlen0.le).mpr hlen_lg.le |>.trans hlo)
    have harea_pow : ENNReal.ofReal ((θ₀ ^ 2) ^ (p * α / 2)) ≤
        (diskArea (carlesonSquare a len)) ^ (p * α / 2) :=
      (ENNReal.ofReal_rpow_of_pos (by positivity)).symm.trans_le
        (ENNReal.rpow_le_rpow harea_lo (mul_nonneg (mul_nonneg hp0.le hα.le) (by norm_num)))
    have hprod_le : weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
        ENNReal.ofReal ((weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
          (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]; exact mul_le_mul' hω_le hσ_le
    have hθ_inv : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
        (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
            ENNReal.ofReal ((θ₀ ^ 2) ^ (p * α / 2)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
                neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
              (diskArea (carlesonSquare a len)) ^ (p * α / 2) := mul_le_mul_right harea_pow _
    calc weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1)
        ≤ ENNReal.ofReal ((weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
            (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1)) *
            1 := by rwa [mul_one]
      _ ≤ ENNReal.ofReal ((weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
            (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1)) *
            (ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
              (diskArea (carlesonSquare a len)) ^ (p * α / 2)) := mul_le_mul_right hθ_inv _
      _ = ENNReal.ofReal M_large * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal M * (diskArea (carlesonSquare a len)) ^ (p * α / 2) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Papers.arxiv_2504_09992
