module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sui Huang, Xin Hu, "Toeplitz Operators on
   Fock Space $F_{\alpha}^{\infty}$", arXiv:2502.09983v1, https://arxiv.org/abs/2502.09983.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.BerezinBMO

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Zhu's Fixed-Radius Fock-Space $\mathrm{BMO}^1$ and Gaussian / Berezin Transforms

This module formalizes Zhu's fixed-radius Fock-space $\mathrm{BMO}^1$ on $\mathbb{C}$ (Zhu [1],
Section 3.4, cited in `main.tex:159, 543`), proves that its finiteness is independent of the fixed
ball radius `r > 0` and strictly generalizes classical $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$
(`TauCeti.MemBMO`), and establishes the Gaussian oscillation bound, condition $(\mathrm{I}_1)$,
$L^\infty$ invariance across scales and modulus, and $C_0(\mathbb{C})$ scale invariance (Lemma 1.5)
for all symbols in `MemFockBMO`.

## Main declarations

- `Papers.arxiv_2502_09983.fockBMOSeminorm`, `Papers.arxiv_2502_09983.MemFockBMOOn`,
  `Papers.arxiv_2502_09983.MemFockBMO`
- `Papers.arxiv_2502_09983.MemFockBMO.of_memBMO`,
  `Papers.arxiv_2502_09983.memFockBMOOn_iff_memFockBMO`,
  `Papers.arxiv_2502_09983.memFockBMO_re_and_not_memBMO`
- `Papers.arxiv_2502_09983.memFockBMO_ofReal_norm_of_memFockBMO`,
  `Papers.arxiv_2502_09983.exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO`,
  `Papers.arxiv_2502_09983.hasGaussianHeat_of_memFockBMO`,
  `Papers.arxiv_2502_09983.satisfiesConditionI1_of_memFockBMO`,
  `Papers.arxiv_2502_09983.continuous_gaussianHeatTransform_of_memFockBMO`,
  `Papers.arxiv_2502_09983.continuous_berezinFun_of_memFockBMO`,
  `Papers.arxiv_2502_09983.exists_gaussianHeat_oscillation_bound_of_memFockBMO`,
  `Papers.arxiv_2502_09983.memLp_top_berezinFun_iff_of_memFockBMO`,
  `Papers.arxiv_2502_09983.memLp_top_berezinFun_iff_norm_of_memFockBMO`,
  `Papers.arxiv_2502_09983.tendsto_cocompact_berezinFun_iff_of_memFockBMO`
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace Papers.arxiv_2502_09983

/-! ### 1. Fixed-Radius Fock-Space $\mathrm{BMO}^1$ Definition and Radius Independence -/

/-- Fixed-radius `L¹` mean-oscillation seminorm on `ℂ` at radius `r`:
`⨆ z : ℂ, ⨍⁻ y in ball z r, ‖f y - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume`. -/
@[expose] def fockBMOSeminorm (r : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z : ℂ, ⨍⁻ y in ball z r, ‖f y - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume

/-- Definitional unfolding of `fockBMOSeminorm`. -/
theorem fockBMOSeminorm_def (r : ℝ) (f : ℂ → ℂ) :
    fockBMOSeminorm r f =
      ⨆ z : ℂ, ⨍⁻ y in ball z r, ‖f y - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume := rfl

/-- Pointwise evaluation of `fockBMOSeminorm`. -/
theorem setLAverage_enorm_sub_setAverage_le_fockBMOSeminorm (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    (⨍⁻ y in ball z r, ‖f y - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume) ≤ fockBMOSeminorm r f :=
  le_iSup (fun c : ℂ ↦ ⨍⁻ y in ball c r, ‖f y - ⨍ ζ in ball c r, f ζ‖ₑ ∂volume) z

/-- Fixed-radius Fock-space `BMO^1` membership at radius `r`: `f` is locally integrable on `ℂ`
and has finite mean oscillation over balls of radius `r`. -/
@[expose] def MemFockBMOOn (r : ℝ) (f : ℂ → ℂ) : Prop :=
  LocallyIntegrable f volume ∧ fockBMOSeminorm r f < ∞

/-- Definitional unfolding of `MemFockBMOOn`. -/
theorem memFockBMOOn_def (r : ℝ) (f : ℂ → ℂ) :
    MemFockBMOOn r f ↔ LocallyIntegrable f volume ∧ fockBMOSeminorm r f < ∞ := Iff.rfl

/-- Zhu's Fock-space `BMO^1` space (`main.tex:158-160, 539-611`, Zhu [1] Section 3.4):
functions in `L¹_loc(ℂ, dA)` with bounded unit-ball mean oscillation.
By `memFockBMOOn_iff_memFockBMO`, this coincides with `MemFockBMOOn r` for every `r > 0`. -/
@[expose] def MemFockBMO (f : ℂ → ℂ) : Prop :=
  MemFockBMOOn 1 f

/-- Definitional unfolding of `MemFockBMO`. -/
theorem memFockBMO_def (f : ℂ → ℂ) :
    MemFockBMO f ↔ LocallyIntegrable f volume ∧ fockBMOSeminorm 1 f < ∞ := Iff.rfl

theorem MemFockBMO.locallyIntegrable {f : ℂ → ℂ} (hf : MemFockBMO f) :
    LocallyIntegrable f volume := hf.1

theorem MemFockBMO.fockBMOSeminorm_lt_top {f : ℂ → ℂ} (hf : MemFockBMO f) :
    fockBMOSeminorm 1 f < ∞ := hf.2

theorem MemFockBMO.fockBMOSeminorm_ne_top {f : ℂ → ℂ} (hf : MemFockBMO f) :
    fockBMOSeminorm 1 f ≠ ∞ := hf.2.ne

/-- Every function in classical `BMO(ℂ, dA)` (`TauCeti.MemBMO`) belongs to `MemFockBMO`. -/
theorem MemFockBMO.of_memBMO {f : ℂ → ℂ} (hf : TauCeti.MemBMO f volume) : MemFockBMO f := by
  refine ⟨hf.locallyIntegrable, lt_of_le_of_lt ?_ hf.bmoSeminorm_lt_top⟩
  exact iSup_le fun z ↦ TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f volume z 1

private lemma volume_ball_complex_eq (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball z r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [Complex.volume_ball z r, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hr, ENNReal.ofReal_mul Real.pi_nonneg, mul_comm]

private lemma enorm_setAverage_ball_sub_of_dist_le {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) {u v : ℂ} (huv : dist u v ≤ r) :
    ‖(⨍ ζ in ball u r, f ζ) - ⨍ ζ in ball v r, f ζ‖ₑ ≤ 8 * fockBMOSeminorm r f := by
  let m : ℂ := (u + v) / 2
  let A : Set ℂ := ball m (r / 2)
  have hAu : A ⊆ ball u r := fun y hy ↦ by
    have hm : dist m u = dist u v / 2 := by
      rw [dist_eq_norm, dist_eq_norm, show m - u = (v - u) / 2 by dsimp [m]; ring,
        norm_div, Complex.norm_ofNat, norm_sub_rev]
    calc dist y u ≤ dist y m + dist m u := dist_triangle y m u
      _ < r / 2 + dist u v / 2 := add_lt_add_of_lt_of_le (mem_ball.mp hy) (le_of_eq hm)
      _ ≤ r / 2 + r / 2 := by linarith
      _ = r := add_halves r
  have hAv : A ⊆ ball v r := fun y hy ↦ by
    have hm : dist m v = dist u v / 2 := by
      rw [dist_eq_norm, dist_eq_norm, show m - v = (u - v) / 2 by dsimp [m]; ring,
        norm_div, Complex.norm_ofNat]
    calc dist y v ≤ dist y m + dist m v := dist_triangle y m v
      _ < r / 2 + dist u v / 2 := add_lt_add_of_lt_of_le (mem_ball.mp hy) (le_of_eq hm)
      _ ≤ r / 2 + r / 2 := by linarith
      _ = r := add_halves r
  have hA0 : volume A ≠ 0 := (measure_ball_pos volume m (half_pos hr)).ne'
  have hAtop : volume A ≠ ∞ := measure_ball_lt_top.ne
  have hvolA : volume A = ENNReal.ofReal (π * (r / 2) ^ 2) :=
    volume_ball_complex_eq m (half_pos hr).le
  have hvolu : volume (ball u r) = 4 * volume A := by
    rw [volume_ball_complex_eq u hr.le, hvolA, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvolv : volume (ball v r) = 4 * volume A := by
    rw [volume_ball_complex_eq v hr.le, hvolA, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  set fu := ⨍ ζ in ball u r, f ζ
  set fv := ⨍ ζ in ball v r, f ζ
  have hm1 : AEMeasurable (fun y : ℂ ↦ ‖f y - fu‖ₑ) (volume.restrict A) :=
    (hf.sub aestronglyMeasurable_const).restrict.eNorm
  have hm2 : AEMeasurable (fun y : ℂ ↦ ‖f y - fv‖ₑ) (volume.restrict A) :=
    (hf.sub aestronglyMeasurable_const).restrict.eNorm
  have havg_const : ‖fu - fv‖ₑ = ⨍⁻ _y in A, ‖fu - fv‖ₑ ∂volume := by
    rw [setLAverage_const hA0 hAtop]
  have hbound_u : (⨍⁻ y in A, ‖f y - fu‖ₑ ∂volume) ≤ 4 * fockBMOSeminorm r f := by
    simp only [MeasureTheory.setLAverage_eq]
    calc (∫⁻ y in A, ‖f y - fu‖ₑ ∂volume) / volume A
        ≤ (∫⁻ y in ball u r, ‖f y - fu‖ₑ ∂volume) / volume A :=
            ENNReal.div_le_div_right (lintegral_mono_set hAu) _
      _ = 4 * ((∫⁻ y in ball u r, ‖f y - fu‖ₑ ∂volume) / (4 * volume A)) := by
            rw [mul_div_assoc', ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
      _ = 4 * ⨍⁻ y in ball u r, ‖f y - fu‖ₑ ∂volume := by
            rw [← hvolu, MeasureTheory.setLAverage_eq]
      _ ≤ 4 * fockBMOSeminorm r f :=
            mul_le_mul_right (setLAverage_enorm_sub_setAverage_le_fockBMOSeminorm r f u) _
  have hbound_v : (⨍⁻ y in A, ‖f y - fv‖ₑ ∂volume) ≤ 4 * fockBMOSeminorm r f := by
    simp only [MeasureTheory.setLAverage_eq]
    calc (∫⁻ y in A, ‖f y - fv‖ₑ ∂volume) / volume A
        ≤ (∫⁻ y in ball v r, ‖f y - fv‖ₑ ∂volume) / volume A :=
            ENNReal.div_le_div_right (lintegral_mono_set hAv) _
      _ = 4 * ((∫⁻ y in ball v r, ‖f y - fv‖ₑ ∂volume) / (4 * volume A)) := by
            rw [mul_div_assoc', ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
      _ = 4 * ⨍⁻ y in ball v r, ‖f y - fv‖ₑ ∂volume := by
            rw [← hvolv, MeasureTheory.setLAverage_eq]
      _ ≤ 4 * fockBMOSeminorm r f :=
            mul_le_mul_right (setLAverage_enorm_sub_setAverage_le_fockBMOSeminorm r f v) _
  calc ‖fu - fv‖ₑ
      = ⨍⁻ _y in A, ‖fu - fv‖ₑ ∂volume := havg_const
    _ ≤ ⨍⁻ y in A, (‖f y - fu‖ₑ + ‖f y - fv‖ₑ) ∂volume :=
          setLAverage_mono_ae A (.of_forall fun y ↦ by
            have htri : ‖fu - fv‖ₑ ≤ ‖fu - f y‖ₑ + ‖f y - fv‖ₑ := by
              simpa only [sub_add_sub_cancel] using eNorm_add_le (fu - f y) (f y - fv)
            simpa only [eNorm_sub_rev fu (f y)] using htri)
    _ = (⨍⁻ y in A, ‖f y - fu‖ₑ ∂volume) + ⨍⁻ y in A, ‖f y - fv‖ₑ ∂volume := by
          simp only [MeasureTheory.setLAverage_eq]
          rw [lintegral_add_left' hm1, ENNReal.add_div]
    _ ≤ 4 * fockBMOSeminorm r f + 4 * fockBMOSeminorm r f := add_le_add hbound_u hbound_v
    _ = 8 * fockBMOSeminorm r f := by ring

private lemma enorm_setAverage_ball_sub_chain {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) (z w : ℂ) (N : ℕ) (hN : dist z w ≤ (N : ℝ) * r) :
    ‖(⨍ ζ in ball w r, f ζ) - ⨍ ζ in ball z r, f ζ‖ₑ ≤ (N : ℝ≥0∞) * (8 * fockBMOSeminorm r f) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Nat.cast_zero, zero_mul] at hN
    have hzw : z = w := dist_eq_zero.mp (le_antisymm hN dist_nonneg)
    subst hzw; simp
  let c : ℕ → ℂ := fun j ↦ z + (((j : ℝ) / (N : ℝ) : ℝ) : ℂ) * (w - z)
  have hc0 : c 0 = z := by simp [c]
  have hcN : c N = w := by
    have hNN : ((N : ℝ) / (N : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr hN0)
    simp only [c, hNN, Complex.ofReal_one, one_mul]
    abel_nf
  have hstep : ∀ j : ℕ, ‖(⨍ ζ in ball (c (j + 1)) r, f ζ) - ⨍ ζ in ball (c j) r, f ζ‖ₑ ≤
      8 * fockBMOSeminorm r f := fun j ↦ by
    refine enorm_setAverage_ball_sub_of_dist_le hr hf ?_
    rw [dist_eq_norm, show c (j + 1) - c j = ((1 / (N : ℝ) : ℝ) : ℂ) * (w - z) by
      dsimp [c]; push_cast; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]
    simpa [dist_eq_norm, norm_sub_rev, mul_comm] using hN
  have hsum_eq : (⨍ ζ in ball w r, f ζ) - ⨍ ζ in ball z r, f ζ =
      ∑ j ∈ Finset.range N, ((⨍ ζ in ball (c (j + 1)) r, f ζ) - ⨍ ζ in ball (c j) r, f ζ) := by
    rw [Finset.sum_range_sub (fun j ↦ ⨍ ζ in ball (c j) r, f ζ) N, hcN, hc0]
  rw [hsum_eq]
  calc ‖∑ j ∈ Finset.range N, ((⨍ ζ in ball (c (j + 1)) r, f ζ) - ⨍ ζ in ball (c j) r, f ζ)‖ₑ
      ≤ ∑ j ∈ Finset.range N,
          ‖(⨍ ζ in ball (c (j + 1)) r, f ζ) - ⨍ ζ in ball (c j) r, f ζ‖ₑ :=
          eNorm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, (8 * fockBMOSeminorm r f) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (N : ℝ≥0∞) * (8 * fockBMOSeminorm r f) := by simp

private lemma setLIntegral_enorm_sub_ball_le_grid {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume) (z : ℂ) :
    let K : ℕ := Nat.ceil (2 * R / r)
    (∫⁻ w in ball z R, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume) ≤
      ENNReal.ofReal (π * r ^ 2 * ((2 * (K : ℝ) + 1) ^ 2 * (8 * (K : ℝ) + 1))) *
        fockBMOSeminorm r f := by
  intro K
  let s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let S : Finset (ℤ × ℤ) := I ×ˢ I
  let c : ℤ × ℤ → ℂ := fun p ↦ z + ((p.1 : ℝ) * s : ℂ) + ((p.2 : ℝ) * s : ℂ) * Complex.I
  have hcov : ball z R ⊆ ⋃ p : S, ball (c p.1) r := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    let u : ℂ := w - z
    have hure : |u.re| < R := (Complex.abs_re_le_norm u).trans_lt hw
    have huim : |u.im| < R := (Complex.abs_im_le_norm u).trans_lt hw
    have hK_ge : R / s ≤ (K : ℝ) := by
      rw [show R / s = 2 * R / r by dsimp [s]; ring]
      exact Nat.le_ceil _
    have hround_mem : ∀ x : ℝ, |x| < R → round (x / s) ∈ I := fun x hx ↦ by
      have hxs : |x / s| ≤ (K : ℝ) := by
        rw [abs_div, abs_of_pos hs]
        exact (div_le_div_of_nonneg_right hx.le hs.le).trans hK_ge
      have h1 : |x / s - (round (x / s) : ℝ)| ≤ 1 / 2 := abs_sub_round (x / s)
      have h2 : |(round (x / s) : ℝ)| < (K : ℝ) + 1 := by
        have htri : |(round (x / s) : ℝ)| ≤ |x / s| + |x / s - (round (x / s) : ℝ)| := by
          calc |(round (x / s) : ℝ)|
              = |x / s - (x / s - (round (x / s) : ℝ))| := by ring_nf
            _ ≤ |x / s| + |x / s - (round (x / s) : ℝ)| := abs_sub _ _
        linarith
      have hlt : |round (x / s)| < (K : ℤ) + 1 := by exact_mod_cast h2
      have hle : |round (x / s)| ≤ (K : ℤ) := Int.lt_add_one_iff.mp hlt
      exact Finset.mem_Icc.mpr (abs_le.mp hle)
    let p : ℤ × ℤ := (round (u.re / s), round (u.im / s))
    have hpS : p ∈ S := Finset.mem_product.mpr ⟨hround_mem u.re hure, hround_mem u.im huim⟩
    refine mem_iUnion.mpr ⟨⟨p, hpS⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hre : |(w - c p).re| ≤ s / 2 := by
      have h1 : (w - c p).re = s * (u.re / s - (round (u.re / s) : ℝ)) := by
        have hsub : w - c p = ((u.re - (round (u.re / s) : ℝ) * s : ℝ) : ℂ) +
            ((u.im - (round (u.im / s) : ℝ) * s : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> dsimp [c, u, p] <;> simp <;> ring
        rw [hsub]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
          Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.I_re, Complex.sub_im, Complex.mul_im, zero_mul, add_zero, sub_self,
          Complex.I_im, mul_one]
        rw [mul_sub, mul_div_cancel₀ _ hs.ne']; ring
      rw [h1, abs_mul, abs_of_pos hs]
      calc s * |u.re / s - (round (u.re / s) : ℝ)| ≤ s * (1 / 2) :=
            mul_le_mul_of_nonneg_left (abs_sub_round _) hs.le
        _ = s / 2 := by ring
    have him : |(w - c p).im| ≤ s / 2 := by
      have h1 : (w - c p).im = s * (u.im / s - (round (u.im / s) : ℝ)) := by
        have hsub : w - c p = ((u.re - (round (u.re / s) : ℝ) * s : ℝ) : ℂ) +
            ((u.im - (round (u.im / s) : ℝ) * s : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> dsimp [c, u, p] <;> simp <;> ring
        rw [hsub]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
          Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
          Complex.intCast_re, mul_zero, Complex.intCast_im, Complex.ofReal_re, zero_mul,
          add_zero, sub_self, Complex.sub_re, Complex.mul_re, sub_zero, Complex.I_im,
          mul_one, Complex.I_re, zero_add]
        rw [mul_sub, mul_div_cancel₀ _ hs.ne']; ring
      rw [h1, abs_mul, abs_of_pos hs]
      calc s * |u.im / s - (round (u.im / s) : ℝ)| ≤ s * (1 / 2) :=
            mul_le_mul_of_nonneg_left (abs_sub_round _) hs.le
        _ = s / 2 := by ring
    have hsq : ‖w - c p‖ ^ 2 < r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      calc (w - c p).re * (w - c p).re + (w - c p).im * (w - c p).im
          = (w - c p).re ^ 2 + (w - c p).im ^ 2 := by ring
        _ ≤ (s / 2) ^ 2 + (s / 2) ^ 2 := by
            have hre2 : (w - c p).re ^ 2 ≤ (s / 2) ^ 2 :=
              sq_le_sq.mpr (hre.trans (abs_of_nonneg (by positivity)).symm.le)
            have him2 : (w - c p).im ^ 2 ≤ (s / 2) ^ 2 :=
              sq_le_sq.mpr (him.trans (abs_of_nonneg (by positivity)).symm.le)
            linarith
        _ = r ^ 2 / 8 := by dsimp [s]; ring
        _ < r ^ 2 := by nlinarith [sq_pos_of_pos hr]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
  have hpiece : ∀ p ∈ S,
      (∫⁻ w in ball (c p) r, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume) ≤
        ENNReal.ofReal (π * r ^ 2) * (1 + 8 * (K : ℝ≥0∞)) * fockBMOSeminorm r f := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h1_le : |(p.1 : ℝ)| ≤ (K : ℝ) := by
      exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hp1)
    have h2_le : |(p.2 : ℝ)| ≤ (K : ℝ) := by
      exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hp2)
    have hdist : dist z (c p) ≤ (K : ℝ) * r := by
      rw [dist_eq_norm, norm_sub_rev,
        show c p - z = ((p.1 : ℝ) * s : ℂ) + ((p.2 : ℝ) * s : ℂ) * Complex.I by dsimp [c]; ring]
      have hre_cp : (((p.1 : ℝ) * s : ℂ) + ((p.2 : ℝ) * s : ℂ) * Complex.I).re = (p.1 : ℝ) * s := by
        simp [Complex.add_re, Complex.mul_re]
      have him_cp : (((p.1 : ℝ) * s : ℂ) + ((p.2 : ℝ) * s : ℂ) * Complex.I).im = (p.2 : ℝ) * s := by
        simp [Complex.add_im, Complex.mul_im]
      have hnorm_sq : ‖((p.1 : ℝ) * s : ℂ) + ((p.2 : ℝ) * s : ℂ) * Complex.I‖ ^ 2 ≤
          ((K : ℝ) * r) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre_cp, him_cp]
        have hp1sq : (p.1 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
          sq_le_sq.mpr (h1_le.trans (abs_of_nonneg (Nat.cast_nonneg K)).symm.le)
        have hp2sq : (p.2 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
          sq_le_sq.mpr (h2_le.trans (abs_of_nonneg (Nat.cast_nonneg K)).symm.le)
        calc ((p.1 : ℝ) * s) * ((p.1 : ℝ) * s) + ((p.2 : ℝ) * s) * ((p.2 : ℝ) * s)
            = ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * s ^ 2 := by ring
          _ ≤ ((K : ℝ) ^ 2 + (K : ℝ) ^ 2) * s ^ 2 := by gcongr
          _ = ((K : ℝ) * r) ^ 2 / 2 := by dsimp [s]; ring
          _ ≤ ((K : ℝ) * r) ^ 2 := by nlinarith [sq_nonneg ((K : ℝ) * r)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hnorm_sq
    have hchain := enorm_setAverage_ball_sub_chain hr hf z (c p) K hdist
    have hvol : volume (ball (c p) r) = ENNReal.ofReal (π * r ^ 2) :=
      volume_ball_complex_eq (c p) hr.le
    have hball_cp : (∫⁻ w in ball (c p) r, ‖f w - ⨍ ζ in ball (c p) r, f ζ‖ₑ ∂volume) ≤
        ENNReal.ofReal (π * r ^ 2) * fockBMOSeminorm r f := by
      rw [← measure_mul_setLAverage _ (measure_ball_lt_top (x := c p) (r := r)).ne, hvol]
      exact mul_le_mul_right (setLAverage_enorm_sub_setAverage_le_fockBMOSeminorm r f (c p)) _
    have hm_cp : AEMeasurable (fun w : ℂ ↦ ‖f w - ⨍ ζ in ball (c p) r, f ζ‖ₑ)
        (volume.restrict (ball (c p) r)) :=
      (hf.sub aestronglyMeasurable_const).restrict.eNorm
    calc (∫⁻ w in ball (c p) r, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume)
        ≤ ∫⁻ w in ball (c p) r,
            (‖f w - ⨍ ζ in ball (c p) r, f ζ‖ₑ +
              ‖(⨍ ζ in ball (c p) r, f ζ) - ⨍ ζ in ball z r, f ζ‖ₑ) ∂volume :=
            setLIntegral_mono' measurableSet_ball fun w _ ↦ by
              simpa only [sub_add_sub_cancel] using eNorm_add_le
                (f w - ⨍ ζ in ball (c p) r, f ζ)
                ((⨍ ζ in ball (c p) r, f ζ) - ⨍ ζ in ball z r, f ζ)
      _ = (∫⁻ w in ball (c p) r, ‖f w - ⨍ ζ in ball (c p) r, f ζ‖ₑ ∂volume) +
            volume (ball (c p) r) * ‖(⨍ ζ in ball (c p) r, f ζ) - ⨍ ζ in ball z r, f ζ‖ₑ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
      _ ≤ ENNReal.ofReal (π * r ^ 2) * fockBMOSeminorm r f +
            ENNReal.ofReal (π * r ^ 2) * ((K : ℝ≥0∞) * (8 * fockBMOSeminorm r f)) := by
          rw [hvol]; exact add_le_add hball_cp (mul_le_mul_right hchain _)
      _ = ENNReal.ofReal (π * r ^ 2) * (1 + 8 * (K : ℝ≥0∞)) * fockBMOSeminorm r f := by ring
  have hS_card : S.card = (2 * K + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc,
      show ((K : ℤ) + 1 - -(K : ℤ)) = ((2 * K + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast, sq]
  calc (∫⁻ w in ball z R, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume)
      ≤ ∫⁻ w in ⋃ p : S, ball (c p.1) r, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume :=
          lintegral_mono_set hcov
    _ ≤ ∑' p : S, ∫⁻ w in ball (c p.1) r, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume :=
          lintegral_iUnion_le _ _
    _ = ∑ p ∈ S, ∫⁻ w in ball (c p) r, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume := by
          rw [tsum_fintype]
          exact Finset.sum_coe_sort S
            (fun p ↦ ∫⁻ w in ball (c p) r, ‖f w - ⨍ ζ in ball z r, f ζ‖ₑ ∂volume)
    _ ≤ ∑ _p ∈ S, (ENNReal.ofReal (π * r ^ 2) * (1 + 8 * (K : ℝ≥0∞)) * fockBMOSeminorm r f) :=
          Finset.sum_le_sum hpiece
    _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal (π * r ^ 2) * (1 + 8 * (K : ℝ≥0∞)) *
          fockBMOSeminorm r f) := by simp
    _ = ENNReal.ofReal (π * r ^ 2 * ((2 * (K : ℝ) + 1) ^ 2 * (8 * (K : ℝ) + 1))) *
          fockBMOSeminorm r f := by
          have h1 : (2 * (K : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * (K : ℝ) + 1) := by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one,
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
          have h2 : (1 + 8 * (K : ℝ≥0∞)) = ENNReal.ofReal (8 * (K : ℝ) + 1) := by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one,
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one, add_comm]
          have hsq : ((S.card : ℝ≥0∞)) = ENNReal.ofReal ((2 * (K : ℝ) + 1) ^ 2) := by
            rw [hS_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
              ENNReal.ofReal_pow (by positivity), ← h1]
          rw [hsq, h2]
          calc ENNReal.ofReal ((2 * (K : ℝ) + 1) ^ 2) *
                (ENNReal.ofReal (π * r ^ 2) * ENNReal.ofReal (8 * (K : ℝ) + 1) *
                  fockBMOSeminorm r f)
              = (ENNReal.ofReal (π * r ^ 2) *
                  (ENNReal.ofReal ((2 * (K : ℝ) + 1) ^ 2) * ENNReal.ofReal (8 * (K : ℝ) + 1))) *
                  fockBMOSeminorm r f := by ring
            _ = ENNReal.ofReal (π * r ^ 2 * ((2 * (K : ℝ) + 1) ^ 2 * (8 * (K : ℝ) + 1))) *
                  fockBMOSeminorm r f := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- Fixed-radius Fock-space `BMO^1` is independent of the choice of fixed radius `r > 0`:
`MemFockBMOOn r f ↔ MemFockBMO f` (Zhu [1], Section 3.4). -/
theorem memFockBMOOn_iff_memFockBMO {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} :
    MemFockBMOOn r f ↔ MemFockBMO f := by
  have himp : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ → MemFockBMOOn r₁ f → MemFockBMOOn r₂ f := by
    intro r₁ r₂ hr₁ hr₂ ⟨hli, hfin⟩
    let K : ℕ := Nat.ceil (2 * r₂ / r₁)
    let C : ℝ := 2 * ((π * r₁ ^ 2 * ((2 * (K : ℝ) + 1) ^ 2 * (8 * (K : ℝ) + 1))) / (π * r₂ ^ 2))
    refine ⟨hli, (iSup_le fun z ↦ ?_).trans_lt
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)⟩
    · have hvol2 : volume (ball z r₂) = ENNReal.ofReal (π * r₂ ^ 2) :=
        volume_ball_complex_eq z hr₂.le
      have hint : IntegrableOn f (ball z r₂) volume :=
        (LocallyIntegrable.integrableOn_isCompact hli (isCompact_closedBall z r₂)).mono_set
          ball_subset_closedBall
      have htwo : (⨍⁻ y in ball z r₂, ‖f y - ⨍ ζ in ball z r₂, f ζ‖ₑ ∂volume) ≤
          2 * ⨍⁻ y in ball z r₂, ‖f y - ⨍ ζ in ball z r₁, f ζ‖ₑ ∂volume :=
        TauCeti.setLAverage_enorm_sub_setAverage_le hint (⨍ ζ in ball z r₁, f ζ)
      have hgrid := setLIntegral_enorm_sub_ball_le_grid hr₁ hr₂ hli.aestronglyMeasurable z
      dsimp only at hgrid
      calc (⨍⁻ y in ball z r₂, ‖f y - ⨍ ζ in ball z r₂, f ζ‖ₑ ∂volume)
          ≤ 2 * ⨍⁻ y in ball z r₂, ‖f y - ⨍ ζ in ball z r₁, f ζ‖ₑ ∂volume := htwo
        _ = 2 * ((∫⁻ y in ball z r₂, ‖f y - ⨍ ζ in ball z r₁, f ζ‖ₑ ∂volume) /
              volume (ball z r₂)) := by rw [MeasureTheory.setLAverage_eq]
        _ ≤ 2 * ((ENNReal.ofReal (π * r₁ ^ 2 * ((2 * (K : ℝ) + 1) ^ 2 * (8 * (K : ℝ) + 1))) *
              fockBMOSeminorm r₁ f) / volume (ball z r₂)) := by gcongr
        _ = (2 * (ENNReal.ofReal (π * r₁ ^ 2 * ((2 * (K : ℝ) + 1) ^ 2 * (8 * (K : ℝ) + 1))) /
              volume (ball z r₂))) * fockBMOSeminorm r₁ f := by
              simp only [div_eq_mul_inv]; ring
        _ = ENNReal.ofReal C * fockBMOSeminorm r₁ f := by
              dsimp [C]
              rw [hvol2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
                ENNReal.ofReal_div_of_pos (by positivity)]
  exact ⟨himp hr one_pos, himp one_pos hr⟩

/-- Witness of strict generality over `TauCeti.MemBMO`: the Lipschitz function `z ↦ (z.re : ℂ)`
belongs to `MemFockBMO` yet does not belong to classical `BMO(ℂ, dA)` (`TauCeti.MemBMO`). -/
theorem memFockBMO_re_and_not_memBMO :
    let f : ℂ → ℂ := fun z ↦ (z.re : ℂ)
    MemFockBMO f ∧ ¬ TauCeti.MemBMO f volume := by
  intro f
  refine ⟨⟨(Complex.continuous_ofReal.comp Complex.continuous_re).locallyIntegrable, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (iSup_le fun z ↦ ?_) (by norm_num : (2 : ℝ≥0∞) < ∞)
    have hB0 : volume (ball z 1) ≠ 0 := (measure_ball_pos volume z one_pos).ne'
    have hBtop : volume (ball z 1) ≠ ∞ := measure_ball_lt_top.ne
    have hli : IntegrableOn f (ball z 1) volume :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn.integrableOn_compact
        (isCompact_closedBall z 1) |>.mono_set ball_subset_closedBall
    calc (⨍⁻ y in ball z 1, ‖f y - ⨍ ζ in ball z 1, f ζ‖ₑ ∂volume)
        ≤ 2 * ⨍⁻ y in ball z 1, ‖f y - f z‖ₑ ∂volume :=
            TauCeti.setLAverage_enorm_sub_setAverage_le hli (f z)
      _ ≤ 2 * ⨍⁻ _y in ball z 1, (1 : ℝ≥0∞) ∂volume := by
            simp only [MeasureTheory.setLAverage_eq]
            refine mul_le_mul_right (ENNReal.div_le_div_right
              (setLIntegral_mono' (measurableSet_ball : MeasurableSet (ball z 1))
                fun y hy ↦ ?_) _) 2
            have h1 : ‖f y - f z‖ ≤ 1 := by
              rw [show f y - f z = ((y - z).re : ℂ) by simp [f], Complex.norm_real,
                Real.norm_eq_abs]
              exact (Complex.abs_re_le_norm (y - z)).trans (mem_ball_iff_norm.mp hy).le
            simpa only [← ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1
      _ = 2 := by rw [setLAverage_const hB0 hBtop, mul_one]
  · intro hmem
    have hfin : TauCeti.bmoSeminorm f volume < ∞ := hmem.bmoSeminorm_lt_top
    set B : ℝ := (TauCeti.bmoSeminorm f volume).toReal + 1
    let R : ℝ := 64 * B + 64
    have hR : 0 < R := by dsimp [R, B]; positivity
    have hsym : (⨍ ζ in ball (0 : ℂ) R, f ζ) = 0 := by
      have hpre : (Homeomorph.neg ℂ) ⁻¹' ball (0 : ℂ) R = ball (0 : ℂ) R := by
        ext z; simp [mem_ball, dist_zero_right]
      have h1 : (∫ ζ in ball (0 : ℂ) R, f (-ζ)) = ∫ ζ in ball (0 : ℂ) R, f ζ := by
        have hmp : MeasurePreserving (fun z : ℂ ↦ -z) volume volume :=
          Measure.measurePreserving_neg volume
        simpa [hpre] using hmp.setIntegral_preimage_emb (Homeomorph.neg ℂ).measurableEmbedding f
          (ball (0 : ℂ) R)
      have h2 : (∫ ζ in ball (0 : ℂ) R, f (-ζ)) = -(∫ ζ in ball (0 : ℂ) R, f ζ) := by
        simp_rw [show ∀ ζ : ℂ, f (-ζ) = -f ζ by intro ζ; simp [f]]
        exact integral_neg _
      have hzero : (∫ ζ in ball (0 : ℂ) R, f ζ) = 0 := by
        have h2z : (2 : ℂ) * (∫ ζ in ball (0 : ℂ) R, f ζ) = 0 := by
          linear_combination h1.symm + h2
        exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
      rw [setAverage_eq, hzero, smul_zero]
    have hsub : ball ((R / 2 : ℝ) : ℂ) (R / 4) ⊆ ball (0 : ℂ) R := fun w hw ↦ by
      rw [mem_ball, dist_zero_right]
      have h1 : dist w ((R / 2 : ℝ) : ℂ) < R / 4 := mem_ball.mp hw
      have h2 : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖w‖ = ‖(w - ((R / 2 : ℝ) : ℂ)) + ((R / 2 : ℝ) : ℂ)‖ := by ring_nf
        _ ≤ ‖w - ((R / 2 : ℝ) : ℂ)‖ + ‖((R / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ < R / 4 + R / 2 := by rw [← dist_eq_norm, h2]; linarith
        _ < R := by linarith
    have hlow_pt : ∀ w ∈ ball ((R / 2 : ℝ) : ℂ) (R / 4), ENNReal.ofReal (R / 4) ≤ ‖f w‖ₑ := by
      intro w hw
      have h1 : ‖w - ((R / 2 : ℝ) : ℂ)‖ < R / 4 := mem_ball_iff_norm.mp hw
      have hre_ge : R / 4 ≤ w.re := by
        have hdiff : |(w - ((R / 2 : ℝ) : ℂ)).re| < R / 4 := (Complex.abs_re_le_norm _).trans_lt h1
        have hrew : (w - ((R / 2 : ℝ) : ℂ)).re = w.re - R / 2 := by simp
        linarith [(abs_lt.mp (hrew ▸ hdiff)).1]
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show f w = (w.re : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      exact hre_ge
    have hvol_ratio :
        volume (ball (0 : ℂ) R) = 16 * volume (ball ((R / 2 : ℝ) : ℂ) (R / 4)) := by
      rw [volume_ball_complex_eq 0 hR.le, volume_ball_complex_eq ((R / 2 : ℝ) : ℂ) (by positivity),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hvol_pos : volume (ball ((R / 2 : ℝ) : ℂ) (R / 4)) ≠ 0 :=
      (measure_ball_pos volume ((R / 2 : ℝ) : ℂ) (by positivity)).ne'
    have hvol_top : volume (ball ((R / 2 : ℝ) : ℂ) (R / 4)) ≠ ∞ := measure_ball_lt_top.ne
    have hosc_ge : ENNReal.ofReal (R / 64) ≤ TauCeti.bmoSeminorm f volume := by
      calc ENNReal.ofReal (R / 64)
          = (volume (ball ((R / 2 : ℝ) : ℂ) (R / 4)) * ENNReal.ofReal (R / 4)) /
              (16 * volume (ball ((R / 2 : ℝ) : ℂ) (R / 4))) := by
              rw [mul_comm (16 : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ hvol_pos hvol_top,
                ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos
                  (by norm_num : (0 : ℝ) < 16), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
        _ = (∫⁻ _w in ball ((R / 2 : ℝ) : ℂ) (R / 4), ENNReal.ofReal (R / 4) ∂volume) /
              volume (ball (0 : ℂ) R) := by rw [setLIntegral_const, mul_comm, hvol_ratio]
        _ ≤ (∫⁻ w in ball ((R / 2 : ℝ) : ℂ) (R / 4), ‖f w‖ₑ ∂volume) /
              volume (ball (0 : ℂ) R) :=
              ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_ball hlow_pt) _
        _ ≤ (∫⁻ w in ball (0 : ℂ) R, ‖f w‖ₑ ∂volume) / volume (ball (0 : ℂ) R) :=
              ENNReal.div_le_div_right (lintegral_mono_set hsub) _
        _ = ⨍⁻ w in ball (0 : ℂ) R, ‖f w - ⨍ ζ in ball (0 : ℂ) R, f ζ‖ₑ ∂volume := by
              rw [hsym]; simp_rw [sub_zero]; rw [MeasureTheory.setLAverage_eq]
        _ ≤ TauCeti.bmoSeminorm f volume :=
              TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f volume 0 R
    have htoReal : R / 64 ≤ (TauCeti.bmoSeminorm f volume).toReal := by
      have h1 := ENNReal.toReal_mono hfin.ne hosc_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    dsimp [R, B] at htoReal
    linarith

/-! ### 2. Modulus Stability and Gaussian Oscillation on $\mathrm{BMO}^1$ -/

private lemma locallyIntegrable_norm_of_locallyIntegrable {φ : ℂ → ℂ}
    (hφ : LocallyIntegrable φ volume) : LocallyIntegrable (fun w ↦ ‖φ w‖) volume :=
  hφ.mono hφ.aestronglyMeasurable.norm (ae_of_all _ fun _ ↦ by simp)

private lemma locallyIntegrable_ofReal_norm_of_locallyIntegrable {φ : ℂ → ℂ}
    (hφ : LocallyIntegrable φ volume) : LocallyIntegrable (fun w : ℂ ↦ (‖φ w‖ : ℂ)) volume :=
  (locallyIntegrable_norm_of_locallyIntegrable hφ).mono
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable.norm)
    (ae_of_all _ fun _ ↦ by simp)

/-- Modulus stability of `fockBMOSeminorm`:
`fockBMOSeminorm r (fun w ↦ (‖φ w‖ : ℂ)) ≤ 2 * fockBMOSeminorm r φ`. -/
theorem fockBMOSeminorm_ofReal_norm_le {r : ℝ} (_hr : 0 < r) {φ : ℂ → ℂ}
    (hφ : LocallyIntegrable φ volume) :
    fockBMOSeminorm r (fun w ↦ (‖φ w‖ : ℂ)) ≤ 2 * fockBMOSeminorm r φ := by
  refine iSup_le fun z ↦ ?_
  have hint_norm : IntegrableOn (fun w : ℂ ↦ (‖φ w‖ : ℂ)) (ball z r) volume :=
    (LocallyIntegrable.integrableOn_isCompact
      (locallyIntegrable_ofReal_norm_of_locallyIntegrable hφ)
      (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  let c : ℂ := ((‖⨍ ζ in ball z r, φ ζ‖ : ℝ) : ℂ)
  calc (⨍⁻ y in ball z r, ‖(‖φ y‖ : ℂ) - ⨍ ζ in ball z r, (‖φ ζ‖ : ℂ)‖ₑ ∂volume)
      ≤ 2 * ⨍⁻ y in ball z r, ‖(‖φ y‖ : ℂ) - c‖ₑ ∂volume :=
          TauCeti.setLAverage_enorm_sub_setAverage_le hint_norm c
    _ ≤ 2 * ⨍⁻ y in ball z r, ‖φ y - ⨍ ζ in ball z r, φ ζ‖ₑ ∂volume := by
          refine mul_le_mul_right (setLAverage_mono_ae (ball z r) (.of_forall fun y ↦ ?_)) 2
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (‖φ y‖ : ℂ) - c = ((‖φ y‖ - ‖⨍ ζ in ball z r, φ ζ‖ : ℝ) : ℂ) by
            dsimp [c]; push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
          exact abs_norm_sub_norm_le _ _
    _ ≤ 2 * fockBMOSeminorm r φ :=
          mul_le_mul_right (setLAverage_enorm_sub_setAverage_le_fockBMOSeminorm r φ z) _

/-- If `φ ∈ MemFockBMO`, then `w ↦ (‖φ w‖ : ℂ)` also belongs to `MemFockBMO`. -/
theorem memFockBMO_ofReal_norm_of_memFockBMO {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    MemFockBMO (fun w ↦ (‖φ w‖ : ℂ)) :=
  ⟨locallyIntegrable_ofReal_norm_of_locallyIntegrable hφ.locallyIntegrable,
    lt_of_le_of_lt (fockBMOSeminorm_ofReal_norm_le one_pos hφ.locallyIntegrable)
      (ENNReal.mul_lt_top (by norm_num) hφ.fockBMOSeminorm_lt_top)⟩

private lemma univ_subset_ball_one_union_annuli (z : ℂ) :
    (univ : Set ℂ) ⊆ ball z 1 ∪ ⋃ k : ℕ, (ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k)) := by
  intro w _
  by_cases hw : w ∈ ball z 1
  · exact Or.inl hw
  · right
    rw [mem_ball, not_lt] at hw
    let P : ℕ → Prop := fun n ↦ dist w z < (2 : ℝ) ^ n
    have hex : ∃ N : ℕ, P N :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (dist w z)).exists
    classical
    let m := Nat.find hex
    have hm_spec : dist w z < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero] at hm_spec; linarith
    refine mem_iUnion.mpr ⟨m - 1, ?_⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]
    refine ⟨mem_ball.mpr hm_spec, fun hlt ↦ ?_⟩
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) zero_lt_one) (mem_ball.mp hlt)

private lemma exp_neg_le_24_div_pow_four {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 24 / x ^ 4 := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 5
  have hterm : x ^ 4 / 24 ≤ ∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; positivity
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) (hterm.trans hsum)).trans_eq (by ring)

/-- Concentric dyadic oscillation bound for `MemFockBMO`: for every `β > 0`, there exists `M > 0`
such that for every `φ ∈ MemFockBMO` and `z : ℂ`,
`w ↦ ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2)` is `volume`-integrable with
`(β / π) * ∫ w, ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
M * (fockBMOSeminorm 1 φ).toReal`. -/
theorem exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO {β : ℝ} (hβ : 0 < β) :
    ∃ M > 0, ∀ φ : ℂ → ℂ, MemFockBMO φ → ∀ z : ℂ,
      Integrable (fun w : ℂ ↦ ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2))
        volume ∧
      (β / π) * ∫ w : ℂ, ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
        M * (fockBMOSeminorm 1 φ).toReal := by
  let C₀ : ℝ := 2673 * π
  refine ⟨β + C₀ * 768 / (β ^ 3 * 31 * π), by positivity, fun φ hφ z ↦ ?_⟩
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  set g : ℂ → ℝ := fun w ↦ ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)
  have hg_nonneg : ∀ w, 0 ≤ g w := fun _ ↦ by positivity
  have hmeas_φ : AEStronglyMeasurable φ volume := hφ.locallyIntegrable.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (hmeas_φ.sub aestronglyMeasurable_const).norm.mul (by fun_prop)
  let K : ℕ → ℕ := fun k ↦ Nat.ceil (2 * ((2 : ℝ) ^ (k + 1)) / 1)
  let b : ℕ → ℝ := fun k ↦
    π * 1 ^ 2 * ((2 * (K k : ℝ) + 1) ^ 2 * (8 * (K k : ℝ) + 1))
  let a : ℕ → ℝ := fun k ↦ Real.exp (-β * (4 : ℝ) ^ k) * b k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun _ ↦ by positivity
  have hK_eq : ∀ k : ℕ, (K k : ℝ) = 2 ^ (k + 2) := fun k ↦ by
    have h1 : 2 * ((2 : ℝ) ^ (k + 1)) / 1 = ((2 ^ (k + 2) : ℕ) : ℝ) := by
      push_cast; ring
    dsimp [K]
    rw [h1, Nat.ceil_natCast]
    push_cast; ring
  have hb_le : ∀ k : ℕ, b k ≤ C₀ * (8 : ℝ) ^ k := fun k ↦ by
    have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hf1 : 2 * (K k : ℝ) + 1 ≤ 9 * (2 : ℝ) ^ k := by
      rw [hK_eq k, hpow]; linarith
    have hf2 : 8 * (K k : ℝ) + 1 ≤ 33 * (2 : ℝ) ^ k := by
      rw [hK_eq k, hpow]; linarith
    dsimp [b, C₀]
    calc π * 1 ^ 2 * ((2 * (K k : ℝ) + 1) ^ 2 * (8 * (K k : ℝ) + 1))
        ≤ π * 1 ^ 2 * ((9 * (2 : ℝ) ^ k) ^ 2 * (33 * (2 : ℝ) ^ k)) := by gcongr
      _ = (2673 * π) * ((2 : ℝ) ^ k) ^ 3 := by ring
      _ = (2673 * π) * (8 : ℝ) ^ k := by
          rw [show ((2 : ℝ) ^ k) ^ 3 = (8 : ℝ) ^ k by rw [← pow_right_comm]; norm_num]
  have ha_le : ∀ k : ℕ, a k ≤ (24 * C₀ / β ^ 4) * (1 / 32 : ℝ) ^ k := fun k ↦ by
    have hexp : Real.exp (-β * (4 : ℝ) ^ k) ≤ 24 / (β * (4 : ℝ) ^ k) ^ 4 := by
      simpa [neg_mul] using exp_neg_le_24_div_pow_four (by positivity : 0 < β * (4 : ℝ) ^ k)
    have hpow : (8 : ℝ) ^ k / ((4 : ℝ) ^ k) ^ 4 = (1 / 32 : ℝ) ^ k := by
      rw [← pow_mul, show (4 : ℝ) ^ (k * 4) = ((256 : ℝ) ^ k) by
        rw [mul_comm, pow_mul]; norm_num, ← div_pow]
      congr 1; norm_num
    dsimp [a]
    calc Real.exp (-β * (4 : ℝ) ^ k) * b k
        ≤ (24 / (β * (4 : ℝ) ^ k) ^ 4) * (C₀ * (8 : ℝ) ^ k) := by
            gcongr; exact hb_le k
      _ = (24 * C₀ / β ^ 4) * ((8 : ℝ) ^ k / ((4 : ℝ) ^ k) ^ 4) := by
          rw [mul_pow]; ring
      _ = (24 * C₀ / β ^ 4) * (1 / 32 : ℝ) ^ k := by rw [hpow]
  have ha_sum_geom : Summable (fun k : ℕ ↦ (24 * C₀ / β ^ 4) * (1 / 32 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have ha_summable : Summable a := Summable.of_nonneg_of_le ha_nonneg ha_le ha_sum_geom
  have ha_tsum_le : (∑' k : ℕ, a k) ≤ (24 * C₀ / β ^ 4) * (32 / 31) := by
    refine (ha_summable.tsum_le_tsum ha_le ha_sum_geom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hlint_ball1 :
      (∫⁻ w in ball z 1, ENNReal.ofReal (g w) ∂volume) ≤
        ENNReal.ofReal π * fockBMOSeminorm 1 φ := by
    have hvol1 : volume (ball z 1) = ENNReal.ofReal π := by
      simpa using volume_ball_complex_eq z zero_le_one
    calc (∫⁻ w in ball z 1, ENNReal.ofReal (g w) ∂volume)
        ≤ ∫⁻ w in ball z 1, ‖φ w - φ₁‖ₑ ∂volume :=
            setLIntegral_mono' measurableSet_ball fun w _ ↦ by
              have hexp1 : Real.exp (-β * ‖z - w‖ ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - w‖])
              exact (ENNReal.ofReal_le_ofReal
                (mul_le_of_le_one_right (norm_nonneg _) hexp1)).trans_eq (ofReal_norm _)
      _ = volume (ball z 1) * ⨍⁻ w in ball z 1, ‖φ w - φ₁‖ₑ ∂volume :=
            (measure_mul_setLAverage _ measure_ball_lt_top.ne).symm
      _ ≤ ENNReal.ofReal π * fockBMOSeminorm 1 φ := by
            rw [hvol1]; gcongr
            exact setLAverage_enorm_sub_setAverage_le_fockBMOSeminorm 1 φ z
  have hlint_ann (k : ℕ) :
      (∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k), ENNReal.ofReal (g w) ∂volume) ≤
        ENNReal.ofReal (a k) * fockBMOSeminorm 1 φ := by
    calc (∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k), ENNReal.ofReal (g w) ∂volume)
        ≤ ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k),
            ENNReal.ofReal (Real.exp (-β * (4 : ℝ) ^ k)) * ‖φ w - φ₁‖ₑ ∂volume := by
            refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun w hw ↦ ?_
            have hdist : (2 : ℝ) ^ k ≤ ‖z - w‖ := by
              have hnot := hw.2; rwa [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hnot
            have hsq : (4 : ℝ) ^ k ≤ ‖z - w‖ ^ 2 := by
              rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_right_comm]; norm_num]
              exact sq_le_sq' (by linarith [(by positivity : (0 : ℝ) < 2 ^ k)]) hdist
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))) zero_le
      _ ≤ ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)),
            ENNReal.ofReal (Real.exp (-β * (4 : ℝ) ^ k)) * ‖φ w - φ₁‖ₑ ∂volume :=
          lintegral_mono_set sdiff_subset
      _ = ENNReal.ofReal (Real.exp (-β * (4 : ℝ) ^ k)) *
            ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)), ‖φ w - φ₁‖ₑ ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (a k) * fockBMOSeminorm 1 φ := by
          have hgrid := setLIntegral_enorm_sub_ball_le_grid one_pos
            (by positivity : (0 : ℝ) < 2 ^ (k + 1)) hmeas_φ z
          refine (mul_le_mul_right hgrid _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hlint_univ :
      (∫⁻ w : ℂ, ENNReal.ofReal (g w) ∂volume) ≤
        ENNReal.ofReal (π + (24 * C₀ / β ^ 4) * (32 / 31)) * fockBMOSeminorm 1 φ := by
    calc (∫⁻ w : ℂ, ENNReal.ofReal (g w) ∂volume)
        = ∫⁻ w in univ, ENNReal.ofReal (g w) ∂volume := Measure.restrict_univ.symm ▸ rfl
      _ ≤ (∫⁻ w in ball z 1, ENNReal.ofReal (g w) ∂volume) +
            ∑' k : ℕ, ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k),
              ENNReal.ofReal (g w) ∂volume :=
          (lintegral_mono_set (univ_subset_ball_one_union_annuli z)).trans
            ((lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_iUnion_le _ _) _))
      _ ≤ ENNReal.ofReal π * fockBMOSeminorm 1 φ +
            ∑' k : ℕ, ENNReal.ofReal (a k) * fockBMOSeminorm 1 φ := by
          gcongr with k; exact hlint_ann k
      _ = (ENNReal.ofReal π + ∑' k : ℕ, ENNReal.ofReal (a k)) *
            fockBMOSeminorm 1 φ := by rw [ENNReal.tsum_mul_right, add_mul]
      _ ≤ ENNReal.ofReal (π + (24 * C₀ / β ^ 4) * (32 / 31)) * fockBMOSeminorm 1 φ := by
          rw [ENNReal.ofReal_add Real.pi_nonneg (by positivity)]
          gcongr
          rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_summable]
          exact ENNReal.ofReal_le_ofReal ha_tsum_le
  have hg_int : Integrable g volume :=
    ⟨hg_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nonneg)).mpr
      (hlint_univ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.fockBMOSeminorm_lt_top))⟩
  refine ⟨hg_int, ?_⟩
  have hint_le : (∫ w : ℂ, g w) ≤
      (π + (24 * C₀ / β ^ 4) * (32 / 31)) * (fockBMOSeminorm 1 φ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_meas]
    refine (ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.fockBMOSeminorm_lt_top).ne hlint_univ).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  calc (β / π) * ∫ w : ℂ, g w
      ≤ (β / π) * ((π + (24 * C₀ / β ^ 4) * (32 / 31)) * (fockBMOSeminorm 1 φ).toReal) := by
          gcongr
    _ = (β + C₀ * 768 / (β ^ 3 * 31 * π)) * (fockBMOSeminorm 1 φ).toReal := by
          field_simp [hβ.ne', Real.pi_pos.ne']; ring

private lemma integrable_exp_neg_mul_norm_sub_sq {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    Integrable (fun w : ℂ ↦ Real.exp (-β * ‖z - w‖ ^ 2)) volume := by
  have h0 : Integrable (fun w : ℂ ↦ (β / π) * Real.exp (-β * ‖w‖ ^ 2)) volume := by
    simpa using (Complex.integrable_gaussianPlanarMeasure_iff hβ.le).mp
      (Complex.integrable_norm_pow_gaussianPlanarMeasure hβ 0)
  have hc : β / π ≠ 0 := by positivity
  have h1 : Integrable (fun w : ℂ ↦ Real.exp (-β * ‖w‖ ^ 2)) volume :=
    ((integrable_const_mul_iff hc.isUnit) _).mp h0
  exact (h1.comp_sub_right z).congr (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])

private lemma integral_exp_neg_mul_norm_sub_sq {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    (∫ w : ℂ, Real.exp (-β * ‖z - w‖ ^ 2)) = π / β := by
  have : IsProbabilityMeasure (Complex.gaussianPlanarMeasure β) :=
    ⟨Complex.gaussianPlanarMeasure_univ hβ⟩
  have hprob : (∫ _w : ℂ, (1 : ℝ) ∂Complex.gaussianPlanarMeasure β) = 1 := by simp
  rw [Complex.integral_gaussianPlanarMeasure hβ.le] at hprob
  simp only [smul_eq_mul, mul_one, integral_const_mul] at hprob
  have h0 : (∫ w : ℂ, Real.exp (-β * ‖w‖ ^ 2)) = π / β := by
    field_simp [hβ.ne', Real.pi_pos.ne'] at hprob ⊢; linarith
  calc (∫ w : ℂ, Real.exp (-β * ‖z - w‖ ^ 2))
      = ∫ w : ℂ, Real.exp (-β * ‖w - z‖ ^ 2) :=
          integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])
    _ = ∫ u : ℂ, Real.exp (-β * ‖u‖ ^ 2) :=
          integral_sub_right_eq_self (fun u : ℂ ↦ Real.exp (-β * ‖u‖ ^ 2)) z
    _ = π / β := h0

private lemma norm_mul_ofReal_exp (a : ℂ) (x : ℝ) :
    ‖a * (Real.exp x : ℂ)‖ = ‖a‖ * Real.exp x := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le]

/-- Every function `φ ∈ MemFockBMO` admits the Gaussian heat integral `HasGaussianHeat β φ`
for every `β > 0`. -/
theorem hasGaussianHeat_of_memFockBMO {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    Complex.HasGaussianHeat β φ := by
  rw [Complex.hasGaussianHeat_iff]; intro z
  obtain ⟨_, _, hosc⟩ := exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO hβ
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  have hm : AEStronglyMeasurable
      (fun w : ℂ ↦ (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (hφ.locallyIntegrable.aestronglyMeasurable.sub aestronglyMeasurable_const).mul (by fun_prop)
  have hint1 : Integrable (fun w : ℂ ↦ (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (integrable_norm_iff hm).mp
      ((hosc φ hφ z).1.congr (.of_forall fun _ ↦ (norm_mul_ofReal_exp _ _).symm))
  have hint2 : Integrable (fun w : ℂ ↦ φ₁ * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).ofReal.const_mul φ₁
  exact (hint1.add hint2).congr (.of_forall fun w ↦ by dsimp only [Pi.add_apply]; ring)

/-- Every function `φ ∈ MemFockBMO` satisfies condition `(I_1)` at scale `α` for every
`α > 0`. -/
theorem satisfiesConditionI1_of_memFockBMO {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    Complex.SatisfiesConditionI1 α φ :=
  (Complex.satisfiesConditionI1_iff_hasGaussianHeat hα).mpr
    ⟨hφ.locallyIntegrable.aestronglyMeasurable, hasGaussianHeat_of_memFockBMO hα hφ⟩

private lemma integrable_norm_mul_exp_of_memFockBMO {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : MemFockBMO φ) (z : ℂ) :
    Integrable (fun w : ℂ ↦ ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume :=
  ((Complex.satisfiesConditionI1_iff_hasGaussianHeat_norm hβ).mp
    (satisfiesConditionI1_of_memFockBMO hβ hφ)).2 z

/-- For every `β > 0` and `φ ∈ MemFockBMO`, `Complex.gaussianHeatTransform β φ` is continuous. -/
theorem continuous_gaussianHeatTransform_of_memFockBMO {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : MemFockBMO φ) : Continuous (Complex.gaussianHeatTransform β φ) := by
  rw [Complex.gaussianHeatTransform_def]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  refine continuousAt_of_dominated
    (.of_forall fun z ↦ hφ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop))
    ?_ ((integrable_norm_mul_exp_of_memFockBMO (half_pos hβ) hφ z₀).const_mul (Real.exp β))
    (.of_forall fun _ ↦ Continuous.continuousAt (by fun_prop))
  filter_upwards [ball_mem_nhds z₀ zero_lt_one] with z hz
  refine .of_forall fun w ↦ ?_
  have hz1 : ‖z₀ - z‖ ≤ 1 := by rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz; exact hz.le
  have htri : ‖z₀ - w‖ ≤ ‖z₀ - z‖ + ‖z - w‖ := by simpa using norm_add_le (z₀ - z) (z - w)
  have hsq : ‖z₀ - w‖ ^ 2 / 2 - 1 ≤ ‖z - w‖ ^ 2 := by
    have h1 : ‖z₀ - w‖ ^ 2 ≤ (‖z₀ - z‖ + ‖z - w‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (z₀ - w), norm_nonneg (z₀ - z), norm_nonneg (z - w)]) htri
    nlinarith [sq_nonneg (‖z₀ - z‖ - ‖z - w‖), norm_nonneg (z₀ - z)]
  have hexp : Real.exp (-β * ‖z - w‖ ^ 2) ≤ Real.exp β * Real.exp (-(β / 2) * ‖z₀ - w‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  rw [norm_mul_ofReal_exp]; nlinarith [norm_nonneg (φ w)]

/-- For every `α > 0`, `t > 0`, and `φ ∈ MemFockBMO`, `Complex.berezinFun α t φ` is continuous. -/
theorem continuous_berezinFun_of_memFockBMO {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {φ : ℂ → ℂ}
    (hφ : MemFockBMO φ) : Continuous (Complex.berezinFun α t φ) :=
  continuous_gaussianHeatTransform_of_memFockBMO (by positivity) hφ

private lemma norm_gaussianHeatTransform_sub_setAverage_ball_one_le {β M : ℝ} (hβ : 0 < β)
    {φ : ℂ → ℂ} (hφ : MemFockBMO φ) (z : ℂ)
    (hM : (β / π) * ∫ w : ℂ, ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
      M * (fockBMOSeminorm 1 φ).toReal) :
    ‖Complex.gaussianHeatTransform β φ z - ⨍ ζ in ball z 1, φ ζ‖ ≤
      M * (fockBMOSeminorm 1 φ).toReal := by
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  have hint_φ : Integrable (fun w : ℂ ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    hasGaussianHeat_of_memFockBMO hβ hφ z
  have hint_c : Integrable (fun w : ℂ ↦ φ₁ * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).ofReal.const_mul φ₁
  have hsub : Complex.gaussianHeatTransform β φ z - φ₁ =
      (β / π : ℂ) * ∫ w : ℂ, (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ) := by
    calc Complex.gaussianHeatTransform β φ z - φ₁
        = Complex.gaussianHeatTransform β φ z -
            Complex.gaussianHeatTransform β (fun _ ↦ φ₁) z := by
            rw [Complex.gaussianHeatTransform_const hβ]
      _ = (β / π : ℂ) * ((∫ w : ℂ, φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) -
            ∫ w : ℂ, φ₁ * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) := by
            rw [Complex.gaussianHeatTransform_apply, Complex.gaussianHeatTransform_apply, mul_sub]
      _ = (β / π : ℂ) * ∫ w : ℂ, (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ) := by
            rw [← integral_sub hint_φ hint_c]
            congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  rw [hsub, norm_mul, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ β / π)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  rwa [integral_congr_ae (.of_forall fun _ ↦ norm_mul_ofReal_exp _ _)]

private lemma integrable_norm_sub_gaussianHeatTransform_mul_exp {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : MemFockBMO φ) (z : ℂ) :
    Integrable
      (fun w : ℂ ↦
        ‖φ w - Complex.gaussianHeatTransform β φ z‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume := by
  have hint1 : Integrable (fun w : ℂ ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    hasGaussianHeat_of_memFockBMO hβ hφ z
  have hint2 : Integrable
      (fun w : ℂ ↦ Complex.gaussianHeatTransform β φ z * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ))
      volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).ofReal.const_mul _
  have hint : Integrable
      (fun w : ℂ ↦
        (φ w - Complex.gaussianHeatTransform β φ z) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ))
      volume := (hint1.sub hint2).congr (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  exact hint.norm.congr (.of_forall fun _ ↦ norm_mul_ofReal_exp _ _)

private lemma gaussianHeatTransform_ofReal (β : ℝ) (g : ℂ → ℝ) (z : ℂ) :
    Complex.gaussianHeatTransform β (fun w ↦ (g w : ℂ)) z =
      (((β / π) * ∫ w : ℂ, g w * Real.exp (-β * ‖z - w‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.gaussianHeatTransform_apply]
  have h : (fun w : ℂ ↦ (g w : ℂ) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) =
      fun w : ℂ ↦ ((g w * Real.exp (-β * ‖z - w‖ ^ 2) : ℝ) : ℂ) := by ext w; push_cast; rfl
  rw [h, integral_complex_ofReal]; push_cast; rfl

/-- Gaussian oscillation bound on Zhu's `BMO^1` (Zhu [1], Theorem 3.34, `main.tex:543-547`):
for every `β > 0`, there exists `C > 0` such that for every `φ ∈ MemFockBMO` and `z : ℂ`,
`(β / π) * ∫ w, ‖φ w - B_β φ(z)‖ * exp(-β ‖z - w‖²) ≤ C * (fockBMOSeminorm 1 φ).toReal` and
`0 ≤ Re(B_β |φ|(z)) - ‖B_β φ(z)‖ ≤ C * (fockBMOSeminorm 1 φ).toReal`. -/
theorem exists_gaussianHeat_oscillation_bound_of_memFockBMO {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ φ : ℂ → ℂ, MemFockBMO φ → ∀ z : ℂ,
      (β / π) * ∫ w : ℂ,
          ‖φ w - Complex.gaussianHeatTransform β φ z‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
        C * (fockBMOSeminorm 1 φ).toReal ∧
      0 ≤ (Complex.gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re -
        ‖Complex.gaussianHeatTransform β φ z‖ ∧
      (Complex.gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re -
          ‖Complex.gaussianHeatTransform β φ z‖ ≤
        C * (fockBMOSeminorm 1 φ).toReal := by
  obtain ⟨M, _, hM⟩ := exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO hβ
  refine ⟨2 * M, by positivity, fun φ hφ z ↦ ?_⟩
  obtain ⟨hint_ball, hle_ball⟩ := hM φ hφ z
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  set Bφ := Complex.gaussianHeatTransform β φ z
  have hdiff_le : ‖Bφ - φ₁‖ ≤ M * (fockBMOSeminorm 1 φ).toReal :=
    norm_gaussianHeatTransform_sub_setAverage_ball_one_le hβ hφ z hle_ball
  have hint_osc := integrable_norm_sub_gaussianHeatTransform_mul_exp hβ hφ z
  have hint_const : Integrable (fun w : ℂ ↦ ‖Bφ - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).const_mul _
  have hosc_bound :
      (β / π) * ∫ w : ℂ, ‖φ w - Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
        (2 * M) * (fockBMOSeminorm 1 φ).toReal := by
    have hint_sum : Integrable (fun w : ℂ ↦ ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2) +
        ‖Bφ - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume := hint_ball.add hint_const
    have hint_le := integral_mono hint_osc hint_sum fun w ↦ by
      dsimp only; rw [← add_mul]; gcongr
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (φ w - φ₁) (Bφ - φ₁)
    rw [integral_add hint_ball hint_const, integral_const_mul,
      integral_exp_neg_mul_norm_sub_sq hβ z] at hint_le
    calc (β / π) * ∫ w : ℂ, ‖φ w - Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2)
        ≤ (β / π) * ((∫ w : ℂ, ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) +
            ‖Bφ - φ₁‖ * (π / β)) := by gcongr
      _ = (β / π) * (∫ w : ℂ, ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) + ‖Bφ - φ₁‖ := by
            field_simp [hβ.ne', Real.pi_pos.ne']
      _ ≤ (2 * M) * (fockBMOSeminorm 1 φ).toReal := by linarith
  have hre_norm : (Complex.gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re =
      (β / π) * ∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) := by
    rw [gaussianHeatTransform_ofReal, Complex.ofReal_re]
  have hnonneg : 0 ≤ (Complex.gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re - ‖Bφ‖ := by
    rw [hre_norm, sub_nonneg, show Bφ = Complex.gaussianHeatTransform β φ z from rfl,
      Complex.gaussianHeatTransform_apply, norm_mul, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ β / π)]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (by positivity)).trans_eq ?_
    congr 1; exact integral_congr_ae (.of_forall fun _ ↦ norm_mul_ofReal_exp _ _)
  have hupper : (Complex.gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re - ‖Bφ‖ ≤
      (2 * M) * (fockBMOSeminorm 1 φ).toReal := by
    rw [hre_norm]
    have hint_n := integrable_norm_mul_exp_of_memFockBMO hβ hφ z
    have hint_b : Integrable (fun w : ℂ ↦ ‖Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_norm_sub_sq hβ z).const_mul _
    have hint_diff : Integrable (fun w : ℂ ↦ ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) -
        ‖Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume := hint_n.sub hint_b
    have h1 : (∫ w : ℂ, (‖φ w‖ - ‖Bφ‖) * Real.exp (-β * ‖z - w‖ ^ 2)) =
        (∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) - ‖Bφ‖ * (π / β) := by
      have hfun : (fun w : ℂ ↦ (‖φ w‖ - ‖Bφ‖) * Real.exp (-β * ‖z - w‖ ^ 2)) =
          fun w ↦ ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) - ‖Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2) := by
        ext w; ring
      rw [hfun, integral_sub hint_n hint_b, integral_const_mul,
        integral_exp_neg_mul_norm_sub_sq hβ z]
    have hid : (β / π) * (∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) - ‖Bφ‖ =
        (β / π) * ∫ w : ℂ, (‖φ w‖ - ‖Bφ‖) * Real.exp (-β * ‖z - w‖ ^ 2) := by
      rw [h1]; field_simp [hβ.ne', Real.pi_pos.ne']
    rw [hid]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hosc_bound
    refine integral_mono (hint_diff.congr (.of_forall fun _ ↦ by dsimp only; ring)) hint_osc
      fun w ↦ ?_
    dsimp only; gcongr; exact norm_sub_norm_le (φ w) Bφ
  exact ⟨hosc_bound, hnonneg, hupper⟩

/-- Cross-scale difference bound on `MemFockBMO`:
`‖B_β φ(z) - B_α φ(z)‖ ≤ K * (fockBMOSeminorm 1 φ).toReal`. -/
theorem exists_norm_gaussianHeatTransform_sub_le_of_memFockBMO {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ K > 0, ∀ φ : ℂ → ℂ, MemFockBMO φ → ∀ z : ℂ,
      ‖Complex.gaussianHeatTransform β φ z - Complex.gaussianHeatTransform α φ z‖ ≤
        K * (fockBMOSeminorm 1 φ).toReal := by
  obtain ⟨Mα, _, hMα⟩ := exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO hα
  obtain ⟨Mβ, _, hMβ⟩ := exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO hβ
  refine ⟨Mβ + Mα, by positivity, fun φ hφ z ↦ ?_⟩
  have h1 := norm_gaussianHeatTransform_sub_setAverage_ball_one_le hβ hφ z (hMβ φ hφ z).2
  have h2 := norm_gaussianHeatTransform_sub_setAverage_ball_one_le hα hφ z (hMα φ hφ z).2
  calc ‖Complex.gaussianHeatTransform β φ z - Complex.gaussianHeatTransform α φ z‖
      ≤ ‖Complex.gaussianHeatTransform β φ z - ⨍ ζ in ball z 1, φ ζ‖ +
          ‖Complex.gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ‖ := by
          have htri : ‖(Complex.gaussianHeatTransform β φ z - ⨍ ζ in ball z 1, φ ζ) -
              (Complex.gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ)‖ ≤
              ‖Complex.gaussianHeatTransform β φ z - ⨍ ζ in ball z 1, φ ζ‖ +
                ‖Complex.gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ‖ :=
            norm_sub_le _ _
          simpa only [sub_sub_sub_cancel_right] using htri
    _ ≤ (Mβ + Mα) * (fockBMOSeminorm 1 φ).toReal := by linarith

/-! ### 3. $L^\infty$ Invariance Across Scales and Modulus -/

private lemma exists_forall_norm_le_of_memLp_top_of_continuous {f : ℂ → ℂ} (hcont : Continuous f)
    (hf : MemLp f ∞ volume) : ∃ A ≥ 0, ∀ z : ℂ, ‖f z‖ ≤ A := by
  refine ⟨(eLpNorm f ∞ volume).toReal, ENNReal.toReal_nonneg, fun z₀ ↦ ?_⟩
  by_contra! hgt
  have hU_pos : volume {z : ℂ | (eLpNorm f ∞ volume).toReal < ‖f z‖} ≠ 0 :=
    (isOpen_lt continuous_const hcont.norm).measure_ne_zero volume ⟨z₀, hgt⟩
  have hae : ∀ᵐ z : ℂ ∂volume, ‖f z‖ ≤ (eLpNorm f ∞ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with z hz
    simpa [toReal_eNorm] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
      (hz.trans eLpNormEssSup_le_eLpNorm_top)
  exact hU_pos (measure_mono_null (fun _ hz ↦ not_le.mpr hz) (ae_iff.mp hae))

private lemma memLp_top_gaussianHeatTransform_of_memFockBMO_of_memLp_top {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {φ : ℂ → ℂ} (hφ : MemFockBMO φ)
    (hLp : MemLp (Complex.gaussianHeatTransform α φ) ∞ volume) :
    MemLp (Complex.gaussianHeatTransform β φ) ∞ volume := by
  obtain ⟨A, _, hA⟩ := exists_forall_norm_le_of_memLp_top_of_continuous
    (continuous_gaussianHeatTransform_of_memFockBMO hα hφ) hLp
  obtain ⟨K, _, hK⟩ := exists_norm_gaussianHeatTransform_sub_le_of_memFockBMO hα hβ
  refine memLp_top_of_bound
    (continuous_gaussianHeatTransform_of_memFockBMO hβ hφ).aestronglyMeasurable
    (A + K * (fockBMOSeminorm 1 φ).toReal) (.of_forall fun z ↦ ?_)
  have htri : ‖Complex.gaussianHeatTransform β φ z‖ ≤
      ‖Complex.gaussianHeatTransform β φ z - Complex.gaussianHeatTransform α φ z‖ +
        ‖Complex.gaussianHeatTransform α φ z‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (Complex.gaussianHeatTransform β φ z - Complex.gaussianHeatTransform α φ z)
      (Complex.gaussianHeatTransform α φ z)
  linarith [hA z, hK φ hφ z]

private lemma norm_gaussianHeatTransform_ofReal_norm_eq_re {β : ℝ} (hβ : 0 < β) (φ : ℂ → ℂ)
    (z : ℂ) :
    ‖Complex.gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z‖ =
      (Complex.gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re := by
  have hnn : 0 ≤ (β / π) * ∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  rw [gaussianHeatTransform_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Parameter invariance of $L^\infty(\mathbb{C}, \mathrm{d}A)$ boundedness for $t$-Berezin
transforms on `MemFockBMO`. -/
theorem memLp_top_berezinFun_iff_of_memFockBMO {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    MemLp (Complex.berezinFun α s φ) ∞ volume ↔ MemLp (Complex.berezinFun α t φ) ∞ volume :=
  ⟨memLp_top_gaussianHeatTransform_of_memFockBMO_of_memLp_top (by positivity) (by positivity) hφ,
   memLp_top_gaussianHeatTransform_of_memFockBMO_of_memLp_top (by positivity) (by positivity) hφ⟩

/-- Modulus invariance of $L^\infty(\mathbb{C}, \mathrm{d}A)$ boundedness for $t$-Berezin
transforms on `MemFockBMO`. -/
theorem memLp_top_berezinFun_iff_norm_of_memFockBMO {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    MemLp (Complex.berezinFun α t φ) ∞ volume ↔
      MemLp (Complex.berezinFun α t (fun w ↦ (‖φ w‖ : ℂ))) ∞ volume := by
  set β : ℝ := α * t / 2
  have hβ : 0 < β := by positivity
  obtain ⟨C, _, hC⟩ := exists_gaussianHeat_oscillation_bound_of_memFockBMO hβ
  have hφ_abs : MemFockBMO (fun w ↦ (‖φ w‖ : ℂ)) := memFockBMO_ofReal_norm_of_memFockBMO hφ
  constructor
  · intro hLp
    obtain ⟨A, _, hA⟩ := exists_forall_norm_le_of_memLp_top_of_continuous
      (continuous_gaussianHeatTransform_of_memFockBMO hβ hφ) hLp
    refine memLp_top_of_bound
      (continuous_gaussianHeatTransform_of_memFockBMO hβ hφ_abs).aestronglyMeasurable
      (A + C * (fockBMOSeminorm 1 φ).toReal) (.of_forall fun z ↦ ?_)
    rw [Complex.berezinFun_apply, norm_gaussianHeatTransform_ofReal_norm_eq_re hβ]
    linarith [(hC φ hφ z).2.2, hA z]
  · intro hLp_abs
    obtain ⟨A, _, hA⟩ := exists_forall_norm_le_of_memLp_top_of_continuous
      (continuous_gaussianHeatTransform_of_memFockBMO hβ hφ_abs) hLp_abs
    refine memLp_top_of_bound
      (continuous_gaussianHeatTransform_of_memFockBMO hβ hφ).aestronglyMeasurable
      A (.of_forall fun z ↦ ?_)
    have hz := hA z
    rw [norm_gaussianHeatTransform_ofReal_norm_eq_re hβ] at hz
    rw [Complex.berezinFun_apply]
    linarith [(hC φ hφ z).2.1]

/-! ### 4. Semigroup Convolution and Vitali $C_0(\mathbb{C})$ Scale Invariance (Lemma 1.5) -/

private lemma complete_square_gaussian_exponent {α β : ℝ} (hα : 0 < α) (hβlt : β < α)
    (v u : ℂ) :
    -α * ‖v - u‖ ^ 2 - (α * β / (α - β)) * ‖u‖ ^ 2 =
      -β * ‖v‖ ^ 2 + -(α + α * β / (α - β)) * ‖(((α - β) / α : ℝ) : ℂ) * v - u‖ ^ 2 := by
  have hsub : α - β ≠ 0 := (sub_pos.mpr hβlt).ne'
  have hα0 : α ≠ 0 := hα.ne'
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp [hα0, hsub]; ring

private lemma gaussianHeatTransform_eq_convolution_of_memFockBMO {α β : ℝ} (hβ : 0 < β)
    (hβlt : β < α) {φ : ℂ → ℂ} (hφ : MemFockBMO φ) (z : ℂ) :
    Complex.gaussianHeatTransform β φ z =
      (((α * β / (α - β) : ℝ) : ℂ) / π) *
        ∫ u : ℂ, Complex.gaussianHeatTransform α φ (z - u) *
          (Real.exp (-(α * β / (α - β)) * ‖u‖ ^ 2) : ℂ) := by
  have hα : 0 < α := hβ.trans hβlt
  have hsub_pos : 0 < α - β := sub_pos.mpr hβlt
  set γ : ℝ := α * β / (α - β)
  have hγ : 0 < γ := by positivity
  have hαγ : 0 < α + γ := by positivity
  set c : ℝ := (α - β) / α
  let H : ℂ → ℂ → ℂ := fun u w ↦ φ w * (Real.exp (-α * ‖z - u - w‖ ^ 2 - γ * ‖u‖ ^ 2) : ℂ)
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) :=
    (hφ.locallyIntegrable.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul (by fun_prop)
  have hexp_split : ∀ u w : ℂ, Real.exp (-α * ‖z - u - w‖ ^ 2 - γ * ‖u‖ ^ 2) =
      Real.exp (-β * ‖z - w‖ ^ 2) * Real.exp (-(α + γ) * ‖(c : ℂ) * (z - w) - u‖ ^ 2) :=
    fun u w ↦ by
      rw [show z - u - w = (z - w) - u by abel,
        complete_square_gaussian_exponent hα hβlt (z - w) u, Real.exp_add]
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine ⟨hH_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hH_meas.eNorm]
    have hinner : ∀ w : ℂ, (∫⁻ u : ℂ, ‖H u w‖ₑ ∂volume) =
        ENNReal.ofReal (π / (α + γ)) * ENNReal.ofReal (‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) :=
      fun w ↦ by
        have hnorm : ∀ u : ℂ, ‖H u w‖ₑ =
            ENNReal.ofReal (‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) *
              ENNReal.ofReal (Real.exp (-(α + γ) * ‖(c : ℂ) * (z - w) - u‖ ^ 2)) := fun u ↦ by
          rw [← ofReal_norm]; dsimp only [H]
          rw [norm_mul_ofReal_exp, hexp_split u w, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        simp_rw [hnorm]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sub_sq hαγ _)
            (ae_of_all _ fun _ ↦ by positivity),
          integral_exp_neg_mul_norm_sub_sq hαγ, mul_comm]
    simp_rw [Function.uncurry_apply_pair, hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_mul_exp_of_memFockBMO hβ hφ z)
        (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h_rhs : ((γ : ℂ) / π) * (∫ u : ℂ, Complex.gaussianHeatTransform α φ (z - u) *
      (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)) =
      ((γ : ℂ) / π) * ((α / π : ℂ) * ∫ u : ℂ, ∫ w : ℂ, H u w) := by
    congr 1
    simp_rw [Complex.gaussianHeatTransform_apply, mul_assoc]
    rw [integral_const_mul]; congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [H]; rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun w ↦ by
      dsimp only; rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring)
  rw [h_rhs, integral_integral_swap hH_int]
  have h_eval_w : ∀ w : ℂ, (∫ u : ℂ, H u w) =
      (π / ((α + γ : ℝ) : ℂ)) * (φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) := fun w ↦ by
    have hfun : (fun u : ℂ ↦ H u w) = fun u : ℂ ↦
        (φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) *
          (Real.exp (-(α + γ) * ‖(c : ℂ) * (z - w) - u‖ ^ 2) : ℂ) := by
      ext u; dsimp only [H]; rw [hexp_split u w, Complex.ofReal_mul, mul_assoc]
    rw [hfun, integral_const_mul, integral_complex_ofReal,
      integral_exp_neg_mul_norm_sub_sq hαγ, mul_comm, Complex.ofReal_div]
  simp_rw [h_eval_w, integral_const_mul, Complex.gaussianHeatTransform_apply, ← mul_assoc]
  congr 1
  have hcoef : (γ / π) * (α / π) * (π / (α + γ)) = β / π := by
    dsimp only [γ]; field_simp [hα.ne', hsub_pos.ne', Real.pi_pos.ne']; ring
  exact_mod_cast hcoef.symm

private lemma exists_forall_norm_le_of_continuous_of_tendsto_cocompact {f : ℂ → ℂ}
    (hf : Continuous f) (hc0 : Tendsto f (cocompact ℂ) (𝓝 0)) :
    ∃ B ≥ 0, ∀ z : ℂ, ‖f z‖ ≤ B := by
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (hc0 (ball_mem_nhds 0 zero_lt_one)) (0 : ℂ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image hf.norm.continuousOn
  refine ⟨max 1 M, by positivity, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : ℂ) r
  · exact (hM ⟨z, hz, rfl⟩).trans (le_max_right 1 M)
  · have hz' : f z ∈ ball (0 : ℂ) 1 := hr hz
    rw [mem_ball, dist_zero_right] at hz'
    exact hz'.le.trans (le_max_left 1 M)

private lemma isCountablyGenerated_cocompact_complex : (cocompact ℂ).IsCountablyGenerated := by
  rw [← comap_dist_left_atTop_eq_cocompact (0 : ℂ)]; infer_instance

private lemma tendsto_sub_right_cocompact (u : ℂ) :
    Tendsto (fun z : ℂ ↦ z - u) (cocompact ℂ) (cocompact ℂ) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) (Filter.tendsto_atTop.mpr fun b ↦ ?_)
  filter_upwards [(tendsto_dist_right_cocompact_atTop (0 : ℂ)).eventually_ge_atTop (b + ‖u‖)]
    with z hz
  rw [dist_zero_right] at hz ⊢
  linarith [show ‖z‖ ≤ ‖z - u‖ + ‖u‖ by simpa using norm_add_le (z - u) u]

private lemma tendsto_cocompact_gaussianHeatTransform_of_lt {α β : ℝ} (hβ : 0 < β)
    (hβlt : β < α) {φ : ℂ → ℂ} (hφ : MemFockBMO φ)
    (hc0 : Tendsto (Complex.gaussianHeatTransform α φ) (cocompact ℂ) (𝓝 0)) :
    Tendsto (Complex.gaussianHeatTransform β φ) (cocompact ℂ) (𝓝 0) := by
  have : (cocompact ℂ).IsCountablyGenerated := isCountablyGenerated_cocompact_complex
  have hα : 0 < α := hβ.trans hβlt
  set f := Complex.gaussianHeatTransform α φ
  have hf_cont := continuous_gaussianHeatTransform_of_memFockBMO hα hφ
  obtain ⟨B, _, hB⟩ := exists_forall_norm_le_of_continuous_of_tendsto_cocompact hf_cont hc0
  set γ : ℝ := α * β / (α - β)
  have hγ : 0 < γ := div_pos (mul_pos hα hβ) (sub_pos.mpr hβlt)
  have hconv : Complex.gaussianHeatTransform β φ = fun z : ℂ ↦
      ((γ : ℂ) / π) * ∫ u : ℂ, f (z - u) * (Real.exp (-γ * ‖u‖ ^ 2) : ℂ) :=
    funext (gaussianHeatTransform_eq_convolution_of_memFockBMO hβ hβlt hφ)
  rw [hconv]
  suffices hlim : Tendsto
      (fun z : ℂ ↦ ∫ u : ℂ, f (z - u) * (Real.exp (-γ * ‖u‖ ^ 2) : ℂ))
      (cocompact ℂ) (𝓝 (∫ _u : ℂ, (0 : ℂ))) by
    have h0 := hlim.const_mul ((γ : ℂ) / π)
    rwa [integral_zero, mul_zero] at h0
  have hint_dom : Integrable (fun u : ℂ ↦ B * Real.exp (-γ * ‖u‖ ^ 2)) volume :=
    ((integrable_exp_neg_mul_norm_sub_sq hγ 0).const_mul B).congr
      (.of_forall fun u ↦ by dsimp only; rw [zero_sub, norm_neg])
  have hker_cont : Continuous (fun u : ℂ ↦ (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)) := by fun_prop
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun u : ℂ ↦ f (z - u) * (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)) volume := fun z ↦
    ((hf_cont.comp (continuous_const.sub continuous_id)).mul hker_cont).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℂ ↦ B * Real.exp (-γ * ‖u‖ ^ 2))
    (.of_forall hF_meas)
    (.of_forall fun z ↦ .of_forall fun u ↦ ?_) hint_dom (.of_forall fun u ↦ ?_)
  · rw [norm_mul_ofReal_exp]; gcongr; exact hB (z - u)
  · have hu := (hc0.comp (tendsto_sub_right_cocompact u)).mul_const
      (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)
    rwa [zero_mul] at hu

private lemma fockBMOSeminorm_comp_add_right {r : ℝ} (φ : ℂ → ℂ) (z : ℂ) :
    fockBMOSeminorm r (fun u : ℂ ↦ φ (u + z)) = fockBMOSeminorm r φ := by
  have hmap :
      Measure.map (MeasurableEquiv.addRight z) (volume : Measure ℂ) = (1 : ℝ≥0∞) • volume := by
    simpa using map_add_right_eq_self (volume : Measure ℂ) z
  have hterm : ∀ c : ℂ,
      (⨍⁻ y in ball c r, ‖φ (y + z) - ⨍ ζ in ball c r, φ (ζ + z)‖ₑ ∂volume) =
        ⨍⁻ y in ball (c + z) r, ‖φ y - ⨍ ζ in ball (c + z) r, φ ζ‖ₑ ∂volume := fun c ↦ by
    have hpre : ball c r = (MeasurableEquiv.addRight z) ⁻¹' ball (c + z) r := by
      simp [preimage_add_right_ball]
    simpa only [hpre, Function.comp_def, MeasurableEquiv.coe_addRight, Equiv.coe_addRight] using
      TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
        hmap one_ne_zero ENNReal.one_ne_top (f := φ) (s := ball (c + z) r)
  let g : ℂ → ℝ≥0∞ := fun w ↦ ⨍⁻ y in ball w r, ‖φ y - ⨍ ζ in ball w r, φ ζ‖ₑ ∂volume
  simp_rw [fockBMOSeminorm, hterm]
  exact le_antisymm (iSup_le fun c ↦ le_iSup g (c + z))
    (iSup_le fun w ↦ le_iSup_of_le (w - z) (by simp only [sub_add_cancel, le_refl]))

private lemma memFockBMO_comp_add_right {φ : ℂ → ℂ} (hφ : MemFockBMO φ) (z : ℂ) :
    MemFockBMO (fun u : ℂ ↦ φ (u + z)) := by
  have hmap : Measure.map (Homeomorph.addRight z) (volume : Measure ℂ) = volume :=
    map_add_right_eq_self volume z
  have hli : LocallyIntegrable (fun u : ℂ ↦ φ (u + z)) volume :=
    (locallyIntegrable_map_homeomorph (Homeomorph.addRight z)).mp
      (hmap.symm ▸ hφ.locallyIntegrable)
  refine ⟨hli, ?_⟩
  rw [fockBMOSeminorm_comp_add_right]; exact hφ.fockBMOSeminorm_lt_top

private lemma re_neg_mul_ofReal_norm_sq (ζ u : ℂ) :
    (-ζ * (‖u‖ ^ 2 : ℂ)).re = -ζ.re * ‖u‖ ^ 2 := by
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma norm_mul_cexp_neg_norm_sq (a ζ u : ℂ) :
    ‖a * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖ = ‖a‖ * Real.exp (-ζ.re * ‖u‖ ^ 2) := by
  rw [norm_mul, Complex.norm_exp, re_neg_mul_ofReal_norm_sq]

private lemma differentiableOn_holomorphicGaussianHeat {ψ : ℂ → ℂ} (hψ : MemFockBMO ψ) :
    DifferentiableOn ℂ
      (fun ζ : ℂ ↦ (ζ / π) * ∫ u : ℂ, ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ)))
      {ζ : ℂ | 0 < ζ.re} := by
  refine DifferentiableOn.mul (differentiable_id.div_const (π : ℂ)).differentiableOn
    fun ζ₀ (hζ₀ : 0 < ζ₀.re) ↦ ?_
  set δ : ℝ := ζ₀.re / 2
  have hδ : 0 < δ := half_pos hζ₀
  let s : Set ℂ := {ζ : ℂ | δ < ζ.re}
  have hs : s ∈ 𝓝 ζ₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hζ₀)
  let G : ℂ → ℂ → ℂ := fun ζ u ↦ ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))
  let G' : ℂ → ℂ → ℂ := fun ζ u ↦ ψ u * (Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ)) * -(‖u‖ ^ 2 : ℂ))
  let bound : ℂ → ℝ := fun u ↦ (2 / δ) * (‖ψ u‖ * Real.exp (-(δ / 2) * ‖0 - u‖ ^ 2))
  have hG_int : Integrable (G ζ₀) volume := by
    have hm : AEStronglyMeasurable (G ζ₀) volume :=
      hψ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop)
    rw [← integrable_norm_iff hm]
    refine (integrable_norm_mul_exp_of_memFockBMO hζ₀ hψ 0).congr (.of_forall fun u ↦ ?_)
    dsimp only [G]; rw [norm_mul_cexp_neg_norm_sq, zero_sub, norm_neg]
  have h_bound : ∀ᵐ u ∂volume, ∀ ζ ∈ s, ‖G' ζ u‖ ≤ bound u := by
    refine .of_forall fun u ζ (hζ : δ < ζ.re) ↦ ?_
    have h1 : (δ / 2) * ‖u‖ ^ 2 ≤ Real.exp ((δ / 2) * ‖u‖ ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h2 : ‖u‖ ^ 2 ≤ (2 / δ) * Real.exp ((δ / 2) * ‖u‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    have hu_sq : ‖u‖ ^ 2 * Real.exp (-δ * ‖u‖ ^ 2) ≤ (2 / δ) * Real.exp (-(δ / 2) * ‖u‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hexp_le : Real.exp (-ζ.re * ‖u‖ ^ 2) ≤ Real.exp (-δ * ‖u‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖u‖])
    dsimp only [G', bound]
    rw [← mul_assoc, norm_mul, norm_mul_cexp_neg_norm_sq, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg u), zero_sub, norm_neg]
    calc ‖ψ u‖ * Real.exp (-ζ.re * ‖u‖ ^ 2) * ‖u‖ ^ 2
        ≤ ‖ψ u‖ * Real.exp (-δ * ‖u‖ ^ 2) * ‖u‖ ^ 2 := by gcongr
      _ = ‖ψ u‖ * (‖u‖ ^ 2 * Real.exp (-δ * ‖u‖ ^ 2)) := by ring
      _ ≤ ‖ψ u‖ * ((2 / δ) * Real.exp (-(δ / 2) * ‖u‖ ^ 2)) := by gcongr
      _ = (2 / δ) * (‖ψ u‖ * Real.exp (-(δ / 2) * ‖u‖ ^ 2)) := by ring
  have h_diff : ∀ᵐ u ∂volume, ∀ ζ ∈ s, HasDerivAt (G · u) (G' ζ u) ζ :=
    .of_forall fun u ζ _ ↦
      ((by simpa using (hasDerivAt_id ζ).neg.mul_const (‖u‖ ^ 2 : ℂ) :
        HasDerivAt (fun w : ℂ ↦ -w * (‖u‖ ^ 2 : ℂ)) (-(‖u‖ ^ 2 : ℂ)) ζ).cexp).const_mul (ψ u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (.of_forall fun _ ↦ hψ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop))
    hG_int (hψ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop)) h_bound
    ((integrable_norm_mul_exp_of_memFockBMO (half_pos hδ) hψ 0).const_mul (2 / δ))
    h_diff).2.differentiableAt.differentiableWithinAt

private lemma isLocallyBoundedOn_holomorphicGaussianHeat {φ : ℂ → ℂ} (hφ : MemFockBMO φ)
    {A_avg : ℝ} (havg_le : ∀ z : ℂ, ‖⨍ ζ in ball z 1, φ ζ‖ ≤ A_avg) (zseq : ℕ → ℂ) :
    TauCeti.IsLocallyBoundedOn
      (fun n ζ ↦ (ζ / π) * ∫ u : ℂ, φ (u + zseq n) * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ)))
      {ζ : ℂ | 0 < ζ.re} := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKΩ hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
  obtain ⟨ζmin, hζminK, hζmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  set δ : ℝ := ζmin.re
  have hδ : 0 < δ := hKΩ hζminK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R : ℝ := max R₀ 1
  obtain ⟨Mδ, _, hMδ⟩ := exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO hδ
  refine ⟨(R / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal + A_avg), fun n ζ hζK ↦ ?_⟩
  have hζ_re : δ ≤ ζ.re := hζmin hζK
  have hζ_norm : ‖ζ‖ ≤ R := (hR₀ ζ hζK).trans (le_max_left R₀ 1)
  set ψ : ℂ → ℂ := fun u ↦ φ (u + zseq n)
  have hψ_bmo := memFockBMO_comp_add_right hφ (zseq n)
  set c_n : ℂ := ⨍ u in ball (0 : ℂ) 1, ψ u
  have hc_eq : c_n = ⨍ w in ball (zseq n) 1, φ w := by
    have hpre : ball (0 : ℂ) 1 = (MeasurableEquiv.addRight (zseq n)) ⁻¹' ball (zseq n) 1 := by
      simp [preimage_add_right_ball]
    simpa only [c_n, ψ, hpre, Function.comp_def,
        MeasurableEquiv.coe_addRight, Equiv.coe_addRight] using
      TauCeti.setAverage_comp_preimage_of_map_eq_smul
        (e := MeasurableEquiv.addRight (zseq n)) (a := 1)
        (by simpa using map_add_right_eq_self (volume : Measure ℂ) (zseq n))
        one_ne_zero ENNReal.one_ne_top φ (ball (zseq n) 1)
  have hc_le : ‖c_n‖ ≤ A_avg := hc_eq ▸ havg_le (zseq n)
  obtain ⟨hint_osc, hle_osc⟩ := hMδ ψ hψ_bmo 0
  have hint_c : Integrable (fun u : ℂ ↦ ‖c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hδ 0).const_mul ‖c_n‖
  have hint_ψζ : Integrable (fun u : ℂ ↦ ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖) volume :=
    (integrable_norm_mul_exp_of_memFockBMO (hδ.trans_le hζ_re) hψ_bmo 0).congr
      (.of_forall fun u ↦ by dsimp only; rw [norm_mul_cexp_neg_norm_sq, zero_sub, norm_neg])
  have hint_sum : Integrable (fun u : ℂ ↦ ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2) +
      ‖c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) volume := hint_osc.add hint_c
  have hle1 := integral_mono hint_ψζ hint_sum fun u ↦ by
    dsimp only; rw [norm_mul_cexp_neg_norm_sq, zero_sub, norm_neg, ← add_mul]
    exact mul_le_mul (by simpa using norm_add_le (ψ u - c_n) c_n)
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖u‖])) (Real.exp_pos _).le (by positivity)
  rw [integral_add hint_osc hint_c, integral_const_mul,
    integral_exp_neg_mul_norm_sub_sq hδ 0] at hle1
  rw [fockBMOSeminorm_comp_add_right φ (zseq n)] at hle_osc
  have hosc_pi : (∫ u : ℂ, ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) ≤
      (π / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal) := by
    calc (∫ u : ℂ, ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2))
        = (π / δ) * ((δ / π) * ∫ u : ℂ, ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) := by
            field_simp [hδ.ne', Real.pi_pos.ne']
      _ ≤ (π / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal) := by gcongr
  have hint_bound : (∫ u : ℂ, ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖) ≤
      (π / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal + A_avg) :=
    calc (∫ u : ℂ, ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖)
        ≤ (π / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal) + A_avg * (π / δ) :=
            hle1.trans (add_le_add hosc_pi (by gcongr))
      _ = (π / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal + A_avg) := by ring
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (‖ζ‖ / π) * ‖∫ u : ℂ, ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖
      ≤ (R / π) * (∫ u : ℂ, ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖) := by
          gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (R / π) * ((π / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal + A_avg)) := by gcongr
    _ = (R / δ) * (Mδ * (fockBMOSeminorm 1 φ).toReal + A_avg) := by
          field_simp [hδ.ne', Real.pi_pos.ne']

private lemma tendsto_cocompact_gaussianHeatTransform_of_gt {α β : ℝ} (hα : 0 < α)
    (hαlt : α < β) {φ : ℂ → ℂ} (hφ : MemFockBMO φ)
    (hc0 : Tendsto (Complex.gaussianHeatTransform α φ) (cocompact ℂ) (𝓝 0)) :
    Tendsto (Complex.gaussianHeatTransform β φ) (cocompact ℂ) (𝓝 0) := by
  have : (cocompact ℂ).IsCountablyGenerated := isCountablyGenerated_cocompact_complex
  have hβ : 0 < β := hα.trans hαlt
  rw [tendsto_iff_seq_tendsto]
  intro zseq hzseq
  obtain ⟨B, _, hB⟩ := exists_forall_norm_le_of_continuous_of_tendsto_cocompact
    (continuous_gaussianHeatTransform_of_memFockBMO hα hφ) hc0
  obtain ⟨Mα, _, hMα⟩ := exists_gaussianHeat_ball_one_oscillation_bound_of_memFockBMO hα
  have havg_le : ∀ z : ℂ, ‖⨍ ζ in ball z 1, φ ζ‖ ≤
      B + Mα * (fockBMOSeminorm 1 φ).toReal := fun z ↦ by
    have h1 := norm_gaussianHeatTransform_sub_setAverage_ball_one_le hα hφ z (hMα φ hφ z).2
    have htri : ‖⨍ ζ in ball z 1, φ ζ‖ ≤ ‖Complex.gaussianHeatTransform α φ z‖ +
        ‖Complex.gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (Complex.gaussianHeatTransform α φ z)
        (Complex.gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ)
    linarith [hB z]
  set Ω : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected Ω :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  let F : ℕ → ℂ → ℂ := fun n ζ ↦
    (ζ / π) * ∫ u : ℂ, φ (u + zseq n) * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))
  have hF_holo : ∀ n, DifferentiableOn ℂ (F n) Ω := fun n ↦
    differentiableOn_holomorphicGaussianHeat (memFockBMO_comp_add_right hφ (zseq n))
  have hF_real : ∀ n : ℕ, ∀ γ : ℝ, F n (γ : ℂ) = Complex.gaussianHeatTransform γ φ (zseq n) :=
    fun n γ ↦ by
      dsimp only [F]; rw [Complex.gaussianHeatTransform_apply]; congr 1
      have hint_eq : (∫ u : ℂ, φ (u + zseq n) * Complex.exp (-(γ : ℂ) * (‖u‖ ^ 2 : ℂ))) =
          ∫ u : ℂ, φ (u + zseq n) * (Real.exp (-γ * ‖zseq n - (u + zseq n)‖ ^ 2) : ℂ) :=
        integral_congr_ae (.of_forall fun u ↦ by
          dsimp only; congr 1
          rw [show -(γ : ℂ) * (‖u‖ ^ 2 : ℂ) = ((-γ * ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, show zseq n - (u + zseq n) = -u by abel, norm_neg])
      rw [hint_eq, integral_add_right_eq_self
        (fun w : ℂ ↦ φ w * (Real.exp (-γ * ‖zseq n - w‖ ^ 2) : ℂ)) (zseq n)]
  have hb := isLocallyBoundedOn_holomorphicGaussianHeat hφ havg_le zseq
  set S : Set ℂ := Complex.ofReal '' Ioc 0 α
  have hSΩ : S ⊆ Ω := by rintro _ ⟨γ, hγ, rfl⟩; exact hγ.1
  have hz₀ : ((α / 2 : ℝ) : ℂ) ∈ Ω := by simp [Ω, half_pos hα]
  have hacc : AccPt ((α / 2 : ℝ) : ℂ) (𝓟 S) := by
    rw [accPt_iff_nhds]; intro U hU
    obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
    set η : ℝ := min (ε / 2) (α / 4)
    have hη : 0 < η := lt_min (half_pos hε) (by positivity)
    refine ⟨((α / 2 + η : ℝ) : ℂ), ⟨?_, ⟨α / 2 + η, ⟨by positivity, ?_⟩, rfl⟩⟩, ?_⟩
    · apply hballU
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show α / 2 + η - α / 2 = η by ring, abs_of_pos hη]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · linarith [show η ≤ α / 4 from min_le_right _ _]
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at hre; linarith
  have hpoint : ∀ ζ ∈ S, Tendsto (fun n ↦ F n ζ) atTop (𝓝 (0 : ℂ)) := by
    rintro _ ⟨γ, ⟨hγ_pos, hγ_le⟩, rfl⟩
    simp_rw [hF_real]
    rcases eq_or_lt_of_le hγ_le with rfl | hγ_lt
    · exact hc0.comp hzseq
    · exact (tendsto_cocompact_gaussianHeatTransform_of_lt hγ_pos hγ_lt hφ hc0).comp hzseq
  obtain ⟨q, hq, hqS, hconv⟩ :=
    TauCeti.vitali_of_tendsto hΩ hconn hF_holo hb hSΩ hz₀ hacc (g := fun _ ↦ 0) hpoint
  have hq0 : Ω.EqOn q (fun _ ↦ 0) :=
    (hq.analyticOnNhd hΩ).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_const (v := (0 : ℂ))) hconn hz₀
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz ↦ hqS hz)
  have hβΩ : (β : ℂ) ∈ Ω := by simp [Ω, hβ]
  have hconvβ := hconv.tendsto_at hβΩ
  rw [hq0 hβΩ] at hconvβ
  change Tendsto (fun n ↦ Complex.gaussianHeatTransform β φ (zseq n)) atTop (𝓝 0)
  simpa only [hF_real] using hconvβ

/-- Scale invariance of vanishing at infinity for Gaussian heat transforms on `MemFockBMO`. -/
theorem tendsto_cocompact_gaussianHeatTransform_iff_of_memFockBMO {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    Tendsto (Complex.gaussianHeatTransform α φ) (cocompact ℂ) (𝓝 0) ↔
      Tendsto (Complex.gaussianHeatTransform β φ) (cocompact ℂ) (𝓝 0) := by
  have himp : ∀ {γ₁ γ₂ : ℝ}, 0 < γ₁ → 0 < γ₂ →
      Tendsto (Complex.gaussianHeatTransform γ₁ φ) (cocompact ℂ) (𝓝 0) →
        Tendsto (Complex.gaussianHeatTransform γ₂ φ) (cocompact ℂ) (𝓝 0) := by
    intro γ₁ γ₂ hγ₁ hγ₂ hc0
    rcases lt_trichotomy γ₂ γ₁ with hlt | rfl | hgt
    · exact tendsto_cocompact_gaussianHeatTransform_of_lt hγ₂ hlt hφ hc0
    · exact hc0
    · exact tendsto_cocompact_gaussianHeatTransform_of_gt hγ₁ hgt hφ hc0
  exact ⟨himp hα hβ, himp hβ hα⟩

/-- Parameter invariance of vanishing at infinity for $t$-Berezin transforms on `MemFockBMO`
(Lemma 1.5, `main.tex:159-160`). -/
theorem tendsto_cocompact_berezinFun_iff_of_memFockBMO {α s t : ℝ} (hα : 0 < α) (hs : 0 < s)
    (ht : 0 < t) {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    Tendsto (Complex.berezinFun α s φ) (cocompact ℂ) (𝓝 0) ↔
      Tendsto (Complex.berezinFun α t φ) (cocompact ℂ) (𝓝 0) :=
  tendsto_cocompact_gaussianHeatTransform_iff_of_memFockBMO (by positivity) (by positivity) hφ

end Papers.arxiv_2502_09983
