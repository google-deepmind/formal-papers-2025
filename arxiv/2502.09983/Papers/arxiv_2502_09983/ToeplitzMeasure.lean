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

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2502_09983.ReproducingKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Measure-Induced Toeplitz Operators $T_{\mu}$ on $F_{\alpha}^{\infty}$

This module formalizes measure-induced Toeplitz operators $T_{\mu}$ on $F_{\alpha}^{\infty}$
from Section 4 of Sui Huang and Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$*
(`arXiv:2502.09983v1`), including boundedness (Theorem 4.1), compactness (Theorem 4.2), the
Montel equivalence with `IsCompactOperator`, and the integrability counterexample for condition (M).

## Main declarations

- `Papers.arxiv_2502_09983.toeplitzMeasureFun`,
  `Papers.arxiv_2502_09983.norm_toeplitzMeasureFun_mul_exp_le`,
  `Papers.arxiv_2502_09983.differentiable_toeplitzMeasureFun`,
  `Papers.arxiv_2502_09983.fockInner_toeplitzMeasureFun_kernel`,
  `Papers.arxiv_2502_09983.fockInner_toeplitzMeasureFun_fockNormKernelFun`
- `Papers.arxiv_2502_09983.IsBoundedToeplitzMeasure`,
  `Papers.arxiv_2502_09983.IsCompactToeplitzMeasure`,
  `Papers.arxiv_2502_09983.toeplitzMeasureCLM`,
  `Papers.arxiv_2502_09983.isCompactOperator_of_tendsto_of_boundedLocallyNull`,
  `Papers.arxiv_2502_09983.isCompactOperator_iff_tendsto_of_boundedLocallyNull`,
  `Papers.arxiv_2502_09983.isCompactToeplitzMeasure_iff_isCompactOperator`
- `Papers.arxiv_2502_09983.isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure` (Theorem 4.1),
  `Papers.arxiv_2502_09983.counterexample_conditionM_toeplitz_integrability`
- `Papers.arxiv_2502_09983.isCompactToeplitzMeasure_iff_tendsto_cocompact_berezinMeasure`
  (Theorem 4.2)

## Source correspondence

From `main.tex` (`arXiv:2502.09983v1`):

- Section 1 & Section 4 setup (`main.tex:78-80, 425-427`): `toeplitzMeasureFun`,
  `norm_toeplitzMeasureFun_mul_exp_le`, `differentiable_toeplitzMeasureFun`,
  `fockInner_toeplitzMeasureFun_kernel`, `fockInner_toeplitzMeasureFun_fockNormKernelFun`.
- Theorem 4.1 (`main.tex:429-453`): `isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure`,
  `counterexample_conditionM_toeplitz_integrability`.
- Theorem 4.2 (`main.tex:454-481`): `isCompactToeplitzMeasure_iff_tendsto_cocompact_berezinMeasure`.

## Formalization Notes

- Section 4 (`main.tex:424`, referencing condition (M) at `main.tex:95-102`) states that condition
  (M) (`Complex.HasFiniteBerezinMeasure α 2 μ`) suffices to define `T_μ f(z)` for `f ∈ F_α^∞`.
  For `dμ(ω) = exp((3α/4)|ω|^2) dA(ω)` and `f_0(ω) = exp((α/2) ω^2) ∈ F_α^∞`, `μ` satisfies
  condition (M) (`Complex.HasFiniteBerezinMeasure α 2 μ`), yet `ω ↦ f_0(ω) conj(K_0(ω)) e^{-α|ω|^2}`
  is not `μ`-integrable (`counterexample_conditionM_toeplitz_integrability`). Requiring
  `Complex.HasFiniteBerezinMeasure α 1 μ` (`\tilde{μ}_1(z) < ∞`) ensures integrability across
  all `f ∈ F_α^∞` and matches the upper bound in `main.tex:439`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace Papers.arxiv_2502_09983

/-! ### 1. Toeplitz Operators $T_\mu$ and $T_\varphi$ on $F_\alpha^\infty$ -/

/-- Toeplitz operator with positive Borel measure symbol `μ` (`main.tex:78-80, 425-427`):
`T_μ f(z) = (α / π) ∫_ℂ f(ω) conj(K_z(ω)) exp(-α ‖ω‖^2) dμ(ω)`. -/
@[expose] def toeplitzMeasureFun (α : ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((α / π : ℝ) : ℂ) *
    ∫ ω : ℂ, f ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ

/-- Definitional unfolding of `toeplitzMeasureFun`. -/
theorem toeplitzMeasureFun_def (α : ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) (z : ℂ) :
    toeplitzMeasureFun α μ f z = ((α / π : ℝ) : ℂ) *
      ∫ ω : ℂ, f ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ :=
  rfl

@[simp, grind =] theorem toeplitzMeasureFun_apply (α : ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) (z : ℂ) :
    toeplitzMeasureFun α μ f z = ((α / π : ℝ) : ℂ) *
      ∫ ω : ℂ, f ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ :=
  rfl

theorem norm_conj_fockRawKernel_mul_weights (α : ℝ) (z ω : ℂ) :
    ‖conj (Complex.fockRawKernel α z ω)‖ * (Real.exp (-α * ‖ω‖ ^ 2) *
      Complex.fockWeightAlpha α z) =
      Complex.fockWeightAlpha α ω * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
  have hnorm_ker : ‖Complex.fockRawKernel α z ω‖ * Complex.fockWeightAlpha α z =
      ‖Complex.fockNormKernelFun α z ω‖ := by
    change ‖Complex.exp ((α : ℂ) * conj z * ω)‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      ‖Complex.exp ((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))‖
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    congr 1; simp only [Complex.sub_re, Complex.ofReal_re]; ring
  have hexp_split : Real.exp (-α * ‖ω‖ ^ 2) =
      Complex.fockWeightAlpha α ω * Complex.fockWeightAlpha α ω := by
    rw [Complex.fockWeightAlpha_apply, ← Real.exp_add]; congr 1; ring
  have hker_w := Complex.norm_fockWeightedAlpha_fockNormKernelFun α z ω
  rw [Complex.norm_fockWeightedAlpha_apply, norm_sub_rev] at hker_w
  rw [Complex.norm_conj]
  calc ‖Complex.fockRawKernel α z ω‖ * (Real.exp (-α * ‖ω‖ ^ 2) * Complex.fockWeightAlpha α z)
      = (‖Complex.fockRawKernel α z ω‖ * Complex.fockWeightAlpha α z) *
          (Complex.fockWeightAlpha α ω * Complex.fockWeightAlpha α ω) := by
          rw [hexp_split]; ring
    _ = Complex.fockWeightAlpha α ω *
          (‖Complex.fockNormKernelFun α z ω‖ * Complex.fockWeightAlpha α ω) := by
          rw [hnorm_ker]; ring
    _ = Complex.fockWeightAlpha α ω * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by rw [hker_w]

theorem norm_conj_fockRawKernel_eq (α : ℝ) (z ω : ℂ) :
    ‖conj (Complex.fockRawKernel α z ω)‖ =
      Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) *
        Real.exp ((α / 2) * ‖z‖ ^ 2) := by
  have hwz_pos : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
  have hexp_cancel : Real.exp (-α * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : ‖conj (Complex.fockRawKernel α z ω)‖ * (Real.exp (-α * ‖ω‖ ^ 2) *
      Complex.fockWeightAlpha α z) * Real.exp (α * ‖ω‖ ^ 2) * (Complex.fockWeightAlpha α z)⁻¹ =
      ‖conj (Complex.fockRawKernel α z ω)‖ := by
    calc ‖conj (Complex.fockRawKernel α z ω)‖ *
            (Real.exp (-α * ‖ω‖ ^ 2) * Complex.fockWeightAlpha α z) *
            Real.exp (α * ‖ω‖ ^ 2) * (Complex.fockWeightAlpha α z)⁻¹
        = ‖conj (Complex.fockRawKernel α z ω)‖ *
            (Real.exp (-α * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2)) *
            (Complex.fockWeightAlpha α z * (Complex.fockWeightAlpha α z)⁻¹) := by ring
      _ = ‖conj (Complex.fockRawKernel α z ω)‖ := by
            rw [hexp_cancel, mul_inv_cancel₀ hwz_pos.ne', mul_one, mul_one]
  rw [← h1, norm_conj_fockRawKernel_mul_weights, Complex.fockWeightAlpha_apply,
    Complex.fockWeightAlpha_apply, ← Real.exp_neg]
  simp only [← Real.exp_add]
  congr 1; ring

theorem norm_conj_fockRawKernel_le_ball {α : ℝ} (hα : 0 < α) {z₀ z : ℂ}
    (hz : z ∈ ball z₀ (1 / 2)) (ω : ℂ) :
    ‖ω‖ * ‖conj (Complex.fockRawKernel α z ω)‖ ≤
      ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
        Real.exp ((α / 2) * ‖ω‖ ^ 2) *
        (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
         Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
         Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
         Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
  have hz_dist : ‖z - z₀‖ ≤ 1 / 2 := by
    have h1 : ‖z - z₀‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hz
    exact h1.le
  have hker_norm : ‖conj (Complex.fockRawKernel α z ω)‖ =
      Real.exp (α * (conj ω * z).re) := by
    change ‖conj (Complex.exp ((α : ℂ) * conj z * ω))‖ = _
    rw [Complex.norm_conj, Complex.norm_exp]
    congr 1
    have hre : ((α : ℂ) * conj z * ω).re = α * (conj ω * z).re := by
      simp [Complex.mul_re]; ring
    exact hre
  have hre_split : α * (conj ω * z).re ≤
      (α / 2) * ‖z₀‖ ^ 2 + (α / 2) * ‖ω‖ ^ 2 - (α / 2) * ‖z₀ - ω‖ ^ 2 + (α / 2) * ‖ω‖ := by
    have hz_eq : conj ω * z = conj ω * z₀ + conj ω * (z - z₀) := by ring
    have hre_z0 : 2 * (conj ω * z₀).re = ‖z₀‖ ^ 2 + ‖ω‖ ^ 2 - ‖z₀ - ω‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    have hre_diff : (conj ω * (z - z₀)).re ≤ (1 / 2) * ‖ω‖ := by
      calc (conj ω * (z - z₀)).re
          ≤ ‖conj ω * (z - z₀)‖ := Complex.re_le_norm _
        _ = ‖ω‖ * ‖z - z₀‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ ‖ω‖ * (1 / 2) := mul_le_mul_of_nonneg_left hz_dist (norm_nonneg ω)
        _ = (1 / 2) * ‖ω‖ := mul_comm _ _
    rw [hz_eq, Complex.add_re]
    nlinarith
  have homega_lin : ‖ω‖ * Real.exp ((α / 2) * ‖ω‖) ≤ (2 / α) * Real.exp (α * ‖ω‖) := by
    have h1 : ‖ω‖ ≤ (2 / α) * Real.exp ((α / 2) * ‖ω‖) := by
      have hexp : 1 + (α / 2) * ‖ω‖ ≤ Real.exp ((α / 2) * ‖ω‖) := by
        linarith [Real.add_one_le_exp ((α / 2) * ‖ω‖)]
      have hmul : (2 / α) * (1 + (α / 2) * ‖ω‖) = 2 / α + ‖ω‖ := by
        field_simp [hα.ne']
      have hpos : 0 ≤ 2 / α := by positivity
      have h2 := mul_le_mul_of_nonneg_left hexp hpos
      linarith [norm_nonneg ω]
    calc ‖ω‖ * Real.exp ((α / 2) * ‖ω‖)
        ≤ ((2 / α) * Real.exp ((α / 2) * ‖ω‖)) * Real.exp ((α / 2) * ‖ω‖) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 / α) * (Real.exp ((α / 2) * ‖ω‖) * Real.exp ((α / 2) * ‖ω‖)) := by ring
      _ = (2 / α) * Real.exp (α * ‖ω‖) := by
          rw [← Real.exp_add]; congr 2; ring
  have hexp_omega : Real.exp (α * ‖ω‖) ≤
      (Real.exp (α * ω.re) + Real.exp (-α * ω.re)) *
        (Real.exp (α * ω.im) + Real.exp (-α * ω.im)) := by
    have htri : ‖ω‖ ≤ |ω.re| + |ω.im| := Complex.norm_le_abs_re_add_abs_im ω
    have h1 : Real.exp (α * ‖ω‖) ≤ Real.exp (α * |ω.re|) * Real.exp (α * |ω.im|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hre_abs : Real.exp (α * |ω.re|) ≤ Real.exp (α * ω.re) + Real.exp (-α * ω.re) := by
      rcases le_total 0 ω.re with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-α * ω.re)]
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (α * ω.re)]
    have him_abs : Real.exp (α * |ω.im|) ≤ Real.exp (α * ω.im) + Real.exp (-α * ω.im) := by
      rcases le_total 0 ω.im with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-α * ω.im)]
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (α * ω.im)]
    exact h1.trans (mul_le_mul hre_abs him_abs (Real.exp_pos _).le (by positivity))
  have hcorner : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      Real.exp (α * s₁ * ω.re + α * s₂ * ω.im) * Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) ≤
        Real.exp (2 * α * ‖z₀‖ + α) *
          Real.exp (-(α / 2) * ‖(z₀ + (s₁ : ℂ) + (s₂ : ℂ) * Complex.I) - ω‖ ^ 2) := by
    intro s₁ s₂ hs₁ hs₂
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hnorm_id : ‖(z₀ + (s₁ : ℂ) + (s₂ : ℂ) * Complex.I) - ω‖ ^ 2 =
        ‖z₀ - ω‖ ^ 2 + 2 * s₁ * (z₀.re - ω.re) + 2 * s₂ * (z₀.im - ω.im) + (s₁ ^ 2 + s₂ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have hzre : s₁ * z₀.re + s₂ * z₀.im ≤ 2 * ‖z₀‖ := by
      have hre_le : |z₀.re| ≤ ‖z₀‖ := Complex.abs_re_le_norm z₀
      have him_le : |z₀.im| ≤ ‖z₀‖ := Complex.abs_im_le_norm z₀
      have hs1_abs : |s₁| = 1 := by
        rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;> simp
      have hs2_abs : |s₂| = 1 := by
        rcases sq_eq_one_iff.mp hs₂ with rfl | rfl <;> simp
      have h1 : s₁ * z₀.re ≤ ‖z₀‖ := by
        calc s₁ * z₀.re ≤ |s₁ * z₀.re| := le_abs_self _
          _ = |s₁| * |z₀.re| := abs_mul _ _
          _ = |z₀.re| := by rw [hs1_abs, one_mul]
          _ ≤ ‖z₀‖ := hre_le
      have h2 : s₂ * z₀.im ≤ ‖z₀‖ := by
        calc s₂ * z₀.im ≤ |s₂ * z₀.im| := le_abs_self _
          _ = |s₂| * |z₀.im| := abs_mul _ _
          _ = |z₀.im| := by rw [hs2_abs, one_mul]
          _ ≤ ‖z₀‖ := him_le
      linarith
    rw [hnorm_id, hs₁, hs₂]
    nlinarith
  have hsum_corners :
      (Real.exp (α * ω.re) + Real.exp (-α * ω.re)) *
        (Real.exp (α * ω.im) + Real.exp (-α * ω.im)) *
        Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) ≤
      Real.exp (2 * α * ‖z₀‖ + α) *
        (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
         Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
         Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
         Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
    have hc1 := hcorner 1 1 (by norm_num) (by norm_num)
    have hc2 := hcorner 1 (-1) (by norm_num) (by norm_num)
    have hc3 := hcorner (-1) 1 (by norm_num) (by norm_num)
    have hc4 := hcorner (-1) (-1) (by norm_num) (by norm_num)
    simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul,
      ← sub_eq_add_neg] at hc1 hc2 hc3 hc4
    have hexp_expand :
        (Real.exp (α * ω.re) + Real.exp (-α * ω.re)) *
          (Real.exp (α * ω.im) + Real.exp (-α * ω.im)) *
          Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) =
        Real.exp (α * 1 * ω.re + α * 1 * ω.im) * Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) +
        Real.exp (α * 1 * ω.re + α * (-1) * ω.im) * Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) +
        Real.exp (α * (-1) * ω.re + α * 1 * ω.im) * Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) +
        Real.exp (α * (-1) * ω.re + α * (-1) * ω.im) * Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) := by
      simp only [Real.exp_add]
      ring_nf
    rw [hexp_expand]
    linarith
  rw [hker_norm]
  calc ‖ω‖ * Real.exp (α * (conj ω * z).re)
      ≤ ‖ω‖ * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + (α / 2) * ‖ω‖ ^ 2 -
          (α / 2) * ‖z₀ - ω‖ ^ 2 + (α / 2) * ‖ω‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_split) (norm_nonneg ω)
    _ = Real.exp ((α / 2) * ‖z₀‖ ^ 2) * Real.exp ((α / 2) * ‖ω‖ ^ 2) *
          (‖ω‖ * Real.exp ((α / 2) * ‖ω‖)) * Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) := by
        simp only [sub_eq_add_neg, Real.exp_add]; ring_nf
    _ ≤ Real.exp ((α / 2) * ‖z₀‖ ^ 2) * Real.exp ((α / 2) * ‖ω‖ ^ 2) *
          ((2 / α) * Real.exp (α * ‖ω‖)) * Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) := by
        gcongr
    _ ≤ Real.exp ((α / 2) * ‖z₀‖ ^ 2) * Real.exp ((α / 2) * ‖ω‖ ^ 2) *
          ((2 / α) * ((Real.exp (α * ω.re) + Real.exp (-α * ω.re)) *
            (Real.exp (α * ω.im) + Real.exp (-α * ω.im)))) *
          Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2) := by
        gcongr
    _ = (2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2) * Real.exp ((α / 2) * ‖ω‖ ^ 2) *
          ((Real.exp (α * ω.re) + Real.exp (-α * ω.re)) *
            (Real.exp (α * ω.im) + Real.exp (-α * ω.im)) *
            Real.exp (-(α / 2) * ‖z₀ - ω‖ ^ 2)) := by ring
    _ ≤ (2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2) * Real.exp ((α / 2) * ‖ω‖ ^ 2) *
          (Real.exp (2 * α * ‖z₀‖ + α) *
            (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2))) := by
        gcongr
    _ = ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
          Real.exp ((α / 2) * ‖ω‖ ^ 2) *
          (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
           Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
           Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
           Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
        simp only [Real.exp_add]; ring

/-- Pointwise weighted bound (`main.tex:435-439`):
`‖T_μ f(z)‖ * exp(-α/2 * ‖z‖^2) ≤ ‖f‖_{∞, α} * \tilde{μ}_1(z)`. -/
theorem norm_toeplitzMeasureFun_mul_exp_le {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) {μ : Measure ℂ}
    (hμ : Complex.HasFiniteBerezinMeasure α 1 μ) (z : ℂ) :
    ‖toeplitzMeasureFun α μ f z‖ * Complex.fockWeightAlpha α z ≤
      Complex.fockAlphaNorm α ∞ f * Complex.berezinMeasure α 1 μ z := by
  rw [toeplitzMeasureFun_apply, Complex.berezinMeasure_apply]
  have hwz_nn : 0 ≤ Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_nonneg α z
  have hpi_nn : 0 ≤ α / π := by positivity
  have hint1 : Integrable (fun ω : ℂ ↦ Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2)) μ :=
    (Complex.hasFiniteBerezinMeasure_iff α 1 μ).mp hμ z
  have hdom := hint1.const_mul (Complex.fockAlphaNorm α ∞ f)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_nn]
  have hstep : ‖∫ ω : ℂ, f ω * conj (Complex.fockRawKernel α z ω) *
      (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ‖ * Complex.fockWeightAlpha α z ≤
      ∫ ω : ℂ, Complex.fockAlphaNorm α ∞ f * Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) ∂μ := by
    calc ‖∫ ω : ℂ, f ω * conj (Complex.fockRawKernel α z ω) *
            (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ‖ * Complex.fockWeightAlpha α z
        ≤ (∫ ω : ℂ, ‖f ω * conj (Complex.fockRawKernel α z ω) *
            (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)‖ ∂μ) * Complex.fockWeightAlpha α z :=
            mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hwz_nn
      _ = ∫ ω : ℂ, ‖f ω * conj (Complex.fockRawKernel α z ω) *
            (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)‖ * Complex.fockWeightAlpha α z ∂μ :=
            (integral_mul_const _ _).symm
      _ ≤ ∫ ω : ℂ, Complex.fockAlphaNorm α ∞ f *
            Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hdom
              (.of_forall fun ω ↦ ?_)
            dsimp only
            have hreassoc : ‖f ω * conj (Complex.fockRawKernel α z ω) *
                (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)‖ * Complex.fockWeightAlpha α z =
                ‖f ω‖ * (‖conj (Complex.fockRawKernel α z ω)‖ *
                  (Real.exp (-α * ‖ω‖ ^ 2) * Complex.fockWeightAlpha α z)) := by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              ring
            rw [hreassoc, norm_conj_fockRawKernel_mul_weights]
            have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf ω
            calc ‖f ω‖ * (Complex.fockWeightAlpha α ω * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2))
                = (‖f ω‖ * Complex.fockWeightAlpha α ω) *
                    Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) := by ring_nf
              _ ≤ Complex.fockAlphaNorm α ∞ f *
                    Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
  rw [integral_const_mul] at hstep
  calc (α / π) * ‖∫ ω : ℂ, f ω * conj (Complex.fockRawKernel α z ω) *
          (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ‖ * Complex.fockWeightAlpha α z
      = (α / π) * (‖∫ ω : ℂ, f ω * conj (Complex.fockRawKernel α z ω) *
          (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ‖ * Complex.fockWeightAlpha α z) := by ring
    _ ≤ (α / π) * (Complex.fockAlphaNorm α ∞ f *
          ∫ ω : ℂ, Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) ∂μ) :=
          mul_le_mul_of_nonneg_left hstep hpi_nn
    _ = Complex.fockAlphaNorm α ∞ f *
          ((α / π) * ∫ ω : ℂ, Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) ∂μ) := by ring

private lemma integrable_toeplitzMeasureFun_integrand {α : ℝ} {μ : Measure ℂ}
    (hμ : Complex.HasFiniteBerezinMeasure α 1 μ) {f : ℂ → ℂ} (hf : Complex.MemFockLp α ∞ f)
    (z : ℂ) :
    Integrable
      (fun ω : ℂ ↦ f ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))
      μ := by
  have hcont : Continuous
      (fun ω : ℂ ↦ f ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)) := by
    have hfc := hf.1.continuous
    change Continuous fun ω : ℂ ↦
      f ω * conj (Complex.exp ((α : ℂ) * conj z * ω)) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)
    fun_prop
  have hint1 : Integrable (fun ω : ℂ ↦ Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2)) μ :=
    (Complex.hasFiniteBerezinMeasure_iff α 1 μ).mp hμ z
  have hdom := hint1.const_mul (Complex.fockAlphaNorm α ∞ f * Real.exp ((α / 2) * ‖z‖ ^ 2))
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_conj_fockRawKernel_eq]
  have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf ω
  rw [Complex.fockWeightAlpha_apply] at hpt
  have hexp_cancel : Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-α * ‖ω‖ ^ 2) =
      Real.exp (-(α / 2) * ‖ω‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖f ω‖ * (Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) *
          Real.exp ((α / 2) * ‖z‖ ^ 2)) * Real.exp (-α * ‖ω‖ ^ 2)
      = (‖f ω‖ * Real.exp (-(α / 2) * ‖ω‖ ^ 2)) * Real.exp ((α / 2) * ‖z‖ ^ 2) *
          Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
          rw [← hexp_cancel]; ring
    _ ≤ Complex.fockAlphaNorm α ∞ f * Real.exp ((α / 2) * ‖z‖ ^ 2) *
          Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) := by
          have : -(α / 2) * ‖z - ω‖ ^ 2 = -(α * 1 / 2) * ‖z - ω‖ ^ 2 := by ring
          rw [this]; gcongr

/-- Entireness of `toeplitzMeasureFun α μ f` when `Complex.HasFiniteBerezinMeasure α 1 μ`
and `f ∈ F_α^∞`. -/
theorem differentiable_toeplitzMeasureFun {α : ℝ} (hα : 0 < α) {μ : Measure ℂ}
    (hμ : Complex.HasFiniteBerezinMeasure α 1 μ) {f : ℂ → ℂ} (hf : Complex.MemFockLp α ∞ f) :
    Differentiable ℂ (toeplitzMeasureFun α μ f) := by
  intro z₀
  let F : ℂ → ℂ → ℂ := fun z ω ↦
    f ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)
  let F' : ℂ → ℂ → ℂ := fun z ω ↦
    f ω * (((α : ℂ) * conj ω) * conj (Complex.fockRawKernel α z ω)) *
      (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)
  have hconj_ker : ∀ z ω : ℂ,
      conj (Complex.fockRawKernel α z ω) = Complex.exp ((α : ℂ) * conj ω * z) := fun z ω ↦ by
    change conj (Complex.exp ((α : ℂ) * conj z * ω)) = Complex.exp ((α : ℂ) * conj ω * z)
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦
    (integrable_toeplitzMeasureFun_integrand hμ hf z).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hcont : Continuous (F' z₀) := by
      have hfc := hf.1.continuous
      change Continuous fun ω : ℂ ↦
        f ω * (((α : ℂ) * conj ω) * conj (Complex.exp ((α : ℂ) * conj z₀ * ω))) *
          (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)
      fun_prop
    exact hcont.aestronglyMeasurable
  let C₀ : ℝ := α * Complex.fockAlphaNorm α ∞ f *
    ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α))
  let bound : ℂ → ℝ := fun ω ↦ C₀ *
    (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
     Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
     Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
     Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2))
  have hint_shift : ∀ w : ℂ, Integrable (fun ω : ℂ ↦ Real.exp (-(α / 2) * ‖w - ω‖ ^ 2)) μ :=
    fun w ↦ by
      simpa only [mul_one] using (Complex.hasFiniteBerezinMeasure_iff α 1 μ).mp hμ w
  have hbound_int : Integrable bound μ :=
    ((((hint_shift _).add (hint_shift _)).add (hint_shift _)).add (hint_shift _)).const_mul C₀
  have h_bound : ∀ᵐ ω ∂μ, ∀ z ∈ ball z₀ (1 / 2), ‖F' z ω‖ ≤ bound ω := by
    refine .of_forall fun ω z hz ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hα.le, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf ω
    rw [Complex.fockWeightAlpha_apply] at hpt
    have hker := norm_conj_fockRawKernel_le_ball hα hz ω
    have hexp_cancel : Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-α * ‖ω‖ ^ 2) =
        Real.exp (-(α / 2) * ‖ω‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [bound, C₀]
    calc ‖f ω‖ * (α * ‖ω‖ * ‖conj (Complex.fockRawKernel α z ω)‖) * Real.exp (-α * ‖ω‖ ^ 2)
        = ‖f ω‖ * (α * (‖ω‖ * ‖conj (Complex.fockRawKernel α z ω)‖)) *
            Real.exp (-α * ‖ω‖ ^ 2) := by ring
      _ ≤ ‖f ω‖ * (α * (((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
            Real.exp ((α / 2) * ‖ω‖ ^ 2) *
            (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)))) *
            Real.exp (-α * ‖ω‖ ^ 2) := by gcongr
      _ = α * (‖f ω‖ * Real.exp (-(α / 2) * ‖ω‖ ^ 2)) *
            ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
            (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
            rw [← hexp_cancel]; ring
      _ ≤ α * Complex.fockAlphaNorm α ∞ f *
            ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
            (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by gcongr
  have h_diff : ∀ᵐ ω ∂μ, ∀ z ∈ ball z₀ (1 / 2), HasDerivAt (fun w : ℂ ↦ F w ω) (F' z ω) z := by
    refine .of_forall fun ω z _ ↦ ?_
    have hfun : (fun w : ℂ ↦ F w ω) = fun w : ℂ ↦
        f ω * Complex.exp ((α : ℂ) * conj ω * w) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) := by
      ext w; simp only [F, hconj_ker]
    rw [hfun]
    have hd1 : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * conj ω * w) ((α : ℂ) * conj ω) z := by
      simpa using (hasDerivAt_id z).const_mul ((α : ℂ) * conj ω)
    convert ((hd1.cexp.const_mul (f ω)).mul_const ((Real.exp (-α * ‖ω‖ ^ 2) : ℂ))) using 1
    dsimp only [F']; rw [hconj_ker]; ring
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z₀ (by positivity)) (.of_forall hF_meas)
    (integrable_toeplitzMeasureFun_integrand hμ hf z₀) hF'_meas h_bound hbound_int h_diff
  exact (hderiv_int.const_mul ((α / π : ℝ) : ℂ)).differentiableAt

/-- Reproducing-kernel pairing of `toeplitzMeasureFun α μ f` against
`Complex.fockNormKernelFun α z`. -/
theorem fockInner_toeplitzMeasureFun_kernel {α : ℝ} (hα : 0 < α) {μ : Measure ℂ} {f : ℂ → ℂ}
    (hTf : Complex.MemFockLp α ∞ (toeplitzMeasureFun α μ f)) (z : ℂ) :
    fockInner α (toeplitzMeasureFun α μ f) (Complex.fockNormKernelFun α z) =
      toeplitzMeasureFun α μ f z * (Complex.fockWeightAlpha α z : ℂ) :=
  fockInner_fockNormKernelFun_right hα hTf z

theorem fockNormKernelFun_mul_conj_raw_weights (α : ℝ) (z ω : ℂ) :
    Complex.fockNormKernelFun α z ω * conj (Complex.fockRawKernel α z ω) *
      (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) * (Complex.fockWeightAlpha α z : ℂ) =
      (Real.exp (-α * ‖z - ω‖ ^ 2) : ℂ) := by
  have hnorm_eq : Complex.fockNormKernelFun α z ω =
      Complex.fockRawKernel α z ω * (Complex.fockWeightAlpha α z : ℂ) := by
    change Complex.exp ((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) =
      Complex.exp ((α : ℂ) * conj z * ω) * (Real.exp (-(α / 2) * ‖z‖ ^ 2) : ℂ)
    rw [sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hmul_conj : Complex.fockRawKernel α z ω * conj (Complex.fockRawKernel α z ω) =
      ((‖Complex.fockRawKernel α z ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hreal_id : ‖Complex.fockRawKernel α z ω‖ ^ 2 *
      (Complex.fockWeightAlpha α z ^ 2 * Real.exp (-α * ‖ω‖ ^ 2)) =
      Real.exp (-α * ‖z - ω‖ ^ 2) := by
    have h1 := norm_conj_fockRawKernel_eq α z ω
    rw [Complex.norm_conj] at h1
    rw [h1, Complex.fockWeightAlpha_apply]
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  calc Complex.fockNormKernelFun α z ω * conj (Complex.fockRawKernel α z ω) *
          (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) * (Complex.fockWeightAlpha α z : ℂ)
      = (Complex.fockRawKernel α z ω * conj (Complex.fockRawKernel α z ω)) *
          (((Complex.fockWeightAlpha α z ^ 2 * Real.exp (-α * ‖ω‖ ^ 2) : ℝ) : ℂ)) := by
          rw [hnorm_eq]; push_cast; ring
    _ = ((‖Complex.fockRawKernel α z ω‖ ^ 2 *
          (Complex.fockWeightAlpha α z ^ 2 * Real.exp (-α * ‖ω‖ ^ 2)) : ℝ) : ℂ) := by
          rw [hmul_conj, ← Complex.ofReal_mul]
    _ = (Real.exp (-α * ‖z - ω‖ ^ 2) : ℂ) := by rw [hreal_id]

/-- Diagonal Berezin identity (`main.tex:445-447`):
`⟨T_μ k_z, k_z⟩ = \tilde{μ}_2(z)`. -/
theorem fockInner_toeplitzMeasureFun_fockNormKernelFun {α : ℝ} (hα : 0 < α) {μ : Measure ℂ}
    (z : ℂ) (hTf : Complex.MemFockLp α ∞ (toeplitzMeasureFun α μ (Complex.fockNormKernelFun α z))) :
    fockInner α (toeplitzMeasureFun α μ (Complex.fockNormKernelFun α z))
      (Complex.fockNormKernelFun α z) =
      ((Complex.berezinMeasure α 2 μ z : ℝ) : ℂ) := by
  rw [fockInner_toeplitzMeasureFun_kernel hα hTf z, toeplitzMeasureFun_apply,
    Complex.berezinMeasure_apply, Complex.ofReal_mul, mul_assoc, ← integral_mul_const]
  congr 1
  have hcongr : (fun ω : ℂ ↦ Complex.fockNormKernelFun α z ω *
      conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) *
      (Complex.fockWeightAlpha α z : ℂ)) =
      fun ω : ℂ ↦ (Real.exp (-(α * 2 / 2) * ‖z - ω‖ ^ 2) : ℂ) := by
    ext ω; rw [fockNormKernelFun_mul_conj_raw_weights]; congr 2; ring
  rw [hcongr]
  exact integral_ofReal

/-! ### 2. Boundedness, Compactness, Continuous Linear Maps, and Montel Equivalence -/

/-- Boundedness of `T_μ` on `F_α^∞` (`main.tex:430-431`). -/
@[expose] def IsBoundedToeplitzMeasure (α : ℝ) (μ : Measure ℂ) : Prop :=
  Complex.HasFiniteBerezinMeasure α 1 μ ∧
    ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α ∞ f →
      Complex.MemFockLp α ∞ (toeplitzMeasureFun α μ f) ∧
        Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ f) ≤ C * Complex.fockAlphaNorm α ∞ f

/-- Definitional unfolding of `IsBoundedToeplitzMeasure`. -/
theorem isBoundedToeplitzMeasure_def (α : ℝ) (μ : Measure ℂ) :
    IsBoundedToeplitzMeasure α μ ↔
      Complex.HasFiniteBerezinMeasure α 1 μ ∧
        ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α ∞ f →
          Complex.MemFockLp α ∞ (toeplitzMeasureFun α μ f) ∧
            Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ f) ≤
              C * Complex.fockAlphaNorm α ∞ f := Iff.rfl

@[simp, grind =] theorem isBoundedToeplitzMeasure_iff (α : ℝ) (μ : Measure ℂ) :
    IsBoundedToeplitzMeasure α μ ↔
      Complex.HasFiniteBerezinMeasure α 1 μ ∧
        ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α ∞ f →
          Complex.MemFockLp α ∞ (toeplitzMeasureFun α μ f) ∧
            Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ f) ≤
              C * Complex.fockAlphaNorm α ∞ f := Iff.rfl

/-- Compactness of `T_μ` on `F_α^∞` (`main.tex:454-466`). -/
@[expose] def IsCompactToeplitzMeasure (α : ℝ) (μ : Measure ℂ) : Prop :=
  IsBoundedToeplitzMeasure α μ ∧
    ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α ∞ f →
      Tendsto (fun n : ℕ ↦ Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ (f n))) atTop (𝓝 0)

/-- Definitional unfolding of `IsCompactToeplitzMeasure`. -/
theorem isCompactToeplitzMeasure_def (α : ℝ) (μ : Measure ℂ) :
    IsCompactToeplitzMeasure α μ ↔
      IsBoundedToeplitzMeasure α μ ∧
        ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α ∞ f →
          Tendsto (fun n : ℕ ↦ Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ (f n)))
            atTop (𝓝 0) := Iff.rfl

@[simp, grind =] theorem isCompactToeplitzMeasure_iff (α : ℝ) (μ : Measure ℂ) :
    IsCompactToeplitzMeasure α μ ↔
      IsBoundedToeplitzMeasure α μ ∧
        ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α ∞ f →
          Tendsto (fun n : ℕ ↦ Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ (f n)))
            atTop (𝓝 0) := Iff.rfl

/-- Bundled continuous linear operator `T_μ : F_α^∞ →L[ℂ] F_α^∞`. -/
@[expose] def toeplitzMeasureCLM (α : ℝ) [Fact (0 < α)] (μ : Measure ℂ)
    (hμ : IsBoundedToeplitzMeasure α μ) :
    Complex.FockSpaceLp α ∞ →L[ℂ] Complex.FockSpaceLp α ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨toeplitzMeasureFun α μ f.1, (hμ.2.choose_spec.2 f.1 f.2).1⟩
      map_add' := fun f g ↦ by
        ext z
        change toeplitzMeasureFun α μ (f.1 + g.1) z =
          toeplitzMeasureFun α μ f.1 z + toeplitzMeasureFun α μ g.1 z
        rw [toeplitzMeasureFun_apply, toeplitzMeasureFun_apply, toeplitzMeasureFun_apply]
        have hf_int := integrable_toeplitzMeasureFun_integrand hμ.1 f.2 z
        have hg_int := integrable_toeplitzMeasureFun_integrand hμ.1 g.2 z
        have hsum : (fun ω : ℂ ↦ (f.1 + g.1) ω * conj (Complex.fockRawKernel α z ω) *
            (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)) =
            (fun ω : ℂ ↦ f.1 ω * conj (Complex.fockRawKernel α z ω) *
              (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)) +
            (fun ω : ℂ ↦ g.1 ω * conj (Complex.fockRawKernel α z ω) *
              (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)) := by ext ω; dsimp only [Pi.add_apply]; ring
        rw [hsum, ← mul_add]
        congr 1
        exact integral_add hf_int hg_int
      map_smul' := fun c f ↦ by
        ext z
        change toeplitzMeasureFun α μ (c • f.1) z = c * toeplitzMeasureFun α μ f.1 z
        rw [toeplitzMeasureFun_apply, toeplitzMeasureFun_apply]
        have hsmul : (fun ω : ℂ ↦ (c • f.1) ω * conj (Complex.fockRawKernel α z ω) *
            (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)) =
            fun ω : ℂ ↦ c * (f.1 ω * conj (Complex.fockRawKernel α z ω) *
              (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)) := by
          ext ω; dsimp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsmul, integral_const_mul, mul_left_comm] }
    hμ.2.choose (fun f ↦ (hμ.2.choose_spec.2 f.1 f.2).2)

/-- Pointwise evaluation of `toeplitzMeasureCLM`. -/
theorem toeplitzMeasureCLM_apply (α : ℝ) [Fact (0 < α)] (μ : Measure ℂ)
    (hμ : IsBoundedToeplitzMeasure α μ) (f : Complex.FockSpaceLp α ∞) (z : ℂ) :
    toeplitzMeasureCLM α μ hμ f z = toeplitzMeasureFun α μ f.1 z := rfl

theorem norm_fockAlphaNorm_top_le_of_forall {α : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z : ℂ, ‖f z‖ * Complex.fockWeightAlpha α z ≤ M) :
    Complex.MemFockLp α ∞ f ∧ Complex.fockAlphaNorm α ∞ f ≤ M := by
  have hcont : Continuous (Complex.fockWeightedAlpha α f) := by
    have hfc := hf.continuous
    change Continuous fun z : ℂ ↦ f z * (Complex.fockWeightAlpha α z : ℂ)
    fun_prop
  refine ⟨⟨hf, memLp_top_of_bound hcont.aestronglyMeasurable M (.of_forall fun z ↦ by
    rw [Complex.norm_fockWeightedAlpha_apply]; exact hbound z)⟩, ?_⟩
  have henorm : Complex.fockAlphaENorm α ∞ f ≤ ENNReal.ofReal M := by
    rw [Complex.fockAlphaENorm_top_eq_iSup α hf.continuous]
    refine iSup_le fun z ↦ ?_
    rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_apply]
    exact ENNReal.ofReal_le_ofReal (hbound z)
  calc Complex.fockAlphaNorm α ∞ f
      = (Complex.fockAlphaENorm α ∞ f).toReal := rfl
    _ ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
    _ = M := ENNReal.toReal_ofReal hM

private lemma tendsto_at_of_tendstoLocallyUniformly {f : ℕ → ℂ → ℂ}
    (hf : TendstoLocallyUniformly f 0 atTop) (ω : ℂ) :
    Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 0) := by
  have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hf) {ω} isCompact_singleton
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hunif ε hε] with n hn
  simpa [dist_comm] using hn ω (mem_singleton ω)

/-- Montel criterion for compactness on `F_α^∞`: if `T : F_α^∞ →L[ℂ] F_α^∞` maps every
`BoundedLocallyNull α ∞` sequence to a norm-null sequence, then `IsCompactOperator T`. -/
theorem isCompactOperator_of_tendsto_of_boundedLocallyNull {α : ℝ} [hα : Fact (0 < α)]
    (T : Complex.FockSpaceLp α ∞ →L[ℂ] Complex.FockSpaceLp α ∞)
    (hseq : ∀ u : ℕ → Complex.FockSpaceLp α ∞,
      BoundedLocallyNull α ∞ (fun n : ℕ ↦ (u n : ℂ → ℂ)) →
        Tendsto (fun n : ℕ ↦ ‖T (u n)‖) atTop (𝓝 0)) :
    IsCompactOperator (T : Complex.FockSpaceLp α ∞ →L[ℂ] Complex.FockSpaceLp α ∞) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr
    (isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_)
  have happrox : ∀ n : ℕ, ∃ x ∈ Metric.closedBall (0 : Complex.FockSpaceLp α ∞) 1,
      dist (T x) (y n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    rcases Metric.mem_closure_iff.mp (hy n) (1 / ((n : ℝ) + 1)) (by positivity) with
      ⟨_, ⟨x, hx, rfl⟩, hdist⟩
    exact ⟨x, hx, by rwa [dist_comm]⟩
  choose f hf_ball hf_dist using happrox
  have hF_loc : TauCeti.IsLocallyBoundedOn (fun n : ℕ ↦ (f n : ℂ → ℂ)) univ := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K _ hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨Real.exp ((α / 2) * max R 0 ^ 2), fun n z hz ↦ ?_⟩
    have hzr : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hKR hz)).trans (le_max_left R 0)
    have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (f n).2 z
    have hfn1 : Complex.fockAlphaNorm α ∞ (f n).1 ≤ 1 := mem_closedBall_zero_iff.mp (hf_ball n)
    have hwz_pos : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
    have hexp_le : (Complex.fockWeightAlpha α z)⁻¹ ≤ Real.exp ((α / 2) * max R 0 ^ 2) := by
      rw [Complex.fockWeightAlpha_apply, ← Real.exp_neg]; refine Real.exp_le_exp.mpr ?_
      have hsq : ‖z‖ ^ 2 ≤ max R 0 ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [hα.out]
    calc ‖(f n : ℂ → ℂ) z‖
        = (‖(f n).1 z‖ * Complex.fockWeightAlpha α z) * (Complex.fockWeightAlpha α z)⁻¹ := by
            rw [Complex.FockSpaceLp.coe_apply, mul_assoc, mul_inv_cancel₀ hwz_pos.ne', mul_one]
      _ ≤ Complex.fockAlphaNorm α ∞ (f n).1 * Real.exp ((α / 2) * max R 0 ^ 2) := by
            have := Complex.fockAlphaNorm_nonneg α ∞ (f n).1; gcongr
      _ ≤ 1 * Real.exp ((α / 2) * max R 0 ^ 2) :=
            mul_le_mul_of_nonneg_right hfn1 (Real.exp_pos _).le
      _ = Real.exp ((α / 2) * max R 0 ^ 2) := one_mul _
  obtain ⟨φ, g, hφ_mono, hg_diffOn, hconvOn⟩ := TauCeti.montel isOpen_univ
    (fun n ↦ (f n).2.1.differentiableOn) hF_loc
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_diffOn z (mem_univ z)).differentiableAt univ_mem
  have hg_bound : ∀ z : ℂ, ‖g z‖ * Complex.fockWeightAlpha α z ≤ 1 := fun z ↦ by
    refine le_of_tendsto'
      (((hconvOn.tendsto_at (mem_univ z)).norm).mul tendsto_const_nhds) fun k ↦ ?_
    exact (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (f (φ k)).2 z).trans
      (mem_closedBall_zero_iff.mp (hf_ball (φ k)))
  obtain ⟨hg_mem, hg_norm⟩ := norm_fockAlphaNorm_top_le_of_forall hg_diff zero_le_one hg_bound
  let g₀ : Complex.FockSpaceLp α ∞ := ⟨g, hg_mem⟩
  let u : ℕ → Complex.FockSpaceLp α ∞ := fun k ↦ f (φ k) - g₀
  have hu_bln : BoundedLocallyNull α ∞ (fun k : ℕ ↦ (u k : ℂ → ℂ)) := by
    refine ⟨fun k ↦ (u k).2, ⟨2, fun k ↦ ?_⟩, ?_⟩
    · have htri : ‖u k‖ ≤ ‖f (φ k)‖ + ‖g₀‖ := norm_sub_le _ _
      have hfn1 : ‖f (φ k)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hf_ball (φ k))
      change ‖u k‖ ≤ 2; linarith [show ‖g₀‖ ≤ 1 from hg_norm]
    · rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro K hK
      have hconv_K :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hconvOn K (subset_univ K) hK
      rw [Metric.tendstoUniformlyOn_iff] at hconv_K ⊢; intro ε hε
      filter_upwards [hconv_K ε hε] with k hk z hz
      rw [Pi.zero_apply, dist_zero_left]
      change ‖(f (φ k)).1 z - g z‖ < ε
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using hk z hz
  have hTf : Tendsto (fun k : ℕ ↦ T (f (φ k))) atTop (𝓝 (T g₀)) := by
    have hsub : (fun k : ℕ ↦ T (f (φ k))) = fun k : ℕ ↦ T (u k) + T g₀ := by
      ext k; simp [u, map_sub]
    rw [hsub]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr (hseq u hu_bln)).add tendsto_const_nhds
  have hy_sub : Tendsto (fun k : ℕ ↦ y (φ k)) atTop (𝓝 (T g₀)) := by
    rw [Metric.tendsto_nhds] at hTf ⊢; intro ε hε
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    filter_upwards [hTf (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hinv) (ε / 2) (half_pos hε)] with k hk1 hk2
    have hinv_lt : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      rw [Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((φ k : ℝ) + 1))] at hk2
      exact hk2
    calc dist (y (φ k)) (T g₀)
        ≤ dist (y (φ k)) (T (f (φ k))) + dist (T (f (φ k))) (T g₀) := dist_triangle _ _ _
      _ < 1 / ((φ k : ℝ) + 1) + ε / 2 := by
          rw [dist_comm (y (φ k))]; exact add_lt_add (hf_dist (φ k)) hk1
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact ⟨T g₀, isClosed_closure.mem_of_tendsto hy_sub (.of_forall fun k ↦ hy (φ k)),
    φ, hφ_mono, hy_sub⟩

/-- Equivalence between Mathlib's `IsCompactOperator` and sequential vanishing on
`BoundedLocallyNull α ∞` for weak-*-to-pointwise continuous operators on `F_α^∞`. -/
theorem isCompactOperator_iff_tendsto_of_boundedLocallyNull {α : ℝ} [hα : Fact (0 < α)]
    (T : Complex.FockSpaceLp α ∞ →L[ℂ] Complex.FockSpaceLp α ∞)
    (hpt : ∀ u : ℕ → Complex.FockSpaceLp α ∞,
      BoundedLocallyNull α ∞ (fun n : ℕ ↦ (u n : ℂ → ℂ)) →
        ∀ z : ℂ, Tendsto (fun n : ℕ ↦ (T (u n)) z) atTop (𝓝 0)) :
    IsCompactOperator (T : Complex.FockSpaceLp α ∞ →L[ℂ] Complex.FockSpaceLp α ∞) ↔
      ∀ u : ℕ → Complex.FockSpaceLp α ∞,
        BoundedLocallyNull α ∞ (fun n : ℕ ↦ (u n : ℂ → ℂ)) →
          Tendsto (fun n : ℕ ↦ ‖T (u n)‖) atTop (𝓝 0) := by
  refine ⟨fun hT u hu ↦ ?_, isCompactOperator_of_tendsto_of_boundedLocallyNull T⟩
  rcases hu with ⟨_, ⟨M, hM⟩, hu_loc⟩
  let R : ℝ := max M 1
  have hcpt : IsCompact (closure (T '' Metric.closedBall 0 R)) :=
    hT.isCompact_closure_image_closedBall R
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hex : ∀ k : ℕ, ∃ n ≥ k, ε ≤ ‖T (u n)‖ := fun k ↦ by
    rcases (Filter.frequently_atTop.mp hfreq k) with ⟨n, hnk, hn⟩
    exact ⟨n, hnk, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn⟩
  choose! ψ hψ_ge hψ_norm using hex
  let φ : ℕ → ℕ := Nat.rec (ψ 0) (fun _ prev ↦ ψ (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [φ]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hψ_ge (φ k + 1))
  have hφ_norm : ∀ k : ℕ, ε ≤ ‖T (u (φ k))‖ := fun k ↦ by
    cases k with | zero => exact hψ_norm 0 | succ k => exact hψ_norm (φ k + 1)
  have hmem : ∀ k : ℕ, T (u (φ k)) ∈ closure (T '' Metric.closedBall 0 R) := fun k ↦
    subset_closure ⟨u (φ k),
      by rw [mem_closedBall, dist_zero_right]; exact (hM (φ k)).trans (le_max_left M 1), rfl⟩
  obtain ⟨g, -, η, hη_mono, hg_lim⟩ := hcpt.tendsto_subseq hmem
  have hg_zero : g = 0 := by
    ext z
    have heval : Continuous (fun f : Complex.FockSpaceLp α ∞ ↦ f z) := by
      let ev : Complex.FockSpaceLp α ∞ →ₗ[ℂ] ℂ :=
        { toFun := fun f ↦ f z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (ev.mkContinuous (Real.exp ((α / 2) * ‖z‖ ^ 2)) fun f ↦ by
        have hpt_z := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top f.2 z
        have hwz_pos : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
        calc ‖ev f‖
            = (‖(f : ℂ → ℂ) z‖ * Complex.fockWeightAlpha α z) *
                (Complex.fockWeightAlpha α z)⁻¹ := by
                dsimp [ev]; rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
          _ ≤ Complex.fockAlphaNorm α ∞ (f : ℂ → ℂ) * Real.exp ((α / 2) * ‖z‖ ^ 2) := by
                have hexp_eq : (Complex.fockWeightAlpha α z)⁻¹ =
                    Real.exp ((α / 2) * ‖z‖ ^ 2) := by
                  rw [Complex.fockWeightAlpha_apply, ← Real.exp_neg]; congr 1; ring
                rw [hexp_eq]; exact mul_le_mul_of_nonneg_right hpt_z (Real.exp_pos _).le
          _ = Real.exp ((α / 2) * ‖z‖ ^ 2) * Complex.fockAlphaNorm α ∞ (f : ℂ → ℂ) :=
                mul_comm _ _).continuous
    exact tendsto_nhds_unique ((heval.tendsto g).comp hg_lim)
      ((hpt u ⟨fun n ↦ (u n).2, ⟨M, hM⟩, hu_loc⟩ z).comp (hφ_mono.comp hη_mono).tendsto_atTop)
  have hnorm_lim : Tendsto (fun j : ℕ ↦ ‖T (u (φ (η j)))‖) atTop (𝓝 0) := by
    simpa [hg_zero] using hg_lim.norm
  linarith [ge_of_tendsto' hnorm_lim fun j ↦ hφ_norm (η j)]

private lemma tendsto_toeplitzMeasureFun_of_boundedLocallyNull {α : ℝ}
    {μ : Measure ℂ} (hμ : Complex.HasFiniteBerezinMeasure α 1 μ)
    {f : ℕ → ℂ → ℂ} (hf : BoundedLocallyNull α ∞ f) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ toeplitzMeasureFun α μ (f n) z) atTop (𝓝 0) := by
  rcases hf with ⟨hf_mem, ⟨M, hM⟩, hf_loc⟩
  have hdom : Integrable
      (fun ω : ℂ ↦ (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2)) *
        Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2)) μ :=
    ((Complex.hasFiniteBerezinMeasure_iff α 1 μ).mp hμ z).const_mul _
  have hdct := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
    (F := fun (n : ℕ) (ω : ℂ) ↦
      f n ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))
    (f := 0) _
    (.of_forall fun n ↦
      (integrable_toeplitzMeasureFun_integrand hμ (hf_mem n) z).aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) hdom (.of_forall fun ω ↦ ?_)
  · simp only [toeplitzMeasureFun_apply]
    simpa using hdct.const_mul ((α / π : ℝ) : ℂ)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_conj_fockRawKernel_eq]
    have hpt := (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (hf_mem n) ω).trans
      ((hM n).trans (le_max_left M 0))
    rw [Complex.fockWeightAlpha_apply] at hpt
    have hexp_cancel : Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-α * ‖ω‖ ^ 2) =
        Real.exp (-(α / 2) * ‖ω‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖f n ω‖ * (Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) *
            Real.exp ((α / 2) * ‖z‖ ^ 2)) * Real.exp (-α * ‖ω‖ ^ 2)
        = (‖f n ω‖ * Real.exp (-(α / 2) * ‖ω‖ ^ 2)) * Real.exp ((α / 2) * ‖z‖ ^ 2) *
            Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
            rw [← hexp_cancel]; ring
      _ ≤ max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2) *
            Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) := by
            have : -(α / 2) * ‖z - ω‖ ^ 2 = -(α * 1 / 2) * ‖z - ω‖ ^ 2 := by ring
            rw [this]; gcongr
  · simpa using (((tendsto_at_of_tendstoLocallyUniformly hf_loc ω).mul_const _).mul_const _)

/-- Equivalence between `IsCompactToeplitzMeasure` and Mathlib's `IsCompactOperator` on
`Complex.FockSpaceLp α ∞`. -/
theorem isCompactToeplitzMeasure_iff_isCompactOperator {α : ℝ} [Fact (0 < α)] (μ : Measure ℂ) :
    IsCompactToeplitzMeasure α μ ↔
      ∃ hμ : IsBoundedToeplitzMeasure α μ,
        IsCompactOperator
          (toeplitzMeasureCLM α μ hμ : Complex.FockSpaceLp α ∞ → Complex.FockSpaceLp α ∞) := by
  constructor
  · rintro ⟨hμ, hcomp⟩
    refine ⟨hμ, isCompactOperator_of_tendsto_of_boundedLocallyNull _ fun u hu ↦ ?_⟩
    exact hcomp (fun n ↦ (u n : ℂ → ℂ)) hu
  · rintro ⟨hμ, hcomp⟩
    refine ⟨hμ, fun f hf ↦ ?_⟩
    exact ((isCompactOperator_iff_tendsto_of_boundedLocallyNull (toeplitzMeasureCLM α μ hμ)
      fun v hv z ↦ tendsto_toeplitzMeasureFun_of_boundedLocallyNull hμ.1 hv z).mp hcomp)
      (fun n ↦ ⟨f n, hf.1 n⟩) hf

/-! ### 3. Boundedness and Compactness of $T_\mu$ (Theorems 4.1–4.2) -/

theorem exists_forall_norm_le_of_memLp_top_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : Continuous f) (hLp : MemLp f ∞ volume) :
    ∃ M ≥ 0, ∀ z : ℂ, ‖f z‖ ≤ M := by
  refine ⟨max (eLpNorm f ∞ volume).toReal 0, le_max_right _ _, fun z ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hopen : IsOpen {w : ℂ | max (eLpNorm f ∞ volume).toReal 0 < ‖f w‖} :=
    isOpen_lt (continuous_const (X := ℂ)) hf.norm
  have hpos : 0 < volume {w : ℂ | max (eLpNorm f ∞ volume).toReal 0 < ‖f w‖} :=
    hopen.measure_pos volume ⟨z, hlt⟩
  have hae : ∀ᵐ w ∂volume, ‖f w‖ₑ ≤ eLpNorm f ∞ volume := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]; exact ae_le_essSup
  have hmeas_zero : volume {w : ℂ | max (eLpNorm f ∞ volume).toReal 0 < ‖f w‖} = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun w hw ↦ ?_) hae
    simp only [Set.mem_ofPred_eq, not_le] at hw ⊢
    have hlt_w : (eLpNorm f ∞ volume).toReal < ‖f w‖ := (le_max_left _ _).trans_lt hw
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hLp.eLpNorm_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr (by
      intro h0
      rw [h0, norm_zero] at hlt_w
      linarith [ENNReal.toReal_nonneg (a := eLpNorm f ∞ volume)]))).mpr hlt_w
  exact hpos.ne' hmeas_zero

theorem memLp_top_of_continuous_of_tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : Continuous f) (hc0 : Tendsto f (cocompact ℂ) (𝓝 0)) :
    MemLp f ∞ volume := by
  obtain ⟨K, hK, hK_out⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp hc0 1 zero_lt_one)
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_bound_of_continuousOn
    hf.continuousOn
  refine memLp_top_of_bound hf.aestronglyMeasurable (max M₀ 1) (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ closedBall (0 : ℂ) (max R 0)
  · exact (hM₀ z hz).trans (le_max_left M₀ 1)
  · have hzK : z ∉ K := fun hmem ↦ hz (closedBall_subset_closedBall (le_max_left R 0) (hKR hmem))
    have h1 : ‖f z‖ < 1 := by simpa [dist_zero_right] using hK_out hzK
    exact h1.le.trans (le_max_right M₀ 1)

/-- Theorem 4.1 (`main.tex:429-453`): `T_μ` is bounded on `F_α^∞` if and only if
`\tilde{μ}_t ∈ L^∞(ℂ, dA)` (`0 < α`, `0 < t`). -/
theorem isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (μ : Measure ℂ) :
    IsBoundedToeplitzMeasure α μ ↔
      Complex.HasFiniteBerezinMeasure α t μ ∧ MemLp (Complex.berezinMeasure α t μ) ∞ volume := by
  constructor
  · rintro ⟨hfin1, C, _, hC⟩
    have hfin2 : Complex.HasFiniteBerezinMeasure α 2 μ := hfin1.mono_right hα.le (by norm_num)
    have hbound2 : ∀ z : ℂ, ‖Complex.berezinMeasure α 2 μ z‖ ≤ C := fun z ↦ by
      have hk := Complex.memFockLp_fockNormKernelFun hα (le_top : (1 : ℝ≥0∞) ≤ ∞) z
      have hkn := Complex.fockAlphaNorm_fockNormKernelFun hα (le_top : (1 : ℝ≥0∞) ≤ ∞) z
      obtain ⟨hTk, hTk_norm⟩ := hC (Complex.fockNormKernelFun α z) hk
      have hdiag := fockInner_toeplitzMeasureFun_fockNormKernelFun hα z hTk
      calc ‖Complex.berezinMeasure α 2 μ z‖
          = ‖((Complex.berezinMeasure α 2 μ z : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖fockInner α (toeplitzMeasureFun α μ (Complex.fockNormKernelFun α z))
              (Complex.fockNormKernelFun α z)‖ := by rw [hdiag]
        _ ≤ Complex.fockAlphaNorm α ∞
              (toeplitzMeasureFun α μ (Complex.fockNormKernelFun α z)) :=
            norm_fockInner_fockNormKernelFun_le hα hTk z
        _ ≤ C * Complex.fockAlphaNorm α ∞ (Complex.fockNormKernelFun α z) := hTk_norm
        _ = C := by rw [hkn, mul_one]
    have hLp2 : MemLp (Complex.berezinMeasure α 2 μ) ∞ volume :=
      memLp_top_of_bound (hfin2.continuous_berezinMeasure (by positivity)).aestronglyMeasurable
        C (.of_forall hbound2)
    exact (Complex.memLp_berezinMeasure_iff hα two_pos ht (le_top : (1 : ℝ≥0∞) ≤ ∞) μ).mp
      ⟨hfin2, hLp2⟩
  · intro hLp_t
    obtain ⟨hfin1, hLp1⟩ :=
      (Complex.memLp_berezinMeasure_iff hα ht one_pos (le_top : (1 : ℝ≥0∞) ≤ ∞) μ).mp hLp_t
    obtain ⟨M, _, hM⟩ := exists_forall_norm_le_of_memLp_top_of_continuous
      (hfin1.continuous_berezinMeasure (by positivity : 0 ≤ α * 1)) hLp1
    refine ⟨hfin1, max M 1, by positivity, fun f hf ↦ ?_⟩
    refine norm_fockAlphaNorm_top_le_of_forall (differentiable_toeplitzMeasureFun hα hfin1 hf)
      (M := max M 1 * Complex.fockAlphaNorm α ∞ f)
      (mul_nonneg (le_trans zero_le_one (le_max_right M 1))
        (Complex.fockAlphaNorm_nonneg α ∞ f)) fun z ↦ ?_
    have hμ1_le : Complex.berezinMeasure α 1 μ z ≤ max M 1 := by
      have h1 := hM z
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_left M 1))
    calc ‖toeplitzMeasureFun α μ f z‖ * Complex.fockWeightAlpha α z
        ≤ Complex.fockAlphaNorm α ∞ f * Complex.berezinMeasure α 1 μ z :=
          norm_toeplitzMeasureFun_mul_exp_le hα hf hfin1 z
      _ ≤ Complex.fockAlphaNorm α ∞ f * max M 1 :=
          mul_le_mul_of_nonneg_left hμ1_le (Complex.fockAlphaNorm_nonneg α ∞ f)
      _ = max M 1 * Complex.fockAlphaNorm α ∞ f := mul_comm _ _

/-- Source erratum witness for Section 4 (`main.tex:424`, referencing condition (M) at
`main.tex:95-102`): `dμ(ω) = exp((3α/4)|ω|^2) dA(ω)` satisfies condition (M)
(`Complex.HasFiniteBerezinMeasure α 2 μ`), yet `f_0(ω) = exp((α/2) ω^2)` belongs to `F_α^∞`
while `ω ↦ f_0(ω) conj(K_0(ω)) exp(-α|ω|^2)` is not `μ`-integrable. -/
theorem counterexample_conditionM_toeplitz_integrability {α : ℝ} (hα : 0 < α) :
    let μ : Measure ℂ :=
      volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2)))
    let f₀ : ℂ → ℂ := fun ω : ℂ ↦ Complex.exp (((α / 2 : ℝ) : ℂ) * ω ^ 2)
    Complex.SatisfiesConditionM α μ ∧ Complex.MemFockLp α ∞ f₀ ∧
      ¬ Integrable
        (fun ω : ℂ ↦ f₀ ω * conj (Complex.fockRawKernel α 0 ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))
        μ := by
  intro μ f₀
  have hdens_meas : Measurable (fun ω : ℂ ↦ ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))) := by
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.satisfiesConditionM_iff_hasFiniteBerezinMeasure_two,
      Complex.hasFiniteBerezinMeasure_iff]
    intro z
    rw [integrable_withDensity_iff hdens_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hdom_vol : Integrable
        (fun ω : ℂ ↦ Real.exp ((21 * α / 4) * ‖z‖ ^ 2) *
          Real.exp (-(α / 8) * ‖z - ω‖ ^ 2)) volume := by
      have h0 : Integrable (fun ω : ℂ ↦ ((α / 8) / π) * Real.exp (-(α / 8) * ‖ω‖ ^ 2)) volume := by
        simpa using (Complex.integrable_gaussianPlanarMeasure_iff (by positivity : 0 ≤ α / 8)).mp
          (Complex.integrable_norm_pow_gaussianPlanarMeasure (by positivity : 0 < α / 8) 0)
      have hc : (α / 8) / π ≠ 0 := by positivity
      exact ((((integrable_const_mul_iff hc.isUnit _).mp h0).comp_sub_right z).congr
        (.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])).const_mul _
    have hcont : Continuous (fun ω : ℂ ↦
        Real.exp (-(α * 2 / 2) * ‖z - ω‖ ^ 2) *
          (ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))).toReal) := by
      have heq : (fun ω : ℂ ↦ Real.exp (-(α * 2 / 2) * ‖z - ω‖ ^ 2) *
          (ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))).toReal) =
          fun ω : ℂ ↦ Real.exp (-(α * 2 / 2) * ‖z - ω‖ ^ 2) *
            Real.exp ((3 * α / 4) * ‖ω‖ ^ 2) := by
        ext ω; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [heq]; fun_prop
    refine hdom_vol.mono' hcont.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : ‖ω‖ ≤ ‖z - ω‖ + ‖z‖ := by
      calc ‖ω‖ = ‖z - (z - ω)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖z - ω‖ := norm_sub_le _ _
        _ = ‖z - ω‖ + ‖z‖ := add_comm _ _
    have hsq : ‖ω‖ ^ 2 ≤ (7 / 6 : ℝ) * ‖z - ω‖ ^ 2 + 7 * ‖z‖ ^ 2 := by
      have h1 : ‖ω‖ ^ 2 ≤ (‖z - ω‖ + ‖z‖) ^ 2 := by nlinarith [norm_nonneg ω]
      have h2 : 0 ≤ (‖z - ω‖ - 6 * ‖z‖) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  · have hf0_diff : Differentiable ℂ f₀ := by
      change Differentiable ℂ fun ω : ℂ ↦ Complex.exp (((α / 2 : ℝ) : ℂ) * ω ^ 2)
      fun_prop
    refine (norm_fockAlphaNorm_top_le_of_forall hf0_diff zero_le_one fun ω ↦ ?_).1
    dsimp only [f₀]
    rw [Complex.norm_exp, Complex.fockWeightAlpha_apply, ← Real.exp_add, Real.exp_le_one_iff]
    have hre : (((α / 2 : ℝ) : ℂ) * ω ^ 2).re = (α / 2) * (ω.re ^ 2 - ω.im ^ 2) := by
      simp [sq, Complex.mul_re]
    rw [hre, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg ω.im]
  · intro hint
    dsimp only [μ] at hint
    have hint0 :=
      (integrable_withDensity_iff hdens_meas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hint.norm
    have hint_norm : Integrable
        (fun ω : ℂ ↦ ‖(ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))).toReal •
          (f₀ ω * conj (Complex.fockRawKernel α 0 ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))‖)
        volume :=
      hint0.congr (.of_forall fun ω ↦ by
        dsimp only
        simp only [Complex.real_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
        ring)
    let S : ℝ → Set ℂ := fun R ↦ {ω : ℂ | 0 ≤ ω.re ∧ ω.re ≤ R ∧ -1 ≤ ω.im ∧ ω.im ≤ 1}
    have hS_meas : ∀ R : ℝ, MeasurableSet (S R) := fun R ↦ by
      have heq : S R = Complex.measurableEquivRealProd ⁻¹' (Icc 0 R ×ˢ Icc (-1) 1) := by
        ext ω
        simp only [S, mem_ofPred_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod,
          mem_Icc]
        tauto
      rw [heq]
      exact Complex.measurableEquivRealProd.measurableSet_preimage.mpr
        (measurableSet_Icc.prod measurableSet_Icc)
    have hS_vol : ∀ R : ℝ, 0 ≤ R → volume (S R) = ENNReal.ofReal (2 * R) := fun R hR ↦ by
      have heq : S R = Complex.measurableEquivRealProd ⁻¹' (Icc 0 R ×ˢ Icc (-1) 1) := by
        ext ω
        simp only [S, mem_ofPred_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod,
          mem_Icc]
        tauto
      rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
        show (1 : ℝ) - (-1) = 2 by ring, ← ENNReal.ofReal_mul hR, mul_comm]
    let c : ℝ := Real.exp (-(3 * α / 4))
    have hc_pos : 0 < c := Real.exp_pos _
    have hbound_R : ∀ R : ℝ, 0 ≤ R →
        c * (2 * R) ≤ ∫ ω : ℂ, ‖(ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))).toReal •
          (f₀ ω * conj (Complex.fockRawKernel α 0 ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))‖ := by
      intro R hR
      calc c * (2 * R)
          = ∫ _ in S R, c := by
              rw [setIntegral_const, Measure.real, hS_vol R hR,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in S R, ‖(ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))).toReal •
              (f₀ ω * conj (Complex.fockRawKernel α 0 ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))‖ := by
              refine setIntegral_mono_on
                (integrableOn_const (by rw [hS_vol R hR]; exact ENNReal.ofReal_ne_top))
                hint_norm.integrableOn (hS_meas R) fun ω hω ↦ ?_
              dsimp only [c, f₀, smul_eq_mul]
              rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, norm_mul, norm_mul,
                norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
                Complex.norm_exp, Complex.norm_conj, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              have hker0 : ‖Complex.fockRawKernel α 0 ω‖ = 1 := by
                change ‖Complex.exp ((α : ℂ) * conj 0 * ω)‖ = 1; simp
              rw [hker0, mul_one, ← Real.exp_add, ← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hre : (((α / 2 : ℝ) : ℂ) * ω ^ 2).re = (α / 2) * (ω.re ^ 2 - ω.im ^ 2) := by
                simp [sq, Complex.mul_re]
              rw [hre, Complex.sq_norm, Complex.normSq_apply]
              rcases hω with ⟨_, _, him1, him2⟩
              have him_sq : ω.im ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg ω.re]
        _ ≤ ∫ ω : ℂ, ‖(ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))).toReal •
              (f₀ ω * conj (Complex.fockRawKernel α 0 ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))‖ :=
              setIntegral_le_integral hint_norm (.of_forall fun _ ↦ norm_nonneg _)
    set I : ℝ := ∫ ω : ℂ, ‖(ENNReal.ofReal (Real.exp ((3 * α / 4) * ‖ω‖ ^ 2))).toReal •
      (f₀ ω * conj (Complex.fockRawKernel α 0 ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ))‖
    have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
    have hcontra := hbound_R ((I + 1) / (2 * c)) (by positivity)
    have heq : c * (2 * ((I + 1) / (2 * c))) = I + 1 := by field_simp [hc_pos.ne']
    linarith

theorem exists_seq_cocompact_ge_of_not_tendsto {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hnot : ¬ Tendsto f (cocompact ℂ) (𝓝 0)) :
    ∃ ε > 0, ∃ z : ℕ → ℂ, Tendsto z atTop (cocompact ℂ) ∧ ∀ n : ℕ, ε ≤ ‖f (z n)‖ := by
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hex : ∀ n : ℕ, ∃ z : ℂ, z ∉ closedBall (0 : ℂ) (n : ℝ) ∧ ε ≤ ‖f z‖ := fun n ↦ by
    have hmem_co : (closedBall (0 : ℂ) (n : ℝ))ᶜ ∈ cocompact ℂ :=
      mem_cocompact.mpr ⟨closedBall 0 n, isCompact_closedBall 0 n, Subset.rfl⟩
    rcases (hfreq.and_eventually hmem_co).exists with ⟨z, hz_ge, hz_out⟩
    exact ⟨z, hz_out, by simpa [dist_zero_right] using hz_ge⟩
  choose z hz_out hz_ge using hex
  refine ⟨ε, hε, z, ?_, hz_ge⟩
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  rw [Filter.eventually_atTop]
  refine ⟨⌈max R 0⌉₊ + 1, fun n hn hmem ↦ ?_⟩
  have hn_out : (n : ℝ) < ‖z n‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hz_out n
  have hzr : ‖z n‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hKR hmem)).trans (le_max_left R 0)
  have hle : max R 0 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hn))
  linarith

/-- Theorem 4.2 (`main.tex:454-481`): `T_μ` is compact on `F_α^∞` if and only if
`\tilde{μ}_t ∈ C_0(ℂ)` (`0 < α`, `0 < t`). -/
theorem isCompactToeplitzMeasure_iff_tendsto_cocompact_berezinMeasure {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (μ : Measure ℂ) :
    IsCompactToeplitzMeasure α μ ↔
      Complex.HasFiniteBerezinMeasure α t μ ∧
        Tendsto (Complex.berezinMeasure α t μ) (cocompact ℂ) (𝓝 0) := by
  constructor
  · rintro ⟨hbdd, hcomp⟩
    obtain ⟨hfin_t, _⟩ :=
      (isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure hα ht μ).mp hbdd
    obtain ⟨hfin2, _⟩ :=
      (isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure hα two_pos μ).mp hbdd
    have : IsLocallyFiniteMeasure μ := hfin_t.isLocallyFiniteMeasure hα ht.le
    refine ⟨hfin_t, ?_⟩
    refine ((Complex.tendsto_berezinMeasure_cocompact_iff hα two_pos ht μ).mp ⟨hfin2, ?_⟩).2
    by_contra hnot
    obtain ⟨ε, hε, z, hz_co, hz_ge⟩ := exists_seq_cocompact_ge_of_not_tendsto hnot
    let f : ℕ → ℂ → ℂ := fun n ↦ Complex.fockNormKernelFun α (z n)
    have hf_bln : BoundedLocallyNull α ∞ f := by
      refine ⟨fun n ↦ Complex.memFockLp_fockNormKernelFun hα (le_top : (1 : ℝ≥0∞) ≤ ∞) (z n),
        ⟨1, fun n ↦ le_of_eq
          (Complex.fockAlphaNorm_fockNormKernelFun hα (le_top : (1 : ℝ≥0∞) ≤ ∞) (z n))⟩,
        ?_⟩
      rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp
        (Complex.tendstoLocallyUniformly_fockNormKernelFun hα)) K hK
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε' hε'
      exact hz_co.eventually (hunif ε' hε')
    have hlow : ∀ n : ℕ, ε ≤ Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ (f n)) := fun n ↦ by
      have hTn := (hbdd.2.choose_spec.2 (f n) (hf_bln.1 n)).1
      have hdiag := fockInner_toeplitzMeasureFun_fockNormKernelFun hα (z n) hTn
      calc ε ≤ ‖Complex.berezinMeasure α 2 μ (z n)‖ := hz_ge n
        _ = ‖((Complex.berezinMeasure α 2 μ (z n) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖fockInner α (toeplitzMeasureFun α μ (f n)) (f n)‖ := by rw [hdiag]
        _ ≤ Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ (f n)) :=
              norm_fockInner_fockNormKernelFun_le hα hTn (z n)
    linarith [ge_of_tendsto' (hcomp f hf_bln) hlow]
  · rintro ⟨hfin_t, hc0_t⟩
    have hLp_t : MemLp (Complex.berezinMeasure α t μ) ∞ volume :=
      memLp_top_of_continuous_of_tendsto_cocompact
        (hfin_t.continuous_berezinMeasure (by positivity)) hc0_t
    have hbdd : IsBoundedToeplitzMeasure α μ :=
      (isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure hα ht μ).mpr ⟨hfin_t, hLp_t⟩
    have : IsLocallyFiniteMeasure μ := hfin_t.isLocallyFiniteMeasure hα ht.le
    obtain ⟨hfin1, hc0_1⟩ :=
      (Complex.tendsto_berezinMeasure_cocompact_iff hα ht one_pos μ).mp ⟨hfin_t, hc0_t⟩
    obtain ⟨hfin_half, _⟩ :=
      (Complex.memLp_berezinMeasure_iff hα ht (by norm_num : (0 : ℝ) < 1 / 2)
        (le_top : (1 : ℝ≥0∞) ≤ ∞) μ).mp ⟨hfin_t, hLp_t⟩
    refine ⟨hbdd, fun f hf ↦ ?_⟩
    rcases hf with ⟨hf_mem, ⟨M, hM⟩, hf_loc⟩
    let M₁ : ℝ := max M 0
    have hM₁ : 0 ≤ M₁ := le_max_right M 0
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK, hK_out⟩ := mem_cocompact.mp
      (Metric.tendsto_nhds.mp hc0_1 (ε / (2 * (M₁ + 1))) (by positivity))
    obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max R₀ 0
    have hint_half : Integrable (fun ω : ℂ ↦ Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)) μ :=
      ((Complex.hasFiniteBerezinMeasure_iff α (1 / 2) μ).mp hfin_half 0).congr
        (.of_forall fun ω ↦ by ring_nf)
    let C_R : ℝ := (α / π) * Real.exp ((α / 2) * R ^ 2)
    have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; positivity
    let g_dom : ℕ → ℂ → ℝ := fun n ω ↦
      C_R * (‖f n ω‖ * Complex.fockWeightAlpha α ω) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)
    have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g_dom n) μ := fun n ↦ by
      have hcont : Continuous (g_dom n) := by
        have hfc := (hf_mem n).1.continuous; dsimp only [g_dom]; fun_prop
      exact hcont.aestronglyMeasurable
    have hg_lim : Tendsto (fun n : ℕ ↦ ∫ ω : ℂ, g_dom n ω ∂μ) atTop (𝓝 0) := by
      have hdct := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
        (F := g_dom) (f := 0) (fun ω : ℂ ↦ (C_R * M₁) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2))
        (.of_forall hg_meas)
        (.of_forall fun n ↦ .of_forall fun ω ↦ by
          dsimp only [g_dom]
          have hnn_g : 0 ≤ C_R * (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
              Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) :=
            mul_nonneg (mul_nonneg hCR_nn
              (mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α ω)))
              (Real.exp_pos _).le
          rw [Real.norm_eq_abs, abs_of_nonneg hnn_g]
          have hpt := (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (hf_mem n) ω).trans
            ((hM n).trans (le_max_left M 0))
          calc C_R * (‖f n ω‖ * Complex.fockWeightAlpha α ω) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)
              ≤ C_R * M₁ * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by gcongr
            _ = (C_R * M₁) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by ring)
        (hint_half.const_mul _)
        (.of_forall fun ω ↦ by
          simpa [g_dom] using (((tendsto_at_of_tendstoLocallyUniformly hf_loc ω).norm.mul
            tendsto_const_nhds).const_mul C_R).mul tendsto_const_nhds)
      simpa using hdct
    filter_upwards [(Metric.tendsto_nhds.mp hg_lim) (ε / 2) (half_pos hε)] with n hn_int
    have hn_int_lt : ∫ ω : ℂ, g_dom n ω ∂μ < ε / 2 := by
      have hnn : 0 ≤ ∫ ω : ℂ, g_dom n ω ∂μ := integral_nonneg fun _ ↦ by
        dsimp [g_dom]
        exact mul_nonneg (mul_nonneg hCR_nn
          (mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α _)))
          (Real.exp_pos _).le
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hn_int
    have hTn := (hbdd.2.choose_spec.2 (f n) (hf_mem n)).1
    have hnorm_le : Complex.fockAlphaNorm α ∞ (toeplitzMeasureFun α μ (f n)) ≤ ε / 2 := by
      refine (norm_fockAlphaNorm_top_le_of_forall hTn.1 (half_pos hε).le fun z ↦ ?_).2
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [toeplitzMeasureFun_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hdom_g : Integrable (g_dom n) μ :=
          (hint_half.const_mul (C_R * M₁)).mono' (hg_meas n) (.of_forall fun ω ↦ by
            dsimp only [g_dom]
            have hnn_g : 0 ≤ C_R * (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
                Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) :=
              mul_nonneg (mul_nonneg hCR_nn
                (mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α ω)))
                (Real.exp_pos _).le
            rw [Real.norm_eq_abs, abs_of_nonneg hnn_g]
            have hpt := (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (hf_mem n) ω).trans
              ((hM n).trans (le_max_left M 0))
            calc C_R * (‖f n ω‖ * Complex.fockWeightAlpha α ω) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)
                ≤ C_R * M₁ * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by gcongr
              _ = (C_R * M₁) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by ring)
        have hpt_le : (α / π) * ‖∫ ω : ℂ, f n ω * conj (Complex.fockRawKernel α z ω) *
            (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ‖ * Complex.fockWeightAlpha α z ≤
            ∫ ω : ℂ, g_dom n ω ∂μ := by
          calc (α / π) * ‖∫ ω : ℂ, f n ω * conj (Complex.fockRawKernel α z ω) *
                  (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) ∂μ‖ * Complex.fockWeightAlpha α z
              ≤ (α / π) * ((∫ ω : ℂ, ‖f n ω * conj (Complex.fockRawKernel α z ω) *
                  (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)‖ ∂μ) * Complex.fockWeightAlpha α z) := by
                  have h1 := mul_le_mul_of_nonneg_right
                    (norm_integral_le_integral_norm (μ := μ) (fun ω : ℂ ↦
                      f n ω * conj (Complex.fockRawKernel α z ω) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)))
                    (Complex.fockWeightAlpha_nonneg α z)
                  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α / π)
                  linarith
            _ = ∫ ω : ℂ, (α / π) * (‖f n ω * conj (Complex.fockRawKernel α z ω) *
                  (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)‖ * Complex.fockWeightAlpha α z) ∂μ := by
                  rw [← integral_mul_const, ← integral_const_mul]
            _ ≤ ∫ ω : ℂ, g_dom n ω ∂μ := by
                  refine integral_mono_of_nonneg (.of_forall fun _ ↦
                    mul_nonneg (by positivity)
                      (mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α z)))
                    hdom_g (.of_forall fun ω ↦ ?_)
                  dsimp only [g_dom, C_R]
                  have hreassoc : ‖f n ω * conj (Complex.fockRawKernel α z ω) *
                      (Real.exp (-α * ‖ω‖ ^ 2) : ℂ)‖ * Complex.fockWeightAlpha α z =
                      ‖f n ω‖ * (‖conj (Complex.fockRawKernel α z ω)‖ *
                        (Real.exp (-α * ‖ω‖ ^ 2) * Complex.fockWeightAlpha α z)) := by
                    rw [norm_mul, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (Real.exp_pos _).le]
                    ring
                  rw [hreassoc, norm_conj_fockRawKernel_mul_weights]
                  have hquad0 :
                      -(α / 2) * ‖z - ω‖ ^ 2 ≤ (α / 2) * R ^ 2 - (α / 4) * ‖0 - ω‖ ^ 2 := by
                    have htri : ‖0 - ω‖ ≤ R + ‖z - ω‖ := by
                      calc ‖0 - ω‖ = ‖(0 - z) + (z - ω)‖ := by ring_nf
                        _ ≤ ‖0 - z‖ + ‖z - ω‖ := norm_add_le _ _
                        _ ≤ R + ‖z - ω‖ := by simpa [dist_zero_right] using hzR
                    have hsq : ‖0 - ω‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖z - ω‖ ^ 2 := by
                      nlinarith [norm_nonneg (0 - ω), norm_nonneg (z - ω), sq_nonneg (R - ‖z - ω‖)]
                    nlinarith
                  have hexp_le : Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) ≤
                      Real.exp ((α / 2) * R ^ 2) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by
                    calc Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)
                        ≤ Real.exp ((α / 2) * R ^ 2 - (α / 4) * ‖0 - ω‖ ^ 2) :=
                          Real.exp_le_exp.mpr hquad0
                      _ = Real.exp ((α / 2) * R ^ 2) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by
                          rw [sub_eq_add_neg, Real.exp_add]; ring_nf
                  have hw_nn : 0 ≤ Complex.fockWeightAlpha α ω :=
                    Complex.fockWeightAlpha_nonneg α ω
                  calc (α / π) * (‖f n ω‖ * (Complex.fockWeightAlpha α ω *
                          Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)))
                      ≤ (α / π) * (‖f n ω‖ * (Complex.fockWeightAlpha α ω *
                          (Real.exp ((α / 2) * R ^ 2) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)))) := by
                        gcongr
                    _ = (α / π) * Real.exp ((α / 2) * R ^ 2) *
                          (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
                          Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by ring
        exact hpt_le.trans hn_int_lt.le
      · have hzK : z ∉ K := fun hmem ↦
          hz (closedBall_subset_closedBall (le_max_left R₀ 0) (hKR₀ hmem))
        have hμ1_lt : Complex.berezinMeasure α 1 μ z < ε / (2 * (M₁ + 1)) := by
          have h1 : dist (Complex.berezinMeasure α 1 μ z) 0 < ε / (2 * (M₁ + 1)) := hK_out hzK
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (Complex.berezinMeasure_nonneg hα.le 1 μ z)] at h1
          exact h1
        have hfn_le : Complex.fockAlphaNorm α ∞ (f n) ≤ M₁ :=
          (hM n).trans (le_max_left M 0)
        calc ‖toeplitzMeasureFun α μ (f n) z‖ * Complex.fockWeightAlpha α z
            ≤ Complex.fockAlphaNorm α ∞ (f n) * Complex.berezinMeasure α 1 μ z :=
              norm_toeplitzMeasureFun_mul_exp_le hα (hf_mem n) hfin1 z
          _ ≤ M₁ * (ε / (2 * (M₁ + 1))) :=
              mul_le_mul hfn_le hμ1_lt.le (Complex.berezinMeasure_nonneg hα.le 1 μ z) hM₁
          _ ≤ ε / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
              nlinarith [hε]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.fockAlphaNorm_nonneg α ∞ _)]
    exact lt_of_le_of_lt hnorm_le (half_lt_self hε)

end Papers.arxiv_2502_09983
