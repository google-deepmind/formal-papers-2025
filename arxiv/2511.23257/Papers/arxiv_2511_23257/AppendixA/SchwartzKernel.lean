module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2511_23257.AppendixA.Matrix
public import Papers.arxiv_2511_23257.IntervalDistributions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Appendix A: Schwartz Kernel and Bounded Integral Operator (`arXiv:2511.23257v1`)

Formalization of the Schwartz kernel `μ(x, y) = 2π sign(x - y) sin(2π(x - y))`, the bounded
integral operator `muOp` on `L²([0, 1])`, the shifted exponential Hilbert-basis infrastructure on
`[0, 1]`, and the identification of the Fourier-basis matrix elements of `muOp` on `basisULp 1`
with `muEntry` in Appendix A of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real
Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`, lines 1612–1656).

## Main declarations

- **Rank-4 kernel and Schwartz kernel**: `rKernel`, `rKernel_def`, `rKernel_eq`,
  `alphaPer_add_rKernel_eq`, `muKernel`, `muKernel_def`.
- **Bounded integral operator on `L²([0, 1])`**: `muOp`, `coeFn_muOp`, `norm_muOp_le`,
  `integral_muKernel_mul_exp_of_ne`.
- **Shifted exponential bases and Fourier matrix elements**: `memLp_exp_unitIcc`,
  `orthonormal_exp_unitIcc`, `orthogonal_exp_unitIcc_eq_bot`, `inner_basisULp_muOp`.

## Source correspondence

Coverage of `Araki-final-oct25.tex`, Appendix A (
lines 1612–1656):
- Rank-4 kernel `r(x, y)` and sum `α(x - y) + r(x, y)` (`lines 1612–1635`): `rKernel`,
  `rKernel_eq`, `alphaPer_add_rKernel_eq`, `muKernel`.
- Integral operator realization of `μ` on `L²([0, 1])` (`Proposition A.3 (i)`, `lines 1626–1656`):
  `muOp`, `coeFn_muOp`, `norm_muOp_le`, `inner_basisULp_muOp`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2511_23257.AppendixA

/-! ### Part 4: Schwartz kernel and integral operator `muOp` -/

/-- Schwartz kernel `r(x, y)` of the rank-4 operator `R`. -/
@[expose] def rKernel (x y : ℝ) : ℂ :=
  etaFun x * Complex.exp (-2 * Real.pi * Complex.I * y) -
    Complex.exp (2 * Real.pi * Complex.I * x) * xiFun y -
    xiFun x * Complex.exp (2 * Real.pi * Complex.I * y) +
    Complex.exp (-2 * Real.pi * Complex.I * x) * etaFun y

/-- Definitional formula for `rKernel`. -/
theorem rKernel_def (x y : ℝ) :
    rKernel x y = etaFun x * Complex.exp (-2 * Real.pi * Complex.I * y) -
      Complex.exp (2 * Real.pi * Complex.I * x) * xiFun y -
      xiFun x * Complex.exp (2 * Real.pi * Complex.I * y) +
      Complex.exp (-2 * Real.pi * Complex.I * x) * etaFun y := rfl

/-- Explicit simplification `r(x, y) = 4π (x - y) sin(2π(x - y))`. -/
theorem rKernel_eq (x y : ℝ) :
    rKernel x y = ((4 * Real.pi * (x - y) * Real.sin (2 * Real.pi * (x - y)) : ℝ) : ℂ) := by
  simp only [rKernel_def, xiFun_def, etaFun_def, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  rw [ofReal_sin_eq_exp]
  have hp : Complex.exp (2 * Real.pi * Complex.I * x) *
      Complex.exp (-2 * Real.pi * Complex.I * y) =
      Complex.exp (Complex.I * (2 * Real.pi * (x - y) : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm : Complex.exp (-2 * Real.pi * Complex.I * x) *
      Complex.exp (2 * Real.pi * Complex.I * y) =
      Complex.exp (-Complex.I * (2 * Real.pi * (x - y) : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    -2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * x) *
          Complex.exp (-2 * Real.pi * Complex.I * y) -
        Complex.exp (2 * Real.pi * Complex.I * x) *
          (-2 * Real.pi * Complex.I * ((y : ℂ) - 1 / 2) *
            Complex.exp (-2 * Real.pi * Complex.I * y)) -
        -2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) *
          Complex.exp (-2 * Real.pi * Complex.I * x) *
          Complex.exp (2 * Real.pi * Complex.I * y) +
        Complex.exp (-2 * Real.pi * Complex.I * x) *
          (-2 * Real.pi * Complex.I * ((y : ℂ) - 1 / 2) *
            Complex.exp (2 * Real.pi * Complex.I * y))
        = -2 * Real.pi * Complex.I * ((x : ℂ) - y) *
            (Complex.exp (2 * Real.pi * Complex.I * x) *
                Complex.exp (-2 * Real.pi * Complex.I * y) -
              Complex.exp (-2 * Real.pi * Complex.I * x) *
                Complex.exp (2 * Real.pi * Complex.I * y)) := by ring
    _ = _ := by rw [hp, hm]; field_simp; simp only [Complex.I_sq]; ring

/-- On `(0, 1)^2` off the diagonal `x = y`, `α(x - y) + r(x, y) = 2π sign(x - y) sin(2π(x - y))`. -/
theorem alphaPer_add_rKernel_eq {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hxy : x ≠ y) :
    (alphaPer (x - y) : ℂ) + rKernel x y =
      ((2 * Real.pi * Real.sign (x - y) * Real.sin (2 * Real.pi * (x - y)) : ℝ) : ℂ) := by
  rw [alphaPer_def, rKernel_eq, Int.fract]
  norm_cast
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hfl : ⌊x - y⌋ = -1 :=
      Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith [hx.1, hy.2])
    rw [hfl, Real.sign_of_neg (sub_neg.mpr hlt)]; push_cast; ring
  · have hfl : ⌊x - y⌋ = 0 :=
      Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith [hx.2, hy.1])
    rw [hfl, Real.sign_of_pos (sub_pos.mpr hgt)]; push_cast; ring

/-- The Schwartz kernel `μ(x, y) = 2π sign(x - y) sin(2π(x - y))` of `muOp`. -/
@[expose] def muKernel (x y : ℝ) : ℂ :=
  ((2 * Real.pi * Real.sign (x - y) * Real.sin (2 * Real.pi * (x - y)) : ℝ) : ℂ)

/-- Definitional formula for `muKernel`. -/
theorem muKernel_def (x y : ℝ) :
    muKernel x y =
      ((2 * Real.pi * Real.sign (x - y) * Real.sin (2 * Real.pi * (x - y)) : ℝ) : ℂ) := rfl

private theorem measurable_muKernel : Measurable (Function.uncurry muKernel) := by
  have hsign : Measurable Real.sign := by
    change Measurable fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
    exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
  have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  exact Complex.continuous_ofReal.measurable.comp
    (((measurable_const.mul (hsign.comp hsub))).mul
      (Real.continuous_sin.measurable.comp (measurable_const.mul hsub)))

private theorem norm_muKernel_le (x y : ℝ) : ‖muKernel x y‖ ≤ 2 * Real.pi := by
  rw [muKernel_def, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos Real.two_pi_pos]
  have hs1 : |Real.sign (x - y)| ≤ 1 := by
    rcases Real.sign_apply_eq (x - y) with h | h | h <;> simp [h]
  calc
    2 * Real.pi * |Real.sign (x - y)| * |Real.sin (2 * Real.pi * (x - y))|
        ≤ 2 * Real.pi * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
    _ = 2 * Real.pi := by ring

private lemma volume_Icc_zero_one : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private instance instIsFiniteMeasureRestrictUnitIcc :
    IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [volume_Icc_zero_one]; exact ENNReal.one_lt_top

private lemma integrable_unitIcc_of_lp (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Integrable f (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (Lp.memLp f).integrable one_le_two

private lemma integral_norm_unitIcc_le_norm (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∫ y in Set.Icc (0 : ℝ) 1, ‖f y‖ ≤ ‖f‖ := by
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (f := (f : ℝ → ℂ)) one_le_two
    (Lp.aestronglyMeasurable f)
  rw [volume_Icc_zero_one, ENNReal.one_rpow, mul_one,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)] at h12
  have hint : ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖(f : ℝ → ℂ) x‖ₑ =
      ENNReal.ofReal (∫ y in Set.Icc (0 : ℝ) 1, ‖f y‖) :=
    (lintegral_congr fun x ↦ (ofReal_norm _).symm).trans
      (ofReal_integral_eq_lintegral_ofReal (integrable_unitIcc_of_lp f).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  rw [hint] at h12
  have hto := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h12
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at hto

private lemma integrable_muKernel_mul (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (x : ℝ) :
    Integrable (fun y ↦ muKernel x y * f y) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ((integrable_unitIcc_of_lp f).norm.const_mul (2 * Real.pi)).mono'
    ((measurable_muKernel.comp measurable_prodMk_left).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_muKernel_le x y) (norm_nonneg _))

private lemma norm_integral_muKernel_mul_le (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (x : ℝ) : ‖∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * f y‖ ≤ 2 * Real.pi * ‖f‖ := by
  calc
    ‖∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * f y‖
        ≤ ∫ y in Set.Icc (0 : ℝ) 1, (2 * Real.pi) * ‖f y‖ := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono
            (integrable_muKernel_mul f x).norm ((integrable_unitIcc_of_lp f).norm.const_mul _)
            fun y ↦ ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_muKernel_le x y) (norm_nonneg _)
    _ = 2 * Real.pi * ∫ y in Set.Icc (0 : ℝ) 1, ‖f y‖ := integral_const_mul _ _
    _ ≤ 2 * Real.pi * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_unitIcc_le_norm f)
        Real.two_pi_pos.le

private lemma memLp_muOp_fun (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp (fun x ↦ ∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * f y) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.of_bound
    ((measurable_muKernel.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right')
    (2 * Real.pi * ‖f‖) (Filter.Eventually.of_forall (norm_integral_muKernel_mul_le f))

/-- The bounded integral operator `muOp` on `L²([0, 1])` with kernel
`μ(x, y) = 2π sign(x - y) sin(2π(x - y))`. -/
def muOp :
    Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_muOp_fun f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
        change ∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * (f + g) y =
          (∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * f y) +
            ∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * g y
        rw [← integral_add (integrable_muKernel_mul f x) (integrable_muKernel_mul g x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
        change ∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * (c • f) y =
          c • ∫ y in Set.Icc (0 : ℝ) 1, muKernel x y * f y
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    (2 * Real.pi) fun f ↦ by
      refine (Lp.norm_toLp _ (memLp_muOp_fun f)).trans_le ?_
      have hb := eLpNorm_le_of_ae_bound (p := 2) (memLp_muOp_fun f).aestronglyMeasurable
        (Filter.Eventually.of_forall (norm_integral_muKernel_mul_le f))
      rw [volume_Icc_zero_one, ENNReal.one_rpow, one_mul] at hb
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg Real.two_pi_pos.le (norm_nonneg _)) hb

/-- Pointwise almost-everywhere integral formula for `muOp f`. -/
theorem coeFn_muOp (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (muOp f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ ∫ y in (0 : ℝ)..1, muKernel x y * f y := by
  filter_upwards [(memLp_muOp_fun f).coeFn_toLp] with x hx
  dsimp only [muOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

/-- Operator norm bound `‖muOp‖ ≤ 2π`. -/
theorem norm_muOp_le : ‖muOp‖ ≤ 2 * Real.pi :=
  LinearMap.mkContinuous_norm_le _ Real.two_pi_pos.le _

/-- Every pure-imaginary exponential `x ↦ exp(i c x)` belongs to `L²([0, 1])`. -/
theorem memLp_exp_unitIcc (c : ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp (Complex.I * c * x)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.of_bound (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * c * x)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [show Complex.I * c * x = ((c * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])

private lemma inner_exp_unitIcc_left (c : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    inner ℂ ((memLp_exp_unitIcc c).toLp _) f =
      ∫ x in (0 : ℝ)..1, Complex.exp (-Complex.I * c * x) * f x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_exp_unitIcc c).coeFn_toLp] with x hx
  rw [RCLike.inner_apply, hx, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_comm]

/-- For any frequency shift `c₀ : ℝ`, the family `k ↦ exp(i (c₀ + 2π k) x)` is orthonormal in
`L²([0, 1])`. -/
theorem orthonormal_exp_unitIcc (c₀ : ℝ) :
    Orthonormal ℂ (fun k : ℤ ↦ (memLp_exp_unitIcc (c₀ + 2 * Real.pi * k)).toLp _) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_exp_unitIcc_left, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  have heq : ∫ x in Set.Icc (0 : ℝ) 1,
      Complex.exp (-Complex.I * ((c₀ + 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
        ((memLp_exp_unitIcc (c₀ + 2 * Real.pi * k)).toLp _ : ℝ → ℂ) x =
      ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (2 * Real.pi * (k - j : ℤ)) * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_exp_unitIcc (c₀ + 2 * Real.pi * k)).coeFn_toLp] with x hx
    rw [hx, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hc : Complex.I * (2 * Real.pi * ((k - j : ℤ) : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hjk))))
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (Complex.I * (2 * Real.pi * ((k - j : ℤ) : ℂ)) * (1 : ℝ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show Complex.I * (2 * Real.pi * ((k - j : ℤ) : ℂ)) =
          ((k - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I (k - j)
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div,
      ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)]

/-- For any frequency shift `c₀ : ℝ`, the span of `{exp(i (c₀ + 2π k) x)}_{k ∈ ℤ}` has trivial
orthogonal complement in `L²([0, 1])`. -/
theorem orthogonal_exp_unitIcc_eq_bot (c₀ : ℝ) :
    (Submodule.span ℂ (Set.range fun k : ℤ ↦
      (memLp_exp_unitIcc (c₀ + 2 * Real.pi * k)).toLp _))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hfc : ∀ k : ℤ, fourierCoeffOn zero_lt_one
      (fun x : ℝ ↦ Complex.exp (-Complex.I * c₀ * x) * f x) k = 0 := by
    intro k
    have h0 := hf _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_exp_unitIcc_left] at h0
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
    convert h0 using 2
    ext x; rw [smul_eq_mul, fourier_coe_apply]
    simp only [Int.cast_neg]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hL2 : MemLp (fun x : ℝ ↦ Complex.exp (-Complex.I * c₀ * x) * f x) 2
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hmod : MemLp (fun x : ℝ ↦ Complex.exp (-Complex.I * c₀ * x)) ⊤
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      MemLp.of_bound (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * c₀ * x)).aestronglyMeasurable 1 (Filter.Eventually.of_forall
          fun x ↦ by rw [show -Complex.I * c₀ * x = ((-(c₀ * x) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    have hfIoc : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      have h := (Lp.memLp f).restrict (Set.Ioc 0 1)
      rwa [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Icc_self] at h
    exact hmod.fun_mul hfIoc
  have hae := MeasureTheory.IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero
    zero_lt_one (hL2.integrable one_le_two) hfc
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  refine Lp.ext ?_
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))] with x hx h0
  rw [h0]; exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)

private lemma intervalIntegrable_muKernel_mul_exp (a x : ℝ) :
    IntervalIntegrable (fun y ↦ muKernel x y * Complex.exp (Complex.I * a * y)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono'
    ((continuous_const : Continuous fun _ : ℝ ↦ (2 * Real.pi : ℝ)).integrableOn_Ioc)
    ((measurable_muKernel.comp measurable_prodMk_left).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * a * y)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, show Complex.I * a * y = ((a * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact norm_muKernel_le x y

private lemma muKernel_mul_exp_eq_of_sign {a x y s : ℝ} (hs : Real.sign (x - y) = s) :
    muKernel x y * Complex.exp (Complex.I * a * y) =
      (s * Real.pi / Complex.I : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * x) *
            Complex.exp (Complex.I * (a - 2 * Real.pi) * y) -
          Complex.exp (-2 * Real.pi * Complex.I * x) *
            Complex.exp (Complex.I * (a + 2 * Real.pi) * y)) := by
  rw [muKernel_def, hs, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ofReal_sin_eq_exp]
  push_cast
  have h1 : Complex.exp (2 * Real.pi * Complex.I * x) *
      Complex.exp (Complex.I * (a - 2 * Real.pi) * y) =
      Complex.exp (Complex.I * (2 * Real.pi * ((x : ℂ) - y))) *
        Complex.exp (Complex.I * a * y) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-2 * Real.pi * Complex.I * x) *
      Complex.exp (Complex.I * (a + 2 * Real.pi) * y) =
      Complex.exp (-Complex.I * (2 * Real.pi * ((x : ℂ) - y))) *
        Complex.exp (Complex.I * a * y) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [h1, h2]
  field_simp

/-- Explicit integral of `muKernel x y * exp(i a y)` over `y ∈ [0, 1]` for `x ∈ [0, 1]` and
`a ≠ ±2π`. -/
theorem integral_muKernel_mul_exp_of_ne {a : ℝ} (ha1 : a ≠ 2 * Real.pi)
    (ha2 : a ≠ -(2 * Real.pi)) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, muKernel x y * Complex.exp (Complex.I * a * y) =
      ((8 * Real.pi ^ 2 / (4 * Real.pi ^ 2 - a ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * a * x) +
        (Real.pi * (1 + Complex.exp (Complex.I * a))) *
          (Complex.exp (2 * Real.pi * Complex.I * x) / (a - 2 * Real.pi) -
            Complex.exp (-2 * Real.pi * Complex.I * x) / (a + 2 * Real.pi)) := by
  have hf_int := intervalIntegrable_muKernel_mul_exp a x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hx0, hx1⟩))))
    (hf_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hx0, hx1⟩))))]
  have hsm : Complex.I * (a - 2 * Real.pi) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast sub_ne_zero.mpr ha1)
  have hsp : Complex.I * (a + 2 * Real.pi) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (by intro h; apply ha2; linarith))
  have hint_g : ∀ p q : ℝ, ∫ y in p..q,
      (Complex.exp (2 * Real.pi * Complex.I * x) *
          Complex.exp (Complex.I * (a - 2 * Real.pi) * y) -
        Complex.exp (-2 * Real.pi * Complex.I * x) *
          Complex.exp (Complex.I * (a + 2 * Real.pi) * y)) =
      Complex.exp (2 * Real.pi * Complex.I * x) *
          ((Complex.exp (Complex.I * (a - 2 * Real.pi) * q) -
            Complex.exp (Complex.I * (a - 2 * Real.pi) * p)) / (Complex.I * (a - 2 * Real.pi))) -
        Complex.exp (-2 * Real.pi * Complex.I * x) *
           ((Complex.exp (Complex.I * (a + 2 * Real.pi) * q) -
            Complex.exp (Complex.I * (a + 2 * Real.pi) * p)) / (Complex.I * (a + 2 * Real.pi))) :=
    fun p q ↦ by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) p q)
          (Continuous.intervalIntegrable (by fun_prop) p q),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_exp_mul_complex hsm, integral_exp_mul_complex hsp]
  have hleft : ∫ y in (0 : ℝ)..x, muKernel x y * Complex.exp (Complex.I * a * y) =
      (Real.pi / Complex.I) * ∫ y in (0 : ℝ)..x,
        (Complex.exp (2 * Real.pi * Complex.I * x) *
            Complex.exp (Complex.I * (a - 2 * Real.pi) * y) -
          Complex.exp (-2 * Real.pi * Complex.I * x) *
            Complex.exp (Complex.I * (a + 2 * Real.pi) * y)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hx0 fun y hy ↦ by
      simpa using muKernel_mul_exp_eq_of_sign (Real.sign_of_pos (sub_pos.mpr hy.2))
  have hright : ∫ y in x..1, muKernel x y * Complex.exp (Complex.I * a * y) =
      -(Real.pi / Complex.I) * ∫ y in x..1,
        (Complex.exp (2 * Real.pi * Complex.I * x) *
            Complex.exp (Complex.I * (a - 2 * Real.pi) * y) -
          Complex.exp (-2 * Real.pi * Complex.I * x) *
            Complex.exp (Complex.I * (a + 2 * Real.pi) * y)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hx1 fun y hy ↦ by
      simpa using muKernel_mul_exp_eq_of_sign (Real.sign_of_neg (sub_neg.mpr hy.1))
  have hmx : Complex.exp (2 * Real.pi * Complex.I * x) *
      Complex.exp (Complex.I * (a - 2 * Real.pi) * x) = Complex.exp (Complex.I * a * x) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hpx : Complex.exp (-2 * Real.pi * Complex.I * x) *
      Complex.exp (Complex.I * (a + 2 * Real.pi) * x) = Complex.exp (Complex.I * a * x) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hm1 :
      Complex.exp (Complex.I * (a - 2 * Real.pi) * (1 : ℝ)) = Complex.exp (Complex.I * a) := by
    rw [Complex.ofReal_one, mul_one, show Complex.I * (a - 2 * Real.pi) =
        Complex.I * a + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hp1 :
      Complex.exp (Complex.I * (a + 2 * Real.pi) * (1 : ℝ)) = Complex.exp (Complex.I * a) := by
    rw [Complex.ofReal_one, mul_one, show Complex.I * (a + 2 * Real.pi) =
        Complex.I * a + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hd1 : (a : ℂ) - 2 * Real.pi ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ha1
  have hd2 : (a : ℂ) + 2 * Real.pi ≠ 0 := by exact_mod_cast (by intro h; apply ha2; linarith)
  have hd3 : 4 * (Real.pi : ℂ) ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by
    rw [show 4 * (Real.pi : ℂ) ^ 2 - (a : ℂ) ^ 2 = -(((a : ℂ) - 2 * Real.pi) * (a + 2 * Real.pi))
      by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hd1 hd2)
  have hpf : ((8 * Real.pi ^ 2 / (4 * Real.pi ^ 2 - a ^ 2) : ℝ) : ℂ) =
      (-2 * Real.pi) / ((a : ℂ) - 2 * Real.pi) + 2 * Real.pi / ((a : ℂ) + 2 * Real.pi) := by
    push_cast
    rw [div_add_div _ _ hd1 hd2, div_eq_div_iff hd3 (mul_ne_zero hd1 hd2)]
    ring
  have hI_sub : ∀ c u1 u2 v : ℂ,
      (Real.pi : ℂ) / Complex.I * (c * ((u1 - u2) / (Complex.I * v))) =
        -(Real.pi * c * u1 - Real.pi * c * u2) / v := by
    intro c u1 u2 v
    by_cases hv : v = 0
    · subst hv; simp
    · field_simp; simp only [Complex.I_sq]; ring
  have hmx' : ∀ z : ℂ, z * Complex.exp (2 * Real.pi * Complex.I * x) *
      Complex.exp (Complex.I * (a - 2 * Real.pi) * x) = z * Complex.exp (Complex.I * a * x) :=
    fun z ↦ by rw [mul_assoc, hmx]
  have hpx' : ∀ z : ℂ, z * Complex.exp (-2 * Real.pi * Complex.I * x) *
      Complex.exp (Complex.I * (a + 2 * Real.pi) * x) = z * Complex.exp (Complex.I * a * x) :=
    fun z ↦ by rw [mul_assoc, hpx]
  rw [hleft, hright, neg_mul ((Real.pi : ℂ) / Complex.I), hint_g 0 x, hint_g x 1,
    mul_sub ((Real.pi : ℂ) / Complex.I), mul_sub ((Real.pi : ℂ) / Complex.I), hm1, hp1, hpf]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hI_sub, hmx', hpx', mul_one]
  simp only [div_eq_mul_inv]
  ring

private lemma xiCoeff_neg (n : ℤ) : xiCoeff (-n) = -etaCoeff n := by
  rw [xiCoeff_def, etaCoeff_def]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · have hnn : -n ≠ -1 := by omega
    have hd1 : (1 : ℝ) + -(n : ℝ) ≠ 0 := by exact_mod_cast (by omega : 1 + -n ≠ 0)
    have hd2 : (-1 : ℝ) + (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : -1 + n ≠ 0)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnn h).elim), ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
    push_cast; field_simp; ring

private lemma etaCoeff_neg (n : ℤ) : etaCoeff (-n) = -xiCoeff n := by
  have h := congrArg Neg.neg (xiCoeff_neg (-n))
  simpa [neg_neg] using h.symm

private lemma continuous_xiFun : Continuous xiFun := by
  rw [show xiFun = _ from funext xiFun_def]; fun_prop

private lemma continuous_etaFun : Continuous etaFun := by
  rw [show etaFun = _ from funext etaFun_def]; fun_prop

private lemma intervalIntegrable_alphaPer_sub_mul_exp (n : ℤ) (x : ℝ) :
    IntervalIntegrable
      (fun y : ℝ ↦ (alphaPer (x - y) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * y))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : Measurable (fun y : ℝ ↦
      (alphaPer (x - y) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * y)) := by
    have hfl : Measurable (fun y : ℝ ↦ Int.fract (x - y)) :=
      measurable_fract.comp (measurable_const.sub measurable_id)
    have ha : Measurable (fun y : ℝ ↦ alphaPer (x - y)) := by
      have heq : (fun y : ℝ ↦ alphaPer (x - y)) = fun y ↦
          -4 * Real.pi * (Int.fract (x - y) - 1 / 2) * Real.sin (2 * Real.pi * (x - y)) :=
        funext fun y ↦ alphaPer_def (x - y)
      rw [heq]
      exact (measurable_const.mul (hfl.sub measurable_const)).mul
        (Real.continuous_sin.measurable.comp
          (measurable_const.mul (measurable_const.sub measurable_id)))
    exact (Complex.continuous_ofReal.measurable.comp ha).mul
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * n * y)).measurable
  refine Integrable.mono'
    ((continuous_const : Continuous fun _ : ℝ ↦ (4 * Real.pi : ℝ)).integrableOn_Ioc)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show 2 * Real.pi * Complex.I * n * y = ((2 * Real.pi * n * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
    alphaPer_def, abs_mul, abs_mul, abs_mul,
    show |(-4 : ℝ)| = 4 by norm_num, abs_of_pos Real.pi_pos]
  have hf : |Int.fract (x - y) - 1 / 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.fract_nonneg (x - y)], by linarith [Int.fract_lt_one (x - y)]⟩
  calc
    4 * Real.pi * |Int.fract (x - y) - 1 / 2| * |Real.sin (2 * Real.pi * (x - y))|
        ≤ 4 * Real.pi * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
    _ = 4 * Real.pi := by ring

private lemma integral_rKernel_mul_exp (n : ℤ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, rKernel x y * Complex.exp (2 * Real.pi * Complex.I * n * y) =
      (if n = 1 then etaFun x else 0) +
        (etaCoeff n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x) -
        (if n = -1 then xiFun x else 0) -
        (xiCoeff n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x) := by
  have hf_eq : ∀ g : ℝ → ℂ,
      ∫ y in (0 : ℝ)..1, g y * Complex.exp (2 * Real.pi * Complex.I * n * y) =
        fourierCoeffOn zero_lt_one g (-n) := fun g ↦ by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
    congr 1; ext y; rw [smul_eq_mul, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one, neg_neg]
    ring
  let G1 : ℝ → ℂ := fun y ↦ etaFun x *
      (Complex.exp (-2 * Real.pi * Complex.I * y) * Complex.exp (2 * Real.pi * Complex.I * n * y))
  let G2 : ℝ → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * x) *
      (xiFun y * Complex.exp (2 * Real.pi * Complex.I * n * y))
  let G3 : ℝ → ℂ := fun y ↦ xiFun x *
      (Complex.exp (2 * Real.pi * Complex.I * y) * Complex.exp (2 * Real.pi * Complex.I * n * y))
  let G4 : ℝ → ℂ := fun y ↦ Complex.exp (-2 * Real.pi * Complex.I * x) *
      (etaFun y * Complex.exp (2 * Real.pi * Complex.I * n * y))
  have hc1 : Continuous G1 := by dsimp only [G1]; fun_prop
  have hc2 : Continuous G2 :=
    continuous_const.mul (continuous_xiFun.mul (by fun_prop))
  have hc3 : Continuous G3 := by dsimp only [G3]; fun_prop
  have hc4 : Continuous G4 :=
    continuous_const.mul (continuous_etaFun.mul (by fun_prop))
  have hcongr : ∫ y in (0 : ℝ)..1, rKernel x y * Complex.exp (2 * Real.pi * Complex.I * n * y) =
      ∫ y in (0 : ℝ)..1, (((G1 y - G2 y) - G3 y) + G4 y) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      simp only [G1, G2, G3, G4, rKernel_def]; ring
  rw [hcongr,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun y ↦ (G1 y - G2 y) - G3 y) 0 1)
      (hc4.intervalIntegrable 0 1),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun y ↦ G1 y - G2 y) 0 1)
      (hc3.intervalIntegrable 0 1),
    intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
  dsimp only [G1, G2, G3, G4]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show ∫ y in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * y) *
        Complex.exp (2 * Real.pi * Complex.I * n * y) = if (1 : ℤ) = n then 1 else 0 by
      simpa using integral_exp_int_mul 1 n,
    show ∫ y in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * y) *
        Complex.exp (2 * Real.pi * Complex.I * n * y) = if (-1 : ℤ) = n then 1 else 0 by
      simpa using integral_exp_int_mul (-1) n,
    hf_eq xiFun, fourierCoeffOn_xiFun, xiCoeff_neg, hf_eq etaFun, fourierCoeffOn_etaFun,
    etaCoeff_neg]
  simp only [eq_comm, Complex.ofReal_neg]; split_ifs <;> ring

/-- Matrix elements of `muOp` in the Fourier basis `basisULp 1` equal `muEntry m n`. -/
theorem inner_basisULp_muOp (m n : ℤ) :
    inner ℂ (basisULp 1 m) (muOp (basisULp 1 n)) = (muEntry m n : ℂ) := by
  have hcoe_basisU (k : ℤ) :
      (basisULp 1 k : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun x ↦ Complex.exp (2 * Real.pi * Complex.I * k * x) := by
    filter_upwards [coeFn_basisULp 1 k, ae_restrict_mem measurableSet_Icc] with x hx hxm
    rw [hx, basisU_eq_sqrt_of_mem zero_lt_one k hxm]
    simp [div_one]
  have hmop : (muOp (basisULp 1 n) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ ∫ y in (0 : ℝ)..1, muKernel x y * Complex.exp (2 * Real.pi * Complex.I * n * y) := by
    filter_upwards [coeFn_muOp (basisULp 1 n)] with x hx
    rw [hx, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hcoe_basisU n] with y hy
    rw [hy]
  rw [L2.inner_def]
  have hint : ∫ x in Set.Icc (0 : ℝ) 1,
      ⟪(basisULp 1 m : ℝ → ℂ) x, (muOp (basisULp 1 n) : ℝ → ℂ) x⟫_ℂ =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
        ∫ y in (0 : ℝ)..1, muKernel x y * Complex.exp (2 * Real.pi * Complex.I * n * y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hcoe_basisU m, hmop] with x hxm hxo
    rw [RCLike.inner_apply, hxm, hxo, mul_comm, ← Complex.exp_conj]
    simp only [map_mul, map_ofNat, map_intCast, Complex.conj_I, Complex.conj_ofReal]
    congr 1; congr 1; ring
  have hinner_Ioo : ∀ {x : ℝ}, x ∈ Set.Ioo 0 1 →
      ∫ y in (0 : ℝ)..1, muKernel x y * Complex.exp (2 * Real.pi * Complex.I * n * y) =
        (dDiag n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x) +
          (if n = 1 then etaFun x else 0) +
          (etaCoeff n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x) -
          (if n = -1 then xiFun x else 0) -
          (xiCoeff n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x) := by
    intro x hx
    have hmem : x ∈ Set.uIcc (0 : ℝ) 1 := Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩)
    have hmu_int : IntervalIntegrable (fun y : ℝ ↦ muKernel x y *
        Complex.exp (2 * Real.pi * Complex.I * n * y)) volume 0 1 := by
      simpa [show (2 * Real.pi * Complex.I * n : ℂ) = Complex.I * (2 * Real.pi * n : ℝ) by
        push_cast; ring] using intervalIntegrable_muKernel_mul_exp (2 * Real.pi * n) x
    have halp_int := intervalIntegrable_alphaPer_sub_mul_exp n x
    have hrk_cont : Continuous fun y : ℝ ↦ rKernel x y *
        Complex.exp (2 * Real.pi * Complex.I * n * y) := by
      have hrk : Continuous fun y : ℝ ↦ rKernel x y := by
        dsimp only [rKernel]
        exact (((continuous_const.mul (by fun_prop)).sub
          (continuous_const.mul continuous_xiFun)).sub
          (continuous_const.mul (by fun_prop))).add (continuous_const.mul continuous_etaFun)
      exact hrk.mul (by fun_prop)
    have hrk_int : IntervalIntegrable (fun y : ℝ ↦ rKernel x y *
        Complex.exp (2 * Real.pi * Complex.I * n * y)) volume 0 1 :=
      hrk_cont.intervalIntegrable 0 1
    have hsum_eq :
        ∫ y in (0 : ℝ)..1, muKernel x y * Complex.exp (2 * Real.pi * Complex.I * n * y) =
          ∫ y in (0 : ℝ)..1, ((alphaPer (x - y) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * y) +
            rKernel x y * Complex.exp (2 * Real.pi * Complex.I * n * y)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hmu_int.mono_set (Set.uIcc_subset_uIcc_left hmem))
          (hmu_int.mono_set (Set.uIcc_subset_uIcc_right hmem)),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((halp_int.add hrk_int).mono_set (Set.uIcc_subset_uIcc_left hmem))
          ((halp_int.add hrk_int).mono_set (Set.uIcc_subset_uIcc_right hmem))]
      congr 1
      · refine intervalIntegral.integral_congr_Ioo_of_le hx.1.le fun y hy ↦ ?_
        rw [← add_mul, muKernel_def, alphaPer_add_rKernel_eq hx ⟨hy.1, hy.2.trans hx.2⟩ hy.2.ne']
      · refine intervalIntegral.integral_congr_Ioo_of_le hx.2.le fun y hy ↦ ?_
        rw [← add_mul, muKernel_def, alphaPer_add_rKernel_eq hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1.ne]
    rw [hsum_eq, intervalIntegral.integral_add halp_int hrk_int,
      integral_alphaPer_sub_mul_exp, integral_rKernel_mul_exp]
    ring
  rw [hint, intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦
    congrArg (Complex.exp (-2 * Real.pi * Complex.I * m * x) * ·) (hinner_Ioo hx)]
  have hf_eq : ∀ g : ℝ → ℂ,
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) * g x =
        fourierCoeffOn zero_lt_one g m := fun g ↦ by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
    congr 1; ext x; rw [smul_eq_mul, fourier_coe_apply]; simp [div_one]
  let F1 : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * m * x) *
      ((dDiag n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x))
  let F2 : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * m * x) *
      (if n = 1 then etaFun x else 0)
  let F3 : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * m * x) *
      ((etaCoeff n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x))
  let F4 : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * m * x) *
      (if n = -1 then xiFun x else 0)
  let F5 : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * m * x) *
      ((xiCoeff n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x))
  have h1 : Continuous F1 := by dsimp only [F1]; fun_prop
  have h2 : Continuous F2 := by
    dsimp only [F2]
    split_ifs <;> [exact (by fun_prop : Continuous _).mul continuous_etaFun; fun_prop]
  have h3 : Continuous F3 := by dsimp only [F3]; fun_prop
  have h4 : Continuous F4 := by
    dsimp only [F4]
    split_ifs <;> [exact (by fun_prop : Continuous _).mul continuous_xiFun; fun_prop]
  have h5 : Continuous F5 := by dsimp only [F5]; fun_prop
  have hcongr : ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
        ((dDiag n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x) +
          (if n = 1 then etaFun x else 0) +
          (etaCoeff n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x) -
          (if n = -1 then xiFun x else 0) -
          (xiCoeff n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x)) =
      ∫ x in (0 : ℝ)..1, ((((F1 x + F2 x) + F3 x) - F4 x) - F5 x) :=
    intervalIntegral.integral_congr fun x _ ↦ by simp only [F1, F2, F3, F4, F5]; ring
  rw [hcongr,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun x ↦ ((F1 x + F2 x) + F3 x) - F4 x) 0 1)
      (h5.intervalIntegrable 0 1),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun x ↦ (F1 x + F2 x) + F3 x) 0 1)
      (h4.intervalIntegrable 0 1),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun x ↦ F1 x + F2 x) 0 1)
      (h3.intervalIntegrable 0 1),
    intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)]
  dsimp only [F1, F2, F3, F4, F5]
  simp_rw [mul_left_comm (Complex.exp (-2 * Real.pi * Complex.I * m * _)),
    intervalIntegral.integral_const_mul, integral_exp_int_mul]
  rw [show ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
        Complex.exp (2 * Real.pi * Complex.I * x) = if m = 1 then 1 else 0 by
      simpa using integral_exp_int_mul m 1,
    show ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
        Complex.exp (-2 * Real.pi * Complex.I * x) = if m = -1 then 1 else 0 by
      simpa using integral_exp_int_mul m (-1)]
  have he : ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
      (if n = 1 then etaFun x else 0) = if n = 1 then (etaCoeff m : ℂ) else 0 := by
    split_ifs with h
    · rw [hf_eq, fourierCoeffOn_etaFun]
    · simp
  have hx : ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
      (if n = -1 then xiFun x else 0) = if n = -1 then (xiCoeff m : ℂ) else 0 := by
    split_ifs with h
    · rw [hf_eq, fourierCoeffOn_xiFun]
    · simp
  rw [he, hx, muEntry_eq_dDiag_add_rEntry, rEntry_def]
  have hd_eq : (if m = n then dDiag m else 0) = if m = n then dDiag n else 0 := by
    split_ifs with h <;> simp [h]
  push_cast; rw [hd_eq]
  split_ifs <;> push_cast <;> ring

end Papers.arxiv_2511_23257.AppendixA
end
