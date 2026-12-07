module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.OrnsteinUhlenbeck
public import Mathlib.Probability.Kernel.Composition.Comp
public import Papers.arxiv_2501_17054.PDE
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Ornstein--Uhlenbeck Transition Variance, Kernel, and Density PDE

Formalization in Lean 4 under standard Lean axioms of the Ornstein--Uhlenbeck transition
variance $\sigma_t^2 = 1 - \mathrm{e}^{-2t}$, the transition kernel and Gaussian transition
density $p_t(y, x)$, Chapman--Kolmogorov semigroup composition, and the forward/backward
transition-density Fokker--Planck PDEs from `reverse_diff.tex`.

## Main declarations

* `Papers.arxiv_2501_17054.ouVariance`,
  `Papers.arxiv_2501_17054.ouTransitionDensity`,
  `Papers.arxiv_2501_17054.ouEuclideanKernelMeasure_eq_multivariateGaussian`,
  `Papers.arxiv_2501_17054.ouEuclideanKernelMeasure_zero`,
  `Papers.arxiv_2501_17054.ouTransitionKernel`,
  `Papers.arxiv_2501_17054.ouTransitionKernel_comp`,
  `Papers.arxiv_2501_17054.ouTransitionDensity_chapmanKolmogorov`.
* `Papers.arxiv_2501_17054.eucGrad_ouTransitionDensity`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouTransitionDensity`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouTransitionDensity_backward`.

## Source correspondence

`reverse_diff.tex`:
* Section 3.2 (Eq. (3.18)): `ouTransitionDensity`,
  `ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity`.
* Section 4.1 (Eq. (4.5)): `eucGrad_ouTransitionDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Ornstein--Uhlenbeck Transition Variance, Kernel, and Density -/

section TransitionKernelAndDensity

/-- Ornstein--Uhlenbeck transition variance $\sigma_t^2 = 1 - \mathrm{e}^{-2t}$. -/
def ouVariance (t : ℝ) : ℝ :=
  1 - Real.exp (-2 * t)

/-- Definitional unfolding of `ouVariance`. -/
theorem ouVariance_def (t : ℝ) : ouVariance t = 1 - Real.exp (-2 * t) := by
  unfold ouVariance; rfl

/-- Pointwise evaluation of `ouVariance`. -/
@[simp, grind =]
theorem ouVariance_apply (t : ℝ) : ouVariance t = 1 - Real.exp (-2 * t) := by
  unfold ouVariance; rfl

/-- At `t = 0`, `ouVariance 0 = 0`. -/
theorem ouVariance_zero : ouVariance 0 = 0 := by
  simp [ouVariance]

/-- Strict positivity of `ouVariance t` for `t > 0`. -/
theorem ouVariance_pos {t : ℝ} (ht : 0 < t) : 0 < ouVariance t := by
  rw [ouVariance_apply, sub_pos, Real.exp_lt_one_iff]
  linarith

/-- Nonnegativity of `ouVariance t` for `t ≥ 0`. -/
theorem ouVariance_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ouVariance t := by
  rw [ouVariance_apply, sub_nonneg, Real.exp_le_one_iff]
  linarith

/-- `ouVariance t < 1` for all `t : ℝ`. -/
theorem ouVariance_lt_one (t : ℝ) : ouVariance t < 1 := by
  rw [ouVariance_apply, sub_lt_self_iff]
  exact Real.exp_pos _

/-- Bridge to `TauCeti.OrnsteinUhlenbeck.ouVar 1 t`. -/
theorem ouVariance_eq_ouVar (t : ℝ) :
    ouVariance t = TauCeti.OrnsteinUhlenbeck.ouVar 1 t := by
  rw [ouVariance_apply, TauCeti.OrnsteinUhlenbeck.ouVar_def,
    TauCeti.OrnsteinUhlenbeck.expIntegral_of_ne_zero (by norm_num : (-2 * (1 : ℝ)) ≠ 0),
    show (-2 * (1 : ℝ)) * t = -2 * t by ring]
  ring

/-- Time derivative of `ouVariance`: `d/dt (1 - e^{-2t}) = 2 e^{-2t}`. -/
theorem hasDerivAt_ouVariance (t : ℝ) :
    HasDerivAt ouVariance (2 * Real.exp (-2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h2 := (hasDerivAt_const t (1 : ℝ)).fun_sub h1.exp
  refine h2.congr_deriv ?_
  ring

/-- Transition density $p_t(y, x) = \rho(x, t \mid y, 0)$ of the $d$-dimensional standard
Ornstein--Uhlenbeck semigroup on `EuclideanSpace ℝ (Fin d)` for $t > 0$, guarded by `0` on
$t \le 0$. -/
def ouTransitionDensity {d : ℕ} (t : ℝ) (y x : Euc(d)) : ℝ :=
  if t ≤ 0 then 0 else
    (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))

/-- Definitional unfolding of `ouTransitionDensity`. -/
theorem ouTransitionDensity_def {d : ℕ} (t : ℝ) (y x : Euc(d)) :
    ouTransitionDensity t y x =
      if t ≤ 0 then 0 else
        (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) := by
  unfold ouTransitionDensity; rfl

/-- Explicit closed form of `ouTransitionDensity` for `t > 0`. -/
theorem ouTransitionDensity_of_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    ouTransitionDensity t y x =
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) := by
  rw [ouTransitionDensity_def, ite_eq_right (not_le_of_gt ht)]

/-- `ouTransitionDensity t y x = 0` when `t ≤ 0`. -/
theorem ouTransitionDensity_of_nonpos {d : ℕ} {t : ℝ} (ht : t ≤ 0) (y x : Euc(d)) :
    ouTransitionDensity t y x = 0 := by
  rw [ouTransitionDensity_def, ite_eq_left ht]

/-- Strict positivity of `ouTransitionDensity t y x` for `t > 0`. -/
theorem ouTransitionDensity_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    0 < ouTransitionDensity t y x := by
  rw [ouTransitionDensity_of_pos ht]
  have hv : 0 < ouVariance t := ouVariance_pos ht
  positivity

/-- Nonnegativity of `ouTransitionDensity t y x` for all `t, y, x`. -/
theorem ouTransitionDensity_nonneg {d : ℕ} (t : ℝ) (y x : Euc(d)) :
    0 ≤ ouTransitionDensity t y x := by
  by_cases ht : t ≤ 0
  · rw [ouTransitionDensity_of_nonpos ht]
  · exact (ouTransitionDensity_pos (lt_of_not_ge ht) y x).le

/-- Uniform upper bound `ouTransitionDensity t y x ≤ (2 * π * ouVariance t) ^ (-d / 2)` for
`t > 0`. -/
theorem ouTransitionDensity_le {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    ouTransitionDensity t y x ≤ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) := by
  rw [ouTransitionDensity_of_pos ht]
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hexp : Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity :
    0 ≤ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2))

/-- Joint continuity of `ouTransitionDensity` on `(0, ∞) × ℝ^d × ℝ^d`. -/
theorem continuousOn_ouTransitionDensity {d : ℕ} :
    ContinuousOn
      (fun q : ℝ × Euc(d) × Euc(d) ↦ ouTransitionDensity q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hvar : Continuous (fun q : ℝ × Euc(d) × Euc(d) ↦ ouVariance q.1) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  have hpref : ContinuousOn
      (fun q : ℝ × Euc(d) × Euc(d) ↦ (2 * Real.pi * ouVariance q.1) ^ (-(d : ℝ) / 2))
      (Ioi (0 : ℝ) ×ˢ univ) :=
    ContinuousOn.rpow_const ((continuous_const.mul hvar).continuousOn) fun q hq ↦ by
      left; have hv : 0 < ouVariance q.1 := ouVariance_pos hq.1; positivity
  have hdiff : Continuous (fun q : ℝ × Euc(d) × Euc(d) ↦
      q.2.2 - Real.exp (-q.1) • q.2.1) :=
    (continuous_snd.comp continuous_snd).sub
      ((Real.continuous_exp.comp continuous_fst.neg).smul (continuous_fst.comp continuous_snd))
  have harg : ContinuousOn
      (fun q : ℝ × Euc(d) × Euc(d) ↦
        -‖q.2.2 - Real.exp (-q.1) • q.2.1‖ ^ 2 / (2 * ouVariance q.1))
      (Ioi (0 : ℝ) ×ˢ univ) :=
    ContinuousOn.div (hdiff.norm.pow 2).neg.continuousOn (continuous_const.mul hvar).continuousOn
      fun q hq ↦ (mul_pos two_pos (ouVariance_pos hq.1)).ne'
  exact (hpref.mul (Real.continuous_exp.comp_continuousOn harg)).congr fun q hq ↦
    ouTransitionDensity_of_pos hq.1 q.2.1 q.2.2

/-- Joint spatial continuity of `(y, x) ↦ ouTransitionDensity t y x` for fixed `t > 0`. -/
theorem continuous_ouTransitionDensity_pair {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : Euc(d) × Euc(d) ↦ ouTransitionDensity t p.1 p.2) := by
  simp_rw [ouTransitionDensity_of_pos ht]
  have hdiff : Continuous (fun p : Euc(d) × Euc(d) ↦ p.2 - Real.exp (-t) • p.1) :=
    continuous_snd.sub ((continuous_const_smul (Real.exp (-t))).comp continuous_fst)
  exact continuous_const.mul
    (Real.continuous_exp.comp (((hdiff.norm.pow 2).neg).div_const (2 * ouVariance t)))

/-- Spatial continuity of `x ↦ ouTransitionDensity t y x` for fixed `t > 0` and `y`. -/
theorem continuous_ouTransitionDensity_right {d : ℕ} {t : ℝ} (ht : 0 < t) (y : Euc(d)) :
    Continuous (ouTransitionDensity t y) := by
  have heq : ouTransitionDensity t y = fun x ↦
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) :=
    funext (ouTransitionDensity_of_pos ht y)
  rw [heq]
  exact continuous_const.mul
    (Real.continuous_exp.comp
      ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _))

/-- Spatial continuity of `y ↦ ouTransitionDensity t y x` for fixed `t > 0` and `x`. -/
theorem continuous_ouTransitionDensity_left {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    Continuous (fun y ↦ ouTransitionDensity t y x) := by
  have heq : (fun y ↦ ouTransitionDensity t y x) = fun y ↦
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) :=
    funext fun y ↦ ouTransitionDensity_of_pos ht y x
  rw [heq]
  exact continuous_const.mul
    (Real.continuous_exp.comp
      ((((continuous_const.sub (continuous_const_smul (Real.exp (-t)))).norm.pow 2).neg).div_const
        _))

/-- Joint measurability of `ouTransitionDensity`. -/
@[fun_prop]
theorem measurable_ouTransitionDensity {d : ℕ} :
    Measurable (fun q : ℝ × Euc(d) × Euc(d) ↦ ouTransitionDensity q.1 q.2.1 q.2.2) := by
  have hvar : Measurable (fun q : ℝ × Euc(d) × Euc(d) ↦ ouVariance q.1) :=
    measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul measurable_fst))
  have h1 : Measurable fun q : ℝ × Euc(d) × Euc(d) ↦
      (2 * Real.pi * ouVariance q.1) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖q.2.2 - Real.exp (-q.1) • q.2.1‖ ^ 2 / (2 * ouVariance q.1)) := by
    refine ((measurable_const.mul hvar).pow_const _).mul (Real.measurable_exp.comp ?_)
    have hdiff : Measurable (fun q : ℝ × Euc(d) × Euc(d) ↦
        q.2.2 - Real.exp (-q.1) • q.2.1) :=
      (measurable_snd.comp measurable_snd).sub
        ((Real.measurable_exp.comp measurable_fst.neg).smul (measurable_fst.comp measurable_snd))
    exact ((hdiff.norm.pow_const 2).neg).div (measurable_const.mul hvar)
  have hset : MeasurableSet {q : ℝ × Euc(d) × Euc(d) | q.1 ≤ 0} :=
    measurableSet_le measurable_fst measurable_const
  exact Measurable.ite hset measurable_const h1

/-- Measurability of `(y, x) ↦ ouTransitionDensity t y x` for fixed `t`. -/
@[fun_prop]
theorem measurable_ouTransitionDensity_pair {d : ℕ} (t : ℝ) :
    Measurable (fun p : Euc(d) × Euc(d) ↦ ouTransitionDensity t p.1 p.2) :=
  measurable_ouTransitionDensity.comp (measurable_const.prodMk measurable_id)

private lemma toEuclideanLin_smul_one {d : ℕ} (c : ℝ) (v : Euc(d)) :
    Matrix.toEuclideanLin (c • (1 : Matrix (Fin d) (Fin d) ℝ)) v = c • v := by
  simp [Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one]

/-- Bridge between `ouTransitionDensity` and `TauCeti.Probability.multivariateGaussianPDFReal` for
`t > 0`. -/
theorem ouTransitionDensity_eq_multivariateGaussianPDFReal {d : ℕ} {t : ℝ} (ht : 0 < t)
    (y x : Euc(d)) :
    ouTransitionDensity t y x =
      TauCeti.Probability.multivariateGaussianPDFReal (Real.exp (-t) • y)
        (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  set S : Matrix (Fin d) (Fin d) ℝ := ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hdet : S.det = ouVariance t ^ d := by simp [S]
  have hinv : S⁻¹ = (ouVariance t)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [S, smul_mul_smul, one_mul]
    rw [mul_inv_cancel₀ hv.ne', one_smul]
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = ouVariance t ^ (-(d : ℝ) / 2) := by
    rw [hdet, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    congr 1; ring
  have hpref : (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) := by
    rw [Fintype.card_fin, hdet_rpow, ← Real.mul_rpow (by positivity) hv.le]
  have hquad : -⟪x - Real.exp (-t) • y, S⁻¹.toEuclideanLin (x - Real.exp (-t) • y)⟫ / 2 =
      -‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t) := by
    rw [hinv, toEuclideanLin_smul_one, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [ouTransitionDensity_of_pos ht, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hpref, hquad]

/-- **Gaussian bridge for the OU transition measure**: for all `t ≥ 0` and `y : Euc(d)`,
`TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure 1 0 t y` coincides with the multivariate
Gaussian law $\mathcal{N}(\mathrm{e}^{-t} y, (1 - \mathrm{e}^{-2t})\,\mathrm{Id})$. -/
theorem ouEuclideanKernelMeasure_eq_multivariateGaussian {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (y : Euc(d)) :
    TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure 1 0 t y =
      multivariateGaussian (Real.exp (-t) • y)
        (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hS : (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (ouVariance_nonneg ht)
  apply Measure.ext_of_charFun (E := Euc(d))
  ext ξ
  rw [TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure_def, MeasurableEquiv.coe_toLp, charFun_pi,
    charFun_multivariateGaussian hS]
  simp_rw [TauCeti.OrnsteinUhlenbeck.ouKernelMeasure_def, charFun_gaussianReal,
    TauCeti.OrnsteinUhlenbeck.ouMean_def, ← ouVariance_eq_ouVar]
  have hv_coe : ((ouVariance t).toNNReal : ℝ) = ouVariance t :=
    Real.coe_toNNReal _ (ouVariance_nonneg ht)
  simp only [neg_mul, one_mul, PiLp.zero_apply, zero_mul, sub_zero, hv_coe]
  rw [← Complex.exp_sum]
  congr 1
  have hinner : (⟪ξ, Real.exp (-t) • y⟫ : ℂ) * Complex.I =
      ∑ i : Fin d, ((ξ i : ℂ) * (Real.exp (-t) * y i : ℝ) * Complex.I) := by
    rw [PiLp.inner_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real,
      Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have hquad : ((ξ ⬝ᵥ (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ : ℝ) : ℂ) / 2 =
      ∑ i : Fin d, ((ξ i : ℂ) ^ 2 * (ouVariance t : ℂ) / 2) := by
    have h1 : ξ ⬝ᵥ (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ =
        ∑ i : Fin d, ξ i ^ 2 * ouVariance t := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      ring
    rw [h1, Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hinner, hquad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

/-- For `t > 0`, `ouEuclideanKernelMeasure 1 0 t y` has Lebesgue density `ouTransitionDensity t y`.
-/
theorem ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t)
    (y : Euc(d)) :
    TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure 1 0 t y =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ouTransitionDensity t y x)) := by
  have hS : (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (ouVariance_pos ht)
  rw [ouEuclideanKernelMeasure_eq_multivariateGaussian ht.le,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [ouTransitionDensity_eq_multivariateGaussianPDFReal ht]

/-- `ouTransitionDensity t y` is Lebesgue-integrable with integral `1` for every `t > 0`. -/
theorem integrable_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y : Euc(d)) :
    Integrable (ouTransitionDensity t y) volume := by
  refine ⟨(continuous_ouTransitionDensity_right ht y).aestronglyMeasurable, ?_⟩
  have hprob : IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (ouTransitionDensity t y x)) := by
    rw [← ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht y]
    infer_instance
  have hlint : ∫⁻ x : Euc(d), ENNReal.ofReal (ouTransitionDensity t y x) ∂volume = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      (hprob.measure_univ : (volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionDensity t y x)) univ = 1)
  have hnn : ∀ x, ‖ouTransitionDensity t y x‖ₑ = ENNReal.ofReal (ouTransitionDensity t y x) :=
    fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ouTransitionDensity_nonneg t y x)]
  simp_rw [HasFiniteIntegral, hnn, hlint]
  exact ENNReal.one_lt_top

/-- `ouTransitionDensity t y` integrates to `1` over `ℝ^d` for every `t > 0`. -/
theorem integral_ouTransitionDensity_eq_one {d : ℕ} {t : ℝ} (ht : 0 < t) (y : Euc(d)) :
    ∫ x : Euc(d), ouTransitionDensity t y x ∂volume = 1 := by
  have hprob : IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (ouTransitionDensity t y x)) := by
    rw [← ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht y]
    infer_instance
  have hlint : ∫⁻ x : Euc(d), ENNReal.ofReal (ouTransitionDensity t y x) ∂volume = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      (hprob.measure_univ : (volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionDensity t y x)) univ = 1)
  rw [← ENNReal.ofReal_eq_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_ouTransitionDensity ht y)
      (.of_forall (ouTransitionDensity_nonneg t y))]
  exact hlint

/-- For `t = 0`, `ouEuclideanKernelMeasure 1 0 0 y = Measure.dirac y`. -/
theorem ouEuclideanKernelMeasure_zero {d : ℕ} (y : Euc(d)) :
    TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure (n := d) 1 0 0 y = Measure.dirac y := by
  simp [ouEuclideanKernelMeasure_eq_multivariateGaussian le_rfl]

/-- Continuous-time Ornstein--Uhlenbeck Markov transition kernel on `EuclideanSpace ℝ (Fin d)`. -/
def ouTransitionKernel {d : ℕ} (t : ℝ) : Kernel (Euc(d)) (Euc(d)) where
  toFun y := if 0 ≤ t then TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure 1 0 t y else
    Measure.dirac y
  measurable' := by
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      have hfun : (fun y : Euc(d) ↦
          TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure 1 0 t y) =
          fun y ↦ multivariateGaussian (Real.exp (-t) • y)
            (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
        funext (ouEuclideanKernelMeasure_eq_multivariateGaussian ht)
      rw [hfun]
      exact (measurable_multivariateGaussian).comp
        ((continuous_const_smul (Real.exp (-t))).measurable.prodMk measurable_const)
    · simp only [ht, ↓reduceIte]
      exact Measure.measurable_dirac

/-- Evaluation of `ouTransitionKernel t` for `t ≥ 0`. -/
@[simp]
theorem ouTransitionKernel_of_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (y : Euc(d)) :
    ouTransitionKernel t y = TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure 1 0 t y := by
  simp [ouTransitionKernel, ht]

/-- Evaluation of `ouTransitionKernel t` for `t < 0`. -/
theorem ouTransitionKernel_of_neg {d : ℕ} {t : ℝ} (ht : t < 0) (y : Euc(d)) :
    ouTransitionKernel t y = Measure.dirac y := by
  simp [ouTransitionKernel, not_le_of_gt ht]

/-- `ouTransitionKernel t` is a Markov kernel for every `t : ℝ`. -/
instance instIsMarkovKernel_ouTransitionKernel {d : ℕ} (t : ℝ) :
    IsMarkovKernel (ouTransitionKernel (d := d) t) := by
  constructor; intro y
  by_cases ht : 0 ≤ t
  · rw [ouTransitionKernel_of_nonneg ht]; infer_instance
  · rw [ouTransitionKernel_of_neg (lt_of_not_ge ht)]; infer_instance

/-- At `t = 0`, `ouTransitionKernel 0 = Kernel.id`. -/
@[simp]
theorem ouTransitionKernel_zero {d : ℕ} :
    ouTransitionKernel (d := d) 0 = Kernel.id := by
  ext y s hs
  rw [ouTransitionKernel_of_nonneg le_rfl, ouEuclideanKernelMeasure_zero, Kernel.id_apply]

/-- Characteristic function of `ouTransitionKernel t y` for `t ≥ 0`. -/
theorem charFun_ouTransitionKernel {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (y ξ : Euc(d)) :
    charFun (ouTransitionKernel t y) ξ =
      Complex.exp ((⟪ξ, Real.exp (-t) • y⟫ : ℂ) * Complex.I -
        (‖ξ‖ ^ 2 * ouVariance t / 2 : ℂ)) := by
  rw [ouTransitionKernel_of_nonneg ht, ouEuclideanKernelMeasure_eq_multivariateGaussian ht,
    charFun_multivariateGaussian (Matrix.PosSemidef.one.smul (ouVariance_nonneg ht))]
  congr 1
  have h1 : ξ ⬝ᵥ (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ =
      ouVariance t * ‖ξ‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [h1]
  push_cast; ring

/-- **Chapman--Kolmogorov semigroup composition** for `ouTransitionKernel`:
for `s, t ≥ 0`, `ouTransitionKernel t ∘ₖ ouTransitionKernel s = ouTransitionKernel (s + t)`. -/
theorem ouTransitionKernel_comp {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouTransitionKernel (d := d) t ∘ₖ ouTransitionKernel s = ouTransitionKernel (s + t) := by
  ext1 y
  apply Measure.ext_of_charFun (E := Euc(d))
  ext ξ
  have hint_comp : Integrable (fun z : Euc(d) ↦ Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I))
      ((ouTransitionKernel t ∘ₖ ouTransitionKernel s) y) := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun z ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_exp]; simp
  rw [charFun_apply, Kernel.integral_comp hint_comp]
  have hinner : ∀ w : Euc(d),
      (∫ z, Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) ∂(ouTransitionKernel t w)) =
        Complex.exp (-(‖ξ‖ ^ 2 * ouVariance t / 2 : ℂ)) *
          Complex.exp ((⟪Real.exp (-t) • ξ, w⟫ : ℂ) * Complex.I) := fun w ↦ by
    have hch : (∫ z, Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) ∂(ouTransitionKernel t w)) =
        charFun (ouTransitionKernel t w) ξ := rfl
    rw [hch, charFun_ouTransitionKernel ht w ξ, ← Complex.exp_add]
    congr 1
    have hinner_eq : ⟪Real.exp (-t) • ξ, w⟫ = ⟪ξ, Real.exp (-t) • w⟫ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hinner_eq]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  have houter : (∫ w, Complex.exp ((⟪Real.exp (-t) • ξ, w⟫ : ℂ) * Complex.I)
      ∂(ouTransitionKernel s y)) =
      charFun (ouTransitionKernel s y) (Real.exp (-t) • ξ) := by
    simp only [charFun_apply, real_inner_comm]
  rw [houter, charFun_ouTransitionKernel hs y (Real.exp (-t) • ξ), ← Complex.exp_add,
    charFun_ouTransitionKernel (add_nonneg hs ht) y ξ]
  congr 1
  have hnorm : ‖Real.exp (-t) • ξ‖ ^ 2 = Real.exp (-2 * t) * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hinner_y : ⟪Real.exp (-t) • ξ, Real.exp (-s) • y⟫ = ⟪ξ, Real.exp (-(s + t)) • y⟫ := by
    rw [inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
      ← Real.exp_add]
    congr 2; ring
  have hvar : Real.exp (-2 * t) * ouVariance s + ouVariance t = ouVariance (s + t) := by
    simp only [ouVariance_apply]
    have he : Real.exp (-2 * t) * Real.exp (-2 * s) = Real.exp (-2 * (s + t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hnormC : (‖Real.exp (-t) • ξ‖ : ℂ) ^ 2 = ((Real.exp (-2 * t) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hnorm
  have hinnerC : ((⟪Real.exp (-t) • ξ, Real.exp (-s) • y⟫ : ℝ) : ℂ) =
      ((⟪ξ, Real.exp (-(s + t)) • y⟫ : ℝ) : ℂ) := by
    exact_mod_cast hinner_y
  have hvarC : ((Real.exp (-2 * t) * ouVariance s + ouVariance t : ℝ) : ℂ) =
      (ouVariance (s + t) : ℂ) := by
    exact_mod_cast hvar
  rw [hnormC, hinnerC]
  push_cast at hvarC ⊢
  linear_combination (-(‖ξ‖ ^ 2 : ℂ) / 2) * hvarC

/-- Forward measure `μ₀.bind (ouTransitionKernel t)` admits the explicit density
`x ↦ ∫ y, ouTransitionDensity t y x ∂μ₀` with respect to Lebesgue volume for `t > 0`. -/
theorem bind_ouTransitionKernel_eq_withDensity {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 < t) :
    μ₀.bind (ouTransitionKernel t) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (∫ y, ouTransitionDensity t y x ∂μ₀)) := by
  classical
  let Ct : ℝ := (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2)
  have hint (x : Euc(d)) : Integrable (fun y ↦ ouTransitionDensity t y x) μ₀ :=
    (integrable_const Ct).mono'
      (continuous_ouTransitionDensity_left ht x).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (ouTransitionDensity_nonneg t y x)]
        exact ouTransitionDensity_le ht y x)
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), withDensity_apply _ hA,
    ← lintegral_indicator hA]
  simp_rw [ouTransitionKernel_of_nonneg ht.le,
    ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmeas_p : Measurable fun p : Euc(d) × Euc(d) ↦
      if p.2 ∈ A then ENNReal.ofReal (ouTransitionDensity t p.1 p.2) else 0 :=
    Measurable.ite (hA.preimage measurable_snd)
      (measurable_ouTransitionDensity_pair t).ennreal_ofReal measurable_const
  have heq_ind : (fun y ↦ ∫⁻ x, A.indicator (fun z ↦
      ENNReal.ofReal (ouTransitionDensity t y z)) x ∂volume) =
      fun y ↦ ∫⁻ x, (if x ∈ A then ENNReal.ofReal (ouTransitionDensity t y x) else 0) ∂volume := by
    ext y; refine lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
  rw [heq_ind, lintegral_lintegral_swap hmeas_p.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
    exact (ofReal_integral_eq_lintegral_ofReal (hint x)
      (.of_forall fun y ↦ ouTransitionDensity_nonneg t y x)).symm
  · simp [hx]

/-- **Chapman--Kolmogorov integral identity** for `ouTransitionDensity`:
for `s > 0`, `t > 0`, and `y, x : Euc(d)`,
$\int p_s(y, z)\,p_t(z, x)\,\mathrm{d}z = p_{s+t}(y, x)$. -/
theorem ouTransitionDensity_chapmanKolmogorov {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (y x : Euc(d)) :
    ∫ z : Euc(d), ouTransitionDensity s y z * ouTransitionDensity t z x ∂volume =
      ouTransitionDensity (s + t) y x := by
  let lhs : Euc(d) → ℝ := fun z ↦
    ∫ w : Euc(d), ouTransitionDensity s y w * ouTransitionDensity t w z ∂volume
  let Ct : ℝ := (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2)
  have hint_s : Integrable (ouTransitionDensity s y) volume := integrable_ouTransitionDensity hs y
  have hcont_lhs : Continuous lhs := by
    refine continuous_of_dominated (bound := fun w ↦ ouTransitionDensity s y w * Ct)
      (fun z ↦ ((continuous_ouTransitionDensity_right hs y).mul
        (continuous_ouTransitionDensity_left ht z)).aestronglyMeasurable)
      (fun z ↦ .of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ouTransitionDensity_nonneg s y w)
          (ouTransitionDensity_nonneg t w z))]
        exact mul_le_mul_of_nonneg_left (ouTransitionDensity_le ht w z)
          (ouTransitionDensity_nonneg s y w))
      (hint_s.mul_const Ct) (.of_forall fun w ↦
        continuous_const.mul (continuous_ouTransitionDensity_right ht w))
  have hlhs_int (z : Euc(d)) :
      Integrable (fun w : Euc(d) ↦ ouTransitionDensity s y w * ouTransitionDensity t w z)
        volume :=
    (hint_s.mul_const Ct).mono'
      ((continuous_ouTransitionDensity_right hs y).mul
        (continuous_ouTransitionDensity_left ht z)).aestronglyMeasurable
      (.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ouTransitionDensity_nonneg s y w)
          (ouTransitionDensity_nonneg t w z))]
        exact mul_le_mul_of_nonneg_left (ouTransitionDensity_le ht w z)
          (ouTransitionDensity_nonneg s y w))
  have hbind := bind_ouTransitionKernel_eq_withDensity (ouTransitionKernel s y) ht
  have hcomp := congrArg (fun κ : Kernel (Euc(d)) (Euc(d)) ↦ κ y)
    (ouTransitionKernel_comp (d := d) hs.le ht.le)
  rw [Kernel.comp_apply] at hcomp
  rw [hcomp, ouTransitionKernel_of_nonneg (add_pos hs ht).le,
    ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity (add_pos hs ht) y] at hbind
  have hdens_eq : (fun z ↦ ∫ w, ouTransitionDensity t w z ∂(ouTransitionKernel s y)) = lhs := by
    ext z
    rw [ouTransitionKernel_of_nonneg hs.le,
      ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity hs y,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_ouTransitionDensity_right hs y).measurable.ennreal_ofReal
        (.of_forall fun w ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (ouTransitionDensity_nonneg s y w), smul_eq_mul]
  simp_rw [congrFun hdens_eq] at hbind
  have hae : (fun z ↦ ENNReal.ofReal (lhs z)) =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (ouTransitionDensity (s + t) y z) := by
    have h1 := Measure.rnDeriv_withDensity (volume : Measure (Euc(d)))
      hcont_lhs.measurable.ennreal_ofReal
    have h2 := Measure.rnDeriv_withDensity (volume : Measure (Euc(d)))
      (continuous_ouTransitionDensity_right (add_pos hs ht) y).measurable.ennreal_ofReal
    rw [← hbind] at h1
    exact h1.symm.trans h2
  have hae_real : lhs =ᵐ[volume] ouTransitionDensity (s + t) y := by
    filter_upwards [hae] with z hz
    have hlhs_nn : 0 ≤ lhs z := integral_nonneg fun w ↦
      mul_nonneg (ouTransitionDensity_nonneg s y w) (ouTransitionDensity_nonneg t w z)
    simpa [ENNReal.toReal_ofReal hlhs_nn,
      ENNReal.toReal_ofReal (ouTransitionDensity_nonneg (s + t) y z)] using
      congrArg ENNReal.toReal hz
  exact congrFun ((Continuous.ae_eq_iff_eq volume hcont_lhs
    (continuous_ouTransitionDensity_right (add_pos hs ht) y)).mp hae_real) x

end TransitionKernelAndDensity

/-! ### 2. Smoothness, Gradients, PDEs, and Uniform Bounds for `ouTransitionDensity` -/

section TransitionDensityPDE

/-- Spatial Fréchet derivative of `ouTransitionDensity t y` at `x` for `t > 0`. -/
theorem hasFDerivAt_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    HasFDerivAt (ouTransitionDensity t y)
      ((-(ouTransitionDensity t y x / ouVariance t)) • innerSL ℝ (x - Real.exp (-t) • y)) x := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hdiff : HasFDerivAt (fun z : Euc(d) ↦ z - Real.exp (-t) • y)
      (ContinuousLinearMap.id ℝ Euc(d)) x :=
    (hasFDerivAt_id x).sub_const _
  have hnsq : HasFDerivAt (fun z : Euc(d) ↦ ‖z - Real.exp (-t) • y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - Real.exp (-t) • y)) x := by
    refine hdiff.norm_sq.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, nsmul_eq_mul]
    norm_num
  have harg : HasFDerivAt (fun z : Euc(d) ↦ -‖z - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))
      ((-(ouVariance t)⁻¹) • innerSL ℝ (x - Real.exp (-t) • y)) x := by
    have h1 : (fun z : Euc(d) ↦ -‖z - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) =
        fun z ↦ (-(2 * ouVariance t)⁻¹) * ‖z - Real.exp (-t) • y‖ ^ 2 := by
      ext z; ring
    rw [h1]
    refine (hnsq.const_mul (-(2 * ouVariance t)⁻¹)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hv.ne']
  have hexp : HasFDerivAt
      (fun z : Euc(d) ↦ Real.exp (-‖z - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)))
      ((Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) * -(ouVariance t)⁻¹) •
        innerSL ℝ (x - Real.exp (-t) • y)) x := by
    have h := (Real.hasDerivAt_exp
      (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))).comp_hasFDerivAt x harg
    refine h.congr_fderiv ?_
    ext v; simp [smul_smul, mul_comm]
  have htot := hexp.const_mul ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2))
  have heq : (fun z ↦ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖z - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))) =
      ouTransitionDensity t y :=
    funext fun z ↦ (ouTransitionDensity_of_pos ht y z).symm
  rw [heq] at htot
  refine htot.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ouTransitionDensity_of_pos ht y x]
  ring

/-- `ouTransitionDensity t y` is `C^∞` in `x` for every `t > 0`. -/
theorem contDiff_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y : Euc(d)) :
    ContDiff ℝ (⊤ : ℕ∞) (ouTransitionDensity t y) := by
  have heq : ouTransitionDensity t y = fun x ↦
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) :=
    funext (ouTransitionDensity_of_pos ht y)
  rw [heq]
  exact contDiff_const.mul (Real.contDiff_exp.comp
    (((contDiff_norm_sq ℝ (E := Euc(d))).comp (contDiff_id.sub contDiff_const)).neg.div_const
      (2 * ouVariance t)))

/-- **Spatial gradient of the OU transition density**:
$\nabla_x p_t(y, x) = p_t(y, x) \cdot (-(x - \mathrm{e}^{-t} y) / (1 - \mathrm{e}^{-2t}))$
for $t > 0$. -/
theorem eucGrad_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    eucGrad (ouTransitionDensity t y) x =
      (-(ouTransitionDensity t y x / ouVariance t)) • (x - Real.exp (-t) • y) := by
  apply ext_inner_right ℝ; intro v
  rw [inner_eucGrad, (hasFDerivAt_ouTransitionDensity ht y x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]

/-- **Logarithmic spatial score of the OU transition density**:
$\nabla_x \log p_t(y, x) = -\frac{x - \mathrm{e}^{-t} y}{1 - \mathrm{e}^{-2t}}$ for $t > 0$. -/
theorem eucGrad_log_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    eucGrad (fun z ↦ Real.log (ouTransitionDensity t y z)) x =
      (-(ouVariance t)⁻¹) • (x - Real.exp (-t) • y) := by
  have hdiff : DifferentiableAt ℝ (ouTransitionDensity t y) x :=
    (hasFDerivAt_ouTransitionDensity ht y x).differentiableAt
  rw [eucGrad_log hdiff (ouTransitionDensity_pos ht y x), eucGrad_ouTransitionDensity ht y x,
    smul_smul]
  congr 1
  field_simp [(ouTransitionDensity_pos ht y x).ne']

/-- Coordinate partial derivative of `ouTransitionDensity t y` for `t > 0`. -/
theorem eucPartial_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d))
    (i : Fin d) :
    eucPartial i (ouTransitionDensity t y) x =
      -(ouTransitionDensity t y x / ouVariance t) * (x i - Real.exp (-t) * y i) := by
  rw [← eucGrad_coord, eucGrad_ouTransitionDensity ht y x]
  simp [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- Fréchet derivative of `eucPartial j (ouTransitionDensity t y)` at `x` for `t > 0`. -/
theorem hasFDerivAt_eucPartial_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t)
    (j : Fin d) (y x : Euc(d)) :
    HasFDerivAt (eucPartial j (ouTransitionDensity t y))
      (((ouTransitionDensity t y x / ouVariance t ^ 2) * (x j - Real.exp (-t) * y j)) •
          innerSL ℝ (x - Real.exp (-t) • y) -
        (ouTransitionDensity t y x / ouVariance t) • (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ))
      x := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have heq : eucPartial j (ouTransitionDensity t y) = fun z ↦
      (-(ouVariance t)⁻¹ * ouTransitionDensity t y z) * (z j - Real.exp (-t) * y j) := by
    ext z; rw [eucPartial_ouTransitionDensity ht y z j]; ring
  have h1 : HasFDerivAt (fun z : Euc(d) ↦ -(ouVariance t)⁻¹ * ouTransitionDensity t y z)
      ((-(ouVariance t)⁻¹) • ((-(ouTransitionDensity t y x / ouVariance t)) •
        innerSL ℝ (x - Real.exp (-t) • y))) x :=
    (hasFDerivAt_ouTransitionDensity ht y x).const_mul _
  have h2 : HasFDerivAt (fun z : Euc(d) ↦ z j - Real.exp (-t) * y j)
      (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ) x := by
    simpa using ((EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).hasFDerivAt.sub_const
      (Real.exp (-t) * y j))
  rw [heq]
  refine (h1.mul h2).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul]
  field_simp [hv.ne']; ring

/-- Second coordinate partial derivative of `ouTransitionDensity t y` for `t > 0`. -/
theorem eucHessian_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d))
    (i j : Fin d) :
    eucHessian i j (ouTransitionDensity t y) x =
      ouTransitionDensity t y x *
        ((x i - Real.exp (-t) * y i) * (x j - Real.exp (-t) * y j) / ouVariance t ^ 2 -
          if i = j then (ouVariance t)⁻¹ else 0) := by
  classical
  have hv : 0 < ouVariance t := ouVariance_pos ht
  rw [eucHessian_apply, eucPartial_apply,
    (hasFDerivAt_eucPartial_ouTransitionDensity ht j y x).fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul]
  have hinner : ⟪x - Real.exp (-t) • y, EuclideanSpace.single i (1 : ℝ)⟫ =
      x i - Real.exp (-t) * y i := by
    rw [EuclideanSpace.inner_single_right]; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hsingle : (EuclideanSpace.single i (1 : ℝ) : Euc(d)) j = if j = i then 1 else 0 := by
    change (PiLp.single (p := 2) i (1 : ℝ) : Euc(d)) j = _; simp [PiLp.single_apply]
  rw [hinner, hsingle]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; field_simp [hv.ne']
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, sub_zero]; field_simp [hv.ne']; ring

/-- **Spatial Laplacian of the OU transition density** for `t > 0`. -/
theorem eucLaplacian_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    eucLaplacian (ouTransitionDensity t y) x =
      ouTransitionDensity t y x *
        (‖x - Real.exp (-t) • y‖ ^ 2 / ouVariance t ^ 2 - (d : ℝ) / ouVariance t) := by
  rw [eucLaplacian_apply]
  simp_rw [eucHessian_ouTransitionDensity ht y x]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    EuclideanSpace.real_norm_sq_eq]
  congr 1
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Forward Fokker--Planck operator applied to the OU transition density** for `t > 0`. -/
theorem ouFokkerPlanckOp_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    ouFokkerPlanckOp (ouTransitionDensity t y) x =
      ouTransitionDensity t y x *
        ((d : ℝ) - ⟪x - Real.exp (-t) • y, x⟫ / ouVariance t +
          ‖x - Real.exp (-t) • y‖ ^ 2 / ouVariance t ^ 2 - (d : ℝ) / ouVariance t) := by
  have hdiff : DifferentiableAt ℝ (ouTransitionDensity t y) x :=
    (hasFDerivAt_ouTransitionDensity ht y x).differentiableAt
  rw [ouFokkerPlanckOp_eq hdiff, eucGrad_ouTransitionDensity ht y x,
    eucLaplacian_ouTransitionDensity ht y x, inner_smul_left, RCLike.conj_to_real]
  ring

/-- **Forward Fokker--Planck PDE for the OU transition density**:
for every `t > 0` and `x, y : Euc(d)`,
$\partial_t p_t(y, x) = L^*_x [p_t(y, \cdot)](x)$. -/
theorem hasDerivAt_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    HasDerivAt (fun s ↦ ouTransitionDensity s y x)
      (ouFokkerPlanckOp (ouTransitionDensity t y) x) t := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hpref : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * ouVariance s) ^ (-(d : ℝ) / 2))
      ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
        (-(d : ℝ) * Real.exp (-2 * t) / ouVariance t)) t := by
    have hpow := ((hasDerivAt_ouVariance t).const_mul (2 * Real.pi)).rpow_const
      (p := -(d : ℝ) / 2) (Or.inl (by positivity))
    refine hpow.congr_deriv ?_
    have hne : 2 * Real.pi * ouVariance t ≠ 0 := by positivity
    rw [Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp [hne, hv.ne']
  have hdist : HasDerivAt (fun s : ℝ ↦ ‖x - Real.exp (-s) • y‖ ^ 2)
      (2 * ⟪x - Real.exp (-t) • y, Real.exp (-t) • y⟫) t := by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hsub : HasDerivAt (fun s : ℝ ↦ x - Real.exp (-s) • y) (Real.exp (-t) • y) t := by
      convert (hasDerivAt_const t x).sub (he.smul_const y) using 1
      simp [neg_smul]
    exact hsub.norm_sq
  have harg : HasDerivAt
      (fun s : ℝ ↦ -‖x - Real.exp (-s) • y‖ ^ 2 / (2 * ouVariance s))
      (-(⟪x - Real.exp (-t) • y, Real.exp (-t) • y⟫ / ouVariance t) +
        ‖x - Real.exp (-t) • y‖ ^ 2 * Real.exp (-2 * t) / ouVariance t ^ 2) t := by
    refine (hdist.neg.div ((hasDerivAt_ouVariance t).const_mul 2)
      (mul_ne_zero two_ne_zero hv.ne')).congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp [hv.ne']; ring
  have hev : (fun s : ℝ ↦ (2 * Real.pi * ouVariance s) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - Real.exp (-s) • y‖ ^ 2 / (2 * ouVariance s))) =ᶠ[𝓝 t]
      fun s ↦ ouTransitionDensity s y x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (ouTransitionDensity_of_pos hs y x).symm
  refine ((hpref.mul harg.exp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [ouFokkerPlanckOp_ouTransitionDensity ht y x, ouTransitionDensity_of_pos ht y x]
  have he2 : Real.exp (-2 * t) = 1 - ouVariance t := by simp [ouVariance_apply]
  have hiy : ⟪x - Real.exp (-t) • y, Real.exp (-t) • y⟫ =
      ⟪x - Real.exp (-t) • y, x⟫ - ‖x - Real.exp (-t) • y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]; congr 1; abel
  rw [hiy, he2]; field_simp [hv.ne']; ring

/-- Fréchet derivative of `y ↦ ouTransitionDensity t y x` for `t > 0`. -/
theorem hasFDerivAt_left_ouTransitionDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    HasFDerivAt (fun z ↦ ouTransitionDensity t z x)
      ((ouTransitionDensity t y x * Real.exp (-t) / ouVariance t) •
        innerSL ℝ (x - Real.exp (-t) • y)) y := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hdiff : HasFDerivAt (fun z : Euc(d) ↦ x - Real.exp (-t) • z)
      ((-Real.exp (-t)) • ContinuousLinearMap.id ℝ Euc(d)) y := by
    have hs := ((ContinuousLinearMap.id ℝ Euc(d)).hasFDerivAt (x := y)).const_smul
      (Real.exp (-t))
    refine ((hasFDerivAt_const x y).sub hs).congr_fderiv ?_
    ext v; simp [neg_smul]
  have hnsq : HasFDerivAt (fun z : Euc(d) ↦ ‖x - Real.exp (-t) • z‖ ^ 2)
      ((-2 * Real.exp (-t)) • innerSL ℝ (x - Real.exp (-t) • y)) y := by
    refine hdiff.norm_sq.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, inner_smul_right]
    ring
  have harg : HasFDerivAt
      (fun z : Euc(d) ↦ -‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t))
      ((Real.exp (-t) / ouVariance t) • innerSL ℝ (x - Real.exp (-t) • y)) y := by
    have h1 : (fun z : Euc(d) ↦ -‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t)) =
        fun z ↦ (-(2 * ouVariance t)⁻¹) * ‖x - Real.exp (-t) • z‖ ^ 2 := funext fun z ↦ by ring
    rw [h1]
    refine (hnsq.const_mul (-(2 * ouVariance t)⁻¹)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hv.ne']
  have hexp := (Real.hasDerivAt_exp
    (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))).comp_hasFDerivAt y harg
  have htot := hexp.const_mul ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2))
  change HasFDerivAt (fun z ↦ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t))) _ y at htot
  have heq : (fun z ↦ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t))) =
      fun z ↦ ouTransitionDensity t z x := funext fun z ↦ (ouTransitionDensity_of_pos ht z x).symm
  rw [heq] at htot
  refine htot.congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ouTransitionDensity_of_pos ht y x]
  ring

/-- **Kolmogorov backward PDE for the OU transition density** in the starting state `y`:
for every `t > 0` and `y, x : Euc(d)`,
$\partial_t p_t(y, x) = L_y [p_t(\cdot, x)](y) =
-\langle y, \nabla_y p_t(y, x) \rangle + \Delta_y p_t(y, x)$. -/
theorem hasDerivAt_ouTransitionDensity_backward {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    HasDerivAt (fun s ↦ ouTransitionDensity s y x)
      (ouGenerator (fun z ↦ ouTransitionDensity t z x) y) t := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hgrad : eucGrad (fun z ↦ ouTransitionDensity t z x) y =
      (ouTransitionDensity t y x * Real.exp (-t) / ouVariance t) • (x - Real.exp (-t) • y) := by
    apply ext_inner_right ℝ; intro v
    rw [inner_eucGrad, (hasFDerivAt_left_ouTransitionDensity ht y x).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  have hpart (i : Fin d) : eucPartial i (fun z ↦ ouTransitionDensity t z x) = fun z ↦
      (Real.exp (-t) / ouVariance t * ouTransitionDensity t z x) *
        (x i - Real.exp (-t) * z i) := by
    ext z
    have hgz : eucGrad (fun w ↦ ouTransitionDensity t w x) z =
        (ouTransitionDensity t z x * Real.exp (-t) / ouVariance t) •
          (x - Real.exp (-t) • z) := by
      apply ext_inner_right ℝ; intro v
      rw [inner_eucGrad, (hasFDerivAt_left_ouTransitionDensity ht z x).fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
        RCLike.conj_to_real]
    rw [← eucGrad_coord, hgz]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hhess (i : Fin d) : eucHessian i i (fun z ↦ ouTransitionDensity t z x) y =
      ouTransitionDensity t y x * Real.exp (-2 * t) *
        ((x i - Real.exp (-t) * y i) ^ 2 / ouVariance t ^ 2 - (ouVariance t)⁻¹) := by
    have h1 :=
      (hasFDerivAt_left_ouTransitionDensity ht y x).const_mul (Real.exp (-t) / ouVariance t)
    have h2 : HasFDerivAt (fun z : Euc(d) ↦ x i - Real.exp (-t) * z i)
        ((-Real.exp (-t)) • (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ)) y := by
      have hp := ((EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul
        (Real.exp (-t))
      refine ((hasFDerivAt_const (x i) y).sub hp).congr_fderiv ?_
      ext v; simp [PiLp.proj_apply]
    have hprod := h1.mul h2
    change HasFDerivAt (fun z ↦ (Real.exp (-t) / ouVariance t * ouTransitionDensity t z x) *
      (x i - Real.exp (-t) * z i)) _ y at hprod
    rw [eucHessian_apply, hpart i, eucPartial_apply, hprod.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul]
    have hinner : ⟪x - Real.exp (-t) • y, EuclideanSpace.single i (1 : ℝ)⟫ =
        x i - Real.exp (-t) * y i := by
      rw [EuclideanSpace.inner_single_right]; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hs1 : (EuclideanSpace.single i (1 : ℝ) : Euc(d)) i = 1 := by
      change (PiLp.single (p := 2) i (1 : ℝ) : Euc(d)) i = 1; simp
    have he2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hinner, hs1, he2]
    field_simp [hv.ne']; ring
  have hlap : eucLaplacian (fun z ↦ ouTransitionDensity t z x) y =
      ouTransitionDensity t y x * Real.exp (-2 * t) *
        (‖x - Real.exp (-t) • y‖ ^ 2 / ouVariance t ^ 2 - (d : ℝ) / ouVariance t) := by
    rw [eucLaplacian_apply]; simp_rw [hhess]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
      EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, div_eq_mul_inv]
  have heq_op : ouGenerator (fun z ↦ ouTransitionDensity t z x) y =
      ouFokkerPlanckOp (ouTransitionDensity t y) x := by
    rw [ouGenerator_apply, hgrad, hlap, ouFokkerPlanckOp_ouTransitionDensity ht y x,
      inner_smul_right]
    have he2 : Real.exp (-2 * t) = 1 - ouVariance t := by simp [ouVariance_apply]
    have hiy : ⟪y, x - Real.exp (-t) • y⟫ * Real.exp (-t) =
        ⟪x - Real.exp (-t) • y, x⟫ - ‖x - Real.exp (-t) • y‖ ^ 2 := by
      rw [mul_comm _ (Real.exp (-t)), ← real_inner_smul_left]
      conv_lhs => rw [real_inner_comm]
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]
      congr 1; abel
    have hstep : -⟪y, x - Real.exp (-t) • y⟫ *
        (ouTransitionDensity t y x * Real.exp (-t) / ouVariance t) =
        ouTransitionDensity t y x *
          (-(⟪x - Real.exp (-t) • y, x⟫ - ‖x - Real.exp (-t) • y‖ ^ 2) / ouVariance t) := by
      calc -⟪y, x - Real.exp (-t) • y⟫ *
            (ouTransitionDensity t y x * Real.exp (-t) / ouVariance t)
          = -(ouTransitionDensity t y x / ouVariance t) *
              (⟪y, x - Real.exp (-t) • y⟫ * Real.exp (-t)) := by ring
        _ = _ := by rw [hiy]; ring
    rw [show -(ouTransitionDensity t y x * Real.exp (-t) / ouVariance t *
        ⟪y, x - Real.exp (-t) • y⟫) = -⟪y, x - Real.exp (-t) • y⟫ *
        (ouTransitionDensity t y x * Real.exp (-t) / ouVariance t) by ring, hstep, he2]
    field_simp [hv.ne']; ring
  rw [heq_op]
  exact hasDerivAt_ouTransitionDensity ht y x

/-! ### Uniform space-time bounds for differentiation under `∫ ... ∂μ₀` -/

private lemma abs_mul_exp_neg_half_sq_le_one (u : ℝ) :
    |u| * Real.exp (-u ^ 2 / 2) ≤ 1 := by
  have hexp : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (u ^ 2 / 2)
  have hpoly : |u| ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (hpoly.trans hexp)

private lemma sq_mul_exp_neg_half_sq_le_two (u : ℝ) :
    u ^ 2 * Real.exp (-u ^ 2 / 2) ≤ 2 := by
  have hexp : u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma ouVariance_mono {s t : ℝ} (hst : s ≤ t) : ouVariance s ≤ ouVariance t := by
  simp only [ouVariance_apply]
  linarith [Real.exp_le_exp.mpr (by linarith : -2 * t ≤ -2 * s)]

private lemma ouPrefactor_antitone (d : ℕ) {t₁ t : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t) :
    (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) ≤
      (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) := by
  have hv₁ : 0 < ouVariance t₁ := ouVariance_pos ht₁
  have hv_le : ouVariance t₁ ≤ ouVariance t := ouVariance_mono ht
  have hv : 0 < ouVariance t := hv₁.trans_le hv_le
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
    (by nlinarith [Real.pi_pos]) (by positivity))

/-- Uniform bound on `‖fderiv ℝ (ouTransitionDensity t y) x‖` for `0 < t₁ ≤ t`. -/
theorem norm_fderiv_ouTransitionDensity_le {d : ℕ} {t₁ t : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t)
    (y x : Euc(d)) :
    ‖fderiv ℝ (ouTransitionDensity t y) x‖ ≤
      (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) / Real.sqrt (ouVariance t₁) := by
  have ht_pos : 0 < t := ht₁.trans_le ht
  have hv₁ : 0 < ouVariance t₁ := ouVariance_pos ht₁
  have hv : 0 < ouVariance t := ouVariance_pos ht_pos
  rw [(hasFDerivAt_ouTransitionDensity ht_pos y x).fderiv, norm_smul, Real.norm_eq_abs]
  have hin : ‖innerSL ℝ (x - Real.exp (-t) • y)‖ ≤ ‖x - Real.exp (-t) • y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm _ v
  set r := ‖x - Real.exp (-t) • y‖
  set u := r / Real.sqrt (ouVariance t)
  have hu_sq : -r ^ 2 / (2 * ouVariance t) = -u ^ 2 / 2 := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt hv.le]; ring
  have hr_eq : r / ouVariance t = |u| / Real.sqrt (ouVariance t) := by
    dsimp only [u]
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg (ouVariance t))),
      div_div, Real.mul_self_sqrt hv.le]
  have h1 : |-(ouTransitionDensity t y x / ouVariance t)| *
      ‖innerSL ℝ (x - Real.exp (-t) • y)‖ ≤
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) / Real.sqrt (ouVariance t) := by
    calc |-(ouTransitionDensity t y x / ouVariance t)| * ‖innerSL ℝ (x - Real.exp (-t) • y)‖
        ≤ (ouTransitionDensity t y x / ouVariance t) * r := by
          rw [abs_neg, abs_of_nonneg (div_nonneg (ouTransitionDensity_nonneg t y x) hv.le)]
          exact mul_le_mul_of_nonneg_left hin
            (div_nonneg (ouTransitionDensity_nonneg t y x) hv.le)
      _ = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * (r / ouVariance t) *
            Real.exp (-u ^ 2 / 2) := by
          rw [ouTransitionDensity_of_pos ht_pos, hu_sq]; ring
      _ = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) / Real.sqrt (ouVariance t) *
            (|u| * Real.exp (-u ^ 2 / 2)) := by rw [hr_eq]; ring
      _ ≤ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) / Real.sqrt (ouVariance t) := by
          simpa using mul_le_mul_of_nonneg_left (abs_mul_exp_neg_half_sq_le_one u)
            (div_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
              hv.le) _) (Real.sqrt_nonneg (ouVariance t)))
  exact h1.trans (div_le_div₀ (Real.rpow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
    hv₁.le) _) (ouPrefactor_antitone d ht₁ ht) (Real.sqrt_pos.mpr hv₁)
    (Real.sqrt_le_sqrt (ouVariance_mono ht)))

/-- Uniform bound on `‖fderiv ℝ (eucPartial j (ouTransitionDensity t y)) x‖` for
`0 < t₁ ≤ t`. -/
theorem norm_fderiv_eucPartial_ouTransitionDensity_le {d : ℕ} {t₁ t : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ ≤ t) (j : Fin d) (y x : Euc(d)) :
    ‖fderiv ℝ (eucPartial j (ouTransitionDensity t y)) x‖ ≤
      (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) * (3 / ouVariance t₁) := by
  have ht_pos : 0 < t := ht₁.trans_le ht
  have hv₁ : 0 < ouVariance t₁ := ouVariance_pos ht₁
  have hv : 0 < ouVariance t := ouVariance_pos ht_pos
  rw [(hasFDerivAt_eucPartial_ouTransitionDensity ht_pos j y x).fderiv]
  set p := ouTransitionDensity t y x
  have hp_nn : 0 ≤ p := ouTransitionDensity_nonneg t y x
  set r := ‖x - Real.exp (-t) • y‖
  set z := r / Real.sqrt (ouVariance t)
  have hnorm_op : ‖(p / ouVariance t ^ 2 * (x j - Real.exp (-t) * y j)) •
        innerSL ℝ (x - Real.exp (-t) • y) -
      (p / ouVariance t) • (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ)‖ ≤
      p / ouVariance t ^ 2 * r ^ 2 + p / ouVariance t := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg hp_nn (sq_nonneg (ouVariance t)))]
      have hc : |x j - Real.exp (-t) * y j| ≤ r := by
        simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
          PiLp.norm_apply_le (x - Real.exp (-t) • y) j
      have hin : ‖innerSL ℝ (x - Real.exp (-t) • y)‖ ≤ r :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          simpa only [innerSL_apply_apply, Real.norm_eq_abs] using
            abs_real_inner_le_norm (x - Real.exp (-t) • y) v
      calc p / ouVariance t ^ 2 * |x j - Real.exp (-t) * y j| *
            ‖innerSL ℝ (x - Real.exp (-t) • y)‖
          ≤ p / ouVariance t ^ 2 * r * r :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc (div_nonneg hp_nn (sq_nonneg (ouVariance t))))
              hin (norm_nonneg _) (mul_nonneg (div_nonneg hp_nn (sq_nonneg (ouVariance t)))
                (norm_nonneg _))
        _ = p / ouVariance t ^ 2 * r ^ 2 := by ring
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp_nn hv.le)]
      exact mul_le_of_le_one_right (div_nonneg hp_nn hv.le)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa using PiLp.norm_apply_le v j)
  have hpt : p / ouVariance t ^ 2 * r ^ 2 + p / ouVariance t ≤
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * (3 / ouVariance t) := by
    have hz_sq : -r ^ 2 / (2 * ouVariance t) = -z ^ 2 / 2 := by
      dsimp only [z]; rw [div_pow, Real.sq_sqrt hv.le]; ring
    have he1 : Real.exp (-z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two)
    have hrz : r ^ 2 / ouVariance t = z ^ 2 := by
      dsimp only [z]; rw [div_pow, Real.sq_sqrt hv.le]
    calc p / ouVariance t ^ 2 * r ^ 2 + p / ouVariance t
        = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) / ouVariance t *
            ((r ^ 2 / ouVariance t) * Real.exp (-z ^ 2 / 2) + Real.exp (-z ^ 2 / 2)) := by
          dsimp only [p]; rw [ouTransitionDensity_of_pos ht_pos, hz_sq]; ring
      _ = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) / ouVariance t *
            (z ^ 2 * Real.exp (-z ^ 2 / 2) + Real.exp (-z ^ 2 / 2)) := by rw [hrz]
      _ ≤ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) / ouVariance t * (2 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (sq_mul_exp_neg_half_sq_le_two z) he1)
            (div_nonneg (Real.rpow_nonneg (by positivity) _) hv.le)
      _ = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * (3 / ouVariance t) := by ring
  exact (hnorm_op.trans hpt).trans (mul_le_mul (ouPrefactor_antitone d ht₁ ht)
    (div_le_div_of_nonneg_left (by norm_num) hv₁ (ouVariance_mono ht))
    (div_nonneg (by norm_num) hv.le) (Real.rpow_nonneg (by positivity) _))

/-- Uniform bound on `|ouFokkerPlanckOp (ouTransitionDensity t y) x|` for `0 < t₁ ≤ t`. -/
theorem abs_ouFokkerPlanckOp_ouTransitionDensity_le {d : ℕ} {t₁ t : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ ≤ t) (y x : Euc(d)) :
    |ouFokkerPlanckOp (ouTransitionDensity t y) x| ≤
      (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) *
        ((d : ℝ) + ‖x‖ / Real.sqrt (ouVariance t₁) + (2 + (d : ℝ)) / ouVariance t₁) := by
  have ht_pos : 0 < t := ht₁.trans_le ht
  have hv₁ : 0 < ouVariance t₁ := ouVariance_pos ht₁
  have hv : 0 < ouVariance t := ouVariance_pos ht_pos
  have hv_le : ouVariance t₁ ≤ ouVariance t := ouVariance_mono ht
  rw [ouFokkerPlanckOp_ouTransitionDensity ht_pos y x, abs_mul,
    abs_of_nonneg (ouTransitionDensity_nonneg t y x)]
  set r := ‖x - Real.exp (-t) • y‖
  set z := r / Real.sqrt (ouVariance t)
  have hz_sq : -r ^ 2 / (2 * ouVariance t) = -z ^ 2 / 2 := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt hv.le]; ring
  have hterm : |(d : ℝ) - ⟪x - Real.exp (-t) • y, x⟫ / ouVariance t +
      r ^ 2 / ouVariance t ^ 2 - (d : ℝ) / ouVariance t| ≤
      (d : ℝ) + (r * ‖x‖) / ouVariance t + r ^ 2 / ouVariance t ^ 2 + (d : ℝ) / ouVariance t := by
    have h4 : |⟪x - Real.exp (-t) • y, x⟫ / ouVariance t| ≤ (r * ‖x‖) / ouVariance t := by
      rw [abs_div, abs_of_nonneg hv.le]
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hv.le
    calc |(d : ℝ) - ⟪x - Real.exp (-t) • y, x⟫ / ouVariance t +
          r ^ 2 / ouVariance t ^ 2 - (d : ℝ) / ouVariance t|
        ≤ |(d : ℝ) - ⟪x - Real.exp (-t) • y, x⟫ / ouVariance t + r ^ 2 / ouVariance t ^ 2| +
            |(d : ℝ) / ouVariance t| := abs_sub _ _
      _ ≤ (|(d : ℝ) - ⟪x - Real.exp (-t) • y, x⟫ / ouVariance t| + |r ^ 2 / ouVariance t ^ 2|) +
            (d : ℝ) / ouVariance t :=
          add_le_add (abs_add_le _ _) (by rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hv.le)])
      _ ≤ (|(d : ℝ)| + |⟪x - Real.exp (-t) • y, x⟫ / ouVariance t| + r ^ 2 / ouVariance t ^ 2) +
            (d : ℝ) / ouVariance t := by
          gcongr; exacts [abs_sub _ _, (abs_of_nonneg (div_nonneg (sq_nonneg _)
            (sq_nonneg (ouVariance t)))).le]
      _ ≤ _ := by rw [abs_of_nonneg (Nat.cast_nonneg d)]; linarith
  have he_le : Real.exp (-z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two)
  have hcore : Real.exp (-z ^ 2 / 2) *
      ((d : ℝ) + (r * ‖x‖) / ouVariance t + r ^ 2 / ouVariance t ^ 2 + (d : ℝ) / ouVariance t) ≤
      (d : ℝ) + ‖x‖ / Real.sqrt (ouVariance t) + (2 + (d : ℝ)) / ouVariance t := by
    have hre : r / ouVariance t * Real.exp (-z ^ 2 / 2) =
        (|z| * Real.exp (-z ^ 2 / 2)) / Real.sqrt (ouVariance t) := by
      dsimp only [z]
      calc r / ouVariance t * Real.exp (-(r / Real.sqrt (ouVariance t)) ^ 2 / 2)
          = (r / Real.sqrt (ouVariance t) / Real.sqrt (ouVariance t)) *
              Real.exp (-(r / Real.sqrt (ouVariance t)) ^ 2 / 2) := by
            rw [div_div, Real.mul_self_sqrt hv.le]
        _ = (|r / Real.sqrt (ouVariance t)| *
              Real.exp (-(r / Real.sqrt (ouVariance t)) ^ 2 / 2)) /
              Real.sqrt (ouVariance t) := by
            rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg (ouVariance t)))]; ring
    have hr2e : r ^ 2 / ouVariance t ^ 2 * Real.exp (-z ^ 2 / 2) =
        (z ^ 2 * Real.exp (-z ^ 2 / 2)) / ouVariance t := by
      dsimp only [z]; rw [div_pow, Real.sq_sqrt hv.le]; ring
    have ht1 : (d : ℝ) * Real.exp (-z ^ 2 / 2) ≤ (d : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg d) he_le
    have ht2 : (r * ‖x‖) / ouVariance t * Real.exp (-z ^ 2 / 2) ≤
        ‖x‖ / Real.sqrt (ouVariance t) := by
      rw [show (r * ‖x‖) / ouVariance t * Real.exp (-z ^ 2 / 2) =
        ‖x‖ * (r / ouVariance t * Real.exp (-z ^ 2 / 2)) by ring, hre,
        show ‖x‖ * ((|z| * Real.exp (-z ^ 2 / 2)) / Real.sqrt (ouVariance t)) =
          (‖x‖ / Real.sqrt (ouVariance t)) * (|z| * Real.exp (-z ^ 2 / 2)) by ring]
      simpa using mul_le_mul_of_nonneg_left (abs_mul_exp_neg_half_sq_le_one z)
        (div_nonneg (norm_nonneg x) (Real.sqrt_nonneg (ouVariance t)))
    have ht3 : r ^ 2 / ouVariance t ^ 2 * Real.exp (-z ^ 2 / 2) ≤ 2 / ouVariance t := by
      rw [hr2e]; exact div_le_div_of_nonneg_right (sq_mul_exp_neg_half_sq_le_two z) hv.le
    have ht4 : (d : ℝ) / ouVariance t * Real.exp (-z ^ 2 / 2) ≤ (d : ℝ) / ouVariance t :=
      mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg d) hv.le) he_le
    linarith [show Real.exp (-z ^ 2 / 2) * ((d : ℝ) + (r * ‖x‖) / ouVariance t +
        r ^ 2 / ouVariance t ^ 2 + (d : ℝ) / ouVariance t) =
      (d : ℝ) * Real.exp (-z ^ 2 / 2) + (r * ‖x‖) / ouVariance t * Real.exp (-z ^ 2 / 2) +
        r ^ 2 / ouVariance t ^ 2 * Real.exp (-z ^ 2 / 2) +
        (d : ℝ) / ouVariance t * Real.exp (-z ^ 2 / 2) by ring,
      show (2 + (d : ℝ)) / ouVariance t = 2 / ouVariance t + (d : ℝ) / ouVariance t by ring]
  have hmono : (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
      ((d : ℝ) + ‖x‖ / Real.sqrt (ouVariance t) + (2 + (d : ℝ)) / ouVariance t) ≤
      (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) *
        ((d : ℝ) + ‖x‖ / Real.sqrt (ouVariance t₁) + (2 + (d : ℝ)) / ouVariance t₁) :=
    mul_le_mul (ouPrefactor_antitone d ht₁ ht)
      (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left (norm_nonneg x)
        (Real.sqrt_pos.mpr hv₁) (Real.sqrt_le_sqrt hv_le)))
        (div_le_div_of_nonneg_left (by positivity) hv₁ hv_le))
      (add_nonneg (add_nonneg (Nat.cast_nonneg d) (div_nonneg (norm_nonneg x)
        (Real.sqrt_nonneg (ouVariance t)))) (div_nonneg (by positivity) hv.le))
      (Real.rpow_nonneg (by positivity) _)
  calc ouTransitionDensity t y x *
        |(d : ℝ) - ⟪x - Real.exp (-t) • y, x⟫ / ouVariance t +
          r ^ 2 / ouVariance t ^ 2 - (d : ℝ) / ouVariance t|
      ≤ ouTransitionDensity t y x *
          ((d : ℝ) + (r * ‖x‖) / ouVariance t + r ^ 2 / ouVariance t ^ 2 +
            (d : ℝ) / ouVariance t) :=
        mul_le_mul_of_nonneg_left hterm (ouTransitionDensity_nonneg t y x)
    _ = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * (Real.exp (-z ^ 2 / 2) *
          ((d : ℝ) + (r * ‖x‖) / ouVariance t + r ^ 2 / ouVariance t ^ 2 +
            (d : ℝ) / ouVariance t)) := by
        rw [ouTransitionDensity_of_pos ht_pos, hz_sq]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcore (Real.rpow_nonneg (by positivity) _)).trans hmono

end TransitionDensityPDE

end Papers.arxiv_2501_17054

end
