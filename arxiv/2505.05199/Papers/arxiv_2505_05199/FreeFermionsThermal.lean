module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.HermitianSpectrum
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import Papers.arxiv_2505_05199.FreeFermions
public import Mathlib.Data.Nat.Nth

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Independence.Basic

/-!
# Finite-Temperature Free-Fermion Spectral Form Factors: Exact Variance, Refutation, and CLT

Formalizes and repairs the finite-temperature (`β ≠ 0`) Remark in §IV (`SFF_v5.tex:729-736`) and
Appendix F (`SFF_v5.tex:1276-1281, 1337`) of Campos Venuti, Odavić, and Hamma
(`arXiv:2505.05199v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_05199.logThermalFactor`,
  `Papers.arxiv_2505_05199.centeredLogThermalFactor`, and
  `Papers.arxiv_2505_05199.freeFermionThermalVariance`: single-mode thermal log factor,
  centering by `2 * max (-a) 0`, and exact variance `2 * Li_2(e^{-2|x|}) ∈ [0, π^2 / 3]`.
- `Papers.arxiv_2505_05199.integral_logThermalFactor_eq_two_mul_max`,
  `Papers.arxiv_2505_05199.integral_centeredLogThermalFactor_eq_zero`, and
  `Papers.arxiv_2505_05199.integral_centeredLogThermalFactor_sq`: exact Haar moments.
- `Papers.arxiv_2505_05199.counterexample_finite_temp_free_fermion_remark`: refutation of
  the uncentered and spectrum-independent claims of the §IV Remark.
- `Papers.arxiv_2505_05199.thm_free_fermion_finite_temp` and
  `Papers.arxiv_2505_05199.witness_thm_free_fermion_finite_temp`: sharp repaired finite-`β`
  free-fermion CLT via Kronecker–Weyl and Lindeberg–Feller, with non-diagonal Hermitian witness.

## Source correspondence

- `SFF_v5.tex` §IV Remark (`L729-736`) and Appendix F (`L1276-1281`, `L1337`).

## Formalization Notes

See `README.md#formalization-notes` and `counterexample_finite_temp_free_fermion_remark`:
centering `-2β E₀ + 2 ∑_j g_j max(-β ε_j, 0)` and variance `2 Li_2(e^{-2|β ε_j|})` are needed.
-/

public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Single-mode thermal log factor, algebraic identity, and universal bounds -/

/-- Single-mode finite-temperature log factor `θ ↦ log ‖1 + exp(-a) e^{-2π i θ}‖²`. -/
@[expose] noncomputable def logThermalFactor (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  Real.log (‖1 + (Real.exp (-a) : ℂ) * fourier (-1 : ℤ) θ‖ ^ 2)

/-- Definitional unfolding of `logThermalFactor`. -/
lemma logThermalFactor_def (a : ℝ) (θ : UnitAddCircle) :
    logThermalFactor a θ = Real.log (‖1 + (Real.exp (-a) : ℂ) * fourier (-1 : ℤ) θ‖ ^ 2) := rfl

/-- At `a = 0`, `logThermalFactor 0` coincides with `logCosSq`. -/
@[simp] lemma logThermalFactor_zero (θ : UnitAddCircle) :
    logThermalFactor 0 θ = logCosSq θ := by simp [logThermalFactor_def, logCosSq_def]

/-- Measurability of `logThermalFactor a`. -/
lemma measurable_logThermalFactor (a : ℝ) : Measurable (logThermalFactor a) := by
  rw [show logThermalFactor a = fun θ ↦ Real.log (‖1 + (Real.exp (-a) : ℂ) *
      fourier (-1 : ℤ) θ‖ ^ 2) from funext (logThermalFactor_def a)]
  exact Real.measurable_log.comp (by fun_prop : Continuous fun θ : UnitAddCircle ↦
    ‖1 + (Real.exp (-a) : ℂ) * fourier (-1 : ℤ) θ‖ ^ 2).measurable

/-- Centered single-mode thermal log factor subtracting its mean `2 * max (-a) 0`. -/
@[expose] noncomputable def centeredLogThermalFactor (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  logThermalFactor a θ - 2 * max (-a) 0

/-- Definitional unfolding of `centeredLogThermalFactor`. -/
lemma centeredLogThermalFactor_def (a : ℝ) (θ : UnitAddCircle) :
    centeredLogThermalFactor a θ = logThermalFactor a θ - 2 * max (-a) 0 := rfl

/-- At `a = 0`, `centeredLogThermalFactor 0` coincides with `logCosSq`. -/
@[simp] lemma centeredLogThermalFactor_zero (θ : UnitAddCircle) :
    centeredLogThermalFactor 0 θ = logCosSq θ := by simp [centeredLogThermalFactor_def]

/-- Measurability of `centeredLogThermalFactor a`. -/
lemma measurable_centeredLogThermalFactor (a : ℝ) : Measurable (centeredLogThermalFactor a) := by
  rw [show centeredLogThermalFactor a = fun θ ↦ logThermalFactor a θ - 2 * max (-a) 0 from
    funext (centeredLogThermalFactor_def a)]
  exact (measurable_logThermalFactor a).sub_const _

/-- Exact squared-modulus identity `‖1 + ρ u‖² = (1 - ρ)² + ρ ‖1 + u‖²` for unit-modulus `u`. -/
theorem norm_one_add_ofReal_mul_sq (ρ : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 + (ρ : ℂ) * u‖ ^ 2 = (1 - ρ) ^ 2 + ρ * ‖1 + u‖ ^ 2 := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hu, one_pow] at hns; nlinarith
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination (ρ ^ 2 - ρ) * hu2

private lemma norm_fourier_eq_one (n : ℤ) (θ : UnitAddCircle) : ‖fourier n θ‖ = 1 :=
  Circle.norm_coe _

private lemma norm_one_add_fourier_neg_one_sq_ne_zero' {θ : UnitAddCircle}
    (hθ : θ ≠ ((1 / 2 : ℝ) : UnitAddCircle)) : ‖1 + fourier (-1 : ℤ) θ‖ ^ 2 ≠ 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [norm_one_add_fourier_neg_one_sq]; intro hzero
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp
    ((mul_eq_zero.mp (sq_eq_zero_iff.mp hzero)).resolve_left two_ne_zero)
  have h1 : x = (2 * (k : ℝ) + 1) / 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  apply hθ
  rw [QuotientAddGroup.eq, show -x + (1 / 2 : ℝ) = (-k) • (1 : ℝ) by
    simp only [zsmul_eq_mul, mul_one]; push_cast; linarith]
  exact AddSubgroup.zsmul_mem_zmultiples _ (-k)

private lemma norm_one_add_exp_fourier_sq_pos (a : ℝ) {θ : UnitAddCircle}
    (hθ : θ ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    0 < ‖1 + (Real.exp (-a) : ℂ) * fourier (-1 : ℤ) θ‖ ^ 2 := by
  rw [norm_one_add_ofReal_mul_sq (Real.exp (-a)) (norm_fourier_eq_one (-1) θ)]
  have h1 : 0 < ‖1 + fourier (-1 : ℤ) θ‖ ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (norm_one_add_fourier_neg_one_sq_ne_zero' hθ).symm
  nlinarith [Real.exp_pos (-a), sq_nonneg (1 - Real.exp (-a))]

/-- Continuity of `logThermalFactor a` away from `1 / 2` on the unit circle. -/
lemma continuousOn_logThermalFactor (a : ℝ) :
    ContinuousOn (logThermalFactor a) {((1 / 2 : ℝ) : UnitAddCircle)}ᶜ := fun θ hθ ↦ by
  have hcont : ContinuousAt
      (fun v : UnitAddCircle ↦ ‖1 + (Real.exp (-a) : ℂ) * fourier (-1 : ℤ) v‖ ^ 2) θ := by
    fun_prop
  rw [show logThermalFactor a = fun v ↦ Real.log (‖1 + (Real.exp (-a) : ℂ) *
      fourier (-1 : ℤ) v‖ ^ 2) from funext (logThermalFactor_def a)]
  exact (hcont.log (norm_one_add_exp_fourier_sq_pos a hθ).ne').continuousWithinAt

/-- Continuity of `centeredLogThermalFactor a` away from `1 / 2` on the unit circle. -/
lemma continuousOn_centeredLogThermalFactor (a : ℝ) :
    ContinuousOn (centeredLogThermalFactor a) {((1 / 2 : ℝ) : UnitAddCircle)}ᶜ := by
  rw [show centeredLogThermalFactor a = fun θ ↦ logThermalFactor a θ - 2 * max (-a) 0 from
    funext (centeredLogThermalFactor_def a)]
  exact (continuousOn_logThermalFactor a).sub continuousOn_const

private lemma fourier_neg_arg (n : ℤ) (θ : UnitAddCircle) : fourier n (-θ) = fourier (-n) θ := by
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

/-- Symmetry reduction mapping `centeredLogThermalFactor a θ` to the nonnegative parameter
`|a|` via circle negation `θ ↦ -θ` when `a < 0`. -/
theorem centeredLogThermalFactor_eq_abs (a : ℝ) (θ : UnitAddCircle) :
    centeredLogThermalFactor a θ = logThermalFactor |a| (if a < 0 then -θ else θ) := by
  by_cases ha : a < 0
  · have hinv : fourier (-1 : ℤ) θ * fourier (-1 : ℤ) (-θ) = 1 := by
      rw [fourier_neg_arg, neg_neg, ← fourier_add, neg_add_cancel, fourier_zero]
    have hprod : 1 + (Real.exp (-a) : ℂ) * fourier (-1 : ℤ) θ = ((Real.exp (-a) : ℂ) *
        fourier (-1 : ℤ) θ) * (1 + (Real.exp a : ℂ) * fourier (-1 : ℤ) (-θ)) := by
      have h1 : (1 : ℂ) = ((Real.exp (-a) * Real.exp a : ℝ) : ℂ) *
          (fourier (-1 : ℤ) θ * fourier (-1 : ℤ) (-θ)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, hinv, Complex.ofReal_one, mul_one]
      conv_lhs => rw [h1]
      push_cast; ring
    have hsq : ‖1 + (Real.exp (-a) : ℂ) * fourier (-1 : ℤ) θ‖ ^ 2 =
        Real.exp (-2 * a) * ‖1 + (Real.exp a : ℂ) * fourier (-1 : ℤ) (-θ)‖ ^ 2 := by
      rw [hprod, norm_mul, mul_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_fourier_eq_one, mul_one, ← Real.exp_nat_mul]
      congr 2; ring
    have hpos : 0 < ‖1 + (Real.exp a : ℂ) * fourier (-1 : ℤ) (-θ)‖ ^ 2 := by
      have hlt : ‖(Real.exp a : ℂ) * fourier (-1 : ℤ) (-θ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_fourier_eq_one, mul_one, Real.exp_lt_one_iff]; exact ha
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ by
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hlt; exact lt_irrefl _ hlt)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), centeredLogThermalFactor_def,
      logThermalFactor_def, logThermalFactor_def, hsq,
      Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp,
      max_eq_left (by linarith), abs_of_neg ha, neg_neg]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), centeredLogThermalFactor_def,
      max_eq_right (by linarith), mul_zero, sub_zero, abs_of_nonneg (le_of_not_gt ha)]

private lemma neg_half_eq_half_unitAddCircle :
    -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
  exact ⟨(1 : ℤ), by simp only [one_zsmul]; norm_num⟩

private lemma logThermalFactor_abs_le_of_nonneg {c : ℝ} (hc : 0 ≤ c) {φ : UnitAddCircle}
    (hφ : φ ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    |logThermalFactor c φ| ≤ |logCosSq φ| + Real.log 4 := by
  set ρ : ℝ := Real.exp (-c); set x : ℝ := ‖1 + fourier (-1 : ℤ) φ‖ ^ 2
  set y : ℝ := ‖1 + (ρ : ℂ) * fourier (-1 : ℤ) φ‖ ^ 2
  have hρ_pos : 0 < ρ := Real.exp_pos (-c)
  have hρ_le : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx_pos : 0 < x :=
    lt_of_le_of_ne (sq_nonneg _) (norm_one_add_fourier_neg_one_sq_ne_zero' hφ).symm
  have hy_eq : y = (1 - ρ) ^ 2 + ρ * x :=
    norm_one_add_ofReal_mul_sq ρ (norm_fourier_eq_one (-1) φ)
  have hy_pos : 0 < y := by rw [hy_eq]; nlinarith [sq_nonneg (1 - ρ)]
  have hy_le : y ≤ 4 := by
    have hn : ‖1 + (ρ : ℂ) * fourier (-1 : ℤ) φ‖ ≤ 2 := (norm_add_le _ _).trans <| by
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        norm_fourier_eq_one, mul_one]; linarith
    linarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  have hup : Real.log y ≤ |Real.log x| + Real.log 4 := by
    linarith [Real.log_le_log hy_pos hy_le, abs_nonneg (Real.log x)]
  have hlow : -(|Real.log x| + Real.log 4) ≤ Real.log y := by
    rcases le_or_gt ρ (1 / 2) with hρ_half | hρ_half
    · have hlog14 : -Real.log 4 ≤ Real.log y := by
        rw [← Real.log_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
        exact Real.log_le_log (by norm_num)
          (by rw [hy_eq]; nlinarith [mul_nonneg hρ_pos.le hx_pos.le])
      linarith [abs_nonneg (Real.log x)]
    · have hlog_half := Real.log_le_log (by positivity)
        (by rw [hy_eq]; nlinarith [sq_nonneg (1 - ρ)] : (1 / 2 : ℝ) * x ≤ y)
      rw [Real.log_mul (by norm_num) hx_pos.ne', show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
        Real.log_inv] at hlog_half
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4),
        neg_abs_le (Real.log x)]
  rw [logThermalFactor_def, logCosSq_def]; exact abs_le.mpr ⟨hlow, hup⟩

/-- Universal almost-everywhere bound for `centeredLogThermalFactor a` independent of `a`. -/
theorem ae_abs_centeredLogThermalFactor_le (a : ℝ) : ∀ᵐ θ ∂AddCircle.haarAddCircle,
    |centeredLogThermalFactor a θ| ≤ |logCosSq (if a < 0 then -θ else θ)| + Real.log 4 := by
  have hae : ∀ᵐ θ ∂AddCircle.haarAddCircle, θ ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
    rw [← hvol, ← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp
  filter_upwards [hae] with θ hθ
  rw [centeredLogThermalFactor_eq_abs]; refine logThermalFactor_abs_le_of_nonneg (abs_nonneg a) ?_
  split_ifs with ha
  · exact fun heq ↦ hθ <| by
      have := congrArg Neg.neg heq; rwa [neg_neg, neg_half_eq_half_unitAddCircle] at this
  · exact hθ

private lemma integrable_abs_logCosSq_add_log4_pow (m : ℕ) : Integrable
    (fun θ : UnitAddCircle ↦ (|logCosSq θ| + Real.log 4) ^ m) AddCircle.haarAddCircle := by
  refine ((integrable_logCosSq_pow m).add (integrable_const ((Real.log 4) ^ m))).const_mul
    (2 ^ (m - 1)) |>.mono' (((continuous_abs.measurable.comp measurable_logCosSq).add_const
      _).pow_const m).aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
  have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (abs_nonneg _) h2) m)]
  exact add_pow_le (abs_nonneg _) h2 m

private lemma integrable_comp_if_neg_haarAddCircle (a : ℝ) {g : UnitAddCircle → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) :
    Integrable (fun θ : UnitAddCircle ↦ g (if a < 0 then -θ else θ)) AddCircle.haarAddCircle := by
  by_cases ha : a < 0
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    exact (Measure.measurePreserving_neg AddCircle.haarAddCircle).integrable_comp_of_integrable hg
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; exact hg

private lemma integral_comp_if_neg_haarAddCircle (a : ℝ) (g : UnitAddCircle → ℝ) :
    ∫ θ : UnitAddCircle, g (if a < 0 then -θ else θ) ∂AddCircle.haarAddCircle =
      ∫ θ : UnitAddCircle, g θ ∂AddCircle.haarAddCircle := by
  by_cases ha : a < 0
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    exact (Measure.measurePreserving_neg AddCircle.haarAddCircle).integral_comp
      (Homeomorph.neg UnitAddCircle).measurableEmbedding g
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h ha]

/-- Integrability of `|centeredLogThermalFactor a θ| ^ m` for every `a : ℝ` and `m : ℕ`. -/
theorem integrable_centeredLogThermalFactor_abs_pow (a : ℝ) (m : ℕ) : Integrable
    (fun θ : UnitAddCircle ↦ |centeredLogThermalFactor a θ| ^ m) AddCircle.haarAddCircle := by
  refine (integrable_comp_if_neg_haarAddCircle a (integrable_abs_logCosSq_add_log4_pow m)).mono'
    (((continuous_abs.measurable.comp
      (measurable_centeredLogThermalFactor a)).pow_const m).aestronglyMeasurable) ?_
  filter_upwards [ae_abs_centeredLogThermalFactor_le a] with θ hθ
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
  exact pow_le_pow_left₀ (abs_nonneg _) hθ m

/-- Uniform `L^m` moment bound on `centeredLogThermalFactor a` independent of `a`. -/
theorem integral_centeredLogThermalFactor_abs_pow_le (a : ℝ) (m : ℕ) :
    ∫ θ : UnitAddCircle, |centeredLogThermalFactor a θ| ^ m ∂AddCircle.haarAddCircle ≤
      ∫ θ : UnitAddCircle, (|logCosSq θ| + Real.log 4) ^ m ∂AddCircle.haarAddCircle := by
  refine (integral_mono_ae (integrable_centeredLogThermalFactor_abs_pow a m)
    (integrable_comp_if_neg_haarAddCircle a (integrable_abs_logCosSq_add_log4_pow m)) ?_).trans_eq
    (integral_comp_if_neg_haarAddCircle a fun θ ↦ (|logCosSq θ| + Real.log 4) ^ m)
  filter_upwards [ae_abs_centeredLogThermalFactor_le a] with θ hθ
  exact pow_le_pow_left₀ (abs_nonneg _) hθ m

/-- Uniform `L^2` bound for `centeredLogThermalFactor a` independent of `a`. -/
theorem integral_centeredLogThermalFactor_sq_le (a : ℝ) :
    ∫ θ : UnitAddCircle, centeredLogThermalFactor a θ ^ 2 ∂AddCircle.haarAddCircle ≤
      ∫ θ : UnitAddCircle, (|logCosSq θ| + Real.log 4) ^ 2 ∂AddCircle.haarAddCircle := by
  simpa only [sq_abs] using integral_centeredLogThermalFactor_abs_pow_le a 2

/-- Uniform `L^3` bound for `centeredLogThermalFactor a` independent of `a`. -/
theorem integral_centeredLogThermalFactor_abs_cube_le (a : ℝ) :
    ∫ θ : UnitAddCircle, |centeredLogThermalFactor a θ| ^ 3 ∂AddCircle.haarAddCircle ≤
      ∫ θ : UnitAddCircle, (|logCosSq θ| + Real.log 4) ^ 3 ∂AddCircle.haarAddCircle :=
  integral_centeredLogThermalFactor_abs_pow_le a 3

/-- Uniform `L^4` bound for `centeredLogThermalFactor a` independent of `a`. -/
theorem integral_centeredLogThermalFactor_pow_four_le (a : ℝ) :
    ∫ θ : UnitAddCircle, centeredLogThermalFactor a θ ^ 4 ∂AddCircle.haarAddCircle ≤
      ∫ θ : UnitAddCircle, (|logCosSq θ| + Real.log 4) ^ 4 ∂AddCircle.haarAddCircle := by
  rw [show (fun θ : UnitAddCircle ↦ centeredLogThermalFactor a θ ^ 4) =
      fun θ ↦ |centeredLogThermalFactor a θ| ^ 4 from funext fun θ ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  exact integral_centeredLogThermalFactor_abs_pow_le a 4

/-! ### Dilogarithm variance and exact Haar moments -/

/-- Exact single-mode finite-temperature variance `2 * Li_2(e^{-2|x|})`. -/
@[expose] noncomputable def freeFermionThermalVariance (x : ℝ) : ℝ :=
  2 * ∑' k : ℕ, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * |x|) / ((k + 1 : ℕ) : ℝ) ^ 2

/-- Definitional unfolding of `freeFermionThermalVariance`. -/
lemma freeFermionThermalVariance_def (x : ℝ) : freeFermionThermalVariance x =
    2 * ∑' k : ℕ, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * |x|) / ((k + 1 : ℕ) : ℝ) ^ 2 := rfl

/-- Symmetry `freeFermionThermalVariance (-x) = freeFermionThermalVariance x`. -/
@[simp] lemma freeFermionThermalVariance_neg (x : ℝ) :
    freeFermionThermalVariance (-x) = freeFermionThermalVariance x := by
  simp [freeFermionThermalVariance_def, abs_neg]

private lemma hasSum_inv_succ_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
    (g := Real.pi ^ 2 / 6)).mpr hasSum_zeta_two

private lemma summable_freeFermionThermalVariance_term (x : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * |x|) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
  hasSum_inv_succ_sq.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (by nlinarith [abs_nonneg x, (Nat.cast_nonneg (α := ℝ) (k + 1))])) (by positivity)

/-- At `x = 0`, `freeFermionThermalVariance 0` equals `π^2 / 3`. -/
@[simp] theorem freeFermionThermalVariance_zero :
    freeFermionThermalVariance 0 = Real.pi ^ 2 / 3 := by
  rw [freeFermionThermalVariance_def]
  simp only [abs_zero, mul_zero, Real.exp_zero, hasSum_inv_succ_sq.tsum_eq]; ring

/-- Nonnegativity of `freeFermionThermalVariance x`. -/
lemma freeFermionThermalVariance_nonneg (x : ℝ) : 0 ≤ freeFermionThermalVariance x :=
  mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)

/-- Uniform upper bound `freeFermionThermalVariance x ≤ π^2 / 3`. -/
theorem freeFermionThermalVariance_le (x : ℝ) :
    freeFermionThermalVariance x ≤ Real.pi ^ 2 / 3 := by
  rw [freeFermionThermalVariance_def, show Real.pi ^ 2 / 3 = 2 * (Real.pi ^ 2 / 6) by ring]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← hasSum_inv_succ_sq.tsum_eq]
  exact (summable_freeFermionThermalVariance_term x).tsum_le_tsum (fun k ↦
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (by nlinarith [abs_nonneg x, (Nat.cast_nonneg (α := ℝ) (k + 1))])) (by positivity))
    hasSum_inv_succ_sq.summable

/-- Exponential decay bound `freeFermionThermalVariance x ≤ (π^2 / 3) * exp(-2|x|)`. -/
theorem freeFermionThermalVariance_le_mul_exp (x : ℝ) :
    freeFermionThermalVariance x ≤ (Real.pi ^ 2 / 3) * Real.exp (-2 * |x|) := by
  rw [freeFermionThermalVariance_def,
    show (Real.pi ^ 2 / 3) * Real.exp (-2 * |x|) = 2 * ((Real.pi ^ 2 / 6) * Real.exp (-2 * |x|))
      by ring]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← hasSum_inv_succ_sq.tsum_eq, ← tsum_mul_right]
  refine (summable_freeFermionThermalVariance_term x).tsum_le_tsum (fun k ↦ ?_)
    (hasSum_inv_succ_sq.summable.mul_right _)
  rw [div_mul_eq_mul_div, one_mul]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x]))
    (by positivity)

private lemma fourier_neg_one_pow (k : ℕ) (θ : UnitAddCircle) :
    fourier (-1 : ℤ) θ ^ k = fourier (-(k : ℤ)) θ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← fourier_add, show -(k : ℤ) + -1 = -((k + 1 : ℕ) : ℤ)
      by push_cast; ring]

private noncomputable def thermalTaylorCoeff (c : ℝ) (k : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ k * Real.exp (-c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)

private lemma hasSum_logThermalFactor_of_pos {c : ℝ} (hc : 0 < c) (θ : UnitAddCircle) :
    HasSum (fun k : ℕ ↦ thermalTaylorCoeff c k * (fourier (-((k + 1 : ℕ) : ℤ)) θ).re)
      (logThermalFactor c θ) := by
  set ρ : ℝ := Real.exp (-c); set z : ℂ := (ρ : ℂ) * fourier (-1 : ℤ) θ
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_fourier_eq_one, mul_one, Real.exp_lt_one_iff]; linarith
  have hshift : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 2) * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
      (Complex.log (1 + z)) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * z ^ n / n)
      (g := Complex.log (1 + z))).mpr (Complex.hasSum_taylorSeries_log hz_norm)
    simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at h1
    exact h1.congr_fun fun k ↦ by rw [show k + 2 = k + 1 + 1 by omega]
  have hre : HasSum
      (fun k : ℕ ↦ 2 * (((-1 : ℂ) ^ (k + 2) * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re))
      (logThermalFactor c θ) := by
    have h2 := (Complex.reCLM.hasSum hshift).mul_left 2; simp only [Complex.reCLM_apply] at h2
    have hpos_norm : 0 < ‖1 + z‖ := by
      linarith [show 1 - ‖z‖ ≤ ‖1 + z‖ by
        simpa [norm_one, sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-z)]
    rwa [Complex.log_re, ← Nat.cast_ofNat (n := 2), ← Real.log_pow, ← logThermalFactor_def] at h2
  refine hre.congr_fun fun k ↦ ?_
  have hzpow : (-1 : ℂ) ^ (k + 2) * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) =
      ((((-1 : ℝ) ^ k * ρ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        fourier (-((k + 1 : ℕ) : ℤ)) θ := by
    have hneg : (-1 : ℂ) ^ (k + 2) = (-1 : ℂ) ^ k := by rw [pow_add]; norm_num
    rw [hneg, show z = (ρ : ℂ) * fourier (-1 : ℤ) θ from rfl, mul_pow, fourier_neg_one_pow]
    push_cast; ring
  rw [hzpow, Complex.re_ofReal_mul, thermalTaylorCoeff]; ring

private lemma integral_re_fourier_mul_re_fourier (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ θ : UnitAddCircle,
        (fourier (-(a : ℤ)) θ).re * (fourier (-(b : ℤ)) θ).re ∂AddCircle.haarAddCircle =
      if a = b then (1 / 2 : ℝ) else 0 := by
  have hre_id : ∀ n : ℤ, ∀ θ : UnitAddCircle,
      ((fourier n θ).re : ℂ) = (fourier n θ + fourier (-n) θ) / 2 := fun n θ ↦ by
    rw [fourier_neg]; apply Complex.ext <;> simp
  have hprod : ∀ θ : UnitAddCircle,
      (((fourier (-(a : ℤ)) θ).re * (fourier (-(b : ℤ)) θ).re : ℝ) : ℂ) =
        (1 / 4 : ℂ) * (fourier (-(a : ℤ) - (b : ℤ)) θ + fourier (-(a : ℤ) + (b : ℤ)) θ +
          fourier ((a : ℤ) - (b : ℤ)) θ + fourier ((a : ℤ) + (b : ℤ)) θ) := fun θ ↦ by
    rw [Complex.ofReal_mul, hre_id (-(a : ℤ)) θ, hre_id (-(b : ℤ)) θ, neg_neg, neg_neg,
      show ((fourier (-(a : ℤ)) θ + fourier (a : ℤ) θ) / 2) *
          ((fourier (-(b : ℤ)) θ + fourier (b : ℤ) θ) / 2) =
        (1 / 4 : ℂ) * (fourier (-(a : ℤ)) θ * fourier (-(b : ℤ)) θ +
          fourier (-(a : ℤ)) θ * fourier (b : ℤ) θ +
          fourier (a : ℤ) θ * fourier (-(b : ℤ)) θ + fourier (a : ℤ) θ * fourier (b : ℤ) θ)
        by ring, ← fourier_add, ← fourier_add, ← fourier_add, ← fourier_add,
      sub_eq_add_neg (-(a : ℤ)) (b : ℤ), sub_eq_add_neg (a : ℤ) (b : ℤ)]
  have hint_c : ∀ m : ℤ, Integrable (fun θ : UnitAddCircle ↦ (fourier m θ : ℂ))
      AddCircle.haarAddCircle := fun m ↦ (fourier m : C(UnitAddCircle, ℂ)).continuous
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_add : ∀ {f g : UnitAddCircle → ℂ}, Integrable f AddCircle.haarAddCircle →
      Integrable g AddCircle.haarAddCircle →
      Integrable (fun θ ↦ f θ + g θ) AddCircle.haarAddCircle := fun hf hg ↦ hf.add hg
  have hadd : ∀ f g : UnitAddCircle → ℂ, Integrable f AddCircle.haarAddCircle →
      Integrable g AddCircle.haarAddCircle → ∫ θ : UnitAddCircle, (f θ + g θ)
        ∂AddCircle.haarAddCircle = (∫ θ : UnitAddCircle, f θ ∂AddCircle.haarAddCircle) +
        (∫ θ : UnitAddCircle, g θ ∂AddCircle.haarAddCircle) := fun _ _ hf hg ↦ integral_add hf hg
  have hcast : ((∫ θ : UnitAddCircle, (fourier (-(a : ℤ)) θ).re *
        (fourier (-(b : ℤ)) θ).re ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ∫ θ : UnitAddCircle, (((fourier (-(a : ℤ)) θ).re *
        (fourier (-(b : ℤ)) θ).re : ℝ) : ℂ) ∂AddCircle.haarAddCircle := integral_ofReal.symm
  rw [← Complex.ofReal_inj, hcast]; simp_rw [hprod]
  rw [integral_const_mul,
    hadd _ _ (hint_add (hint_add (hint_c _) (hint_c _)) (hint_c _)) (hint_c _),
    hadd _ _ (hint_add (hint_c _) (hint_c _)) (hint_c _), hadd _ _ (hint_c _) (hint_c _),
    integral_fourier_haarAddCircle, integral_fourier_haarAddCircle,
    integral_fourier_haarAddCircle, integral_fourier_haarAddCircle]
  split_ifs <;> first | omega | (push_cast; norm_num)

private lemma norm_thermalTaylor_term_le {c : ℝ} (k : ℕ) (θ : UnitAddCircle) :
    ‖thermalTaylorCoeff c k * (fourier (-((k + 1 : ℕ) : ℤ)) θ).re‖ ≤
      2 * Real.exp (-c) ^ (k + 1) := by
  have hρ_pos : 0 < Real.exp (-c) := Real.exp_pos (-c)
  rw [Real.norm_eq_abs, thermalTaylorCoeff, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_nonneg zero_le_two, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (pow_nonneg hρ_pos.le _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]
  have hre_le : |(fourier (-((k + 1 : ℕ) : ℤ)) θ).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_fourier_eq_one _ _)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact (mul_le_mul_of_nonneg_left hre_le (by positivity)).trans <| by
    rw [mul_one, div_le_iff₀ (by positivity)]; exact le_mul_of_one_le_right (by positivity) hk1

private lemma integral_logThermalFactor_eq_zero_of_pos {c : ℝ} (hc : 0 < c) :
    ∫ θ : UnitAddCircle, logThermalFactor c θ ∂AddCircle.haarAddCircle = 0 := by
  let F : ℕ → UnitAddCircle → ℝ :=
    fun k θ ↦ thermalTaylorCoeff c k * (fourier (-((k + 1 : ℕ) : ℤ)) θ).re
  have hF_int : ∀ k : ℕ, Integrable (F k) AddCircle.haarAddCircle := fun k ↦
    ((Complex.continuous_re.comp
      (fourier (-((k + 1 : ℕ) : ℤ)) : C(UnitAddCircle, ℂ)).continuous).const_mul
        _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_b : Summable (fun k : ℕ ↦ 2 * Real.exp (-c) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_right (Real.exp (-c)) |>.congr fun k ↦ by
      rw [pow_succ]).mul_left 2
  have hhs := hasSum_integral_of_summable_integral_norm hF_int
    (hsum_b.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦
      (integral_mono (hF_int k).norm (integrable_const _) (norm_thermalTaylor_term_le k)).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  rw [show (fun θ : UnitAddCircle ↦ ∑' k : ℕ, F k θ) = logThermalFactor c from
    funext fun θ ↦ (hasSum_logThermalFactor_of_pos hc θ).tsum_eq] at hhs
  have hzero : ∀ k : ℕ, ∫ θ : UnitAddCircle, F k θ ∂AddCircle.haarAddCircle = 0 := fun k ↦ by
    dsimp only [F]
    have hc_int : Integrable (fun θ : UnitAddCircle ↦ (fourier (-((k + 1 : ℕ) : ℤ)) θ : ℂ))
        AddCircle.haarAddCircle := (fourier (-((k + 1 : ℕ) : ℤ)) :
      C(UnitAddCircle, ℂ)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_int : ∫ θ : UnitAddCircle, (fourier (-((k + 1 : ℕ) : ℤ)) θ).re
        ∂AddCircle.haarAddCircle = (∫ θ : UnitAddCircle,
        (fourier (-((k + 1 : ℕ) : ℤ)) θ : ℂ) ∂AddCircle.haarAddCircle).re := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hc_int
    rw [integral_const_mul, hre_int, integral_fourier_haarAddCircle,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Complex.zero_re, mul_zero]
  simp_rw [hzero] at hhs; exact hhs.unique hasSum_zero

/-- Exact mean `∫ logThermalFactor a θ dθ = 2 * max (-a) 0` on `UnitAddCircle`. -/
theorem integral_logThermalFactor_eq_two_mul_max (a : ℝ) :
    ∫ θ : UnitAddCircle, logThermalFactor a θ ∂AddCircle.haarAddCircle = 2 * max (-a) 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hsym : ∀ θ : UnitAddCircle,
        logThermalFactor a θ = 2 * (-a) + logThermalFactor (-a) (-θ) := fun θ ↦ by
      have h1 := centeredLogThermalFactor_eq_abs a θ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), abs_of_neg ha, centeredLogThermalFactor_def,
        max_eq_left (by linarith)] at h1; linarith
    have hint_pos : Integrable (logThermalFactor (-a)) AddCircle.haarAddCircle := by
      have h1 := integrable_centeredLogThermalFactor_abs_pow (-a) 1
      simp only [pow_one, centeredLogThermalFactor_def, max_eq_right (by linarith : -(-a) ≤ 0),
        mul_zero, sub_zero] at h1
      exact h1.mono' (measurable_logThermalFactor (-a)).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ (Real.norm_eq_abs _).le)
    have hint_neg := integrable_comp_if_neg_haarAddCircle a hint_pos
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hint_neg
    have hneg := integral_comp_if_neg_haarAddCircle a (logThermalFactor (-a))
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hneg
    simp_rw [hsym]
    rw [integral_add (integrable_const _) hint_neg, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hneg, integral_logThermalFactor_eq_zero_of_pos (by linarith), add_zero,
      max_eq_left (by linarith)]
  · simpa [logThermalFactor_zero] using integral_logCosSq
  · rw [max_eq_right (by linarith), mul_zero]; exact integral_logThermalFactor_eq_zero_of_pos ha

/-- Mean-zero property of `centeredLogThermalFactor a` on `UnitAddCircle`. -/
theorem integral_centeredLogThermalFactor_eq_zero (a : ℝ) :
    ∫ θ : UnitAddCircle, centeredLogThermalFactor a θ ∂AddCircle.haarAddCircle = 0 := by
  have h1 := integrable_centeredLogThermalFactor_abs_pow a 1; simp only [pow_one] at h1
  have h2 : Integrable (centeredLogThermalFactor a) AddCircle.haarAddCircle :=
    h1.mono' (measurable_centeredLogThermalFactor a).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ (Real.norm_eq_abs _).le)
  have hint : Integrable (logThermalFactor a) AddCircle.haarAddCircle := by
    rw [show logThermalFactor a = fun θ ↦ centeredLogThermalFactor a θ + 2 * max (-a) 0 from
      funext fun θ ↦ by simp [centeredLogThermalFactor_def]]
    exact h2.add (integrable_const _)
  simp_rw [centeredLogThermalFactor_def]
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_logThermalFactor_eq_two_mul_max a, sub_self]

/-- Exact second moment `∫ centeredLogThermalFactor a θ ^ 2 dθ = freeFermionThermalVariance a`. -/
theorem integral_centeredLogThermalFactor_sq (a : ℝ) :
    ∫ θ : UnitAddCircle, centeredLogThermalFactor a θ ^ 2 ∂AddCircle.haarAddCircle =
      freeFermionThermalVariance a := by
  have hred : ∫ θ : UnitAddCircle, centeredLogThermalFactor a θ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ θ : UnitAddCircle, logThermalFactor |a| θ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [show (fun θ : UnitAddCircle ↦ centeredLogThermalFactor a θ ^ 2) =
        fun θ ↦ logThermalFactor |a| (if a < 0 then -θ else θ) ^ 2 from
      funext fun θ ↦ by rw [centeredLogThermalFactor_eq_abs]]
    exact integral_comp_if_neg_haarAddCircle a (fun θ ↦ logThermalFactor |a| θ ^ 2)
  rw [hred]; rcases (abs_nonneg a).eq_or_lt with ha0 | hc
  · obtain rfl : a = 0 := abs_eq_zero.mp ha0.symm
    simpa [freeFermionThermalVariance_zero, logThermalFactor_zero] using integral_logCosSq_sq
  · set c : ℝ := |a|; set ρ : ℝ := Real.exp (-c)
    have hρ_pos : 0 < ρ := Real.exp_pos (-c)
    have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let F : ℕ → UnitAddCircle → ℝ :=
      fun k θ ↦ thermalTaylorCoeff c k * (fourier (-((k + 1 : ℕ) : ℤ)) θ).re
    let S : ℕ → UnitAddCircle → ℝ := fun N θ ↦ ∑ k ∈ Finset.range N, F k θ
    let B : ℝ := 2 * ρ / (1 - ρ)
    have hS_bound : ∀ N θ, |S N θ| ≤ B := fun N θ ↦ by
      have hgeom : ∑ k ∈ Finset.range N, ρ ^ k ≤ (1 - ρ)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hρ_pos.le hρ_lt]
        exact (summable_geometric_of_lt_one hρ_pos.le hρ_lt).sum_le_tsum (Finset.range N)
          fun _ _ ↦ pow_nonneg hρ_pos.le _
      calc |S N θ| ≤ ∑ k ∈ Finset.range N, |F k θ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, 2 * ρ ^ (k + 1) :=
            Finset.sum_le_sum fun k _ ↦ norm_thermalTaylor_term_le k θ
        _ = 2 * ρ * ∑ k ∈ Finset.range N, ρ ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
        _ ≤ 2 * ρ * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = B := by dsimp only [B]; rw [div_eq_mul_inv]
    have hS_int_tendsto : Tendsto
        (fun N ↦ ∫ θ : UnitAddCircle, S N θ ^ 2 ∂AddCircle.haarAddCircle) atTop
        (𝓝 (∫ θ : UnitAddCircle, logThermalFactor c θ ^ 2 ∂AddCircle.haarAddCircle)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
        (fun N ↦ (continuous_finsetSum _ fun k _ ↦ (Complex.continuous_re.comp
          (fourier (-((k + 1 : ℕ) : ℤ)) : C(UnitAddCircle, ℂ)).continuous).const_mul _).pow 2
          |>.aestronglyMeasurable) (integrable_const _)
        (fun N ↦ Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (S N θ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS_bound N θ) 2)
        (Eventually.of_forall fun θ ↦
          ((hasSum_logThermalFactor_of_pos hc θ).tendsto_sum_nat).pow 2)
    have hS_int_eq : ∀ N : ℕ, ∫ θ : UnitAddCircle, S N θ ^ 2 ∂AddCircle.haarAddCircle =
        2 * ∑ k ∈ Finset.range N,
          Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * c) / ((k + 1 : ℕ) : ℝ) ^ 2 := fun N ↦ by
      have hint_prod : ∀ k m : ℕ, Integrable (fun θ : UnitAddCircle ↦ F k θ * F m θ)
          AddCircle.haarAddCircle := fun k m ↦
        (((Complex.continuous_re.comp (fourier (-((k + 1 : ℕ) : ℤ)) :
            C(UnitAddCircle, ℂ)).continuous).const_mul _).mul ((Complex.continuous_re.comp
          (fourier (-((m + 1 : ℕ) : ℤ)) : C(UnitAddCircle, ℂ)).continuous).const_mul _))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [show (fun θ : UnitAddCircle ↦ S N θ ^ 2) = fun θ ↦ ∑ k ∈ Finset.range N,
          ∑ m ∈ Finset.range N, F k θ * F m θ from
        funext fun θ ↦ by dsimp only [S]; rw [sq, Finset.sum_mul_sum],
        integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_prod k m]
      have hterm : ∀ k ∈ Finset.range N,
          ∫ θ : UnitAddCircle, (∑ m ∈ Finset.range N, F k θ * F m θ) ∂AddCircle.haarAddCircle =
            2 * (Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * c) / ((k + 1 : ℕ) : ℝ) ^ 2) := fun k hk ↦ by
        rw [integral_finsetSum _ fun m _ ↦ hint_prod k m]
        have hinner : ∀ m : ℕ, ∫ θ : UnitAddCircle, F k θ * F m θ ∂AddCircle.haarAddCircle =
            if k = m then 2 * (Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * c) / ((k + 1 : ℕ) : ℝ) ^ 2)
            else 0 := fun m ↦ by
          rw [show (fun θ : UnitAddCircle ↦ F k θ * F m θ) =
              fun θ ↦ (thermalTaylorCoeff c k * thermalTaylorCoeff c m) *
                ((fourier (-((k + 1 : ℕ) : ℤ)) θ).re * (fourier (-((m + 1 : ℕ) : ℤ)) θ).re)
              from funext fun _ ↦ by dsimp only [F]; ring, integral_const_mul,
            integral_re_fourier_mul_re_fourier (k + 1) (m + 1) (by omega) (by omega)]
          by_cases hkm : k = m
          · subst hkm; simp only [↓reduceIte, thermalTaylorCoeff]
            have hexp : Real.exp (-c) ^ (k + 1) * Real.exp (-c) ^ (k + 1) =
                Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * c) := by
              rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
            have hneg1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
            rw [show (2 * (-1 : ℝ) ^ k * Real.exp (-c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
                (2 * (-1 : ℝ) ^ k * Real.exp (-c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) * (1 / 2) =
                2 * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Real.exp (-c) ^ (k + 1) *
                  Real.exp (-c) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) ^ 2) by ring,
              hneg1, one_mul, hexp]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : k + 1 ≠ m + 1)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), mul_zero]
        rw [Finset.sum_congr rfl (fun m _ ↦ hinner m), Finset.sum_ite_eq,
          ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hseries_tendsto : Tendsto (fun N : ℕ ↦ 2 * ∑ k ∈ Finset.range N,
        Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * c) / ((k + 1 : ℕ) : ℝ) ^ 2)
        atTop (𝓝 (freeFermionThermalVariance a)) := by
      rw [show freeFermionThermalVariance a = freeFermionThermalVariance c by
        simp [freeFermionThermalVariance_def, c], freeFermionThermalVariance_def]
      exact ((summable_freeFermionThermalVariance_term c).hasSum.tendsto_sum_nat).const_mul 2
        |>.congr fun N ↦ by simp [c, abs_of_pos hc]
    simp_rw [hS_int_eq] at hS_int_tendsto
    exact tendsto_nhds_unique hS_int_tendsto hseries_tendsto

/-! ### Counterexample refuting the literal §IV finite-temperature Remark -/

private lemma linearIndependent_primeLog (N : ℕ) :
    LinearIndependent ℚ (fun j : Fin N ↦ Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro w hw
  let L : ℕ := ∏ j : Fin N, (w j).den
  have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (w j).den_pos).ne'
  let m : Fin N → ℤ := fun j ↦ (w j).num * ((L / (w j).den : ℕ) : ℤ)
  have hm_rat : ∀ j : Fin N, (m j : ℚ) = (L : ℚ) * w j := fun j ↦
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (w j).den_pos.ne' : ((w j).den : ℚ) ≠ 0) <| by
      simp only [m, Int.cast_mul, Int.cast_natCast]
      rw [mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)), mul_assoc (L : ℚ),
        Rat.mul_den_eq_num]
      dsimp only [L]; ring
  let pos : Fin N → ℕ := fun j ↦ (m j).toNat; let neg : Fin N → ℕ := fun j ↦ (-m j).toNat
  have hsplit : ∀ j : Fin N, (pos j : ℤ) - (neg j : ℤ) = m j := fun j ↦ by
    simp only [pos, neg]; omega
  let E : Fin N → ℝ := fun j ↦ Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ)
  have hm_sum : ∑ j : Fin N, (m j : ℝ) * E j = 0 := by
    rw [show (∑ j : Fin N, (m j : ℝ) * E j) = ∑ j : Fin N, (L : ℝ) * (w j • E j) from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [show (m j : ℝ) = ((m j : ℚ) : ℝ) by norm_cast, hm_rat j,
            Rat.cast_mul, Rat.cast_natCast, Rat.smul_def]; ring,
      ← Finset.mul_sum, hw, mul_zero]
  have hlog_eq : ∑ j : Fin N, (pos j : ℝ) * E j = ∑ j : Fin N, (neg j : ℝ) * E j :=
    sub_eq_zero.mp <| by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl fun j _ ↦ by
        rw [← sub_mul]; congr 1; exact_mod_cast hsplit j).trans hm_sum
  let p : Fin N → ℕ := fun j ↦ Nat.nth Nat.Prime j
  have hp_prime : ∀ j : Fin N, (p j).Prime :=
    fun j ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hp_inj : Function.Injective p :=
    fun j k h ↦ Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  have hexp_prod : ∀ e : Fin N → ℕ,
      Real.exp (∑ j : Fin N, (e j : ℝ) * E j) = ((∏ j : Fin N, p j ^ e j : ℕ) : ℝ) := fun e ↦ by
    rw [Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [show E j = Real.log (p j : ℝ) from rfl, mul_comm, Real.exp_mul,
        Real.exp_log (by exact_mod_cast (hp_prime j).pos), Real.rpow_natCast, Nat.cast_pow]
  have hnat_eq : ∏ j : Fin N, p j ^ pos j = ∏ j : Fin N, p j ^ neg j := by
    exact_mod_cast (hexp_prod pos).symm.trans ((congrArg Real.exp hlog_eq).trans (hexp_prod neg))
  intro i
  have hfac_eq := congrArg (fun n : ℕ ↦ n.factorization (p i)) hnat_eq
  rw [Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (hp_prime j).ne_zero,
    Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (hp_prime j).ne_zero] at hfac_eq
  have hsum_val : ∀ e : Fin N → ℕ, (∑ j : Fin N, (p j ^ e j).factorization (p i)) = e i :=
    fun e ↦ (Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [(hp_prime j).factorization_pow, Finsupp.single_apply, ite_eq_right_iff]
      exact fun heq ↦ absurd (hp_inj heq) hji)
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans (Nat.factorization_pow_self (hp_prime i))
  rw [hsum_val pos, hsum_val neg] at hfac_eq
  have hmi : m i = 0 := by have := hsplit i; omega
  exact (mul_eq_zero.mp (by rw [← hm_rat i, hmi, Int.cast_zero])).resolve_left hL_ne

private lemma linearIndependent_neg_primeLog (N : ℕ) :
    LinearIndependent ℚ (fun j : Fin N ↦ -Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro w hw
  apply (Fintype.linearIndependent_iff.mp (linearIndependent_primeLog N)) w
  simpa only [smul_neg, Finset.sum_neg_distrib, neg_eq_zero] using hw

private lemma not_tendsto_gaussian_of_ae_lower_bound {μ : ℕ → ProbabilityMeasure ℝ}
    {B : ℕ → ℝ} (hB_top : Tendsto B atTop atTop)
    (hae : ∀ n, ∀ᵐ x ∂(μ n : Measure ℝ), B n ≤ x) (v : ℝ≥0) :
    ¬ Tendsto μ atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  intro hconv
  let φ : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨fun x : ℝ ↦ (1 + x ^ 2)⁻¹, Continuous.inv₀ (by fun_prop) fun x ↦ by positivity⟩, 1,
      fun x y ↦ by
        have hb : ∀ z : ℝ, 0 ≤ (1 + z ^ 2)⁻¹ ∧ (1 + z ^ 2)⁻¹ ≤ 1 := fun z ↦
          ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [sq_nonneg z])⟩
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2]⟩
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) φ
  have hzero : Tendsto (fun n ↦ ∫ x, φ x ∂(μ n : Measure ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n ↦ (1 + B n ^ 2)⁻¹)
      (Eventually.of_forall fun n ↦ integral_nonneg fun x ↦ by dsimp [φ]; positivity) ?_ ?_
    · filter_upwards [(tendsto_atTop.mp hB_top) 1] with n hnB
      have hle_ae : (fun x : ℝ ↦ φ x) ≤ᵐ[(μ n : Measure ℝ)] fun _ ↦ (1 + B n ^ 2)⁻¹ := by
        filter_upwards [hae n] with x hx; dsimp [φ]
        exact inv_anti₀ (by positivity) (by nlinarith)
      exact (integral_mono_ae (φ.integrable _) (integrable_const _) hle_ae).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    · exact tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hB_top))
  have hpos : 0 < ∫ x, φ x ∂(gaussianReal 0 v : Measure ℝ) := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ by dsimp [φ]; positivity)
      (φ.integrable (gaussianReal 0 v)), show Function.support (fun x : ℝ ↦ φ x) = Set.univ from
        Set.eq_univ_of_forall fun x ↦ (inv_pos.mpr (by positivity)).ne', measure_univ]
    exact zero_lt_one
  exact hpos.ne' (tendsto_nhds_unique hlim hzero)

/-- Standard-axiom counterexample refuting the literal §IV finite-temperature Remark
(`SFF_v5.tex:729-736`). With `β = 1`, `E₀ = 0`, `L_B n = n + 1`, `g n _ = 1`, and
`ε n j = -log(p_j)`, `ε n` is `ℚ`-linearly independent and Lyapunov holds, yet the uncentered
normalized log-SFF diverges to `+∞` and neither torus nor window law converges to a Gaussian. -/
theorem counterexample_finite_temp_free_fermion_remark :
    let g : ∀ n, Fin (n + 1) → ℕ := fun _ _ ↦ 1
    let ε : ∀ n, Fin (n + 1) → ℝ := fun _ j ↦ -Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ)
    let Y : ℕ → ℝ → ℝ := fun n t ↦
      Real.log (‖freeFermionPartition 0 (ε n) ((1 : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) /
        Real.sqrt ((n : ℝ) + 1)
    let Y_torus : ∀ n, UnitAddTorus (Fin (n + 1)) → ℝ := fun n θ ↦
      (Real.sqrt ((n : ℝ) + 1))⁻¹ * ∑ j : Fin (n + 1), logThermalFactor (ε n j) (θ j)
    (∀ n, LinearIndependent ℚ (ε n)) ∧
    (∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0)) ∧
    (∀ (n : ℕ) (t : ℝ), 2 * Real.log 2 * (n : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ Y n t) ∧
    (∀ (n : ℕ) (θ : UnitAddTorus (Fin (n + 1))),
      2 * Real.log 2 * (n : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ Y_torus n θ) ∧
    Tendsto (fun n : ℕ ↦ 2 * Real.log 2 * (n : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop atTop ∧
    (∀ v : ℝ≥0, ¬ Tendsto
      (fun n ↦ torusLaw (Y_torus n) (by
        dsimp only [Y_torus]
        exact (Finset.measurable_sum _ fun j _ ↦
          (measurable_logThermalFactor _).comp (measurable_pi_apply j)).const_mul _))
      atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩)) ∧
    (∀ (τ : ℕ → ℝ) (hτ_pos : ∀ n, 0 < τ n) (v : ℝ≥0), ¬ Tendsto
      (fun n ↦ timeWindowLaw (Y n) (by
        dsimp only [Y]
        have hcont : Continuous (fun t : ℝ ↦
            ‖freeFermionPartition 0 (ε n) ((1 : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by
          simp_rw [freeFermionPartition_def]; fun_prop
        exact (Real.measurable_log.comp hcont.measurable).div_const _) (hτ_pos n))
      atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩)) := by
  intro g ε Y Y_torus
  have hlyap : ∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0) := by
    refine ⟨4, by norm_num, ?_⟩
    rw [show (fun n : ℕ ↦ integrableLyapunovRatio (g n) 4) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ from
      funext fun n ↦ by
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [integrableLyapunovRatio_def]
        simp only [g, Nat.cast_one, Real.one_rpow, one_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add]
        rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; field_simp [hn]]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hterm_ge : ∀ (n : ℕ) (j : Fin (n + 1)) (u : ℂ), ‖u‖ = 1 →
      1 ≤ ‖1 + (Real.exp (-ε n j) : ℂ) * u‖ ∧
        (j ≠ 0 → 2 ≤ ‖1 + (Real.exp (-ε n j) : ℂ) * u‖) := fun n j u hu ↦ by
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    have hexp : Real.exp (-ε n j) = ((Nat.nth Nat.Prime j : ℕ) : ℝ) := by
      dsimp only [ε]; rw [neg_neg, Real.exp_log (by exact_mod_cast hp.pos)]
    have hnorm_p : ‖(Real.exp (-ε n j) : ℂ) * u‖ = ((Nat.nth Nat.Prime j : ℕ) : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hu, mul_one, hexp]
    have htri : ((Nat.nth Nat.Prime j : ℕ) : ℝ) - 1 ≤ ‖1 + (Real.exp (-ε n j) : ℂ) * u‖ := by
      have hsub := norm_sub_norm_le ((Real.exp (-ε n j) : ℂ) * u) (-1)
      rwa [hnorm_p, norm_neg, norm_one, sub_neg_eq_add,
        add_comm ((Real.exp (-ε n j) : ℂ) * u) 1] at hsub
    have hp2 : (2 : ℝ) ≤ ((Nat.nth Nat.Prime j : ℕ) : ℝ) := by exact_mod_cast hp.two_le
    refine ⟨by linarith, fun hj0 ↦ ?_⟩
    have hp0 : 2 ≤ Nat.nth Nat.Prime 0 :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (j : ℕ) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h))
    have hp3 : (3 : ℝ) ≤ ((Nat.nth Nat.Prime j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ Nat.nth Nat.Prime j)
    linarith
  have hlog_ge : ∀ (n : ℕ) (j : Fin (n + 1)) (u : ℂ), ‖u‖ = 1 →
      0 ≤ Real.log (‖1 + (Real.exp (-ε n j) : ℂ) * u‖ ^ 2) ∧
        (j ≠ 0 → 2 * Real.log 2 ≤ Real.log (‖1 + (Real.exp (-ε n j) : ℂ) * u‖ ^ 2)) :=
    fun n j u hu ↦ by
      obtain ⟨h1, h2⟩ := hterm_ge n j u hu
      refine ⟨Real.log_nonneg (by nlinarith), fun hj0 ↦ ?_⟩
      have hl := Real.log_le_log (by norm_num) (by nlinarith [h2 hj0] :
        (4 : ℝ) ≤ ‖1 + (Real.exp (-ε n j) : ℂ) * u‖ ^ 2)
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hl
  have htorus_ge : ∀ (n : ℕ) (θ : UnitAddTorus (Fin (n + 1))),
      2 * Real.log 2 * (n : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ Y_torus n θ := fun n θ ↦ by
    dsimp only [Y_torus]; rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have h0 : 0 ≤ logThermalFactor (ε n 0) (θ 0) := by
      rw [logThermalFactor_def]; exact (hlog_ge n 0 _ (norm_fourier_eq_one (-1) (θ 0))).1
    have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    have hrest : 2 * Real.log 2 * (n : ℝ) ≤
        ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), logThermalFactor (ε n j) (θ j) :=
      (by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm] : 2 * Real.log 2 * (n : ℝ) =
          ∑ _j ∈ Finset.univ.erase (0 : Fin (n + 1)), 2 * Real.log 2).trans_le
        (Finset.sum_le_sum fun j hj ↦ by
          rw [logThermalFactor_def]
          exact (hlog_ge n j _ (norm_fourier_eq_one (-1) (θ j))).2 (Finset.ne_of_mem_erase hj))
    linarith
  have hcexp : ∀ (n : ℕ) (t : ℝ) (j : Fin (n + 1)),
      Complex.exp (-((1 : ℂ) + Complex.I * (t : ℂ)) * (ε n j : ℂ)) =
        (Real.exp (-ε n j) : ℂ) * fourier (-1 : ℤ) (torusFlow (ε n) t j) := fun n t j ↦ by
    rw [show -((1 : ℂ) + Complex.I * (t : ℂ)) * (ε n j : ℂ) =
        ((-ε n j : ℝ) : ℂ) + (-(t * ε n j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.ofReal_exp, fourier_neg_one_torusFlow]; congr 2; push_cast; ring
  have hY_ge : ∀ (n : ℕ) (t : ℝ), 2 * Real.log 2 * (n : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ Y n t :=
    fun n t ↦ by
      have heq : Y n t = Y_torus n (torusFlow (ε n) t) := by
        dsimp only [Y, Y_torus]
        rw [freeFermionPartition_eq_prod, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          one_mul, norm_prod, ← Finset.prod_pow, div_eq_inv_mul]; congr 1
        have hpos_j : ∀ j : Fin (n + 1),
            0 < ‖1 + Complex.exp (-((1 : ℂ) + Complex.I * (t : ℂ)) * (ε n j : ℂ))‖ ^ 2 := by
          intro j; rw [hcexp n t j]
          exact sq_pos_of_pos <| lt_of_lt_of_le zero_lt_one
            (hterm_ge n j _ (norm_fourier_eq_one (-1) _)).1
        rw [Real.log_prod fun j _ ↦ (hpos_j j).ne']
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hcexp n t j, ← logThermalFactor_def]
      rw [heq]; exact htorus_ge n (torusFlow (ε n) t)
  have hB_top : Tendsto (fun n : ℕ ↦ 2 * Real.log 2 * (n : ℝ) / Real.sqrt ((n : ℝ) + 1))
      atTop atTop := by
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      |>.congr fun n ↦ (Real.sqrt_eq_rpow _).symm
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      (hsqrt_top.const_mul_atTop (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_assoc,
      Real.mul_self_sqrt (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine ⟨fun n ↦ linearIndependent_neg_primeLog (n + 1), hlyap, hY_ge, htorus_ge, hB_top,
    fun v ↦ not_tendsto_gaussian_of_ae_lower_bound hB_top (fun n ↦ ?_) v,
    fun τ hτ_pos v ↦ not_tendsto_gaussian_of_ae_lower_bound hB_top (fun n ↦ ?_) v⟩
  · have hm : Measurable (Y_torus n) := (Finset.measurable_sum _ fun j _ ↦
      (measurable_logThermalFactor _).comp (measurable_pi_apply j)).const_mul _
    rw [coe_torusLaw]; exact (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
      (Eventually.of_forall (htorus_ge n))
  · have hm : Measurable (Y n) := by
      have hcont : Continuous (fun t : ℝ ↦
          ‖freeFermionPartition 0 (ε n) ((1 : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by
        simp_rw [freeFermionPartition_def]; fun_prop
      exact (Real.measurable_log.comp hcont.measurable).div_const _
    rw [coe_timeWindowLaw]; exact (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
      (Eventually.of_forall (hY_ge n))

/-! ### Finite-temperature free-fermion SFF, Kronecker–Weyl bridge, and Lyapunov CLT -/

/-- Centering shift `-2β E₀ + 2 ∑_j g_j max(-β ε_j, 0)` for finite-temperature log-SFFs. -/
@[expose] noncomputable def freeFermionThermalCenter (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) : ℝ :=
  -2 * β * E₀ + 2 * ∑ j : Fin L_B, (g j : ℝ) * max (-(β * ε j)) 0

/-- Definitional unfolding of `freeFermionThermalCenter`. -/
lemma freeFermionThermalCenter_def (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) :
    freeFermionThermalCenter β E₀ g ε =
      -2 * β * E₀ + 2 * ∑ j : Fin L_B, (g j : ℝ) * max (-(β * ε j)) 0 := rfl

/-- Finite-temperature free-fermion SFF `e^{-2β E₀} ∏_j ‖1 + e^{-(β + i t) ε_j}‖^{2 g_j}`. -/
@[expose] noncomputable def freeFermionThermalSff (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-2 * β * E₀) * ∏ j : Fin L_B,
    ‖1 + (Real.exp (-(β * ε j)) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^
      (2 * g j)

/-- Definitional unfolding of `freeFermionThermalSff`. -/
lemma freeFermionThermalSff_def (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ)
    (t : ℝ) : freeFermionThermalSff β E₀ g ε t = Real.exp (-2 * β * E₀) * ∏ j : Fin L_B,
      ‖1 + (Real.exp (-(β * ε j)) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^
        (2 * g j) := rfl

/-- Continuity of `freeFermionThermalSff β E₀ g ε`. -/
lemma continuous_freeFermionThermalSff (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) : Continuous (freeFermionThermalSff β E₀ g ε) := by
  rw [show freeFermionThermalSff β E₀ g ε = fun t : ℝ ↦ Real.exp (-2 * β * E₀) * ∏ j : Fin L_B,
      ‖1 + (Real.exp (-(β * ε j)) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^
        (2 * g j) from funext (freeFermionThermalSff_def β E₀ g ε)]
  fun_prop

/-- Degeneracy-grouping identity `‖Z(β + i t)‖² = freeFermionThermalSff β E₀ g ε t`. -/
theorem norm_freeFermionPartition_sq_eq_freeFermionThermalSff (β E₀ : ℝ) {L L_B : ℕ}
    (Λ : Fin L → ℝ) (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (φ : Fin L → Fin L_B)
    (hΛ : ∀ k, Λ k = ε (φ k))
    (hg : ∀ j, (Finset.univ.filter fun k ↦ φ k = j).card = g j) (t : ℝ) :
    ‖freeFermionPartition E₀ Λ ((β : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 =
      freeFermionThermalSff β E₀ g ε t := by
  classical
  rw [freeFermionPartition_eq_prod, norm_mul, mul_pow, freeFermionThermalSff_def]
  have hE₀ : ‖Complex.exp (-((β : ℂ) + Complex.I * (t : ℂ)) * (E₀ : ℂ))‖ ^ 2 =
      Real.exp (-2 * β * E₀) := by
    rw [show -((β : ℂ) + Complex.I * (t : ℂ)) * (E₀ : ℂ) =
        ((-β * E₀ : ℝ) : ℂ) + ((-(t * E₀) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hE₀]; congr 1; rw [norm_prod, ← Finset.prod_pow]
  have hfac :
      (∏ k : Fin L, ‖1 + Complex.exp (-((β : ℂ) + Complex.I * (t : ℂ)) * (Λ k : ℂ))‖ ^ 2) =
        ∏ k : Fin L, ‖1 + (Real.exp (-(β * ε (φ k))) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) * (ε (φ k) : ℂ)))‖ ^ 2 :=
    Finset.prod_congr rfl fun k _ ↦ by
      rw [hΛ k, show -((β : ℂ) + Complex.I * (t : ℂ)) * (ε (φ k) : ℂ) =
        ((-(β * ε (φ k)) : ℝ) : ℂ) + -(Complex.I * (t : ℂ) * (ε (φ k) : ℂ)) by push_cast; ring,
        Complex.exp_add, Complex.ofReal_exp]
  rw [hfac,
    ← Finset.prod_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hconst : ∏ k ∈ Finset.univ.filter (fun k : Fin L ↦ φ k = j),
        ‖1 + (Real.exp (-(β * ε (φ k))) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) * (ε (φ k) : ℂ)))‖ ^ 2 =
      ∏ _k ∈ Finset.univ.filter (fun k : Fin L ↦ φ k = j), ‖1 + (Real.exp (-(β * ε j)) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^ 2 :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; rw [hk]
  rw [hconst, Finset.prod_const, hg j, ← pow_mul]

/-- Centered normalized finite-temperature free-fermion log-SFF observable on `ℝ`. -/
@[expose] noncomputable def freeFermionThermalLogNorm (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) (t : ℝ) : ℝ :=
  (Real.log (freeFermionThermalSff β E₀ g ε t) - freeFermionThermalCenter β E₀ g ε) /
    Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2)

/-- Definitional unfolding of `freeFermionThermalLogNorm`. -/
lemma freeFermionThermalLogNorm_def (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ)
    (t : ℝ) : freeFermionThermalLogNorm β E₀ g ε t =
      (Real.log (freeFermionThermalSff β E₀ g ε t) - freeFermionThermalCenter β E₀ g ε) /
        Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2) := rfl

/-- Measurability of `freeFermionThermalLogNorm β E₀ g ε`. -/
lemma measurable_freeFermionThermalLogNorm (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) : Measurable (freeFermionThermalLogNorm β E₀ g ε) := by
  rw [show freeFermionThermalLogNorm β E₀ g ε = fun t ↦
      (Real.log (freeFermionThermalSff β E₀ g ε t) - freeFermionThermalCenter β E₀ g ε) /
        Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2) from
    funext (freeFermionThermalLogNorm_def β E₀ g ε)]
  exact ((Real.measurable_log.comp
    (continuous_freeFermionThermalSff β E₀ g ε).measurable).sub_const _).div_const _

/-- Torus representation of the centered normalized finite-temperature free-fermion log-SFF. -/
@[expose] noncomputable def torusFreeFermionThermalLogNorm (β : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) (θ : UnitAddTorus (Fin L_B)) : ℝ :=
  (Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹ *
    ∑ j : Fin L_B, (g j : ℝ) * centeredLogThermalFactor (β * ε j) (θ j)

/-- Definitional unfolding of `torusFreeFermionThermalLogNorm`. -/
lemma torusFreeFermionThermalLogNorm_def (β : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ)
    (θ : UnitAddTorus (Fin L_B)) : torusFreeFermionThermalLogNorm β g ε θ =
      (Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹ *
        ∑ j : Fin L_B, (g j : ℝ) * centeredLogThermalFactor (β * ε j) (θ j) := rfl

/-- Measurability of `torusFreeFermionThermalLogNorm β g ε`. -/
lemma measurable_torusFreeFermionThermalLogNorm (β : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) : Measurable (torusFreeFermionThermalLogNorm β g ε) := by
  rw [show torusFreeFermionThermalLogNorm β g ε = fun θ ↦
      (Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹ *
        ∑ j : Fin L_B, (g j : ℝ) * centeredLogThermalFactor (β * ε j) (θ j) from
    funext (torusFreeFermionThermalLogNorm_def β g ε)]
  exact (Finset.measurable_sum _ fun j _ ↦ ((measurable_centeredLogThermalFactor _).comp
    (measurable_pi_apply j)).const_mul _).const_mul _

private lemma ae_freeFermionThermalLogNorm_eq_torus (β E₀ : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    {ε : Fin L_B → ℝ} (hε : LinearIndependent ℚ ε) :
    freeFermionThermalLogNorm β E₀ g ε =ᵐ[volume]
      (torusFreeFermionThermalLogNorm β g ε ∘ torusFlow ε) := by
  let S : Set ℝ := ⋃ (j : Fin L_B) (k : ℤ), {((2 * (k : ℝ) + 1) * Real.pi) / ε j}
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S := by
    rw [ae_iff]; simpa [not_not] using (Set.countable_iUnion fun _ ↦
      Set.countable_iUnion fun _ ↦ Set.countable_singleton _).measure_zero volume
  filter_upwards [hae] with t ht
  have hcos_ne : ∀ j : Fin L_B, Real.cos (t * ε j / 2) ≠ 0 := fun j hcos ↦ by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    exact ht (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k,
      Set.mem_singleton_iff.mpr (by rw [eq_div_iff (hε.ne_zero j)]; linarith)⟩⟩)
  have hfactor_pos : ∀ j : Fin L_B, 0 < ‖1 + (Real.exp (-(β * ε j)) : ℂ) *
      Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^ 2 := fun j ↦ by
    have hunit : ‖Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (t : ℂ) * (ε j : ℂ)) = ((-(t * ε j) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_one_add_ofReal_mul_sq _ hunit, show -(Complex.I * (t : ℂ) * (ε j : ℂ)) =
        -(Complex.I * ((t * ε j : ℝ) : ℂ)) by push_cast; ring, norm_one_add_cexp_neg_I_sq]
    have h1 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero (hcos_ne j))
    nlinarith [sq_nonneg (1 - Real.exp (-(β * ε j))), Real.exp_pos (-(β * ε j))]
  dsimp only [Function.comp_def]
  rw [freeFermionThermalLogNorm_def, torusFreeFermionThermalLogNorm_def, div_eq_inv_mul]
  congr 1; rw [freeFermionThermalSff_def]
  have hprod_ne : (∏ j : Fin L_B, (‖1 + (Real.exp (-(β * ε j)) : ℂ) *
      Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^ 2) ^ (g j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hfactor_pos j).ne'
  rw [show ∏ j : Fin L_B, ‖1 + (Real.exp (-(β * ε j)) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^ (2 * g j) =
      ∏ j : Fin L_B, (‖1 + (Real.exp (-(β * ε j)) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^ 2) ^ (g j) from
      Finset.prod_congr rfl fun j _ ↦ pow_mul _ 2 (g j),
    Real.log_mul (Real.exp_pos _).ne' hprod_ne, Real.log_exp,
    Real.log_prod fun j _ ↦ pow_ne_zero _ (hfactor_pos j).ne', freeFermionThermalCenter_def]
  have hsum_eq : ∑ j : Fin L_B, Real.log ((‖1 + (Real.exp (-(β * ε j)) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (ε j : ℂ)))‖ ^ 2) ^ (g j)) -
      2 * ∑ j : Fin L_B, (g j : ℝ) * max (-(β * ε j)) 0 =
      ∑ j : Fin L_B, (g j : ℝ) * centeredLogThermalFactor (β * ε j) (torusFlow ε t j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_pow, centeredLogThermalFactor_def, logThermalFactor_def,
        fourier_neg_one_torusFlow, (neg_mul β (ε j)).symm]; ring
  rw [← hsum_eq]; ring

private lemma cexp_inner_torusFreeFermionThermalLogNorm (β : ℝ) {L_B : ℕ} (g : Fin L_B → ℕ)
    (ε : Fin L_B → ℝ) (ξ : ℝ) (θ : UnitAddTorus (Fin L_B)) :
    Complex.exp ((inner ℝ (torusFreeFermionThermalLogNorm β g ε θ) ξ : ℝ) * Complex.I) =
      ∏ j : Fin L_B, Complex.exp
        (((ξ * (g j : ℝ) / Real.sqrt (∑ i : Fin L_B, (g i : ℝ) ^ 2)) *
          centeredLogThermalFactor (β * ε j) (θ j) : ℝ) * Complex.I) := by
  rw [← Complex.exp_sum]; congr 1
  rw [torusFreeFermionThermalLogNorm_def, RCLike.inner_apply, conj_trivial]
  set σ : ℝ := Real.sqrt (∑ i : Fin L_B, (g i : ℝ) ^ 2)
  change (((ξ * (σ⁻¹ * ∑ j : Fin L_B,
      (g j : ℝ) * centeredLogThermalFactor (β * ε j) (θ j)) : ℝ) : ℂ) * Complex.I) = _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]; congr 1
  exact_mod_cast (show ξ * (σ⁻¹ * ∑ j : Fin L_B,
      (g j : ℝ) * centeredLogThermalFactor (β * ε j) (θ j)) =
      ∑ j : Fin L_B, (ξ * (g j : ℝ) / σ) * centeredLogThermalFactor (β * ε j) (θ j) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma ae_smul_measure_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) (c : ENNReal) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff] at hp ⊢; rw [smul_apply, smul_eq_mul, hp, mul_zero]

/-- Finite-time empirical weak convergence for `freeFermionThermalLogNorm β E₀ g ε` under
`ℚ`-linear independence of `ε`. -/
theorem tendsto_timeWindowLaw_freeFermionThermalLogNorm (β E₀ : ℝ) {L_B : ℕ}
    (g : Fin L_B → ℕ) {ε : Fin L_B → ℝ} (hε : LinearIndependent ℚ ε)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_top : Tendsto τ atTop atTop) :
    Tendsto (fun k ↦ timeWindowLaw (freeFermionThermalLogNorm β E₀ g ε)
        (measurable_freeFermionThermalLogNorm β E₀ g ε) (hτ_pos k))
      atTop (𝓝 (torusLaw (torusFreeFermionThermalLogNorm β g ε)
        (measurable_torusFreeFermionThermalLogNorm β g ε))) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_
  let f : Fin L_B → UnitAddCircle → ℂ := fun j u ↦ Complex.exp
    (((ξ * (g j : ℝ) / Real.sqrt (∑ i : Fin L_B, (g i : ℝ) ^ 2)) *
      centeredLogThermalFactor (β * ε j) u : ℝ) * Complex.I)
  have hkw := hasTimeAvg_prod_torusFlow_of_continuousOn_compl hε f
    (fun j ↦ ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const).cexp.measurable.comp
      (measurable_centeredLogThermalFactor _))
    (fun _ _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    (fun j ↦ ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const).cexp.continuousOn.comp
      (continuousOn_centeredLogThermalFactor _) (Set.mapsTo_univ _ _))
  have hlim_torus : charFun (torusLaw (torusFreeFermionThermalLogNorm β g ε)
        (measurable_torusFreeFermionThermalLogNorm β g ε) : Measure ℝ) ξ =
      ∫ θ : UnitAddTorus (Fin L_B), (∏ j : Fin L_B, f j (θ j)) ∂(torusHaarMeasure L_B) := by
    rw [charFun_apply, coe_torusLaw,
      integral_map (measurable_torusFreeFermionThermalLogNorm β g ε).aemeasurable (by fun_prop)]
    exact integral_congr_ae
      (Eventually.of_forall (cexp_inner_torusFreeFermionThermalLogNorm β g ε ξ))
  have hcf_eq : ∀ k : ℕ, charFun (timeWindowLaw (freeFermionThermalLogNorm β E₀ g ε)
        (measurable_freeFermionThermalLogNorm β E₀ g ε) (hτ_pos k) : Measure ℝ) ξ =
      (τ k)⁻¹ • ∫ t in (0 : ℝ)..(τ k), ∏ j : Fin L_B, f j (torusFlow ε t j) := fun k ↦ by
    have hae : freeFermionThermalLogNorm β E₀ g ε =ᵐ[timeWindowMeasure (τ k)]
        (torusFreeFermionThermalLogNorm β g ε ∘ torusFlow ε) := by
      rw [timeWindowMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul]
      exact ae_smul_measure_of_ae
        (ae_restrict_of_ae (ae_freeFermionThermalLogNorm_eq_torus β E₀ g hε)) _
    have hcomp_m : Measurable (torusFreeFermionThermalLogNorm β g ε ∘ torusFlow ε) :=
      (measurable_torusFreeFermionThermalLogNorm β g ε).comp (continuous_torusFlow ε).measurable
    rw [charFun_apply, coe_timeWindowLaw, Measure.map_congr hae,
      integral_map hcomp_m.aemeasurable (by fun_prop), integral_timeWindowMeasure (hτ_pos k)]
    exact congrArg ((τ k)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦
      cexp_inner_torusFreeFermionThermalLogNorm β g ε ξ (torusFlow ε t))
  rw [hlim_torus]; simp_rw [hcf_eq]; exact hkw.comp hτ_top

private lemma matrix_trace_eq_freeFermionThermalLogNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β E₀ : ℝ) {L L_B : ℕ}
    (Λ : Fin L → ℝ) (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (φ : Fin L → Fin L_B)
    (hSpec : ∃ e : (Fin L → Bool) ≃ ι,
      ∀ m : Fin L → Bool, hH.eigenvalues (e m) = freeFermionEnergy E₀ Λ m)
    (hΛ : ∀ k, Λ k = ε (φ k)) (hg_card : ∀ j, (Finset.univ.filter fun k ↦ φ k = j).card = g j) :
    (fun t : ℝ ↦
      (Real.log (‖(NormedSpace.exp (-((β : ℂ) + Complex.I * (t : ℂ)) • H)).trace‖ ^ 2) -
        (-2 * β * E₀ + 2 * ∑ j : Fin L_B, (g j : ℝ) * max (-(β * ε j)) 0)) /
        Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2)) =
      freeFermionThermalLogNorm β E₀ g ε := funext fun t ↦ by
  rw [trace_exp_freeFermionHamiltonian hH E₀ Λ hSpec,
    norm_freeFermionPartition_sq_eq_freeFermionThermalSff β E₀ Λ g ε φ hΛ hg_card t,
    freeFermionThermalLogNorm_def, freeFermionThermalCenter_def]

private lemma integrable_eval_torusHaarMeasure {N : ℕ} (j : Fin N) {f : UnitAddCircle → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) :
    Integrable (fun θ : UnitAddTorus (Fin N) ↦ f (θ j)) (torusHaarMeasure N) :=
  (MeasureTheory.measurePreserving_eval
    (fun _ : Fin N ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
    j).integrable_comp_of_integrable hf

private lemma integral_eval_torusHaarMeasure {N : ℕ} (j : Fin N) {f : UnitAddCircle → ℝ}
    (hf : Measurable f) :
    ∫ θ : UnitAddTorus (Fin N), f (θ j) ∂(torusHaarMeasure N) =
      ∫ u : UnitAddCircle, f u ∂AddCircle.haarAddCircle := by
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin N ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) j
  rw [torusHaarMeasure_def]
  conv_rhs =>
    rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable]

/-- Sharp repaired finite-temperature central limit theorem for arbitrary Hermitian free-fermion
Hamiltonians `H_n` with `ℚ`-linearly independent distinct one-particle energies `ε n`,
degeneracies `g n` satisfying the Lyapunov condition `S_q^{L_B} → 0` (`q > 2`), and limiting
weighted dilogarithm variance `σsq`. Proves both finite-time empirical convergence to the torus
law and weak convergence of the torus laws to `gaussianReal 0 ⟨σsq, hσsq⟩`. -/
theorem thm_free_fermion_finite_temp {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (H : ∀ n, Matrix (ι n) (ι n) ℂ)
    (hH : ∀ n, (H n).IsHermitian) {L L_B : ℕ → ℕ} (β : ℝ) (E₀ : ℕ → ℝ)
    (Λ : ∀ n, Fin (L n) → ℝ) (g : ∀ n, Fin (L_B n) → ℕ) (ε : ∀ n, Fin (L_B n) → ℝ)
    (φ : ∀ n, Fin (L n) → Fin (L_B n))
    (hSpec : ∀ n, ∃ e : (Fin (L n) → Bool) ≃ ι n,
      ∀ m : Fin (L n) → Bool, (hH n).eigenvalues (e m) = freeFermionEnergy (E₀ n) (Λ n) m)
    (hΛ : ∀ n k, Λ n k = ε n (φ n k))
    (hg_card : ∀ n j, (Finset.univ.filter fun k ↦ φ n k = j).card = g n j)
    (hε : ∀ n, LinearIndependent ℚ (ε n))
    (hg_pos : ∀ n, 0 < ∑ j : Fin (L_B n), (g n j : ℝ) ^ 2)
    (hlyap : ∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0))
    {σsq : ℝ} (hσsq : 0 ≤ σsq)
    (hvar : Tendsto (fun n ↦
        (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2 * freeFermionThermalVariance (β * ε n j)) /
          ∑ j : Fin (L_B n), (g n j : ℝ) ^ 2)
      atTop (𝓝 σsq)) :
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto (fun k ↦ timeWindowLaw (fun t : ℝ ↦
          (Real.log (‖(NormedSpace.exp (-((β : ℂ) + Complex.I * (t : ℂ)) • H n)).trace‖ ^ 2) -
            (-2 * β * E₀ n + 2 * ∑ j : Fin (L_B n), (g n j : ℝ) * max (-(β * ε n j)) 0)) /
            Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))
          (by
            rw [matrix_trace_eq_freeFermionThermalLogNorm (hH n) β (E₀ n) (Λ n) (g n) (ε n)
              (φ n) (hSpec n) (hΛ n) (hg_card n)]
            exact measurable_freeFermionThermalLogNorm β (E₀ n) (g n) (ε n))
          (hτ_pos k))
        atTop (𝓝 (torusLaw (torusFreeFermionThermalLogNorm β (g n) (ε n))
          (measurable_torusFreeFermionThermalLogNorm β (g n) (ε n))))) ∧
    Tendsto (fun n ↦ torusLaw (torusFreeFermionThermalLogNorm β (g n) (ε n))
        (measurable_torusFreeFermionThermalLogNorm β (g n) (ε n)))
      atTop (𝓝 (⟨gaussianReal 0 ⟨σsq, hσsq⟩,
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σsq, hσsq⟩⟩ :
        ProbabilityMeasure ℝ)) := by
  refine ⟨fun n τ hτ_pos hτ_top ↦ ?_, ?_⟩
  · simpa only [matrix_trace_eq_freeFermionThermalLogNorm (hH n) β (E₀ n) (Λ n) (g n) (ε n)
      (φ n) (hSpec n) (hΛ n) (hg_card n)] using
      tendsto_timeWindowLaw_freeFermionThermalLogNorm β (E₀ n) (g n) (hε n) hτ_pos hτ_top
  · have hprob : ∀ n, IsProbabilityMeasure (torusHaarMeasure (L_B n)) :=
      fun n ↦ isProbabilityMeasure_torusHaarMeasure (L_B n)
    let w : ∀ n, Fin (L_B n) → ℝ := fun n j ↦
      (Real.sqrt (∑ i : Fin (L_B n), (g n i : ℝ) ^ 2))⁻¹ * (g n j : ℝ)
    let X : (n : ℕ) → ℕ → UnitAddTorus (Fin (L_B n)) → ℝ := fun n j θ ↦
      if h : j < L_B n then w n ⟨j, h⟩ * centeredLogThermalFactor (β * ε n ⟨j, h⟩) (θ ⟨j, h⟩)
      else 0
    have hX_eq : ∀ n (j : ℕ) (hj : j < L_B n), X n j = fun θ ↦
        w n ⟨j, hj⟩ * centeredLogThermalFactor (β * ε n ⟨j, hj⟩) (θ ⟨j, hj⟩) :=
      fun n j hj ↦ funext fun θ ↦ by dsimp only [X]; split_ifs; rfl
    have hpow3 : ∀ c a : ℝ, |c * a| ^ (2 + (1 : ℝ)) = |c| ^ 3 * |a| ^ 3 := fun c a ↦ by
      rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_mul, mul_pow]
    have hX_meas : ∀ n, ∀ j < L_B n, AEStronglyMeasurable (X n j) (torusHaarMeasure (L_B n)) :=
      fun n j hj ↦ by rw [hX_eq n j hj]; exact (((measurable_centeredLogThermalFactor _).comp
        (measurable_pi_apply (⟨j, hj⟩ : Fin (L_B n)))).const_mul _).aestronglyMeasurable
    have hX_int : ∀ n, ∀ j < L_B n,
        Integrable (fun θ ↦ |X n j θ| ^ (2 + (1 : ℝ))) (torusHaarMeasure (L_B n)) :=
      fun n j hj ↦ by rw [hX_eq n j hj]; simp_rw [hpow3]; exact (integrable_eval_torusHaarMeasure
        ⟨j, hj⟩ (integrable_centeredLogThermalFactor_abs_pow _ 3)).const_mul _
    set M₃ : ℝ := ∫ u : UnitAddCircle, (|logCosSq u| + Real.log 4) ^ 3 ∂AddCircle.haarAddCircle
    have hS3 := (tendsto_integrableLyapunovRatio_of_exists.mp hlyap) 3 (by norm_num)
    have hX_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range (L_B n),
        ∫ θ, |X n j θ| ^ (2 + (1 : ℝ)) ∂(torusHaarMeasure (L_B n))) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hS3.const_mul M₃)
      have hw_sum : (∑ j : Fin (L_B n), |w n j| ^ 3) = integrableLyapunovRatio (g n) 3 := by
        set S : ℝ := ∑ i : Fin (L_B n), (g n i : ℝ) ^ 2
        have hσ3 : (Real.sqrt S) ^ 3 = S ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (S ^ (1 / 2 : ℝ)) 3,
            ← Real.rpow_mul (hg_pos n).le]; congr 1; ring
        rw [integrableLyapunovRatio_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [w]
        rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _), mul_pow, inv_pow, ← div_eq_inv_mul, hσ3,
          show (g n j : ℝ) ^ (3 : ℝ) = (g n j : ℝ) ^ 3 from by norm_cast]
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦
          ∫ θ, |X n j θ| ^ (2 + (1 : ℝ)) ∂(torusHaarMeasure (L_B n))) (L_B n),
        ← hw_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [hX_eq n j.1 j.2]; simp_rw [Fin.eta, hpow3]
      rw [integral_const_mul, integral_eval_torusHaarMeasure j
        (f := fun u ↦ |centeredLogThermalFactor (β * ε n j) u| ^ 3)
        ((continuous_abs.measurable.comp (measurable_centeredLogThermalFactor _)).pow_const 3),
        mul_comm (|w n j| ^ 3)]
      exact mul_le_mul_of_nonneg_right
        (integral_centeredLogThermalFactor_abs_cube_le (β * ε n j)) (by positivity)
    have hindep : ∀ n, iIndepFun ((Finset.range (L_B n)).restrict (X n))
        (torusHaarMeasure (L_B n)) := fun n ↦ by
      have hpi : iIndepFun (fun (j : Fin (L_B n)) (θ : UnitAddTorus (Fin (L_B n))) ↦
          w n j * centeredLogThermalFactor (β * ε n j) (θ j)) (torusHaarMeasure (L_B n)) := by
        rw [torusHaarMeasure_def]
        exact iIndepFun_pi (X := fun j u ↦ w n j * centeredLogThermalFactor (β * ε n j) u)
          fun j ↦ ((measurable_centeredLogThermalFactor _).const_mul (w n j)).aemeasurable
      let idx : ↥(Finset.range (L_B n)) → Fin (L_B n) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      have hpre := hpi.precomp
        (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h) : Function.Injective idx)
      rwa [show (fun (j : ↥(Finset.range (L_B n))) (θ : UnitAddTorus (Fin (L_B n))) ↦
          w n (idx j) * centeredLogThermalFactor (β * ε n (idx j)) (θ (idx j))) =
        (Finset.range (L_B n)).restrict (X n) from funext fun j ↦ by
          change _ = X n j.1; rw [hX_eq n j.1 (Finset.mem_range.mp j.2)]] at hpre
    have hmean : ∀ n, ∀ j < L_B n, ∫ θ, X n j θ ∂(torusHaarMeasure (L_B n)) = 0 := fun n j hj ↦ by
      rw [hX_eq n j hj, integral_const_mul, integral_eval_torusHaarMeasure ⟨j, hj⟩
        (measurable_centeredLogThermalFactor _), integral_centeredLogThermalFactor_eq_zero,
        mul_zero]
    have hvar' : Tendsto
        (fun n ↦ ∑ j ∈ Finset.range (L_B n), ∫ θ, X n j θ ^ 2 ∂(torusHaarMeasure (L_B n)))
        atTop (𝓝 ((⟨σsq, hσsq⟩ : ℝ≥0) : ℝ)) := hvar.congr fun n ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦
        ∫ θ, X n j θ ^ 2 ∂(torusHaarMeasure (L_B n))) (L_B n), Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX_eq n j.1 j.2]; simp_rw [Fin.eta, mul_pow]
      rw [integral_const_mul, integral_eval_torusHaarMeasure j
          (f := fun u ↦ centeredLogThermalFactor (β * ε n j) u ^ 2)
          ((measurable_centeredLogThermalFactor _).pow_const 2),
        integral_centeredLogThermalFactor_sq]
      dsimp only [w]; rw [mul_pow, inv_pow, Real.sq_sqrt (hg_pos n).le]; ring
    have hL := isLindebergArray_of_lyapunov (δ := 1) zero_lt_one hX_meas hX_int hX_lyap
    refine (hL.tendsto_probabilityMeasure_map_sum hindep hmean hvar').congr fun n ↦
      ProbabilityMeasure.toMeasure_injective ?_
    change (torusHaarMeasure (L_B n)).map (fun θ ↦ ∑ j ∈ Finset.range (L_B n), X n j θ) =
      (torusLaw (torusFreeFermionThermalLogNorm β (g n) (ε n))
        (measurable_torusFreeFermionThermalLogNorm β (g n) (ε n)) : Measure ℝ)
    rw [coe_torusLaw]; congr 1; ext θ
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X n j θ) (L_B n),
      torusFreeFermionThermalLogNorm_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hX_eq n j.1 j.2]; simp only [Fin.eta]; dsimp only [w]; ring

/-! ### Concrete non-diagonal Hermitian free-fermion witness -/

private lemma witness_m₀_ne_m₁ (n : ℕ) :
    (fun _ : Fin (2 * (n + 2)) ↦ false) ≠ (fun _ : Fin (2 * (n + 2)) ↦ true) := fun h ↦ by
  simpa using congrFun h ⟨0, by omega⟩

private noncomputable def witnessVec (n : ℕ) (k : Fin (2 * (n + 2)) → Bool) : ℂ :=
  if k = (fun _ ↦ false) then (3 / 5 : ℂ) else if k = (fun _ ↦ true) then (4 / 5 : ℂ) else 0

private lemma sum_two_pivot {α : Type*} [Fintype α] {a b : α} (hab : a ≠ b) (f : α → ℂ)
    (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) : ∑ k : α, f k = f a + f b := by
  classical
  have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f hmem, Finset.sum_eq_zero fun k hk ↦
      hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
    add_zero]

private noncomputable def witnessRotationMatrix (n : ℕ) :
    Matrix (Fin (2 * (n + 2)) → Bool) (Fin (2 * (n + 2)) → Bool) ℂ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℂ) else 0) - 2 * witnessVec n i * witnessVec n j

private lemma witnessRotationMatrix_star_eq (n : ℕ) :
    star (witnessRotationMatrix n) = witnessRotationMatrix n := by
  ext i j
  have hstar : ∀ k, star (witnessVec n k) = witnessVec n k := fun k ↦ by
    dsimp only [witnessVec]; split_ifs <;> norm_num
  simp only [Matrix.star_apply, witnessRotationMatrix, Matrix.of_apply, star_sub, star_mul, hstar,
    star_ofNat]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij, Ne.symm hij]; ring

private lemma witnessRotationMatrix_unitary (n : ℕ) :
    witnessRotationMatrix n ∈ Matrix.unitaryGroup (Fin (2 * (n + 2)) → Bool) ℂ := by
  classical
  have hv_sum : ∑ k : Fin (2 * (n + 2)) → Bool, witnessVec n k * witnessVec n k = 1 := by
    rw [sum_two_pivot (witness_m₀_ne_m₁ n) _ fun k hk0 hk1 ↦ by simp [witnessVec, hk0, hk1]]
    simp [witnessVec, (witness_m₀_ne_m₁ n).symm]; norm_num
  have hU2 : witnessRotationMatrix n * witnessRotationMatrix n = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin (2 * (n + 2)) → Bool,
        witnessRotationMatrix n i k * witnessRotationMatrix n k j =
          (if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
            2 * witnessVec n j * (if i = k then witnessVec n k else 0) -
            2 * witnessVec n i * (if k = j then witnessVec n k else 0) +
            4 * witnessVec n i * witnessVec n j * (witnessVec n k * witnessVec n k) := fun k ↦ by
      simp only [witnessRotationMatrix, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.sum_ite_eq', hv_sum]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  refine ⟨?_, ?_⟩ <;> rw [witnessRotationMatrix_star_eq] <;> exact hU2

/-- Concrete non-diagonal Hermitian free-fermion Hamiltonian family on `Fin (2 * (n + 2)) → Bool`
with doubly degenerate prime-logarithm one-particle energies `ε_j = log(p_j)`. -/
noncomputable def witnessThermalHamiltonian (n : ℕ) :
    Matrix (Fin (2 * (n + 2)) → Bool) (Fin (2 * (n + 2)) → Bool) ℂ :=
  let φ : Fin (2 * (n + 2)) → Fin (n + 2) := fun k ↦ ⟨k.1 / 2, by omega⟩
  let Λ : Fin (2 * (n + 2)) → ℝ := fun k ↦ Real.log ((Nat.nth Nat.Prime (φ k) : ℕ) : ℝ)
  witnessRotationMatrix n * Matrix.diagonal (fun m ↦ (freeFermionEnergy 0 Λ m : ℂ)) *
    star (witnessRotationMatrix n)

private lemma witnessThermalHamiltonian_isHermitian (n : ℕ) :
    (witnessThermalHamiltonian n).IsHermitian :=
  isHermitian_unitary_conj_diagonal (Equiv.refl _) _
    ⟨witnessRotationMatrix n, witnessRotationMatrix_unitary n⟩

private lemma witnessThermalHamiltonian_spec (n : ℕ) :
    ∃ e : (Fin (2 * (n + 2)) → Bool) ≃ (Fin (2 * (n + 2)) → Bool),
      ∀ m, (witnessThermalHamiltonian_isHermitian n).eigenvalues (e m) = freeFermionEnergy 0
        (fun k : Fin (2 * (n + 2)) ↦ Real.log
          ((Nat.nth Nat.Prime (⟨k.1 / 2, by omega⟩ : Fin (n + 2)) : ℕ) : ℝ)) m :=
  exists_equiv_eigenvalues_eq_of_unitary_conj (Equiv.refl _) _
    ⟨witnessRotationMatrix n, witnessRotationMatrix_unitary n⟩
    (witnessThermalHamiltonian_isHermitian n)

private lemma witness_fiber_card (n : ℕ) (j : Fin (n + 2)) :
    (Finset.univ.filter fun k : Fin (2 * (n + 2)) ↦
      (⟨k.1 / 2, by omega⟩ : Fin (n + 2)) = j).card = 2 := by
  have hj := j.isLt
  have heq : (Finset.univ.filter fun k : Fin (2 * (n + 2)) ↦
      (⟨k.1 / 2, by omega⟩ : Fin (n + 2)) = j) =
      ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩} : Finset (Fin (2 * (n + 2)))) := by
    ext k; have hk := k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [heq, Finset.card_pair]; intro h; have h' := congrArg Fin.val h; dsimp at h'; omega

private lemma witness_thermal_var_tendsto :
    let ε : ∀ n, Fin (n + 2) → ℝ := fun _ j ↦ Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ)
    let g : ∀ n, Fin (n + 2) → ℕ := fun _ _ ↦ 2
    Tendsto (fun n ↦ (∑ j : Fin (n + 2), (g n j : ℝ) ^ 2 *
        freeFermionThermalVariance (1 * ε n j)) /
      ∑ j : Fin (n + 2), (g n j : ℝ) ^ 2) atTop (𝓝 0) := by
  intro ε g
  have hp_ge : ∀ j : ℕ, j + 2 ≤ Nat.nth Nat.Prime j := fun j ↦ by
    induction j with
    | zero => exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
    | succ j ih =>
      have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
      omega
  refine squeeze_zero (g := fun n : ℕ ↦ (Real.pi ^ 2 / 3) * ((n : ℝ) + 2)⁻¹)
    (fun n ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (freeFermionThermalVariance_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun n ↦ ?_) (by simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ))))).const_mul (Real.pi ^ 2 / 3))
  have hterm : ∀ j : Fin (n + 2), freeFermionThermalVariance (1 * ε n j) ≤
      (Real.pi ^ 2 / 3) * (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹) := fun j ↦ by
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    have hpos : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast hp.pos
    have hexp : Real.exp (-2 * |1 * ε n j|) = ((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹ := by
      dsimp only [ε]
      rw [one_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)),
        show -2 * Real.log (Nat.nth Nat.Prime j : ℝ) =
            Real.log (((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹) by
          rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring, Real.exp_log (by positivity)]
    have hj_le : ((j : ℝ) + 2) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast hp_ge j
    have hinv : ((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ := by
      rw [show ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ = (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ by
        field_simp; ring]
      exact inv_anti₀ (by positivity) (by nlinarith)
    exact (freeFermionThermalVariance_le_mul_exp _).trans <| by
      rw [hexp]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have htele : ∑ j : Fin (n + 2), (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹) = 1 - ((n : ℝ) + 3)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) (n + 2)]
    have hgen : ∀ m : ℕ, ∑ k ∈ Finset.range m, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) =
        1 - ((m : ℝ) + 1)⁻¹ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    rw [hgen (n + 2)]; push_cast; ring_nf
  have hsum_le : ∑ j : Fin (n + 2), freeFermionThermalVariance (1 * ε n j) ≤ Real.pi ^ 2 / 3 :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans <| by
      rw [← Finset.mul_sum, htele]; have : (0 : ℝ) ≤ ((n : ℝ) + 3)⁻¹ := by positivity
      nlinarith [Real.pi_pos]
  have hden : ∑ j : Fin (n + 2), (g n j : ℝ) ^ 2 = 4 * ((n : ℝ) + 2) := by
    simp [g, Finset.sum_const, nsmul_eq_mul]; ring
  have hnum : ∑ j : Fin (n + 2), (g n j : ℝ) ^ 2 * freeFermionThermalVariance (1 * ε n j) =
      4 * ∑ j : Fin (n + 2), freeFermionThermalVariance (1 * ε n j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; norm_num
  rw [hnum, hden, mul_div_mul_left _ _ four_ne_zero, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hsum_le (by positivity)

/-- Intended-domain witness instantiating `thm_free_fermion_finite_temp` on the non-diagonal
Hermitian Hamiltonian `witnessThermalHamiltonian` (`β = 1`, `g = 2`, `ε_j = log p_j`). -/
theorem witness_thm_free_fermion_finite_temp :
    let ε : ∀ n, Fin (n + 2) → ℝ := fun _ j ↦ Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ)
    let g : ∀ n, Fin (n + 2) → ℕ := fun _ _ ↦ 2
    (∀ n, (witnessThermalHamiltonian n).IsHermitian) ∧
    (∀ n, ∃ a b, a ≠ b ∧ witnessThermalHamiltonian n a b ≠ 0) ∧
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto (fun k ↦ timeWindowLaw (fun t : ℝ ↦
          (Real.log (‖(NormedSpace.exp (-((1 : ℂ) + Complex.I * (t : ℂ)) •
              witnessThermalHamiltonian n)).trace‖ ^ 2) - (-2 * (1 : ℝ) * 0 +
              2 * ∑ j : Fin (n + 2), (g n j : ℝ) * max (-((1 : ℝ) * ε n j)) 0)) /
            Real.sqrt (∑ j : Fin (n + 2), (g n j : ℝ) ^ 2))
          (by
            rw [← Complex.ofReal_one, matrix_trace_eq_freeFermionThermalLogNorm
              (witnessThermalHamiltonian_isHermitian n) 1 0 _ (g n) (ε n)
              (fun k ↦ ⟨k.1 / 2, by omega⟩) (witnessThermalHamiltonian_spec n)
              (fun _ ↦ rfl) (witness_fiber_card n)]
            exact measurable_freeFermionThermalLogNorm 1 0 (g n) (ε n)) (hτ_pos k))
        atTop (𝓝 (torusLaw (torusFreeFermionThermalLogNorm 1 (g n) (ε n))
          (measurable_torusFreeFermionThermalLogNorm 1 (g n) (ε n))))) ∧
    Tendsto (fun n ↦ torusLaw (torusFreeFermionThermalLogNorm 1 (g n) (ε n))
        (measurable_torusFreeFermionThermalLogNorm 1 (g n) (ε n)))
      atTop (𝓝 (⟨gaussianReal 0 0, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro ε g
  let φ : ∀ n, Fin (2 * (n + 2)) → Fin (n + 2) := fun _ k ↦ ⟨k.1 / 2, by omega⟩
  let Λ : ∀ n, Fin (2 * (n + 2)) → ℝ := fun n k ↦ ε n (φ n k)
  have hg_pos : ∀ n, 0 < ∑ j : Fin (n + 2), (g n j : ℝ) ^ 2 := fun _ ↦
    Finset.sum_pos (fun _ _ ↦ by dsimp only [g]; norm_num) Finset.univ_nonempty
  have hlyap : ∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0) := by
    refine ⟨4, by norm_num, ?_⟩
    rw [show (fun n : ℕ ↦ integrableLyapunovRatio (g n) 4) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ from
      funext fun n ↦ by
        have hn : (n : ℝ) + 2 ≠ 0 := by positivity
        rw [integrableLyapunovRatio_def]
        simp only [g, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add]
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        field_simp [hn]]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hclt := thm_free_fermion_finite_temp witnessThermalHamiltonian
    witnessThermalHamiltonian_isHermitian 1 (fun _ ↦ 0) Λ g ε φ
    witnessThermalHamiltonian_spec (fun _ _ ↦ rfl) witness_fiber_card
    (fun n ↦ linearIndependent_primeLog (n + 2)) hg_pos hlyap (le_refl 0)
    witness_thermal_var_tendsto
  have hnondiag : ∀ n, ∃ a b, a ≠ b ∧ witnessThermalHamiltonian n a b ≠ 0 := fun n ↦ by
    classical
    let m₀ : Fin (2 * (n + 2)) → Bool := fun _ ↦ false
    let m₁ : Fin (2 * (n + 2)) → Bool := fun _ ↦ true
    have hm := witness_m₀_ne_m₁ n; refine ⟨m₀, m₁, hm, ?_⟩
    let d : (Fin (2 * (n + 2)) → Bool) → ℝ := freeFermionEnergy 0 (Λ n)
    have hd0 : d m₀ = 0 := by simp [d, freeFermionEnergy_def, m₀]
    have hd1_pos : 0 < d m₁ := by
      rw [show d m₁ = ∑ k : Fin (2 * (n + 2)), Λ n k by simp [d, freeFermionEnergy_def, m₁]]
      refine Finset.sum_pos' (fun k _ ↦ Real.log_nonneg (by exact_mod_cast
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (φ n k)).one_lt.le))
        ⟨⟨2, by omega⟩, Finset.mem_univ _, Real.log_pos (by exact_mod_cast
          (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (φ n ⟨2, by omega⟩)).one_lt)⟩
    have hentry : witnessThermalHamiltonian n m₀ m₁ = (168 / 625 : ℂ) * (d m₁ : ℂ) := by
      dsimp only [witnessThermalHamiltonian]
      rw [witnessRotationMatrix_star_eq, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      rw [sum_two_pivot hm _ fun k hk0 hk1 ↦ by
        have h0 : witnessRotationMatrix n m₀ k = 0 := by
          simp [witnessRotationMatrix, witnessVec, m₀, hk0, hk0.symm, hk1]
        rw [h0, zero_mul, zero_mul]]
      have hlam : (fun k : Fin (2 * (n + 2)) ↦ Real.log
          ((Nat.nth Nat.Prime (⟨k.1 / 2, by omega⟩ : Fin (n + 2)) : ℕ) : ℝ)) = Λ n := rfl
      rw [hlam, show (freeFermionEnergy 0 (Λ n) m₀ : ℂ) = (d m₀ : ℂ) from rfl, hd0,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
        show (freeFermionEnergy 0 (Λ n) m₁ : ℂ) = (d m₁ : ℂ) from rfl]
      simp [witnessRotationMatrix, witnessVec, m₀, m₁, hm, hm.symm]; ring
    rw [hentry]; exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd1_pos.ne')
  refine ⟨witnessThermalHamiltonian_isHermitian, hnondiag, fun n τ hτ_pos hτ_top ↦ ?_, hclt.2⟩
  simpa only [Complex.ofReal_one] using hclt.1 n hτ_pos hτ_top

end Papers.arxiv_2505_05199
