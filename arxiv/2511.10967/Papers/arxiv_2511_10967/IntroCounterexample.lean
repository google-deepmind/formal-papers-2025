module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.CovarianceFormula
public import Papers.arxiv_2511_10967.HighDimensional

/-!
# Section 1 Counterexample Family and Refutation of Universal Negative Covariance

This module formalizes the Section 1 (`root.tex:71-78`) Metropolis–Hastings example with standard
Gaussian target $\pi(x) = \mathcal{N}(0, 1)$ (`gaussianTarget 0`) and autoregressive Gaussian
proposal $q_c(y \mid x) = \mathcal{N}(-cx, 2)$ (`introProposal c`), and refutes the Section 1 prose
claim (`root.tex:77`) that $\mathrm{Cov}(X_t, X_{t+1}) < 0$ for *all* $c \in (0, 1)$:

1. **Proposal validity**: `introProposal c` satisfies `IsProposalDensity` for every
   $c \in \mathbb{R}$ (`isProposalDensity_introProposal`).
2. **Strictly positive covariance at $c = 0$**: for the independent Gaussian proposal
   $q_0(y \mid x) = \mathcal{N}(0, 2)$, symmetry yields
   $\mathrm{Cov}(X_t, X_{t+1}) = \int_{\mathbb{R}} x^2\,(1 - r(x))\,\pi(x)\,\mathrm{d}x > 0$
   (`mhUnitLagCov_introProposal_zero_pos`).
3. **Continuity in $c$**: dominated convergence on Lemma 3.1 (`mhUnitLagCov_eq`) establishes that
   $c \mapsto \mathrm{Cov}(X_t, X_{t+1})(c)$ is continuous on $\mathbb{R}$
   (`continuous_mhUnitLagCov_introProposal`).
4. **Refutation of universal negativity on $(0, 1)$**: by continuity at $c = 0$, there exists
   $c \in (0, 1)$ with $0 < \mathrm{Cov}(X_t, X_{t+1})(c)$ (`not_intro_cov_neg_for_all_c`).
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2511_10967

/-! ### Proposal family $q_c(y \mid x) = \mathcal{N}(-cx, 2)$ -/

/-- Section 1 autoregressive Gaussian proposal density $q_c(y \mid x) = \mathcal{N}(-cx, 2)$
(`root.tex:72-73`). -/
def introProposal (c : ℝ) (x y : ℝ) : ℝ :=
  gaussianPDFReal (-c * x) 2 y

/-- Definitional formula for `introProposal`. -/
theorem introProposal_def (c : ℝ) :
    introProposal c = fun x y : ℝ ↦ gaussianPDFReal (-c * x) 2 y := by rfl

/-- Pointwise evaluation of `introProposal`. -/
@[simp, grind =]
theorem introProposal_apply (c x y : ℝ) :
    introProposal c x y = gaussianPDFReal (-c * x) 2 y := by rfl

/-- Explicit exponential formula for `introProposal c x y`. -/
theorem introProposal_eq_exp (c x y : ℝ) :
    introProposal c x y =
      (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(y + c * x) ^ 2 / 4) := by
  rw [introProposal_apply, gaussianPDFReal]
  have h1 : (y - -(c * x)) ^ 2 = (y + c * x) ^ 2 := by ring
  have h2 : (2 : ℝ≥0) = (2 : ℝ) := rfl
  simp only [NNReal.coe_ofNat, neg_mul]
  rw [h1]
  congr 2
  ring

/-- Strict positivity of `introProposal c x y`. -/
theorem introProposal_pos (c x y : ℝ) : 0 < introProposal c x y := by
  rw [introProposal_apply]
  exact gaussianPDFReal_pos (-c * x) 2 y (by norm_num)

/-- Nonnegativity of `introProposal c x y`. -/
theorem introProposal_nonneg (c x y : ℝ) : 0 ≤ introProposal c x y :=
  (introProposal_pos c x y).le

/-- Uniform upper bound `introProposal c x y ≤ (√(4π))⁻¹`. -/
theorem introProposal_le (c x y : ℝ) :
    introProposal c x y ≤ (Real.sqrt (2 * Real.pi * 2))⁻¹ := by
  rw [introProposal_eq_exp]
  have hexp : Real.exp (-(y + c * x) ^ 2 / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsq : 0 ≤ (y + c * x) ^ 2 := sq_nonneg _
    linarith
  calc
    (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(y + c * x) ^ 2 / 4)
      ≤ (Real.sqrt (2 * Real.pi * 2))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi * 2))⁻¹ := mul_one _

/-- Joint continuity of `(x, y) ↦ introProposal c x y`. -/
theorem continuous_uncurry_introProposal (c : ℝ) :
    Continuous (Function.uncurry (introProposal c)) := by
  have heq : Function.uncurry (introProposal c) =
      fun p : ℝ × ℝ ↦
        (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(p.2 + c * p.1) ^ 2 / 4) := by
    ext ⟨x, y⟩
    exact introProposal_eq_exp c x y
  rw [heq]
  fun_prop

/-- For every $c \in \mathbb{R}$, `introProposal c` is a valid Markov proposal transition
density. -/
theorem isProposalDensity_introProposal (c : ℝ) :
    IsProposalDensity (introProposal c) := by
  refine ⟨(continuous_uncurry_introProposal c).measurable,
    fun x y ↦ introProposal_nonneg c x y,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [introProposal_def] using integrable_gaussianPDFReal (-c * x) 2
  · simpa only [introProposal_apply] using integral_gaussianPDFReal_eq_one (-c * x) (by norm_num)

/-! ### Strict positivity of the unit-lag covariance at $c = 0$ -/

private lemma introProposal_zero_apply (x y : ℝ) :
    introProposal 0 x y = gaussianPDFReal 0 2 y := by
  simp [introProposal_apply]

private lemma introProposal_zero_neg (x y : ℝ) :
    introProposal 0 x (-y) = introProposal 0 x y := by
  simp only [introProposal_eq_exp, zero_mul, add_zero, neg_sq]

private lemma gaussianTarget_zero_neg (y : ℝ) :
    gaussianTarget 0 (-y) = gaussianTarget 0 y := by
  simp only [gaussianTarget_apply, sub_zero, neg_sq]

private lemma mhAccept_introProposal_zero_neg (x y : ℝ) :
    mhAccept (gaussianTarget 0) (introProposal 0) x (-y) =
      mhAccept (gaussianTarget 0) (introProposal 0) x y := by
  rw [mhAccept_def, mhAccept_def, introProposal_zero_neg, gaussianTarget_zero_neg]
  simp only [introProposal_zero_apply]

private lemma mhCondMean_introProposal_zero (x : ℝ) :
    mhCondMean (gaussianTarget 0) (introProposal 0) x =
      x * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) := by
  rw [mhCondMean_apply]
  have hodd :
      (∫ y : ℝ, y * mhAccept (gaussianTarget 0) (introProposal 0) x y *
        introProposal 0 x y) = 0 := by
    have hneg :
        (∫ y : ℝ,
          (-y) * mhAccept (gaussianTarget 0) (introProposal 0) x (-y) * introProposal 0 x (-y)) =
        ∫ y : ℝ, y * mhAccept (gaussianTarget 0) (introProposal 0) x y * introProposal 0 x y :=
      MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦
        y * mhAccept (gaussianTarget 0) (introProposal 0) x y * introProposal 0 x y) volume
    have hflip :
        (fun y : ℝ ↦
          (-y) * mhAccept (gaussianTarget 0) (introProposal 0) x (-y) * introProposal 0 x (-y)) =
        fun y : ℝ ↦
          -(y * mhAccept (gaussianTarget 0) (introProposal 0) x y * introProposal 0 x y) := by
      ext y
      rw [mhAccept_introProposal_zero_neg, introProposal_zero_neg]
      ring
    rw [hflip, integral_neg] at hneg
    linarith
  rw [hodd, zero_add]

private lemma one_sub_overallAcceptProb_eq_integral (x : ℝ) :
    1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x =
      ∫ y : ℝ, (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) * introProposal 0 x y := by
  have hπ := isProbDensity_gaussianTarget 0
  have hq := isProposalDensity_introProposal 0
  have hint1 : Integrable (fun y : ℝ ↦ introProposal 0 x y) volume := hq.integrable x
  have hint2 : Integrable (fun y : ℝ ↦ mhAccept (gaussianTarget 0) (introProposal 0) x y *
      introProposal 0 x y) volume := hq.integrable_mhAccept_mul hπ x
  have hexp :
      (fun y : ℝ ↦ (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) * introProposal 0 x y) =
      fun y : ℝ ↦
        introProposal 0 x y - mhAccept (gaussianTarget 0) (introProposal 0) x y *
          introProposal 0 x y := by
    ext y; ring
  rw [hexp, integral_sub hint1 hint2, hq.integral_eq_one x, overallAcceptProb_apply]

private lemma mhAccept_introProposal_zero_eq_min_exp (x y : ℝ) :
    mhAccept (gaussianTarget 0) (introProposal 0) x y =
      min 1 (Real.exp (-(y ^ 2 - x ^ 2) / 4)) := by
  have hπx : 0 < gaussianTarget 0 x := gaussianTarget_pos 0 x
  have hqxy : 0 < introProposal 0 x y := introProposal_pos 0 x y
  rw [mhAccept_of_mul_ne_zero (mul_pos hπx hqxy).ne']
  congr 1
  rw [gaussianTarget_apply, gaussianTarget_apply, introProposal_eq_exp, introProposal_eq_exp]
  simp only [sub_zero, zero_mul, add_zero]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  have h2 : (Real.sqrt (2 * Real.pi * 2))⁻¹ ≠ 0 := by positivity
  have hexp1 : Real.exp (-(y ^ 2) / 2) * Real.exp (-(x ^ 2) / 4) =
      Real.exp (-(y ^ 2) / 2 + -(x ^ 2) / 4) := (Real.exp_add _ _).symm
  have hexp2 : Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 4) =
      Real.exp (-(x ^ 2) / 2 + -(y ^ 2) / 4) := (Real.exp_add _ _).symm
  calc
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-x ^ 2 / 4))) /
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-y ^ 2 / 4)))
      = (Real.exp (-y ^ 2 / 2) * Real.exp (-x ^ 2 / 4)) /
          (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 4)) := by
        field_simp [h1, h2]
    _ = Real.exp ((-y ^ 2 / 2 + -x ^ 2 / 4) - (-x ^ 2 / 2 + -y ^ 2 / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    _ = Real.exp (-(y ^ 2 - x ^ 2) / 4) := by
        congr 1; ring

private lemma one_sub_overallAcceptProb_nonneg (x : ℝ) :
    0 ≤ 1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x := by
  rw [one_sub_overallAcceptProb_eq_integral]
  refine integral_nonneg fun y ↦ mul_nonneg ?_ (introProposal_nonneg 0 x y)
  linarith [mhAccept_le_one (gaussianTarget 0) (introProposal 0) x y]

private lemma one_sub_overallAcceptProb_lower_bound {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    (1 - Real.exp (-3 / 4)) * introProposal 0 0 3 ≤
      1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x := by
  rw [one_sub_overallAcceptProb_eq_integral]
  have hπ := isProbDensity_gaussianTarget 0
  have hq := isProposalDensity_introProposal 0
  have hint : Integrable
      (fun y : ℝ ↦ (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) * introProposal 0 x y)
      volume := by
    have hexp :
        (fun y : ℝ ↦ (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) *
          introProposal 0 x y) =
        fun y : ℝ ↦ introProposal 0 x y -
          mhAccept (gaussianTarget 0) (introProposal 0) x y * introProposal 0 x y := by
      ext y; ring
    rw [hexp]
    exact (hq.integrable x).sub (hq.integrable_mhAccept_mul hπ x)
  have hnonneg : ∀ y : ℝ,
      0 ≤ (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) * introProposal 0 x y := fun y ↦
    mul_nonneg (by linarith [mhAccept_le_one (gaussianTarget 0) (introProposal 0) x y])
      (introProposal_nonneg 0 x y)
  have hset_le :
      (∫ y in Ioo (2 : ℝ) 3,
        (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) * introProposal 0 x y) ≤
      ∫ y : ℝ, (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) * introProposal 0 x y :=
    setIntegral_le_integral hint (ae_of_all _ hnonneg)
  have hconst_le :
      (1 - Real.exp (-3 / 4)) * introProposal 0 0 3 ≤
        ∫ y in Ioo (2 : ℝ) 3,
          (1 - mhAccept (gaussianTarget 0) (introProposal 0) x y) * introProposal 0 x y := by
    have hvol : ∫ _y in Ioo (2 : ℝ) 3, (1 - Real.exp (-3 / 4)) * introProposal 0 0 3 =
        (1 - Real.exp (-3 / 4)) * introProposal 0 0 3 := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo]
      norm_num
    rw [← hvol]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Ioo fun y hy ↦ ?_
    have hα_le : mhAccept (gaussianTarget 0) (introProposal 0) x y ≤ Real.exp (-3 / 4) := by
      rw [mhAccept_introProposal_zero_eq_min_exp]
      refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hy2 : 4 ≤ y ^ 2 := by nlinarith [hy.1, hy.2]
      linarith
    have hq_ge : introProposal 0 0 3 ≤ introProposal 0 x y := by
      rw [introProposal_eq_exp, introProposal_eq_exp]
      simp only [zero_mul, add_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hy2 : y ^ 2 ≤ 9 := by nlinarith [hy.1, hy.2]
      linarith
    have h1 : 0 ≤ 1 - Real.exp (-3 / 4) := by
      have : Real.exp (-3 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    exact mul_le_mul (by linarith) hq_ge (introProposal_nonneg 0 0 3) (by linarith)
  exact hconst_le.trans hset_le

/-- At $c = 0$ (independent Gaussian proposal $\mathcal{N}(0, 2)$), the unit-lag covariance of the
Section 1 chain with standard Gaussian target $\mathcal{N}(0, 1)$ is strictly positive. -/
theorem mhUnitLagCov_introProposal_zero_pos :
    0 < mhUnitLagCov (gaussianTarget 0) (introProposal 0) := by
  have hπ := isTargetDensity_gaussianTarget 0
  have hq := isProposalDensity_introProposal 0
  rw [mhUnitLagCov_def, targetMean_gaussianTarget, mul_zero, sub_zero, mhJointSecondMoment_def]
  have hfun :
      (fun x : ℝ ↦ mhCondMean (gaussianTarget 0) (introProposal 0) x * x * gaussianTarget 0 x) =
      fun x : ℝ ↦ x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
        gaussianTarget 0 x := by
    ext x
    rw [mhCondMean_introProposal_zero]
    ring
  rw [hfun]
  have hmeas_r : Measurable (overallAcceptProb (gaussianTarget 0) (introProposal 0)) := by
    have hm : StronglyMeasurable (fun p : ℝ × ℝ ↦
        mhAccept (gaussianTarget 0) (introProposal 0) p.1 p.2 * introProposal 0 p.1 p.2) :=
      ((measurable_uncurry_mhAccept hπ.measurable hq.measurable).mul
        hq.measurable).stronglyMeasurable
    have heq : overallAcceptProb (gaussianTarget 0) (introProposal 0) =
        fun x : ℝ ↦ ∫ y : ℝ, mhAccept (gaussianTarget 0) (introProposal 0) x y *
          introProposal 0 x y := by
      ext x
      exact overallAcceptProb_apply _ _ x
    rw [heq]
    exact hm.integral_prod_right'.measurable
  have hint : Integrable
      (fun x : ℝ ↦ x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
        gaussianTarget 0 x) volume := by
    refine hπ.integrable_mul_sq.mono'
      ((((measurable_id.pow_const 2).mul (measurable_const.sub hmeas_r)).mul
        hπ.measurable).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hr0 : 0 ≤ overallAcceptProb (gaussianTarget 0) (introProposal 0) x := by
      rw [overallAcceptProb_apply]
      exact integral_nonneg fun y ↦ mul_nonneg
        (mhAccept_nonneg hπ.nonneg hq.nonneg x y) (hq.nonneg x y)
    have h1r0 : 0 ≤ 1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x :=
      one_sub_overallAcceptProb_nonneg x
    have h1r1 : 1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x ≤ 1 := by linarith
    have hnonneg :
        0 ≤ x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
          gaussianTarget 0 x :=
      mul_nonneg (mul_nonneg (sq_nonneg x) h1r0) (hπ.nonneg x)
    rw [Real.norm_of_nonneg hnonneg]
    calc
      x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) * gaussianTarget 0 x
        = (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
            (x ^ 2 * gaussianTarget 0 x) := by ring
      _ ≤ 1 * (x ^ 2 * gaussianTarget 0 x) :=
          mul_le_mul_of_nonneg_right h1r1 (mul_nonneg (sq_nonneg x) (hπ.nonneg x))
      _ = x ^ 2 * gaussianTarget 0 x := one_mul _
  have hnonneg : ∀ x : ℝ,
      0 ≤ x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
        gaussianTarget 0 x := fun x ↦
    mul_nonneg (mul_nonneg (sq_nonneg x) (one_sub_overallAcceptProb_nonneg x)) (hπ.nonneg x)
  have hset_le :
      (∫ x in Ioo (1 / 2 : ℝ) 1,
        x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
          gaussianTarget 0 x) ≤
      ∫ x : ℝ,
        x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
          gaussianTarget 0 x :=
    setIntegral_le_integral hint (ae_of_all _ hnonneg)
  set c0 : ℝ := (1 / 4 : ℝ) * ((1 - Real.exp (-3 / 4)) * introProposal 0 0 3) * gaussianTarget 0 1
  have hc0_pos : 0 < c0 := by
    have hexp_lt : Real.exp (-3 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact mul_pos (mul_pos (by norm_num) (mul_pos (by linarith) (introProposal_pos 0 0 3)))
      (gaussianTarget_pos 0 1)
  have hlow : (1 / 2 : ℝ) * c0 ≤
      ∫ x in Ioo (1 / 2 : ℝ) 1,
        x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) *
          gaussianTarget 0 x := by
    have hvol : ∫ _x in Ioo (1 / 2 : ℝ) 1, c0 = (1 / 2 : ℝ) * c0 := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo]
      norm_num
    rw [← hvol]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Ioo fun x hx ↦ ?_
    have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1, hx.2]
    have hr : (1 - Real.exp (-3 / 4)) * introProposal 0 0 3 ≤
        1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x :=
      one_sub_overallAcceptProb_lower_bound hx
    have hπx : gaussianTarget 0 1 ≤ gaussianTarget 0 x := by
      rw [gaussianTarget_apply, gaussianTarget_apply]
      simp only [sub_zero, one_pow]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    have h1 : 0 ≤ (1 - Real.exp (-3 / 4)) * introProposal 0 0 3 := by
      have hexp_lt : Real.exp (-3 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact mul_nonneg (by linarith) (introProposal_nonneg 0 0 3)
    have hstep1 :
        (1 / 4 : ℝ) * ((1 - Real.exp (-3 / 4)) * introProposal 0 0 3) ≤
          x ^ 2 * (1 - overallAcceptProb (gaussianTarget 0) (introProposal 0) x) :=
      mul_le_mul hx2 hr h1 (sq_nonneg x)
    exact mul_le_mul hstep1 hπx (gaussianTarget_pos 0 1).le
      (mul_nonneg (sq_nonneg x) (one_sub_overallAcceptProb_nonneg x))
  exact (mul_pos (by norm_num) hc0_pos).trans_le (hlow.trans hset_le)

/-! ### Continuity of $c \mapsto \mathrm{Cov}(X_t, X_{t+1})(c)$ and refutation on $(0, 1)$ -/

private lemma integrable_gaussianPDFReal_zero_two_sq :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 2 x) volume := by
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 2) :=
    TauCeti.integrable_pow_gaussianReal 0 2 2
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (by norm_num : (2 : ℝ≥0) ≠ 0)).mp h2).congr (ae_of_all _ fun x ↦ by
      simp only [smul_eq_mul, mul_comm])

private lemma sqrt_gaussianTarget_zero_eq_mul_gaussianPDFReal (x : ℝ) :
    Real.sqrt (gaussianTarget 0 x) =
      Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹) * Real.sqrt (2 * Real.pi * 2) *
        gaussianPDFReal 0 2 x := by
  rw [gaussianTarget_apply, gaussianPDFReal]
  simp only [sub_zero, NNReal.coe_ofNat]
  rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * 2) ≠ 0 := by positivity
  have hexp : -(x ^ 2) / 2 / 2 = -(x ^ 2) / (2 * 2) := by ring
  rw [hexp]
  field_simp [hsqrt_ne]

private lemma integrable_intro_dominator :
    Integrable (fun p : ℝ × ℝ ↦
      (Real.sqrt (2 * Real.pi * 2))⁻¹ *
        ((p.1 - p.2) ^ 2 * Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2)))
      (volume.prod volume) := by
  set C : ℝ := Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹) * Real.sqrt (2 * Real.pi * 2)
  have hC0 : 0 ≤ C := by positivity
  have hdom1 : Integrable (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 * gaussianPDFReal 0 2 p.1) * gaussianPDFReal 0 2 p.2) (volume.prod volume) :=
    integrable_gaussianPDFReal_zero_two_sq.mul_prod (integrable_gaussianPDFReal 0 2)
  have hdom2 : Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 2 p.1 * (p.2 ^ 2 * gaussianPDFReal 0 2 p.2)) (volume.prod volume) :=
    (integrable_gaussianPDFReal 0 2).mul_prod integrable_gaussianPDFReal_zero_two_sq
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      ((Real.sqrt (2 * Real.pi * 2))⁻¹ * (2 * C ^ 2)) *
        ((p.1 ^ 2 * gaussianPDFReal 0 2 p.1) * gaussianPDFReal 0 2 p.2 +
          gaussianPDFReal 0 2 p.1 * (p.2 ^ 2 * gaussianPDFReal 0 2 p.2)))
      (volume.prod volume) := (hdom1.add hdom2).const_mul _
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (Real.sqrt (2 * Real.pi * 2))⁻¹ *
        ((p.1 - p.2) ^ 2 * Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2)))
      (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        (Real.sqrt (2 * Real.pi * 2))⁻¹ *
          ((p.1 - p.2) ^ 2 * Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2))) := by
      simp_rw [gaussianTarget_apply]
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi * 2))⁻¹ *
      ((p.1 - p.2) ^ 2 * Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2)) := by
    positivity
  rw [Real.norm_of_nonneg hnn,
    Real.sqrt_mul (gaussianTarget_pos 0 p.1).le,
    sqrt_gaussianTarget_zero_eq_mul_gaussianPDFReal p.1,
    sqrt_gaussianTarget_zero_eq_mul_gaussianPDFReal p.2]
  have hsq : (p.1 - p.2) ^ 2 ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
    nlinarith [sq_nonneg (p.1 + p.2)]
  have hg1 : 0 ≤ gaussianPDFReal 0 2 p.1 := gaussianPDFReal_nonneg 0 2 p.1
  have hg2 : 0 ≤ gaussianPDFReal 0 2 p.2 := gaussianPDFReal_nonneg 0 2 p.2
  have hfac : 0 ≤ (Real.sqrt (2 * Real.pi * 2))⁻¹ * (C ^ 2 * (gaussianPDFReal 0 2 p.1 *
      gaussianPDFReal 0 2 p.2)) := by positivity
  calc
    (Real.sqrt (2 * Real.pi * 2))⁻¹ *
        ((p.1 - p.2) ^ 2 * (C * gaussianPDFReal 0 2 p.1 * (C * gaussianPDFReal 0 2 p.2)))
      = (p.1 - p.2) ^ 2 *
          ((Real.sqrt (2 * Real.pi * 2))⁻¹ * (C ^ 2 * (gaussianPDFReal 0 2 p.1 *
            gaussianPDFReal 0 2 p.2))) := by ring
    _ ≤ (2 * (p.1 ^ 2 + p.2 ^ 2)) *
          ((Real.sqrt (2 * Real.pi * 2))⁻¹ * (C ^ 2 * (gaussianPDFReal 0 2 p.1 *
            gaussianPDFReal 0 2 p.2))) :=
        mul_le_mul_of_nonneg_right hsq hfac
    _ = ((Real.sqrt (2 * Real.pi * 2))⁻¹ * (2 * C ^ 2)) *
          ((p.1 ^ 2 * gaussianPDFReal 0 2 p.1) * gaussianPDFReal 0 2 p.2 +
            gaussianPDFReal 0 2 p.1 * (p.2 ^ 2 * gaussianPDFReal 0 2 p.2)) := by ring

private lemma min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  have hm : 0 ≤ min a b := le_min ha hb
  rw [← Real.sqrt_sq hm]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact mul_le_mul (min_le_left a b) (min_le_right a b) hm ha

/-- The unit-lag covariance $c \mapsto \mathrm{Cov}(X_t, X_{t+1})(c)$ of the Section 1 chain is
continuous on $\mathbb{R}$. -/
theorem continuous_mhUnitLagCov_introProposal :
    Continuous (fun c : ℝ ↦ mhUnitLagCov (gaussianTarget 0) (introProposal c)) := by
  let F : ℝ → ℝ × ℝ → ℝ := fun c p ↦
    (p.1 - p.2) ^ 2 *
      min (gaussianTarget 0 p.1 * introProposal c p.1 p.2)
        (gaussianTarget 0 p.2 * introProposal c p.2 p.1)
  have hcov : (fun c : ℝ ↦ mhUnitLagCov (gaussianTarget 0) (introProposal c)) =
      fun c : ℝ ↦ 1 - (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, F c p ∂(volume.prod volume) := by
    ext c
    have hπ := isTargetDensity_gaussianTarget 0
    have hq := isProposalDensity_introProposal c
    rw [mhUnitLagCov_eq hπ hq, targetVar_gaussianTarget]
    congr 2
    rw [← integral_prod _ (integrable_prod_sub_sq_mul_mhAccept hπ hq)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    rw [mul_assoc ((p.1 - p.2) ^ 2), mul_assoc ((p.1 - p.2) ^ 2),
      mul_mhAccept_eq_min hπ.nonneg hq.nonneg p.1 p.2]
  rw [hcov]
  have hcont_int : Continuous (fun c : ℝ ↦ ∫ p : ℝ × ℝ, F c p ∂(volume.prod volume)) := by
    refine continuous_of_dominated
      (bound := fun p : ℝ × ℝ ↦
        (Real.sqrt (2 * Real.pi * 2))⁻¹ *
          ((p.1 - p.2) ^ 2 * Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2)))
      ?_ ?_ integrable_intro_dominator ?_
    · intro c
      have hcont_p : Continuous (F c) := by
        dsimp only [F]
        simp_rw [gaussianTarget_apply, introProposal_eq_exp]
        fun_prop
      exact hcont_p.aestronglyMeasurable
    · intro c
      refine ae_of_all _ fun p ↦ ?_
      dsimp only [F]
      have hmin_nn : 0 ≤ min (gaussianTarget 0 p.1 * introProposal c p.1 p.2)
          (gaussianTarget 0 p.2 * introProposal c p.2 p.1) :=
        le_min (mul_nonneg (gaussianTarget_pos 0 p.1).le (introProposal_nonneg c p.1 p.2))
          (mul_nonneg (gaussianTarget_pos 0 p.2).le (introProposal_nonneg c p.2 p.1))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hmin_nn)]
      have hmin_le :
          min (gaussianTarget 0 p.1 * introProposal c p.1 p.2)
            (gaussianTarget 0 p.2 * introProposal c p.2 p.1) ≤
          (Real.sqrt (2 * Real.pi * 2))⁻¹ *
            Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2) := by
        have h1 := min_le_sqrt_mul
          (mul_nonneg (gaussianTarget_pos 0 p.1).le (introProposal_nonneg c p.1 p.2))
          (mul_nonneg (gaussianTarget_pos 0 p.2).le (introProposal_nonneg c p.2 p.1))
        have h2 :
            (gaussianTarget 0 p.1 * introProposal c p.1 p.2) *
              (gaussianTarget 0 p.2 * introProposal c p.2 p.1) ≤
            ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ 2 *
              (gaussianTarget 0 p.1 * gaussianTarget 0 p.2) := by
          have hq1 := introProposal_le c p.1 p.2
          have hq2 := introProposal_le c p.2 p.1
          have hprod : introProposal c p.1 p.2 * introProposal c p.2 p.1 ≤
              ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ 2 := by
            rw [sq]
            exact mul_le_mul hq1 hq2 (introProposal_nonneg c p.2 p.1) (by positivity)
          have hπ12 : 0 ≤ gaussianTarget 0 p.1 * gaussianTarget 0 p.2 :=
            mul_nonneg (gaussianTarget_pos 0 p.1).le (gaussianTarget_pos 0 p.2).le
          calc
            (gaussianTarget 0 p.1 * introProposal c p.1 p.2) *
                (gaussianTarget 0 p.2 * introProposal c p.2 p.1)
              = (introProposal c p.1 p.2 * introProposal c p.2 p.1) *
                  (gaussianTarget 0 p.1 * gaussianTarget 0 p.2) := by ring
            _ ≤ ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ 2 *
                  (gaussianTarget 0 p.1 * gaussianTarget 0 p.2) :=
                mul_le_mul_of_nonneg_right hprod hπ12
        refine h1.trans ((Real.sqrt_le_sqrt h2).trans ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc
        (p.1 - p.2) ^ 2 *
            min (gaussianTarget 0 p.1 * introProposal c p.1 p.2)
              (gaussianTarget 0 p.2 * introProposal c p.2 p.1)
          ≤ (p.1 - p.2) ^ 2 *
              ((Real.sqrt (2 * Real.pi * 2))⁻¹ *
                Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2)) :=
            mul_le_mul_of_nonneg_left hmin_le (sq_nonneg _)
        _ = (Real.sqrt (2 * Real.pi * 2))⁻¹ *
              ((p.1 - p.2) ^ 2 * Real.sqrt (gaussianTarget 0 p.1 * gaussianTarget 0 p.2)) := by
            ring
    · refine ae_of_all _ fun p ↦ ?_
      dsimp only [F]
      simp_rw [introProposal_eq_exp]
      fun_prop
  exact continuous_const.sub (continuous_const.mul hcont_int)

/-- **Refutation of the Section 1 universal negativity claim (`root.tex:71-78`)**:
For the target $\pi = \mathcal{N}(0, 1)$ and proposal $q_c(y \mid x) = \mathcal{N}(-cx, 2)$,
the unit-lag covariance $\mathrm{Cov}(X_t, X_{t+1})$ is *not* strictly negative for all
$c \in (0, 1)$: there exists $c \in (0, 1)$ with $0 < \mathrm{Cov}(X_t, X_{t+1})(c)$. -/
theorem not_intro_cov_neg_for_all_c :
    ∃ c ∈ Ioo (0 : ℝ) 1, 0 < mhUnitLagCov (gaussianTarget 0) (introProposal c) := by
  have hcont := continuous_mhUnitLagCov_introProposal.continuousAt (x := 0)
  have hpos := mhUnitLagCov_introProposal_zero_pos
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), 0 < mhUnitLagCov (gaussianTarget 0) (introProposal c) :=
    hcont.eventually (Ioi_mem_nhds hpos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨min (1 / 2) (δ / 2), ⟨lt_min (by norm_num) (half_pos hδ_pos), ?_⟩, ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · refine hδ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hδ_pos))]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)

end Papers.arxiv_2511_10967

end
