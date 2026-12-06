module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew J. Penn, Neil Scheidwasser, Mark P.
   Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt, "Generalised Bayesian
   distance-based phylogenetics for the genomics era", arXiv:2502.04067 (v1),
   https://arxiv.org/abs/2502.04067. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04067.MarkovBranching
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Linear Balanced Minimum Evolution (BME) Approximation to Entropic Likelihood

Formalization of Theorem `th:bme` (`eq:first_result`, `eq:bigfrac`, `eq:simpleint`,
`eq:denominator`, and percentage error) and the BME distance-objective linearization `eq:bmeapprox1`
from Penn, Scheidwasser, Khurana, Donnelly, Duchêne, and Bhatt (`arXiv:2502.04067v1`,
`main.tex:288-307`, `Appendix.tex:4-103`) under standard Lean axioms.

Key results:
- `bmeSubtreeLinearApprox` and `bmePairLinearApprox`: linear BME approximations around `k₁ / θ`
  (`Appendix.tex:14`, `main.tex:296`);
- `integral_Ioi_deriv2_branchEntropy_mul_exp`, `branchingSubtreeEntropicDist_sub_eq`, and
  `branchingPairEntropicDist_sub_eq`: exact double integration-by-parts remainder identity
  (`Appendix.tex:28-42`);
- `tendsto_setIntegral_Ioi_branchEntropy_div_rate_mul_log` and
  `tendsto_setIntegral_Ioi_theta_mul_branchEntropy_div_rate_div_theta_mul_log`: small-`K / θ`
  denominator asymptotic `∫₀^∞ θ S(s) e^{-θ s} ds ~ (K / θ) (-log(K / θ))` (`eq:simpleint`,
  `eq:denominator`, `Appendix.tex:48-74`);
- `abs_doubleIntegral_deriv2_branchEntropy_le`: uniform `O(c / θ)` numerator bound (`eq:bigfrac`,
  `Appendix.tex:76-95`);
- `th_bme_subtree`, `th_bme_pair`, `bmePairApprox_half_percentage_error`,
  `th_bme_tendsto_theta_atTop`, and `th_bme_tendsto_rate_nhdsGT_zero`: Theorem `th:bme` and
  `eq:bmeapprox1` (`Appendix.tex:4-25`, `main.tex:296`).
-/

public section

namespace Papers.arxiv_2502_04067

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval

/-! ### 1. Linear BME Approximation Definitions and Basic Positivity (`Appendix.tex:14`) -/

section LinearApproxDefs

variable {α : Type*} [Fintype α]

/-- Linear BME approximation to the expected subtree entropic distance
`branchingSubtreeEntropicDist M.branchEntropy (nnrealExpMeasure θ) (k₂ / θ)` around `k₁ / θ`
(`Appendix.tex:14`). -/
noncomputable def bmeSubtreeLinearApprox (M : ReversibleSubstitutionCTMC α) (θ k₁ k₂ : ℝ) : ℝ :=
  branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
      (k₁ / θ).toNNReal +
    ((k₂ - k₁) / θ) * ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)

/-- Definitional expansion of `bmeSubtreeLinearApprox`. -/
theorem bmeSubtreeLinearApprox_def (M : ReversibleSubstitutionCTMC α) (θ k₁ k₂ : ℝ) :
    bmeSubtreeLinearApprox M θ k₁ k₂ =
      branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
          (k₁ / θ).toNNReal +
        ((k₂ - k₁) / θ) *
          ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  rfl

/-- Applied evaluation of `bmeSubtreeLinearApprox`. -/
@[simp] theorem bmeSubtreeLinearApprox_apply (M : ReversibleSubstitutionCTMC α) (θ k₁ k₂ : ℝ) :
    bmeSubtreeLinearApprox M θ k₁ k₂ =
      branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
          (k₁ / θ).toNNReal +
        ((k₂ - k₁) / θ) *
          ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  rfl

/-- Linear BME approximation `f(k₂)` to the expected pairwise entropic distance
`branchingPairEntropicDist M.branchEntropy (nnrealExpMeasure θ) (k₂ / θ)` around `k₁ / θ`
(`Appendix.tex:14`, `main.tex:296`). -/
noncomputable def bmePairLinearApprox (M : ReversibleSubstitutionCTMC α) (θ k₁ k₂ : ℝ) : ℝ :=
  branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
      (k₁ / θ).toNNReal +
    ((k₂ - k₁) / θ) * ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)

/-- Definitional expansion of `bmePairLinearApprox`. -/
theorem bmePairLinearApprox_def (M : ReversibleSubstitutionCTMC α) (θ k₁ k₂ : ℝ) :
    bmePairLinearApprox M θ k₁ k₂ =
      branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
          (k₁ / θ).toNNReal +
        ((k₂ - k₁) / θ) *
          ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  rfl

/-- Applied evaluation of `bmePairLinearApprox`. -/
@[simp] theorem bmePairLinearApprox_apply (M : ReversibleSubstitutionCTMC α) (θ k₁ k₂ : ℝ) :
    bmePairLinearApprox M θ k₁ k₂ =
      branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
          (k₁ / θ).toNNReal +
        ((k₂ - k₁) / θ) *
          ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  rfl

/-- Pairwise linear BME approximation equals twice the subtree linear BME approximation at half
arguments for `0 ≤ k₁` and `0 < θ`. -/
theorem bmePairLinearApprox_eq_two_mul_subtree (M : ReversibleSubstitutionCTMC α) {θ k₁ : ℝ}
    (hθ : 0 < θ) (hk₁ : 0 ≤ k₁) (k₂ : ℝ) :
    bmePairLinearApprox M θ k₁ k₂ = 2 * bmeSubtreeLinearApprox M θ (k₁ / 2) (k₂ / 2) := by
  have hhalf : (k₁ / θ).toNNReal / 2 = ((k₁ / 2) / θ).toNNReal := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ (div_nonneg hk₁ hθ.le),
      Real.coe_toNNReal _ (div_nonneg (div_nonneg hk₁ zero_le_two) hθ.le)]
    ring
  simp only [bmePairLinearApprox_apply, bmeSubtreeLinearApprox_apply,
    branchingPairEntropicDist_apply, hhalf]
  ring

/-- Integrability of `s ↦ M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)` on `(0, ∞)` for `θ > 0`. -/
theorem integrableOn_Ioi_branchEntropy_mul_exp (M : ReversibleSubstitutionCTMC α) {θ : ℝ}
    (hθ : 0 < θ) :
    IntegrableOn (fun s ↦ M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun s ↦ Real.log (Fintype.card α) * θ ^ 2 * Real.exp (-θ * s))
      (Set.Ioi 0) :=
    ((integrableOn_exp_neg_mul (a := 0) (p := θ) (by linarith : 0 < 0 + θ)).const_mul
      (Real.log (Fintype.card α) * θ ^ 2)).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun _ _ ↦ by simp))
  refine hdom.mono' (((continuous_branchEntropy M).mul continuous_const).mul
    ((continuous_const.mul continuous_id).rexp)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs ↦ ?_))
  have hs0 : 0 ≤ s := hs.out.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (M.branchEntropy_nonneg hs0),
    abs_of_nonneg (sq_nonneg θ), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (M.branchEntropy_le_log_card hs0) (sq_nonneg θ))
    (Real.exp_pos _).le

/-- Strict positivity of `∫ s in Set.Ioi 0, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)` under
`HasPositiveRates` on a nontrivial alphabet. -/
theorem setIntegral_Ioi_branchEntropy_mul_exp_pos [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ : ℝ} (hθ : 0 < θ) :
    0 < ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  have hint := integrableOn_Ioi_branchEntropy_mul_exp M hθ
  have hnonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) :=
    fun s hs ↦ mul_nonneg (mul_nonneg (M.branchEntropy_nonneg hs.out.le) (sq_nonneg θ))
      (Real.exp_pos _).le
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ hs ↦ lt_trans zero_lt_one hs.1
  have hle : (∫ s in (1 : ℝ)..2, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) ≤
      ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hnonneg))
      (Eventually.of_forall hsub)
  have hpos12 : 0 < ∫ s in (1 : ℝ)..2, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
    refine intervalIntegral.integral_pos (by norm_num)
      (((continuous_branchEntropy M).mul continuous_const).mul
        ((continuous_const.mul continuous_id).rexp)).continuousOn
      (fun s hs ↦ mul_nonneg (mul_nonneg (M.branchEntropy_nonneg (by linarith [hs.1]))
        (sq_nonneg θ)) (Real.exp_pos _).le)
      ⟨1, ⟨le_rfl, by norm_num⟩, mul_pos (mul_pos (hM.branchEntropy_pos zero_lt_one)
        (sq_pos_of_pos hθ)) (Real.exp_pos _)⟩
  exact lt_of_lt_of_le hpos12 hle

/-- Strict positivity of `branchingSubtreeEntropicDist` under exponential branch lengths for
`τ > 0`. -/
theorem branchingSubtreeEntropicDist_exp_pos [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {θ : ℝ} (hθ : 0 < θ) {τ : ℝ} (hτ : 0 < τ) :
    0 < branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
      τ.toNNReal := by
  have hcont := continuous_branchEntropy M
  rw [branchingSubtreeEntropicDist_exp_of_continuous hcont hθ hτ.le]
  have h1 : 0 < Real.exp (-θ * τ) * M.branchEntropy τ :=
    mul_pos (Real.exp_pos _) (hM.branchEntropy_pos hτ)
  have h2 : 0 ≤ 2 * ∫ t in (0 : ℝ)..τ, M.branchEntropy t * θ * Real.exp (-θ * t) := by
    refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hτ.le fun t ht ↦ ?_)
    exact mul_nonneg (mul_nonneg (M.branchEntropy_nonneg ht.1) hθ.le) (Real.exp_pos _).le
  have h3 : 0 ≤ ∫ t in (0 : ℝ)..τ,
      θ * ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ * Real.exp (-θ * s) := by
    refine intervalIntegral.integral_nonneg hτ.le fun t ht ↦ ?_
    refine mul_nonneg hθ.le (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_)
    exact mul_nonneg (mul_nonneg (M.branchEntropy_nonneg hs.1) hθ.le) (Real.exp_pos _).le
  linarith

end LinearApproxDefs

/-! ### 2. Exact Integration-by-Parts Remainder Identity (`Appendix.tex:28-42`) -/

section RemainderIdentity

variable {α : Type*} [Fintype α]

private lemma continuousOn_branchEntropyDeriv1 {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) : ContinuousOn (branchEntropyDeriv1 M) (Set.Ioi 0) := by
  rw [branchEntropyDeriv1_def]
  refine (continuousOn_finsetSum Finset.univ fun a _ ↦
    continuousOn_finsetSum Finset.univ fun b _ ↦ ?_).neg
  have hd1 : Continuous (fun s ↦ deriv (fun u ↦ M.transitionProb u a b) s) := by
    rw [show (fun s ↦ deriv (fun u ↦ M.transitionProb u a b) s) =
        fun s ↦ ∑ c, M.Q a c * M.transitionProb s c b from
      funext fun s ↦ deriv_transitionProb_eq M s a b]
    exact continuous_finsetSum Finset.univ fun c _ ↦
      continuous_const.mul (M.continuous_transitionProb c b)
  exact (continuousOn_const.mul hd1.continuousOn).mul
    (Real.continuousOn_log.comp (M.continuous_transitionProb a b).continuousOn
      fun _ ht ↦ (hM.transitionProb_pos ht a b).ne')

private lemma continuousOn_branchEntropyDeriv2 {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) : ContinuousOn (branchEntropyDeriv2 M) (Set.Ioi 0) := by
  rw [branchEntropyDeriv2_def]
  refine (continuousOn_finsetSum Finset.univ fun a _ ↦
    continuousOn_finsetSum Finset.univ fun b _ ↦ ?_).neg
  have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), M.transitionProb s a b ≠ 0 :=
    fun _ hs ↦ (hM.transitionProb_pos hs a b).ne'
  have hd1 : ∀ x y : α, Continuous (fun s ↦ deriv (fun u ↦ M.transitionProb u x y) s) := by
    intro x y
    rw [show (fun s ↦ deriv (fun u ↦ M.transitionProb u x y) s) =
        fun s ↦ ∑ c, M.Q x c * M.transitionProb s c y from
      funext fun s ↦ deriv_transitionProb_eq M s x y]
    exact continuous_finsetSum Finset.univ fun c _ ↦
      continuous_const.mul (M.continuous_transitionProb c y)
  have hd2 : Continuous (fun s ↦ deriv (deriv (fun u ↦ M.transitionProb u a b)) s) := by
    rw [show (fun s ↦ deriv (deriv (fun u ↦ M.transitionProb u a b)) s) =
        fun s ↦ ∑ c, M.Q a c * deriv (fun u ↦ M.transitionProb u c b) s from
      funext fun s ↦ deriv2_transitionProb_eq M s a b]
    exact continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul (hd1 c b)
  exact continuousOn_const.mul ((hd2.continuousOn.mul
    (Real.continuousOn_log.comp (M.continuous_transitionProb a b).continuousOn hpos)).add
    (((hd1 a b).pow 2).continuousOn.div (M.continuous_transitionProb a b).continuousOn hpos))

/-- Integrability of `s ↦ deriv (deriv M.branchEntropy) s * Real.exp (-θ * s)` on `(t, ∞)` for
`t > 0` and `θ > 0`. -/
theorem integrableOn_Ioi_deriv2_branchEntropy_mul_exp
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ t : ℝ} (hθ : 0 < θ)
    (ht : 0 < t) :
    IntegrableOn (fun s ↦ deriv (deriv M.branchEntropy) s * Real.exp (-θ * s)) (Set.Ioi t) := by
  obtain ⟨B₀, hB₀⟩ := abs_deriv2_branchEntropy_le_of_ge hM ht
  have hdom : IntegrableOn (fun s ↦ B₀ * Real.exp (-θ * s)) (Set.Ioi t) :=
    (((integrableOn_exp_neg_mul (a := 0) (p := θ) (by linarith : 0 < 0 + θ)).mono_set
      (Set.Ioi_subset_Ioi ht.le)).const_mul B₀).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun _ _ ↦ by simp))
  have hcont : ContinuousOn (fun s ↦ branchEntropyDeriv2 M s * Real.exp (-θ * s)) (Set.Ioi t) :=
    ((continuousOn_branchEntropyDeriv2 hM).mono (Set.Ioi_subset_Ioi ht.le)).mul
      ((continuous_const.mul continuous_id).rexp.continuousOn)
  have hmeas : AEStronglyMeasurable
      (fun s ↦ deriv (deriv M.branchEntropy) s * Real.exp (-θ * s)) (volume.restrict (Set.Ioi t)) :=
    (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs ↦ by
        simp [deriv2_branchEntropy_eq_of_pos hM (lt_trans ht hs)]))
  refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hB₀ s hs.out.le) (Real.exp_pos _).le

private lemma intervalIntegral_deriv2_branchEntropy_mul_exp
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ t T : ℝ} (ht : 0 < t)
    (hT : t ≤ T) :
    ∫ s in t..T, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s) =
      Real.exp (-θ * T) * deriv M.branchEntropy T +
        θ * Real.exp (-θ * T) * M.branchEntropy T -
        Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
        ∫ s in t..T, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  have hd1_cont : ContinuousOn (deriv M.branchEntropy) (Set.uIcc t T) := by
    rw [Set.uIcc_of_le hT]
    exact ((continuousOn_branchEntropyDeriv1 hM).mono
      (fun (s : ℝ) (hs : s ∈ Set.Icc t T) ↦ lt_of_lt_of_le ht hs.1)).congr
      fun s hs ↦ deriv_branchEntropy_eq_of_pos hM (lt_of_lt_of_le ht hs.1)
  have hd2_int : IntervalIntegrable (deriv (deriv M.branchEntropy)) volume t T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    obtain ⟨B₀, hB₀⟩ := abs_deriv2_branchEntropy_le_of_ge hM ht
    have hcont2 : ContinuousOn (branchEntropyDeriv2 M) (Set.Ioc t T) :=
      (continuousOn_branchEntropyDeriv2 hM).mono fun _ hs ↦ lt_trans ht hs.1
    have hmeas2 : AEStronglyMeasurable (deriv (deriv M.branchEntropy))
        (volume.restrict (Set.Ioc t T)) :=
      (hcont2.aestronglyMeasurable measurableSet_Ioc).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ by
          simp [deriv2_branchEntropy_eq_of_pos hM (lt_trans ht hs.1)]))
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B₀)).mono' hmeas2
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ ?_))
    rw [Real.norm_eq_abs]; exact hB₀ s hs.1.le
  have hexp_deriv : ∀ s ∈ Set.Ioo (min t T) (max t T),
      HasDerivAt (fun x ↦ Real.exp (-θ * x)) (-θ * Real.exp (-θ * s)) s := fun s _ ↦ by
    have hd := ((hasDerivAt_id s).const_mul (-θ)).exp
    refine hd.congr_deriv ?_; simp; ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := t) (b := T) (u := fun s ↦ Real.exp (-θ * s)) (u' := fun s ↦ -θ * Real.exp (-θ * s))
    (v := deriv M.branchEntropy) (v' := deriv (deriv M.branchEntropy))
    ((continuous_const.mul continuous_id).rexp.continuousOn) hd1_cont hexp_deriv
    (fun s hs ↦ by
      rw [min_eq_left hT] at hs
      exact (hasDerivAt_deriv_branchEntropy hM (lt_trans ht hs.1)).differentiableAt.hasDerivAt)
    (((continuous_const.mul ((continuous_const.mul continuous_id).rexp))).intervalIntegrable t T)
    hd2_int
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := t) (b := T) (u := fun s ↦ Real.exp (-θ * s)) (u' := fun s ↦ -θ * Real.exp (-θ * s))
    (v := M.branchEntropy) (v' := deriv M.branchEntropy)
    ((continuous_const.mul continuous_id).rexp.continuousOn)
    (continuous_branchEntropy M).continuousOn hexp_deriv
    (fun s hs ↦ by
      rw [min_eq_left hT] at hs
      exact (hasDerivAt_branchEntropy hM (lt_trans ht hs.1)).differentiableAt.hasDerivAt)
    (((continuous_const.mul ((continuous_const.mul continuous_id).rexp))).intervalIntegrable t T)
    ((hd1_cont.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable_of_Icc hT)
  have h1 : (∫ s in t..T, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s)) =
      ∫ s in t..T, Real.exp (-θ * s) * deriv (deriv M.branchEntropy) s :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have h2 : (∫ s in t..T, (-θ * Real.exp (-θ * s)) * deriv M.branchEntropy s) =
      (-θ) * ∫ s in t..T, Real.exp (-θ * s) * deriv M.branchEntropy s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h3 : (∫ s in t..T, (-θ * Real.exp (-θ * s)) * M.branchEntropy s) =
      (-θ)⁻¹ * ∫ s in t..T, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
    by_cases hθ0 : θ = 0
    · subst hθ0; simp
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      field_simp [hθ0]
  rw [h1, hibp1, h2, hibp2, h3]
  by_cases hθ0 : θ = 0
  · subst hθ0; simp
  · field_simp [hθ0]; ring

/-- **Double integration-by-parts identity (`Appendix.tex:34-37`)**: for `t > 0` and `θ > 0`,
`∫_{s > t} S''(s) e^{-θ s} ds = -e^{-θ t}(S'(t) + θ S(t)) + ∫_{s > t} S(s) θ^2 e^{-θ s} ds`. -/
theorem integral_Ioi_deriv2_branchEntropy_mul_exp
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ t : ℝ} (hθ : 0 < θ)
    (ht : 0 < t) :
    ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s) =
      -Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
        ∫ s in Set.Ioi t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  have hint1 := integrableOn_Ioi_deriv2_branchEntropy_mul_exp hM hθ ht
  have hint2 := (integrableOn_Ioi_branchEntropy_mul_exp M hθ).mono_set (Set.Ioi_subset_Ioi ht.le)
  have hlim_lhs := intervalIntegral_tendsto_integral_Ioi t hint1 tendsto_id
  have hexp_lim : Tendsto (fun T : ℝ ↦ Real.exp (-θ * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ) tendsto_id)
  have hterm1 : Tendsto (fun T : ℝ ↦ Real.exp (-θ * T) * deriv M.branchEntropy T) atTop (𝓝 0) := by
    simpa using hexp_lim.mul (tendsto_deriv_branchEntropy_atTop hM)
  have hterm2 : Tendsto (fun T : ℝ ↦ θ * Real.exp (-θ * T) * M.branchEntropy T) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := θ)).mul hexp_lim).mul (tendsto_branchEntropy_atTop hM)
  have hlim_rhs : Tendsto (fun T : ℝ ↦
      Real.exp (-θ * T) * deriv M.branchEntropy T +
        θ * Real.exp (-θ * T) * M.branchEntropy T -
        Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
        ∫ s in t..T, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) atTop
      (𝓝 (-Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
        ∫ s in Set.Ioi t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s))) := by
    simpa using ((hterm1.add hterm2).sub tendsto_const_nhds).add
      (intervalIntegral_tendsto_integral_Ioi t hint2 tendsto_id)
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with T hT
  exact (intervalIntegral_deriv2_branchEntropy_mul_exp hM ht hT).symm

/-- **Exact subtree entropic-distance increment (`Appendix.tex:36`)**: for `0 < k₁ ≤ k₂` and
`0 < θ`, the difference `E[h(k₂/θ)] - E[h(k₁/θ)]` decomposes into the linear BME slope minus the
double integral of `S''(s) e^{-θ s}`. -/
theorem branchingSubtreeEntropicDist_sub_eq
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ k₁ k₂ : ℝ}
    (hθ : 0 < θ) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₂ / θ).toNNReal -
      branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₁ / θ).toNNReal =
      ((k₂ - k₁) / θ) *
          (∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) -
        ∫ t in (k₁ / θ)..(k₂ / θ),
          ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s) := by
  have hτ₁ : 0 < k₁ / θ := div_pos hk₁ hθ
  have hτ₁₂ : k₁ / θ ≤ k₂ / θ := div_le_div_of_nonneg_right hk hθ.le
  have hτ₂ : 0 ≤ k₂ / θ := le_trans hτ₁.le hτ₁₂
  let f : ℝ → ℝ := fun s ↦ M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) + ∫ s in (0 : ℝ)..t, f s
  have hg_int2 : IntervalIntegrable g volume 0 (k₂ / θ) := by
    have h1 : IntervalIntegrable (fun t ↦ Real.exp (-θ * t) * deriv M.branchEntropy t)
        volume 0 (k₂ / θ) :=
      (intervalIntegrable_deriv_branchEntropy hM hτ₂).continuousOn_mul
        ((continuous_const.mul continuous_id).rexp.continuousOn)
    have h2 : IntervalIntegrable (fun t ↦ Real.exp (-θ * t) * (θ * M.branchEntropy t))
        volume 0 (k₂ / θ) :=
      (((continuous_const.mul continuous_id).rexp).mul
        (continuous_const.mul (continuous_branchEntropy M))).intervalIntegrable 0 (k₂ / θ)
    have h3 : IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, f s) volume 0 (k₂ / θ) :=
      (continuous_iff_continuousAt.mpr fun t ↦
        ((((continuous_branchEntropy M).mul continuous_const).mul
          ((continuous_const.mul continuous_id).rexp)).integral_hasStrictDerivAt
          0 t).hasDerivAt.continuousAt).intervalIntegrable 0 (k₂ / θ)
    have heq : g = fun t ↦ (Real.exp (-θ * t) * deriv M.branchEntropy t +
        Real.exp (-θ * t) * (θ * M.branchEntropy t)) + ∫ s in (0 : ℝ)..t, f s :=
      funext fun t ↦ by dsimp only [g]; ring
    rw [heq]; exact (h1.add h2).add h3
  have hsub : branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₂ / θ).toNNReal -
      branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₁ / θ).toNNReal = ∫ t in (k₁ / θ)..(k₂ / θ), g t := by
    have hset1 : Set.uIcc (0 : ℝ) (k₁ / θ) ⊆ Set.uIcc (0 : ℝ) (k₂ / θ) := by
      rw [Set.uIcc_of_le hτ₁.le, Set.uIcc_of_le hτ₂]
      exact Set.Icc_subset_Icc_right hτ₁₂
    have hset2 : Set.uIcc (k₁ / θ) (k₂ / θ) ⊆ Set.uIcc (0 : ℝ) (k₂ / θ) := by
      rw [Set.uIcc_of_le hτ₁₂, Set.uIcc_of_le hτ₂]
      exact Set.Icc_subset_Icc_left hτ₁.le
    rw [branchingSubtreeEntropicDist_exp_branchEntropy hM hθ hτ₂,
      branchingSubtreeEntropicDist_exp_branchEntropy hM hθ hτ₁.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_int2.mono_set hset1) (hg_int2.mono_set hset2)]
    dsimp only [g, f]; ring
  let I₀ : ℝ := ∫ s in Set.Ioi (0 : ℝ), f s
  let R : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s)
  have hint_f : IntegrableOn f (Set.Ioi 0) := integrableOn_Ioi_branchEntropy_mul_exp M hθ
  have hg_eq : ∀ t ∈ Set.uIcc (k₁ / θ) (k₂ / θ), g t = I₀ - R t := by
    intro t ht
    rw [Set.uIcc_of_le hτ₁₂] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hτ₁ ht.1
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t :=
      (Set.Ioc_union_Ioi_eq_Ioi ht_pos.le).symm
    have hsplit : I₀ = (∫ s in (0 : ℝ)..t, f s) + ∫ s in Set.Ioi t, f s := by
      dsimp only [I₀]
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_f.mono_set Set.Ioc_subset_Ioi_self) (hint_f.mono_set (Set.Ioi_subset_Ioi ht_pos.le)),
        intervalIntegral.integral_of_le ht_pos.le]
    have hibp := integral_Ioi_deriv2_branchEntropy_mul_exp hM hθ ht_pos
    dsimp only [f] at hsplit
    dsimp only [g, R, f]
    linarith
  have hg_int12 : IntervalIntegrable g volume (k₁ / θ) (k₂ / θ) := by
    have hset2 : Set.uIcc (k₁ / θ) (k₂ / θ) ⊆ Set.uIcc (0 : ℝ) (k₂ / θ) := by
      rw [Set.uIcc_of_le hτ₁₂, Set.uIcc_of_le hτ₂]
      exact Set.Icc_subset_Icc_left hτ₁.le
    exact hg_int2.mono_set hset2
  have hR_int : IntervalIntegrable R volume (k₁ / θ) (k₂ / θ) := by
    have hdiff : IntervalIntegrable (fun t ↦ I₀ - g t) volume (k₁ / θ) (k₂ / θ) :=
      (intervalIntegrable_const (c := I₀)).sub hg_int12
    refine hdiff.congr fun t ht ↦ ?_
    rw [hg_eq t (Set.uIoc_subset_uIcc ht)]; ring
  rw [hsub, intervalIntegral.integral_congr hg_eq,
    intervalIntegral.integral_sub intervalIntegrable_const hR_int,
    intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  dsimp only [I₀, f]; ring

/-- Interval integrability of
`t ↦ ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s)` on
`(k₁ / θ)..(k₂ / θ)` for `0 < k₁ ≤ k₂` and `0 < θ`. -/
theorem intervalIntegrable_setIntegral_Ioi_deriv2
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ k₁ k₂ : ℝ}
    (hθ : 0 < θ) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    IntervalIntegrable
      (fun t ↦ ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s))
      volume (k₁ / θ) (k₂ / θ) := by
  have hτ₁ : 0 < k₁ / θ := div_pos hk₁ hθ
  have hτ₁₂ : k₁ / θ ≤ k₂ / θ := div_le_div_of_nonneg_right hk hθ.le
  have hτ₂ : 0 ≤ k₂ / θ := le_trans hτ₁.le hτ₁₂
  let f : ℝ → ℝ := fun s ↦ M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) + ∫ s in (0 : ℝ)..t, f s
  let I₀ : ℝ := ∫ s in Set.Ioi (0 : ℝ), f s
  have hg_int2 : IntervalIntegrable g volume 0 (k₂ / θ) := by
    have h1 : IntervalIntegrable (fun t ↦ Real.exp (-θ * t) * deriv M.branchEntropy t)
        volume 0 (k₂ / θ) :=
      (intervalIntegrable_deriv_branchEntropy hM hτ₂).continuousOn_mul
        ((continuous_const.mul continuous_id).rexp.continuousOn)
    have h2 : IntervalIntegrable (fun t ↦ Real.exp (-θ * t) * (θ * M.branchEntropy t))
        volume 0 (k₂ / θ) :=
      (((continuous_const.mul continuous_id).rexp).mul
        (continuous_const.mul (continuous_branchEntropy M))).intervalIntegrable 0 (k₂ / θ)
    have h3 : IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, f s) volume 0 (k₂ / θ) :=
      (continuous_iff_continuousAt.mpr fun t ↦
        ((((continuous_branchEntropy M).mul continuous_const).mul
          ((continuous_const.mul continuous_id).rexp)).integral_hasStrictDerivAt
          0 t).hasDerivAt.continuousAt).intervalIntegrable 0 (k₂ / θ)
    have heq : g = fun t ↦ (Real.exp (-θ * t) * deriv M.branchEntropy t +
        Real.exp (-θ * t) * (θ * M.branchEntropy t)) + ∫ s in (0 : ℝ)..t, f s :=
      funext fun t ↦ by dsimp only [g]; ring
    rw [heq]; exact (h1.add h2).add h3
  have hg_int12 : IntervalIntegrable g volume (k₁ / θ) (k₂ / θ) := by
    have hset2 : Set.uIcc (k₁ / θ) (k₂ / θ) ⊆ Set.uIcc (0 : ℝ) (k₂ / θ) := by
      rw [Set.uIcc_of_le hτ₁₂, Set.uIcc_of_le hτ₂]
      exact Set.Icc_subset_Icc_left hτ₁.le
    exact hg_int2.mono_set hset2
  refine ((intervalIntegrable_const (c := I₀)).sub hg_int12).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hτ₁₂] at ht
  have ht_pos : 0 < t := lt_trans hτ₁ ht.1
  have hsplit : I₀ = (∫ s in (0 : ℝ)..t, f s) + ∫ s in Set.Ioi t, f s := by
    dsimp only [I₀]
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht_pos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_Ioi_branchEntropy_mul_exp M hθ).mono_set Set.Ioc_subset_Ioi_self)
        ((integrableOn_Ioi_branchEntropy_mul_exp M hθ).mono_set (Set.Ioi_subset_Ioi ht_pos.le)),
      intervalIntegral.integral_of_le ht_pos.le]
  have hibp := integral_Ioi_deriv2_branchEntropy_mul_exp hM hθ ht_pos
  dsimp only [f] at hsplit
  dsimp only [g, f]; linarith

/-- Remainder representation for `bmeSubtreeLinearApprox` (`Appendix.tex:37`). -/
theorem branchingSubtreeEntropicDist_sub_bmeSubtreeLinearApprox_eq
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ k₁ k₂ : ℝ}
    (hθ : 0 < θ) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₂ / θ).toNNReal -
      bmeSubtreeLinearApprox M θ k₁ k₂ =
      -∫ t in (k₁ / θ)..(k₂ / θ),
        ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s) := by
  rw [bmeSubtreeLinearApprox_apply]
  linarith [branchingSubtreeEntropicDist_sub_eq hM hθ hk₁ hk]

/-- **Exact pairwise entropic-distance increment (`Appendix.tex:36`, `main.tex:296`)**: for
`0 < k₁ ≤ k₂` and `0 < θ`, obtained from `branchingSubtreeEntropicDist_sub_eq` at `k₁ / 2` and
`k₂ / 2`. -/
theorem branchingPairEntropicDist_sub_eq
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ k₁ k₂ : ℝ}
    (hθ : 0 < θ) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₂ / θ).toNNReal -
      branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₁ / θ).toNNReal =
      ((k₂ - k₁) / θ) *
          (∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) -
        2 * ∫ t in (k₁ / (2 * θ))..(k₂ / (2 * θ)),
          ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s) := by
  have hhalf1 : (k₁ / θ).toNNReal / 2 = ((k₁ / 2) / θ).toNNReal := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ (div_nonneg hk₁.le hθ.le),
      Real.coe_toNNReal _ (div_nonneg (div_nonneg hk₁.le zero_le_two) hθ.le)]
    ring
  have hhalf2 : (k₂ / θ).toNNReal / 2 = ((k₂ / 2) / θ).toNNReal := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (div_nonneg (le_trans hk₁.le hk) hθ.le),
      Real.coe_toNNReal _ (div_nonneg (div_nonneg (le_trans hk₁.le hk) zero_le_two) hθ.le)]
    ring
  rw [branchingPairEntropicDist_apply, branchingPairEntropicDist_apply, hhalf1, hhalf2,
    ← mul_sub, branchingSubtreeEntropicDist_sub_eq hM hθ (half_pos hk₁)
      (div_le_div_of_nonneg_right hk zero_le_two),
    show (k₁ / 2) / θ = k₁ / (2 * θ) by ring, show (k₂ / 2) / θ = k₂ / (2 * θ) by ring]
  ring

/-- Remainder representation for `bmePairLinearApprox` (`Appendix.tex:37`, `main.tex:296`). -/
theorem branchingPairEntropicDist_sub_bmePairLinearApprox_eq
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ k₁ k₂ : ℝ}
    (hθ : 0 < θ) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        (k₂ / θ).toNNReal -
      bmePairLinearApprox M θ k₁ k₂ =
      -2 * ∫ t in (k₁ / (2 * θ))..(k₂ / (2 * θ)),
        ∫ s in Set.Ioi t, deriv (deriv M.branchEntropy) s * Real.exp (-θ * s) := by
  rw [bmePairLinearApprox_apply]
  linarith [branchingPairEntropicDist_sub_eq hM hθ hk₁ hk]

end RemainderIdentity

/-! ### 3. Denominator Asymptotic (`eq:simpleint`, `eq:denominator`, `Appendix.tex:48-74`) -/

section DenominatorAsymptotic

variable {α : Type*} [Fintype α]

private noncomputable def normalizedExpBranchEntropy (M : ReversibleSubstitutionCTMC α)
    (u τ : ℝ) : ℝ :=
  (M.branchEntropy ((u / M.substitutionRate) * τ) / (u * (-Real.log u))) * Real.exp (-τ)

private lemma integrableOn_Ioi_mul_exp_neg :
    IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-τ)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * τ)) (Set.Ioi 0) :=
    ((integrableOn_exp_neg_mul (a := 0) (p := 1 / 2) (by norm_num)).const_mul 2).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun τ _ ↦ by simp))
  refine hdom.mono' (continuous_id.mul (continuous_neg.rexp)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun τ hτ ↦ ?_))
  have hτ0 : 0 ≤ τ := hτ.out.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ0, abs_of_pos (Real.exp_pos _)]
  have hexp : τ ≤ 2 * Real.exp ((1 / 2 : ℝ) * τ) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * τ)]
  calc τ * Real.exp (-τ)
      ≤ (2 * Real.exp ((1 / 2 : ℝ) * τ)) * Real.exp (-τ) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = 2 * (Real.exp ((1 / 2 : ℝ) * τ) * Real.exp (-τ)) := by ring
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * τ) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma setIntegral_Ioi_mul_exp_neg :
    ∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-τ) = 1 := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_Ioi_mul_exp_neg tendsto_id
  have hftc : ∀ T : ℝ, ∫ τ in (0 : ℝ)..T, τ * Real.exp (-τ) = 1 - (T + 1) * Real.exp (-T) := by
    intro T
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ -(x + 1) * Real.exp (-x)) (τ * Real.exp (-τ)) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) τ :=
        ((hasDerivAt_id τ).add_const 1).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_id τ).neg.exp
      refine (h1.mul h2).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul continuous_neg.rexp).intervalIntegrable 0 T)]
    simp; ring
  have htail : Tendsto (fun T : ℝ ↦ (T + 1) * Real.exp (-T)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun T : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * T))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
      have hexp : T + 1 ≤ 2 * Real.exp ((1 / 2 : ℝ) * T) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * T)]
      calc (T + 1) * Real.exp (-T)
          ≤ (2 * Real.exp ((1 / 2 : ℝ) * T)) * Real.exp (-T) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 2 * (Real.exp ((1 / 2 : ℝ) * T) * Real.exp (-T)) := by ring
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * T) := by rw [← Real.exp_add]; congr 2; ring
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id))
  have hrhs : Tendsto (fun T : ℝ ↦ 1 - (T + 1) * Real.exp (-T)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htail
  exact tendsto_nhds_unique hlim (hrhs.congr' (Eventually.of_forall fun T ↦ (hftc T).symm))

private lemma tendsto_normalizedExpBranchEntropy_nhdsGT_zero [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun u : ℝ ↦ normalizedExpBranchEntropy M u τ) (𝓝[>] 0) (𝓝 (τ * Real.exp (-τ))) := by
  have hK := hM.substitutionRate_pos
  have hscale : Tendsto (fun u : ℝ ↦ (u / M.substitutionRate) * τ) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ (u / M.substitutionRate) * τ) (𝓝[>] 0)
        (𝓝 ((0 / M.substitutionRate) * τ)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const _).mul_const _
    rw [zero_div, zero_mul] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (eventually_of_mem self_mem_nhdsWithin fun _ hu ↦ mul_pos (div_pos hu hK) hτ)
  obtain ⟨C, hC⟩ := ((branchEntropy_small_time hM).comp_tendsto hscale).bound
  have hlog_neg : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
  have hneg_log_top : Tendsto (fun u : ℝ ↦ -Real.log u) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp hlog_neg
  have hquot1 : Tendsto (fun u : ℝ ↦
      (M.branchEntropy ((u / M.substitutionRate) * τ) +
        u * τ * Real.log (u * τ)) / (u * (-Real.log u))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero'
        (f := fun u : ℝ ↦ ‖(M.branchEntropy ((u / M.substitutionRate) * τ) +
          u * τ * Real.log (u * τ)) / (u * (-Real.log u))‖)
        (g := fun u : ℝ ↦ (C * τ) / (-Real.log u))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
        hC] with u hu hu_half hbd
      have hlu : Real.log 2 ≤ -Real.log u := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hu).mpr (by linarith [hu_half.2]))
      have hneg_pos : 0 < -Real.log u := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlu
      have hKeq : M.substitutionRate * ((u / M.substitutionRate) * τ) = u * τ := by
        field_simp [hK.ne']
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hu hneg_pos)]
      have hbd' : |M.branchEntropy ((u / M.substitutionRate) * τ) + u * τ * Real.log (u * τ)| ≤
          C * (u * τ) := by
        simpa [Function.comp_apply, hKeq, Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hτ] using hbd
      calc |M.branchEntropy ((u / M.substitutionRate) * τ) + u * τ * Real.log (u * τ)| /
              (u * (-Real.log u))
          ≤ (C * (u * τ)) / (u * (-Real.log u)) :=
            div_le_div_of_nonneg_right hbd' (mul_pos hu hneg_pos).le
        _ = (C * τ) / (-Real.log u) := by field_simp [hu.ne', hneg_pos.ne']
    · simpa using (tendsto_const_nhds (x := C * τ)).div_atTop hneg_log_top
  have hquot2 : Tendsto (fun u : ℝ ↦ τ * Real.log τ / Real.log u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := τ * Real.log τ)).div_atBot hlog_neg
  have hmain : Tendsto (fun u : ℝ ↦ M.branchEntropy ((u / M.substitutionRate) * τ) /
      (u * (-Real.log u))) (𝓝[>] 0) (𝓝 τ) := by
    have hsum : Tendsto (fun u : ℝ ↦
        (M.branchEntropy ((u / M.substitutionRate) * τ) + u * τ * Real.log (u * τ)) /
          (u * (-Real.log u)) + τ * Real.log τ / Real.log u + τ) (𝓝[>] 0) (𝓝 (0 + 0 + τ)) :=
      (hquot1.add hquot2).add tendsto_const_nhds
    rw [zero_add, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu hu_half
    have hlu_ne : Real.log u ≠ 0 := (Real.log_neg hu (by linarith [hu_half.2])).ne
    rw [Real.log_mul hu.ne' hτ.ne']
    field_simp [hu.ne', hlu_ne]; ring
  simpa only [normalizedExpBranchEntropy] using hmain.mul_const (Real.exp (-τ))

private lemma exists_bound_normalizedExpBranchEntropy [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) :
    ∃ A₀ B₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) (min (1 / 2) M.substitutionRate), ∀ τ : ℝ, 0 < τ →
        ‖normalizedExpBranchEntropy M u τ‖ ≤ (A₀ * τ + B₀) * Real.exp (-τ) := by
  have hK := hM.substitutionRate_pos
  obtain ⟨C₀, hC₀⟩ := (branchEntropy_small_time hM).bound
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hC₀
  set C₁ := max C₀ 0
  set δ₀ := min δ (1 / M.substitutionRate)
  have hδ₀ : 0 < δ₀ := lt_min hδ (div_pos zero_lt_one hK)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_nn : 0 ≤ Real.log (Fintype.card α) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  set A₀ := 1 + C₁ / Real.log 2 + Real.log (Fintype.card α) / (M.substitutionRate * δ₀ * Real.log 2)
  set B₀ := 1 / Real.log 2
  refine ⟨A₀, B₀, by positivity, by positivity, fun u hu τ hτ ↦ ?_⟩
  have hu0 : 0 < u := hu.1
  have hu_half : u < 1 / 2 := lt_of_lt_of_le hu.2 (min_le_left _ _)
  have hlu : Real.log 2 ≤ -Real.log u := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hu0).mpr (by linarith))
  have hneg_pos : 0 < -Real.log u := lt_of_lt_of_le hlog2 hlu
  set t := (u / M.substitutionRate) * τ
  have ht0 : 0 < t := mul_pos (div_pos hu0 hK) hτ
  have hnorm_eq : ‖normalizedExpBranchEntropy M u τ‖ =
      (M.branchEntropy t / (u * (-Real.log u))) * Real.exp (-τ) := by
    dsimp only [normalizedExpBranchEntropy]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (M.branchEntropy_nonneg ht0.le)
      (mul_pos hu0 hneg_pos).le) (Real.exp_pos _).le)]
  rw [hnorm_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases lt_or_ge t δ₀ with ht_lt | ht_ge
  · have ht_mem : t ∈ Metric.ball 0 δ ∩ Set.Ioi 0 := by
      refine ⟨?_, ht0⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_of_lt_of_le ht_lt (min_le_left _ _)
    have hbd := hδ_sub ht_mem
    have hKt : M.substitutionRate * t = u * τ := by dsimp only [t]; field_simp [hK.ne']
    have hKt_lt1 : u * τ < 1 := by
      rw [← hKt]
      calc M.substitutionRate * t
          < M.substitutionRate * δ₀ := mul_lt_mul_of_pos_left ht_lt hK
        _ ≤ M.substitutionRate * (1 / M.substitutionRate) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
        _ = 1 := mul_one_div_cancel hK.ne'
    have hS_le : M.branchEntropy t ≤ u * τ * (-Real.log (u * τ)) + C₁ * (u * τ) := by
      have habs : |M.branchEntropy t + u * τ * Real.log (u * τ)| ≤ C₁ * (u * τ) := by
        have h1 : |M.branchEntropy t + M.substitutionRate * t * Real.log (M.substitutionRate * t)| ≤
            C₀ * (M.substitutionRate * t) := by
          simpa [Real.norm_eq_abs, abs_of_pos hK, abs_of_pos ht0] using hbd
        rw [hKt] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hu0 hτ).le)
      linarith [(abs_le.mp habs).2]
    have hlog_tau : u * τ * (-Real.log τ) ≤ u := by
      rcases le_or_gt τ 1 with hτ1 | hτ1
      · have hml : τ * |Real.log τ| ≤ 1 := by
          rw [abs_of_nonpos (Real.log_nonpos hτ.le hτ1), ← Real.log_inv]
          refine (mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (inv_pos.mpr hτ)) hτ.le).trans ?_
          rw [mul_sub, mul_inv_cancel₀ hτ.ne', mul_one]; linarith
        rw [abs_of_nonpos (Real.log_nonpos hτ.le hτ1)] at hml
        calc u * τ * (-Real.log τ) = u * (τ * (-Real.log τ)) := by ring
          _ ≤ u * 1 := mul_le_mul_of_nonneg_left hml hu0.le
          _ = u := mul_one u
      · have hneg : -Real.log τ ≤ 0 := neg_nonpos.mpr (Real.log_pos hτ1).le
        exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos hu0 hτ).le hneg).trans hu0.le
    have hS_le2 : M.branchEntropy t ≤ (u * (-Real.log u)) * (τ + B₀ + (C₁ / Real.log 2) * τ) := by
      have hlog_split : u * τ * (-Real.log (u * τ)) =
        u * τ * (-Real.log u) + u * τ * (-Real.log τ) := by
        rw [Real.log_mul hu0.ne' hτ.ne']; ring
      have hC_term : C₁ * (u * τ) ≤ (u * (-Real.log u)) * ((C₁ / Real.log 2) * τ) := by
        calc C₁ * (u * τ) = u * (C₁ * τ) := by ring
          _ ≤ u * ((-Real.log u / Real.log 2) * (C₁ * τ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hu0.le
              have hone : 1 ≤ -Real.log u / Real.log 2 := (one_le_div hlog2).mpr hlu
              nlinarith [mul_nonneg (le_max_right C₀ 0) hτ.le]
          _ = (u * (-Real.log u)) * ((C₁ / Real.log 2) * τ) := by ring
      have hB_term : u ≤ (u * (-Real.log u)) * B₀ := by
        dsimp only [B₀]
        calc u ≤ u * (-Real.log u / Real.log 2) := by
              have hone : 1 ≤ -Real.log u / Real.log 2 := (one_le_div hlog2).mpr hlu
              nlinarith
          _ = (u * (-Real.log u)) * (1 / Real.log 2) := by ring
      linarith
    calc M.branchEntropy t / (u * (-Real.log u))
        ≤ τ + B₀ + (C₁ / Real.log 2) * τ :=
          (div_le_iff₀ (mul_pos hu0 hneg_pos)).mpr (by linarith)
      _ ≤ A₀ * τ + B₀ := by
          dsimp only [A₀]
          have : 0 ≤ (Real.log (Fintype.card α) / (M.substitutionRate * δ₀ * Real.log 2)) * τ := by
            positivity
          linarith
  · have hS_card : M.branchEntropy t ≤ Real.log (Fintype.card α) :=
    M.branchEntropy_le_log_card ht0.le
    have hu_low : M.substitutionRate * δ₀ ≤ u * τ := by
      have h1 : M.substitutionRate * δ₀ ≤ M.substitutionRate * t :=
        mul_le_mul_of_nonneg_left ht_ge hK.le
      have hKt : M.substitutionRate * t = u * τ := by dsimp only [t]; field_simp [hK.ne']
      linarith
    have hden_low : M.substitutionRate * δ₀ * Real.log 2 ≤ u * (-Real.log u) * τ := by
      calc M.substitutionRate * δ₀ * Real.log 2
          ≤ (u * τ) * Real.log 2 := mul_le_mul_of_nonneg_right hu_low hlog2.le
        _ ≤ (u * τ) * (-Real.log u) := mul_le_mul_of_nonneg_left hlu (mul_pos hu0 hτ).le
        _ = u * (-Real.log u) * τ := by ring
    have hquot_le : M.branchEntropy t / (u * (-Real.log u)) ≤
        (Real.log (Fintype.card α) / (M.substitutionRate * δ₀ * Real.log 2)) * τ := by
      rw [div_le_iff₀ (mul_pos hu0 hneg_pos), div_mul_eq_mul_div, div_mul_eq_mul_div,
        le_div_iff₀ (mul_pos (mul_pos hK hδ₀) hlog2)]
      nlinarith [hS_card, hden_low, hcard_nn, M.branchEntropy_nonneg ht0.le,
        (mul_pos (mul_pos hK hδ₀) hlog2).le]
    calc M.branchEntropy t / (u * (-Real.log u))
        ≤ (Real.log (Fintype.card α) / (M.substitutionRate * δ₀ * Real.log 2)) * τ := hquot_le
      _ ≤ A₀ * τ + B₀ := by
          dsimp only [A₀, B₀]
          have : 0 ≤ (1 + C₁ / Real.log 2) * τ + 1 / Real.log 2 := by positivity
          linarith

private lemma tendsto_setIntegral_Ioi_normalizedExpBranchEntropy [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) :
    Tendsto (fun u : ℝ ↦ ∫ τ in Set.Ioi (0 : ℝ),
      normalizedExpBranchEntropy M u τ) (𝓝[>] 0) (𝓝 1) := by
  have hK := hM.substitutionRate_pos
  obtain ⟨A₀, B₀, hA₀, hB₀, hbound⟩ := exists_bound_normalizedExpBranchEntropy hM
  rw [← setIntegral_Ioi_mul_exp_neg]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℝ ↦ (A₀ * τ + B₀) * Real.exp (-τ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun u ↦ ?_
    exact (((continuous_branchEntropy M).comp (continuous_const.mul continuous_id)).div_const _
      |>.mul continuous_neg.rexp).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hK)] with u hu
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun τ hτ ↦ hbound u hu τ hτ)
  · have heq : (fun τ : ℝ ↦ (A₀ * τ + B₀) * Real.exp (-τ)) =
        fun τ : ℝ ↦ A₀ * (τ * Real.exp (-τ)) + B₀ * Real.exp (-τ) := funext fun τ ↦ by ring
    have hexp_int : IntegrableOn (fun τ : ℝ ↦ B₀ * Real.exp (-τ)) (Set.Ioi 0) :=
      ((integrableOn_exp_neg_mul (a := 0) (p := 1) (by norm_num)).const_mul B₀).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun τ _ ↦ by simp))
    rw [heq]
    exact (integrableOn_Ioi_mul_exp_neg.const_mul A₀).add hexp_int
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun τ hτ ↦ tendsto_normalizedExpBranchEntropy_nhdsGT_zero hM hτ)

/-- **Denominator asymptotic (`eq:simpleint`, `eq:denominator`, `Appendix.tex:48-74`)**:
along any filter `l` where `K_x / θ_x → 0⁺`,
`∫₀^∞ S_x(s) θ_x^2 e^{-θ_x s} ds / (K_x (-log(K_x / θ_x))) → 1`. -/
theorem tendsto_setIntegral_Ioi_branchEntropy_div_rate_mul_log [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι}
    {c θ : ι → ℝ} (hc : ∀ x, 0 < c x) (hθ : ∀ x, 0 < θ x)
    (hKθ : Tendsto (fun x ↦ (M.scale (c x) (hc x).le).substitutionRate / θ x) l (𝓝[>] 0)) :
    Tendsto (fun x ↦
        (∫ s in Set.Ioi (0 : ℝ),
          (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s)) /
        ((M.scale (c x) (hc x).le).substitutionRate *
          (-Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x)))) l (𝓝 1) := by
  have hK := hM.substitutionRate_pos
  have hcomp := (tendsto_setIntegral_Ioi_normalizedExpBranchEntropy hM).comp hKθ
  refine hcomp.congr' ?_
  filter_upwards [hKθ.eventually (Ioo_mem_nhdsGT zero_lt_one)] with x hu_lt1
  set u := (M.scale (c x) (hc x).le).substitutionRate / θ x
  have hu_pos : 0 < u := div_pos ((hM.scale (hc x)).substitutionRate_pos) (hθ x)
  have hneg_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu_pos hu_lt1.2)
  have hu_rate : u / M.substitutionRate = c x / θ x := by
    dsimp only [u]; rw [M.scale_substitutionRate]; field_simp [hK.ne']
  have hcov : (∫ τ in Set.Ioi (0 : ℝ),
        M.branchEntropy ((c x / θ x) * τ) * Real.exp (-τ)) =
      θ x * ∫ s in Set.Ioi (0 : ℝ),
        M.branchEntropy (c x * s) * Real.exp (-θ x * s) := by
    have hsc := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ M.branchEntropy (c x * s) * Real.exp (-θ x * s)) 0 (inv_pos.mpr (hθ x))
    rw [mul_zero, smul_eq_mul, inv_inv] at hsc
    have hcongr : (∫ τ in Set.Ioi (0 : ℝ), M.branchEntropy ((c x / θ x) * τ) * Real.exp (-τ)) =
        ∫ τ in Set.Ioi (0 : ℝ),
          M.branchEntropy (c x * ((θ x)⁻¹ * τ)) * Real.exp (-θ x * ((θ x)⁻¹ * τ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        rw [show c x * ((θ x)⁻¹ * τ) = (c x / θ x) * τ by field_simp [(hθ x).ne'],
          show -θ x * ((θ x)⁻¹ * τ) = -τ by field_simp [(hθ x).ne'] ]
    exact hcongr.trans hsc
  dsimp only [Function.comp_apply, normalizedExpBranchEntropy]
  have hpull1 : (∫ τ in Set.Ioi (0 : ℝ),
        (M.branchEntropy ((c x / θ x) * τ) / (u * (-Real.log u))) * Real.exp (-τ)) =
      (u * (-Real.log u))⁻¹ * ∫ τ in Set.Ioi (0 : ℝ),
        M.branchEntropy ((c x / θ x) * τ) * Real.exp (-τ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    ring
  have hpull2 : (∫ s in Set.Ioi (0 : ℝ),
        (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s)) =
      θ x ^ 2 * ∫ s in Set.Ioi (0 : ℝ),
        M.branchEntropy (c x * s) * Real.exp (-θ x * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [M.branchEntropy_scale]; ring
  rw [hu_rate, hpull1, hcov, hpull2]
  have hKx_ne : (M.scale (c x) (hc x).le).substitutionRate ≠ 0 :=
    (hM.scale (hc x)).substitutionRate_pos.ne'
  dsimp only [u]
  field_simp [(hθ x).ne', hKx_ne, hneg_pos.ne']

/-- Dimensionless `θ * S(s)` form of the denominator asymptotic (`eq:denominator`,
`Appendix.tex:72`): `∫₀^∞ θ_x S_x(s) e^{-θ_x s} ds / ((K_x / θ_x) (-log(K_x / θ_x))) → 1`. -/
theorem tendsto_setIntegral_Ioi_theta_mul_branchEntropy_div_rate_div_theta_mul_log [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι}
    {c θ : ι → ℝ} (hc : ∀ x, 0 < c x) (hθ : ∀ x, 0 < θ x)
    (hKθ : Tendsto (fun x ↦ (M.scale (c x) (hc x).le).substitutionRate / θ x) l (𝓝[>] 0)) :
    Tendsto (fun x ↦
        (∫ s in Set.Ioi (0 : ℝ),
          θ x * (M.scale (c x) (hc x).le).branchEntropy s * Real.exp (-θ x * s)) /
        (((M.scale (c x) (hc x).le).substitutionRate / θ x) *
          (-Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x)))) l (𝓝 1) := by
  refine (tendsto_setIntegral_Ioi_branchEntropy_div_rate_mul_log hM hc hθ hKθ).congr'
    (Eventually.of_forall fun x ↦ ?_)
  have hpull : (∫ s in Set.Ioi (0 : ℝ),
        (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s)) =
      θ x * ∫ s in Set.Ioi (0 : ℝ),
        θ x * (M.scale (c x) (hc x).le).branchEntropy s * Real.exp (-θ x * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_; ring
  rw [hpull]
  have hKx_ne : (M.scale (c x) (hc x).le).substitutionRate ≠ 0 :=
    (hM.scale (hc x)).substitutionRate_pos.ne'
  field_simp [(hθ x).ne', hKx_ne]

end DenominatorAsymptotic

/-! ### 4. Numerator Bound (`eq:bigfrac`, `Appendix.tex:76-95`) -/

section NumeratorBound

variable {α : Type*} [Fintype α]

/-- Uniform small-scaling bound `u^2 |S''(u τ)| ≤ u M_*` for `0 < u ≤ 1` and `τ ≥ k₁ > 0`
(`Appendix.tex:80-91`). -/
theorem exists_mul_sq_abs_deriv2_branchEntropy_le [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {k₁ : ℝ} (hk₁ : 0 < k₁) :
    ∃ M_star : ℝ, 0 < M_star ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ τ : ℝ, k₁ ≤ τ →
      u ^ 2 * |deriv (deriv M.branchEntropy) (u * τ)| ≤ u * M_star := by
  obtain ⟨A, B, hAB⟩ := abs_deriv2_branchEntropy_add_div_le hM zero_lt_one
  obtain ⟨B₀, hB₀⟩ := abs_deriv2_branchEntropy_le_of_ge hM zero_lt_one
  set A₁ := max A 0
  set B₁ := max B 0
  set B₂ := max B₀ 0
  set M_star := max (M.substitutionRate / k₁ + A₁ / k₁ + B₁) B₂ + 1
  refine ⟨M_star, by positivity, fun u hu τ hτ ↦ ?_⟩
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hu_sq : u ^ 2 ≤ u := by nlinarith
  have hτ0 : 0 < τ := lt_of_lt_of_le hk₁ hτ
  rcases le_or_gt (u * τ) 1 with hut1 | hut1
  · have hmem : u * τ ∈ Set.Ioc 0 1 := ⟨mul_pos hu0 hτ0, hut1⟩
    have h1 := hAB (u * τ) hmem
    have h2 : |deriv (deriv M.branchEntropy) (u * τ)| ≤
        M.substitutionRate / (u * τ) + A₁ * |Real.log (u * τ)| + B₁ := by
      have htri := abs_sub_abs_le_abs_sub (deriv (deriv M.branchEntropy) (u * τ))
        (-(M.substitutionRate / (u * τ)))
      rw [sub_neg_eq_add, abs_neg,
        abs_of_pos (div_pos hM.substitutionRate_pos (mul_pos hu0 hτ0))] at htri
      have hAB1 : A * |Real.log (u * τ)| + B ≤ A₁ * |Real.log (u * τ)| + B₁ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) (le_max_left _ _)
      linarith
    have hml : (u * τ) * |Real.log (u * τ)| ≤ 1 := by
      have hut0 : 0 < u * τ := mul_pos hu0 hτ0
      rw [abs_of_nonpos (Real.log_nonpos hut0.le hut1), ← Real.log_inv]
      refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hut0))
        hut0.le).trans ?_
      rw [mul_sub, mul_inv_cancel₀ hut0.ne', mul_one]; linarith
    have ht1 : u ^ 2 * (M.substitutionRate / (u * τ)) ≤ u * (M.substitutionRate / k₁) := by
      rw [show u ^ 2 * (M.substitutionRate / (u * τ)) = u * (M.substitutionRate / τ) by
        field_simp [hu0.ne', hτ0.ne'] ]
      have hdiv : M.substitutionRate / τ ≤ M.substitutionRate / k₁ :=
        (div_le_div_iff₀ hτ0 hk₁).mpr (mul_le_mul_of_nonneg_left hτ M.substitutionRate_nonneg)
      exact mul_le_mul_of_nonneg_left hdiv hu0.le
    have ht2 : u ^ 2 * (A₁ * |Real.log (u * τ)|) ≤ u * (A₁ / k₁) := by
      rw [show u ^ 2 * (A₁ * |Real.log (u * τ)|) =
        u * (A₁ * ((u * τ) * |Real.log (u * τ)|) / τ) by field_simp [hu0.ne', hτ0.ne'] ]
      have hA_nn : 0 ≤ A₁ := le_max_right A 0
      have hdiv : A₁ * ((u * τ) * |Real.log (u * τ)|) / τ ≤ A₁ / k₁ := by
        calc A₁ * ((u * τ) * |Real.log (u * τ)|) / τ
            ≤ (A₁ * 1) / τ :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hml hA_nn) hτ0.le
          _ = A₁ / τ := by rw [mul_one]
          _ ≤ A₁ / k₁ :=
              (div_le_div_iff₀ hτ0 hk₁).mpr (mul_le_mul_of_nonneg_left hτ hA_nn)
      exact mul_le_mul_of_nonneg_left hdiv hu0.le
    have ht3 : u ^ 2 * B₁ ≤ u * B₁ := mul_le_mul_of_nonneg_right hu_sq (le_max_right B 0)
    calc u ^ 2 * |deriv (deriv M.branchEntropy) (u * τ)|
        ≤ u ^ 2 * (M.substitutionRate / (u * τ) + A₁ * |Real.log (u * τ)| + B₁) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
      _ = u ^ 2 * (M.substitutionRate / (u * τ)) + u ^ 2 * (A₁ * |Real.log (u * τ)|) +
            u ^ 2 * B₁ := by ring
      _ ≤ u * (M.substitutionRate / k₁ + A₁ / k₁ + B₁) := by linarith
      _ ≤ u * M_star := by
          refine mul_le_mul_of_nonneg_left ?_ hu0.le
          dsimp only [M_star]; linarith [le_max_left (M.substitutionRate / k₁ + A₁ / k₁ + B₁) B₂]
  · have h2 : |deriv (deriv M.branchEntropy) (u * τ)| ≤ B₂ :=
      (hB₀ (u * τ) hut1.le).trans (le_max_left _ _)
    calc u ^ 2 * |deriv (deriv M.branchEntropy) (u * τ)|
        ≤ u ^ 2 * B₂ := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
      _ ≤ u * B₂ := mul_le_mul_of_nonneg_right hu_sq (le_max_right B₀ 0)
      _ ≤ u * M_star := by
          refine mul_le_mul_of_nonneg_left ?_ hu0.le
          dsimp only [M_star]; linarith [le_max_right (M.substitutionRate / k₁ + A₁ / k₁ + B₁) B₂]

/-- Uniform bound on the inner tail integral `|∫_{s > t} S_c''(s) e^{-θ s} ds| ≤ M_* c` for
`0 < c ≤ θ` and `t ≥ k₁ / θ` (`Appendix.tex:78-91`). -/
theorem abs_setIntegral_Ioi_deriv2_scale_branchEntropy_le [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {k₁ : ℝ} (hk₁ : 0 < k₁) :
    ∃ M_star : ℝ, 0 < M_star ∧ ∀ {c θ t : ℝ} (hc : 0 < c), 0 < θ → c ≤ θ →
      k₁ / θ ≤ t →
        |∫ s in Set.Ioi t,
          deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)| ≤ M_star * c := by
  obtain ⟨M_star, hM_star, hbd⟩ := exists_mul_sq_abs_deriv2_branchEntropy_le hM hk₁
  refine ⟨M_star, hM_star, fun {c θ t} hc hθ hcθ ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (div_pos hk₁ hθ) ht
  have hsc' : (∫ s in Set.Ioi t,
        deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)) =
      θ⁻¹ * ∫ τ in Set.Ioi (θ * t),
        deriv (deriv (M.scale c hc.le).branchEntropy) (θ⁻¹ * τ) * Real.exp (-θ * (θ⁻¹ * τ)) := by
    have h0 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s))
      (θ * t) (inv_pos.mpr hθ)
    rw [smul_eq_mul, inv_inv, show θ⁻¹ * (θ * t) = t by field_simp [hθ.ne'] ] at h0
    rw [h0, ← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
  rw [hsc', abs_mul, abs_of_pos (inv_pos.mpr hθ)]
  have hu_mem : c / θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hc hθ, (div_le_one hθ).mpr hcθ⟩
  have hexp_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Set.Ioi (θ * t)) :=
    ((integrableOn_exp_neg_mul (a := 0) (p := 1) (by norm_num : (0 : ℝ) < 0 + 1)).mono_set
      (Set.Ioi_subset_Ioi (by positivity))).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun _ _ ↦ by simp))
  have hdom : IntegrableOn (fun τ : ℝ ↦ (θ ^ 2 * ((c / θ) * M_star)) * Real.exp (-τ))
      (Set.Ioi (θ * t)) :=
    hexp_int.const_mul (θ ^ 2 * ((c / θ) * M_star))
  have hnorm_le : |∫ τ in Set.Ioi (θ * t),
        deriv (deriv (M.scale c hc.le).branchEntropy) (θ⁻¹ * τ) * Real.exp (-θ * (θ⁻¹ * τ))| ≤
      ∫ τ in Set.Ioi (θ * t), (θ ^ 2 * ((c / θ) * M_star)) * Real.exp (-τ) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hdom
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun τ hτ ↦ ?_))
    have hkτ : k₁ ≤ τ := le_trans ((div_le_iff₀' hθ).mp ht) hτ.out.le
    rw [Real.norm_eq_abs, deriv2_branchEntropy_scale M hc,
      show c * (θ⁻¹ * τ) = (c / θ) * τ by field_simp [hθ.ne'],
      show -θ * (θ⁻¹ * τ) = -τ by field_simp [hθ.ne'],
      show c ^ 2 * deriv (deriv M.branchEntropy) ((c / θ) * τ) * Real.exp (-τ) =
        θ ^ 2 * ((c / θ) ^ 2 * deriv (deriv M.branchEntropy) ((c / θ) * τ)) * Real.exp (-τ) by
          field_simp [hθ.ne'],
      abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hθ), abs_of_pos (Real.exp_pos _),
      abs_mul, abs_of_pos (sq_pos_of_pos (div_pos hc hθ))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbd (c / θ) hu_mem τ hkτ) (sq_nonneg θ))
      (Real.exp_pos _).le
  have hexp_tail : ∫ τ in Set.Ioi (θ * t), Real.exp (-τ) = Real.exp (-(θ * t)) := by
    have hlim := intervalIntegral_tendsto_integral_Ioi (θ * t) hexp_int tendsto_id
    have hftc : ∀ T : ℝ, ∫ τ in (θ * t)..T, Real.exp (-τ) =
        Real.exp (-(θ * t)) - Real.exp (-T) := fun T ↦ by
      have hd : ∀ τ ∈ Set.uIcc (θ * t) T,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-τ)) τ := fun τ _ ↦ by
        have hd0 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-τ)) τ := by
          simpa using (hasDerivAt_id τ).neg.exp
        exact (hd0.neg).congr_deriv (neg_neg _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_neg.rexp.intervalIntegrable _ _)]
      ring
    have hrhs : Tendsto (fun T : ℝ ↦ Real.exp (-(θ * t)) - Real.exp (-T)) atTop
        (𝓝 (Real.exp (-(θ * t)))) := by
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    exact tendsto_nhds_unique hlim (hrhs.congr' (Eventually.of_forall fun T ↦ (hftc T).symm))
  have hconst_int : (∫ τ in Set.Ioi (θ * t), (θ ^ 2 * ((c / θ) * M_star)) * Real.exp (-τ)) =
      (θ ^ 2 * ((c / θ) * M_star)) * Real.exp (-(θ * t)) := by
    rw [integral_const_mul, hexp_tail]
  rw [hconst_int] at hnorm_le
  have hexp_le1 : Real.exp (-(θ * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hθ.le, ht0.le])
  calc θ⁻¹ * |∫ τ in Set.Ioi (θ * t),
          deriv (deriv (M.scale c hc.le).branchEntropy) (θ⁻¹ * τ) * Real.exp (-θ * (θ⁻¹ * τ))|
      ≤ θ⁻¹ * ((θ ^ 2 * ((c / θ) * M_star)) * Real.exp (-(θ * t))) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hθ).le
    _ = (M_star * c) * Real.exp (-(θ * t)) := by field_simp [hθ.ne']
    _ ≤ (M_star * c) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
    _ = M_star * c := mul_one _

/-- **Numerator bound (`eq:bigfrac`, `Appendix.tex:94`)**: for `0 < k₁ ≤ k₂` and `0 < c ≤ θ`,
`|∫_{k₁/θ}^{k₂/θ} ∫_{s > t} S_c''(s) e^{-θ s} ds dt| ≤ (k₂ - k₁) M_* (c / θ)`. -/
theorem abs_doubleIntegral_deriv2_branchEntropy_le [Nontrivial α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk : k₁ ≤ k₂) :
    ∃ M_star : ℝ, 0 < M_star ∧ ∀ {c θ : ℝ} (hc : 0 < c), 0 < θ → c ≤ θ →
      |∫ t in (k₁ / θ)..(k₂ / θ),
        ∫ s in Set.Ioi t,
          deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)| ≤
        (k₂ - k₁) * M_star * (c / θ) := by
  obtain ⟨M_star, hM_star, hinner⟩ := abs_setIntegral_Ioi_deriv2_scale_branchEntropy_le hM hk₁
  refine ⟨M_star, hM_star, fun {c θ} hc hθ hcθ ↦ ?_⟩
  have hτ₁₂ : k₁ / θ ≤ k₂ / θ := div_le_div_of_nonneg_right hk hθ.le
  have hnorm : |∫ t in (k₁ / θ)..(k₂ / θ),
        ∫ s in Set.Ioi t,
          deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)| ≤
      ∫ t in (k₁ / θ)..(k₂ / θ),
        |∫ s in Set.Ioi t,
          deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun t ↦ ∫ s in Set.Ioi t,
        deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)) hτ₁₂
  have hint_abs := (intervalIntegrable_setIntegral_Ioi_deriv2 (hM.scale hc) hθ hk₁ hk).abs
  have hmono : (∫ t in (k₁ / θ)..(k₂ / θ),
        |∫ s in Set.Ioi t,
          deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)|) ≤
      ∫ _ in (k₁ / θ)..(k₂ / θ), (M_star * c) :=
    intervalIntegral.integral_mono_on hτ₁₂ hint_abs intervalIntegrable_const
      fun t ht ↦ hinner hc hθ hcθ ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc |∫ t in (k₁ / θ)..(k₂ / θ),
          ∫ s in Set.Ioi t,
            deriv (deriv (M.scale c hc.le).branchEntropy) s * Real.exp (-θ * s)|
      ≤ (k₂ / θ - k₁ / θ) * (M_star * c) := hnorm.trans hmono
    _ = (k₂ - k₁) * M_star * (c / θ) := by ring

end NumeratorBound

/-! ### 5. Main Theorem `th:bme` and `eq:bmeapprox1` (`Appendix.tex:4-25`, `main.tex:296`) -/

section MainTheorem

variable {α : Type*} [Fintype α]

/-- **Subtree remainder-to-slope asymptotic (`eq:bigfrac`, `Appendix.tex:46`)**: along any filter
`l` where `K_x / θ_x → 0⁺`, the relative remainder in `bmeSubtreeLinearApprox` is
`O(1 / log(K_x / θ_x))`. -/
theorem eq_bigfrac_subtree_isBigO [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} {c θ : ι → ℝ}
    (hc : ∀ x, 0 < c x) (hθ : ∀ x, 0 < θ x)
    (hKθ : Tendsto (fun x ↦ (M.scale (c x) (hc x).le).substitutionRate / θ x) l (𝓝[>] 0))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    (fun x ↦
        (∫ t in (k₁ / θ x)..(k₂ / θ x),
          ∫ s in Set.Ioi t,
            deriv (deriv (M.scale (c x) (hc x).le).branchEntropy) s * Real.exp (-θ x * s)) /
        (((k₂ - k₁) / θ x) *
          ∫ s in Set.Ioi (0 : ℝ),
            (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s))) =O[l]
      (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x)) := by
  have hK := hM.substitutionRate_pos
  obtain ⟨M_star, hM_star, hnum⟩ := abs_doubleIntegral_deriv2_branchEntropy_le hM hk₁ hk.le
  have hden_lim := tendsto_setIntegral_Ioi_branchEntropy_div_rate_mul_log hM hc hθ hKθ
  have hden_ev : ∀ᶠ x in l,
      (1 / 2 : ℝ) * ((M.scale (c x) (hc x).le).substitutionRate *
        (-Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x))) ≤
      ∫ s in Set.Ioi (0 : ℝ),
        (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s) := by
    filter_upwards [hKθ.eventually (Ioo_mem_nhdsGT zero_lt_one),
      hden_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hu1 hgt
    have hu_pos : 0 < (M.scale (c x) (hc x).le).substitutionRate / θ x :=
      div_pos ((hM.scale (hc x)).substitutionRate_pos) (hθ x)
    have hneg_pos : 0 < -Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x) :=
      neg_pos.mpr (Real.log_neg hu_pos hu1.2)
    have hden_pos : 0 < (M.scale (c x) (hc x).le).substitutionRate *
        (-Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x)) :=
      mul_pos ((hM.scale (hc x)).substitutionRate_pos) hneg_pos
    have hmul := (le_div_iff₀ hden_pos).mp hgt.le
    linarith
  refine Asymptotics.IsBigO.of_bound (2 * M_star / M.substitutionRate) ?_
  filter_upwards [hKθ.eventually (Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hK)),
    hden_ev] with x hu_small hden_low
  set u := (M.scale (c x) (hc x).le).substitutionRate / θ x
  have hu_pos : 0 < u := div_pos ((hM.scale (hc x)).substitutionRate_pos) (hθ x)
  have hu_lt_half : u < 1 / 2 := lt_of_lt_of_le hu_small.2 (min_le_left _ _)
  have hu_lt_K : u < M.substitutionRate := lt_of_lt_of_le hu_small.2 (min_le_right _ _)
  have hcθ : c x ≤ θ x := by
    have h1 : c x * M.substitutionRate / θ x < M.substitutionRate := by
      simpa [u, M.scale_substitutionRate] using hu_lt_K
    have h2 : c x * M.substitutionRate < M.substitutionRate * θ x := (div_lt_iff₀ (hθ x)).mp h1
    nlinarith
  have hlog_neg : Real.log u < 0 := Real.log_neg hu_pos (by linarith)
  have hneg_pos : 0 < -Real.log u := neg_pos.mpr hlog_neg
  have hDen_pos : 0 < ((k₂ - k₁) / θ x) *
      ∫ s in Set.Ioi (0 : ℝ),
        (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s) :=
    mul_pos (div_pos (sub_pos.mpr hk) (hθ x))
      (setIntegral_Ioi_branchEntropy_mul_exp_pos (hM.scale (hc x)) (hθ x))
  have hDen_ge : (1 / 2 : ℝ) * (k₂ - k₁) * M.substitutionRate * (c x / θ x) * (-Real.log u) ≤
      ((k₂ - k₁) / θ x) *
        ∫ s in Set.Ioi (0 : ℝ),
          (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s) := by
    calc (1 / 2 : ℝ) * (k₂ - k₁) * M.substitutionRate * (c x / θ x) * (-Real.log u)
        = ((k₂ - k₁) / θ x) * ((1 / 2 : ℝ) * ((c x * M.substitutionRate) * (-Real.log u))) := by
            ring
      _ ≤ ((k₂ - k₁) / θ x) *
            ∫ s in Set.Ioi (0 : ℝ),
              (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sub_pos.mpr hk).le (hθ x).le)
            simpa [u, M.scale_substitutionRate] using hden_low
  have hNum_le := hnum (hc x) (hθ x) hcθ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hDen_pos, abs_div, abs_one,
    abs_of_neg hlog_neg]
  have hrhs_eq : (2 * M_star / M.substitutionRate) * (1 / -Real.log u) =
      ((k₂ - k₁) * M_star * (c x / θ x)) /
        ((1 / 2 : ℝ) * (k₂ - k₁) * M.substitutionRate * (c x / θ x) * (-Real.log u)) := by
    have hk_ne : k₂ - k₁ ≠ 0 := (sub_pos.mpr hk).ne'
    have hc_ne : c x ≠ 0 := (hc x).ne'
    have hθ_ne : θ x ≠ 0 := (hθ x).ne'
    field_simp [hK.ne', hk_ne, hc_ne, hθ_ne, hneg_pos.ne']
  rw [hrhs_eq]
  have hnum_nn : 0 ≤ (k₂ - k₁) * M_star * (c x / θ x) :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hk).le hM_star.le) (div_pos (hc x) (hθ x)).le
  have hden_pos' : 0 < (1 / 2 : ℝ) * (k₂ - k₁) * M.substitutionRate * (c x / θ x) * (-Real.log u) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hk)) hK)
      (div_pos (hc x) (hθ x))) hneg_pos
  exact div_le_div₀ hnum_nn hNum_le hden_pos' hDen_ge

/-- **Theorem `th:bme` (subtree form, `eq:first_result` and percentage error,
`Appendix.tex:19, 23`)**: for fixed `0 < k₁ < k₂`, along any filter `l` where `K_x / θ_x → 0⁺`,
the relative increment ratio equals `1 + O(1 / log(K_x / θ_x))` and the percentage approximation
error is `O(1 / log(K_x / θ_x))`. -/
theorem th_bme_subtree [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} {c θ : ι → ℝ}
    (hc : ∀ x, 0 < c x) (hθ : ∀ x, 0 < θ x)
    (hKθ : Tendsto (fun x ↦ (M.scale (c x) (hc x).le).substitutionRate / θ x) l (𝓝[>] 0))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    ((fun x ↦
        (branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal -
          branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal) /
        (bmeSubtreeLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂ -
          branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal) - 1) =O[l]
      (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x))) ∧
    ((fun x ↦
        (bmeSubtreeLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂ -
          branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal) /
        bmeSubtreeLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂) =O[l]
      (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x))) := by
  have hbig := eq_bigfrac_subtree_isBigO hM hc hθ hKθ hk₁ hk
  have h1 : (fun x ↦
      (branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
          (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal -
        branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
          (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal) /
      (bmeSubtreeLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂ -
        branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
          (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal) - 1) =O[l]
    (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x)) := by
    refine hbig.neg_left.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    have hsub := branchingSubtreeEntropicDist_sub_eq (hM.scale (hc x)) (hθ x) hk₁ hk.le
    set D := ((k₂ - k₁) / θ x) *
      ∫ s in Set.Ioi (0 : ℝ),
        (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s)
    set N := ∫ t in (k₁ / θ x)..(k₂ / θ x),
      ∫ s in Set.Ioi t,
        deriv (deriv (M.scale (c x) (hc x).le).branchEntropy) s * Real.exp (-θ x * s)
    have hD_ne : D ≠ 0 :=
      (mul_pos (div_pos (sub_pos.mpr hk) (hθ x))
        (setIntegral_Ioi_branchEntropy_mul_exp_pos (hM.scale (hc x)) (hθ x))).ne'
    dsimp only
    rw [bmeSubtreeLinearApprox_apply, add_sub_cancel_left]
    change -(N / D) =
      (branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
          (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal -
        branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
          (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal) / D - 1
    rw [hsub, sub_div, div_self hD_ne]; ring
  refine ⟨h1, ?_⟩
  obtain ⟨C, hC⟩ := hbig.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with x hx
  set E₁ := branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
    (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal
  set E₂ := branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
    (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal
  set Den := ((k₂ - k₁) / θ x) *
    ∫ s in Set.Ioi (0 : ℝ),
      (M.scale (c x) (hc x).le).branchEntropy s * θ x ^ 2 * Real.exp (-θ x * s)
  set Num := ∫ t in (k₁ / θ x)..(k₂ / θ x),
    ∫ s in Set.Ioi t,
      deriv (deriv (M.scale (c x) (hc x).le).branchEntropy) s * Real.exp (-θ x * s)
  have hE₁_pos : 0 < E₁ :=
    branchingSubtreeEntropicDist_exp_pos (hM.scale (hc x)) (hθ x) (div_pos hk₁ (hθ x))
  have hDen_pos : 0 < Den :=
    mul_pos (div_pos (sub_pos.mpr hk) (hθ x))
      (setIntegral_Ioi_branchEntropy_mul_exp_pos (hM.scale (hc x)) (hθ x))
  have hf_eq : bmeSubtreeLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂ = E₁ + Den := rfl
  have hrem_eq : E₁ + Den - E₂ = Num := by
    have hsub := branchingSubtreeEntropicDist_sub_eq (hM.scale (hc x)) (hθ x) hk₁ hk.le
    dsimp only [E₁, E₂, Den, Num] at hsub ⊢
    linarith
  rw [hf_eq, hrem_eq, Real.norm_eq_abs, abs_div, abs_of_pos (add_pos hE₁_pos hDen_pos)]
  have hdiv_le : |Num| / (E₁ + Den) ≤ |Num| / Den :=
    div_le_div_of_nonneg_left (abs_nonneg _) hDen_pos (by linarith)
  have hx' : |Num| / Den ≤
      C * ‖1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x)‖ := by
    simpa [Real.norm_eq_abs, abs_div, abs_of_pos hDen_pos] using hx
  exact hdiv_le.trans hx'

/-- **Theorem `th:bme` (pairwise form, `eq:first_result` and percentage error,
`Appendix.tex:19, 23`)**: for fixed `0 < k₁ < k₂`, along any filter `l` where `K_x / θ_x → 0⁺`,
the pairwise entropic distance increment ratio equals `1 + O(1 / log(K_x / θ_x))` and the
percentage approximation error is `O(1 / log(K_x / θ_x))`. -/
theorem th_bme_pair [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} {c θ : ι → ℝ}
    (hc : ∀ x, 0 < c x) (hθ : ∀ x, 0 < θ x)
    (hKθ : Tendsto (fun x ↦ (M.scale (c x) (hc x).le).substitutionRate / θ x) l (𝓝[>] 0))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    ((fun x ↦
        (branchingPairEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal -
          branchingPairEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal) /
        (bmePairLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂ -
          branchingPairEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₁ / θ x).toNNReal) - 1) =O[l]
      (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x))) ∧
    ((fun x ↦
        (bmePairLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂ -
          branchingPairEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal) /
        bmePairLinearApprox (M.scale (c x) (hc x).le) (θ x) k₁ k₂) =O[l]
      (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x))) := by
  obtain ⟨hsub1, hsub2⟩ :=
    th_bme_subtree hM hc hθ hKθ (half_pos hk₁) (div_lt_div_of_pos_right hk zero_lt_two)
  have hhalf1 (x : ι) : (k₁ / θ x).toNNReal / 2 = ((k₁ / 2) / θ x).toNNReal := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (div_nonneg hk₁.le (hθ x).le),
      Real.coe_toNNReal _ (div_nonneg (div_nonneg hk₁.le zero_le_two) (hθ x).le)]
    ring
  have hhalf2 (x : ι) : (k₂ / θ x).toNNReal / 2 = ((k₂ / 2) / θ x).toNNReal := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (div_nonneg (le_trans hk₁.le hk.le) (hθ x).le),
      Real.coe_toNNReal _ (div_nonneg (div_nonneg (le_trans hk₁.le hk.le) zero_le_two) (hθ x).le)]
    ring
  refine ⟨hsub1.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl,
    hsub2.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl⟩
  · dsimp only
    rw [branchingPairEntropicDist_apply, branchingPairEntropicDist_apply, hhalf1, hhalf2,
      bmePairLinearApprox_eq_two_mul_subtree _ (hθ x) hk₁.le]
    have hden_ne : bmeSubtreeLinearApprox (M.scale (c x) (hc x).le) (θ x) (k₁ / 2) (k₂ / 2) -
        branchingSubtreeEntropicDist (M.scale (c x) (hc x).le).branchEntropy
          (TauCeti.Probability.nnrealExpMeasure (θ x)) ((k₁ / 2) / θ x).toNNReal ≠ 0 := by
      rw [bmeSubtreeLinearApprox_apply, add_sub_cancel_left]
      exact (mul_pos (div_pos (sub_pos.mpr (div_lt_div_of_pos_right hk zero_lt_two)) (hθ x))
        (setIntegral_Ioi_branchEntropy_mul_exp_pos (hM.scale (hc x)) (hθ x))).ne'
    field_simp [hden_ne]
  · dsimp only
    rw [branchingPairEntropicDist_apply, hhalf2,
      bmePairLinearApprox_eq_two_mul_subtree _ (hθ x) hk₁.le]
    ring

/-- **Repaired BME distance-objective linearization percentage error (`eq:bmeapprox1`,
`main.tex:296`)**: for pairwise distance `d > 0` and minimum scaled distance `0 < κ < θ_x d` along
a regime where `K_x / θ_x → 0⁺` (for instance `κ = min_{i,j} (θ d_{ij})` with fixed `κ` and
`k₂ = θ d`), the percentage error in approximating `(1/2) E(D^S_{ij}(d))` by the sharp repaired
expression `(1/2) bmePairLinearApprox` (using `θ d / 2 - κ / 2` in place of the literal
`main.tex:296` coefficient `θ d / 2 - κ`; see `eq_bmeapprox1_mainText_disproof`) is
`O(1 / log(K_x / θ_x))`. -/
theorem bmePairApprox_half_percentage_error [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {ι : Type*} {l : Filter ι} {c θ : ι → ℝ}
    (hc : ∀ x, 0 < c x) (hθ : ∀ x, 0 < θ x)
    (hKθ : Tendsto (fun x ↦ (M.scale (c x) (hc x).le).substitutionRate / θ x) l (𝓝[>] 0))
    {κ k₂ : ℝ} (hκ : 0 < κ) (hk : κ < k₂) :
    (fun x ↦
        ((1 / 2 : ℝ) * bmePairLinearApprox (M.scale (c x) (hc x).le) (θ x) κ k₂ -
          (1 / 2 : ℝ) * branchingPairEntropicDist (M.scale (c x) (hc x).le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure (θ x)) (k₂ / θ x).toNNReal) /
        ((1 / 2 : ℝ) * bmePairLinearApprox (M.scale (c x) (hc x).le) (θ x) κ k₂)) =O[l]
      (fun x ↦ 1 / Real.log ((M.scale (c x) (hc x).le).substitutionRate / θ x)) := by
  refine (th_bme_pair hM hc hθ hKθ hκ hk).2.congr' (Eventually.of_forall fun _ ↦ ?_)
    EventuallyEq.rfl
  ring

/-- **Specialization 1 of Theorem `th:bme` (`Appendix.tex:10`)**: fixed substitution CTMC `M` and
birth rate `θ → ∞`. -/
theorem th_bme_tendsto_theta_atTop [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    ((fun θ : ℝ ↦
        (branchingPairEntropicDist M.branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₂ / θ).toNNReal -
          branchingPairEntropicDist M.branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₁ / θ).toNNReal) /
        (bmePairLinearApprox M θ k₁ k₂ -
          branchingPairEntropicDist M.branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₁ / θ).toNNReal) - 1) =O[atTop]
      (fun θ : ℝ ↦ 1 / Real.log (M.substitutionRate / θ))) ∧
    ((fun θ : ℝ ↦
        (bmePairLinearApprox M θ k₁ k₂ -
          branchingPairEntropicDist M.branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₂ / θ).toNNReal) /
        bmePairLinearApprox M θ k₁ k₂) =O[atTop]
      (fun θ : ℝ ↦ 1 / Real.log (M.substitutionRate / θ))) := by
  have hK := hM.substitutionRate_pos
  have hscale_eq : M.scale 1 zero_le_one = M := by
    ext <;> simp
  have hKθ : Tendsto (fun θ : ℝ ↦ (M.scale 1 zero_le_one).substitutionRate / θ) atTop (𝓝[>] 0) := by
    rw [hscale_eq]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds (x := M.substitutionRate)).div_atTop tendsto_id) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact div_pos hK hθ
  have hpair := th_bme_pair hM (ι := {θ : ℝ // 0 < θ}) (l := Filter.comap Subtype.val atTop)
    (c := fun _ ↦ 1) (θ := fun x ↦ x.1) (fun _ ↦ zero_lt_one) (fun x ↦ x.2)
    (hKθ.comp Filter.tendsto_comap) hk₁ hk
  simp only [hscale_eq] at hpair
  have hcomap : Filter.map (Subtype.val : {θ : ℝ // 0 < θ} → ℝ)
      (Filter.comap Subtype.val atTop) = atTop :=
    Filter.map_comap_of_mem (by simpa [Subtype.range_val] using eventually_gt_atTop (0 : ℝ))
  rw [← hcomap]
  exact ⟨Asymptotics.isBigO_map.mpr hpair.1, Asymptotics.isBigO_map.mpr hpair.2⟩

/-- **Specialization 2 of Theorem `th:bme` (`Appendix.tex:10`)**: fixed birth rate `θ > 0` and
rate-scaled substitution CTMC `M.scale c hc.le` as `c → 0⁺`. -/
theorem th_bme_tendsto_rate_nhdsGT_zero [Nontrivial α] {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {θ : ℝ} (hθ : 0 < θ) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    ((fun c : {c : ℝ // 0 < c} ↦
        (branchingPairEntropicDist (M.scale c.1 c.2.le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₂ / θ).toNNReal -
          branchingPairEntropicDist (M.scale c.1 c.2.le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₁ / θ).toNNReal) /
        (bmePairLinearApprox (M.scale c.1 c.2.le) θ k₁ k₂ -
          branchingPairEntropicDist (M.scale c.1 c.2.le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₁ / θ).toNNReal) - 1)
      =O[Filter.comap Subtype.val (𝓝[>] 0)]
      (fun c : {c : ℝ // 0 < c} ↦
        1 / Real.log ((M.scale c.1 c.2.le).substitutionRate / θ))) ∧
    ((fun c : {c : ℝ // 0 < c} ↦
        (bmePairLinearApprox (M.scale c.1 c.2.le) θ k₁ k₂ -
          branchingPairEntropicDist (M.scale c.1 c.2.le).branchEntropy
            (TauCeti.Probability.nnrealExpMeasure θ) (k₂ / θ).toNNReal) /
        bmePairLinearApprox (M.scale c.1 c.2.le) θ k₁ k₂)
      =O[Filter.comap Subtype.val (𝓝[>] 0)]
      (fun c : {c : ℝ // 0 < c} ↦
        1 / Real.log ((M.scale c.1 c.2.le).substitutionRate / θ))) := by
  have hKθ : Tendsto (fun c : {c : ℝ // 0 < c} ↦ (M.scale c.1 c.2.le).substitutionRate / θ)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝[>] 0) := by
    have h0 : Tendsto (fun c : {c : ℝ // 0 < c} ↦ (M.scale c.1 c.2.le).substitutionRate / θ)
        (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 ((0 * M.substitutionRate) / θ)) := by
      simp only [M.scale_substitutionRate]
      exact (((tendsto_id.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_comap).mul_const
        M.substitutionRate).div_const θ
    rw [zero_mul, zero_div] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (Eventually.of_forall fun c ↦ div_pos ((hM.scale c.2).substitutionRate_pos) hθ)
  exact th_bme_pair hM (fun c ↦ c.2) (fun _ ↦ hθ) hKθ hk₁ hk

end MainTheorem

end Papers.arxiv_2502_04067
