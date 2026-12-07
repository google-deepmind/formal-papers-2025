module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parul Tiwari, Malavika Smitha, Hammed
   Olawale Fatoyinbo, "Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian
   Influenza Dynamics in Dairy Cattle", arXiv:2512.15118, https://arxiv.org/abs/2512.15118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Basic
public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard
public import Papers.arxiv_2512_15118.Model

import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Formula
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Basic.Real.Basic
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Clamped Orthant Invariance and Stopped Martingale Expectations

Develops the smooth $C^2$ negative-part barrier proof of forward invariance of the nonnegative
orthant $\mathbb{R}_+^6 = \mathrm{ODE.nonnegOrthant}\;(\mathrm{Fin}\;6)$ for the box-clamped
five-Brownian HPAI SDE coefficients `(truncatedOdeDrift p hR, truncatedSdeDiff p hR)`, together
with a coordinatewise `IsFilteredMultiItoProcess` bridge for general `IsStrongSDESolution`s,
stopped-semimartingale expectation identities on ambient null-augmented filtrations, and
compact-box truncation estimates on arbitrary filtered probability spaces under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2512_15118.isFilteredMultiItoProcess_coord`: coordinatewise
  `IsFilteredMultiItoProcess` bridge for general `IsStrongSDESolution`s.
* `Papers.arxiv_2512_15118.clampedSolution_mem_nonnegOrthant`: every strong solution of
  `(truncatedOdeDrift p hR, truncatedSdeDiff p hR)` starting in `ODE.nonnegOrthant (Fin 6)` remains
  in `ODE.nonnegOrthant (Fin 6)` at all times simultaneously a.s.
* `Papers.arxiv_2512_15118.integral_stoppedProcess_eq_of_ambientNullAugmentation`: stopped
  expectation identity on `ℱ.ambientNullAugmentation P` for integrable stopped semimartingales.
* `Papers.arxiv_2512_15118.lipschitzWith_pair_truncated`, `truncatedOdeDrift_abs_le`,
  `truncatedSdeDiff_abs_le`, `boxCube_bounded`, `mem_boxCube_of_nonnegOrthant_closedBall`,
  `mem_closedBall_of_le_hittingAfter`, `norm_le_totalPop_add_env`: truncation Lipschitz,
  uniform bound, and hitting-time localization helpers reused across the stochastic well-posedness
  and moment modules.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`, Section 3.1.1,
  `main.tex:269-296`): barrier nonnegativity on box truncations underlying global strong
  existence and orthant invariance.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ## Smooth Bounded `C²` Negative-Part Barrier and Clamped Orthant Invariance -/

private def negBarrierG (y : ℝ) : ℝ := y ^ 4 / (1 + y ^ 4)
private def negBarrierG1 (y : ℝ) : ℝ := 4 * y ^ 3 / (1 + y ^ 4) ^ 2
private def negBarrierG2 (y : ℝ) : ℝ := (12 * y ^ 2 - 20 * y ^ 6) / (1 + y ^ 4) ^ 3

private lemma one_add_pow4_pos (y : ℝ) : 0 < 1 + y ^ 4 := by
  have hy4 : 0 ≤ y ^ 4 := by
    have : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith

private lemma negBarrierG_nonneg (y : ℝ) : 0 ≤ negBarrierG y := by
  have hy4 : 0 ≤ y ^ 4 := by
    have : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  exact div_nonneg hy4 (one_add_pow4_pos y).le

private lemma negBarrierG_le_one (y : ℝ) : negBarrierG y ≤ 1 := by
  rw [negBarrierG, div_le_one (one_add_pow4_pos y)]; linarith

private lemma hasDerivAt_negBarrierG (y : ℝ) : HasDerivAt negBarrierG (negBarrierG1 y) y := by
  have hd := (hasDerivAt_pow 4 y).div ((hasDerivAt_const y 1).add (hasDerivAt_pow 4 y))
    (one_add_pow4_pos y).ne'
  refine hd.congr_deriv ?_
  unfold negBarrierG1; simp only [Pi.add_apply]; field_simp; ring

private lemma hasDerivAt_negBarrierG1 (y : ℝ) : HasDerivAt negBarrierG1 (negBarrierG2 y) y := by
  have hden2 : (1 + y ^ 4) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_pow4_pos y).ne'
  have hd_num : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (4 * (3 * y ^ 2)) y := by
    simpa using (hasDerivAt_pow 3 y).const_mul 4
  have hd_den : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 4) ^ 2)
      (2 * (1 + y ^ 4) * (4 * y ^ 3)) y := by
    convert ((hasDerivAt_const y 1).add (hasDerivAt_pow 4 y)).pow 2 using 1
    dsimp only [Pi.add_apply]; ring
  refine (hd_num.div hd_den hden2).congr_deriv ?_
  unfold negBarrierG2; field_simp; ring

private lemma hasDerivAt_if_le_zero {u v : ℝ → ℝ} (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (huv : ∀ y : ℝ, HasDerivAt u (v y) y) (y : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ 0 then u x else 0) (if y ≤ 0 then v y else 0) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [ite_eq_left hy.le]
    exact (huv y).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hy) fun x hx ↦ ite_eq_left (le_of_lt hx))
  · rw [ite_eq_left (le_rfl : (0 : ℝ) ≤ 0), hasDerivAt_iff_tendsto_slope]
    have hsl : Tendsto (slope u 0) (𝓝[≠] 0) (𝓝 (v 0)) :=
      hasDerivAt_iff_tendsto_slope.mp (huv 0)
    rw [hv0] at hsl ⊢
    rw [Metric.tendsto_nhdsWithin_nhds] at hsl ⊢
    intro ε hε; obtain ⟨δ, hδ, hmem⟩ := hsl ε hε
    refine ⟨δ, hδ, fun x hx0 hxδ ↦ ?_⟩
    by_cases hx : x ≤ 0
    · simpa [slope_def_field, ite_eq_left hx, hu0] using hmem hx0 hxδ
    · simp [slope_def_field, ite_eq_right hx, hu0, hε]
  · rw [ite_eq_right hy.not_ge]
    exact (hasDerivAt_const y 0).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hy) fun x hx ↦ ite_eq_right (not_le_of_gt hx))

private def negBarrier (y : ℝ) : ℝ := if y ≤ 0 then negBarrierG y else 0
private def negBarrierDeriv (y : ℝ) : ℝ := if y ≤ 0 then negBarrierG1 y else 0
private def negBarrierDeriv2 (y : ℝ) : ℝ := if y ≤ 0 then negBarrierG2 y else 0

private lemma hasDerivAt_negBarrier (y : ℝ) :
    HasDerivAt negBarrier (negBarrierDeriv y) y :=
  hasDerivAt_if_le_zero (by simp [negBarrierG]) (by simp [negBarrierG1])
    hasDerivAt_negBarrierG y

private lemma hasDerivAt_negBarrierDeriv (y : ℝ) :
    HasDerivAt negBarrierDeriv (negBarrierDeriv2 y) y :=
  hasDerivAt_if_le_zero (by simp [negBarrierG1]) (by simp [negBarrierG2])
    hasDerivAt_negBarrierG1 y

private lemma contDiff_negBarrier : ContDiff ℝ 2 negBarrier := by
  have hg2_cont : Continuous negBarrierG2 :=
    ((continuous_const.mul (continuous_pow 2)).sub
      (continuous_const.mul (continuous_pow 6))).div
      ((continuous_const.add (continuous_pow 4)).pow 3)
      fun x ↦ pow_ne_zero 3 (one_add_pow4_pos x).ne'
  have hcont2 : Continuous negBarrierDeriv2 :=
    continuous_if_le continuous_id continuous_const hg2_cont.continuousOn continuousOn_const
      fun x hx ↦ by simp [negBarrierG2, hx]
  have hderiv1 : deriv negBarrier = negBarrierDeriv :=
    funext fun y ↦ (hasDerivAt_negBarrier y).deriv
  have hderiv2 : deriv negBarrierDeriv = negBarrierDeriv2 :=
    funext fun y ↦ (hasDerivAt_negBarrierDeriv y).deriv
  have h1 : ContDiff ℝ 1 negBarrierDeriv :=
    contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_negBarrierDeriv y).differentiableAt,
      by rw [hderiv2]; exact hcont2⟩
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) negBarrier :=
    contDiff_succ_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_negBarrier y).differentiableAt,
      (fun h ↦ by simp at h), by rw [hderiv1]; exact h1⟩
  exact h2

private lemma negBarrier_nonneg (y : ℝ) : 0 ≤ negBarrier y := by
  dsimp [negBarrier]; split_ifs; exacts [negBarrierG_nonneg y, le_rfl]

private lemma negBarrier_le_one (y : ℝ) : negBarrier y ≤ 1 := by
  dsimp [negBarrier]; split_ifs; exacts [negBarrierG_le_one y, zero_le_one]

private lemma negBarrier_eq_zero_of_nonneg {y : ℝ} (hy : 0 ≤ y) : negBarrier y = 0 := by
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp [negBarrier, negBarrierG]
  · simp [negBarrier, not_le_of_gt hy]

private lemma negBarrier_pos_of_neg {y : ℝ} (hy : y < 0) : 0 < negBarrier y := by
  dsimp [negBarrier]; rw [ite_eq_left hy.le]; dsimp [negBarrierG]
  have hy4 : 0 < y ^ 4 := by
    have heq : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [heq]; exact sq_pos_of_pos (sq_pos_of_neg hy)
  exact div_pos hy4 (one_add_pow4_pos y)

private lemma deriv_negBarrier_nonpos (y : ℝ) : deriv negBarrier y ≤ 0 := by
  rw [(hasDerivAt_negBarrier y).deriv]
  dsimp [negBarrierDeriv]; split_ifs with hy
  · dsimp [negBarrierG1]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have : y ^ 3 = y * y ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg y]
  · exact le_rfl

private lemma deriv_negBarrier_eq_zero_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    deriv negBarrier y = 0 := by
  rw [(hasDerivAt_negBarrier y).deriv]
  dsimp [negBarrierDeriv]; split_ifs with hy0
  · simp [le_antisymm hy0 hy, negBarrierG1]
  · rfl

private lemma deriv_deriv_negBarrier_eq_zero_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    deriv (deriv negBarrier) y = 0 := by
  have hd1 : deriv negBarrier = negBarrierDeriv :=
    funext fun x ↦ (hasDerivAt_negBarrier x).deriv
  have hd2 : deriv negBarrierDeriv y = negBarrierDeriv2 y :=
    (hasDerivAt_negBarrierDeriv y).deriv
  rw [hd1, hd2]; dsimp [negBarrierDeriv2]; split_ifs with hy0
  · simp [le_antisymm hy0 hy, negBarrierG2]
  · rfl

/-! ## Compact-Box Truncation, Norm, and Hitting-Time Localization Helpers -/

/-- Joint global Lipschitz constant `L` covering `truncatedOdeDrift p hR` and all five
diffusion channels `truncatedSdeDiff p hR k` when `NonnegRates p` and `0 < p.K`. -/
theorem lipschitzWith_pair_truncated {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzWith L (truncatedOdeDrift p hR) ∧
      ∀ k : Fin 5, LipschitzWith L (truncatedSdeDiff p hR k) := by
  obtain ⟨Lb, hLb⟩ := lipschitzWith_truncatedOdeDrift hp hK hR
  choose Lσ hLσ using fun k : Fin 5 ↦ lipschitzWith_truncatedSdeDiff hp hR k
  let L : ℝ≥0 := max Lb (Finset.univ.sup Lσ)
  refine ⟨L, hLb.weaken (le_max_left _ _), fun k ↦
    (hLσ k).weaken ((Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _))⟩

/-- Uniform coordinatewise bound on the clamped drift `truncatedOdeDrift p hR`. -/
theorem truncatedOdeDrift_abs_le {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 6), ∀ i : Fin 6,
      |truncatedOdeDrift p hR x i| ≤ C := by
  let L_coord : ℝ := p.Lambda + (p.betaS + p.betaA + p.betaB + p.mu + p.sigma +
    p.d + p.gamma + p.delta + p.omegaS + p.omegaA + p.epsilon) * R
  have hL_coord : 0 ≤ L_coord := by
    have := hp.Lambda_nonneg; have := hp.betaS_nonneg; have := hp.betaA_nonneg
    have := hp.betaB_nonneg; have := hp.mu_nonneg; have := hp.sigma_nonneg
    have := hp.d_nonneg; have := hp.gamma_nonneg; have := hp.delta_nonneg
    have := hp.omegaS_nonneg; have := hp.omegaA_nonneg; have := hp.epsilon_nonneg
    positivity
  refine ⟨L_coord, hL_coord, fun x i ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 6) := ODE.clampCube hR x
  have hu : ∀ j : Fin 6, 0 ≤ u j ∧ u j ≤ R :=
    ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube hR x)
  have hu_orth : u ∈ ODE.nonnegOrthant (Fin 6) := ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (hu j).1
  have hfoi_nn := forceOfInfection_nonneg hp hK hu_orth
  have hfoi_le := forceOfInfection_le hp hK hu_orth
  have hbs := hp.betaS_nonneg; have hba := hp.betaA_nonneg; have hbb := hp.betaB_nonneg
  have hL := hp.Lambda_nonneg; have hmu := hp.mu_nonneg; have hsig := hp.sigma_nonneg
  have hnu0 := hp.nu_nonneg; have hnu1 := hp.one_sub_nu_nonneg; have hd0 := hp.d_nonneg
  have hgam := hp.gamma_nonneg; have hdel := hp.delta_nonneg
  have hows := hp.omegaS_nonneg; have howa := hp.omegaA_nonneg; have heps := hp.epsilon_nonneg
  rw [truncatedOdeDrift_apply]; change |odeDrift p u i| ≤ L_coord
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [odeDrift_apply_S]
    have hsub := abs_sub (p.Lambda - forceOfInfection p u * u 0) (p.mu * u 0)
    have hsub1 := abs_sub p.Lambda (forceOfInfection p u * u 0)
    rw [abs_of_nonneg (mul_nonneg hmu (hu 0).1)] at hsub
    rw [abs_of_nonneg hL, abs_of_nonneg (mul_nonneg hfoi_nn (hu 0).1)] at hsub1
    have hm1 : forceOfInfection p u * u 0 ≤ (p.betaS + p.betaA + p.betaB) * R :=
      mul_le_mul hfoi_le (hu 0).2 (hu 0).1 (by positivity)
    have hm2 : p.mu * u 0 ≤ p.mu * R := mul_le_mul_of_nonneg_left (hu 0).2 hmu
    dsimp [L_coord]; nlinarith
  · rw [odeDrift_apply_E]
    have hsub := abs_sub (forceOfInfection p u * u 0 - p.sigma * u 1) (p.mu * u 1)
    have hsub1 := abs_sub (forceOfInfection p u * u 0) (p.sigma * u 1)
    rw [abs_of_nonneg (mul_nonneg hmu (hu 1).1)] at hsub
    rw [abs_of_nonneg (mul_nonneg hfoi_nn (hu 0).1),
      abs_of_nonneg (mul_nonneg hsig (hu 1).1)] at hsub1
    have hm1 : forceOfInfection p u * u 0 ≤ (p.betaS + p.betaA + p.betaB) * R :=
      mul_le_mul hfoi_le (hu 0).2 (hu 0).1 (by positivity)
    have hm2 : p.sigma * u 1 ≤ p.sigma * R := mul_le_mul_of_nonneg_left (hu 1).2 hsig
    have hm3 : p.mu * u 1 ≤ p.mu * R := mul_le_mul_of_nonneg_left (hu 1).2 hmu
    dsimp [L_coord]; nlinarith
  · rw [odeDrift_apply_Is]
    have hsub := abs_sub (p.nu * p.sigma * u 1) ((p.mu + p.d + p.gamma) * u 2)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hnu0 hsig) (hu 1).1),
      abs_of_nonneg (mul_nonneg (by positivity) (hu 2).1)] at hsub
    have hm1 : p.nu * p.sigma * u 1 ≤ 1 * p.sigma * R :=
      mul_le_mul (mul_le_mul_of_nonneg_right hp.nu_le_one hsig) (hu 1).2 (hu 1).1 (by positivity)
    have hm2 : (p.mu + p.d + p.gamma) * u 2 ≤ (p.mu + p.d + p.gamma) * R :=
      mul_le_mul_of_nonneg_left (hu 2).2 (by positivity)
    dsimp [L_coord]; nlinarith
  · rw [odeDrift_apply_Ia]
    have hsub := abs_sub ((1 - p.nu) * p.sigma * u 1) ((p.mu + p.d + p.delta) * u 3)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hnu1 hsig) (hu 1).1),
      abs_of_nonneg (mul_nonneg (by positivity) (hu 3).1)] at hsub
    have hm1 : (1 - p.nu) * p.sigma * u 1 ≤ 1 * p.sigma * R :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hsig) (hu 1).2 (hu 1).1 (by positivity)
    have hm2 : (p.mu + p.d + p.delta) * u 3 ≤ (p.mu + p.d + p.delta) * R :=
      mul_le_mul_of_nonneg_left (hu 3).2 (by positivity)
    dsimp [L_coord]; nlinarith
  · rw [odeDrift_apply_R]
    have hsub := abs_sub (p.gamma * u 2 + p.delta * u 3) (p.mu * u 4)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hgam (hu 2).1) (mul_nonneg hdel (hu 3).1)),
      abs_of_nonneg (mul_nonneg hmu (hu 4).1)] at hsub
    have hm1 : p.gamma * u 2 ≤ p.gamma * R := mul_le_mul_of_nonneg_left (hu 2).2 hgam
    have hm2 : p.delta * u 3 ≤ p.delta * R := mul_le_mul_of_nonneg_left (hu 3).2 hdel
    have hm3 : p.mu * u 4 ≤ p.mu * R := mul_le_mul_of_nonneg_left (hu 4).2 hmu
    dsimp [L_coord]; nlinarith
  · rw [odeDrift_apply_B]
    have hsub := abs_sub (p.omegaS * u 2 + p.omegaA * u 3) (p.epsilon * u 5)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hows (hu 2).1) (mul_nonneg howa (hu 3).1)),
      abs_of_nonneg (mul_nonneg heps (hu 5).1)] at hsub
    have hm1 : p.omegaS * u 2 ≤ p.omegaS * R := mul_le_mul_of_nonneg_left (hu 2).2 hows
    have hm2 : p.omegaA * u 3 ≤ p.omegaA * R := mul_le_mul_of_nonneg_left (hu 3).2 howa
    have hm3 : p.epsilon * u 5 ≤ p.epsilon * R := mul_le_mul_of_nonneg_left (hu 5).2 heps
    dsimp [L_coord]; nlinarith

private lemma truncatedSdeDiff_eq_zero_of_nonpos (p : EpidemiologicalRates) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 6)} {i : Fin 6} (hxi : x i ≤ 0) (k : Fin 5) :
    truncatedSdeDiff p hR k x i = 0 := by
  have hcl0 : ODE.clampCube hR x i = 0 := ODE.clampCube_apply_eq_left_of_le hR hxi
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, truncatedSdeDiff_apply,
      sdeDiff_apply] <;>
    exact mul_eq_zero_of_right _ hcl0

/-- Uniform coordinatewise bound on the clamped diffusion `truncatedSdeDiff p hR k`. -/
theorem truncatedSdeDiff_abs_le {p : EpidemiologicalRates} (hp : NonnegRates p)
    {R : ℝ} (hR : 0 ≤ R) (k : Fin 5) (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    |truncatedSdeDiff p hR k x i| ≤
      max (max p.sigmaS p.sigmaE) (max p.sigmaIs (max p.sigmaIa p.sigmaB)) * R := by
  let u : EuclideanSpace ℝ (Fin 6) := ODE.clampCube hR x
  have hu : ∀ j : Fin 6, 0 ≤ u j ∧ u j ≤ R :=
    ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube hR x)
  have hS := hp.sigmaS_nonneg; have hE := hp.sigmaE_nonneg; have hIs := hp.sigmaIs_nonneg
  have hIa := hp.sigmaIa_nonneg; have hB := hp.sigmaB_nonneg
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, truncatedSdeDiff_apply,
      sdeDiff_apply, abs_zero] <;>
    try positivity
  · change |p.sigmaS * u 0| ≤ _
    rw [abs_mul, abs_of_nonneg hS, abs_of_nonneg (hu 0).1]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (hu 0).2 (hu 0).1 (by positivity)
  · change |p.sigmaE * u 1| ≤ _
    rw [abs_mul, abs_of_nonneg hE, abs_of_nonneg (hu 1).1]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (hu 1).2 (hu 1).1 (by positivity)
  · change |p.sigmaIs * u 2| ≤ _
    rw [abs_mul, abs_of_nonneg hIs, abs_of_nonneg (hu 2).1]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (hu 2).2 (hu 2).1 (by positivity)
  · change |p.sigmaIa * u 3| ≤ _
    rw [abs_mul, abs_of_nonneg hIa, abs_of_nonneg (hu 3).1]
    exact mul_le_mul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (hu 3).2 (hu 3).1 (by positivity)
  · change |p.sigmaB * u 5| ≤ _
    rw [abs_mul, abs_of_nonneg hB, abs_of_nonneg (hu 5).1]
    exact mul_le_mul ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (hu 5).2 (hu 5).1 (by positivity)

/-- Each coordinate `i : ι` of a general strong SDE solution `Y` with Borel-measurable drift `b`
is a filtered multi-Brownian Itô process (`IsFilteredMultiItoProcess`). -/
theorem isFilteredMultiItoProcess_coord {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {X₀ : Ω → EuclideanSpace ℝ ι} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hY : IsStrongSDESolution hB b σ X₀ Y) (hb : Measurable b) (i : ι) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ Y t ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ b (Y s ω) i) (fun k s ω ↦ σ k (Y s ω) i) where
  isFilteredIndepPreBrownian := hB
  ae_continuous_B := hcB
  isStronglyPredictable_X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp
      hY.isStronglyPredictable_X.measurable).stronglyMeasurable
  ae_continuous_X := hY.ae_continuous_X.mono fun _ hc ↦
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hc
  isStronglyPredictable_drift := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp
      (hb.comp hY.isStronglyPredictable_X.measurable)).stronglyMeasurable
  ae_integrableOn_drift := hY.ae_integrableOn_drift i
  locallyBrownianIntegrable_diff := hY.locallyBrownianIntegrable_diff i
  eq_indist := hY.eq_indist i

/-- **Clamped orthant invariance**: every strong solution of the box-clamped SDE
`(truncatedOdeDrift p hR, truncatedSdeDiff p hR)` starting in `ODE.nonnegOrthant (Fin 6)` a.s.
stays inside `ODE.nonnegOrthant (Fin 6)` at all times simultaneously almost surely. -/
theorem clampedSolution_mem_nonnegOrthant {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K) {R : ℝ} (hR : 0 ≤ R)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hY : IsStrongSDESolution hB (truncatedOdeDrift p hR) (truncatedSdeDiff p hR) X₀ Y)
    (hX₀ : ∀ᵐ ω ∂P, X₀ ω ∈ ODE.nonnegOrthant (Fin 6)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ ODE.nonnegOrthant (Fin 6) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨L, hLb, _⟩ := lipschitzWith_pair_truncated hp hK hR
  have hY_coord (i : Fin 6) := isFilteredMultiItoProcess_coord hcB hY hLb.continuous.measurable i
  have hcoord (i : Fin 6) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Y t ω i := by
    have hcomp := (hY_coord i).comp_contDiff contDiff_negBarrier
    have hdrift_le (x : EuclideanSpace ℝ (Fin 6)) :
        deriv negBarrier (x i) * truncatedOdeDrift p hR x i +
          (1 / 2 : ℝ) * deriv (deriv negBarrier) (x i) *
            ∑ k : Fin 5, (truncatedSdeDiff p hR k x i) ^ 2 ≤ 0 := by
      by_cases hxi : 0 ≤ x i
      · rw [deriv_negBarrier_eq_zero_of_nonneg hxi,
          deriv_deriv_negBarrier_eq_zero_of_nonneg hxi]
        simp
      · have hxi_le : x i ≤ 0 := (not_le.mp hxi).le
        have hcl0 : ODE.clampCube hR x i = 0 := ODE.clampCube_apply_eq_left_of_le hR hxi_le
        have hdiff0 := truncatedSdeDiff_eq_zero_of_nonpos p hR hxi_le
        have hu_orth : ODE.clampCube hR x ∈ ODE.nonnegOrthant (Fin 6) :=
          ODE.mem_nonnegOrthant_iff.mpr fun j ↦
            (ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube hR x) j).1
        have hin := odeDrift_inward hp hK hu_orth i hcl0
        rw [← truncatedOdeDrift_apply p hR x i] at hin
        simp only [hdiff0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero, add_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (deriv_negBarrier_nonpos (x i)) hin
    have hfixed (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ Y t ω i := by
      have h0_zero : (fun ω ↦ negBarrier (X₀ ω i)) =ᵐ[P] 0 :=
        hX₀.mono fun ω hω ↦ negBarrier_eq_zero_of_nonneg (ODE.mem_nonnegOrthant_iff.mp hω i)
      have hX0_int : Integrable (fun ω ↦ negBarrier (X₀ ω i)) P :=
        (integrable_zero Ω ℝ P).congr h0_zero.symm
      have hle0 : ∫ ω, negBarrier (Y t ω i) ∂P ≤ 0 := by
        calc ∫ ω, negBarrier (Y t ω i) ∂P
            ≤ ∫ ω, negBarrier (X₀ ω i) ∂P :=
              hcomp.integral_le_initial_of_drift_nonpos
                (.of_forall fun _ _ ↦ negBarrier_nonneg _)
                (.of_forall fun _ s ↦ hdrift_le (Y s _)) hX0_int t
          _ = 0 := by rw [integral_congr_ae h0_zero]; simp
      have hint_t : Integrable (fun ω ↦ negBarrier (Y t ω i)) P :=
        (integrable_const (1 : ℝ)).mono'
          ((hcomp.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (negBarrier_nonneg _)]
            exact negBarrier_le_one _)
      have heq0 : ∫ ω, negBarrier (Y t ω i) ∂P = 0 :=
        le_antisymm hle0 (integral_nonneg fun _ ↦ negBarrier_nonneg _)
      have hae0 : (fun ω ↦ negBarrier (Y t ω i)) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ negBarrier_nonneg _) hint_t).mp heq0
      filter_upwards [hae0] with ω hω
      by_contra hlt; exact absurd hω (negBarrier_pos_of_neg (not_le.mp hlt)).ne'
    filter_upwards [(hY_coord i).ae_continuous_X,
      ae_all_iff.mpr fun q : ℚ ↦ hfixed (Real.toNNReal q)] with ω hcω hωq t
    have hq_ex : ∀ n : ℕ, ∃ q : ℚ, (t : ℝ) < q ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
      fun n ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    choose u hu using hq_ex
    have hu_t : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (t : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat |>.trans
          (by rw [add_zero]))
        (fun n ↦ (hu n).1.le) (fun n ↦ (hu n).2.le)
    have hq_nn : Tendsto (fun n ↦ Real.toNNReal (u n)) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hu_nn : ∀ n, (Real.toNNReal (u n) : ℝ) = u n := fun n ↦
        Real.coe_toNNReal (u n) (t.coe_nonneg.trans (hu n).1.le)
      simp_rw [hu_nn]
      exact hu_t
    exact ge_of_tendsto ((hcω.tendsto t).comp hq_nn) (.of_forall fun n ↦ hωq (u n))
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  exact ODE.mem_nonnegOrthant_iff.mpr fun i ↦ hω i t

/-! ## Stopped Expectation Identity on Ambient Null-Augmented Filtrations -/

private lemma setIntegral_Ioc_ite_le_eq_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) ∂nnvolume) =
      stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, f s ω' ∂nnvolume) τ t ω := by
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
      ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hle)
  · have hlt := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hle
    | coe u =>
      have hut : u ≤ t := WithTop.coe_le_coe.mp (hτ ▸ hlt.le)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with s
      by_cases hs : s ∈ Ioc 0 u
      · rw [indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, hs.2.trans hut⟩), indicator_of_mem hs,
          ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
      · rw [indicator_of_notMem hs]; by_cases hst : s ∈ Ioc 0 t
        · rw [indicator_of_mem hst, ite_eq_right fun h ↦ hs ⟨hst.1, WithTop.coe_le_coe.mp h⟩]
        · rw [indicator_of_notMem hst]

/-- **Stopped expectation identity** on `ℱ.ambientNullAugmentation P` for any scalar semimartingale
`Z` with integrable stopped endpoint and drift on `A ∈ (ℱ.ambientNullAugmentation P) 0` and
`BrownianIntegrable` stopped-and-restricted diffusions. -/
theorem integral_stoppedProcess_eq_of_ambientNullAugmentation
    {Ω κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {Z : ℝ≥0 → Ω → ℝ} {Z₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : κ → ℝ≥0 → Ω → ℝ}
    (hb_loc : ∀ k : κ, LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P (b k))
    (hZ_eq : Z ≡ᵐ[P] fun t ω ↦ Z₀ ω + (∫ s in Ioc 0 t, a s ω ∂nnvolume) +
      multiLocalItoIntegral hB.ambientNullAugmentation b t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (ℱ.ambientNullAugmentation P) τ)
    (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[(ℱ.ambientNullAugmentation P) 0] A)
    (hZ₀_int : Integrable (A.indicator Z₀) P)
    (ha_stop_int : Integrable
      (A.indicator fun ω ↦ ∫ s in Ioc 0 t,
        (if (s : WithTop ℝ≥0) ≤ τ ω then a s ω else 0) ∂nnvolume) P)
    (hb_stop_bi : ∀ k : κ, BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ A.indicator (fun ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then b k s ω' else 0) ω)) :
    ∫ ω in A, stoppedProcess Z τ t ω ∂P =
      (∫ ω in A, Z₀ ω ∂P) +
      ∫ ω in A, (∫ s in Ioc 0 t,
        (if (s : WithTop ℝ≥0) ≤ τ ω then a s ω else 0) ∂nnvolume) ∂P := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  let H : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦
    A.indicator (fun ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then b k s ω' else 0) ω
  have hAm : MeasurableSet A := 𝒢.le 0 A hA
  have hmi_eq : ∀ k : κ,
      A.indicator (stoppedProcess
        ((hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (b k)) τ t) =ᵐ[P]
      (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (H k) t := fun k ↦ by
    let hWk := hB'.coord_isFilteredPreBrownianReal k
    filter_upwards [(hWk.stoppedProcess_localItoIntegral_indist (hc k) (hb_loc k) hτ).ae_eq_eval t,
      hWk.localItoIntegral_eq_itoIntegral_on_event_ae (hc k) ((hb_loc k).ite_le hτ)
        (hb_stop_bi k) t,
      hWk.itoIntegral_eq_zero_on_event_ae (hc k) (hb_stop_bi k) t] with ω h1 h2 h3
    by_cases hωA : ω ∈ A
    · rw [indicator_of_mem hωA, h1]
      exact h2 fun s _ ↦ by rw [indicator_of_mem hωA]
    · rw [indicator_of_notMem hωA]
      exact (h3 fun s _ ↦ by rw [indicator_of_notMem hωA]).symm
  have hstop_ae : A.indicator (stoppedProcess Z τ t) =ᵐ[P] fun ω ↦
      (A.indicator Z₀ ω + A.indicator (fun ω' ↦ ∫ s in Ioc 0 t,
        (if (s : WithTop ℝ≥0) ≤ τ ω' then a s ω' else 0) ∂nnvolume) ω) +
      ∑ k : κ, (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (H k) t ω := by
    filter_upwards [hZ_eq, ae_all_iff.mpr hmi_eq] with ω hZω hmω
    by_cases hωA : ω ∈ A
    · have hpt : stoppedProcess Z τ t ω =
          Z₀ ω + stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, a s ω' ∂nnvolume) τ t ω +
          ∑ k : κ, stoppedProcess
            ((hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (b k)) τ t ω := by
        by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
        · simp only [stoppedProcess_eq_of_le hle]
          simpa only [multiLocalItoIntegral_apply] using hZω t
        · have hlt := lt_of_not_ge hle
          simp only [stoppedProcess_eq_of_ge hlt.le]
          simpa only [multiLocalItoIntegral_apply] using hZω (τ ω).untopA
      rw [indicator_of_mem hωA, indicator_of_mem hωA, indicator_of_mem hωA, hpt,
        setIntegral_Ioc_ite_le_eq_stoppedProcess]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        have hk := hmω k; rwa [indicator_of_mem hωA] at hk
    · simp only [indicator_of_notMem hωA, add_zero, zero_add]
      symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := hmω k; rw [indicator_of_notMem hωA] at hk; exact hk.symm
  have hito_int (k : κ) :
      Integrable ((hB'.coord_isFilteredPreBrownianReal k).itoIntegral (H k) t) P :=
    ((hB'.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hc k) (hb_stop_bi k) t).integrable
      one_le_two
  have hsum_ito_int : Integrable (fun ω ↦
      ∑ k : κ, (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (H k) t ω) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hito_int k
  have hsum_ito_zero : ∫ ω,
      (∑ k : κ, (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (H k) t ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hito_int k]
    exact Finset.sum_eq_zero fun k _ ↦
      (hB'.coord_isFilteredPreBrownianReal k).integral_itoIntegral_eq_zero (hc k) (hb_stop_bi k) t
  have h0_add : Integrable (fun ω ↦ A.indicator Z₀ ω +
      A.indicator (fun ω' ↦ ∫ s in Ioc 0 t,
        (if (s : WithTop ℝ≥0) ≤ τ ω' then a s ω' else 0) ∂nnvolume) ω) P :=
    hZ₀_int.add ha_stop_int
  rw [← integral_indicator hAm, ← integral_indicator hAm, ← integral_indicator hAm,
    integral_congr_ae hstop_ae, integral_add h0_add hsum_ito_int,
    integral_add hZ₀_int ha_stop_int, hsum_ito_zero, add_zero]

/-! ## Shared Geometric and Measure Localization Helpers -/

/-- For nonnegative compartment vectors, the Euclidean norm is bounded by `totalPop x + x 5`. -/
theorem norm_le_totalPop_add_env {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 6)) : ‖x‖ ≤ totalPop x + x 5 := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ (totalPop x + x 5) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, totalPop_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    have hx3 := hx 3; have hx4 := hx 4; have hx5 := hx 5
    nlinarith [mul_nonneg hx0 hx1, mul_nonneg hx0 hx2, mul_nonneg hx0 hx3,
      mul_nonneg hx0 hx4, mul_nonneg hx0 hx5, mul_nonneg hx1 hx2,
      mul_nonneg hx1 hx3, mul_nonneg hx1 hx4, mul_nonneg hx1 hx5,
      mul_nonneg hx2 hx3, mul_nonneg hx2 hx4, mul_nonneg hx2 hx5,
      mul_nonneg hx3 hx4, mul_nonneg hx3 hx5, mul_nonneg hx4 hx5]
  have hnn : 0 ≤ totalPop x + x 5 := add_nonneg (totalPop_nonneg hx) (hx 5)
  nlinarith [norm_nonneg x]

/-- Any point of `ODE.nonnegOrthant (Fin 6)` inside the closed ball of radius `R ≥ 0` lies in
`ODE.boxCube (Fin 6) 0 R`. -/
theorem mem_boxCube_of_nonnegOrthant_closedBall {R : ℝ} (_hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 6)} (hx_orth : x ∈ ODE.nonnegOrthant (Fin 6))
    (hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R) :
    x ∈ ODE.boxCube (Fin 6) 0 R := by
  rw [ODE.mem_nonnegOrthant_iff] at hx_orth
  rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
  rw [ODE.mem_boxCube_iff]
  intro i; refine ⟨hx_orth i, ?_⟩
  have hxi : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact (le_abs_self (x i)).trans (hxi.trans hx_ball)

/-- A continuous trajectory starting in `closedBall 0 R` remains in `closedBall 0 R` up to its
first exit time from `Metric.ball 0 R`. -/
theorem mem_closedBall_of_le_hittingAfter {Ω : Type*} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    {R : ℝ} {ω : Ω} (hZ_cont : Continuous fun t ↦ Z t ω) (hZ0 : ‖Z 0 ω‖ ≤ R) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ hittingAfter Z (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)ᶜ 0 ω) :
    Z t ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  let mid : ℝ := (R + ‖Z t ω‖) / 2
  have hmid : mid ∈ Icc ‖Z 0 ω‖ ‖Z t ω‖ := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t)
    (continuous_norm.comp hZ_cont).continuousOn hmid
  have hw_lt : (w : WithTop ℝ≥0) <
      hittingAfter Z (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)ᶜ 0 ω :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hw_mem.2 fun hweq ↦ by
      rw [hweq] at hw_eq; dsimp [mid] at hw_eq; linarith)) ht
  exact not_le_of_gt hw_lt (hittingAfter_le_of_mem hw_mem.1 fun hw_ball ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw_ball; dsimp [mid] at hw_eq; linarith)

/-- Boundedness of the compact box `ODE.boxCube (Fin 6) 0 R`. -/
theorem boxCube_bounded (R : ℝ) : Bornology.IsBounded (ODE.boxCube (Fin 6) 0 R) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 6))).mpr
    ⟨Real.sqrt 6 * max R 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 6 * max R 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    calc ∑ i : Fin 6, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin 6, (max R 0) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨h0, hR⟩ := ODE.mem_boxCube_iff.mp hx i
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          exact pow_le_pow_left₀ h0 (hR.trans (le_max_left R 0)) 2
      _ = 6 * (max R 0) ^ 2 := by simp
  nlinarith [norm_nonneg x, show (0 : ℝ) ≤ Real.sqrt 6 * max R 0 by positivity]

/-- Uncurried product measurability of a strongly progressive process on `Ioc 0 T × Ω`. -/
theorem aestronglyMeasurable_uncurry_of_isStronglyProgressive' {Ω E : Type*}
    [TopologicalSpace E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → E} (hprog : IsStronglyProgressive ℱ U)
    (T : ℝ≥0) :
    AEStronglyMeasurable (Function.uncurry U) ((nnvolume.restrict (Ioc 0 T)).prod P) := by
  let clip : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (⟨min p.1 T, min_le_right _ _⟩, p.2)
  have hclip : @Measurable (ℝ≥0 × Ω) (Iic T × Ω) inferInstance
      (@Prod.instMeasurableSpace (Iic T) Ω inferInstance (ℱ T)) clip :=
    @Measurable.prodMk (ℝ≥0 × Ω) inferInstance (Iic T) Ω inferInstance (ℱ T) _ _
      ((measurable_fst.min measurable_const).subtype_mk) (measurable_snd.mono le_rfl (ℱ.le T))
  have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ U (clip p).1.1 (clip p).2) :=
    (hprog T).comp_measurable hclip
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [QuasiMeasurePreserving.ae (p := fun s : ℝ≥0 ↦ s ≤ T)
    Measure.quasiMeasurePreserving_fst ((ae_restrict_iff' measurableSet_Ioc).mpr
      (.of_forall fun _ hs ↦ hs.2))] with p hp
  dsimp only [clip, Function.uncurry]; rw [min_eq_left hp]

/-- Coordinatewise composition of a strongly predictable `EuclideanSpace ℝ (Fin 6)` process with
a Borel-measurable map `g` remains strongly predictable. -/
theorem isStronglyPredictable_comp_coord' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStronglyPredictable ℱ X) {g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    (hg : Measurable g) (i : Fin 6) : IsStronglyPredictable ℱ (fun s ω ↦ g (X s ω) i) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).measurable.comp hg).comp
    hX.measurable).stronglyMeasurable

end Papers.arxiv_2512_15118

end
end
