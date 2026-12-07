/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22258.Consistency
public import Papers.arxiv_2503_22258.ErgodicitySmallT
public import Papers.arxiv_2503_22258.ZeroTemperature

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Intended-Domain Witnesses (`arXiv:2503.22258`)

Provides genuine non-degenerate Euclidean witnesses certifying joint satisfiability of the paper's
hypotheses and instantiating the main theorems on nonconvex potentials:

1. **Primary nonconvex double-well witness** (`witnessQuadF x = ‖x‖ ^ 2`,
   `witnessDoubleWellG x = (‖x‖ ^ 2 - 1) ^ 2` on `EuclideanSpace ℝ (Fin d)`): jointly satisfies
   `StandingPotential`, `RegularAssumptions F G 4 2 (1 / 8)`, `IsSuperexponential G`, locally
   Lipschitz gradient `∇G`, and strict nonconvexity (`¬ ConvexOn ℝ Set.univ G` for `0 < d`),
   instantiating `prop_ergodic1`, `prop_erg_small_t`, `gibbsMeasure_lipschitz_tvDist`,
   `tendstoUniformlyOn_diffusionPotential`, and `tendstoUniformlyOn_gradient_diffusionPotential`.
2. **Globally Lipschitz-gradient nonconvex witness**
   (`witnessLipschitzGradG x = ‖x‖ ^ 2 / 2 + 4 / (1 + ‖x‖ ^ 2)`): jointly satisfies
   `StandingPotential 0 G`, globally `41`-Lipschitz gradient `∇G`, `ConvexOutsideBall 4 G`, and
   strict nonconvexity (`¬ ConvexOn ℝ Set.univ G` for `0 < d`), instantiating
   `tendsto_tvDist_diffusionGibbsMeasure` (`prop:zero_temp_TV`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Primary Nonconvex Double-Well Witness (`prop:ergodic1`, `prop:erg_small_t`, etc.) -/

section DoubleWellWitness

/-- Confinement potential `F x = ‖x‖ ^ 2` for the primary nonconvex witness. -/
def witnessQuadF {d : ℕ} (x : Euc(d)) : ℝ := ‖x‖ ^ 2

/-- Nonconvex double-well potential `G x = (‖x‖ ^ 2 - 1) ^ 2` for the primary witness. -/
def witnessDoubleWellG {d : ℕ} (x : Euc(d)) : ℝ := (‖x‖ ^ 2 - 1) ^ 2

theorem witnessQuadF_def {d : ℕ} (x : Euc(d)) : witnessQuadF x = ‖x‖ ^ 2 := by
  unfold witnessQuadF; rfl

theorem witnessDoubleWellG_def {d : ℕ} (x : Euc(d)) :
    witnessDoubleWellG x = (‖x‖ ^ 2 - 1) ^ 2 := by
  unfold witnessDoubleWellG; rfl

/-- Global convexity of `x ↦ ‖x‖ ^ 2` on `Euc(d)`. -/
theorem convexOn_norm_sq_univ {d : ℕ} : ConvexOn ℝ Set.univ (fun x : Euc(d) ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    simpa only [smul_eq_mul] using
      (convexOn_pow 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  exact h1.trans h2

/-- In every positive dimension `0 < d`, `witnessDoubleWellG` is genuinely nonconvex. -/
theorem witnessDoubleWellG_not_convex {d : ℕ} (hd : 0 < d) :
    ¬ ConvexOn ℝ Set.univ (witnessDoubleWellG (d := d)) := by
  intro hc
  let e0 : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have hmid : (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • (-e0) = 0 := by rw [smul_neg, add_neg_cancel]
  have hineq := hc.2 (mem_univ e0) (mem_univ (-e0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  simp only [witnessDoubleWellG_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_sub, even_two, Even.neg_pow, one_pow, norm_neg, he0_norm, sub_self,
    smul_eq_mul, mul_zero, add_zero] at hineq
  norm_num at hineq

/-- Fréchet gradient of `witnessQuadF`: `HasGradientAt witnessQuadF (2 • x) x`. -/
theorem hasGradientAt_witnessQuadF {d : ℕ} (x : Euc(d)) :
    HasGradientAt witnessQuadF ((2 : ℝ) • x) x := by
  have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := Euc(d)) 2 0 x
  convert h using 1
  ext y
  simp [witnessQuadF]

/-- Global `2`-Lipschitz continuity of `gradient witnessQuadF`. -/
theorem lipschitzWith_gradient_witnessQuadF {d : ℕ} :
    LipschitzWith 2 (gradient (witnessQuadF (d := d))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, (hasGradientAt_witnessQuadF x).gradient,
    (hasGradientAt_witnessQuadF y).gradient, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- Fréchet gradient of `witnessDoubleWellG`: `4 * (‖x‖ ^ 2 - 1) • x`. -/
theorem hasGradientAt_witnessDoubleWellG {d : ℕ} (x : Euc(d)) :
    HasGradientAt witnessDoubleWellG ((4 * (‖x‖ ^ 2 - 1)) • x) x := by
  have hnorm_fd : HasFDerivAt (fun y : Euc(d) ↦ ‖y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x :=
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_witnessQuadF x)
  have hsub : HasDerivAt (fun r : ℝ ↦ r - 1) 1 (‖x‖ ^ 2) := (hasDerivAt_id' (‖x‖ ^ 2)).sub_const 1
  have hpow : HasDerivAt (fun r : ℝ ↦ (r - 1) ^ 2) (2 * (‖x‖ ^ 2 - 1)) (‖x‖ ^ 2) := by
    have hsq : (fun r : ℝ ↦ (r - 1) ^ 2) = fun r ↦ (r - 1) * (r - 1) :=
      funext fun r ↦ sq (r - 1)
    rw [hsq]
    exact (hsub.mul hsub).congr_deriv (by ring)
  have hcomp := hpow.comp_hasFDerivAt x hnorm_fd
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left,
    InnerProductSpace.toDual_apply_apply]
  ring

/-- Local Lipschitzness of `gradient witnessDoubleWellG`. -/
theorem locallyLipschitz_gradient_witnessDoubleWellG {d : ℕ} :
    LocallyLipschitz (gradient (witnessDoubleWellG (d := d))) := by
  intro x
  let r : ℝ := ‖x‖ + 1
  have hr_pos : 0 < r := by positivity
  let L : ℝ := 4 * (r ^ 2 + 1) + 8 * r ^ 2
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨Real.toNNReal L, Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hy_norm : ‖y‖ ≤ r := by
    have hdist : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖x + (y - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ r := by dsimp [r]; linarith
  have hz_norm : ‖z‖ ≤ r := by
    have hdist : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc ‖z‖ = ‖x + (z - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
      _ ≤ r := by dsimp [r]; linarith
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm,
    (hasGradientAt_witnessDoubleWellG y).gradient, (hasGradientAt_witnessDoubleWellG z).gradient]
  have hsplit : (4 * (‖y‖ ^ 2 - 1)) • y - (4 * (‖z‖ ^ 2 - 1)) • z =
      (4 * (‖y‖ ^ 2 - 1)) • (y - z) + (4 * (‖y‖ ^ 2 - ‖z‖ ^ 2)) • z := by module
  rw [hsplit]
  have h1 : ‖(4 * (‖y‖ ^ 2 - 1)) • (y - z)‖ ≤ 4 * (r ^ 2 + 1) * ‖y - z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    have habs : |‖y‖ ^ 2 - 1| ≤ r ^ 2 + 1 := by
      rw [abs_le]
      exact ⟨by nlinarith [norm_nonneg y, sq_nonneg r], by nlinarith [norm_nonneg y]⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num)) (norm_nonneg _)
  have h2 : ‖(4 * (‖y‖ ^ 2 - ‖z‖ ^ 2)) • z‖ ≤ 8 * r ^ 2 * ‖y - z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    have hdiff_sq : ‖y‖ ^ 2 - ‖z‖ ^ 2 = (‖y‖ - ‖z‖) * (‖y‖ + ‖z‖) := by ring
    have habs_diff : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le y z
    have habs_sum : |‖y‖ + ‖z‖| ≤ 2 * r := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg z))]
      linarith
    have hsq_bd : |‖y‖ ^ 2 - ‖z‖ ^ 2| ≤ 2 * r * ‖y - z‖ := by
      rw [hdiff_sq, abs_mul]
      calc |‖y‖ - ‖z‖| * |‖y‖ + ‖z‖|
          ≤ ‖y - z‖ * (2 * r) := mul_le_mul habs_diff habs_sum (abs_nonneg _) (norm_nonneg _)
        _ = 2 * r * ‖y - z‖ := by ring
    calc 4 * |‖y‖ ^ 2 - ‖z‖ ^ 2| * ‖z‖ ≤ 4 * (2 * r * ‖y - z‖) * r := by gcongr
      _ = 8 * r ^ 2 * ‖y - z‖ := by ring
  calc ‖(4 * (‖y‖ ^ 2 - 1)) • (y - z) + (4 * (‖y‖ ^ 2 - ‖z‖ ^ 2)) • z‖
      ≤ ‖(4 * (‖y‖ ^ 2 - 1)) • (y - z)‖ + ‖(4 * (‖y‖ ^ 2 - ‖z‖ ^ 2)) • z‖ := norm_add_le _ _
    _ ≤ 4 * (r ^ 2 + 1) * ‖y - z‖ + 8 * r ^ 2 * ‖y - z‖ := add_le_add h1 h2
    _ = L * ‖y - z‖ := by dsimp [L]; ring

/-- `witnessDoubleWellG` is `4`-weakly convex on `Euc(d)` for every `d`. -/
theorem isWeaklyConvex_witnessDoubleWellG {d : ℕ} :
    NonsmoothOptimization.IsWeaklyConvex 4 (witnessDoubleWellG (d := d)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hid : (fun x : Euc(d) ↦ witnessDoubleWellG x + (4 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x : Euc(d) ↦ ‖x‖ ^ 4 + 1 := by
    ext x
    rw [witnessDoubleWellG_def]
    ring
  rw [hid]
  have hpow4 : ConvexOn ℝ Set.univ (fun x : Euc(d) ↦ ‖x‖ ^ 4) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 : ‖a • x + b • y‖ ^ 4 ≤ (a * ‖x‖ + b * ‖y‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 4
    have h2 : (a * ‖x‖ + b * ‖y‖) ^ 4 ≤ a * ‖x‖ ^ 4 + b * ‖y‖ ^ 4 := by
      simpa only [smul_eq_mul] using
        (convexOn_pow 4).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
    exact h1.trans h2
  exact hpow4.add (convexOn_const 1 convex_univ)

/-- `witnessQuadF` is globally convex on `Euc(d)`, hence convex outside `B_2(0)`. -/
theorem convexOutsideBall_witnessQuadF {d : ℕ} :
    ConvexOutsideBall 2 (witnessQuadF (d := d)) :=
  ConvexOn.convexOutsideBall convexOn_norm_sq_univ 2

/-- `witnessDoubleWellG` is convex outside the ball `B_2(0)`. -/
theorem convexOutsideBall_witnessDoubleWellG {d : ℕ} :
    ConvexOutsideBall 2 (witnessDoubleWellG (d := d)) := by
  intro x y hx hy a b ha hb hab
  let z : Euc(d) := a • x + b • y
  have hGx : 9 ≤ witnessDoubleWellG x := by
    rw [witnessDoubleWellG_def]
    have hsq : 4 ≤ ‖x‖ ^ 2 := by nlinarith
    nlinarith
  have hGy : 9 ≤ witnessDoubleWellG y := by
    rw [witnessDoubleWellG_def]
    have hsq : 4 ≤ ‖y‖ ^ 2 := by nlinarith
    nlinarith
  by_cases hz : ‖z‖ ≤ 1
  · have hGz : witnessDoubleWellG z ≤ 1 := by
      rw [witnessDoubleWellG_def]
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖z‖]
    have havg : 9 ≤ a * witnessDoubleWellG x + b * witnessDoubleWellG y := by
      nlinarith [mul_le_mul_of_nonneg_left hGx ha, mul_le_mul_of_nonneg_left hGy hb]
    linarith
  · push Not at hz
    let u : ℝ := a * ‖x‖ + b * ‖y‖
    have hzn_le : ‖z‖ ≤ u := by
      calc ‖z‖ = ‖a • x + b • y‖ := rfl
        _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hmono_z : witnessDoubleWellG z ≤ (u ^ 2 - 1) ^ 2 := by
      rw [witnessDoubleWellG_def]
      have h1 : 0 ≤ ‖z‖ ^ 2 - 1 := by nlinarith
      have h2 : ‖z‖ ^ 2 - 1 ≤ u ^ 2 - 1 := by nlinarith
      nlinarith
    have hu_sq : u ^ 2 - 1 ≤ a * (‖x‖ ^ 2 - 1) + b * (‖y‖ ^ 2 - 1) := by
      have h2 := (convexOn_pow 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
      simp only [smul_eq_mul] at h2
      dsimp [u]; linarith
    have hu_nn : 0 ≤ u ^ 2 - 1 := by nlinarith
    have hconv_u : (u ^ 2 - 1) ^ 2 ≤ a * witnessDoubleWellG x + b * witnessDoubleWellG y := by
      have hsq1 : (u ^ 2 - 1) ^ 2 ≤ (a * (‖x‖ ^ 2 - 1) + b * (‖y‖ ^ 2 - 1)) ^ 2 :=
        pow_le_pow_left₀ hu_nn hu_sq 2
      have hsq2 : (a * (‖x‖ ^ 2 - 1) + b * (‖y‖ ^ 2 - 1)) ^ 2 ≤
          a * (‖x‖ ^ 2 - 1) ^ 2 + b * (‖y‖ ^ 2 - 1) ^ 2 := by
        simpa only [smul_eq_mul] using
          (convexOn_pow 2).2 (show (0 : ℝ) ≤ ‖x‖ ^ 2 - 1 by nlinarith)
            (show (0 : ℝ) ≤ ‖y‖ ^ 2 - 1 by nlinarith) ha hb hab
      exact hsq1.trans hsq2
    exact hmono_z.trans hconv_u

/-- Integrability of `exp (-witnessDoubleWellG x)` on `Euc(d)`. -/
theorem integrable_exp_neg_witnessDoubleWellG {d : ℕ} :
    Integrable (fun x : Euc(d) ↦ Real.exp (-witnessDoubleWellG x)) volume := by
  have hdom := (TauCeti.integrable_exp_neg_mul_norm (E := Euc(d)) volume one_pos).const_mul
    (Real.exp 2)
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦ Real.exp (-witnessDoubleWellG x)) volume := by
    have hcont : Continuous (fun x : Euc(d) ↦ Real.exp (-witnessDoubleWellG x)) := by
      change Continuous (fun x : Euc(d) ↦ Real.exp (-((‖x‖ ^ 2 - 1) ^ 2)))
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound : ‖x‖ - 2 ≤ witnessDoubleWellG x := by
    rw [witnessDoubleWellG_def]
    by_cases hx : ‖x‖ ≤ 2
    · linarith [sq_nonneg (‖x‖ ^ 2 - 1)]
    · push Not at hx
      have h1 : ‖x‖ ≤ ‖x‖ ^ 2 - 1 := by nlinarith
      have h2 : 1 ≤ ‖x‖ ^ 2 - 1 := by linarith
      have h3 : ‖x‖ ^ 2 - 1 ≤ (‖x‖ ^ 2 - 1) ^ 2 := by nlinarith
      linarith
  calc Real.exp (-witnessDoubleWellG x)
      ≤ Real.exp (2 - ‖x‖) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 2 * Real.exp (-(1 * ‖x‖)) := by rw [← Real.exp_add]; congr 1; ring

/-- The pair `(witnessQuadF, witnessDoubleWellG)` satisfies `StandingPotential`. -/
theorem standingPotential_witnessDoubleWell {d : ℕ} :
    StandingPotential (witnessQuadF (d := d)) witnessDoubleWellG := by
  refine ⟨fun x ↦ sq_nonneg _, fun x ↦ sq_nonneg _, ?_⟩
  have hdom := (TauCeti.integrable_exp_neg_mul_norm (E := Euc(d)) volume one_pos).const_mul
    (Real.exp 1)
  have hmeas : AEStronglyMeasurable
      (fun x : Euc(d) ↦ Real.exp (-(witnessQuadF x + witnessDoubleWellG x))) volume := by
    have hcont :
        Continuous (fun x : Euc(d) ↦ Real.exp (-(witnessQuadF x + witnessDoubleWellG x))) := by
      change Continuous (fun x : Euc(d) ↦ Real.exp (-(‖x‖ ^ 2 + (‖x‖ ^ 2 - 1) ^ 2)))
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖x‖ - 1 ≤ witnessQuadF x + witnessDoubleWellG x := by
    rw [witnessQuadF_def, witnessDoubleWellG_def]
    nlinarith [sq_nonneg (‖x‖ - 1 / 2), sq_nonneg (‖x‖ ^ 2 - 1)]
  calc Real.exp (-(witnessQuadF x + witnessDoubleWellG x))
      ≤ Real.exp (1 - ‖x‖) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * Real.exp (-(1 * ‖x‖)) := by rw [← Real.exp_add]; congr 1; ring

private lemma phiBound_witnessDoubleWellG_mem_le {d : ℕ} {s r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
      ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ 1 / 8 ∧ q ∈ proxSet witnessDoubleWellG t x ∧
        p ∈ regSubdiff witnessDoubleWellG q ∧ r = ‖p‖}) :
    r ≤ 4 * (max s 0 ^ 2 + 1) * (max s 0 + 2) := by
  rcases hr with ⟨x, t, q, p, hx, ht0, _, hq, hp, rfl⟩
  have hx_le : ‖x‖ ≤ max s 0 := hx.trans (le_max_left s 0)
  have hGq_le : witnessDoubleWellG q ≤ witnessDoubleWellG x := by
    have hmin := add_div_le_of_mem_proxSet ht0 hq x
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero] at hmin
    exact le_trans (le_add_of_nonneg_right (by positivity)) hmin
  have habs_q : |‖q‖ ^ 2 - 1| ≤ max s 0 ^ 2 + 1 := by
    have h1 : |‖q‖ ^ 2 - 1| ≤ |‖x‖ ^ 2 - 1| := sq_le_sq.1 hGq_le
    have h2 : |‖x‖ ^ 2 - 1| ≤ max s 0 ^ 2 + 1 := by
      rw [abs_le]
      exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x, le_max_right s 0]⟩
    exact h1.trans h2
  have hq_norm : ‖q‖ ≤ max s 0 + 2 := by
    have hq_sq : ‖q‖ ^ 2 ≤ max s 0 ^ 2 + 2 := by linarith [(abs_le.1 habs_q).2]
    nlinarith [norm_nonneg q, le_max_right s 0]
  rw [regSubdiff_eq_singleton_of_hasGradientAt (hasGradientAt_witnessDoubleWellG q),
    mem_singleton_iff] at hp
  rw [hp, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left habs_q (by norm_num)) hq_norm (norm_nonneg _)
    (by positivity)

private lemma phiBound_witnessDoubleWellG_le {d : ℕ} (s : ℝ) :
    phiBound (witnessDoubleWellG (d := d)) (1 / 8) s ≤
      4 * (max s 0 ^ 2 + 1) * (max s 0 + 2) := by
  rw [phiBound_def]
  by_cases hne : ({r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
      ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ 1 / 8 ∧ q ∈ proxSet witnessDoubleWellG t x ∧
        p ∈ regSubdiff witnessDoubleWellG q ∧ r = ‖p‖}).Nonempty
  · exact csSup_le hne fun _ hr ↦ phiBound_witnessDoubleWellG_mem_le hr
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    have h0 : 0 ≤ max s 0 := le_max_right s 0
    positivity

private lemma monotone_phiBound_witnessDoubleWellG {d : ℕ} :
    Monotone (fun s : ℝ ↦ phiBound (witnessDoubleWellG (d := d)) (1 / 8) s) := fun _ s₂ hs ↦
  phiBound_mono hs ⟨4 * (max s₂ 0 ^ 2 + 1) * (max s₂ 0 + 2),
    fun _ hr ↦ phiBound_witnessDoubleWellG_mem_le hr⟩

/-- `(witnessQuadF, witnessDoubleWellG)` satisfies `RegularAssumptions` with `(4, 2, 1/8)`. -/
theorem regularAssumptions_witnessDoubleWell {d : ℕ} :
    RegularAssumptions (witnessQuadF (d := d)) witnessDoubleWellG 4 2 (1 / 8) := by
  refine ⟨⟨2, fun x ↦ by
      rw [(hasGradientAt_witnessQuadF x).gradient]
      exact hasGradientAt_witnessQuadF x,
      lipschitzWith_gradient_witnessQuadF⟩,
    ⟨by norm_num, isWeaklyConvex_witnessDoubleWellG⟩,
    Or.inr integrable_exp_neg_witnessDoubleWellG,
    ⟨by norm_num, convexOutsideBall_witnessQuadF, convexOutsideBall_witnessDoubleWellG⟩,
    by norm_num, by norm_num, ?_⟩
  have hG_cont : Continuous (witnessDoubleWellG (d := d)) := by
    change Continuous (fun x : Euc(d) ↦ (‖x‖ ^ 2 - 1) ^ 2); fun_prop
  have hm_cont : Continuous (moreauEnv (witnessDoubleWellG (d := d)) (1 / 8)) :=
    continuous_moreauEnv_of_continuous_bddBelow hG_cont (fun _ ↦ sq_nonneg _) (by norm_num)
  have hF_cont : Continuous (witnessQuadF (d := d)) := by
    change Continuous (fun x : Euc(d) ↦ ‖x‖ ^ 2); fun_prop
  have hU_cont : Continuous (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8)) :=
    hF_cont.add hm_cont
  have hmeas_phi :
      Measurable (fun x : Euc(d) ↦ phiBound (witnessDoubleWellG (d := d)) (1 / 8) ‖x‖) :=
    monotone_phiBound_witnessDoubleWellG.measurable.comp continuous_norm.measurable
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
      phiBound (witnessDoubleWellG (d := d)) (1 / 8) ‖x‖ ^ 2 *
        Real.exp (-dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) x)) volume :=
    ((hmeas_phi.pow_const 2).mul
      (Real.continuous_exp.comp hU_cont.neg).measurable).aestronglyMeasurable
  let C_poly : ℝ := 25088 * Real.exp (1 / 2)
  have hdom := (TauCeti.integrable_exp_neg_mul_norm (E := Euc(d)) volume one_pos).const_mul C_poly
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hphi_le : phiBound (witnessDoubleWellG (d := d)) (1 / 8) ‖x‖ ≤
      4 * (‖x‖ ^ 2 + 1) * (‖x‖ + 2) := by
    simpa only [max_eq_left (norm_nonneg x)] using phiBound_witnessDoubleWellG_le ‖x‖
  have hphi_sq : phiBound (witnessDoubleWellG (d := d)) (1 / 8) ‖x‖ ^ 2 ≤
      512 * (1 + ‖x‖ ^ 6) := by
    have h1 : phiBound (witnessDoubleWellG (d := d)) (1 / 8) ‖x‖ ^ 2 ≤
        (4 * (‖x‖ ^ 2 + 1) * (‖x‖ + 2)) ^ 2 :=
      pow_le_pow_left₀ (phiBound_nonneg _ _ _) hphi_le 2
    have h2 : (‖x‖ + 2) ^ 2 ≤ 8 * (‖x‖ ^ 2 + 1) := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have h3 : (4 * (‖x‖ ^ 2 + 1) * (‖x‖ + 2)) ^ 2 =
        16 * (‖x‖ ^ 2 + 1) ^ 2 * (‖x‖ + 2) ^ 2 := by ring
    have h4 : 16 * (‖x‖ ^ 2 + 1) ^ 2 * (8 * (‖x‖ ^ 2 + 1)) = 128 * (‖x‖ ^ 2 + 1) ^ 3 := by ring
    have h5 : (‖x‖ ^ 2 + 1) ^ 3 ≤ 4 * (1 + ‖x‖ ^ 6) := by
      nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]
    nlinarith [sq_nonneg (‖x‖ ^ 2 + 1)]
  have hexp_half : 1 + ‖x‖ ^ 6 ≤ 49 * Real.exp (‖x‖ ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ ‖x‖ ^ 2 / 2 by positivity) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hsum
    have h3 : Nat.factorial 3 = 6 := by decide
    rw [h3] at hsum
    have hterm0 : 1 ≤ Real.exp (‖x‖ ^ 2 / 2) := Real.one_le_exp (by positivity)
    have hterm3 : (‖x‖ ^ 2 / 2) ^ 3 / 6 ≤ Real.exp (‖x‖ ^ 2 / 2) := by
      have hnn : 0 ≤ 1 + ‖x‖ ^ 2 / 2 + (‖x‖ ^ 2 / 2) ^ 2 / 2 := by positivity
      linarith
    have h6 : ‖x‖ ^ 6 ≤ 48 * Real.exp (‖x‖ ^ 2 / 2) := by
      linarith [show (‖x‖ ^ 2 / 2) ^ 3 / 6 = ‖x‖ ^ 6 / 48 by ring]
    linarith
  have hU_ge : ‖x‖ ^ 2 ≤ dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) x := by
    rw [dazPotential_def, witnessQuadF_def]
    exact le_add_of_nonneg_right (le_moreauEnv (fun _ ↦ sq_nonneg _) (1 / 8) x)
  have hexp_U : Real.exp (-dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) x) ≤
      Real.exp (-(‖x‖ ^ 2)) := Real.exp_le_exp.2 (neg_le_neg hU_ge)
  have hquad_lin : ‖x‖ - 1 / 2 ≤ ‖x‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have hexp_tail : Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2)) ≤
      Real.exp (1 / 2) * Real.exp (-(1 * ‖x‖)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc phiBound (witnessDoubleWellG (d := d)) (1 / 8) ‖x‖ ^ 2 *
        Real.exp (-dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) x)
      ≤ (512 * (49 * Real.exp (‖x‖ ^ 2 / 2))) * Real.exp (-(‖x‖ ^ 2)) :=
        mul_le_mul (hphi_sq.trans (mul_le_mul_of_nonneg_left hexp_half (by norm_num)))
          hexp_U (Real.exp_pos _).le (by positivity)
    _ = 25088 * (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2))) := by ring
    _ ≤ 25088 * (Real.exp (1 / 2) * Real.exp (-(1 * ‖x‖))) := by gcongr
    _ = C_poly * Real.exp (-(1 * ‖x‖)) := by dsimp [C_poly]; ring

/-- `witnessDoubleWellG` is superexponential on `Euc(d)` for every `d`. -/
theorem isSuperexponential_witnessDoubleWellG {d : ℕ} :
    IsSuperexponential (witnessDoubleWellG (d := d)) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, 1, 1, (isMinOn_univ_iff.2 fun y ↦ ?_), one_pos, one_pos, fun x hx _ _ ↦ ?_⟩
    · rw [Subsingleton.elim y 0]
    · simp only [sub_zero, Subsingleton.elim x 0, norm_zero] at hx
      linarith
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let xStar : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hxStar_norm : ‖xStar‖ = 1 := by simp [xStar, EuclideanSpace.single, PiLp.norm_single]
    refine ⟨xStar, 1, 3, (isMinOn_univ_iff.2 fun y ↦ ?_), one_pos, by norm_num,
      fun x hx v hv ↦ ?_⟩
    · rw [witnessDoubleWellG_def, witnessDoubleWellG_def, hxStar_norm]
      simp [sq_nonneg]
    · rw [regSubdiff_eq_singleton_of_hasGradientAt (hasGradientAt_witnessDoubleWellG x),
        mem_singleton_iff] at hv
      subst hv
      have hx_ge : 2 < ‖x‖ := by
        have htri := norm_sub_le x xStar
        linarith
      have hnorm_sub : ‖x - xStar‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
        have htri := norm_sub_le x xStar
        linarith
      have hsq_ge : ‖x‖ ^ 2 - 1 ≥ (3 / 4 : ℝ) * ‖x‖ ^ 2 := by nlinarith
      have hin_ge : ⟪x, x - xStar⟫ ≥ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have hcs := abs_real_inner_le_norm x xStar
        have hle : ⟪x, xStar⟫ ≤ ‖x‖ := by
          calc ⟪x, xStar⟫ ≤ |⟪x, xStar⟫| := le_abs_self _
            _ ≤ ‖x‖ * ‖xStar‖ := hcs
            _ = ‖x‖ := by rw [hxStar_norm, mul_one]
        nlinarith
      have hinner_val : ⟪(4 * (‖x‖ ^ 2 - 1)) • x, x - xStar⟫ =
          4 * (‖x‖ ^ 2 - 1) * ⟪x, x - xStar⟫ := by
        rw [real_inner_smul_left]
      rw [hinner_val, one_mul]
      have hprod : (3 / 2 : ℝ) * ‖x‖ ^ 4 ≤ 4 * (‖x‖ ^ 2 - 1) * ⟪x, x - xStar⟫ := by
        have hnn1 : 0 ≤ (3 / 4 : ℝ) * ‖x‖ ^ 2 := by positivity
        have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
        have hm := mul_le_mul hsq_ge hin_ge hnn2 (by linarith)
        linarith
      have h4_ge : 4 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 := by nlinarith [sq_nonneg ‖x‖]
      have hsub_sq : ‖x - xStar‖ ^ 2 ≤ (9 / 4 : ℝ) * ‖x‖ ^ 2 := by
        calc ‖x - xStar‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2
          _ = (9 / 4 : ℝ) * ‖x‖ ^ 2 := by ring
      linarith

/-- Intended-domain instantiation of the main nonconvex DAZ theorems (`prop_ergodic1`,
`prop_erg_small_t`, `gibbsMeasure_lipschitz_tvDist`, `tendstoUniformlyOn_diffusionPotential`, and
`tendstoUniformlyOn_gradient_diffusionPotential`) on a genuinely nonconvex potential in
arbitrary positive dimension `0 < d`. -/
theorem witness_doubleWell_instantiates_main_theorems {d : ℕ} (hd : 0 < d) (x₀ : Euc(d))
    {K : Set (Euc(d))} (hK : IsCompact K) :
    ¬ ConvexOn ℝ Set.univ (witnessDoubleWellG (d := d)) ∧
    (∃ τMax > (0 : ℝ), ∀ τ ∈ Ioo (0 : ℝ) τMax,
      ∃ (piStat : Measure (Euc(d))) (xStar : Euc(d)),
        IsProbabilityMeasure piStat ∧
        (dazKernel (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) τ).Invariant piStat ∧
        (∀ pi' : Measure (Euc(d)), IsProbabilityMeasure pi' →
          (dazKernel (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) τ).Invariant pi' →
          pi' = piStat) ∧
        Integrable (fun y : Euc(d) ↦ Real.exp ‖y - xStar‖) piStat ∧
        ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ M0 > (0 : ℝ), ∀ (z₀ : Euc(d)) (k : ℕ),
          tvDist ((dazKernel (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) τ ^ k :
            Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac z₀) piStat ≤
            M0 * (1 + Real.exp ‖z₀ - xStar‖) * lam ^ k) ∧
    (∃ (τMax : ℝ) (piTau : ℝ → Measure (Euc(d))) (τBarFun : ℝ → ℝ) (NFun : ℝ → ℝ → ℕ),
      0 < τMax ∧
      (∀ ε > (0 : ℝ), 0 < τBarFun ε ∧ τBarFun ε ≤ τMax ∧
        ∀ τ ∈ Ioo (0 : ℝ) (τBarFun ε),
          tvDist (piTau τ)
            (gibbsMeasure (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8))) < ε ∧
          ∀ k : ℕ, NFun ε τ ≤ k →
            tvDist ((dazKernel (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) τ ^ k :
              Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀)
              (gibbsMeasure
                (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8))) < ε)) ∧
    (∀ s ∈ Set.Ico (0 : ℝ) (1 / 8), ∀ t ∈ Set.Ico (0 : ℝ) (1 / 8),
      tvDist (gibbsMeasure (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG s))
        (gibbsMeasure (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG t)) ≤
        ((∫ x, phiBound (witnessDoubleWellG (d := d)) (1 / 8) ‖x‖ ^ 2 *
            Real.exp (-dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8) x)) /
            (2 * gibbsNormalizer
              (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG 0))) *
          (1 + gibbsNormalizer
              (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG (1 / 8)) /
            gibbsNormalizer (dazPotential (witnessQuadF (d := d)) witnessDoubleWellG 0)) *
          |s - t|) ∧
    TendstoUniformlyOn (fun T x ↦ diffusionPotential (witnessDoubleWellG (d := d)) (1 / 8) T x)
      (moreauEnv (witnessDoubleWellG (d := d)) (1 / 8)) (𝓝[>] 0) K ∧
    TendstoUniformlyOn
      (fun T x ↦ gradient (diffusionPotential (witnessDoubleWellG (d := d)) (1 / 8) T) x)
      (gradient (moreauEnv (witnessDoubleWellG (d := d)) (1 / 8))) (𝓝[>] 0) K := by
  have hStand := standingPotential_witnessDoubleWell (d := d)
  have hAss := regularAssumptions_witnessDoubleWell (d := d)
  have hsG := isSuperexponential_witnessDoubleWellG (d := d)
  have hG_grad : ∀ x : Euc(d),
      HasGradientAt (witnessDoubleWellG (d := d)) (gradient (witnessDoubleWellG (d := d)) x) x :=
    fun x ↦ by
      rw [(hasGradientAt_witnessDoubleWellG x).gradient]
      exact hasGradientAt_witnessDoubleWellG x
  have h_erg := prop_ergodic1 hStand hAss (by norm_num : (0 : ℝ) < 1 / 8) (Or.inl hsG)
  have h_small := prop_erg_small_t hStand hAss (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1 / 4) (Or.inl hsG) x₀
  have h_tv := tendstoUniformlyOn_diffusionPotential (fun _ ↦ sq_nonneg _)
    (by norm_num : (0 : ℝ) < 1 / 8) hG_grad locallyLipschitz_gradient_witnessDoubleWellG hK
  have h_gr := tendstoUniformlyOn_gradient_diffusionPotential (by norm_num : (0 : ℝ) < 4)
    isWeaklyConvex_witnessDoubleWellG (fun _ ↦ sq_nonneg _) (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1 / 4) hG_grad locallyLipschitz_gradient_witnessDoubleWellG hK
  refine ⟨witnessDoubleWellG_not_convex hd, ?_, ?_, ?_, h_tv, h_gr⟩
  · rcases h_erg with ⟨τMax, hτMax, h_erg'⟩
    refine ⟨τMax, hτMax, fun τ hτ ↦ ?_⟩
    rcases h_erg' τ hτ with ⟨piStat, xStar, hprob, hinv, huniq, hint, lam, hlam, M0, hM0, hgeom⟩
    exact ⟨piStat, xStar, hprob, hinv, huniq, hint, lam, hlam, M0, hM0,
      fun z₀ k ↦ (hgeom z₀ k).2⟩
  · rcases h_small with ⟨τMax, piTau, τBarFun, NFun, hτMax, _, hε, _⟩
    exact ⟨τMax, piTau, τBarFun, NFun, hτMax, hε⟩
  · exact fun s hs t ht ↦ gibbsMeasure_lipschitz_tvDist hStand hAss hs ht

end DoubleWellWitness

/-! ### 2. Globally Lipschitz-Gradient Nonconvex Witness (`prop:zero_temp_TV`) -/

section LipschitzGradWitness

/-- Nonconvex potential `G x = ‖x‖ ^ 2 / 2 + 4 / (1 + ‖x‖ ^ 2)` with globally Lipschitz
gradient and convexity outside `B_4(0)`. -/
def witnessLipschitzGradG {d : ℕ} (x : Euc(d)) : ℝ := ‖x‖ ^ 2 / 2 + 4 / (1 + ‖x‖ ^ 2)

theorem witnessLipschitzGradG_def {d : ℕ} (x : Euc(d)) :
    witnessLipschitzGradG x = ‖x‖ ^ 2 / 2 + 4 / (1 + ‖x‖ ^ 2) := by
  unfold witnessLipschitzGradG; rfl

/-- `witnessLipschitzGradG` is nonconvex for every `0 < d`. -/
theorem witnessLipschitzGradG_not_convex {d : ℕ} (hd : 0 < d) :
    ¬ ConvexOn ℝ Set.univ (witnessLipschitzGradG (d := d)) := by
  intro hc
  let e0 : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have hmid : (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • (-e0) = 0 := by rw [smul_neg, add_neg_cancel]
  have hineq := hc.2 (mem_univ e0) (mem_univ (-e0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  simp only [witnessLipschitzGradG_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, div_one, zero_add, norm_neg, he0_norm, one_pow,
    smul_eq_mul] at hineq
  norm_num at hineq

/-- Exact Fréchet gradient of `witnessLipschitzGradG`: `(1 - 8 / (1 + ‖x‖ ^ 2) ^ 2) • x`. -/
theorem hasGradientAt_witnessLipschitzGradG {d : ℕ} (x : Euc(d)) :
    HasGradientAt witnessLipschitzGradG ((1 - 8 / (1 + ‖x‖ ^ 2) ^ 2) • x) x := by
  have hnorm_fd : HasFDerivAt (fun y : Euc(d) ↦ ‖y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x :=
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_witnessQuadF x)
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun r : ℝ ↦ r / 2 + 4 / (1 + r))
      (1 / 2 + (0 * (1 + ‖x‖ ^ 2) - 4 * 1) / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    refine ((hasDerivAt_id (‖x‖ ^ 2)).div_const 2).add ?_
    exact (hasDerivAt_const _ (4 : ℝ)).div ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1) hden
  have hcomp := hd1.comp_hasFDerivAt x hnorm_fd
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left,
    InnerProductSpace.toDual_apply_apply]
  field_simp; ring

/-- Global `41`-Lipschitz continuity of `gradient witnessLipschitzGradG`. -/
theorem lipschitzWith_gradient_witnessLipschitzGradG {d : ℕ} :
    LipschitzWith 41 (gradient (witnessLipschitzGradG (d := d))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, (hasGradientAt_witnessLipschitzGradG x).gradient,
    (hasGradientAt_witnessLipschitzGradG y).gradient]
  let a : ℝ := 1 + ‖x‖ ^ 2
  let b : ℝ := 1 + ‖y‖ ^ 2
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [sq_nonneg ‖x‖]
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [sq_nonneg ‖y‖]
  let k : Euc(d) → Euc(d) := fun w ↦ (8 / (1 + ‖w‖ ^ 2) ^ 2) • w
  have hrew : (1 - 8 / a ^ 2) • x - (1 - 8 / b ^ 2) • y = (x - y) - (k x - k y) := by
    dsimp [k, a, b]; module
  have hksplit : k x - k y = (8 / a ^ 2) • (x - y) + (8 / a ^ 2 - 8 / b ^ 2) • y := by
    dsimp [k, a, b]; module
  have h1 : ‖(8 / a ^ 2) • (x - y)‖ ≤ 8 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have ha_sq : 1 ≤ a ^ 2 := by nlinarith
    have hdiv : 8 / a ^ 2 ≤ 8 := div_le_self (by norm_num) ha_sq
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have h2 : ‖(8 / a ^ 2 - 8 / b ^ 2) • y‖ ≤ 32 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : 8 / a ^ 2 - 8 / b ^ 2 =
        8 * (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) * (a + b) / (a ^ 2 * b ^ 2) := by
      dsimp [a, b]; field_simp; ring
    have habs_diff : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    have hx_le_a : ‖x‖ ≤ a := by dsimp [a]; nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    have hy_le_b : ‖y‖ ≤ b := by dsimp [b]; nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
    have hy2_le_b : ‖y‖ ^ 2 ≤ b := by dsimp [b]; linarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have ha2b : a ^ 2 * b ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
    have hab2 : a * b ^ 2 ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg b)
    have hba2 : b ^ 2 ≤ a ^ 2 * b ^ 2 := by nlinarith [sq_nonneg b]
    have hba : a * b ≤ a ^ 2 * b ^ 2 := by nlinarith [mul_le_mul ha1 hb1 zero_le_one (by linarith)]
    have hnum : (‖y‖ + ‖x‖) * (a + b) * ‖y‖ ≤ 4 * (a ^ 2 * b ^ 2) := by
      have ht1 : ‖y‖ ^ 2 * a ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hy2_le_b (by linarith)).trans (by linarith [hba])
      have ht2 : ‖y‖ ^ 2 * b ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hy2_le_b (by linarith)).trans (by linarith [hba2])
      have hxy_le : ‖x‖ * ‖y‖ ≤ a * b :=
        mul_le_mul hx_le_a hy_le_b (norm_nonneg _) (by linarith)
      have ht3 : ‖x‖ * ‖y‖ * a ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hxy_le (by linarith)).trans (by linarith [ha2b])
      have ht4 : ‖x‖ * ‖y‖ * b ≤ a ^ 2 * b ^ 2 :=
        (mul_le_mul_of_nonneg_right hxy_le (by linarith)).trans (by linarith [hab2])
      nlinarith
    have hden_pos : 0 < a ^ 2 * b ^ 2 := by positivity
    rw [hdiff, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity : 0 ≤ ‖y‖ + ‖x‖),
      abs_of_nonneg (by positivity : 0 ≤ a + b)]
    calc 8 * |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) * (a + b) / (a ^ 2 * b ^ 2) * ‖y‖
        = 8 * |‖y‖ - ‖x‖| * ((‖y‖ + ‖x‖) * (a + b) * ‖y‖) / (a ^ 2 * b ^ 2) := by ring
      _ ≤ 8 * ‖x - y‖ * (4 * (a ^ 2 * b ^ 2)) / (a ^ 2 * b ^ 2) := by gcongr
      _ = 32 * ‖x - y‖ := by field_simp; ring
  have hk_bd : ‖k x - k y‖ ≤ 40 * ‖x - y‖ := by
    rw [hksplit]
    exact (norm_add_le _ _).trans (by linarith)
  rw [hrew]
  calc ‖(x - y) - (k x - k y)‖ ≤ ‖x - y‖ + ‖k x - k y‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + 40 * ‖x - y‖ := add_le_add le_rfl hk_bd
    _ = 41 * ‖x - y‖ := by ring

/-- `witnessLipschitzGradG` is convex outside `B_4(0)`. -/
theorem convexOutsideBall_witnessLipschitzGradG {d : ℕ} :
    ConvexOutsideBall 4 (witnessLipschitzGradG (d := d)) := by
  intro x y hx hy a b ha hb hab
  let z : Euc(d) := a • x + b • y
  have hGx : 8 ≤ witnessLipschitzGradG x := by
    rw [witnessLipschitzGradG_def]
    have h1 : 8 ≤ ‖x‖ ^ 2 / 2 := by nlinarith
    have h2 : 0 ≤ 4 / (1 + ‖x‖ ^ 2) := by positivity
    linarith
  have hGy : 8 ≤ witnessLipschitzGradG y := by
    rw [witnessLipschitzGradG_def]
    have h1 : 8 ≤ ‖y‖ ^ 2 / 2 := by nlinarith
    have h2 : 0 ≤ 4 / (1 + ‖y‖ ^ 2) := by positivity
    linarith
  by_cases hz : ‖z‖ ≤ 2
  · have hGz : witnessLipschitzGradG z ≤ 6 := by
      rw [witnessLipschitzGradG_def]
      have h1 : ‖z‖ ^ 2 / 2 ≤ 2 := by nlinarith [norm_nonneg z]
      have h2 : 4 / (1 + ‖z‖ ^ 2) ≤ 4 := div_le_self (by norm_num) (by linarith [sq_nonneg ‖z‖])
      linarith
    have havg : 8 ≤ a * witnessLipschitzGradG x + b * witnessLipschitzGradG y := by
      nlinarith [mul_le_mul_of_nonneg_left hGx ha, mul_le_mul_of_nonneg_left hGy hb]
    linarith
  · push Not at hz
    let h : ℝ → ℝ := fun r ↦ r ^ 2 / 2 + 4 / (1 + r ^ 2)
    let h' : ℝ → ℝ := fun r ↦ r - 8 * r / (1 + r ^ 2) ^ 2
    let h'' : ℝ → ℝ := fun r ↦ 1 + 8 * (3 * r ^ 2 - 1) / (1 + r ^ 2) ^ 3
    have hd1 : ∀ r : ℝ, HasDerivAt h (h' r) r := fun r ↦ by
      have hden : 1 + r ^ 2 ≠ 0 := by positivity
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
      have hdiv : HasDerivAt (fun u : ℝ ↦ 4 / (1 + u ^ 2))
          ((0 * (1 + r ^ 2) - 4 * (2 * r)) / (1 + r ^ 2) ^ 2) r :=
        (hasDerivAt_const r (4 : ℝ)).div hsub hden
      have hleft : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) r r := by
        simpa [pow_one] using ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by simp [pow_one])
      refine (hleft.add hdiv).congr_deriv ?_
      dsimp [h']; ring
    have hd2 : ∀ r : ℝ, HasDerivAt h' (h'' r) r := fun r ↦ by
      have hden : (1 + r ^ 2) ^ 2 ≠ 0 := by positivity
      have hsub : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) ^ 2)
          (2 * (1 + r ^ 2) * (2 * r)) r := by
        have hbase : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
        have hsq : (fun u : ℝ ↦ (1 + u ^ 2) ^ 2) = fun u ↦ (1 + u ^ 2) * (1 + u ^ 2) :=
          funext fun u ↦ sq (1 + u ^ 2)
        rw [hsq]
        exact (hbase.mul hbase).congr_deriv (by ring)
      have hnum : HasDerivAt (fun u : ℝ ↦ 8 * u) 8 r := by
        simpa using (hasDerivAt_id r).const_mul (8 : ℝ)
      have hdiv := hnum.div hsub hden
      refine ((hasDerivAt_id r).sub hdiv).congr_deriv ?_
      dsimp [h'']; field_simp; ring
    have hcont_h : Continuous h :=
      ((continuous_pow 2).div_const 2).add
        (continuous_const.div (by fun_prop) fun r ↦ by positivity)
    have hderiv_eq : deriv h = h' := funext fun r ↦ (hd1 r).deriv
    have hmono_h : MonotoneOn h (Set.Ici 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 2) hcont_h.continuousOn
        (Differentiable.differentiableOn fun r ↦ (hd1 r).differentiableAt) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      have hr2 : 2 < r := hr
      rw [hderiv_eq]
      dsimp [h']
      have hden : 0 < (1 + r ^ 2) ^ 2 := by positivity
      have hbig : 8 * r ≤ r * (1 + r ^ 2) ^ 2 := by nlinarith
      rw [sub_nonneg, div_le_iff₀ hden]
      linarith
    have hconv_h : ConvexOn ℝ (Set.Ici 2) h := by
      refine convexOn_of_deriv2_nonneg (convex_Ici 2) hcont_h.continuousOn
        (Differentiable.differentiableOn fun r ↦ (hd1 r).differentiableAt)
        (Differentiable.differentiableOn fun r ↦ hderiv_eq ▸ (hd2 r).differentiableAt)
        fun r hr ↦ ?_
      rw [interior_Ici] at hr
      have hr2 : 2 < r := hr
      change 0 ≤ deriv (deriv h) r
      rw [hderiv_eq, (hd2 r).deriv]
      dsimp [h'']
      have hnum : 0 ≤ 3 * r ^ 2 - 1 := by nlinarith
      have hden : 0 < (1 + r ^ 2) ^ 3 := by positivity
      positivity
    let u : ℝ := a * ‖x‖ + b * ‖y‖
    have hzn_le : ‖z‖ ≤ u := by
      calc ‖z‖ = ‖a • x + b • y‖ := rfl
        _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hu_mem : u ∈ Set.Ici (2 : ℝ) := by
      change 2 ≤ a * ‖x‖ + b * ‖y‖
      nlinarith
    have hmono_z := hmono_h (show (2 : ℝ) ≤ ‖z‖ by linarith) hu_mem hzn_le
    have hconv_u := hconv_h.2 (show (2 : ℝ) ≤ ‖x‖ by linarith) (show (2 : ℝ) ≤ ‖y‖ by linarith)
      ha hb hab
    exact hmono_z.trans hconv_u

/-- `(0, witnessLipschitzGradG)` satisfies `StandingPotential`. -/
theorem standingPotential_witnessLipschitzGradG {d : ℕ} :
    StandingPotential (0 : Euc(d) → ℝ) witnessLipschitzGradG := by
  refine ⟨fun _ ↦ le_rfl, fun x ↦ by rw [witnessLipschitzGradG_def]; positivity, ?_⟩
  have hdom := (TauCeti.integrable_exp_neg_mul_norm (E := Euc(d)) volume one_pos).const_mul
    (Real.exp (1 / 2))
  have hmeas : AEStronglyMeasurable
      (fun x : Euc(d) ↦ Real.exp (-((0 : Euc(d) → ℝ) x + witnessLipschitzGradG x))) volume := by
    have hcont : Continuous
        (fun x : Euc(d) ↦ Real.exp (-((0 : Euc(d) → ℝ) x + witnessLipschitzGradG x))) := by
      change Continuous (fun x : Euc(d) ↦ Real.exp (-(0 + (‖x‖ ^ 2 / 2 + 4 / (1 + ‖x‖ ^ 2)))))
      have hdiv : Continuous (fun x : Euc(d) ↦ 4 / (1 + ‖x‖ ^ 2)) :=
        continuous_const.div (by fun_prop) fun x ↦ by positivity
      exact Real.continuous_exp.comp
        (continuous_const.add (((continuous_norm.pow 2).div_const 2).add hdiv)).neg
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.zero_apply, zero_add]
  have h1 : ‖x‖ - 1 / 2 ≤ witnessLipschitzGradG x := by
    rw [witnessLipschitzGradG_def]
    have hdiv : 0 ≤ 4 / (1 + ‖x‖ ^ 2) := by positivity
    nlinarith [sq_nonneg (‖x‖ - 1)]
  calc Real.exp (-witnessLipschitzGradG x)
      ≤ Real.exp (1 / 2 - ‖x‖) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 2) * Real.exp (-(1 * ‖x‖)) := by rw [← Real.exp_add]; congr 1; ring

/-- Intended-domain nonconvex instantiation of `prop:zero_temp_TV`
(`tendsto_tvDist_diffusionGibbsMeasure`) for every `t > 0` and `0 < d`. -/
theorem witness_zeroTempTV_nonconvex {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    ¬ ConvexOn ℝ Set.univ (witnessLipschitzGradG (d := d)) ∧
    Tendsto (fun T ↦ tvDist (diffusionGibbsMeasure (witnessLipschitzGradG (d := d)) t T)
        (gibbsMeasure (moreauEnv (witnessLipschitzGradG (d := d)) t)))
      (𝓝[>] 0) (𝓝 0) :=
  ⟨witnessLipschitzGradG_not_convex hd,
    tendsto_tvDist_diffusionGibbsMeasure standingPotential_witnessLipschitzGradG
      (fun x ↦ by
        rw [(hasGradientAt_witnessLipschitzGradG x).gradient]
        exact hasGradientAt_witnessLipschitzGradG x)
      lipschitzWith_gradient_witnessLipschitzGradG
      (by norm_num) convexOutsideBall_witnessLipschitzGradG ht⟩

end LipschitzGradWitness

end Papers.arxiv_2503_22258
