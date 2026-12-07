/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "A note on the
   Cucker-Smale model with time delay and communication failures", arXiv:2501.17743v2,
   https://arxiv.org/abs/2501.17743, DOI: https://doi.org/10.1007/s40574-025-00495-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2501_17743.DistributedDelay
public import Papers.arxiv_2501_17743.Existence
public import Papers.arxiv_2501_17743.PointwiseDelay

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Cucker-Smale Systems Under Communication Failures: Concrete Witnesses

Non-degenerate planar three-agent ($N = 3, d = 2$) flocking witnesses featuring a non-monotone
Lipschitz influence function and periodic full-interval communication blackouts for both the
pointwise-delayed and distributed-delayed Cucker-Smale models.

## Main declarations

* `Papers.arxiv_2501_17743.witnessInfluence`,
  `Papers.arxiv_2501_17743.not_antitoneOn_witnessInfluence`,
  `Papers.arxiv_2501_17743.not_monotoneOn_witnessInfluence`,
  `Papers.arxiv_2501_17743.lipschitzWith_witnessInfluence`,
  `Papers.arxiv_2501_17743.tendsto_integral_runningMin_witnessInfluence`: influence
  $\psi(r) = (2 + \sin r) / \sqrt{1 + r^2}$ that is positive, bounded, Lipschitz, non-monotone on
  $[0, +\infty)$, and has divergent running-minimum integral.
* `Papers.arxiv_2501_17743.witnessBlackoutWeight`,
  `Papers.arxiv_2501_17743.witnessBlackoutWeight_eq_zero_on_Ico`,
  `Papers.arxiv_2501_17743.witnessBlackoutWeight_eq_one_on_Ico`,
  `Papers.arxiv_2501_17743.isPersistentlyExcited_witnessBlackoutWeight`: periodic ON/OFF blackout
  weight.
* `Papers.arxiv_2501_17743.witnessInitPos`, `Papers.arxiv_2501_17743.witnessInitVel`,
  `Papers.arxiv_2501_17743.exists_nontrivial_pointwise_flocking_witness`,
  `Papers.arxiv_2501_17743.exists_nontrivial_distributed_flocking_witness`: non-collinear $N = 3,
  d = 2$
  initial histories on $[-1, 0]$ and end-to-end blackout flocking witnesses for both models.

## Source correspondence

* `main.tex` (`arXiv:2501.17743v2`): Section 2 (Definition 2.1
  `\label{unflock}`, Theorem 2.1 `\label{uf}`, Remark 2.2) and Section 4 (Theorem 4.9).
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_17743


/-! ### Section 2: Concrete non-monotone Lipschitz influence function -/

section WitnessInfluence

/-- Concrete positive, bounded, globally Lipschitz, non-monotone influence function
$\psi(r) = (2 + \sin r) / \sqrt{1 + r^2}$ with divergent running-minimum integral. -/
noncomputable def witnessInfluence (r : ℝ) : ℝ := (2 + Real.sin r) / Real.sqrt (1 + r ^ 2)

theorem witnessInfluence_def (r : ℝ) :
    witnessInfluence r = (2 + Real.sin r) / Real.sqrt (1 + r ^ 2) := by rfl

@[simp, grind =] theorem witnessInfluence_apply (r : ℝ) :
    witnessInfluence r = (2 + Real.sin r) / Real.sqrt (1 + r ^ 2) := by rfl

/-- Continuity of `witnessInfluence` on `ℝ`. -/
theorem continuous_witnessInfluence : Continuous witnessInfluence :=
  (continuous_const.add Real.continuous_sin).div
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
    fun r ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Strict positivity `0 < witnessInfluence r` for all `r : ℝ`. -/
theorem witnessInfluence_pos (r : ℝ) : 0 < witnessInfluence r :=
  div_pos (by linarith [Real.neg_one_le_sin r]) (Real.sqrt_pos.mpr (by positivity))

private lemma witnessInfluence_le_three_div_sqrt (r : ℝ) :
    witnessInfluence r ≤ 3 / Real.sqrt (1 + r ^ 2) :=
  div_le_div_of_nonneg_right (by linarith [Real.sin_le_one r]) (Real.sqrt_nonneg _)

private lemma one_le_sqrt_one_add_sq (r : ℝ) : 1 ≤ Real.sqrt (1 + r ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])

private lemma witnessInfluence_le_three (r : ℝ) : witnessInfluence r ≤ 3 :=
  (witnessInfluence_le_three_div_sqrt r).trans
    (div_le_self (by norm_num) (one_le_sqrt_one_add_sq r))

private lemma inv_one_add_le_witnessInfluence {r : ℝ} (hr : 0 ≤ r) :
    (1 + r)⁻¹ ≤ witnessInfluence r :=
  ((one_div (1 + r)).symm ▸ one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)).trans
      (div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_sin r]) (Real.sqrt_nonneg _))

/-- Boundedness of the range of `witnessInfluence`. -/
theorem isBounded_range_witnessInfluence : Bornology.IsBounded (Set.range witnessInfluence) :=
  (isCompact_Icc (a := (0 : ℝ)) (b := 3)).isBounded.subset fun _ ⟨r, hr⟩ ↦
    hr ▸ ⟨(witnessInfluence_pos r).le, witnessInfluence_le_three r⟩

/-- Decay `witnessInfluence r → 0` as `r → +∞`. -/
theorem tendsto_witnessInfluence_atTop : Tendsto witnessInfluence atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun r ↦ (witnessInfluence_pos r).le) ?_
    ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
  have hr_le : r ≤ Real.sqrt (1 + r ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  exact (witnessInfluence_le_three_div_sqrt r).trans
    (div_le_div_of_nonneg_left (by norm_num) hr hr_le)

/-- `witnessInfluence` is not antitone on `[0, +∞)`. -/
theorem not_antitoneOn_witnessInfluence : ¬ AntitoneOn witnessInfluence (Ici 0) := by
  intro hanti
  have hle := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 / 2 : ℝ) ∈ Ici 0) (by norm_num)
  have h0 : witnessInfluence 0 = 2 := by simp [witnessInfluence_apply]
  have hsin : 23 / 48 < Real.sin (1 / 2) := by
    linarith [Real.sin_gt_sub_cube (x := (1 / 2 : ℝ)) (by norm_num)]
  have hsqrt5 : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) < 119 / 96 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt : 2 < witnessInfluence (1 / 2) := by
    rw [witnessInfluence_apply, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
  linarith

/-- `witnessInfluence` is not monotone on `[0, +∞)`. -/
theorem not_monotoneOn_witnessInfluence : ¬ MonotoneOn witnessInfluence (Ici 0) := by
  intro hmono
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) (by norm_num : (3 : ℝ) ∈ Ici 0) (by norm_num)
  have h0 : witnessInfluence 0 = 2 := by simp [witnessInfluence_apply]
  have hlt : witnessInfluence 3 < 1 := (witnessInfluence_le_three_div_sqrt 3).trans_lt
    ((div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr
      (by rw [Real.lt_sqrt (by norm_num)]; norm_num))
  linarith

/-- Global Lipschitz continuity of `witnessInfluence` with Lipschitz constant `4`. -/
theorem lipschitzWith_witnessInfluence : LipschitzWith 4 witnessInfluence := by
  let invSqrt : ℝ → ℝ := fun r ↦ (Real.sqrt (1 + r ^ 2))⁻¹
  have hderiv : ∀ r : ℝ, HasDerivAt invSqrt
      (-(r / Real.sqrt (1 + r ^ 2)) / (Real.sqrt (1 + r ^ 2)) ^ 2) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
        (r / Real.sqrt (1 + r ^ 2)) r := by
      refine (h1.sqrt (by positivity)).congr_deriv ?_
      have hne : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    exact h2.inv (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlip_inv : LipschitzWith 1 invSqrt := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hderiv r).differentiableAt) fun r ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hderiv r).deriv, Real.norm_eq_abs,
      abs_div, abs_neg, abs_div, Real.sq_sqrt (by positivity),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + r ^ 2),
      div_le_one (by positivity), div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hr_le : |r| ≤ Real.sqrt (1 + r ^ 2) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    nlinarith [Real.sqrt_nonneg (1 + r ^ 2), sq_nonneg r]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, witnessInfluence_apply, witnessInfluence_apply,
    div_eq_mul_inv, div_eq_mul_inv]
  change |(2 + Real.sin x) * invSqrt x - (2 + Real.sin y) * invSqrt y| ≤ 4 * |x - y|
  have hsplit : (2 + Real.sin x) * invSqrt x - (2 + Real.sin y) * invSqrt y =
      (Real.sin x - Real.sin y) * invSqrt x + (2 + Real.sin y) * (invSqrt x - invSqrt y) := by
    ring
  have hsin_lip : |Real.sin x - Real.sin y| ≤ |x - y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  have hinv_lip : |invSqrt x - invSqrt y| ≤ |x - y| := by
    simpa [Real.dist_eq] using hlip_inv.dist_le_mul x y
  have hinv_le1 : |invSqrt x| ≤ 1 := by
    dsimp only [invSqrt]; rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (one_le_sqrt_one_add_sq x)
  have h2sin_le3 : |2 + Real.sin y| ≤ 3 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_sin y], by linarith [Real.sin_le_one y]⟩
  refine ((hsplit ▸ abs_add_le _ _).trans ?_).trans_eq (by ring : |x - y| * 1 + 3 * |x - y| = _)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hsin_lip hinv_le1 (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul h2sin_le3 hinv_lip (abs_nonneg _) (by norm_num))

/-- Divergence `∫ x in 0..R, runningMin witnessInfluence x → +∞` as `R → +∞`. -/
theorem tendsto_integral_runningMin_witnessInfluence :
    Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin witnessInfluence x) atTop atTop := by
  have hlog_atTop : Tendsto (fun R : ℝ ↦ Real.log (1 + R)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlog_atTop
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hinv_int : IntervalIntegrable (fun x : ℝ ↦ (1 + x)⁻¹) volume 0 R :=
    (((continuous_const.add continuous_id).continuousOn.inv₀ fun x hx ↦ by
      rw [uIcc_of_le hR] at hx
      dsimp only [Pi.add_apply, id_eq]; linarith [hx.1])).intervalIntegrable
  have hrmin_int : IntervalIntegrable (runningMin witnessInfluence) volume 0 R :=
    ((continuousOn_runningMin continuous_witnessInfluence).mono
      (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hlog_eq : Real.log (1 + R) = ∫ x in (0 : ℝ)..R, (1 + x)⁻¹ := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x := fun x hx ↦ by
      rw [uIcc_of_le hR] at hx
      have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_int, add_zero, Real.log_one,
      sub_zero]
  rw [hlog_eq]
  refine intervalIntegral.integral_mono_on hR hinv_int hrmin_int fun x hx ↦ ?_
  obtain ⟨r, hr, heq⟩ := exists_mem_Icc_runningMin_eq continuous_witnessInfluence hx.1
  rw [heq]
  exact (inv_anti₀ (by linarith [hr.1]) (by linarith [hr.2])).trans
    (inv_one_add_le_witnessInfluence hr.1)

end WitnessInfluence

/-! ### Section 3: Concrete intermittent ON/OFF blackout communication weight -/

section WitnessBlackoutWeight

/-- Periodic intermittent ON/OFF communication weight equal to `0` on `[2k, 2k + 1)` and `1` on
`[2k + 1, 2k + 2)` for `t ≥ 0`. -/
noncomputable def witnessBlackoutWeight (t : ℝ) : ℝ := if ⌊t⌋₊ % 2 = 1 then 1 else 0

theorem witnessBlackoutWeight_def (t : ℝ) :
    witnessBlackoutWeight t = if ⌊t⌋₊ % 2 = 1 then 1 else 0 := by rfl

@[simp, grind =] theorem witnessBlackoutWeight_apply (t : ℝ) :
    witnessBlackoutWeight t = if ⌊t⌋₊ % 2 = 1 then 1 else 0 := by rfl

/-- Full-interval communication failure `witnessBlackoutWeight t = 0` on `[0, 1)`. -/
theorem witnessBlackoutWeight_eq_zero_on_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    witnessBlackoutWeight t = 0 := by
  rw [witnessBlackoutWeight_apply, Nat.floor_eq_zero.mpr ht.2]; norm_num

/-- Active unit communication weight `witnessBlackoutWeight t = 1` on `[1, 2)`. -/
theorem witnessBlackoutWeight_eq_one_on_Ico {t : ℝ} (ht : t ∈ Ico (1 : ℝ) 2) :
    witnessBlackoutWeight t = 1 := by
  rw [witnessBlackoutWeight_apply, show ⌊t⌋₊ = 1 from (Nat.floor_eq_iff (by linarith [ht.1])).mpr
    ⟨by norm_num [ht.1], by norm_num [ht.2]⟩]; norm_num

/-- Almost-everywhere strong measurability of `witnessBlackoutWeight` on `[0, +∞)`. -/
theorem aestronglyMeasurable_witnessBlackoutWeight :
    AEStronglyMeasurable witnessBlackoutWeight (volume.restrict (Ici 0)) :=
  ((measurable_of_countable (fun n : ℕ ↦ if n % 2 = 1 then (1 : ℝ) else 0)).comp
    Nat.measurable_floor).aestronglyMeasurable

/-- Range bound `witnessBlackoutWeight t ∈ [0, 1]` for all `t : ℝ`. -/
theorem witnessBlackoutWeight_mem_Icc (t : ℝ) : witnessBlackoutWeight t ∈ Icc 0 1 := by
  rw [witnessBlackoutWeight_apply]; split_ifs <;> constructor <;> norm_num

/-- Persistence Excitation `IsPersistentlyExcited 1 3 1 witnessBlackoutWeight` with delay bound
`τ_bar = 1`, horizon `T = 3`, and excitation threshold `α_tilde = 1`. -/
theorem isPersistentlyExcited_witnessBlackoutWeight :
    IsPersistentlyExcited 1 3 1 witnessBlackoutWeight := by
  rw [isPersistentlyExcited_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_⟩
  set n : ℕ := ⌊t⌋₊
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  obtain ⟨m, hm_odd, htm, hm_le⟩ : ∃ m : ℕ, m % 2 = 1 ∧ t ≤ (m : ℝ) ∧ (m : ℝ) + 1 ≤ t + 3 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨n + 1, by omega, by push_cast; linarith, by push_cast; linarith⟩
    · refine ⟨n + 2, by omega, by push_cast; linarith, by push_cast; linarith⟩
  have hint_t : IntegrableOn witnessBlackoutWeight (Ioc t (t + 3)) :=
    (integrableOn_of_weight aestronglyMeasurable_witnessBlackoutWeight
      (fun s _ ↦ witnessBlackoutWeight_mem_Icc s) ht (b := t + 3)).mono_set Ioc_subset_Icc_self
  have hmono : (∫ s in (m : ℝ)..((m : ℝ) + 1), witnessBlackoutWeight s) ≤
      ∫ s in t..(t + 3), witnessBlackoutWeight s := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hint_t
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s _ ↦ (witnessBlackoutWeight_mem_Icc s).1)
      (Eventually.of_forall (Ioc_subset_Ioc htm hm_le))
  have hcongr : ∀ᵐ s, s ∈ uIoc (m : ℝ) ((m : ℝ) + 1) → witnessBlackoutWeight s = 1 := by
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ (m : ℝ) + 1 by simp [ae_iff, measure_singleton]]
      with s hs_ne hs_mem
    rw [uIoc_of_le (by linarith)] at hs_mem
    have hfl : ⌊s⌋₊ = m := (Nat.floor_eq_iff (by linarith [ht, htm, hs_mem.1])).mpr
      ⟨hs_mem.1.le, hs_mem.2.lt_of_ne hs_ne⟩
    simp only [witnessBlackoutWeight_apply, hfl, hm_odd, ↓reduceIte]
  have hone : (∫ s in (m : ℝ)..((m : ℝ) + 1), witnessBlackoutWeight s) = 1 := by
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]; simp
  linarith

end WitnessBlackoutWeight

/-! ### Section 4: Non-collinear $N = 3, d = 2$ initial histories and flocking witnesses -/

section PlanarWitnesses

/-- Non-collinear three-agent planar initial position history on `[-1, 0]`:
`x₀ 0 s = s • e₀`, `x₀ 1 s = e₀`, `x₀ 2 s = e₁`. -/
noncomputable def witnessInitPos : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun s ↦ s • EuclideanSpace.single 0 1,
    fun _ ↦ EuclideanSpace.single 0 1,
    fun _ ↦ EuclideanSpace.single 1 1]

/-- Non-collinear three-agent planar initial velocity history on `[-1, 0]`:
`v₀ 0 s = s • e₁`, `v₀ 1 s = e₀`, `v₀ 2 s = e₁`. -/
noncomputable def witnessInitVel : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun s ↦ s • EuclideanSpace.single 1 1,
    fun _ ↦ EuclideanSpace.single 0 1,
    fun _ ↦ EuclideanSpace.single 1 1]

theorem witnessInitPos_def : witnessInitPos = ![fun s ↦ s • EuclideanSpace.single 0 1,
    fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ EuclideanSpace.single 1 1] := by rfl
theorem witnessInitVel_def : witnessInitVel = ![fun s ↦ s • EuclideanSpace.single 1 1,
    fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ EuclideanSpace.single 1 1] := by rfl
@[simp, grind =] theorem witnessInitPos_zero (s : ℝ) :
    witnessInitPos 0 s = s • EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem witnessInitPos_one (s : ℝ) :
    witnessInitPos 1 s = EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem witnessInitPos_two (s : ℝ) :
    witnessInitPos 2 s = EuclideanSpace.single 1 1 := by rfl
@[simp, grind =] theorem witnessInitVel_zero (s : ℝ) :
    witnessInitVel 0 s = s • EuclideanSpace.single 1 1 := by rfl
@[simp, grind =] theorem witnessInitVel_one (s : ℝ) :
    witnessInitVel 1 s = EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem witnessInitVel_two (s : ℝ) :
    witnessInitVel 2 s = EuclideanSpace.single 1 1 := by rfl

/-- Continuity of each agent's initial position history `witnessInitPos i` on `[-1, 0]`. -/
theorem continuousOn_witnessInitPos (i : Fin 3) :
    ContinuousOn (witnessInitPos i) (Icc (-1) 0) := by
  fin_cases i <;>
    first | exact (continuous_id.smul continuous_const).continuousOn | exact continuousOn_const

/-- Continuity of each agent's initial velocity history `witnessInitVel i` on `[-1, 0]`. -/
theorem continuousOn_witnessInitVel (i : Fin 3) :
    ContinuousOn (witnessInitVel i) (Icc (-1) 0) := by
  fin_cases i <;>
    first | exact (continuous_id.smul continuous_const).continuousOn | exact continuousOn_const

/-- Strictly positive initial position diameter `0 < posDiam witnessInitPos 0`. -/
theorem posDiam_witnessInitPos_zero_pos : 0 < posDiam witnessInitPos 0 := by
  linarith [norm_sub_le_posDiam witnessInitPos 0 1 0,
    show ‖witnessInitPos 1 0 - witnessInitPos 0 0‖ = 1 by simp]

/-- Strictly positive initial position oscillation `0 < initPosOsc witnessInitPos 1`. -/
theorem initPosOsc_witnessInitPos_pos : 0 < initPosOsc witnessInitPos 1 := by
  linarith [norm_sub_le_initPosOsc_mem continuousOn_witnessInitPos (i := 0)
    (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num) (show (-1 : ℝ) ∈ Icc (-1) 0 by norm_num),
    show ‖witnessInitPos 0 0 - witnessInitPos 0 (-1)‖ = 1 by simp]

/-- Strictly positive initial velocity supremum `0 < initVelSup witnessInitVel 1`. -/
theorem initVelSup_witnessInitVel_pos : 0 < initVelSup witnessInitVel 1 := by
  linarith [norm_le_initVelSup_mem continuousOn_witnessInitVel (i := 1)
    (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num), show ‖witnessInitVel 1 0‖ = 1 by simp]

/-- Strictly positive initial window velocity diameter `0 < genVelDiam witnessInitVel 1 3 0`. -/
theorem genVelDiam_witnessInitVel_pos : 0 < genVelDiam witnessInitVel 1 3 0 := by
  have hcont : ∀ i, ContinuousOn (witnessInitVel i)
      (Icc (((0 : ℕ) : ℝ) * 3 - 1) (((0 : ℕ) : ℝ) * 3)) := by
    simpa using continuousOn_witnessInitVel
  have hmem : (0 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) * 3 - 1) (((0 : ℕ) : ℝ) * 3) := by norm_num
  linarith [norm_sub_le_genVelDiam_mem hcont (i := 1) (j := 0) hmem hmem,
    show ‖witnessInitVel 1 0 - witnessInitVel 0 0‖ = 1 by simp]

private lemma posDiam_and_genVelDiam_pos_of_witnessInit
    {x v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hinit : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 0, x i s = witnessInitPos i s ∧ v i s = witnessInitVel i s) :
    0 < posDiam x 0 ∧ 0 < genVelDiam v 1 3 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by norm_num
  refine ⟨?_, ?_⟩
  · have hle := norm_sub_le_posDiam x 0 1 0
    rw [(hinit 1 0 h0_mem).1, (hinit 0 0 h0_mem).1] at hle
    linarith [posDiam_witnessInitPos_zero_pos, show ‖witnessInitPos 1 0 - witnessInitPos 0 0‖ = 1 by
      simp]
  · have hv_cont : ∀ i, ContinuousOn (v i)
        (Icc (((0 : ℕ) : ℝ) * 3 - 1) (((0 : ℕ) : ℝ) * 3)) := fun i ↦ by
      simpa using (continuousOn_witnessInitVel i).congr fun s hs ↦ (hinit i s hs).2
    have hmem : (0 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) * 3 - 1) (((0 : ℕ) : ℝ) * 3) := by norm_num
    have hle := norm_sub_le_genVelDiam_mem hv_cont (i := 1) (j := 0) hmem hmem
    rw [(hinit 1 0 h0_mem).2, (hinit 0 0 h0_mem).2] at hle
    linarith [show ‖witnessInitVel 1 0 - witnessInitVel 0 0‖ = 1 by simp]

/-- End-to-end non-degenerate three-agent planar flocking witness for the pointwise-delayed
Cucker-Smale system with time-varying delay `τ(t) = 3 / 4 + sin t / 4`, non-monotone influence
`witnessInfluence`, periodic full-interval communication blackouts `witnessBlackoutWeight`, and
non-collinear initial histories `(witnessInitPos, witnessInitVel)`. -/
theorem exists_nontrivial_pointwise_flocking_witness :
    ∃ x v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2),
      IsPointwiseDelaySol 1 (fun t ↦ 3 / 4 + Real.sin t / 4) witnessInfluence
        witnessBlackoutWeight witnessInitPos witnessInitVel x v ∧
      0 < posDiam x 0 ∧
      0 < genVelDiam v 1 3 0 ∧
      (∃ d_star > 0, ∃ μ > 0,
        (∀ t ≥ -1, posDiam x t ≤ d_star) ∧
          (∀ t ≥ 0, velDiam v t ≤ genVelDiam v 1 3 0 * Real.exp (-μ * (t - 9)))) ∧
      IsAsymptoticFlocking 1 x v := by
  have hτ_cont : ContinuousOn (fun t : ℝ ↦ 3 / 4 + Real.sin t / 4) (Ici 0) :=
    (continuous_const.add (Real.continuous_sin.div_const 4)).continuousOn
  have hτ_mem_pos : ∀ t ≥ (0 : ℝ), 3 / 4 + Real.sin t / 4 ∈ Icc (1 / 2) 1 := fun t _ ↦
    ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
  have hτ_mem0 : ∀ t ≥ (0 : ℝ), 3 / 4 + Real.sin t / 4 ∈ Icc 0 1 := fun t ht ↦
    ⟨by linarith [(hτ_mem_pos t ht).1], (hτ_mem_pos t ht).2⟩
  obtain ⟨x, v, hsol⟩ := exists_isPointwiseDelaySol (by decide) (by norm_num : (0 : ℝ) < 1 / 2)
    hτ_cont hτ_mem_pos continuous_witnessInfluence witnessInfluence_pos
    isBounded_range_witnessInfluence lipschitzWith_witnessInfluence
    aestronglyMeasurable_witnessBlackoutWeight (fun t _ ↦ witnessBlackoutWeight_mem_Icc t)
    continuousOn_witnessInitPos continuousOn_witnessInitVel
  obtain ⟨d_star, hd_pos, μ, hμ_pos, hpos_bdd, hvel_dec⟩ :=
    exists_posDiam_le_and_velDiam_exp_decay_pointwise (by decide) zero_lt_one hτ_cont hτ_mem0
      continuous_witnessInfluence witnessInfluence_pos isBounded_range_witnessInfluence
      tendsto_integral_runningMin_witnessInfluence aestronglyMeasurable_witnessBlackoutWeight
      (fun t _ ↦ witnessBlackoutWeight_mem_Icc t) isPersistentlyExcited_witnessBlackoutWeight
      continuousOn_witnessInitPos continuousOn_witnessInitVel hsol
  have hflock := isAsymptoticFlocking_pointwise (by decide) zero_lt_one hτ_cont hτ_mem0
    continuous_witnessInfluence witnessInfluence_pos isBounded_range_witnessInfluence
    tendsto_integral_runningMin_witnessInfluence aestronglyMeasurable_witnessBlackoutWeight
    (fun t _ ↦ witnessBlackoutWeight_mem_Icc t) isPersistentlyExcited_witnessBlackoutWeight
    continuousOn_witnessInitPos continuousOn_witnessInitVel hsol
  obtain ⟨hx0_pos, hv0_pos⟩ := posDiam_and_genVelDiam_pos_of_witnessInit
    (((isPointwiseDelaySol_iff _ _ _ _ _ _ _ _).mp hsol).1)
  refine ⟨x, v, hsol, hx0_pos, hv0_pos, ⟨d_star, hd_pos, μ, hμ_pos, hpos_bdd, fun t ht ↦ ?_⟩,
    hflock⟩
  simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using hvel_dec t ht

/-- End-to-end non-degenerate three-agent planar flocking witness for the distributed-delay
Cucker-Smale system with time-varying delays `τ₁(t) = 1 / 4 + sin t / 8` and
`τ₂(t) = 3 / 4 + sin t / 8`, positive kernel `β(s) = 1 + s`, non-monotone influence
`witnessInfluence`, periodic full-interval communication blackouts `witnessBlackoutWeight`, and
non-collinear initial histories `(witnessInitPos, witnessInitVel)`. -/
theorem exists_nontrivial_distributed_flocking_witness :
    ∃ x v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2),
      IsDistributedDelaySol 1 (fun t ↦ 1 / 4 + Real.sin t / 8) (fun t ↦ 3 / 4 + Real.sin t / 8)
        witnessInfluence (fun s ↦ 1 + s) witnessBlackoutWeight witnessInitPos witnessInitVel x v ∧
      0 < posDiam x 0 ∧
      0 < genVelDiam v 1 3 0 ∧
      (∃ ρ_star > 0, ∃ ν > 0,
        (∀ t ≥ -1, posDiam x t ≤ ρ_star) ∧
          (∀ t ≥ 0, velDiam v t ≤ genVelDiam v 1 3 0 * Real.exp (-ν * (t - 9)))) ∧
      IsAsymptoticFlocking 1 x v := by
  have hτ₁_cont : ContinuousOn (fun t : ℝ ↦ 1 / 4 + Real.sin t / 8) (Ici 0) :=
    (continuous_const.add (Real.continuous_sin.div_const 8)).continuousOn
  have hτ₂_cont : ContinuousOn (fun t : ℝ ↦ 3 / 4 + Real.sin t / 8) (Ici 0) :=
    (continuous_const.add (Real.continuous_sin.div_const 8)).continuousOn
  have hτ_pos : ∀ t ≥ (0 : ℝ), 1 / 8 ≤ 1 / 4 + Real.sin t / 8 ∧
      1 / 4 + Real.sin t / 8 < 3 / 4 + Real.sin t / 8 ∧ 3 / 4 + Real.sin t / 8 ≤ 1 :=
    fun t _ ↦ ⟨by linarith [Real.neg_one_le_sin t], by linarith, by linarith [Real.sin_le_one t]⟩
  have hτ_0 : ∀ t ≥ (0 : ℝ), 0 ≤ 1 / 4 + Real.sin t / 8 ∧
      1 / 4 + Real.sin t / 8 < 3 / 4 + Real.sin t / 8 ∧ 3 / 4 + Real.sin t / 8 ≤ 1 :=
    fun t ht ↦ ⟨by linarith [(hτ_pos t ht).1], (hτ_pos t ht).2.1, (hτ_pos t ht).2.2⟩
  have hβ_cont : ContinuousOn (fun s : ℝ ↦ 1 + s) (Icc 0 1) :=
    (continuous_const.add continuous_id).continuousOn
  have hβ_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + s := fun _ hs ↦ by linarith [hs.1]
  obtain ⟨x, v, hsol⟩ := exists_isDistributedDelaySol (by decide) (by norm_num : (0 : ℝ) < 1 / 8)
    hτ₁_cont hτ₂_cont hτ_pos continuous_witnessInfluence witnessInfluence_pos
    isBounded_range_witnessInfluence lipschitzWith_witnessInfluence hβ_cont hβ_pos
    aestronglyMeasurable_witnessBlackoutWeight (fun t _ ↦ witnessBlackoutWeight_mem_Icc t)
    continuousOn_witnessInitPos continuousOn_witnessInitVel
  obtain ⟨ρ_star, hρ_pos, ν, hν_pos, hpos_bdd, hvel_dec⟩ :=
    exists_posDiam_le_and_velDiam_exp_decay_distributed (by decide) zero_lt_one hτ₁_cont hτ₂_cont
      hτ_0 continuous_witnessInfluence witnessInfluence_pos isBounded_range_witnessInfluence
      tendsto_integral_runningMin_witnessInfluence hβ_cont hβ_pos
      aestronglyMeasurable_witnessBlackoutWeight (fun t _ ↦ witnessBlackoutWeight_mem_Icc t)
      isPersistentlyExcited_witnessBlackoutWeight continuousOn_witnessInitPos
      continuousOn_witnessInitVel hsol
  have hflock := isAsymptoticFlocking_distributed (by decide) zero_lt_one hτ₁_cont hτ₂_cont hτ_0
    continuous_witnessInfluence witnessInfluence_pos isBounded_range_witnessInfluence
    tendsto_integral_runningMin_witnessInfluence hβ_cont hβ_pos
    aestronglyMeasurable_witnessBlackoutWeight (fun t _ ↦ witnessBlackoutWeight_mem_Icc t)
    isPersistentlyExcited_witnessBlackoutWeight continuousOn_witnessInitPos
    continuousOn_witnessInitVel hsol
  obtain ⟨hx0_pos, hv0_pos⟩ := posDiam_and_genVelDiam_pos_of_witnessInit
    (((isDistributedDelaySol_iff _ _ _ _ _ _ _ _ _ _).mp hsol).1)
  refine ⟨x, v, hsol, hx0_pos, hv0_pos, ⟨ρ_star, hρ_pos, ν, hν_pos, hpos_bdd, fun t ht ↦ ?_⟩,
    hflock⟩
  simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using hvel_dec t ht

end PlanarWitnesses

end Papers.arxiv_2501_17743
