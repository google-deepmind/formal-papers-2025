module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.WeakDamPosRates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Positive-Time Càdlàg-Branching Counterexample to Theorem 5.1 (`[b] < maxDepthRoot`)

Constructs the explicit $\tau = 1/2$ càdlàg bed-trace branching counterexample
`counterexample_theorem5_1_cadlag_branching`, proving that when `[b] < maxDepthRoot`, Theorem 5.1
fails at positive time $\tau > 0$ against unrestricted piecewise-$C^1$ weak PDE competitors
`IsWeakDamSolutionCadlag` whose bed traces jump across $t = \tau$.

## Main declarations

* `counterexample_theorem5_1_cadlag_branching`: explicit supercritical witness on `ℝ × [0, 3/5]`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329v2`), Section 5, Theorem 5.1
(`shallow_variable_2.tex:1115-1227`). See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

private lemma ae_ne_real_branch (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  simp [ae_iff, measure_singleton]

private lemma rarefactionVacuumProfile_zero_state_branch (g x t : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    rarefactionVacuumProfile g 0 0 x t = ![0, 0] := by
  rw [rarefactionVacuumProfile_def]
  simp [ht.not_ge, hx.not_gt]

private lemma root_eight_branch : maxDepthRoot 1 1 (21 / 4) = 8 := by
  obtain ⟨r, _, hr_uniq⟩ :=
    existsUnique_maxDepthRoot (g := 1) (hₗ := 1) (uₗ := 21 / 4) (by norm_num) (by norm_num)
      (by norm_num)
  have h8 : maxDepthPoly 1 1 (21 / 4) 8 = 0 := by rw [maxDepthPoly_def]; norm_num
  have hr8 : (8 : ℝ) = r := hr_uniq 8 ⟨by norm_num, h8⟩
  have hrr : maxDepthRoot 1 1 (21 / 4) = r :=
    hr_uniq (maxDepthRoot 1 1 (21 / 4))
      ⟨(maxDepthRoot_gt_left (by norm_num) (by norm_num) (by norm_num)).le,
        maxDepthPoly_maxDepthRoot (by norm_num) (by norm_num) (by norm_num)⟩
  linarith

private lemma intervalIntegrable_step_shock {Vₗ V₀ : Fin 2 → ℝ} {c t : ℝ} (ht_pos : 0 < t)
    {p q : ℝ} (hpq : p ≤ q) (f : (Fin 2 → ℝ) → ℝ) :
    IntervalIntegrable (fun x ↦ f (if t ≤ 0 then Vₗ else if x < c * t then Vₗ else V₀))
      volume p q := by
  let m := max p (min q (c * t))
  have hpm : p ≤ m := le_max_left _ _
  have hmq : m ≤ q := max_le hpq (min_le_left _ _)
  have h1 : IntervalIntegrable
      (fun x ↦ f (if t ≤ 0 then Vₗ else if x < c * t then Vₗ else V₀)) volume p m :=
    (intervalIntegrable_const (c := f Vₗ)).congr_ae (by
      rw [uIoc_of_le hpm, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_ne_real_branch m] with x hxm hx_mem
      have hlt_m := lt_of_le_of_ne hx_mem.2 hxm
      have hx_c : x < c * t := by
        rcases le_total p (min q (c * t)) with hp_m | hm_p
        · have hm_eq : m = min q (c * t) := max_eq_right hp_m
          exact lt_of_lt_of_le (hm_eq ▸ hlt_m) (min_le_right q (c * t))
        · have hm_eq : m = p := max_eq_left hm_p
          rw [hm_eq] at hlt_m
          linarith [hx_mem.1]
      simp [ht_pos.not_ge, hx_c])
  have h2 : IntervalIntegrable
      (fun x ↦ f (if t ≤ 0 then Vₗ else if x < c * t then Vₗ else V₀)) volume m q :=
    (intervalIntegrable_const (c := f V₀)).congr_ae (by
      rw [uIoc_of_le hmq, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx_mem
      have hnot : ¬ x < c * t := by
        have hx_gt_min : min q (c * t) < x := (le_max_right p _).trans_lt hx_mem.1
        rcases lt_or_ge q (c * t) with hqc | hcq
        · rw [min_eq_left hqc.le] at hx_gt_min; linarith [hx_mem.2]
        · rw [min_eq_right hcq] at hx_gt_min; exact hx_gt_min.not_gt
      simp [ht_pos.not_ge, hnot])
  exact h1.trans h2

private def brVₗ : Fin 2 → ℝ := ![1, 21 / 4]
private def brV₀star : Fin 2 → ℝ := ![8, 0]
private def brV₁star : Fin 2 → ℝ := ![0, 0]
private def brWstar : ℝ → ℝ → Fin 2 → ℝ := damWaveProfile 1 brVₗ brV₀star brV₁star

private def brA : ℝ := 19999 / 10000
private def brH₀' : ℝ := 2 * brA ^ 2
private def brU₀' : ℝ := (2 / 10000) * Real.sqrt 2
private def brV₀' : Fin 2 → ℝ := ![brH₀', brU₀']
private def brH₁' : ℝ := 1 / 64
private def brU₁' : ℝ := 64 * brH₀' * brU₀'
private def brV₁' : Fin 2 → ℝ := ![brH₁', brU₁']

private def brL₀ : ℝ := brV₀star 1 - Real.sqrt (1 * brV₀star 0)
private def brR₀ : ℝ := brV₀' 1 - Real.sqrt (1 * brV₀' 0)

private def brWShock (x t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 0 then brVₗ else if x < (-(3 / 4) : ℝ) * t then brVₗ else brV₀star

private def brWRaref (x s : ℝ) : Fin 2 → ℝ :=
  if s ≤ 0 then brV₀star
  else if x < brL₀ * s then brV₀star
  else if x < brR₀ * s then rarefactionOneFan 1 (brV₀star 0) (brV₀star 1) (x / s)
  else brV₀'

private def brWVac (x s : ℝ) : Fin 2 → ℝ :=
  rarefactionVacuumProfile 1 (brV₁' 0) (brV₁' 1) x s

private def brWbar (x t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 1 / 2 then brWstar x t
  else if x < -(7 / 20) then brWShock x t
  else if x < 0 then brWRaref x (t - 1 / 2)
  else brWVac x (t - 1 / 2)

private lemma br_s2_lo : (7 / 5 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma br_s2_hi : Real.sqrt 2 < 3 / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma br_s8 : Real.sqrt (1 * brV₀star 0) = 2 * Real.sqrt 2 := by
  simp only [brV₀star, Matrix.cons_val_zero, one_mul]
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private lemma br_s_h0' : Real.sqrt (1 * brV₀' 0) = brA * Real.sqrt 2 := by
  simp only [brV₀', Matrix.cons_val_zero, one_mul, brH₀']
  rw [mul_comm 2 (brA ^ 2), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num [brA])]

private lemma br_s_h1' : Real.sqrt (1 * brV₁' 0) = 1 / 8 := by
  simp only [brV₁', Matrix.cons_val_zero, one_mul, brH₁']
  rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma br_u0_star : oneShockVelocity 1 1 (21 / 4) 8 = 0 := by
  rw [← root_eight_branch]
  exact oneShockVelocity_maxDepthRoot (by norm_num) (by norm_num) (by norm_num)

private lemma br_c1_star : oneShockSpeed 1 1 (21 / 4) 8 = -(3 / 4) := by
  rw [oneShockSpeed_def]
  have hsq : Real.sqrt (1 * (8 + 1) * 8 / (2 * 1)) = 6 := by
    rw [show (1 : ℝ) * (8 + 1) * 8 / (2 * 1) = (6 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]; norm_num

private lemma br_c1_V : oneShockSpeed 1 (brVₗ 0) (brVₗ 1) (brV₀star 0) = -(3 / 4) := by
  simpa [brVₗ, brV₀star] using br_c1_star

private lemma br_S1_star : IsOneShock 1 brVₗ brV₀star := by
  refine ⟨by norm_num [brVₗ], by norm_num [brVₗ, brV₀star], ?_⟩
  simp [brVₗ, brV₀star, br_u0_star]

private lemma br_SW_star : ∃ χ : ℝ, IsStationaryShadowWaveRH 1 1 (89 / 10) brV₀star brV₁star χ := by
  refine ⟨64 / (2 * (89 / 10 - 1)), by norm_num, by simp [brV₀star, brV₁star], ?_⟩
  simp only [brV₀star, brV₁star, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma br_conn_star : IsDamConnection 1 1 (89 / 10) brVₗ brV₀star brV₁star :=
  ⟨Or.inr (Or.inl ⟨br_S1_star, by simpa [brVₗ, brV₀star, br_c1_star] using by norm_num⟩),
    br_SW_star, by simp [isJumpEntropyAdmissible_iff, brV₀star, brV₁star]; norm_num, Or.inl rfl⟩

private lemma br_sol_star : IsDamRiemannSolution 1 1 (89 / 10) brVₗ brWstar :=
  ⟨brV₀star, brV₁star, br_conn_star, Or.inl ⟨Or.inr br_S1_star, rfl⟩⟩

private lemma br_weak_star : IsWeakDamSolution 1 1 (89 / 10) (3 / 5) brVₗ brWstar :=
  isWeakDamSolution_of_isDamRiemannSolution (by norm_num) (by norm_num) (by norm_num [brVₗ])
    (by norm_num [brVₗ]) (by norm_num) br_sol_star

private lemma br_R1' : IsOneRarefaction 1 brV₀star brV₀' := by
  refine ⟨by norm_num [brV₀', brH₀', brA], by norm_num [brV₀', brV₀star, brH₀', brA], ?_⟩
  rw [oneRarefactionVelocity_def]
  have h8 := br_s8
  have h0 := br_s_h0'
  simp only [brV₀star, brV₀', Matrix.cons_val_zero, Matrix.cons_val_one] at h8 h0 ⊢
  rw [h8, h0]; dsimp [brU₀', brA]; ring

private lemma br_l0_eq : brL₀ = -(2 * Real.sqrt 2) := by
  dsimp [brL₀]; rw [br_s8]; simp [brV₀star]

private lemma br_r0_eq : brR₀ = -((19997 / 10000) * Real.sqrt 2) := by
  dsimp [brR₀]; rw [br_s_h0']
  simp only [brV₀', Matrix.cons_val_zero, Matrix.cons_val_one, brU₀', brA]; ring

private lemma br_l0_lt_r0 : brL₀ < brR₀ := by
  rw [br_l0_eq, br_r0_eq]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

private lemma br_r0_le : brR₀ ≤ 0 := by
  rw [br_r0_eq]; nlinarith [Real.sqrt_nonneg 2]

private lemma br_vac' : IsPosOneRarefactionVacuum 1 brV₁' := by
  refine ⟨by norm_num [brV₁', brH₁'], ?_, ?_⟩
  · simp only [brV₁', Matrix.cons_val_zero, Matrix.cons_val_one, brU₁', brH₀', brU₀', brA]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def, br_s_h1']
    simp only [brV₁', Matrix.cons_val_zero, Matrix.cons_val_one, brU₁', brH₀', brU₀', brA]
    nlinarith [br_s2_lo]

private lemma br_u1'_lt : brU₁' < 1 := by
  dsimp [brU₁', brH₀', brU₀', brA]; nlinarith [br_s2_hi]

private lemma br_SW' : ∃ χ : ℝ, IsStationaryShadowWaveRH 1 1 (89 / 10) brV₀' brV₁' χ := by
  let χ := (brV₀' 0 ^ 2 + 2 / 1 * brV₀' 0 * brV₀' 1 ^ 2 - brV₁' 0 ^ 2 -
      2 * brV₀' 0 ^ 2 * brV₀' 1 ^ 2 / (1 * brV₁' 0)) / (2 * (89 / 10 - 1))
  have hV1_prod : brV₁' 0 * brV₁' 1 = brV₀' 0 * brV₀' 1 := by
    simp only [brV₀', brV₁', Matrix.cons_val_zero, Matrix.cons_val_one, brH₁', brU₁']; ring
  have hnum_pos : 0 < brV₀' 0 ^ 2 + 2 / 1 * brV₀' 0 * brV₀' 1 ^ 2 - brV₁' 0 ^ 2 -
      2 * brV₀' 0 ^ 2 * brV₀' 1 ^ 2 / (1 * brV₁' 0) := by
    have hsub1 : brV₁' 0 * brV₁' 1 ^ 2 = brV₀' 0 ^ 2 * brV₀' 1 ^ 2 / brV₁' 0 := by
      simp only [brV₀', brV₁', Matrix.cons_val_zero, Matrix.cons_val_one, brH₁', brU₁']
      field_simp
    have hlt_a : 63 < brV₀' 0 ^ 2 := by norm_num [brV₀', brH₀', brA]
    have hlt_b : brV₁' 0 ^ 2 < 1 := by norm_num [brV₁', brH₁']
    have hlt_c : 2 * brV₁' 0 * brV₁' 1 ^ 2 < 1 := by
      have h1 : 0 ≤ brV₁' 0 := by norm_num [brV₁', brH₁']
      have h2 : brV₁' 1 ^ 2 < 1 := by
        have hu1_nn : 0 ≤ brU₁' := by
          dsimp [brU₁', brH₀', brU₀', brA]
          have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          positivity
        simp only [brV₁', Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [br_u1'_lt, hu1_nn]
      dsimp [brV₁', brH₁'] at h2 ⊢; nlinarith
    have hnn : 0 ≤ 2 / 1 * brV₀' 0 * brV₀' 1 ^ 2 := by
      dsimp [brV₀', brH₀', brU₀', brA]; positivity
    have heq : 2 * brV₀' 0 ^ 2 * brV₀' 1 ^ 2 / (1 * brV₁' 0) = 2 * (brV₁' 0 * brV₁' 1 ^ 2) := by
      rw [hsub1]; ring
    linarith
  refine ⟨χ, div_nonneg hnum_pos.le (by norm_num), hV1_prod, ?_⟩
  dsimp [χ, brV₀', brV₁']
  have hh1 : brH₁' ≠ 0 := by norm_num [brH₁']
  field_simp [hh1]
  simp only [brU₁', brH₁']; ring

private lemma br_adm' : IsJumpEntropyAdmissible 1 (89 / 10) brV₀' brV₁' := by
  simp only [isJumpEntropyAdmissible_iff, brV₀', brV₁', Matrix.cons_val_zero]
  norm_num [brH₀', brH₁', brA]

private lemma br_Wstar_shock : ∀ x t, x < 0 → brWstar x t = brWShock x t := by
  intro x t hx
  by_cases ht : t ≤ 0
  · simp only [brWstar, damWaveProfile_def, brWShock, ht, ↓reduceIte, hx]
  · simp only [brWstar, damWaveProfile_def, brWShock, ht, ↓reduceIte, hx, br_c1_V]

private lemma br_Wbar_hi : ∀ x, ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 5),
    brWbar x t = if x < -(7 / 20) then brWShock x t
      else if x < 0 then brWRaref x (t - 1 / 2)
      else brWVac x (t - 1 / 2) := by
  intro x t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · by_cases hx7 : x < -(7 / 20)
    · dsimp [brWbar]
      simp only [le_refl, ↓reduceIte, hx7]
      exact br_Wstar_shock x (1 / 2) (by linarith only [hx7])
    · have hx_c : ¬ x < (-(3 / 4) : ℝ) * (1 / 2) := by linarith only [hx7]
      by_cases hx0 : x < 0
      · dsimp [brWbar]
        simp only [le_refl, ↓reduceIte, hx7, hx0, brWstar, damWaveProfile_def,
          show ¬ (1 / 2 : ℝ) ≤ 0 by norm_num, br_c1_V, hx_c, brWRaref,
          show (1 / 2 : ℝ) - 1 / 2 ≤ 0 by norm_num]
      · have hrv : rarefactionVacuumProfile 1 (brV₁star 0) (brV₁star 1) x (1 / 2) = ![0, 0] := by
          simpa [brV₁star] using
            rarefactionVacuumProfile_zero_state_branch 1 x (1 / 2) (by norm_num) (le_of_not_gt hx0)
        dsimp [brWbar]
        simp only [le_refl, ↓reduceIte, hx7, hx0, brWstar, damWaveProfile_def,
          show ¬ (1 / 2 : ℝ) ≤ 0 by norm_num]
        rw [hrv]
        simp only [brWVac, rarefactionVacuumProfile_def,
          show (1 / 2 : ℝ) - 1 / 2 ≤ 0 by norm_num, ↓reduceIte]
  · dsimp [brWbar]; simp only [ht_gt.not_ge, ↓reduceIte]

private lemma br_Wbar_weak_cont : ∀ a b : ℝ, ∀ i : Fin 2,
    ContinuousOn (fun t ↦ ∫ x in a..b, brWbar x t i) (Icc 0 (3 / 5)) := by
  have hhi_cont : ∀ a b : ℝ, ∀ i : Fin 2,
      ContinuousOn (fun t ↦ ∫ x in a..b,
        (if x < -(7 / 20) then brWShock x t
          else if x < 0 then brWRaref x (t - 1 / 2)
          else brWVac x (t - 1 / 2)) i) (Icc (1 / 2) (3 / 5)) := by
    let f_hi := fun x t ↦
      if x < -(7 / 20) then brWShock x t
      else if x < 0 then brWRaref x (t - 1 / 2)
      else brWVac x (t - 1 / 2)
    have hsh_sub_L : ∀ a b i, a ≤ b → b ≤ 0 →
        ContinuousOn (fun t ↦ ∫ x in a..b,
          (if x < -(7 / 20) then brWShock x t else brWRaref x (t - 1 / 2)) i)
          (Icc (1 / 2) (3 / 5)) := by
      intro a b i hab hb0
      have hc_sh : ∀ p q, p ≤ q → q ≤ -(7 / 20) →
          ContinuousOn (fun t ↦ ∫ x in p..q, brWShock x t i) (Icc (1 / 2) (3 / 5)) :=
        fun p q hpq hq7 ↦ (intervalIntegral_step_ray_continuousOn (A := brVₗ) (B := brV₀star)
          (c := -(3 / 4)) (T := 3 / 5) hpq (by linarith) (by norm_num) i).mono
          (Icc_subset_Icc (by norm_num) le_rfl)
      have hc_rf : ∀ p q, p ≤ q → q ≤ 0 →
          ContinuousOn (fun t ↦ ∫ x in p..q, brWRaref x (t - 1 / 2) i) (Icc (1 / 2) (3 / 5)) := by
        intro p q hpq hq0
        have hc0 := intervalIntegral_leftRaref_continuousOn (g := 1) (l₁ := brL₀) (r₁ := brR₀)
          (Vₗ := brV₀star) (V₀ := brV₀') (a := p) (b := q) (T := 1 / 10) (by norm_num) hpq hq0
          br_l0_lt_r0 br_r0_le i
        have hsub_map : MapsTo (fun t : ℝ ↦ t - 1 / 2) (Icc (1 / 2) (3 / 5)) (Icc 0 (1 / 10)) :=
          fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (hc0.comp (continuousOn_id.sub continuousOn_const) hsub_map).congr
          fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ rfl
      by_cases hb7 : b ≤ -(7 / 20)
      · refine (hc_sh a b hab hb7).congr fun t _ ↦ intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hab]; filter_upwards [ae_ne_real_branch (-(7 / 20))] with x hx7 hx_mem
        have hxlt : x < -(7 / 20) := lt_of_le_of_ne (hx_mem.2.trans hb7) hx7
        simp [hxlt]
      · have hb_gt : -(7 / 20) < b := lt_of_not_ge hb7
        by_cases ha7 : -(7 / 20) ≤ a
        · refine (hc_rf a b hab hb0).congr fun t _ ↦ intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hab]; filter_upwards with x hx_mem
          have hnot7 : ¬ x < -(7 / 20) := not_lt_of_gt (ha7.trans_lt hx_mem.1)
          simp [hnot7]
        · have ha_lt : a < -(7 / 20) := lt_of_not_ge ha7
          refine ((hc_sh a (-(7 / 20)) ha_lt.le le_rfl).add
            (hc_rf (-(7 / 20)) b hb_gt.le hb0)).congr fun t ht ↦ ?_
          have hae1 : ∀ᵐ x ∂volume, x ∈ uIoc a (-(7 / 20)) →
              (if x < -(7 / 20) then brWShock x t else brWRaref x (t - 1 / 2)) i =
                brWShock x t i := by
            rw [uIoc_of_le ha_lt.le]
            filter_upwards [ae_ne_real_branch (-(7 / 20))] with x hx7 hx_mem
            simp [lt_of_le_of_ne hx_mem.2 hx7]
          have hae2 : ∀ᵐ x ∂volume, x ∈ uIoc (-(7 / 20)) b →
              (if x < -(7 / 20) then brWShock x t else brWRaref x (t - 1 / 2)) i =
                brWRaref x (t - 1 / 2) i := by
            rw [uIoc_of_le hb_gt.le]
            filter_upwards with x hx_mem
            simp [hx_mem.1.not_gt]
          have hi_sh : IntervalIntegrable (fun x ↦ brWShock x t i) volume a (-(7 / 20)) :=
            intervalIntegrable_step_shock (by linarith [ht.1]) ha_lt.le (fun V ↦ V i)
          have hi_rf : IntervalIntegrable (fun x ↦ brWRaref x (t - 1 / 2) i)
              volume (-(7 / 20)) b :=
            intervalIntegrable_leftRaref (g := 1) (l₁ := brL₀) (r₁ := brR₀)
              (Vₗ := brV₀star) (V₀ := brV₀') (t := t - 1 / 2) hb_gt.le br_l0_lt_r0 i
          have hi1 := hi_sh.congr_ae
            (((ae_restrict_iff' measurableSet_uIoc).mpr hae1).mono fun _ h ↦ h.symm)
          have hi2 := hi_rf.congr_ae
            (((ae_restrict_iff' measurableSet_uIoc).mpr hae2).mono fun _ h ↦ h.symm)
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2]
          rfl
    have hc_full := continuousOn_intervalIntegral_split_zero
      (W := fun x s ↦ f_hi x (s + 1 / 2))
      (W_L := fun x s ↦ if x < -(7 / 20) then brWShock x (s + 1 / 2) else brWRaref x s)
      (W_R := fun x s ↦ brWVac x s) (T := 1 / 10)
      (fun s x hx ↦ by simp [f_hi, hx, add_sub_cancel_right])
      (fun s x hx ↦ by simp [f_hi, hx.not_gt, show ¬ x < -(7 / 20) by linarith,
        add_sub_cancel_right])
      (fun a b s hab hb0 hs i ↦ by
        have hi : IntervalIntegrable (fun x ↦
            if x < -(7 / 20) then brWShock x (s + 1 / 2) i else brWRaref x s i) volume a b := by
          have hsh_int : ∀ p q, p ≤ q → IntervalIntegrable
              (fun x ↦ brWShock x (s + 1 / 2) i) volume p q := fun p q hpq ↦
            intervalIntegrable_step_shock (by linarith [hs.1]) hpq (fun V ↦ V i)
          by_cases hb7 : b ≤ -(7 / 20)
          · exact (hsh_int a b hab).congr_ae (by
              rw [uIoc_of_le hab, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
              filter_upwards [ae_ne_real_branch (-(7 / 20))] with x hx7 hx_mem
              simp [lt_of_le_of_ne (hx_mem.2.trans hb7) hx7])
          · have hb_gt : -(7 / 20) < b := lt_of_not_ge hb7
            by_cases ha7 : -(7 / 20) ≤ a
            · exact (intervalIntegrable_leftRaref (g := 1) (l₁ := brL₀) (r₁ := brR₀)
                (Vₗ := brV₀star) (V₀ := brV₀') (t := s) hab br_l0_lt_r0 i).congr_ae (by
                rw [uIoc_of_le hab, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
                filter_upwards with x hx_mem
                simp [brWRaref, (ha7.trans_lt hx_mem.1).not_gt])
            · have ha_lt : a < -(7 / 20) := lt_of_not_ge ha7
              have i1 : IntervalIntegrable
                  (fun x ↦ if x < -(7 / 20) then brWShock x (s + 1 / 2) i else brWRaref x s i)
                  volume a (-(7 / 20)) :=
                (hsh_int a (-(7 / 20)) ha_lt.le).congr_ae (by
                  rw [uIoc_of_le ha_lt.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
                  filter_upwards [ae_ne_real_branch (-(7 / 20))] with x hx7 hx_mem
                  simp [lt_of_le_of_ne hx_mem.2 hx7])
              have i2 : IntervalIntegrable
                  (fun x ↦ if x < -(7 / 20) then brWShock x (s + 1 / 2) i else brWRaref x s i)
                  volume (-(7 / 20)) b :=
                (intervalIntegrable_leftRaref (g := 1) (l₁ := brL₀) (r₁ := brR₀)
                  (Vₗ := brV₀star) (V₀ := brV₀') (t := s) hb_gt.le br_l0_lt_r0 i).congr_ae (by
                  rw [uIoc_of_le hb_gt.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
                  filter_upwards with x hx_mem
                  simp [brWRaref, hx_mem.1.not_gt])
              exact i1.trans i2
        exact hi.congr_ae (EventuallyEq.of_eq (funext fun x ↦ by split_ifs <;> rfl)))
      (fun a b s hab _ _ i ↦ intervalIntegrable_rightVac hab (by norm_num [brV₁', brH₁']) i)
      (fun a b i hab hb0 ↦ by
        have hmap : MapsTo (fun s : ℝ ↦ s + 1 / 2) (Icc 0 (1 / 10)) (Icc (1 / 2) (3 / 5)) :=
          fun s hs ↦ ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        have hc := (hsh_sub_L a b i hab hb0).comp (continuousOn_id.add continuousOn_const) hmap
        exact hc.congr fun s _ ↦ by simp [add_sub_cancel_right])
      (fun a b i hab ha0 ↦ intervalIntegral_rightVac_continuousOn (by norm_num)
        (by norm_num [brV₁', brH₁']) hab ha0
        (by simpa [PDE.ShallowWater.swEigenvalues_zero,
          PDE.ShallowWater.waveSpeed_def] using br_vac'.2.2) i)
    intro a b i
    have hmap : MapsTo (fun t : ℝ ↦ t - 1 / 2) (Icc (1 / 2) (3 / 5)) (Icc 0 (1 / 10)) :=
      fun t ht ↦ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    refine ((hc_full a b i).comp (continuousOn_id.sub continuousOn_const) hmap).congr
      fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [f_hi]; rw [sub_add_cancel]
  intro a b i
  have h1 : ContinuousOn (fun t ↦ ∫ x in a..b, brWbar x t i) (Icc 0 (1 / 2)) :=
    ((br_weak_star.weak_cont a b i).mono (Icc_subset_Icc le_rfl (by norm_num))).congr
      fun t ht ↦ intervalIntegral.integral_congr fun x _ ↦ by
        simp only [brWbar, ht.2, ↓reduceIte]
  have h2 : ContinuousOn (fun t ↦ ∫ x in a..b, brWbar x t i) (Icc (1 / 2) (3 / 5)) :=
    (hhi_cont a b i).congr fun t ht ↦
      intervalIntegral.integral_congr fun x _ ↦ by rw [br_Wbar_hi x t ht]
  intro t ht
  rcases lt_trichotomy t (1 / 2) with ht_lt | rfl | ht_gt
  · have hnh : Icc 0 (1 / 2) ∈ 𝓝[Icc 0 (3 / 5)] t :=
      mem_nhdsWithin.mpr ⟨Iio (1 / 2), isOpen_Iio, ht_lt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    exact (h1 t ⟨ht.1, ht_lt.le⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnh))
  · have heq_un : (Icc (0 : ℝ) (3 / 5)) = Icc 0 (1 / 2) ∪ Icc (1 / 2) (3 / 5) := by
      ext s; simp only [mem_Icc, mem_union]; constructor <;> intro hs
      · rcases le_or_gt s (1 / 2) with h | h <;> [left; right] <;>
          exact ⟨by linarith only [hs.1, h], by linarith only [hs.2, h]⟩
      · rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
          exact ⟨by linarith only [hs1], by linarith only [hs2]⟩
    rw [ContinuousWithinAt, heq_un, nhdsWithin_union]
    exact (h1 (1 / 2) ⟨by norm_num, le_rfl⟩).tendsto.sup
      (h2 (1 / 2) ⟨le_rfl, by norm_num⟩).tendsto
  · have hnh : Icc (1 / 2) (3 / 5) ∈ 𝓝[Icc 0 (3 / 5)] t :=
      mem_nhdsWithin.mpr ⟨Ioi (1 / 2), isOpen_Ioi, ht_gt, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
    exact (h2 t ⟨ht_gt.le, ht.2⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnh))

private lemma br_Wbar_weak : IsWeakDamSolutionCadlag 1 1 (89 / 10) (3 / 5) brVₗ brWbar := by
  obtain ⟨V₀_st, V₁_st, V₀_i, V₁_i, _, _, _, _, hbt_oo, hh₀_i, hh₁_i, hSW_i, hadm_i,
    hinit_st, hpos_st⟩ := br_weak_star.bed_traces
  refine ⟨by norm_num, ?_, br_Wbar_weak_cont, ⟨V₀_i, V₁_i, hh₀_i, hh₁_i, hSW_i, hadm_i, ?_⟩, ?_⟩
  · intro x t ht
    have ht_half : t ≤ 1 / 2 := ht.trans (by norm_num)
    simp only [brWbar, ht_half, ↓reduceIte]
    exact br_weak_star.init x t ht
  · intro L hL
    obtain ⟨δ₀, hδ₀, _, segs_L, segs_R, hcL, hcR⟩ := hinit_st L hL
    let δ := min δ₀ (1 / 2)
    have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
    have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    refine ⟨δ, hδ, by linarith only [hδ_le_half], segs_L, segs_R, ?_, ?_⟩
    · exact isSWChain_congr_on hδ (isSWChain_mono_delta hδ_le0 hcL)
        fun t ht x _ ↦ by
          have ht_h : t ≤ 1 / 2 := by linarith only [ht.2, hδ_le_half]
          simp only [brWbar, ht_h, ↓reduceIte]
    · exact isSWChain_congr_on hδ (isSWChain_mono_delta hδ_le0 hcR)
        fun t ht x _ ↦ by
          have ht_h : t ≤ 1 / 2 := by linarith only [ht.2, hδ_le_half]
          simp only [brWbar, ht_h, ↓reduceIte]
  · intro τ hτ L hL hbox
    by_cases hτ_lt : τ < 1 / 2
    · obtain ⟨r, hr, hbd⟩ := hbox
      have hbox_st : ∃ r > 0, ∀ t ∈ Ico 0 τ,
          (∀ x ∈ Ioo (-L - r) (-L + r), brWstar x t = brVₗ) ∧
          (∀ x ∈ Ioo (L - r) (L + r), brWstar x t = ![0, 0]) :=
        ⟨r, hr, fun t ht ↦ by
          have ht_half : t ≤ 1 / 2 := (ht.2.trans hτ_lt).le
          have h1 := hbd t ht
          simpa only [brWbar, ht_half, ↓reduceIte] using h1⟩
      obtain ⟨δ₀, hδ₀, _, segs_L, segs_R, hcL, hcR⟩ :=
        hpos_st τ ⟨hτ.1, hτ.2⟩ L hL hbox_st
      let δ := min δ₀ (1 / 2 - τ)
      have hδ : 0 < δ := lt_min hδ₀ (sub_pos.mpr hτ_lt)
      have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
      have hδ_half : τ + δ ≤ 1 / 2 := by linarith only [min_le_right δ₀ (1 / 2 - τ)]
      refine ⟨δ, hδ, by linarith only [hδ_half], V₀_st τ, V₁_st τ, (hbt_oo τ hτ).1,
        (hbt_oo τ hτ).2.1, (hbt_oo τ hτ).2.2.1, (hbt_oo τ hτ).2.2.2, segs_L, segs_R, ?_, ?_⟩
      · exact isSWChain_congr_on hδ (isSWChain_mono_delta hδ_le0 hcL)
          fun t ht x _ ↦ by
            have ht_h : t ≤ 1 / 2 := by linarith only [ht.2, hδ_half]
            simp only [brWbar, ht_h, ↓reduceIte]
      · exact isSWChain_congr_on hδ (isSWChain_mono_delta hδ_le0 hcR)
          fun t ht x _ ↦ by
            have ht_h : t ≤ 1 / 2 := by linarith only [ht.2, hδ_half]
            simp only [brWbar, ht_h, ↓reduceIte]
    · have hτ_ge : (1 / 2 : ℝ) ≤ τ := le_of_not_gt hτ_lt
      obtain ⟨r, hr, hbd⟩ := hbox
      have hc_lt_L : -L < (-(3 / 4) : ℝ) * τ := by
        by_contra hnot
        have hle_τ : (-(3 / 4) : ℝ) * τ ≤ -L := not_lt.mp hnot
        by_cases hL_half : -(3 / 8 : ℝ) < -L
        · let x₀ := -L + min (r / 2) (L / 2)
          have hx₀_neg : x₀ < 0 := by dsimp [x₀]; linarith only [hL, min_le_right (r / 2) (L / 2)]
          have hmin_pos : 0 < min (r / 2) (L / 2) := lt_min (by positivity) (by positivity)
          have hx₀_mem : x₀ ∈ Ioo (-L - r) (-L + r) := by
            dsimp [x₀]; constructor <;> linarith only [hr, hmin_pos, min_le_left (r / 2) (L / 2)]
          have ht₀_gt : -(3 / 4 : ℝ) * (1 / 2) < x₀ := by
            dsimp [x₀]; linarith only [hmin_pos, hL_half]
          let t₁ := max (1 / 4 : ℝ) ((-(x₀ / (3 / 4)) + 1 / 2) / 2)
          have ht₁_lt : t₁ < 1 / 2 := by
            dsimp [t₁]; apply max_lt (by norm_num); linarith only [ht₀_gt]
          have ht₁_pos : 0 < t₁ := lt_max_of_lt_left (by norm_num)
          have hxt₁ : (-(3 / 4) : ℝ) * t₁ < x₀ := by
            have h1 : (-(x₀ / (3 / 4)) + 1 / 2) / 2 ≤ t₁ := le_max_right _ _
            linarith only [h1, ht₀_gt]
          have hW_eq := (hbd t₁ ⟨ht₁_pos.le, ht₁_lt.trans_le hτ_ge⟩).1 x₀ hx₀_mem
          have hW_v0 : brWbar x₀ t₁ = brV₀star := by
            simp only [brWbar, ht₁_lt.le, ↓reduceIte, brWstar, damWaveProfile_def,
              ht₁_pos.not_ge, hx₀_neg, br_c1_V, hxt₁.not_gt]
          rw [hW_v0] at hW_eq
          have h0 := congrArg (fun V ↦ V 0) hW_eq
          norm_num [brV₀star, brVₗ] at h0
        · have hL_le : -L ≤ -(3 / 8 : ℝ) := not_lt.mp hL_half
          let x₀ := -L + min (r / 2) (1 / 80 : ℝ)
          have hx₀_7 : x₀ < -(7 / 20 : ℝ) := by
            dsimp [x₀]; linarith only [hL_le, min_le_right (r / 2) (1 / 80 : ℝ)]
          have hmin_pos : 0 < min (r / 2) (1 / 80 : ℝ) := lt_min (by positivity) (by norm_num)
          have hx₀_mem : x₀ ∈ Ioo (-L - r) (-L + r) := by
            dsimp [x₀]; constructor <;>
              linarith only [hr, hmin_pos, min_le_left (r / 2) (1 / 80 : ℝ)]
          have hx₀_gt : (-(3 / 4) : ℝ) * τ < x₀ := by
            dsimp [x₀]; linarith only [hmin_pos, hle_τ]
          let t₁ := max (τ / 2) ((-(x₀ / (3 / 4)) + τ) / 2)
          have ht₁_lt : t₁ < τ := by
            dsimp [t₁]; apply max_lt (by linarith only [hτ.1]); linarith only [hx₀_gt]
          have ht₁_pos : 0 < t₁ := lt_max_of_lt_left (div_pos hτ.1 zero_lt_two)
          have hxt₁ : (-(3 / 4) : ℝ) * t₁ < x₀ := by
            have h1 : (-(x₀ / (3 / 4)) + τ) / 2 ≤ t₁ := le_max_right _ _
            linarith only [h1, hx₀_gt]
          have hW_eq := (hbd t₁ ⟨ht₁_pos.le, ht₁_lt⟩).1 x₀ hx₀_mem
          have hW_v0 : brWbar x₀ t₁ = brV₀star := by
            by_cases ht_h : t₁ ≤ 1 / 2
            · simp only [brWbar, ht_h, ↓reduceIte, brWstar, damWaveProfile_def, ht₁_pos.not_ge,
                show x₀ < 0 by linarith only [hx₀_7], br_c1_V, hxt₁.not_gt]
            · simp only [brWbar, ht_h, ↓reduceIte, hx₀_7, brWShock, ht₁_pos.not_ge, hxt₁.not_gt]
          rw [hW_v0] at hW_eq
          have h0 := congrArg (fun V ↦ V 0) hW_eq
          norm_num [brV₀star, brVₗ] at h0
      let um' := brV₁' 1 + 2 * Real.sqrt (1 * brV₁' 0)
      have hum'_pos : 0 < um' :=
        lt_of_lt_of_le br_vac'.2.1
          (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      have hR_lt_L : um' * (τ - 1 / 2) < L := by
        rcases eq_or_lt_of_le hτ_ge with rfl | hτ_gt
        · simpa using hL
        · by_contra hnot
          have hle_L : L ≤ um' * (τ - 1 / 2) := not_lt.mp hnot
          let x₀ := L - min (r / 2) (L / 2)
          have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith only [hL, min_le_right (r / 2) (L / 2)]
          have hmin_pos : 0 < min (r / 2) (L / 2) := lt_min (by positivity) (by positivity)
          have hx₀_mem : x₀ ∈ Ioo (L - r) (L + r) := by
            dsimp [x₀]; constructor <;> linarith only [hr, hmin_pos, min_le_left (r / 2) (L / 2)]
          have hx₀_lt : x₀ < um' * (τ - 1 / 2) := by
            dsimp [x₀]; linarith only [hmin_pos, hle_L]
          let s₁ := max ((τ - 1 / 2) / 2) ((x₀ / um' + (τ - 1 / 2)) / 2)
          have hs₁_lt : s₁ < τ - 1 / 2 := by
            have hdiv : x₀ / um' < τ - 1 / 2 := (div_lt_iff₀ hum'_pos).mpr (by
              rw [mul_comm]; exact hx₀_lt)
            dsimp [s₁]; exact max_lt (by linarith only [hτ_gt]) (by linarith only [hdiv])
          have hs₁_pos : 0 < s₁ := lt_max_of_lt_left (div_pos (sub_pos.mpr hτ_gt) zero_lt_two)
          have hx_s₁ : x₀ < um' * s₁ := by
            have h1 : (x₀ / um' + (τ - 1 / 2)) / 2 ≤ s₁ := le_max_right _ _
            have hdiv : x₀ / um' < τ - 1 / 2 := (div_lt_iff₀ hum'_pos).mpr (by
              rw [mul_comm]; exact hx₀_lt)
            have h2 : x₀ / um' < s₁ := by linarith only [h1, hdiv]
            rw [mul_comm]; exact (div_lt_iff₀ hum'_pos).mp h2
          have hs₁_mem : s₁ + 1 / 2 ∈ Ico 0 τ :=
            ⟨by linarith only [hs₁_pos], by linarith only [hs₁_lt]⟩
          have hW_eq := (hbd (s₁ + 1 / 2) hs₁_mem).2 x₀ hx₀_mem
          have hW_vac : brWbar x₀ (s₁ + 1 / 2) =
              rarefactionVacuumProfile 1 (brV₁' 0) (brV₁' 1) x₀ s₁ := by
            have hnt : ¬ s₁ + 1 / 2 ≤ 1 / 2 := by linarith only [hs₁_pos]
            have hn7 : ¬ x₀ < -(7 / 20 : ℝ) := by linarith only [hx₀_pos]
            simp only [brWbar, hnt, hn7, hx₀_pos.not_gt, ↓reduceIte, brWVac, add_sub_cancel_right]
          have hdep_pos : 0 < rarefactionVacuumProfile 1 (brV₁' 0) (brV₁' 1) x₀ s₁ 0 := by
            by_cases hl : x₀ < (brV₁' 1 - Real.sqrt (1 * brV₁' 0)) * s₁
            · simp only [rarefactionVacuumProfile_def, hs₁_pos.not_ge, ↓reduceIte, hl]
              simp only [brV₁', brH₁', Matrix.cons_val_zero]
              norm_num
            · simp only [rarefactionVacuumProfile_def, hs₁_pos.not_ge, ↓reduceIte, hl,
                show x₀ < (brV₁' 1 + 2 * Real.sqrt (1 * brV₁' 0)) * s₁ from hx_s₁,
                rarefactionOneFan_zero]
              have hdiv : x₀ / s₁ < brV₁' 1 + 2 * Real.sqrt (1 * brV₁' 0) :=
                (div_lt_iff₀ hs₁_pos).mpr hx_s₁
              exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hdiv.ne')) (by positivity)
          rw [← hW_vac, hW_eq] at hdep_pos
          simp only [Matrix.cons_val_zero, lt_self_iff_false] at hdep_pos
      let δ_c : ℝ := (L + (-(3 / 4) : ℝ) * τ) / (2 * (3 / 4 : ℝ))
      let δ_r : ℝ := (L - um' * (τ - 1 / 2)) / (2 * um')
      let δ := min (3 / 5 - τ) (min δ_c δ_r)
      have hδ_c_pos : 0 < δ_c := div_pos (by linarith only [hc_lt_L]) (by norm_num)
      have hδ_r_pos : 0 < δ_r := div_pos (by linarith only [hR_lt_L]) (by positivity)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hτ.2) (lt_min hδ_c_pos hδ_r_pos)
      have hδ_T : τ + δ ≤ 3 / 5 := by linarith only [min_le_left (3 / 5 - τ) (min δ_c δ_r)]
      have hfront_sh : ∀ t ∈ Ico τ (τ + δ), -L < (-(3 / 4) : ℝ) * t := by
        intro t ht
        have ht_sub : t - τ < δ_c := by
          linarith only [ht.2, (min_le_right (3 / 5 - τ) (min δ_c δ_r)).trans (min_le_left _ _)]
        have : (t - τ) * (2 * (3 / 4 : ℝ)) < L + (-(3 / 4) : ℝ) * τ :=
          (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (3 / 4))).mp ht_sub
        linarith only [this, hc_lt_L]
      have hfront_sh_hi : ∀ t ∈ Ico τ (τ + δ), (-(3 / 4) : ℝ) * t < -(7 / 20) := by
        intro t ht; linarith only [ht.1, hτ_ge]
      have hfront_R : ∀ t ∈ Ico (τ - 1 / 2) ((τ - 1 / 2) + δ),
          brV₁' = ![0, 0] ∨ um' * t < L := by
        intro t ht; right
        have ht_sub : t - (τ - 1 / 2) < δ_r := by
          linarith only [ht.2, (min_le_right (3 / 5 - τ) (min δ_c δ_r)).trans (min_le_right _ _)]
        have : (t - (τ - 1 / 2)) * (2 * um') < L - um' * (τ - 1 / 2) :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * um')).mp ht_sub
        linarith only [this, hR_lt_L]
      have hfront_rf : ∀ s ∈ Ico (τ - 1 / 2) ((τ - 1 / 2) + δ),
          -(7 / 20 : ℝ) < brL₀ * s := by
        intro s hs
        have hs_lt : s < 1 / 10 := by linarith only [hs.2, hδ_T]
        have hs_nn : 0 ≤ s := (sub_nonneg.mpr hτ_ge).trans hs.1
        have h1 : (2 * Real.sqrt 2) * s ≤ 3 * (1 / 10 : ℝ) :=
          mul_le_mul (by linarith only [br_s2_hi]) hs_lt.le hs_nn (by norm_num)
        rw [br_l0_eq]
        linarith only [h1]
      obtain ⟨segs_rf, hc_rf_raw⟩ := isSWChain_left_raref1 (b₀ := 1) (τ := τ - 1 / 2) (δ := δ)
        (L := 7 / 20) (Vₗ := brV₀star) (V₀ := brV₀') (W := brWRaref) (by norm_num)
        (sub_nonneg.mpr hτ_ge) hδ (by norm_num) br_R1' br_r0_le hfront_rf fun s _ x _ ↦ rfl
      have hc_rf_sh := isSWChain_shift (t₀ := 1 / 2) hc_rf_raw
      rw [sub_add_cancel] at hc_rf_sh
      have hc_rf : IsSWChain 1 1 τ δ brWbar (fun _ ↦ -(7 / 20)) (fun _ ↦ 0)
          (fun _ ↦ 0) (fun _ ↦ 0) brV₀star brV₀' segs_rf :=
        isSWChain_congr_on hδ hc_rf_sh fun t ht x hx ↦ by
          rcases eq_or_lt_of_le (hτ_ge.trans ht.1) with rfl | ht_gt
          · have hx_c : ¬ x < (-(3 / 4) : ℝ) * (1 / 2) := by linarith only [hx.1]
            simp only [brWbar, le_refl, ↓reduceIte, brWstar, damWaveProfile_def,
              show ¬ (1 / 2 : ℝ) ≤ 0 by norm_num, hx.2, br_c1_V, hx_c, brWRaref,
              show (1 / 2 : ℝ) - 1 / 2 ≤ 0 by norm_num]
          · simp only [brWbar, ht_gt.not_ge, ↓reduceIte, hx.1.not_gt, hx.2]
      have hc_sh : IsSWChain 1 1 τ δ brWbar (fun _ ↦ -L) (fun _ ↦ -(7 / 20))
          (fun _ ↦ 0) (fun _ ↦ 0) brVₗ brV₀star
          [⟨.shock (-(3 / 4)), brVₗ, brV₀star, -(3 / 4), -(3 / 4)⟩] := by
        let α_c : ℝ → ℝ := fun t ↦ (-(3 / 4) : ℝ) * t
        have hc_deriv : ∀ t : ℝ, HasDerivAt α_c (-(3 / 4)) t := fun t ↦ by
          simpa [α_c] using (hasDerivAt_id t).const_mul (-(3 / 4) : ℝ)
        have hsL := isSWStrip_const (g := 1) (b_bed := 1) (W := brWbar) (V := brVₗ) hδ
          (by norm_num [brVₗ]) (fun t ht ↦ (hfront_sh t ht).le)
          ((hasDerivAt_const τ (-L)).hasDerivWithinAt)
          ((hc_deriv τ).hasDerivWithinAt)
          (fun t _ ↦ hasDerivAt_const t (-L))
          (fun t _ ↦ hc_deriv t)
          continuousOn_const continuousOn_const tendsto_const_nhds tendsto_const_nhds
          (fun t ht x hx ↦ by
            have ht_gt : 1 / 2 < t := hτ_ge.trans_lt ht.1
            have hx7 : x < -(7 / 20) := hx.2.trans (hfront_sh_hi t ⟨ht.1.le, ht.2⟩)
            simp only [brWbar, ht_gt.not_ge, ↓reduceIte, hx7, brWShock,
              (by linarith only [ht_gt] : ¬ t ≤ 0), hx.2])
          (fun _ x hx ↦ by
            have ht_pos : 0 < τ := lt_of_lt_of_le (by norm_num) hτ_ge
            have hx7 : x < -(7 / 20) :=
              hx.2.trans (hfront_sh_hi τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩)
            by_cases hτ_half : τ ≤ 1 / 2
            · simp only [brWbar, hτ_half, ↓reduceIte, brWstar, damWaveProfile_def, ht_pos.not_ge,
                show x < 0 by linarith only [hx7], br_c1_V, hx.2]
            · simp only [brWbar, hτ_half, ↓reduceIte, hx7, brWShock, ht_pos.not_ge, hx.2])
        have hsR := isSWStrip_const (g := 1) (b_bed := 1) (W := brWbar) (V := brV₀star) hδ
          (by norm_num [brV₀star]) (fun t ht ↦ (hfront_sh_hi t ht).le)
          ((hc_deriv τ).hasDerivWithinAt)
          ((hasDerivAt_const τ (-(7 / 20))).hasDerivWithinAt)
          (fun t _ ↦ hc_deriv t)
          (fun t _ ↦ hasDerivAt_const t (-(7 / 20)))
          continuousOn_const continuousOn_const tendsto_const_nhds tendsto_const_nhds
          (fun t ht x hx ↦ by
            have ht_gt : 1 / 2 < t := hτ_ge.trans_lt ht.1
            simp only [brWbar, ht_gt.not_ge, ↓reduceIte, hx.2, brWShock,
              (by linarith only [ht_gt] : ¬ t ≤ 0), hx.1.not_gt])
          (fun _ x hx ↦ by
            have ht_pos : 0 < τ := lt_of_lt_of_le (by norm_num) hτ_ge
            by_cases hτ_half : τ ≤ 1 / 2
            · simp only [brWbar, hτ_half, ↓reduceIte, brWstar, damWaveProfile_def, ht_pos.not_ge,
                show x < 0 by linarith only [hx.2], br_c1_V, hx.1.not_gt]
            · simp only [brWbar, hτ_half, ↓reduceIte, hx.2, brWShock, ht_pos.not_ge, hx.1.not_gt])
        have hLax : IsLaxShock 1 (-(3 / 4)) brVₗ brV₀star := by
          rw [← br_c1_star]; exact isOneShock_isLaxShock (by norm_num) br_S1_star
        have hc1_sh : IsSWChain 1 1 τ δ brWbar (fun _ ↦ -L) α_c (fun _ ↦ 0)
            (fun _ ↦ -(3 / 4)) brVₗ brVₗ [] :=
          IsSWChain.nondeg (hfront_sh τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩) hsL
        have hc2_sh : IsSWChain 1 1 τ δ brWbar α_c (fun _ ↦ -(7 / 20)) (fun _ ↦ -(3 / 4))
            (fun _ ↦ 0) brV₀star brV₀star [] :=
          IsSWChain.nondeg (hfront_sh_hi τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩) hsR
        simpa using IsSWChain.join hc1_sh hc2_sh (Or.inr (Or.inr ⟨hLax, rfl⟩))
      obtain ⟨segs_R, hc_R_raw⟩ := isSWChain_rightVac (b₁ := 89 / 10) (τ := τ - 1 / 2) (δ := δ)
        (L := L) (V₁ := brV₁') (W := brWVac) (by norm_num) (sub_nonneg.mpr hτ_ge) hδ hL
        (Or.inr br_vac') hfront_R fun s _ x _ ↦ rfl
      have hc_R_sh := isSWChain_shift (t₀ := 1 / 2) hc_R_raw
      rw [sub_add_cancel] at hc_R_sh
      have hc_R : IsSWChain 1 (89 / 10) τ δ brWbar (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0) (fun _ ↦ 0)
          brV₁' ![0, 0] segs_R :=
        isSWChain_congr_on hδ hc_R_sh fun t ht x hx ↦ by
          rcases eq_or_lt_of_le (hτ_ge.trans ht.1) with rfl | ht_gt
          · have hrv :
                rarefactionVacuumProfile 1 (brV₁star 0) (brV₁star 1) x (1 / 2) = ![0, 0] := by
              simpa [brV₁star] using
                rarefactionVacuumProfile_zero_state_branch 1 x (1 / 2) (by norm_num) hx.1.le
            simp only [brWbar, le_refl, ↓reduceIte, brWstar, damWaveProfile_def,
              show ¬ (1 / 2 : ℝ) ≤ 0 by norm_num, hx.1.not_gt, hrv]
            simp [brWVac, rarefactionVacuumProfile_def]
          · simp only [brWbar, ht_gt.not_ge, ↓reduceIte,
              show ¬ x < -(7 / 20 : ℝ) by linarith only [hx.1], hx.1.not_gt]
      refine ⟨δ, hδ, hδ_T, brV₀', brV₁', by norm_num [brV₀', brH₀', brA],
        by norm_num [brV₁', brH₁'], br_SW', br_adm', _, segs_R,
        IsSWChain.join hc_sh hc_rf (Or.inl ⟨rfl, rfl⟩), hc_R⟩

private def brDSh : ℝ := (3 / 4 : ℝ) * (swEnergy 1 1 brV₀star - swEnergy 1 1 brVₗ)
private def brDSub : ℝ :=
  swEnergyFlux 1 1 brV₀star - swEnergyFlux 1 1 brV₀' + swEnergyFlux 1 (89 / 10) brV₁'

private lemma br_deriv_Wstar :
    HasDerivWithinAt (fun t ↦ intervalTotalEnergy 1 (bedStep 1 (89 / 10)) brWstar 1 t)
      brDSh (Ici (1 / 2)) (1 / 2) := by
  let F : ℝ → ℝ := fun t ↦
    ((-(3 / 4) : ℝ) * t - (-1)) * swEnergy 1 1 brVₗ +
      (0 - (-(3 / 4) : ℝ) * t) * swEnergy 1 1 brV₀star
  have hF_deriv : HasDerivWithinAt F brDSh (Ici (1 / 2)) (1 / 2) := by
    have h1_at : HasDerivAt (fun t : ℝ ↦ (-(3 / 4) : ℝ) * t - (-1)) (-(3 / 4)) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (-(3 / 4))).sub_const (-1)
    have hs_at : HasDerivAt (fun t : ℝ ↦ (-(3 / 4) : ℝ) * t) (-(3 / 4)) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (-(3 / 4))
    have h2_at : HasDerivAt (fun t : ℝ ↦ 0 - (-(3 / 4) : ℝ) * t) (3 / 4) (1 / 2) :=
      ((hasDerivAt_const (1 / 2 : ℝ) 0).fun_sub hs_at).congr_deriv (by ring)
    have hF_at : HasDerivAt F brDSh (1 / 2) :=
      ((h1_at.mul_const (swEnergy 1 1 brVₗ)).fun_add
        (h2_at.mul_const (swEnergy 1 1 brV₀star))).congr_deriv (by dsimp [brDSh]; ring)
    exact hF_at.hasDerivWithinAt
  have hev : (fun t ↦ intervalTotalEnergy 1 (bedStep 1 (89 / 10)) brWstar 1 t) =ᶠ[𝓝[≥] (1 / 2 : ℝ)]
      F := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 5)] with t
      (ht_lt : t < 3 / 5) (ht_ge : (1 / 2 : ℝ) ≤ t)
    have ht_pos : 0 < t := by linarith only [ht_ge]
    have hL_c : (-1 : ℝ) < (-(3 / 4) : ℝ) * t := by linarith only [ht_lt]
    have hc_0 : (-(3 / 4) : ℝ) * t < 0 := by linarith only [ht_ge]
    have hi1 : IntervalIntegrable (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (brWstar x t))
        volume (-1) ((-(3 / 4) : ℝ) * t) :=
      (intervalIntegrable_const (c := swEnergy 1 1 brVₗ)).congr_ae (by
        rw [uIoc_of_le hL_c.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_ne_real_branch ((-(3 / 4) : ℝ) * t)] with x hxc hx_mem
        have hxc' := lt_of_le_of_ne hx_mem.2 hxc
        have hx_neg : x < 0 := lt_of_le_of_lt hx_mem.2 hc_0
        simp only [brWstar, damWaveProfile_def, ht_pos.not_ge, ↓reduceIte,
          hx_neg, br_c1_V, hxc', bedStep_of_lt])
    have hi2 : IntervalIntegrable (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (brWstar x t))
        volume ((-(3 / 4) : ℝ) * t) 0 :=
      (intervalIntegrable_const (c := swEnergy 1 1 brV₀star)).congr_ae (by
        rw [uIoc_of_le hc_0.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_ne_real_branch 0] with x hx0 hx_mem
        have hx_neg : x < 0 := lt_of_le_of_ne hx_mem.2 hx0
        simp only [brWstar, damWaveProfile_def, ht_pos.not_ge, ↓reduceIte,
          hx_neg, br_c1_V, hx_mem.1.not_gt, bedStep_of_lt])
    have hi3 : IntervalIntegrable (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (brWstar x t))
        volume 0 1 :=
      (intervalIntegrable_const (c := 0)).congr_ae (by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), EventuallyEq,
          ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with x hx_mem
        simp only [brWstar, damWaveProfile_def, ht_pos.not_ge, ↓reduceIte,
          hx_mem.1.not_gt, brV₁star, Matrix.cons_val_zero, Matrix.cons_val_one,
          rarefactionVacuumProfile_zero_state_branch 1 x t ht_pos hx_mem.1.le, swEnergy_pair]
        norm_num)
    rw [intervalTotalEnergy_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hae1 : ∀ᵐ x ∂volume, x ∈ uIoc (-1) ((-(3 / 4) : ℝ) * t) →
        swEnergy 1 (bedStep 1 (89 / 10) x) (brWstar x t) = swEnergy 1 1 brVₗ := by
      rw [uIoc_of_le hL_c.le]
      filter_upwards [ae_ne_real_branch ((-(3 / 4) : ℝ) * t)] with x hxc hx_mem
      have hxc' := lt_of_le_of_ne hx_mem.2 hxc
      have hx_neg : x < 0 := lt_of_le_of_lt hx_mem.2 hc_0
      simp only [brWstar, damWaveProfile_def, ht_pos.not_ge, ↓reduceIte,
        hx_neg, br_c1_V, hxc', bedStep_of_lt]
    have hae2 : ∀ᵐ x ∂volume, x ∈ uIoc ((-(3 / 4) : ℝ) * t) 0 →
        swEnergy 1 (bedStep 1 (89 / 10) x) (brWstar x t) = swEnergy 1 1 brV₀star := by
      rw [uIoc_of_le hc_0.le]
      filter_upwards [ae_ne_real_branch 0] with x hx0 hx_mem
      have hx_neg : x < 0 := lt_of_le_of_ne hx_mem.2 hx0
      simp only [brWstar, damWaveProfile_def, ht_pos.not_ge, ↓reduceIte,
        hx_neg, br_c1_V, hx_mem.1.not_gt, bedStep_of_lt]
    have hae3 : ∀ᵐ x ∂volume, x ∈ uIoc 0 1 →
        swEnergy 1 (bedStep 1 (89 / 10) x) (brWstar x t) = 0 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      filter_upwards with x hx_mem
      simp only [brWstar, damWaveProfile_def, ht_pos.not_ge, ↓reduceIte,
        hx_mem.1.not_gt, brV₁star, Matrix.cons_val_zero, Matrix.cons_val_one,
        rarefactionVacuumProfile_zero_state_branch 1 x t ht_pos hx_mem.1.le, swEnergy_pair]
      norm_num
    rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
      intervalIntegral.integral_congr_ae hae3, intervalIntegral.integral_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp [F]; ring
  exact hF_deriv.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin le_rfl)

private lemma br_deriv_Wbar :
    HasDerivWithinAt (fun t ↦ intervalTotalEnergy 1 (bedStep 1 (89 / 10)) brWbar 1 t)
      (brDSh + brDSub) (Ici (1 / 2)) (1 / 2) := by
  let W_sub := damLeftRarefactionProfile 1 brV₀star brV₀' brV₁'
  have hd_sub_lit := hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_lit
    (g := 1) (b₀ := 1) (b₁ := 89 / 10) (Vₗ := brV₀star) (V₀ := brV₀') (V₁ := brV₁') (L := 7 / 20)
    (by norm_num) br_R1' br_r0_le (by norm_num [brV₁', brH₁'])
    (by
      have h := br_vac'.2.2
      rwa [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at h)
    (by norm_num)
  have hd_sub_eq : brDSub =
      (swEnergyFlux 1 1 brV₀star - swEnergyFlux 1 1 brV₀' +
        (1 - 1) * 1 * (brV₀star 0 * brV₀star 1 - brV₀' 0 * brV₀' 1)) +
      (swEnergyFlux 1 (89 / 10) brV₁' + (1 - 1) * (89 / 10) * brV₁' 0 * brV₁' 1) := by
    simp [brDSub]
  rw [← hd_sub_eq] at hd_sub_lit
  have hd_sub_sh : HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy 1 (bedStep 1 (89 / 10)) W_sub (7 / 20) (t - 1 / 2))
      brDSub (Ici (1 / 2)) (1 / 2) := by
    have hder : HasDerivWithinAt (fun t : ℝ ↦ t - 1 / 2) 1 (Ici (1 / 2)) (1 / 2) :=
      (by simpa using (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2) :
        HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 (1 / 2)).hasDerivWithinAt
    have hcomp := hd_sub_lit.comp_of_eq (1 / 2) hder
      (fun t ht ↦ by change 0 ≤ t - 1 / 2; linarith [mem_Ici.mp ht]) (by norm_num)
    simpa [Function.comp_def, mul_one] using hcomp
  let G_sh : ℝ → ℝ := fun t ↦
    ((-(3 / 4) : ℝ) * t - (-1)) * swEnergy 1 1 brVₗ +
      (-(7 / 20 : ℝ) - (-(3 / 4) : ℝ) * t) * swEnergy 1 1 brV₀star
  have hd_G_sh : HasDerivWithinAt G_sh brDSh (Ici (1 / 2)) (1 / 2) := by
    have h1_at : HasDerivAt (fun t : ℝ ↦ (-(3 / 4) : ℝ) * t - (-1)) (-(3 / 4)) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (-(3 / 4))).sub_const (-1)
    have hs_at : HasDerivAt (fun t : ℝ ↦ (-(3 / 4) : ℝ) * t) (-(3 / 4)) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (-(3 / 4))
    have h2_at : HasDerivAt (fun t : ℝ ↦ -(7 / 20 : ℝ) - (-(3 / 4) : ℝ) * t) (3 / 4) (1 / 2) :=
      ((hasDerivAt_const (1 / 2 : ℝ) (-(7 / 20 : ℝ))).fun_sub hs_at).congr_deriv (by ring)
    have hG_at : HasDerivAt G_sh brDSh (1 / 2) :=
      ((h1_at.mul_const (swEnergy 1 1 brVₗ)).fun_add
        (h2_at.mul_const (swEnergy 1 1 brV₀star))).congr_deriv (by dsimp [brDSh]; ring)
    exact hG_at.hasDerivWithinAt
  let um' : ℝ := brV₁' 1 + 2 * Real.sqrt (1 * brV₁' 0)
  have hum'_pos : 0 < um' :=
    lt_of_lt_of_le br_vac'.2.1
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hsum := hd_G_sh.add hd_sub_sh
  let δ_end := min (3 / 5 : ℝ) (1 / 2 + (7 / 20) / (um' + 1))
  have hlt_end : (1 / 2 : ℝ) < δ_end :=
    lt_min (by norm_num) (lt_add_of_pos_right _ (div_pos (by norm_num) (by positivity)))
  have hev : (fun t ↦ intervalTotalEnergy 1 (bedStep 1 (89 / 10)) brWbar 1 t) =ᶠ[𝓝[≥] (1 / 2 : ℝ)]
      fun t ↦ G_sh t + intervalTotalEnergy 1 (bedStep 1 (89 / 10)) W_sub (7 / 20) (t - 1 / 2) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hlt_end] with t (ht_lt : t < δ_end) (ht_ge : (1 / 2 : ℝ) ≤ t)
    have ht_mem : t ∈ Icc (1 / 2 : ℝ) (3 / 5) := ⟨ht_ge, ht_lt.le.trans (min_le_left _ _)⟩
    have ht_pos : 0 < t := by linarith only [ht_mem.1]
    have hL_c : (-1 : ℝ) < (-(3 / 4) : ℝ) * t := by linarith only [ht_mem.2]
    have hc_7 : (-(3 / 4) : ℝ) * t < -(7 / 20) := by linarith only [ht_mem.1]
    have hum_lt : um' * (t - 1 / 2) < 7 / 20 := by
      have h1 : t - 1 / 2 < (7 / 20) / (um' + 1) := by
        linarith only [ht_lt, min_le_right (3 / 5 : ℝ) (1 / 2 + (7 / 20) / (um' + 1))]
      have h2 : (t - 1 / 2) * (um' + 1) < 7 / 20 :=
        (lt_div_iff₀ (by positivity : 0 < um' + 1)).mp h1
      have hle : um' * (t - 1 / 2) ≤ (t - 1 / 2) * (um' + 1) := by
        have h0 : 0 ≤ t - 1 / 2 := by linarith only [ht_mem.1]
        linarith only [h0, mul_le_mul_of_nonneg_right (by norm_num : um' ≤ um' + 1) h0]
      linarith only [h2, hle]
    have hWbar_sh1 : ∀ᵐ x ∂volume, x ∈ uIoc (-1) (-(7 / 20)) →
        swEnergy 1 (bedStep 1 (89 / 10) x) (brWbar x t) = swEnergy 1 1 (brWShock x t) := by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ -(7 / 20))]
      filter_upwards [ae_ne_real_branch (-(7 / 20))] with x hx7 hx_mem
      have hlt7 := lt_of_le_of_ne hx_mem.2 hx7
      rw [br_Wbar_hi x t ht_mem]
      simp [hlt7, show x < 0 by linarith only [hlt7]]
    have hi_sh : IntervalIntegrable (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (brWbar x t))
        volume (-1) (-(7 / 20)) :=
      (intervalIntegrable_step_shock ht_pos (by norm_num) (swEnergy 1 1)).congr_ae
        (((ae_restrict_iff' measurableSet_uIoc).mpr hWbar_sh1).mono fun _ h ↦ h.symm)
    have hWbar_mid : ∀ᵐ x ∂volume, x ∈ uIoc (-(7 / 20)) (7 / 20) →
        swEnergy 1 (bedStep 1 (89 / 10) x) (brWbar x t) =
          swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x (t - 1 / 2)) := by
      rw [uIoc_of_le (by norm_num : (-(7 / 20) : ℝ) ≤ 7 / 20)]
      filter_upwards with x hx_mem
      rw [br_Wbar_hi x t ht_mem]
      have hnot7 : ¬ x < -(7 / 20) := hx_mem.1.not_gt
      simp only [hnot7, ↓reduceIte]
      rcases eq_or_lt_of_le ht_ge with rfl | ht_gt
      · have hs_z : (1 / 2 : ℝ) - 1 / 2 = 0 := sub_self _
        by_cases hx0 : x < 0
        · simp only [hx0, ↓reduceIte, hs_z, brWRaref, le_refl, W_sub,
            damLeftRarefactionProfile_of_le_zero]
        · simp only [hx0, ↓reduceIte, hs_z, brWVac, rarefactionVacuumProfile_def, le_refl, W_sub,
            damLeftRarefactionProfile_of_le_zero]
      · have hs_pos : 0 < t - 1 / 2 := sub_pos.mpr ht_gt
        by_cases hx0 : x < 0
        · simp only [hx0, ↓reduceIte, brWRaref, hs_pos.not_ge, W_sub, damLeftRarefactionProfile_def,
            brL₀, brR₀]
          rfl
        · simp only [hx0, ↓reduceIte, brWVac, W_sub, damLeftRarefactionProfile_def, hs_pos.not_ge]
    have hi_mid : IntervalIntegrable (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (brWbar x t))
        volume (-(7 / 20)) (7 / 20) := by
      rcases eq_or_lt_of_le ht_ge with rfl | ht_gt
      · have hs_z : (1 / 2 : ℝ) - 1 / 2 = 0 := sub_self _
        have hi_bedL : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x ((1 / 2 : ℝ) - 1 / 2)))
            volume (-(7 / 20)) 0 :=
          (intervalIntegrable_const (c := swEnergy 1 1 brV₀star)).congr_ae (by
            rw [uIoc_of_le (by norm_num : (-(7 / 20) : ℝ) ≤ 0), EventuallyEq,
              ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [ae_ne_real_branch 0] with x hx0 hx_mem
            have hx_lt : x < 0 := lt_of_le_of_ne hx_mem.2 hx0
            simp only [W_sub, hs_z, damLeftRarefactionProfile_of_le_zero _ _ _ _ le_rfl,
              hx_lt, ↓reduceIte, bedStep_of_lt _ _ _ hx_lt])
        have hi_bedR : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x ((1 / 2 : ℝ) - 1 / 2)))
            volume 0 (7 / 20) :=
          (intervalIntegrable_const (c := 0)).congr_ae (by
            rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 20), EventuallyEq,
              ae_restrict_iff' measurableSet_Ioc]
            filter_upwards with x hx_mem
            simp only [W_sub, hs_z, damLeftRarefactionProfile_of_le_zero _ _ _ _ le_rfl,
              hx_mem.1.not_gt, ↓reduceIte, swEnergy_pair]
            norm_num)
        exact (hi_bedL.trans hi_bedR).congr_ae
          (((ae_restrict_iff' measurableSet_uIoc).mpr hWbar_mid).mono fun _ h ↦ h.symm)
      · have hs_pos : 0 < t - 1 / 2 := sub_pos.mpr ht_gt
        have hs_lt : t - 1 / 2 < 1 / 10 := by
          have ht_35 : t < 3 / 5 := lt_of_lt_of_le ht_lt (min_le_left _ _)
          linarith only [ht_35]
        let l₁ : ℝ := brV₀star 1 - Real.sqrt (1 * brV₀star 0)
        let r₁ : ℝ := brV₀' 1 - Real.sqrt (1 * brV₀' 0)
        have h7_lt : -(7 / 20 : ℝ) < l₁ * (t - 1 / 2) := by
          have h1 : (2 * Real.sqrt 2) * (t - 1 / 2) ≤ 3 * (1 / 10 : ℝ) :=
            mul_le_mul (by linarith only [br_s2_hi]) hs_lt.le hs_pos.le (by norm_num)
          change -(7 / 20 : ℝ) < brL₀ * (t - 1 / 2)
          rw [br_l0_eq]; linarith only [h1]
        have hl_lt_r : l₁ * (t - 1 / 2) ≤ r₁ * (t - 1 / 2) :=
          mul_le_mul_of_nonneg_right br_l0_lt_r0.le hs_pos.le
        have hr_le_0 : r₁ * (t - 1 / 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg br_r0_le hs_pos.le
        have hcont_fanL : Continuous
            (fun x ↦ swEnergy 1 1
              (rarefactionOneFan 1 (brV₀star 0) (brV₀star 1) (x / (t - 1 / 2)))) := by
          simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]
          fun_prop
        have hi_L1 : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x (t - 1 / 2)))
            volume (-(7 / 20)) (l₁ * (t - 1 / 2)) :=
          (intervalIntegrable_const (c := swEnergy 1 1 brV₀star)).congr_ae (by
            rw [uIoc_of_le h7_lt.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [ae_ne_real_branch (l₁ * (t - 1 / 2))] with x hxl hx_mem
            have hlt_l := lt_of_le_of_ne hx_mem.2 hxl
            have hx0 : x < 0 := hlt_l.trans_le (hl_lt_r.trans hr_le_0)
            simp only [W_sub, damLeftRarefactionProfile_def, hs_pos.not_ge, ↓reduceIte, hx0,
              l₁, hlt_l, bedStep_of_lt _ _ _ hx0])
        have hi_L2 : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x (t - 1 / 2)))
            volume (l₁ * (t - 1 / 2)) (r₁ * (t - 1 / 2)) :=
          (hcont_fanL.intervalIntegrable (l₁ * (t - 1 / 2)) (r₁ * (t - 1 / 2))).congr_ae (by
            rw [uIoc_of_le hl_lt_r, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [ae_ne_real_branch (r₁ * (t - 1 / 2))] with x hxr hx_mem
            have hlt_r := lt_of_le_of_ne hx_mem.2 hxr
            have hx0 : x < 0 := hlt_r.trans_le hr_le_0
            simp only [W_sub, damLeftRarefactionProfile_def, hs_pos.not_ge, ↓reduceIte, hx0,
              l₁, r₁, hx_mem.1.not_gt, hlt_r, bedStep_of_lt _ _ _ hx0])
        have hi_L3 : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x (t - 1 / 2)))
            volume (r₁ * (t - 1 / 2)) 0 :=
          (intervalIntegrable_const (c := swEnergy 1 1 brV₀')).congr_ae (by
            rw [uIoc_of_le hr_le_0, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [ae_ne_real_branch 0] with x hx0_ne hx_mem
            have hx0 := lt_of_le_of_ne hx_mem.2 hx0_ne
            have hnot_r : ¬ x < r₁ * (t - 1 / 2) := hx_mem.1.not_gt
            have hnot_l : ¬ x < l₁ * (t - 1 / 2) :=
              not_lt_of_gt (hl_lt_r.trans_lt hx_mem.1)
            simp only [W_sub, damLeftRarefactionProfile_def, hs_pos.not_ge, ↓reduceIte, hx0,
              l₁, r₁, hnot_l, hnot_r, bedStep_of_lt _ _ _ hx0])
        let lv := (brV₁' 1 - Real.sqrt (1 * brV₁' 0)) * (t - 1 / 2)
        have hlam1 : 0 ≤ brV₁' 1 - Real.sqrt (1 * brV₁' 0) := by
          have h := br_vac'.2.2
          rwa [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at h
        have h0_lv : 0 ≤ lv := mul_nonneg hlam1 hs_pos.le
        have hlv_um : lv ≤ um' * (t - 1 / 2) :=
          mul_le_mul_of_nonneg_right (by dsimp [um']; linarith [Real.sqrt_nonneg (1 * brV₁' 0)])
            hs_pos.le
        have hcont_fanR : Continuous
            (fun x ↦ swEnergy 1 (89 / 10)
              (rarefactionOneFan 1 (brV₁' 0) (brV₁' 1) (x / (t - 1 / 2)))) := by
          simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]
          fun_prop
        have hi_R1 : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x (t - 1 / 2)))
            volume 0 lv :=
          (intervalIntegrable_const (c := swEnergy 1 (89 / 10) brV₁')).congr_ae (by
            rw [uIoc_of_le h0_lv, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [ae_ne_real_branch lv] with x hxl hx_mem
            have hlt_lv := lt_of_le_of_ne hx_mem.2 hxl
            simp only [W_sub, damLeftRarefactionProfile_def, hs_pos.not_ge, ↓reduceIte,
              hx_mem.1.not_gt, rarefactionVacuumProfile_def, lv, hlt_lv,
              bedStep_of_not_lt _ _ _ hx_mem.1.not_gt]
            rw [show ![brV₁' 0, brV₁' 1] = brV₁' by ext i; fin_cases i <;> rfl])
        have hi_R2 : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x (t - 1 / 2)))
            volume lv (um' * (t - 1 / 2)) :=
          (hcont_fanR.intervalIntegrable lv (um' * (t - 1 / 2))).congr_ae (by
            rw [uIoc_of_le hlv_um, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [ae_ne_real_branch (um' * (t - 1 / 2))] with x hxr hx_mem
            have hx_nn : ¬ x < 0 := not_lt_of_gt (h0_lv.trans_lt hx_mem.1)
            have hlt_um := lt_of_le_of_ne hx_mem.2 hxr
            simp only [W_sub, damLeftRarefactionProfile_def, hs_pos.not_ge, ↓reduceIte, hx_nn,
              rarefactionVacuumProfile_def, lv, um', hx_mem.1.not_gt, hlt_um,
              bedStep_of_not_lt _ _ _ hx_nn])
        have hi_R3 : IntervalIntegrable
            (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (W_sub x (t - 1 / 2)))
            volume (um' * (t - 1 / 2)) (7 / 20) :=
          (intervalIntegrable_const (c := 0)).congr_ae (by
            rw [uIoc_of_le hum_lt.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards with x hx_mem
            have hx_nn : ¬ x < 0 := not_lt_of_gt ((h0_lv.trans hlv_um).trans_lt hx_mem.1)
            have hnot_r : ¬ x < um' * (t - 1 / 2) := hx_mem.1.not_gt
            have hnot_l : ¬ x < lv := not_lt_of_gt (hlv_um.trans_lt hx_mem.1)
            simp only [W_sub, damLeftRarefactionProfile_def, hs_pos.not_ge, ↓reduceIte, hx_nn,
              rarefactionVacuumProfile_def, lv, um', hnot_l, hnot_r, swEnergy_pair]
            norm_num)
        exact (((hi_L1.trans hi_L2).trans hi_L3).trans ((hi_R1.trans hi_R2).trans hi_R3)).congr_ae
          (((ae_restrict_iff' measurableSet_uIoc).mpr hWbar_mid).mono fun _ h ↦ h.symm)
    have hWbar_end : ∀ᵐ x ∂volume, x ∈ uIoc (7 / 20) 1 →
        swEnergy 1 (bedStep 1 (89 / 10) x) (brWbar x t) = 0 := by
      rw [uIoc_of_le (by norm_num : (7 / 20 : ℝ) ≤ 1)]
      filter_upwards with x hx_mem
      have hx0 : 0 < x := by linarith only [hx_mem.1]
      rw [br_Wbar_hi x t ht_mem]
      simp only [show ¬ x < -(7 / 20 : ℝ) by linarith only [hx_mem.1], ↓reduceIte,
        hx0.not_gt, brWVac]
      rcases eq_or_lt_of_le ht_ge with rfl | ht_gt
      · have hs_z : (1 / 2 : ℝ) - 1 / 2 = 0 := sub_self _
        simp only [hs_z, rarefactionVacuumProfile_def, le_refl, ↓reduceIte, swEnergy_pair]
        norm_num
      · have hs_pos : 0 < t - 1 / 2 := sub_pos.mpr ht_gt
        have hnotr : ¬ x < (brV₁' 1 + 2 * Real.sqrt (1 * brV₁' 0)) * (t - 1 / 2) := by
          have : (brV₁' 1 + 2 * Real.sqrt (1 * brV₁' 0)) * (t - 1 / 2) < x :=
            hum_lt.trans hx_mem.1
          exact this.not_gt
        have hsq0 : 0 ≤ Real.sqrt (1 * brV₁' 0) := Real.sqrt_nonneg _
        have hnotl : ¬ x < (brV₁' 1 - Real.sqrt (1 * brV₁' 0)) * (t - 1 / 2) := by
          have : (brV₁' 1 - Real.sqrt (1 * brV₁' 0)) * (t - 1 / 2) ≤
              (brV₁' 1 + 2 * Real.sqrt (1 * brV₁' 0)) * (t - 1 / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
          linarith only [this, hum_lt, hx_mem.1]
        simp only [rarefactionVacuumProfile_def, hs_pos.not_ge, ↓reduceIte, hnotl, hnotr,
          swEnergy_pair]
        norm_num
    have hi_end : IntervalIntegrable (fun x ↦ swEnergy 1 (bedStep 1 (89 / 10) x) (brWbar x t))
        volume (7 / 20) 1 :=
      (intervalIntegrable_const (c := 0)).congr_ae
        (((ae_restrict_iff' measurableSet_uIoc).mpr hWbar_end).mono fun _ h ↦ h.symm)
    rw [intervalTotalEnergy_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hi_sh.trans hi_mid) hi_end,
      ← intervalIntegral.integral_add_adjacent_intervals hi_sh hi_mid,
      intervalIntegral.integral_congr_ae hWbar_mid,
      intervalIntegral.integral_congr_ae hWbar_end,
      intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero]
    have hi_sh1 : IntervalIntegrable (fun x ↦ swEnergy 1 1 (brWShock x t))
        volume (-1) ((-(3 / 4) : ℝ) * t) :=
      (intervalIntegrable_const (c := swEnergy 1 1 brVₗ)).congr_ae (by
        rw [uIoc_of_le hL_c.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_ne_real_branch ((-(3 / 4) : ℝ) * t)] with x hxc hx_mem
        simp only [brWShock, ht_pos.not_ge, ↓reduceIte, lt_of_le_of_ne hx_mem.2 hxc])
    have hi_sh2 : IntervalIntegrable (fun x ↦ swEnergy 1 1 (brWShock x t))
        volume ((-(3 / 4) : ℝ) * t) (-(7 / 20)) :=
      (intervalIntegrable_const (c := swEnergy 1 1 brV₀star)).congr_ae (by
        rw [uIoc_of_le hc_7.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with x hx_mem
        simp only [brWShock, ht_pos.not_ge, ↓reduceIte, hx_mem.1.not_gt])
    have hsh_eq :
        (∫ x in (-1 : ℝ)..-(7 / 20), swEnergy 1 (bedStep 1 (89 / 10) x) (brWbar x t)) = G_sh t := by
      rw [intervalIntegral.integral_congr_ae hWbar_sh1,
        ← intervalIntegral.integral_add_adjacent_intervals hi_sh1 hi_sh2]
      have ha1 : ∀ᵐ x ∂volume, x ∈ uIoc (-1) ((-(3 / 4) : ℝ) * t) →
          swEnergy 1 1 (brWShock x t) = swEnergy 1 1 brVₗ := by
        rw [uIoc_of_le hL_c.le]
        filter_upwards [ae_ne_real_branch ((-(3 / 4) : ℝ) * t)] with x hxc hx_mem
        simp only [brWShock, ht_pos.not_ge, ↓reduceIte, lt_of_le_of_ne hx_mem.2 hxc]
      have ha2 : ∀ᵐ x ∂volume, x ∈ uIoc ((-(3 / 4) : ℝ) * t) (-(7 / 20)) →
          swEnergy 1 1 (brWShock x t) = swEnergy 1 1 brV₀star := by
        rw [uIoc_of_le hc_7.le]
        filter_upwards with x hx_mem
        simp only [brWShock, ht_pos.not_ge, ↓reduceIte, hx_mem.1.not_gt]
      rw [intervalIntegral.integral_congr_ae ha1, intervalIntegral.integral_congr_ae ha2,
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        smul_eq_mul, smul_eq_mul]
    rw [hsh_eq, intervalTotalEnergy_def]
  exact hsum.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin le_rfl)

private lemma br_dsub_neg : brDSub < 0 := by
  have hV0s_flux : swEnergyFlux 1 1 brV₀star = 0 := by simp [swEnergyFlux_def, brV₀star]
  have hq_pos : 0 < brV₀' 0 * brV₀' 1 := by
    simp only [brV₀', Matrix.cons_val_zero, Matrix.cons_val_one, brH₀', brU₀', brA]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hfactor : brDSub = (brV₀' 0 * brV₀' 1) *
      ((brV₁' 0 + (89 / 10 : ℝ) + brV₁' 1 ^ 2 / 2) - (brV₀' 0 + 1 + brV₀' 1 ^ 2 / 2)) := by
    have hV1_prod : brV₁' 0 * brV₁' 1 = brV₀' 0 * brV₀' 1 := by
      simp only [brV₀', brV₁', Matrix.cons_val_zero, Matrix.cons_val_one, brH₁', brU₁']; ring
    rw [brDSub, hV0s_flux, zero_sub, swEnergyFlux_def, swEnergyFlux_def]
    have heq1 : 1 * brV₁' 1 * brV₁' 0 * (brV₁' 0 + (89 / 10 : ℝ)) + brV₁' 0 * (brV₁' 1 ^ 3 / 2) =
        (brV₁' 0 * brV₁' 1) * (1 * (brV₁' 0 + (89 / 10 : ℝ)) + brV₁' 1 ^ 2 / 2) := by ring
    have heq0 : 1 * brV₀' 1 * brV₀' 0 * (brV₀' 0 + 1) + brV₀' 0 * (brV₀' 1 ^ 3 / 2) =
        (brV₀' 0 * brV₀' 1) * (1 * (brV₀' 0 + 1) + brV₀' 1 ^ 2 / 2) := by ring
    rw [heq1, heq0, hV1_prod]
    ring
  have hjump_neg :
      (brV₁' 0 + (89 / 10 : ℝ) + brV₁' 1 ^ 2 / 2) - (brV₀' 0 + 1 + brV₀' 1 ^ 2 / 2) < 0 := by
    have hu1_sq : brU₁' ^ 2 < 1 / 25 := by
      dsimp [brU₁', brH₀', brU₀', brA]
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h0_nn : 0 ≤ brU₀' ^ 2 := sq_nonneg _
    dsimp [brV₀', brV₁', brH₀', brH₁', brA]
    norm_num
    linarith only [hu1_sq, h0_nn]
  rw [hfactor]
  exact mul_neg_of_pos_of_neg hq_pos hjump_neg

/-- Càdlàg-branching counterexample to Theorem 5.1 at positive time $\tau = 1 / 2$ when
$[b] < \underline{h}$: for the exact supercritical data
`(g, b₀, b₁, hₗ, uₗ) = (1, 1, 89/10, 1, 21/4)` of `counterexample_theorem5_1_boundary_minimizer`
(where $\underline{h} = 8 > 79/10 = [b]$ and `Wstar` with $V_0^* = (8, 0)$, $V_1^* = (0, 0)$,
$c_1^* = -3/4$ is the unique global minimizer over self-similar `damWaveProfile` solutions),
branching at $\tau = 1 / 2$ on `ℝ × [0, 3/5]` by launching a centered $1$-rarefaction from
$V_0^*$ to $V_0' = (2 (19999/10000)^2, (2/10000)\sqrt{2})$, an admissible stationary shadow wave
to $V_1' = (1/64, 64 h_0' u_0')$, and a $1$-rarefaction to vacuum yields an unrestricted weak PDE
solution `Vbar ∈ IsWeakDamSolutionCadlag` matching `Wstar` on $t \le 1/2$ with strictly smaller
forward energy derivative at $\tau = 1/2$, refuting `IsEnergyAdmissibleOn` over
`IsWeakDamSolutionCadlag`. -/
theorem counterexample_theorem5_1_cadlag_branching :
    let g : ℝ := 1
    let b₀ : ℝ := 1
    let b₁ : ℝ := 89 / 10
    let hₗ : ℝ := 1
    let uₗ : ℝ := 21 / 4
    let Vₗ : Fin 2 → ℝ := ![hₗ, uₗ]
    let V₀star : Fin 2 → ℝ := ![8, 0]
    let V₁star : Fin 2 → ℝ := ![0, 0]
    let Wstar := damWaveProfile g Vₗ V₀star V₁star
    let T : ℝ := 3 / 5
    0 < g ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 < hₗ ∧ 0 < uₗ ∧
      Real.sqrt (g * hₗ) ≤ uₗ ∧ maxDepthRoot g hₗ uₗ = 8 ∧ b₁ - b₀ < 8 ∧
      IsDamConnection g b₀ b₁ Vₗ V₀star V₁star ∧
      IsDamRiemannSolution g b₀ b₁ Vₗ Wstar ∧
      (∃ Vbar : ℝ → ℝ → Fin 2 → ℝ,
        IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ Vbar ∧
        (∀ t ≤ (1 / 2 : ℝ), ∀ x : ℝ, Wstar x t = Vbar x t) ∧
        ∃ dW dVbar : ℝ,
          HasDerivWithinAt (fun t ↦ intervalTotalEnergy g (bedStep b₀ b₁) Wstar 1 t)
            dW (Ici (1 / 2)) (1 / 2) ∧
          HasDerivWithinAt (fun t ↦ intervalTotalEnergy g (bedStep b₀ b₁) Vbar 1 t)
            dVbar (Ici (1 / 2)) (1 / 2) ∧
          dVbar < dW) ∧
      ¬ IsEnergyAdmissibleOn g (bedStep b₀ b₁) T (IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ) Wstar ∧
      ¬ IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
          (IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ) Wstar := by
  intro g b₀ b₁ hₗ uₗ Vₗ V₀star V₁star Wstar T
  have hsup : Real.sqrt (g * hₗ) ≤ uₗ := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num [uₗ], by norm_num [g, hₗ, uₗ]⟩
  have hagree_half : ∀ t ≤ (1 / 2 : ℝ), ∀ x : ℝ, brWstar x t = brWbar x t := by
    intro t ht x; simp only [brWbar, ht, ↓reduceIte]
  have hlt : brDSh + brDSub < brDSh := by linarith only [br_dsub_neg]
  have hconst_1 : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, 1 < |x| →
      Wstar x t = Wstar (-1) t ∨ Wstar x t = Wstar 1 t := by
    intro t ht x hx
    have hc_le : -1 < (-(3 / 4) : ℝ) * t := by
      dsimp [T] at ht; linarith only [ht.2]
    have hc_0 : (-(3 / 4) : ℝ) * t < 0 := by linarith only [ht.1]
    have hc1_loc : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀star 0) = -(3 / 4) := br_c1_V
    rcases lt_or_ge x 0 with hx_neg | hx_nn
    · have hxm1 : x < -1 := by rw [abs_of_neg hx_neg] at hx; linarith only [hx]
      left
      simp only [Wstar, damWaveProfile_def, ht.1.not_ge, ↓reduceIte, hx_neg,
        show (-1 : ℝ) < 0 by norm_num, hc1_loc, hxm1.trans hc_le, hc_le]
    · have hx1 : 1 < x := by rw [abs_of_nonneg hx_nn] at hx; linarith only [hx]
      right
      simp only [Wstar, damWaveProfile_def, ht.1.not_ge, ↓reduceIte, hx_nn.not_gt,
        show ¬ (1 : ℝ) < 0 by norm_num, V₁star, Matrix.cons_val_zero, Matrix.cons_val_one,
        rarefactionVacuumProfile_zero_state_branch g x t ht.1 hx_nn,
        rarefactionVacuumProfile_zero_state_branch g 1 t ht.1 (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hsup,
    root_eight_branch, by norm_num, br_conn_star, br_sol_star,
    ⟨brWbar, br_Wbar_weak, hagree_half, brDSh, brDSh + brDSub,
      br_deriv_Wstar, br_deriv_Wbar, hlt⟩, ?_, ?_⟩
  · intro hadm
    exact hadm 1 one_pos hconst_1 ⟨brWbar, br_Wbar_weak, 1 / 2, ⟨by norm_num, by norm_num [T]⟩,
      fun t ht x ↦ hagree_half t ht.le x, brDSh, brDSh + brDSub,
      br_deriv_Wstar, br_deriv_Wbar, hlt⟩
  · intro hadm
    have hbed : (fun x ↦ g * bedStep b₀ b₁ x) = bedStep b₀ b₁ := by ext x; simp [g]
    rw [hbed] at hadm
    exact hadm 1 one_pos hconst_1 ⟨brWbar, br_Wbar_weak, 1 / 2, ⟨by norm_num, by norm_num [T]⟩,
      fun t ht x ↦ hagree_half t ht.le x, brDSh, brDSh + brDSub,
      br_deriv_Wstar, br_deriv_Wbar, hlt⟩

end Papers.arxiv_2502_08329
