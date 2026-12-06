module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01795.MasterEquationMoments
public import Papers.arxiv_2501_01795.DiffusionalApprox
public import Papers.arxiv_2501_01795.NonlinearAutocatalysis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Asymptotic Comparisons and Comparative Statics (Sections 3 and 6)

Formalization of the remaining prose asymptotic claims and comparative statics from Section 3
(`(3.22)`, `(3.24)`, `(3.28)`) and Section 6 (`(2.23)–(2.24)` initial vs asymptotic growth,
and linear vs quadratic rectangular front/rear comparisons) of P. O. Mchedlov-Petrosyan and
L. N. Davydov (`arXiv:2501.01795v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.tendsto_diffMeanFormula_atTop`,
  `Papers.arxiv_2501_01795.tendsto_diffDispersionFormula_atTop`,
  `Papers.arxiv_2501_01795.tendsto_diffDispersionFormula_of_bounded_above`,
  `Papers.arxiv_2501_01795.exists_not_tendsto_diffDispersionFormula_div`:
  Asymptotic divergence of `(3.22)` and `(3.24)`, pure-diffusive linear scaling `~ 2ζt` under
  bounded-above support, and counterexample showing `~ 2ζt` fails without an upper support bound.
* `Papers.arxiv_2501_01795.diffTurningTime`,
  `Papers.arxiv_2501_01795.diffTurningTime_strictAnti_zeta`,
  `Papers.arxiv_2501_01795.diffTurningTime_strictAnti_ratio`,
  `Papers.arxiv_2501_01795.diffTurningTime_strictMono_alpha`:
  Comparative statics of the turning time `t_s` `(3.28)` in `ζ`, `k / |ν|`, and `α`.
* `Papers.arxiv_2501_01795.gaussianKernel_initial_deriv`,
  `Papers.arxiv_2501_01795.gaussianKernel_exp_dominates_linear`,
  `Papers.arxiv_2501_01795.gaussianKernel_dispersion_superexponential`:
  Initial linear growth vs asymptotic exponential / super-exponential dominance for `(2.23)-(2.24)`.
* `Papers.arxiv_2501_01795.quadRect_front_dominates_linearRect_front`,
  `Papers.arxiv_2501_01795.quadRect_rear_dominates_linearRect_rear`,
  `Papers.arxiv_2501_01795.linearRect_rear_decay_rate_vs_quadRect`:
  Front-edge, rear-edge, and width-dependence comparisons between `(5.15)-(5.17)` and `(5.36)`.

## Source correspondence

* Section 3 (around `(3.22)`, `(3.24)`, `(3.28)`) and Section 6 (around `(2.23)-(2.24)` and
  `(5.15)-(5.36)`) in `main.tex` (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real MeasureTheory Filter Set
open scoped Topology

section DiffusionalAsymptotics

private theorem exp_ge_cube_bound {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 27 ≤ Real.exp u := by
  have h1 : 1 + u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
  have h3 : (1 + u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have hex : (Real.exp (u / 3)) ^ 3 = Real.exp u := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hc : u ^ 3 / 27 ≤ (1 + u / 3) ^ 3 := by
    nlinarith [sq_nonneg u, pow_nonneg hu 3]
  linarith

private theorem tendsto_exp_mul_div_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (a * t) / t ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (show 0 < a ^ 3 / 27 by
    positivity))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := exp_ge_cube_bound (mul_pos ha ht).le
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  dsimp only [id_eq]
  nlinarith [show (a * t) ^ 3 / 27 = (a ^ 3 / 27 * t) * t ^ 2 by ring]

/-- General asymptotic growth (`line 208`): even for negative drift `ν < 0`, the diffusional mean
productivity `(3.22)` diverges to `+∞` whenever `0 < k`, `0 < ζ`. -/
theorem tendsto_diffMeanFormula_atTop {k ζ : ℝ} (hk : 0 < k) (hζ : 0 < ζ) (ν : ℝ)
    {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) :
    Tendsto (diffMeanFormula k ν ζ f₀) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (((tendsto_id.const_mul_atTop (mul_pos hζ hk)).atTop_add
    tendsto_const_nhds : Tendsto (fun t : ℝ ↦ (ζ * k) * t + (tiltedMoment f₀ 1 0 - |ν|))
      atTop atTop))
  filter_upwards [eventually_ge_atTop (max 1 (|ν| / (ζ * k)))] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have h_tilt : tiltedMoment f₀ 1 0 ≤ tiltedMoment f₀ 1 (k * t) :=
    monotone_tiltedMoment_one hf_nn hf_int1 hf_exp (mul_nonneg hk.le (zero_le_one.trans ht1))
  have h_quad : (ζ * k) * t - |ν| ≤ ν * t + ζ * k * t ^ 2 := by
    have hnu : -|ν| * t ≤ ν * t := mul_le_mul_of_nonneg_right (neg_abs_le ν) (zero_le_one.trans ht1)
    have hk0 : 0 ≤ ζ * k * t - |ν| := by
      have := (div_le_iff₀ (mul_pos hζ hk)).mp ((le_max_right _ _).trans ht)
      linarith
    nlinarith [show ζ * k * t ^ 2 - |ν| * t = (ζ * k * t - |ν|) * t by ring]
  rw [diffMeanFormula_def]; dsimp only [id_eq]; linarith

/-- Unconditional asymptotic divergence of the diffusional dispersion `(3.24)` (`main.tex:213`):
for `0 < k`, `0 < ζ`, `f₀ ≥ 0`, `∫ f₀ = 1`, and all exponential moments integrable,
`diffDispersionFormula k ζ f₀ t → +∞` as `t → +∞` (without any support bound on `f₀`). -/
theorem tendsto_diffDispersionFormula_atTop {k ζ : ℝ} (hk : 0 < k) (hζ : 0 < ζ)
    {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) :
    Tendsto (diffDispersionFormula k ζ f₀) atTop atTop := by
  have hζk : 0 < 2 * ζ / k := by positivity
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop hk).const_mul_atTop hζk)
  filter_upwards with t
  rw [diffDispersionFormula_def]
  have hk_eq : (2 * ζ / k) * (k * t) = 2 * ζ * t := by field_simp [hk.ne']
  dsimp only [Function.comp_def, id_eq]
  linarith [tiltedVariance_nonneg hf_nn hf_int1 hf_exp (k * t)]

/-- Purely diffusive asymptotic scaling (`main.tex:74, 213`): for `f₀` supported in `(-∞, M]` with
`0 < k`, `0 < ζ`, the dispersion `(3.24)` is asymptotically equivalent to `2ζt` and diverges to
`+∞`. -/
theorem tendsto_diffDispersionFormula_of_bounded_above {k ζ : ℝ} (hk : 0 < k) (hζ : 0 < ζ)
    {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {M : ℝ} (hsupp : ∀ z : ℝ, M < z → f₀ z = 0) :
    Tendsto (fun t : ℝ ↦ diffDispersionFormula k ζ f₀ t / (2 * ζ * t)) atTop (𝓝 1) ∧
    Tendsto (diffDispersionFormula k ζ f₀) atTop atTop := by
  obtain ⟨B₂, hB₂⟩ := abs_tiltedMoment_le_of_bounded_above hf_nn hf_int1 hf_exp hsupp 2
  have h_var_bd : ∀ t ≥ k⁻¹, 0 ≤ tiltedVariance f₀ (k * t) ∧ tiltedVariance f₀ (k * t) ≤ B₂ := by
    intro t ht
    have hkt1 : 1 ≤ k * t := (mul_inv_cancel₀ hk.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left ht hk.le)
    refine ⟨tiltedVariance_nonneg hf_nn hf_int1 hf_exp (k * t), ?_⟩
    rw [tiltedVariance_def]
    have h2 := (le_abs_self (tiltedMoment f₀ 2 (k * t))).trans (hB₂ (k * t) hkt1)
    linarith [sq_nonneg (tiltedMoment f₀ 1 (k * t))]
  have h_hi : Tendsto (fun t : ℝ ↦ 1 + B₂ / (2 * ζ * t)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.const_mul (B₂ / (2 * ζ))).congr fun t ↦ by ring)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_hi ?_ ?_,
    tendsto_diffDispersionFormula_atTop hk hζ hf_nn hf_int1 hf_exp⟩
  · filter_upwards [eventually_ge_atTop (max k⁻¹ 1)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
    have hnn := (h_var_bd t ((le_max_left _ _).trans ht)).1
    rw [diffDispersionFormula_def, le_div_iff₀ (by positivity), one_mul]; linarith
  · filter_upwards [eventually_ge_atTop (max k⁻¹ 1)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
    have hle := (h_var_bd t ((le_max_left _ _).trans ht)).2
    rw [diffDispersionFormula_def, div_le_iff₀ (by positivity)]
    have hmul : (1 + B₂ / (2 * ζ * t)) * (2 * ζ * t) = 2 * ζ * t + B₂ := by
      field_simp [hζ.ne', ht0.ne']
    linarith

section Counterexample

open scoped ENNReal NNReal

private noncomputable def counterWeight (n : ℕ) : ℝ := Real.exp (-(4 : ℝ) ^ n)

private noncomputable def counterInterval (n : ℕ) : Set ℝ :=
  Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ n + 1)

private noncomputable def counterTerm (n : ℕ) (z : ℝ) : ℝ :=
  (counterInterval n).indicator (fun _ ↦ counterWeight n) z

private noncomputable def counterRaw (z : ℝ) : ℝ := ∑' n : ℕ, counterTerm n z

private noncomputable def counterBaseInt (a : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, Real.exp (a * u)

private theorem counterWeight_pos (n : ℕ) : 0 < counterWeight n := Real.exp_pos _

private theorem counterTerm_nonneg (n : ℕ) (z : ℝ) : 0 ≤ counterTerm n z :=
  Set.indicator_nonneg (fun _ _ ↦ (counterWeight_pos n).le) z

private theorem counterRaw_nonneg (z : ℝ) : 0 ≤ counterRaw z :=
  tsum_nonneg fun n ↦ counterTerm_nonneg n z

private theorem eq_of_mem_counterInterval {m n : ℕ} {z : ℝ}
    (hm : z ∈ counterInterval m) (hn : z ∈ counterInterval n) : m = n := by
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this hn hm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hlt
  have h2 : (2 : ℝ) ^ m + 1 ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) ^ m + 1 ≤ (2 : ℝ) ^ m + (2 : ℝ) ^ m := by linarith
      _ = (2 : ℝ) ^ (m + 1) := by ring
      _ ≤ (2 : ℝ) ^ n := hpow
  linarith [hm.2, hn.1]

private theorem summable_counterTerm (z : ℝ) : Summable (fun n : ℕ ↦ counterTerm n z) := by
  by_cases h : ∃ m : ℕ, z ∈ counterInterval m
  · obtain ⟨m, hm⟩ := h
    refine summable_of_ne_finset_zero (s := {m}) fun n hn ↦ ?_
    have hnm : n ≠ m := by simpa using hn
    exact Set.indicator_of_notMem (fun hn' ↦ hnm (eq_of_mem_counterInterval hn' hm)) _
  · push Not at h
    refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
    exact Set.indicator_of_notMem (h n) _

private theorem counterRaw_eq_of_mem {m : ℕ} {z : ℝ} (hz : z ∈ counterInterval m) :
    counterRaw z = counterWeight m := by
  rw [counterRaw, tsum_eq_single m]
  · exact Set.indicator_of_mem hz _
  · intro n hnm
    exact Set.indicator_of_notMem (fun hn ↦ hnm (eq_of_mem_counterInterval hn hz)) _

private theorem mul_counterRaw_eq_tsum (g : ℝ → ℝ) (z : ℝ) :
    g z * counterRaw z = ∑' n : ℕ, g z * counterTerm n z := by
  rw [counterRaw, (summable_counterTerm z).tsum_mul_left]

private theorem enorm_tsum_mul_counterTerm (g : ℝ → ℝ) (z : ℝ) :
    ‖∑' n : ℕ, g z * counterTerm n z‖ₑ = ∑' n : ℕ, ‖g z * counterTerm n z‖ₑ := by
  by_cases h : ∃ m : ℕ, z ∈ counterInterval m
  · obtain ⟨m, hm⟩ := h
    have h0 : ∀ n ≠ m, g z * counterTerm n z = 0 := fun n hnm ↦ by
      simp [counterTerm, Set.indicator_of_notMem (fun hn ↦ hnm (eq_of_mem_counterInterval hn hm))]
    rw [tsum_eq_single m h0, tsum_eq_single m (fun n hnm ↦ by simp [h0 n hnm])]
  · push Not at h
    have h0 : ∀ n, g z * counterTerm n z = 0 := fun n ↦ by
      simp [counterTerm, Set.indicator_of_notMem (h n)]
    simp [h0]

private theorem setIntegral_exp_mul_counterInterval (a : ℝ) (n : ℕ) :
    ∫ z in counterInterval n, Real.exp (a * z) = Real.exp (a * (2 : ℝ) ^ n) * counterBaseInt a := by
  have hle : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n + 1 := by linarith
  rw [counterInterval, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hshift : (∫ z in (2 : ℝ) ^ n..((2 : ℝ) ^ n + 1), Real.exp (a * z)) =
      ∫ u in (0 : ℝ)..1, Real.exp (a * (u + (2 : ℝ) ^ n)) := by
    simpa [zero_add, add_comm] using
      (intervalIntegral.integral_comp_add_right (fun z ↦ Real.exp (a * z)) ((2 : ℝ) ^ n)
        (a := (0 : ℝ)) (b := 1)).symm
  rw [hshift]
  have hfac : (fun u : ℝ ↦ Real.exp (a * (u + (2 : ℝ) ^ n))) =
      fun u : ℝ ↦ Real.exp (a * (2 : ℝ) ^ n) * Real.exp (a * u) := by
    ext u; rw [mul_add, Real.exp_add, mul_comm]
  rw [hfac, intervalIntegral.integral_const_mul, counterBaseInt]

private theorem one_le_counterBaseInt {s : ℝ} (hs : 0 ≤ s) : 1 ≤ counterBaseInt s := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
    intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (fun u hu ↦ Real.one_le_exp (mul_nonneg hs hu.1))
  simpa [counterBaseInt] using h

private theorem integrable_exp_mul_counterTerm (a : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z) * counterTerm n z) := by
  have heq : (fun z : ℝ ↦ Real.exp (a * z) * counterTerm n z) =
      (counterInterval n).indicator (fun z : ℝ ↦ Real.exp (a * z) * counterWeight n) := by
    ext z; by_cases hz : z ∈ counterInterval n <;> simp [counterTerm, hz]
  have hms : MeasurableSet (counterInterval n) := measurableSet_Ico
  rw [heq, integrable_indicator_iff hms]
  have hcont : Continuous (fun z : ℝ ↦ Real.exp (a * z) * counterWeight n) := by fun_prop
  exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private theorem integral_exp_mul_counterTerm (a : ℝ) (n : ℕ) :
    ∫ z : ℝ, Real.exp (a * z) * counterTerm n z =
      counterWeight n * Real.exp (a * (2 : ℝ) ^ n) * counterBaseInt a := by
  have heq : (fun z : ℝ ↦ Real.exp (a * z) * counterTerm n z) =
      (counterInterval n).indicator (fun z : ℝ ↦ Real.exp (a * z) * counterWeight n) := by
    ext z; by_cases hz : z ∈ counterInterval n <;> simp [counterTerm, hz]
  have hms : MeasurableSet (counterInterval n) := measurableSet_Ico
  rw [heq, integral_indicator hms, integral_mul_const, setIntegral_exp_mul_counterInterval a n]
  ring

private theorem natCast_le_two_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := natCast_le_two_pow n
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

private theorem four_mul_natCast_le_four_pow : ∀ n : ℕ, 4 * (n : ℝ) ≤ (4 : ℝ) ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
    have ih := four_mul_natCast_le_four_pow (n + 1)
    have h1 : (4 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast at ih ⊢; rw [pow_succ]; linarith

private theorem natCast_add_one_le_four_pow : ∀ j : ℕ, (j : ℝ) + 1 ≤ (4 : ℝ) ^ j
  | 0 => by norm_num
  | j + 1 => by
    have ih := natCast_add_one_le_four_pow j
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢; rw [pow_succ]; linarith

private theorem summable_counterWeight_mul_exp (a : ℝ) :
    Summable (fun m : ℕ ↦ counterWeight m * Real.exp (a * (2 : ℝ) ^ m)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|a| + 1)
  have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-1)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [← summable_nat_add_iff N]
  refine ((summable_nat_add_iff N).mpr hgeom).of_nonneg_of_le
    (fun m ↦ mul_nonneg (counterWeight_pos _).le (Real.exp_pos _).le) fun m ↦ ?_
  have hm_ge : |a| + 1 ≤ (2 : ℝ) ^ (m + N) := by
    calc |a| + 1 ≤ (N : ℝ) := hN
      _ ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m
      _ ≤ (2 : ℝ) ^ (m + N) := natCast_le_two_pow (m + N)
  have ha_le : a - (2 : ℝ) ^ (m + N) ≤ -1 := by linarith [le_abs_self a]
  have hpow4 : (4 : ℝ) ^ (m + N) = (2 : ℝ) ^ (m + N) * (2 : ℝ) ^ (m + N) := by
    rw [← mul_pow]; norm_num
  have hexp_le : a * (2 : ℝ) ^ (m + N) - (4 : ℝ) ^ (m + N) ≤ -((m + N : ℕ) : ℝ) := by
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m + N) := by positivity
    calc a * (2 : ℝ) ^ (m + N) - (4 : ℝ) ^ (m + N)
        = (2 : ℝ) ^ (m + N) * (a - (2 : ℝ) ^ (m + N)) := by rw [hpow4]; ring
      _ ≤ (2 : ℝ) ^ (m + N) * (-1) := mul_le_mul_of_nonneg_left ha_le h2pos
      _ = -(2 : ℝ) ^ (m + N) := by ring
      _ ≤ -((m + N : ℕ) : ℝ) := neg_le_neg (natCast_le_two_pow (m + N))
  rw [counterWeight, ← Real.exp_add, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  simpa [neg_add_eq_sub, add_comm, mul_comm] using hexp_le

private theorem summable_norm_integral_exp_mul_counterTerm (a : ℝ) :
    Summable (fun n : ℕ ↦ ∫ z : ℝ, ‖Real.exp (a * z) * counterTerm n z‖) := by
  have heq : (fun n : ℕ ↦ ∫ z : ℝ, ‖Real.exp (a * z) * counterTerm n z‖) =
      fun n : ℕ ↦ counterBaseInt a * (counterWeight n * Real.exp (a * (2 : ℝ) ^ n)) := by
    ext n
    have hnn : ∀ z, ‖Real.exp (a * z) * counterTerm n z‖ = Real.exp (a * z) * counterTerm n z :=
      fun z ↦ Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (counterTerm_nonneg n z))
    simp_rw [hnn]
    rw [integral_exp_mul_counterTerm a n]; ring
  rw [heq]
  exact Summable.mul_left (counterBaseInt a) (summable_counterWeight_mul_exp a)

private theorem integrable_exp_mul_counterRaw (a : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z) * counterRaw z) := by
  let F : ℕ → ℝ → ℝ := fun n z ↦ Real.exp (a * z) * counterTerm n z
  have hF_int : ∀ n : ℕ, Integrable (F n) := integrable_exp_mul_counterTerm a
  have hF_sum : Summable (fun n : ℕ ↦ ∫ z : ℝ, ‖F n z‖) :=
    summable_norm_integral_exp_mul_counterTerm a
  have h_eq : (fun z : ℝ ↦ Real.exp (a * z) * counterRaw z) = fun z : ℝ ↦ ∑' n : ℕ, F n z :=
    funext (mul_counterRaw_eq_tsum (fun z ↦ Real.exp (a * z)))
  rw [h_eq]
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ ↦ (hF_int n).1)
      (Eventually.of_forall fun z ↦ ?_)
    rw [← mul_counterRaw_eq_tsum (fun z ↦ Real.exp (a * z)) z, counterRaw]
    simpa [F, Finset.sum_apply] using
      ((summable_counterTerm z).hasSum.mul_left (Real.exp (a * z))).tendsto_sum_nat
  · dsimp [HasFiniteIntegral]
    have h_en_eq (z : ℝ) : ‖∑' n : ℕ, F n z‖ₑ = ∑' n : ℕ, ‖F n z‖ₑ :=
      enorm_tsum_mul_counterTerm (fun z ↦ Real.exp (a * z)) z
    simp_rw [h_en_eq]
    rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
    have h_en : (fun n : ℕ ↦ ∫⁻ z : ℝ, ‖F n z‖ₑ) =
        fun n : ℕ ↦ ((Real.toNNReal (∫ z : ℝ, ‖F n z‖) : ℝ≥0) : ℝ≥0∞) := funext fun n ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int n), ENNReal.ofReal]
    have h_max : (fun n : ℕ ↦ (Real.toNNReal (∫ z : ℝ, ‖F n z‖) : ℝ)) =
        fun n : ℕ ↦ ∫ z : ℝ, ‖F n z‖ :=
      funext fun n ↦ Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)
    have h_sum_nn : Summable (fun n : ℕ ↦ Real.toNNReal (∫ z : ℝ, ‖F n z‖)) :=
      NNReal.summable_coe.mp (h_max ▸ hF_sum)
    rw [h_en]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.2 h_sum_nn).lt_top

private theorem integral_exp_mul_counterRaw (a : ℝ) :
    ∫ z : ℝ, Real.exp (a * z) * counterRaw z =
      counterBaseInt a * ∑' n : ℕ, counterWeight n * Real.exp (a * (2 : ℝ) ^ n) := by
  let F : ℕ → ℝ → ℝ := fun n z ↦ Real.exp (a * z) * counterTerm n z
  have hF_int := integrable_exp_mul_counterTerm a
  have hF_sum := summable_norm_integral_exp_mul_counterTerm a
  have h_eq : (fun z : ℝ ↦ Real.exp (a * z) * counterRaw z) = fun z : ℝ ↦ ∑' n : ℕ, F n z :=
    funext (mul_counterRaw_eq_tsum (fun z ↦ Real.exp (a * z)))
  rw [h_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have h_term : (fun n : ℕ ↦ ∫ z : ℝ, F n z) =
      fun n : ℕ ↦ counterBaseInt a * (counterWeight n * Real.exp (a * (2 : ℝ) ^ n)) := by
    ext n; rw [integral_exp_mul_counterTerm a n]; ring
  rw [h_term, Summable.tsum_mul_left (counterBaseInt a) (summable_counterWeight_mul_exp a)]

private theorem sum_counterWeight_mul_exp_le (n : ℕ) :
    (∑' m : ℕ, counterWeight m * Real.exp ((3 * (2 : ℝ) ^ n) * (2 : ℝ) ^ m)) ≤
      3 * Real.exp (2 * (4 : ℝ) ^ n) := by
  let s : ℝ := 3 * (2 : ℝ) ^ n
  let w : ℕ → ℝ := fun m ↦ counterWeight m * Real.exp (s * (2 : ℝ) ^ m)
  have hw_sum : Summable w := summable_counterWeight_mul_exp s
  have hw_split : (∑' m : ℕ, w m) =
      (∑ m ∈ Finset.range n, w m) + w n + w (n + 1) + ∑' j : ℕ, w (j + (n + 2)) := by
    rw [← hw_sum.sum_add_tsum_nat_add (n + 2), Finset.sum_range_succ, Finset.sum_range_succ]
  have hpow4n : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hw_n : w n = Real.exp (2 * (4 : ℝ) ^ n) := by
    dsimp [w, counterWeight, s]; rw [← Real.exp_add]; congr 1; rw [hpow4n]; ring
  have hw_n1 : w (n + 1) = Real.exp (2 * (4 : ℝ) ^ n) := by
    dsimp [w, counterWeight, s]; rw [← Real.exp_add]; congr 1
    rw [pow_succ, pow_succ, hpow4n]; ring
  have hw_lt : ∑ m ∈ Finset.range n, w m ≤ (1 / 2) * Real.exp (2 * (4 : ℝ) ^ n) := by
    have hterm : ∀ m ∈ Finset.range n, w m ≤ Real.exp ((3 / 2) * (4 : ℝ) ^ n) := by
      intro m hm
      have hm2 : 2 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
        rw [mul_comm, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hm)
      dsimp [w, counterWeight, s]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : 3 * (2 : ℝ) ^ n * (2 : ℝ) ^ m ≤ (3 / 2) * (4 : ℝ) ^ n := by
        rw [hpow4n]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
      linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ m by positivity]
    have hsum : ∑ m ∈ Finset.range n, w m ≤ (n : ℝ) * Real.exp ((3 / 2) * (4 : ℝ) ^ n) := by
      calc ∑ m ∈ Finset.range n, w m
          ≤ ∑ _ ∈ Finset.range n, Real.exp ((3 / 2) * (4 : ℝ) ^ n) := Finset.sum_le_sum hterm
        _ = (n : ℝ) * Real.exp ((3 / 2) * (4 : ℝ) ^ n) := by simp
    have hn_exp : (n : ℝ) ≤ (1 / 2) * Real.exp ((1 / 2) * (4 : ℝ) ^ n) := by
      have hn4 : (n : ℝ) ≤ (1 / 4) * (4 : ℝ) ^ n := by
        linarith [four_mul_natCast_le_four_pow n]
      linarith [Real.add_one_le_exp ((1 / 2) * (4 : ℝ) ^ n)]
    calc ∑ m ∈ Finset.range n, w m
        ≤ (n : ℝ) * Real.exp ((3 / 2) * (4 : ℝ) ^ n) := hsum
      _ ≤ ((1 / 2) * Real.exp ((1 / 2) * (4 : ℝ) ^ n)) * Real.exp ((3 / 2) * (4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hn_exp (Real.exp_pos _).le
      _ = (1 / 2) * Real.exp (2 * (4 : ℝ) ^ n) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hw_tail : ∑' j : ℕ, w (j + (n + 2)) ≤ (1 / 2) * Real.exp (2 * (4 : ℝ) ^ n) := by
    have hgeom : Summable (fun j : ℕ ↦ Real.exp (-4) * (Real.exp (-1)) ^ j) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    have htail_le : ∀ j : ℕ, w (j + (n + 2)) ≤ Real.exp (-4) * (Real.exp (-1)) ^ j := by
      intro j
      have h2le : 4 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (j + (n + 2)) := by
        calc 4 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 2) := by rw [pow_succ, pow_succ]; ring
          _ ≤ (2 : ℝ) ^ (j + (n + 2)) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3le : 3 * (2 : ℝ) ^ n * (2 : ℝ) ^ (j + (n + 2)) ≤
          (3 / 4) * (4 : ℝ) ^ (j + (n + 2)) := by
        have hpow4 : (4 : ℝ) ^ (j + (n + 2)) =
            (2 : ℝ) ^ (j + (n + 2)) * (2 : ℝ) ^ (j + (n + 2)) := by
          rw [← mul_pow]; norm_num
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (j + (n + 2)) := by positivity
        rw [hpow4]; nlinarith
      have h4pos : (4 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
        calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
          _ ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4j : (4 : ℝ) + (j : ℝ) ≤ (4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ j := by
        have hj1 := natCast_add_one_le_four_pow j
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, show (0 : ℝ) ≤ (4 : ℝ) ^ j by positivity]
      have hsplit4 : (1 / 4 : ℝ) * (4 : ℝ) ^ (j + (n + 2)) =
          (4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ j := by
        rw [show j + (n + 2) = (n + 1 + j) + 1 by omega, pow_succ, pow_add]; ring
      dsimp [w, counterWeight, s]
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hj_mul : -4 + (j : ℝ) * (-1) = -(4 + (j : ℝ)) := by ring
      linarith
    have htsum_le := (hw_sum.comp_injective (add_left_injective (n + 2))).tsum_le_tsum
      htail_le hgeom
    have hsum_val : (∑' j : ℕ, Real.exp (-4) * (Real.exp (-1)) ^ j) =
        Real.exp (-4) * (1 - Real.exp (-1))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he_neg1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
    have hinv : (1 - Real.exp (-1))⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    have he4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have he_neg4 : Real.exp (-4) ≤ 1 / 5 := by
      rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 4)).mpr (by linarith)
    have hprod : Real.exp (-4) * (1 - Real.exp (-1))⁻¹ ≤ 1 / 2 := by
      nlinarith [Real.exp_pos (-4)]
    have hge1 : 1 ≤ Real.exp (2 * (4 : ℝ) ^ n) := Real.one_le_exp (by positivity)
    calc ∑' j : ℕ, w (j + (n + 2))
        ≤ Real.exp (-4) * (1 - Real.exp (-1))⁻¹ := htsum_le.trans_eq hsum_val
      _ ≤ 1 / 2 := hprod
      _ ≤ (1 / 2) * Real.exp (2 * (4 : ℝ) ^ n) := by linarith
  change ∑' m : ℕ, w m ≤ 3 * Real.exp (2 * (4 : ℝ) ^ n)
  rw [hw_split, hw_n, hw_n1]
  linarith

private theorem integrable_centered_sq_exp_mul {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (μ s : ℝ) :
    Integrable (fun z : ℝ ↦ (z - μ) ^ 2 * Real.exp (s * z) * f₀ z) := by
  have h0 : Integrable (fun z : ℝ ↦ Real.exp (s * z) * f₀ z) := hf_exp s
  have h1 : Integrable (fun z : ℝ ↦ z * Real.exp (s * z) * f₀ z) := by
    simpa using integrable_pow_mul_exp_mul f₀ hf_exp 1 s
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (s * z) * f₀ z) :=
    integrable_pow_mul_exp_mul f₀ hf_exp 2 s
  have heq : (fun z : ℝ ↦ (z - μ) ^ 2 * Real.exp (s * z) * f₀ z) = fun z : ℝ ↦
      z ^ 2 * Real.exp (s * z) * f₀ z - (2 * μ) * (z * Real.exp (s * z) * f₀ z) +
        μ ^ 2 * (Real.exp (s * z) * f₀ z) := by
    ext z; ring
  rw [heq]
  exact (h2.sub (h1.const_mul (2 * μ))).add (h0.const_mul (μ ^ 2))

private theorem centered_integral_ge_of_counterInterval {C c μ s : ℝ} (hC : 0 ≤ C)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * (C * counterRaw z)))
    (m : ℕ) (h_sq : ∀ z ∈ counterInterval m, c ≤ (z - μ) ^ 2) :
    c * (C * counterBaseInt s * (counterWeight m * Real.exp (s * (2 : ℝ) ^ m))) ≤
      ∫ z : ℝ, (z - μ) ^ 2 * Real.exp (s * z) * (C * counterRaw z) := by
  have h_cent := integrable_centered_sq_exp_mul hf_exp μ s
  have h_loc_int : IntegrableOn (fun z : ℝ ↦ c * C * counterWeight m * Real.exp (s * z))
      (counterInterval m) := by
    have hcont : Continuous (fun z : ℝ ↦ c * C * counterWeight m * Real.exp (s * z)) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hms : MeasurableSet (counterInterval m) := measurableSet_Ico
  have h_mono : ∫ z in counterInterval m, c * C * counterWeight m * Real.exp (s * z) ≤
      ∫ z in counterInterval m, (z - μ) ^ 2 * Real.exp (s * z) * (C * counterRaw z) := by
    refine setIntegral_mono_on h_loc_int h_cent.integrableOn hms fun z hz ↦ ?_
    rw [counterRaw_eq_of_mem hz]
    have hsq := h_sq z hz
    have hle : c * C * counterWeight m * Real.exp (s * z) ≤
        (z - μ) ^ 2 * C * counterWeight m * Real.exp (s * z) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hC)
          (counterWeight_pos m).le) (Real.exp_pos _).le
    linarith
  have h_set_le : ∫ z in counterInterval m, (z - μ) ^ 2 * Real.exp (s * z) * (C * counterRaw z) ≤
      ∫ z : ℝ, (z - μ) ^ 2 * Real.exp (s * z) * (C * counterRaw z) :=
    setIntegral_le_integral h_cent (Eventually.of_forall fun z ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg hC (counterRaw_nonneg z)))
  have h_eq : ∫ z in counterInterval m, c * C * counterWeight m * Real.exp (s * z) =
      c * (C * counterBaseInt s * (counterWeight m * Real.exp (s * (2 : ℝ) ^ m))) := by
    rw [integral_const_mul, setIntegral_exp_mul_counterInterval s m]; ring
  exact h_eq ▸ h_mono.trans h_set_le

end Counterexample

/-- Counterexample (`main.tex:213`): without a bounded-above support hypothesis on `f₀`, the
purely diffusive scaling `diffDispersionFormula k ζ f₀ t / (2 * ζ * t) → 1` can fail even when
`f₀ ≥ 0`, `∫ f₀ = 1`, and every exponential moment `∫ exp(a z) f₀(z) dz` is finite. -/
theorem exists_not_tendsto_diffDispersionFormula_div :
    ∃ f₀ : ℝ → ℝ, (∀ z : ℝ, 0 ≤ f₀ z) ∧ (∫ z : ℝ, f₀ z = 1) ∧
      (∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) ∧
      ∀ {k ζ : ℝ}, 0 < k → 0 < ζ →
        ¬ Tendsto (fun t : ℝ ↦ diffDispersionFormula k ζ f₀ t / (2 * ζ * t)) atTop (𝓝 1) := by
  have hW_sum : Summable counterWeight := by
    simpa using summable_counterWeight_mul_exp 0
  have hW_pos : 0 < ∑' n : ℕ, counterWeight n :=
    lt_of_lt_of_le (counterWeight_pos 0)
      (hW_sum.le_tsum 0 fun n _ ↦ (counterWeight_pos n).le)
  let C : ℝ := (∑' n : ℕ, counterWeight n)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr hW_pos
  let f₀ : ℝ → ℝ := fun z ↦ C * counterRaw z
  have hf_nn : ∀ z : ℝ, 0 ≤ f₀ z := fun z ↦ mul_nonneg hC_pos.le (counterRaw_nonneg z)
  have hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z) := fun a ↦ by
    have heq : (fun z : ℝ ↦ Real.exp (a * z) * f₀ z) =
        fun z : ℝ ↦ C * (Real.exp (a * z) * counterRaw z) := by
      ext z; dsimp [f₀]; ring
    rw [heq]
    exact (integrable_exp_mul_counterRaw a).const_mul C
  have hf_int1 : ∫ z : ℝ, f₀ z = 1 := by
    have heq : f₀ = fun z : ℝ ↦ C * (Real.exp (0 * z) * counterRaw z) := by
      ext z; dsimp [f₀]; simp
    rw [heq, integral_const_mul, integral_exp_mul_counterRaw 0]
    have h0 : counterBaseInt 0 = 1 := by simp [counterBaseInt]
    rw [h0]; simp only [zero_mul, Real.exp_zero, mul_one, one_mul]
    exact inv_mul_cancel₀ hW_pos.ne'
  refine ⟨f₀, hf_nn, hf_int1, hf_exp, ?_⟩
  intro k ζ hk hζ hlim
  let s : ℕ → ℝ := fun n ↦ 3 * (2 : ℝ) ^ n
  let t : ℕ → ℝ := fun n ↦ s n / k
  have ht_tend : Tendsto t atTop atTop := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact (h2.const_mul_atTop (by positivity : 0 < 3 / k)).congr fun n ↦ by dsimp [t, s]; ring
  have h_var_lb : ∀ n ≥ 1, ((2 : ℝ) ^ n - 1) ^ 2 / 12 ≤ tiltedVariance f₀ (s n) := by
    intro n hn
    have hs_nn : 0 ≤ s n := by positivity
    have hI_pos : 0 < counterBaseInt (s n) := lt_of_lt_of_le one_pos (one_le_counterBaseInt hs_nn)
    have hZ_pos : 0 < ∫ z : ℝ, Real.exp (s n * z) * f₀ z :=
      integral_exp_mul_pos hf_nn hf_int1 hf_exp (s n)
    have hZ_eq : ∫ z : ℝ, Real.exp (s n * z) * f₀ z =
        C * counterBaseInt (s n) *
          ∑' m : ℕ, counterWeight m * Real.exp (s n * (2 : ℝ) ^ m) := by
      have heq : (fun z : ℝ ↦ Real.exp (s n * z) * f₀ z) =
          fun z : ℝ ↦ C * (Real.exp (s n * z) * counterRaw z) := by
        ext z; dsimp [f₀]; ring
      rw [heq, integral_const_mul, integral_exp_mul_counterRaw (s n), mul_assoc]
    have hZ_le : ∫ z : ℝ, Real.exp (s n * z) * f₀ z ≤
        3 * (C * counterBaseInt (s n) * Real.exp (2 * (4 : ℝ) ^ n)) := by
      rw [hZ_eq]
      have h1 := mul_le_mul_of_nonneg_left (sum_counterWeight_mul_exp_le n)
        (mul_nonneg hC_pos.le hI_pos.le)
      linarith
    have h2n_ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hc_nn : 0 ≤ ((2 : ℝ) ^ n - 1) ^ 2 / 4 := by positivity
    let μ := tiltedMoment f₀ 1 (s n)
    let mid : ℝ := ((2 : ℝ) ^ n + 1 + (2 : ℝ) ^ (n + 1)) / 2
    have h_cent_lb : ((2 : ℝ) ^ n - 1) ^ 2 / 4 *
          (C * counterBaseInt (s n) * Real.exp (2 * (4 : ℝ) ^ n)) ≤
        ∫ z : ℝ, (z - μ) ^ 2 * Real.exp (s n * z) * f₀ z := by
      have hpow4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      rcases le_or_gt μ mid with hμ | hμ
      · have hw_eq : counterWeight (n + 1) * Real.exp (s n * (2 : ℝ) ^ (n + 1)) =
            Real.exp (2 * (4 : ℝ) ^ n) := by
          dsimp [counterWeight, s]; rw [← Real.exp_add]; congr 1
          rw [pow_succ, pow_succ, hpow4]; ring
        have hsq : ∀ z ∈ counterInterval (n + 1), ((2 : ℝ) ^ n - 1) ^ 2 / 4 ≤ (z - μ) ^ 2 := by
          intro z hz
          have hdz : ((2 : ℝ) ^ n - 1) / 2 ≤ z - μ := by
            have h1 : (2 : ℝ) ^ (n + 1) ≤ z := hz.1
            have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
            dsimp [mid] at hμ; linarith
          have hpow : (((2 : ℝ) ^ n - 1) / 2) ^ 2 ≤ (z - μ) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdz 2
          linarith [show (((2 : ℝ) ^ n - 1) / 2) ^ 2 = ((2 : ℝ) ^ n - 1) ^ 2 / 4 by ring]
        have hce := centered_integral_ge_of_counterInterval hC_pos.le hf_exp
          (n + 1) (s := s n) hsq
        rw [hw_eq] at hce
        exact hce
      · have hw_eq : counterWeight n * Real.exp (s n * (2 : ℝ) ^ n) =
            Real.exp (2 * (4 : ℝ) ^ n) := by
          dsimp [counterWeight, s]; rw [← Real.exp_add]; congr 1; rw [hpow4]; ring
        have hsq : ∀ z ∈ counterInterval n, ((2 : ℝ) ^ n - 1) ^ 2 / 4 ≤ (z - μ) ^ 2 := by
          intro z hz
          have hdz : ((2 : ℝ) ^ n - 1) / 2 ≤ μ - z := by
            have h1 : z < (2 : ℝ) ^ n + 1 := hz.2
            have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
            dsimp [mid] at hμ; linarith
          have hpow : (((2 : ℝ) ^ n - 1) / 2) ^ 2 ≤ (μ - z) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdz 2
          have hsq_eq : (μ - z) ^ 2 = (z - μ) ^ 2 := by ring
          linarith [show (((2 : ℝ) ^ n - 1) / 2) ^ 2 = ((2 : ℝ) ^ n - 1) ^ 2 / 4 by ring]
        have hce := centered_integral_ge_of_counterInterval hC_pos.le hf_exp n (s := s n) hsq
        rw [hw_eq] at hce
        exact hce
    rw [tiltedVariance_eq_centered_integral hf_exp hZ_pos.ne']
    have hden_pos : 0 < C * counterBaseInt (s n) * Real.exp (2 * (4 : ℝ) ^ n) := by positivity
    have h1 : ((2 : ℝ) ^ n - 1) ^ 2 / 12 =
        (((2 : ℝ) ^ n - 1) ^ 2 / 4 * (C * counterBaseInt (s n) * Real.exp (2 * (4 : ℝ) ^ n))) /
          (3 * (C * counterBaseInt (s n) * Real.exp (2 * (4 : ℝ) ^ n))) := by
      field_simp [hden_pos.ne']; ring
    rw [h1]
    exact div_le_div₀ ((mul_nonneg hc_nn hden_pos.le).trans h_cent_lb) h_cent_lb hZ_pos hZ_le
  have h_div_tend :
      Tendsto (fun n : ℕ ↦ diffDispersionFormula k ζ f₀ (t n) / (2 * ζ * t n)) atTop atTop := by
    have h_lin : Tendsto (fun n : ℕ ↦ (k / (288 * ζ)) * (2 : ℝ) ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        (by positivity : 0 < k / (288 * ζ))
    refine tendsto_atTop_mono' atTop ?_ h_lin
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2n_ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hkt : k * t n = s n := by dsimp [t]; field_simp [hk.ne']
    have h_diff : (2 : ℝ) ^ n / 2 ≤ (2 : ℝ) ^ n - 1 := by linarith
    have h_sq : ((2 : ℝ) ^ n) ^ 2 / 4 ≤ ((2 : ℝ) ^ n - 1) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ n / 2) h_diff 2
      linarith [show ((2 : ℝ) ^ n / 2) ^ 2 = ((2 : ℝ) ^ n) ^ 2 / 4 by ring]
    have h_var : (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 48) ≤ tiltedVariance f₀ (s n) := by
      calc (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 48) = (((2 : ℝ) ^ n) ^ 2 / 4) / 12 := by ring
        _ ≤ ((2 : ℝ) ^ n - 1) ^ 2 / 12 := by gcongr
        _ ≤ tiltedVariance f₀ (s n) := h_var_lb n hn
    have h_den : 2 * ζ * t n = 6 * ζ / k * (2 : ℝ) ^ n := by dsimp [t, s]; ring
    rw [diffDispersionFormula_def, hkt, h_den]
    have h_num : (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 48) ≤
        tiltedVariance f₀ (s n) + 6 * ζ / k * (2 : ℝ) ^ n := by
      have hnonneg : 0 ≤ 6 * ζ / k * (2 : ℝ) ^ n := by positivity
      linarith
    have h_le1 : ((2 : ℝ) ^ n * ((2 : ℝ) ^ n / 48)) / (6 * ζ / k * (2 : ℝ) ^ n) ≤
        (tiltedVariance f₀ (s n) + 6 * ζ / k * (2 : ℝ) ^ n) / (6 * ζ / k * (2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_right h_num (by positivity)
    have h_eq1 : ((2 : ℝ) ^ n * ((2 : ℝ) ^ n / 48)) / (6 * ζ / k * (2 : ℝ) ^ n) =
        (k / (288 * ζ)) * (2 : ℝ) ^ n := by
      field_simp [h2n_pos.ne', hζ.ne', hk.ne']; ring
    exact h_eq1 ▸ h_le1
  have h1 := (hlim.comp ht_tend).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have h2 := h_div_tend.eventually_ge_atTop (2 : ℝ)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  dsimp only [Function.comp_def] at hn1
  linarith

/-- Turning time `t_s = (|ν| - k / (2α²)) / (2ζk)` from `(3.28)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def diffTurningTime (ζ k ν α : ℝ) : ℝ :=
  (|ν| - k / (2 * α ^ 2)) / (2 * ζ * k)

/-- Unfolding lemma for `diffTurningTime`. -/
theorem diffTurningTime_def (ζ k ν α : ℝ) :
    diffTurningTime ζ k ν α = (|ν| - k / (2 * α ^ 2)) / (2 * ζ * k) := rfl

/-- Ratio representation `t_s = ((2(k/|ν|))⁻¹ - (4α²)⁻¹) / ζ` from `(3.28)`. -/
theorem diffTurningTime_eq_ratio {ζ k α : ℝ} (ν : ℝ) (hζ : ζ ≠ 0) (hk : k ≠ 0)
    (hα : α ≠ 0) (hν : ν ≠ 0) :
    diffTurningTime ζ k ν α = ((2 * (k / |ν|))⁻¹ - (4 * α ^ 2)⁻¹) / ζ := by
  have h_mul : (2 * (k / |ν|)) * (|ν| / (2 * k)) = 1 := by
    field_simp [hk, abs_ne_zero.mpr hν]
  have h_inv : (2 * (k / |ν|))⁻¹ = |ν| / (2 * k) := inv_eq_of_mul_eq_one_right h_mul
  rw [diffTurningTime_def, h_inv]
  field_simp [hζ, hk, hα]; ring

/-- Turning time `t_s` `(3.28)` strictly decreases as diffusivity `ζ` increases (`line 224`). -/
theorem diffTurningTime_strictAnti_zeta {ζ₁ ζ₂ k ν α : ℝ} (hζ₁ : 0 < ζ₁) (hζ : ζ₁ < ζ₂)
    (hk : 0 < k) (hα : α ≠ 0) (hgap : 0 < |ν| - k / (2 * α ^ 2)) :
    diffTurningTime ζ₂ k ν α < diffTurningTime ζ₁ k ν α := by
  have hpos : 0 < k / (2 * α ^ 2) := by positivity
  have hν : ν ≠ 0 := abs_pos.mp (by linarith)
  rw [diffTurningTime_eq_ratio ν (hζ₁.trans hζ).ne' hk.ne' hα hν,
    diffTurningTime_eq_ratio ν hζ₁.ne' hk.ne' hα hν]
  have hnum : 0 < (2 * (k / |ν|))⁻¹ - (4 * α ^ 2)⁻¹ := by
    have h_eq : (2 * (k / |ν|))⁻¹ - (4 * α ^ 2)⁻¹ = (|ν| - k / (2 * α ^ 2)) / (2 * k) := by
      field_simp [hk.ne', hα, abs_ne_zero.mpr hν]; ring
    rw [h_eq]; positivity
  exact div_lt_div_of_pos_left hnum hζ₁ hζ

/-- Turning time `t_s` `(3.28)` strictly decreases as the ratio `k / |ν|` increases (`line 224`).
-/
theorem diffTurningTime_strictAnti_ratio {ζ k₁ k₂ ν₁ ν₂ α : ℝ} (hζ : 0 < ζ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hν₁ : ν₁ ≠ 0) (hα : α ≠ 0)
    (hr : k₁ / |ν₁| < k₂ / |ν₂|) :
    diffTurningTime ζ k₂ ν₂ α < diffTurningTime ζ k₁ ν₁ α := by
  have h1 : 0 < k₁ / |ν₁| := div_pos hk₁ (abs_pos.mpr hν₁)
  have hν₂ : ν₂ ≠ 0 := by
    intro h0; simp only [h0, abs_zero, div_zero] at hr; linarith
  rw [diffTurningTime_eq_ratio ν₂ hζ.ne' hk₂.ne' hα hν₂,
    diffTurningTime_eq_ratio ν₁ hζ.ne' hk₁.ne' hα hν₁]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (inv_strictAnti₀ (mul_pos two_pos h1)
    (mul_lt_mul_of_pos_left hr two_pos)) _) hζ

/-- Turning time `t_s` `(3.28)` strictly increases with initial narrowness `α` (`line 224`). -/
theorem diffTurningTime_strictMono_alpha {ζ k ν α₁ α₂ : ℝ} (hζ : 0 < ζ) (hk : 0 < k)
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    diffTurningTime ζ k ν α₁ < diffTurningTime ζ k ν α₂ := by
  rw [diffTurningTime_def, diffTurningTime_def]
  have hsq : α₁ ^ 2 < α₂ ^ 2 := sq_lt_sq' (by linarith) hα
  have hlt : k / (2 * α₂ ^ 2) < k / (2 * α₁ ^ 2) :=
    div_lt_div_of_pos_left hk (by positivity : 0 < 2 * α₁ ^ 2)
      (by linarith : 2 * α₁ ^ 2 < 2 * α₂ ^ 2)
  exact div_lt_div_of_pos_right (sub_lt_sub_left hlt _) (by positivity)

/-- Delta-initial limit `α → ∞` of turning time `t_s` `(3.28)` (`line 224`): `t_s → |ν| / (2ζk)`.
-/
theorem tendsto_diffTurningTime_alpha_atTop {ζ k : ℝ} (hζ : ζ ≠ 0) (hk : k ≠ 0) (ν : ℝ) :
    Tendsto (fun α : ℝ ↦ diffTurningTime ζ k ν α) atTop (𝓝 (|ν| / (2 * ζ * k))) := by
  have h_eq : (fun α : ℝ ↦ diffTurningTime ζ k ν α) =ᶠ[atTop]
      fun α : ℝ ↦ |ν| / (2 * ζ * k) - (4 * ζ * α ^ 2)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    have hα0 : α ≠ 0 := (zero_lt_one.trans_le hα).ne'
    rw [diffTurningTime_def]; field_simp [hζ, hk, hα0]; ring
  have h0 : Tendsto (fun α : ℝ ↦ (4 * ζ * α ^ 2)⁻¹) atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_zero.pow 2).const_mul (4 * ζ)⁻¹ using 1
    · ext α; ring
    · simp
  refine (tendsto_congr' h_eq).mpr ?_
  have h := (tendsto_const_nhds (x := |ν| / (2 * ζ * k))).sub h0
  rwa [sub_zero] at h

end DiffusionalAsymptotics

section GaussianKernelRegimes

/-- Initial linear growth rates of `(2.23)` and `(2.24)` at `t = 0` (`line 426`): mean growth rate
`k / (2α²)` (from initial width and kinetics alone) and dispersion growth rate `μ / (2β²)`. -/
theorem gaussianKernel_initial_deriv {k α β : ℝ} (hk : k ≠ 0) (hα : 0 < α) (hβ : 0 < β)
    (μ X : ℝ) :
    HasDerivAt (meanProductivityFormula k (gaussianKernel μ β) (gaussianDensity α X))
      (k / (2 * α ^ 2)) 0 ∧
    HasDerivAt (dispersionFormula k (gaussianKernel μ β) (gaussianDensity α X))
      (μ / (2 * β ^ 2)) 0 := by
  have hm_eq : meanProductivityFormula k (gaussianKernel μ β) (gaussianDensity α X) =
      fun t ↦ X + k * t / (2 * α ^ 2) + (μ / k) * (Real.exp ((k * t / (2 * β)) ^ 2) - 1) :=
    funext (meanProductivityFormula_gaussian hα hβ k μ X)
  have hd_eq : dispersionFormula k (gaussianKernel μ β) (gaussianDensity α X) =
      fun t ↦ (2 * α ^ 2)⁻¹ + μ * Real.exp ((k * t / (2 * β)) ^ 2) * (t / (2 * β ^ 2)) :=
    funext (dispersionFormula_gaussian hk hα hβ μ X)
  have hsq : HasDerivAt (fun t : ℝ ↦ (k * t / (2 * β)) ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ k * t / (2 * β)) (k / (2 * β)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul k).div_const (2 * β)).congr_deriv (by ring)
    convert h1.pow 2 using 1; simp
  have h_lin : HasDerivAt (fun t : ℝ ↦ X + k * t / (2 * α ^ 2)) (k / (2 * α ^ 2)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul k).div_const (2 * α ^ 2)).const_add X).congr_deriv
      (by ring)
  refine ⟨?_, ?_⟩
  · rw [hm_eq]
    simpa using h_lin.fun_add ((hsq.exp.sub_const 1).const_mul (μ / k))
  · rw [hd_eq]
    have ht : HasDerivAt (fun t : ℝ ↦ t / (2 * β ^ 2)) (1 / (2 * β ^ 2)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).div_const (2 * β ^ 2)).congr_deriv (by ring)
    exact (((hsq.exp.const_mul μ).fun_mul ht).const_add (2 * α ^ 2)⁻¹).congr_deriv
      (by simp [Real.exp_zero]; ring)

/-- Asymptotic dominance of the exponential transition-range mechanism over the initial linear
width term in `(2.23)` (`line 426`). -/
theorem gaussianKernel_exp_dominates_linear {k α β μ : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hβ : 0 < β) (hμ : 0 < μ) (X : ℝ) :
    Tendsto (fun t : ℝ ↦ (X + k * t / (2 * α ^ 2)) /
        ((μ / k) * (Real.exp ((k * t / (2 * β)) ^ 2) - 1))) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ meanProductivityFormula k (gaussianKernel μ β) (gaussianDensity α X) t /
        ((μ / k) * Real.exp ((k * t / (2 * β)) ^ 2))) atTop (𝓝 1) := by
  set c : ℝ := (k / (2 * β)) ^ 2; have hc : 0 < c := by positivity
  have h_sq_ge : ∀ t ≥ (1 : ℝ), t ≤ t ^ 2 := fun t ht ↦ by nlinarith
  have h_lin_div : Tendsto (fun t : ℝ ↦ (X + k * t / (2 * α ^ 2)) /
      ((μ / k) * Real.exp (c * t ^ 2))) atTop (𝓝 0) := by
    have h_bd : Tendsto (fun t : ℝ ↦
        ((|X| + k / (2 * α ^ 2)) / ((μ / k) * (c ^ 3 / 27))) * t⁻¹) atTop (𝓝 0) := by
      have h0 := tendsto_inv_atTop_zero.const_mul
        ((|X| + k / (2 * α ^ 2)) / ((μ / k) * (c ^ 3 / 27)))
      rwa [mul_zero] at h0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_bd)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hex : c ^ 3 / 27 * t ^ 2 ≤ Real.exp (c * t ^ 2) := by
      have h1 := exp_ge_cube_bound (show 0 ≤ c * t ^ 2 by positivity)
      have ht6 : t ^ 2 ≤ t ^ 6 := by nlinarith [one_le_pow₀ ht (n := 4)]
      calc c ^ 3 / 27 * t ^ 2 ≤ c ^ 3 / 27 * t ^ 6 := mul_le_mul_of_nonneg_left ht6 (by positivity)
        _ = (c * t ^ 2) ^ 3 / 27 := by ring
        _ ≤ Real.exp (c * t ^ 2) := h1
    have hnum : |X + k * t / (2 * α ^ 2)| ≤ (|X| + k / (2 * α ^ 2)) * t :=
      (abs_add_le _ _).trans (by
        rw [abs_div, abs_mul, abs_of_pos hk, abs_of_pos (zero_lt_one.trans_le ht),
          abs_of_pos (by positivity : 0 < 2 * α ^ 2)]
        have hX : |X| ≤ |X| * t := le_mul_of_one_le_right (abs_nonneg X) ht
        have hk_eq : k * t / (2 * α ^ 2) = (k / (2 * α ^ 2)) * t := by ring
        linarith)
    have hden_pos : 0 < (μ / k) * Real.exp (c * t ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc |X + k * t / (2 * α ^ 2)| / ((μ / k) * Real.exp (c * t ^ 2))
        ≤ ((|X| + k / (2 * α ^ 2)) * t) / ((μ / k) * (c ^ 3 / 27 * t ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_left hex (by positivity))
      _ = ((|X| + k / (2 * α ^ 2)) / ((μ / k) * (c ^ 3 / 27))) * t⁻¹ := by
          field_simp [(zero_lt_one.trans_le ht).ne', hk.ne', hμ.ne', hc.ne']
  have h_ex_inv : Tendsto (fun t : ℝ ↦ (Real.exp (c * t ^ 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_exp_atTop.comp (tendsto_atTop_mono' atTop
      (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ mul_le_mul_of_nonneg_left (h_sq_ge t ht)
        hc.le) (tendsto_id.const_mul_atTop hc)))
  have h_ratio_exp : Tendsto (fun t : ℝ ↦ Real.exp (c * t ^ 2) / (Real.exp (c * t ^ 2) - 1))
      atTop (𝓝 1) := by
    have h_eq : (fun t : ℝ ↦ Real.exp (c * t ^ 2) / (Real.exp (c * t ^ 2) - 1)) =ᶠ[atTop]
        fun t ↦ (1 - (Real.exp (c * t ^ 2))⁻¹)⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have he1 : 1 < Real.exp (c * t ^ 2) := Real.one_lt_exp_iff.mpr (by positivity)
      field_simp [he1.ne', (Real.exp_pos (c * t ^ 2)).ne']
    exact (tendsto_congr' h_eq).mpr (by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h_ex_inv).inv₀ (by norm_num))
  refine ⟨?_, ?_⟩
  · have h_eq : (fun t : ℝ ↦ (X + k * t / (2 * α ^ 2)) /
        ((μ / k) * (Real.exp ((k * t / (2 * β)) ^ 2) - 1))) = fun t ↦
        ((X + k * t / (2 * α ^ 2)) / ((μ / k) * Real.exp (c * t ^ 2))) *
          (Real.exp (c * t ^ 2) / (Real.exp (c * t ^ 2) - 1)) := by
      ext t; rw [show (k * t / (2 * β)) ^ 2 = c * t ^ 2 by dsimp [c]; ring]
      field_simp [(Real.exp_pos (c * t ^ 2)).ne']
    rw [h_eq]; simpa using h_lin_div.mul h_ratio_exp
  · have h_eq : (fun t : ℝ ↦ meanProductivityFormula k (gaussianKernel μ β)
        (gaussianDensity α X) t / ((μ / k) * Real.exp ((k * t / (2 * β)) ^ 2))) = fun t ↦
        (X + k * t / (2 * α ^ 2)) / ((μ / k) * Real.exp (c * t ^ 2)) +
          (1 - (Real.exp (c * t ^ 2))⁻¹) := by
      ext t; rw [meanProductivityFormula_gaussian hα hβ k μ X t,
        show (k * t / (2 * β)) ^ 2 = c * t ^ 2 by dsimp [c]; ring]
      field_simp [(Real.exp_pos (c * t ^ 2)).ne', hμ.ne', hk.ne']
    rw [h_eq]; simpa using h_lin_div.add ((tendsto_const_nhds (x := (1 : ℝ))).sub h_ex_inv)

/-- Super-exponential growth of Gaussian dispersion `(2.24)` (`line 426`): for every `c : ℝ`,
`dispersionFormula ... t / exp(c t) → +∞`. -/
theorem gaussianKernel_dispersion_superexponential {k α β μ : ℝ} (hk : k ≠ 0) (hα : 0 < α)
    (hβ : 0 < β) (hμ : 0 < μ) (X c : ℝ) :
    Tendsto (fun t : ℝ ↦ dispersionFormula k (gaussianKernel μ β) (gaussianDensity α X) t /
        Real.exp (c * t)) atTop atTop := by
  set a : ℝ := (k / (2 * β)) ^ 2; have ha : 0 < a := by positivity
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_id.const_mul_atTop (by positivity : 0 < μ / (2 * β ^ 2)))
  filter_upwards [eventually_ge_atTop (max 0 (c / a))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hca : 0 ≤ a * t - c := sub_nonneg.mpr <| (div_le_iff₀ ha).mp
    ((le_max_right _ _).trans ht) |>.trans_eq (mul_comm _ _)
  have hex_ge : 1 ≤ Real.exp ((k * t / (2 * β)) ^ 2 - c * t) := by
    refine Real.one_le_exp ?_
    rw [show (k * t / (2 * β)) ^ 2 - c * t = t * (a * t - c) by dsimp [a]; ring]
    exact mul_nonneg ht0 hca
  have hex : Real.exp ((k * t / (2 * β)) ^ 2) / Real.exp (c * t) =
      Real.exp ((k * t / (2 * β)) ^ 2 - c * t) := (Real.exp_sub _ _).symm
  rw [dispersionFormula_gaussian hk hα hβ μ X t]; dsimp only [id_eq]
  calc μ / (2 * β ^ 2) * t
      ≤ μ / (2 * β ^ 2) * t * Real.exp ((k * t / (2 * β)) ^ 2 - c * t) :=
        le_mul_of_one_le_right (by positivity) hex_ge
    _ = (μ * Real.exp ((k * t / (2 * β)) ^ 2) * (t / (2 * β ^ 2))) / Real.exp (c * t) := by
        rw [← hex]; ring
    _ ≤ ((2 * α ^ 2)⁻¹ + μ * Real.exp ((k * t / (2 * β)) ^ 2) * (t / (2 * β ^ 2))) /
          Real.exp (c * t) :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le

end GaussianKernelRegimes

section LinearVsQuadraticRectangular

private theorem tendsto_one_sub_exp_neg_const_mul {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ 1 - Real.exp (-r * t)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    convert tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr) using 1
    ext t; simp [neg_mul]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

/-- Front-edge exponential dominance of quadratic autocatalysis `(5.36)` over linear
autocatalysis `(5.15)` (`line 450`): using the exact front limits from
`linearRectSol_front_tendsto` and `quadRectSol_front_tendsto`, their ratio diverges to `+∞`. -/
theorem quadRect_front_dominates_linearRect_front {k a₁ a₂ : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ ((Real.exp (k * t) - 1) / (k * t * (a₂ - a₁))) /
        (k * t / (1 - Real.exp (-(a₂ - a₁) * k * t)))) atTop atTop := by
  have h1e : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(a₂ - a₁) * k * t)) atTop (𝓝 1) :=
    (tendsto_one_sub_exp_neg_const_mul (mul_pos (sub_pos.mpr ha) hk)).congr fun t ↦ by
      congr 2; ring
  have he1 := tendsto_one_sub_exp_neg_const_mul hk
  have h_fac : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-k * t)) *
      (1 - Real.exp (-(a₂ - a₁) * k * t)) / (k ^ 2 * (a₂ - a₁))) atTop
      (𝓝 (1 / (k ^ 2 * (a₂ - a₁)))) := by
    have h := (he1.mul h1e).div_const (k ^ 2 * (a₂ - a₁))
    rwa [one_mul] at h
  have h_lim := (tendsto_exp_mul_div_sq_atTop hk).atTop_mul_pos
    (div_pos one_pos (mul_pos (sq_pos_of_pos hk) (sub_pos.mpr ha))) h_fac
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hpos := mul_pos (sub_pos.mpr ha) hk
  have h1 : 1 - Real.exp (-(a₂ - a₁) * k * t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  have he_id : Real.exp (k * t) * (1 - Real.exp (-k * t)) = Real.exp (k * t) - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add]; simp
  field_simp [hk.ne', ht.ne', (sub_pos.mpr ha).ne', h1]
  rw [← he_id]; ring_nf

/-- Rear-edge algebraic vs exponential dominance (`line 450`): `quadRectSol` at the rear edge
(`~ (k(a₂-a₁)t)⁻¹`) dominates `linearRectSol` (`~ kt exp(-(a₂-a₁)kt)`). -/
theorem quadRect_rear_dominates_linearRect_rear {k ν a₁ a₂ : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ quadRectSol k ν a₁ a₂ (a₁ + ν * t) t /
        linearRectSol k ν a₁ a₂ (a₁ + ν * t) t) atTop atTop := by
  have he1 := tendsto_one_sub_exp_neg_const_mul hk
  have h1e : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(a₂ - a₁) * k * t)) atTop (𝓝 1) :=
    (tendsto_one_sub_exp_neg_const_mul (mul_pos (sub_pos.mpr ha) hk)).congr fun t ↦ by
      congr 2; ring
  have h_fac : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-k * t)) *
      (1 - Real.exp (-(a₂ - a₁) * k * t)) / (k ^ 2 * (a₂ - a₁))) atTop
      (𝓝 (1 / (k ^ 2 * (a₂ - a₁)))) := by
    have h := (he1.mul h1e).div_const (k ^ 2 * (a₂ - a₁))
    rwa [one_mul] at h
  have h_lim := (tendsto_exp_mul_div_sq_atTop (mul_pos (sub_pos.mpr ha) hk)).atTop_mul_pos
    (div_pos one_pos (mul_pos (sq_pos_of_pos hk) (sub_pos.mpr ha))) h_fac
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [quadRectSol_rear_edge ha hk ht, linearRectSol_rear_edge ha hk.ne' ht.ne']
  have hpos := mul_pos (sub_pos.mpr ha) hk
  have h1 : 1 - Real.exp (-(a₂ - a₁) * k * t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  rw [show Real.exp ((a₂ - a₁) * k * t) = (Real.exp (-(a₂ - a₁) * k * t))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring]
  field_simp [hk.ne', ht.ne', (sub_pos.mpr ha).ne', h1,
    (Real.exp_pos (-(a₂ - a₁) * k * t)).ne']

/-- Width-dependent linear rear decay rate `(a₂ - a₁) k` vs zero exponential decay rate of
quadratic `t⁻¹` rear decay and width-independent quadratic front growth rate `k` (`line 450`). -/
theorem linearRect_rear_decay_rate_vs_quadRect {k ν a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ -Real.log (linearRectSol k ν a₁ a₂ (a₁ + ν * t) t) / t)
      atTop (𝓝 ((a₂ - a₁) * k)) ∧
    Tendsto (fun t : ℝ ↦ -Real.log (quadRectSol k ν a₁ a₂ (a₁ + ν * t) t) / t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ Real.log ((Real.exp (k * t) - 1) / (k * t * (a₂ - a₁))) / t)
      atTop (𝓝 k) ∧
    Tendsto (fun t : ℝ ↦ Real.log ((Real.exp (k * t) - 1) / (k * t * (b₂ - b₁))) / t)
      atTop (𝓝 k) := by
  have h1e : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(a₂ - a₁) * k * t)) atTop (𝓝 1) :=
    (tendsto_one_sub_exp_neg_const_mul (mul_pos (sub_pos.mpr ha) hk)).congr fun t ↦ by
      congr 2; ring
  have he1 := tendsto_one_sub_exp_neg_const_mul hk
  refine ⟨?_, ?_, (quadRectSol_front_growth_rate ha hk).1,
    (quadRectSol_front_growth_rate hb hk).1⟩
  · have h_eq : (fun t : ℝ ↦ -Real.log (linearRectSol k ν a₁ a₂ (a₁ + ν * t) t) / t) =ᶠ[atTop]
        fun t ↦ (a₂ - a₁) * k - Real.log k / t - Real.log t / t +
          Real.log (1 - Real.exp (-(a₂ - a₁) * k * t)) / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpos := mul_pos (sub_pos.mpr ha) hk
      have hsub : 0 < 1 - Real.exp (-(a₂ - a₁) * k * t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have hexp : 0 < Real.exp (-(a₂ - a₁) * k * t) := Real.exp_pos _
      have hkt : 0 < k * t := mul_pos hk ht
      have hnum : 0 < k * t * Real.exp (-(a₂ - a₁) * k * t) := mul_pos hkt hexp
      rw [linearRectSol_rear_edge ha hk.ne' ht.ne', Real.log_div hnum.ne' hsub.ne',
        Real.log_mul hkt.ne' hexp.ne', Real.log_mul hk.ne' ht.ne', Real.log_exp]
      field_simp [ht.ne']; ring
    have h_lim : Tendsto (fun t : ℝ ↦ (a₂ - a₁) * k - Real.log k / t - Real.log t / t +
        Real.log (1 - Real.exp (-(a₂ - a₁) * k * t)) / t) atTop (𝓝 ((a₂ - a₁) * k)) := by
      simpa [div_eq_mul_inv] using ((((tendsto_const_nhds (x := (a₂ - a₁) * k)).sub
        (tendsto_inv_atTop_zero.const_mul (Real.log k))).sub
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).add
        (((Real.continuousAt_log one_ne_zero).tendsto.comp h1e).mul tendsto_inv_atTop_zero))
    exact (tendsto_congr' h_eq).mpr h_lim
  · have h_eq : (fun t : ℝ ↦ -Real.log (quadRectSol k ν a₁ a₂ (a₁ + ν * t) t) / t) =ᶠ[atTop]
        fun t ↦ Real.log (k * (a₂ - a₁)) / t + Real.log t / t -
          Real.log (1 - Real.exp (-k * t)) / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 : 0 < 1 - Real.exp (-k * t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have hka := mul_pos hk (sub_pos.mpr ha)
      have hden : 0 < k * t * (a₂ - a₁) := mul_pos (mul_pos hk ht) (sub_pos.mpr ha)
      rw [quadRectSol_rear_edge ha hk ht, Real.log_div h1.ne' hden.ne',
        show k * t * (a₂ - a₁) = k * (a₂ - a₁) * t by ring, Real.log_mul hka.ne' ht.ne']
      field_simp [ht.ne']; ring
    have h_lim : Tendsto (fun t : ℝ ↦ Real.log (k * (a₂ - a₁)) / t + Real.log t / t -
        Real.log (1 - Real.exp (-k * t)) / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (((tendsto_inv_atTop_zero.const_mul
        (Real.log (k * (a₂ - a₁)))).add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).sub
        (((Real.continuousAt_log one_ne_zero).tendsto.comp he1).mul tendsto_inv_atTop_zero))
    exact (tendsto_congr' h_eq).mpr h_lim

end LinearVsQuadraticRectangular

end Papers.arxiv_2501_01795
