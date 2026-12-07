module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Fernández, Isabel Lasheras, Cecilia
   Pola, "A mathematical perspective on the paradox that chemotherapy sometimes works
   backwards", arXiv:2503.10670 (v1), https://arxiv.org/abs/2503.10670v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10670.Model
public import Papers.arxiv_2503_10670.NonautonomousPK
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Dose Average Cytotoxic Drug Effect and `E_c` Approximation Bounds

Rigorous analytical formalization of the multi-bolus time-averaged cytotoxic drug effect Eq. (16)
(`arxiv.tex:423-426`) and its discrete approximation Eq. (17) (`arxiv.tex:428-431`) under the
small-residual hypothesis Eq. (18) (`arxiv.tex:433-436`).

## Main declarations

- `Papers.arxiv_2503_10670.averageCytotoxicEffect_eq_integral_div`: equivalence between the
  averaged `emaxCytotoxicEffect` integral and Eq. (16).
- `Papers.arxiv_2503_10670.averageCytotoxicEffect_le_approx`: unconditional upper bound showing
  that the exact multi-dose average Eq. (16) never exceeds Eq. (17).
- `Papers.arxiv_2503_10670.averageCytotoxicEffect_lt_approx`: strict inequality showing that
  Eq. (16) is strictly smaller than Eq. (17) for finite `T > 0` and positive doses (`N ≥ 1`), so
  Eq. (17) is an asymptotic approximation rather than a literal equality.
- `Papers.arxiv_2503_10670.averageCytotoxicEffect_approx_bounds`: exact two-sided quantitative
  error bound for Eq. (17) minus Eq. (16) in terms of the residual ratio
  `σ_c d̄ exp(-λ_c Δ) / k₂` from Eq. (18).
- `Papers.arxiv_2503_10670.averageCytotoxicEffect_approx_bounds_equispaced`: specialization to
  equispaced bolus schedules `t_i = t₀ + i Δ`.
- `Papers.arxiv_2503_10670.table2_hyp_valid`: validation of Eq. (18) for the Paclitaxel
  parameters in Table 2 (`arxiv.tex:460`) and Table 3 (`arxiv.tex:481-486`).

## Source correspondence

* `arxiv.tex`: Eq. (16) (lines 423–426), Eq. (17) (lines 428–431), Eq. (18) (lines 433–436),
  Table 2 (line 460), and Table 3 (lines 481–486).

## Formalization Notes

Eq. (17) (`arxiv.tex:429`) is written as an equality in the source text while introduced as an
approximated discrete version of Eq. (16) under Eq. (18) (`σ_c d̄ exp(-λ_c Δ_c) ≪ k₂`). See
`README.md#formalization-notes` for the exact upper bound, strict inequality, and two-sided
quantitative error estimate proved here.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set

namespace Papers.arxiv_2503_10670

private def singlePulseConc (lam sigma dBar t0 t : ℝ) : ℝ :=
  (Ici t0).indicator (fun r ↦ sigma * dBar * Real.exp (-lam * (r - t0))) t

private lemma singlePulseConc_nonneg {lam sigma dBar : ℝ} (hsd : 0 ≤ sigma * dBar)
    (t0 t : ℝ) :
    0 ≤ singlePulseConc lam sigma dBar t0 t :=
  Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hsd (Real.exp_pos _).le) _

private lemma measurable_singlePulseConc (lam sigma dBar t0 : ℝ) :
    Measurable (singlePulseConc lam sigma dBar t0) :=
  Measurable.indicator
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).measurable)
    measurableSet_Ici

private lemma discretePKConcentration_const_eq_sum (lam sigma dBar : ℝ) {N : ℕ}
    (tDose : Fin N → ℝ) (t : ℝ) :
    discretePKConcentration lam sigma tDose (fun _ ↦ dBar) t =
      ∑ i : Fin N, singlePulseConc lam sigma dBar (tDose i) t := by
  rw [discretePKConcentration_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [singlePulseConc, Set.indicator_apply, Set.mem_Ici]
  split_ifs with h
  · rw [show -lam * (t - tDose i) = -lam * t + lam * tDose i by ring, Real.exp_add]
    ring
  · ring

private lemma discretePKConcentration_const_nonneg {lam sigma dBar : ℝ} {N : ℕ}
    {tDose : Fin N → ℝ} (hsd : 0 ≤ sigma * dBar) (t : ℝ) :
    0 ≤ discretePKConcentration lam sigma tDose (fun _ ↦ dBar) t := by
  rw [discretePKConcentration_const_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ singlePulseConc_nonneg hsd (tDose i) t

private lemma measurable_discretePKConcentration_const (lam sigma dBar : ℝ) {N : ℕ}
    (tDose : Fin N → ℝ) :
    Measurable (fun t ↦ discretePKConcentration lam sigma tDose (fun _ ↦ dBar) t) := by
  have heq : (fun t ↦ discretePKConcentration lam sigma tDose (fun _ ↦ dBar) t) =
      fun t ↦ ∑ i : Fin N, singlePulseConc lam sigma dBar (tDose i) t := by
    ext t; exact discretePKConcentration_const_eq_sum lam sigma dBar tDose t
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_singlePulseConc lam sigma dBar (tDose i)

private lemma intervalIntegrable_emax_of_measurable_nonneg {k1 k2 : ℝ} (hk2 : 0 < k2)
    {c : ℝ → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ t : ℝ, 0 ≤ c t) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ emaxCytotoxicEffect k1 k2 (c t)) MeasureTheory.volume a b := by
  have hm : Measurable (fun t ↦ emaxCytotoxicEffect k1 k2 (c t)) := by
    simp only [emaxCytotoxicEffect_def]
    exact (measurable_const.mul hc_meas).div (measurable_const.add hc_meas)
  have hbound : ∀ t : ℝ, ‖emaxCytotoxicEffect k1 k2 (c t)‖ ≤ |k1| := fun t ↦ by
    have hct := hc_nn t
    have hden : 0 < k2 + c t := add_pos_of_pos_of_nonneg hk2 hct
    rw [Real.norm_eq_abs, emaxCytotoxicEffect_def, mul_div_assoc, abs_mul,
      abs_of_nonneg (div_nonneg hct hden.le)]
    exact mul_le_of_le_one_right (abs_nonneg k1) ((div_le_one hden).mpr (by linarith))
  refine intervalIntegrable_iff.mpr (IntegrableOn.mono_set ?_ Set.uIoc_subset_uIcc)
  exact Measure.integrableOn_of_bounded isCompact_uIcc.measure_lt_top.ne hm.aestronglyMeasurable
    (ae_of_all _ hbound)

private lemma intervalIntegral_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b ∧
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ ⟨by simp, by simp⟩) fun i s' hi ih hf ↦ ?_
  have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
    hf i (Finset.mem_insert_self i s')
  obtain ⟨hs'_int, hs'_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
  have heq : (fun t ↦ ∑ j ∈ insert i s', f j t) = fun t ↦ f i t + ∑ j ∈ s', f j t := by
    ext t; exact Finset.sum_insert hi
  rw [heq]
  refine ⟨hfi.add hs'_int, ?_⟩
  rw [intervalIntegral.integral_add hfi hs'_int, hs'_eq, Finset.sum_insert hi]

private lemma emaxCytotoxicEffect_sum_le {k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 < k2)
    {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    emaxCytotoxicEffect k1 k2 (∑ i ∈ s, f i) ≤
      ∑ i ∈ s, emaxCytotoxicEffect k1 k2 (f i) := by
  simp only [emaxCytotoxicEffect_def, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hfi : 0 ≤ f i := hf i hi
  have hle : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum hf hi
  exact div_le_div_of_nonneg_left (mul_nonneg hk1 hfi) (add_pos_of_pos_of_nonneg hk2 hfi)
    (by linarith)

private lemma emaxCytotoxicEffect_mono {k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 < k2)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    emaxCytotoxicEffect k1 k2 x ≤ emaxCytotoxicEffect k1 k2 y := by
  simp only [emaxCytotoxicEffect_def]
  have hxden : 0 < k2 + x := by linarith
  have hyden : 0 < k2 + y := by linarith
  rw [div_le_div_iff₀ hxden hyden]
  nlinarith [mul_nonneg hk1 (sub_nonneg.mpr hxy)]

private lemma integral_emax_singlePulse_Icc {lam_c k1 k2 sigma_c dBar T t0 : ℝ}
    (hlam : 0 < lam_c) (hk2 : 0 < k2) (hsd : 0 ≤ sigma_c * dBar) (ht0 : t0 ∈ Icc (0 : ℝ) T) :
    ∫ t in (0 : ℝ)..T,
        emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar t0 t) =
      (k1 / lam_c) *
        Real.log ((k2 + sigma_c * dBar) /
          (k2 + sigma_c * dBar * Real.exp (-lam_c * (T - t0)))) := by
  have hint1 : IntervalIntegrable
      (fun t ↦ emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar t0 t))
      MeasureTheory.volume 0 t0 :=
    intervalIntegrable_emax_of_measurable_nonneg hk2
      (measurable_singlePulseConc lam_c sigma_c dBar t0) (singlePulseConc_nonneg hsd t0) 0 t0
  have hint2 : IntervalIntegrable
      (fun t ↦ emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar t0 t))
      MeasureTheory.volume t0 T :=
    intervalIntegrable_emax_of_measurable_nonneg hk2
      (measurable_singlePulseConc lam_c sigma_c dBar t0) (singlePulseConc_nonneg hsd t0) t0 T
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hleft : ∫ t in (0 : ℝ)..t0,
      emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar t0 t) = 0 := by
    rw [intervalIntegral.integral_of_le ht0.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      have hnot : t ∉ Ici t0 := not_le.mpr ht.2
      simp [singlePulseConc, Set.indicator_of_notMem hnot, emaxCytotoxicEffect_def]
  have hright : ∫ t in t0..T,
      emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar t0 t) =
      ∫ t in t0..T,
        emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * (t - t0))) := by
    rw [intervalIntegral.integral_of_le ht0.2, intervalIntegral.integral_of_le ht0.2]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      have hmem : t ∈ Ici t0 := ht.1.le
      simp [singlePulseConc, Set.indicator_of_mem hmem]
  have hshift : ∫ t in t0..T,
      emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * (t - t0))) =
      ∫ u in (0 : ℝ)..(T - t0),
        emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * u)) := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun u ↦ emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * u))) t0
      (a := t0) (b := T)
    simpa only [sub_self] using h
  rw [← hsplit, hleft, zero_add, hright, hshift]
  exact single_dose_emax_integral (T - t0) hlam hk2 hsd

private lemma log_ratio_sub_eq {k2 sd r : ℝ} (hk2 : 0 < k2) (hsd : 0 ≤ sd) (hr : 0 ≤ r) :
    Real.log ((k2 + sd) / (k2 + sd * r)) =
      Real.log (1 + sd / k2) - Real.log (1 + sd * r / k2) := by
  have hk2' : k2 ≠ 0 := hk2.ne'
  have h1 : 1 + sd / k2 = (k2 + sd) / k2 := by field_simp
  have h2 : 1 + sd * r / k2 = (k2 + sd * r) / k2 := by field_simp
  have heq : (k2 + sd) / (k2 + sd * r) = (1 + sd / k2) / (1 + sd * r / k2) := by
    rw [h1, h2]; field_simp
  rw [heq, Real.log_div (by positivity) (by positivity)]

/-- Equivalence between the time-averaged `emaxCytotoxicEffect` integral and Eq. (16)
(`arxiv.tex:423-426`). -/
theorem averageCytotoxicEffect_eq_integral_div (lam_c k1 k2 sigma_c dBar T : ℝ) {N : ℕ}
    (tDose : Fin N → ℝ) :
    (1 / T) * ∫ t in (0 : ℝ)..T,
        emaxCytotoxicEffect k1 k2
          (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) =
      (k1 / T) * ∫ t in (0 : ℝ)..T,
        discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t /
          (k2 + discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) := by
  have heq : (fun t ↦ emaxCytotoxicEffect k1 k2
      (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)) =
      fun t ↦ k1 * (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t /
        (k2 + discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)) := by
    ext t; simp [emaxCytotoxicEffect_def, mul_div_assoc]
  rw [heq, intervalIntegral.integral_const_mul]
  ring

/-- **Exact upper bound for Eq. (16) by Eq. (17)** (`arxiv.tex:423-431`): for every bolus schedule
in `[0, T]`, the exact time-averaged cytotoxic effect Eq. (16) never exceeds the Eq. (17)
expression `(N_c k₁ / (λ_c T)) log(1 + d̄_c σ_c / k₂)`. -/
theorem averageCytotoxicEffect_le_approx {lam_c k1 k2 sigma_c dBar T : ℝ} {N : ℕ}
    {tDose : Fin N → ℝ} (hlam : 0 < lam_c) (hk1 : 0 ≤ k1) (hk2 : 0 < k2) (hT : 0 < T)
    (hsd : 0 ≤ sigma_c * dBar) (htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T) :
    (1 / T) * ∫ t in (0 : ℝ)..T,
        emaxCytotoxicEffect k1 k2
          (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) ≤
      (N : ℝ) * k1 / (lam_c * T) * Real.log (1 + dBar * sigma_c / k2) := by
  have hint_c : IntervalIntegrable
      (fun t ↦ emaxCytotoxicEffect k1 k2
        (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t))
      MeasureTheory.volume 0 T :=
    intervalIntegrable_emax_of_measurable_nonneg hk2
      (measurable_discretePKConcentration_const lam_c sigma_c dBar tDose)
      (discretePKConcentration_const_nonneg hsd) 0 T
  have hint_i : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t))
      MeasureTheory.volume 0 T := fun i ↦
    intervalIntegrable_emax_of_measurable_nonneg hk2
      (measurable_singlePulseConc lam_c sigma_c dBar (tDose i))
      (singlePulseConc_nonneg hsd (tDose i)) 0 T
  obtain ⟨hsum_int_able, hsum_int⟩ :=
    intervalIntegral_finset_sum_le Finset.univ fun i _ ↦ hint_i i
  have hpt : ∀ t : ℝ,
      emaxCytotoxicEffect k1 k2 (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) ≤
        ∑ i : Fin N,
          emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) := by
    intro t
    rw [discretePKConcentration_const_eq_sum]
    exact emaxCytotoxicEffect_sum_le hk1 hk2 Finset.univ
      fun i _ ↦ singlePulseConc_nonneg hsd (tDose i) t
  have hint_mono :
      ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) ≤
        ∫ t in (0 : ℝ)..T, ∑ i : Fin N,
          emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) :=
    intervalIntegral.integral_mono_on hT.le hint_c hsum_int_able fun t _ ↦ hpt t
  have hterm_le : ∀ i : Fin N,
      ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) ≤
        (k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2) := fun i ↦ by
    rw [integral_emax_singlePulse_Icc hlam hk2 hsd (htDose i),
      log_ratio_sub_eq hk2 hsd (Real.exp_pos _).le, mul_comm dBar sigma_c]
    have hnn : 0 ≤ sigma_c * dBar * Real.exp (-lam_c * (T - tDose i)) / k2 := by positivity
    have hlog_nn : 0 ≤ Real.log (1 + sigma_c * dBar * Real.exp (-lam_c * (T - tDose i)) / k2) :=
      Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hk1 hlam.le)
  have hsum_le :
      ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) ≤
        (N : ℝ) * ((k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2)) := by
    calc ∫ t in (0 : ℝ)..T,
            emaxCytotoxicEffect k1 k2
              (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)
        ≤ ∑ i : Fin N, ∫ t in (0 : ℝ)..T,
            emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) :=
          hsum_int ▸ hint_mono
      _ ≤ ∑ _i : Fin N, (k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (N : ℝ) * ((k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (1 / T) * ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)
      ≤ (1 / T) * ((N : ℝ) * ((k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2))) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hT.le)
    _ = (N : ℝ) * k1 / (lam_c * T) * Real.log (1 + dBar * sigma_c / k2) := by ring

/-- **Strict inequality showing Eq. (17) is an approximation rather than an exact identity**
(`arxiv.tex:423-436`): whenever `N_c ≥ 1`, `k₁ > 0`, and `σ_c d̄_c > 0`, the exact multi-dose
average Eq. (16) is strictly smaller than Eq. (17). -/
theorem averageCytotoxicEffect_lt_approx {lam_c k1 k2 sigma_c dBar T : ℝ} {N : ℕ}
    {tDose : Fin N → ℝ} (hN : 0 < N) (hlam : 0 < lam_c) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hT : 0 < T) (hsd : 0 < sigma_c * dBar) (htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T) :
    (1 / T) * ∫ t in (0 : ℝ)..T,
        emaxCytotoxicEffect k1 k2
          (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) <
      (N : ℝ) * k1 / (lam_c * T) * Real.log (1 + dBar * sigma_c / k2) := by
  have hint_c : IntervalIntegrable
      (fun t ↦ emaxCytotoxicEffect k1 k2
        (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t))
      MeasureTheory.volume 0 T :=
    intervalIntegrable_emax_of_measurable_nonneg hk2
      (measurable_discretePKConcentration_const lam_c sigma_c dBar tDose)
      (discretePKConcentration_const_nonneg hsd.le) 0 T
  have hint_i : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t))
      MeasureTheory.volume 0 T := fun i ↦
    intervalIntegrable_emax_of_measurable_nonneg hk2
      (measurable_singlePulseConc lam_c sigma_c dBar (tDose i))
      (singlePulseConc_nonneg hsd.le (tDose i)) 0 T
  obtain ⟨hsum_int_able, hsum_int⟩ :=
    intervalIntegral_finset_sum_le Finset.univ fun i _ ↦ hint_i i
  have hpt : ∀ t : ℝ,
      emaxCytotoxicEffect k1 k2 (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) ≤
        ∑ i : Fin N,
          emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) := fun t ↦ by
    rw [discretePKConcentration_const_eq_sum]
    exact emaxCytotoxicEffect_sum_le hk1.le hk2 Finset.univ
      fun i _ ↦ singlePulseConc_nonneg hsd.le (tDose i) t
  have hint_mono :
      ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) ≤
        ∑ i : Fin N, ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) := by
    rw [← hsum_int]
    exact intervalIntegral.integral_mono_on hT.le hint_c hsum_int_able fun t _ ↦ hpt t
  have hterm_lt : ∀ i : Fin N,
      ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) <
        (k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2) := fun i ↦ by
    rw [integral_emax_singlePulse_Icc hlam hk2 hsd.le (htDose i),
      log_ratio_sub_eq hk2 hsd.le (Real.exp_pos _).le, mul_comm dBar sigma_c]
    have hpos : 0 < sigma_c * dBar * Real.exp (-lam_c * (T - tDose i)) / k2 := by positivity
    have hlog_pos : 0 < Real.log (1 + sigma_c * dBar * Real.exp (-lam_c * (T - tDose i)) / k2) :=
      Real.log_pos (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos hk1 hlam)
  have hsum_lt :
      ∑ i : Fin N, ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t) <
        (N : ℝ) * ((k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2)) := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin N, ∫ t in (0 : ℝ)..T,
            emaxCytotoxicEffect k1 k2 (singlePulseConc lam_c sigma_c dBar (tDose i) t)
        < ∑ _i : Fin N, (k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm_lt i
      _ = (N : ℝ) * ((k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (1 / T) * ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)
      < (1 / T) * ((N : ℝ) * ((k1 / lam_c) * Real.log (1 + dBar * sigma_c / k2))) :=
        mul_lt_mul_of_pos_left (hint_mono.trans_lt hsum_lt) (div_pos one_pos hT)
    _ = (N : ℝ) * k1 / (lam_c * T) * Real.log (1 + dBar * sigma_c / k2) := by ring

/-- **Two-sided quantitative approximation bound under Eq. (18)** (`arxiv.tex:423-436`): when the
bolus intervals `[t_i, t_i + Δ]` are pairwise separated inside `[0, T]`, the difference between
Eq. (17) and the exact multi-dose average Eq. (16) is nonnegative and bounded above by
`(N_c k₁ / (λ_c T)) log(1 + σ_c d̄_c exp(-λ_c Δ) / k₂)` and by
`(N_c k₁ / (λ_c T)) · (σ_c d̄_c exp(-λ_c Δ) / k₂)`. -/
theorem averageCytotoxicEffect_approx_bounds {lam_c k1 k2 sigma_c dBar T Δ : ℝ} {N : ℕ}
    {tDose : Fin N → ℝ} (hlam : 0 < lam_c) (hk1 : 0 ≤ k1) (hk2 : 0 < k2) (hT : 0 < T)
    (hsd : 0 ≤ sigma_c * dBar) (hΔ : 0 ≤ Δ)
    (hstart : ∀ i : Fin N, 0 ≤ tDose i)
    (hsep : ∀ (i : Fin N) (hi : i.val + 1 < N), tDose i + Δ ≤ tDose ⟨i.val + 1, hi⟩)
    (hend : ∀ i : Fin N, tDose i + Δ ≤ T) :
    let exact := (1 / T) * ∫ t in (0 : ℝ)..T,
      emaxCytotoxicEffect k1 k2 (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)
    let approx := (N : ℝ) * k1 / (lam_c * T) * Real.log (1 + dBar * sigma_c / k2)
    let errRatio := sigma_c * dBar * Real.exp (-lam_c * Δ) / k2
    0 ≤ approx - exact ∧
      approx - exact ≤ ((N : ℝ) * k1 / (lam_c * T)) * Real.log (1 + errRatio) ∧
      ((N : ℝ) * k1 / (lam_c * T)) * Real.log (1 + errRatio) ≤
        ((N : ℝ) * k1 / (lam_c * T)) * errRatio := by
  intro exact approx errRatio
  have htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T := fun i ↦
    ⟨hstart i, (hend i).trans' (by linarith)⟩
  have hup : exact ≤ approx :=
    averageCytotoxicEffect_le_approx hlam hk1 hk2 hT hsd htDose
  have hc_int : IntegrableOn
      (fun t ↦ emaxCytotoxicEffect k1 k2
        (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t))
      (Ioc 0 T) :=
    (intervalIntegrable_emax_of_measurable_nonneg hk2
      (measurable_discretePKConcentration_const lam_c sigma_c dBar tDose)
      (discretePKConcentration_const_nonneg hsd) 0 T).1
  have hsub_le : ∀ i : Fin N,
      (k1 / lam_c) *
          Real.log ((k2 + sigma_c * dBar) / (k2 + sigma_c * dBar * Real.exp (-lam_c * Δ))) ≤
        ∫ t in Ioc (tDose i) (tDose i + Δ),
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) := by
    intro i
    have hshift :
        ∫ t in (tDose i)..(tDose i + Δ),
            emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * (t - tDose i))) =
          (k1 / lam_c) *
            Real.log ((k2 + sigma_c * dBar) /
              (k2 + sigma_c * dBar * Real.exp (-lam_c * Δ))) := by
      have hs := intervalIntegral.integral_comp_sub_right
        (fun u ↦ emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * u))) (tDose i)
        (a := tDose i) (b := tDose i + Δ)
      simp only [sub_self, add_sub_cancel_left] at hs
      rw [hs]
      exact single_dose_emax_integral Δ hlam hk2 hsd
    have hle_i : tDose i ≤ tDose i + Δ := by linarith
    have hint_pulse : IntervalIntegrable
        (fun t ↦ emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * (t - tDose i))))
        MeasureTheory.volume (tDose i) (tDose i + Δ) :=
      intervalIntegrable_emax_of_measurable_nonneg hk2
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).measurable)
        (fun _ ↦ mul_nonneg hsd (Real.exp_pos _).le) (tDose i) (tDose i + Δ)
    have hint_conc : IntervalIntegrable
        (fun t ↦ emaxCytotoxicEffect k1 k2
          (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t))
        MeasureTheory.volume (tDose i) (tDose i + Δ) :=
      intervalIntegrable_emax_of_measurable_nonneg hk2
        (measurable_discretePKConcentration_const lam_c sigma_c dBar tDose)
        (discretePKConcentration_const_nonneg hsd) (tDose i) (tDose i + Δ)
    have hmono := intervalIntegral.integral_mono_on hle_i hint_pulse hint_conc fun t ht ↦ by
      have hge_pulse : sigma_c * dBar * Real.exp (-lam_c * (t - tDose i)) ≤
          discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t := by
        rw [discretePKConcentration_const_eq_sum]
        have hmem : t ∈ Ici (tDose i) := ht.1
        have h1 : sigma_c * dBar * Real.exp (-lam_c * (t - tDose i)) =
            singlePulseConc lam_c sigma_c dBar (tDose i) t := by
          simp [singlePulseConc, Set.indicator_of_mem hmem]
        rw [h1]
        exact Finset.single_le_sum (fun j _ ↦ singlePulseConc_nonneg hsd (tDose j) t)
          (Finset.mem_univ i)
      exact emaxCytotoxicEffect_mono hk1 hk2 (mul_nonneg hsd (Real.exp_pos _).le) hge_pulse
    rw [← intervalIntegral.integral_of_le hle_i]
    exact hshift ▸ hmono
  have hmono_step : ∀ {a b : Fin N}, a < b → tDose a + Δ ≤ tDose b := by
    intro a b hab
    have hrec : ∀ k : ℕ, ∀ x : Fin N, x.val + k = b.val → x < b →
        tDose x + Δ ≤ tDose b := by
      intro k
      induction k with
      | zero =>
        intro x hx hxb
        rw [add_zero] at hx
        exact absurd (Fin.ext hx) hxb.ne
      | succ k ih =>
        intro x hx hxb
        have hx1 : x.val + 1 < N := by omega
        have h1 := hsep x hx1
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hxb) with h_eq | h_lt
        · have hb_eq : (⟨x.val + 1, hx1⟩ : Fin N) = b := Fin.ext h_eq
          rwa [hb_eq] at h1
        · have hnext := ih ⟨x.val + 1, hx1⟩ (by simp; omega) (Fin.mk_lt_mk.mpr h_lt)
          linarith
    exact hrec (b.val - a.val) a (by omega) hab
  have hsum_int_le :
      ∑ i : Fin N, ∫ t in Ioc (tDose i) (tDose i + Δ),
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) ≤
        ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) := by
    let g := fun t ↦ emaxCytotoxicEffect k1 k2
      (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)
    have hunion_step : ∀ s : Finset (Fin N),
        ∑ i ∈ s, ∫ t in Ioc (tDose i) (tDose i + Δ), g t =
          ∫ t in ⋃ i ∈ s, Ioc (tDose i) (tDose i + Δ), g t := by
      classical
      intro s
      refine Finset.induction_on s (by simp) fun i s' hi ih ↦ ?_
      have hdisj_i : Disjoint (Ioc (tDose i) (tDose i + Δ))
          (⋃ j ∈ s', Ioc (tDose j) (tDose j + Δ)) := by
        rw [Set.disjoint_left]
        intro t hti hts
        simp only [Set.mem_iUnion, exists_prop] at hts
        obtain ⟨j, hj, htj⟩ := hts
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · linarith [hti.2, htj.1, hmono_step hlt]
        · linarith [hti.1, htj.2, hmono_step hgt]
      have hi_int : IntegrableOn g (Ioc (tDose i) (tDose i + Δ)) :=
        hc_int.mono_set (Ioc_subset_Ioc (hstart i) (hend i))
      have hs'_int : IntegrableOn g (⋃ j ∈ s', Ioc (tDose j) (tDose j + Δ)) :=
        hc_int.mono_set (Set.iUnion₂_subset fun j _ ↦ Ioc_subset_Ioc (hstart j) (hend j))
      have hbi_eq : (⋃ j ∈ insert i s', Ioc (tDose j) (tDose j + Δ)) =
          Ioc (tDose i) (tDose i + Δ) ∪ ⋃ j ∈ s', Ioc (tDose j) (tDose j + Δ) := by
        ext x; simp
      rw [Finset.sum_insert hi, ih, hbi_eq,
        MeasureTheory.setIntegral_union hdisj_i
          (Finset.measurableSet_biUnion s' fun _ _ ↦ measurableSet_Ioc) hi_int hs'_int]
    rw [intervalIntegral.integral_of_le hT.le, hunion_step Finset.univ]
    exact MeasureTheory.setIntegral_mono_set hc_int
      (ae_of_all _ fun t ↦ show (0 : ℝ) ≤ g t by
        dsimp [g]; rw [emaxCytotoxicEffect_def]
        exact div_nonneg (mul_nonneg hk1 (discretePKConcentration_const_nonneg hsd t))
          (add_pos_of_pos_of_nonneg hk2 (discretePKConcentration_const_nonneg hsd t)).le)
      (Eventually.of_forall fun t ht ↦
        Set.iUnion₂_subset (fun j _ ↦ Ioc_subset_Ioc (hstart j) (hend j)) ht)
  have hlow_sum :
      (N : ℝ) * ((k1 / lam_c) *
          Real.log ((k2 + sigma_c * dBar) / (k2 + sigma_c * dBar * Real.exp (-lam_c * Δ)))) ≤
        ∫ t in (0 : ℝ)..T,
          emaxCytotoxicEffect k1 k2
            (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) := by
    calc (N : ℝ) * ((k1 / lam_c) *
            Real.log ((k2 + sigma_c * dBar) / (k2 + sigma_c * dBar * Real.exp (-lam_c * Δ))))
        = ∑ _i : Fin N, (k1 / lam_c) *
            Real.log ((k2 + sigma_c * dBar) /
              (k2 + sigma_c * dBar * Real.exp (-lam_c * Δ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, ∫ t in Ioc (tDose i) (tDose i + Δ),
            emaxCytotoxicEffect k1 k2
              (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) :=
          Finset.sum_le_sum fun i _ ↦ hsub_le i
      _ ≤ ∫ t in (0 : ℝ)..T,
            emaxCytotoxicEffect k1 k2
              (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t) := hsum_int_le
  have hlow :
      approx - ((N : ℝ) * k1 / (lam_c * T)) * Real.log (1 + errRatio) ≤ exact := by
    have hlog := log_ratio_sub_eq hk2 hsd (Real.exp_pos (-lam_c * Δ)).le
    have h1 :
        approx - ((N : ℝ) * k1 / (lam_c * T)) * Real.log (1 + errRatio) =
          (1 / T) * ((N : ℝ) * ((k1 / lam_c) *
            Real.log ((k2 + sigma_c * dBar) /
              (k2 + sigma_c * dBar * Real.exp (-lam_c * Δ))))) := by
      dsimp [approx, errRatio]
      rw [hlog, mul_comm dBar sigma_c]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hlow_sum (div_nonneg zero_le_one hT.le)
  have hlog_lin : Real.log (1 + errRatio) ≤ errRatio := by
    have herr_nn : 0 ≤ errRatio := by dsimp [errRatio]; positivity
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
  refine ⟨sub_nonneg.mpr hup, by linarith, ?_⟩
  exact mul_le_mul_of_nonneg_left hlog_lin (by positivity)

/-- Specialization of `averageCytotoxicEffect_approx_bounds` to equispaced bolus schedules
`tDose i = t₀ + i * Δ` (`arxiv.tex:412, 428-436`). -/
theorem averageCytotoxicEffect_approx_bounds_equispaced {lam_c k1 k2 sigma_c dBar T t0 Δ : ℝ}
    {N : ℕ} (hlam : 0 < lam_c) (hk1 : 0 ≤ k1) (hk2 : 0 < k2) (hT : 0 < T)
    (hsd : 0 ≤ sigma_c * dBar) (ht0 : 0 ≤ t0) (hΔ : 0 ≤ Δ)
    (hTN : t0 + (N : ℝ) * Δ ≤ T) :
    let tDose : Fin N → ℝ := fun i ↦ t0 + (i : ℝ) * Δ
    let exact := (1 / T) * ∫ t in (0 : ℝ)..T,
      emaxCytotoxicEffect k1 k2 (discretePKConcentration lam_c sigma_c tDose (fun _ ↦ dBar) t)
    let approx := (N : ℝ) * k1 / (lam_c * T) * Real.log (1 + dBar * sigma_c / k2)
    let errRatio := sigma_c * dBar * Real.exp (-lam_c * Δ) / k2
    0 ≤ approx - exact ∧
      approx - exact ≤ ((N : ℝ) * k1 / (lam_c * T)) * Real.log (1 + errRatio) ∧
      ((N : ℝ) * k1 / (lam_c * T)) * Real.log (1 + errRatio) ≤
        ((N : ℝ) * k1 / (lam_c * T)) * errRatio := by
  let tDose : Fin N → ℝ := fun i ↦ t0 + (i : ℝ) * Δ
  refine averageCytotoxicEffect_approx_bounds (tDose := tDose) hlam hk1 hk2 hT hsd hΔ
    (fun i ↦ add_nonneg ht0 (mul_nonneg (Nat.cast_nonneg i.val) hΔ))
    (fun i hi ↦ by dsimp [tDose]; push_cast; linarith)
    (fun i ↦ ?_)
  have hiN : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  calc tDose i + Δ = t0 + ((i.val : ℝ) + 1) * Δ := by dsimp [tDose]; ring
    _ ≤ t0 + (N : ℝ) * Δ := by nlinarith [mul_le_mul_of_nonneg_right hiN hΔ]
    _ ≤ T := hTN

/-- Intended-domain verification of Eq. (18) (`σ_c d̄_c exp(-λ_c Δ_c) ≪ k₂`,
`arxiv.tex:434, 467`) for the Paclitaxel parameters in Table 2
(`λ_c = 5.55`, `k₁ = 115.12`, `k₂ / σ_c = 65.67`, `arxiv.tex:460`) and every schedule in
Table 3 (`Δ_c ∈ {5, 3, 2, 1, 0.5, 0.33}`, `arxiv.tex:481-486`): the smallness ratio
`d̄_c exp(-λ_c Δ_c) / (k₂ / σ_c)` is strictly below `1 / 100`. -/
theorem table2_hyp_valid :
    (0 : ℝ) < 5.55 ∧ (0 : ℝ) < 115.12 ∧ (0 : ℝ) < 65.67 ∧
      26.67 * Real.exp (-5.55 * 5) / 65.67 < 1 / 100 ∧
      16 * Real.exp (-5.55 * 3) / 65.67 < 1 / 100 ∧
      10.67 * Real.exp (-5.55 * 2) / 65.67 < 1 / 100 ∧
      5.33 * Real.exp (-5.55 * 1) / 65.67 < 1 / 100 ∧
      2.67 * Real.exp (-5.55 * 0.5) / 65.67 < 1 / 100 ∧
      1.78 * Real.exp (-5.55 * 0.33) / 65.67 < 1 / 100 := by
  have hexp_le : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    intro x hx
    have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have h := Real.sum_le_exp_of_nonneg hx 3
      simpa [Finset.sum_range_succ, Nat.factorial] using h
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h5 : Real.exp (-5.55 * 5) ≤ 1 / (1 + 27.75 + 27.75 ^ 2 / 2) := by
    simpa [show (5.55 : ℝ) * 5 = 27.75 by norm_num] using hexp_le 27.75 (by norm_num)
  have h3 : Real.exp (-5.55 * 3) ≤ 1 / (1 + 16.65 + 16.65 ^ 2 / 2) := by
    simpa [show (5.55 : ℝ) * 3 = 16.65 by norm_num] using hexp_le 16.65 (by norm_num)
  have h2 : Real.exp (-5.55 * 2) ≤ 1 / (1 + 11.1 + 11.1 ^ 2 / 2) := by
    simpa [show (5.55 : ℝ) * 2 = 11.1 by norm_num] using hexp_le 11.1 (by norm_num)
  have h1 : Real.exp (-5.55 * 1) ≤ 1 / (1 + 5.55 + 5.55 ^ 2 / 2) := by
    simpa [show (5.55 : ℝ) * 1 = 5.55 by norm_num] using hexp_le 5.55 (by norm_num)
  have h05 : Real.exp (-5.55 * 0.5) ≤ 1 / (1 + 2.775 + 2.775 ^ 2 / 2) := by
    simpa [show (5.55 : ℝ) * 0.5 = 2.775 by norm_num] using hexp_le 2.775 (by norm_num)
  have h033 : Real.exp (-5.55 * 0.33) ≤ 1 / (1 + 1.8315 + 1.8315 ^ 2 / 2) := by
    simpa [show (5.55 : ℝ) * 0.33 = 1.8315 by norm_num] using hexp_le 1.8315 (by norm_num)
  norm_num at h5 h3 h2 h1 h05 h033
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (-5.55 : ℝ) * 5 = -(111 / 4) by norm_num]; norm_num; linarith
  · rw [show (-5.55 : ℝ) * 3 = -(333 / 20) by norm_num]; norm_num; linarith
  · rw [show (-5.55 : ℝ) * 2 = -(111 / 10) by norm_num]; norm_num; linarith
  · rw [show (-5.55 : ℝ) * 1 = -(111 / 20) by norm_num]; norm_num; linarith
  · rw [show (-5.55 : ℝ) * 0.5 = -(111 / 40) by norm_num]; norm_num; linarith
  · rw [show (-5.55 : ℝ) * 0.33 = -(3663 / 2000) by norm_num]; norm_num; linarith

end Papers.arxiv_2503_10670

end
