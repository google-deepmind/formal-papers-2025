module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2501_12066.ChernoffStein

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sublinear Growth of Relative Entropy on `[0, 1]^n`

Formalizes Appendix C (*Sublinear Growth of `D(p_n ‖ q_n)`*) of Fahs, Abou Faycal, and Issa
(`arXiv:2501.12066v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `sublinearP` and `sublinearQ`: uniform reference measure `p_n` and piecewise-constant density
  measure `q_n` on `[0, 1]^n` (`n ≥ 3`).
- `klDivBase_sublinearP_sublinearQ_eq` and `tendsto_klDivBase_sublinear_div_logb_sqrt`.
- `isKLGood_sublinear_const` and `tendsto_neg_logb_optTypeTwoError_sublinear` (`τ ∈ (0, 1)`).
- `optTypeTwoError_sublinear_eq_zero_of_one_le` and `not_sublinear_gcsl_of_one_le_tau`.

## Source correspondence
- Appendix C (`ISIT_arxiv.tex` L1806–1854): density construction, exact KL formula and `log √n`
  asymptotics, goodness of constant `δ`, and Chernoff–Stein exponential rate.

## Formalization notes
- Appendix C Lemma (`ISIT_arxiv.tex` L1835–1840): claims `-log β_τ^[n] = D_n + o(D_n)` for all
  `τ > 0`; fails for all `τ ≥ 1`, where `optTypeTwoError (sublinearP n) (sublinearQ n) τ = 0`
  (`not_sublinear_gcsl_of_one_le_tau`). Repaired by restricting to `0 < τ < 1`.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_12066

section SublinearSetup

/-- Uniform probability measure `p_n` on `[0, 1]^n` (`Fin n → ℝ`). -/
@[expose] noncomputable def sublinearP (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Defining equation for `sublinearP`. -/
theorem sublinearP_def (n : ℕ) :
    sublinearP n = Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `sublinearP n` equals Lebesgue volume restricted to the unit cube `[0, 1]^n`. -/
theorem sublinearP_eq_volume_restrict (n : ℕ) :
    sublinearP n = volume.restrict (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

/-- `sublinearP n` is a probability measure for every `n : ℕ`. -/
theorem isProbabilityMeasure_sublinearP (n : ℕ) : IsProbabilityMeasure (sublinearP n) := by
  refine ⟨?_⟩
  simp [sublinearP_def, Measure.pi_univ, Measure.restrict_apply, Real.volume_Icc]

/-- The inner subcube `[0, n^(-1/n)]^n ⊆ [0, 1]^n`. -/
@[expose] noncomputable def sublinearInnerCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) ((n : ℝ) ^ (-(n : ℝ)⁻¹))

/-- Defining equation for `sublinearInnerCube`. -/
theorem sublinearInnerCube_def (n : ℕ) :
    sublinearInnerCube n =
      Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) ((n : ℝ) ^ (-(n : ℝ)⁻¹)) := rfl

/-- `sublinearInnerCube n` is measurable. -/
@[measurability]
theorem measurableSet_sublinearInnerCube (n : ℕ) : MeasurableSet (sublinearInnerCube n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma rpow_neg_inv_le_one {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ (-(n : ℝ)⁻¹) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn)
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))

private lemma rpow_neg_inv_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) ^ (-(n : ℝ)⁻¹) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

/-- Coordinatewise `|x_i| ≤ n^(-1/n)` characterization of `sublinearInnerCube n` inside
`[0, 1]^n` for `n ≥ 1`. -/
theorem sublinearInnerCube_eq_setOf_abs {n : ℕ} (hn : 1 ≤ n) :
    sublinearInnerCube n =
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, |x i| ≤ (n : ℝ) ^ (-(n : ℝ)⁻¹)} := by
  have hle1 : (n : ℝ) ^ (-(n : ℝ)⁻¹) ≤ 1 := rpow_neg_inv_le_one hn
  ext x
  simp only [sublinearInnerCube_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
    Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.trans hle1⟩, fun i ↦ ?_⟩, fun h i ↦ ?_⟩
  · rw [abs_of_nonneg (h i).1]; exact (h i).2
  · exact ⟨(h.1 i).1, (abs_of_nonneg (h.1 i).1) ▸ h.2 i⟩

/-- `‖x‖_∞ ≤ n^(-1/n)` characterization of `sublinearInnerCube n` inside `[0, 1]^n` for
`n ≥ 1`. -/
theorem sublinearInnerCube_eq_setOf_norm {n : ℕ} (hn : 1 ≤ n) :
    sublinearInnerCube n =
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(n : ℝ)⁻¹)} := by
  rw [sublinearInnerCube_eq_setOf_abs hn]
  ext x
  simp only [Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg (rpow_neg_inv_pos hn).le,
    Real.norm_eq_abs]

private lemma sublinearP_pi_Icc {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    sublinearP n (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) a) =
      ENNReal.ofReal (a ^ n) := by
  have hpi : sublinearP n (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) a) =
      ∏ _ : Fin n, (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) a) := by
    rw [sublinearP_def, Measure.pi_pi]
  have hinter : Set.Icc (0 : ℝ) a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) a := by
    ext y; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, h.2.trans ha1⟩⟩
  rw [hpi]
  simp only [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow ha0]

/-- `sublinearP n`-measure of `sublinearInnerCube n` equals `ENNReal.ofReal (n⁻¹)` for `n ≥ 1`. -/
theorem sublinearP_sublinearInnerCube {n : ℕ} (hn : 1 ≤ n) :
    sublinearP n (sublinearInnerCube n) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
  have h0 : 0 ≤ (n : ℝ) ^ (-(n : ℝ)⁻¹) := (rpow_neg_inv_pos hn).le
  have h1 : (n : ℝ) ^ (-(n : ℝ)⁻¹) ≤ 1 := rpow_neg_inv_le_one hn
  have hpow : ((n : ℝ) ^ (-(n : ℝ)⁻¹)) ^ n = (n : ℝ)⁻¹ := by
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), neg_mul,
      inv_mul_cancel₀ hn_ne, Real.rpow_neg_one]
  rw [sublinearInnerCube_def, sublinearP_pi_Icc h0 h1, hpow]

/-- Real-valued `sublinearP n`-probability of `sublinearInnerCube n` equals `n⁻¹` for `n ≥ 1`. -/
theorem sublinearP_real_sublinearInnerCube {n : ℕ} (hn : 1 ≤ n) :
    (sublinearP n).real (sublinearInnerCube n) = (n : ℝ)⁻¹ := by
  rw [measureReal_def, sublinearP_sublinearInnerCube hn,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n))]

/-- Real-valued `sublinearP n`-probability of `(sublinearInnerCube n)ᶜ` equals `1 - n⁻¹` for
`n ≥ 1`. -/
theorem sublinearP_real_compl_sublinearInnerCube {n : ℕ} (hn : 1 ≤ n) :
    (sublinearP n).real (sublinearInnerCube n)ᶜ = 1 - (n : ℝ)⁻¹ := by
  have := isProbabilityMeasure_sublinearP n
  have hsum := measureReal_add_measureReal_compl (μ := sublinearP n)
    (measurableSet_sublinearInnerCube n)
  rw [probReal_univ, sublinearP_real_sublinearInnerCube hn] at hsum
  linarith

/-- Density `q_n` with respect to `sublinearP n`: `n - √n` on `sublinearInnerCube n` and
`√n / (n - 1)` on its complement. -/
@[expose] noncomputable def sublinearQDensity (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (sublinearInnerCube n).indicator (fun _ ↦ (n : ℝ) - Real.sqrt n) x +
    (sublinearInnerCube n)ᶜ.indicator (fun _ ↦ Real.sqrt n / ((n : ℝ) - 1)) x

/-- Defining equation for `sublinearQDensity`. -/
theorem sublinearQDensity_def (n : ℕ) (x : Fin n → ℝ) :
    sublinearQDensity n x =
      (sublinearInnerCube n).indicator (fun _ ↦ (n : ℝ) - Real.sqrt n) x +
        (sublinearInnerCube n)ᶜ.indicator (fun _ ↦ Real.sqrt n / ((n : ℝ) - 1)) x := rfl

/-- Value of `sublinearQDensity` on `sublinearInnerCube n`. -/
@[simp]
theorem sublinearQDensity_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ sublinearInnerCube n) :
    sublinearQDensity n x = (n : ℝ) - Real.sqrt n := by
  rw [sublinearQDensity_def, Set.indicator_of_mem hx,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]

/-- Value of `sublinearQDensity` outside `sublinearInnerCube n`. -/
@[simp]
theorem sublinearQDensity_of_notMem {n : ℕ} {x : Fin n → ℝ} (hx : x ∉ sublinearInnerCube n) :
    sublinearQDensity n x = Real.sqrt n / ((n : ℝ) - 1) := by
  rw [sublinearQDensity_def, Set.indicator_of_notMem hx,
    Set.indicator_of_mem (Set.mem_compl hx), zero_add]

/-- `sublinearQDensity n` is measurable. -/
@[fun_prop]
theorem measurable_sublinearQDensity (n : ℕ) : Measurable (sublinearQDensity n) :=
  (measurable_const.indicator (measurableSet_sublinearInnerCube n)).add
    (measurable_const.indicator (measurableSet_sublinearInnerCube n).compl)

private lemma sqrt_lt_sub_one {n : ℕ} (hn : 3 ≤ n) : Real.sqrt n < (n : ℝ) - 1 := by
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hsq : (n : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
  exact (Real.sqrt_lt' (by linarith)).mpr hsq

private lemma sub_sqrt_gt_one {n : ℕ} (hn : 3 ≤ n) : 1 < (n : ℝ) - Real.sqrt n := by
  linarith [sqrt_lt_sub_one hn]

/-- `sublinearQDensity n x` is strictly positive everywhere for `n ≥ 3`. -/
theorem sublinearQDensity_pos {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    0 < sublinearQDensity n x := by
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  by_cases hx : x ∈ sublinearInnerCube n
  · rw [sublinearQDensity_of_mem hx]
    linarith [sub_sqrt_gt_one hn]
  · rw [sublinearQDensity_of_notMem hx]
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)

/-- `sublinearQDensity n x ≤ n` everywhere for `n ≥ 3`. -/
theorem sublinearQDensity_le {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    sublinearQDensity n x ≤ n := by
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  by_cases hx : x ∈ sublinearInnerCube n
  · rw [sublinearQDensity_of_mem hx]
    linarith [Real.sqrt_nonneg n]
  · rw [sublinearQDensity_of_notMem hx]
    have hle1 : Real.sqrt n / ((n : ℝ) - 1) ≤ Real.sqrt n :=
      div_le_self (Real.sqrt_nonneg n) (by linarith)
    exact hle1.trans (by linarith [sub_sqrt_gt_one hn])

/-- Alternative hypothesis measure `q_n` on `[0, 1]^n` (`Fin n → ℝ`). -/
@[expose] noncomputable def sublinearQ (n : ℕ) : Measure (Fin n → ℝ) :=
  (sublinearP n).withDensity fun x ↦ ENNReal.ofReal (sublinearQDensity n x)

/-- Defining equation for `sublinearQ`. -/
theorem sublinearQ_def (n : ℕ) :
    sublinearQ n =
      (sublinearP n).withDensity fun x ↦ ENNReal.ofReal (sublinearQDensity n x) := rfl

/-- `sublinearQ n` equals Lebesgue volume restricted to `[0, 1]^n` weighted by
`sublinearQDensity n`. -/
theorem sublinearQ_eq_volume_restrict_withDensity (n : ℕ) :
    sublinearQ n =
      (volume.restrict (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (sublinearQDensity n x) := by
  rw [sublinearQ_def, sublinearP_eq_volume_restrict]

/-- `sublinearQ n`-measure of `sublinearInnerCube n` equals `(n - √n) / n` for `n ≥ 3`. -/
theorem sublinearQ_sublinearInnerCube {n : ℕ} (hn : 3 ≤ n) :
    sublinearQ n (sublinearInnerCube n) =
      ENNReal.ofReal (((n : ℝ) - Real.sqrt n) * (n : ℝ)⁻¹) := by
  have hn1 : 1 ≤ n := by omega
  have hmeas := measurableSet_sublinearInnerCube n
  have h0 : 0 ≤ (n : ℝ) - Real.sqrt n := (zero_lt_one.trans (sub_sqrt_gt_one hn)).le
  rw [sublinearQ_def, withDensity_apply _ hmeas,
    setLIntegral_congr_fun hmeas (fun x hx ↦ by rw [sublinearQDensity_of_mem hx]),
    setLIntegral_const, sublinearP_sublinearInnerCube hn1, ← ENNReal.ofReal_mul h0]

/-- `sublinearQ n` is a probability measure for every `n ≥ 3`. -/
theorem isProbabilityMeasure_sublinearQ {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (sublinearQ n) := by
  have := isProbabilityMeasure_sublinearP n
  have hn1 : 1 ≤ n := by omega
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hmeas := measurableSet_sublinearInnerCube n
  have hsplit : (fun x ↦ ENNReal.ofReal (sublinearQDensity n x)) =
      fun x ↦ (sublinearInnerCube n).indicator
          (fun _ ↦ ENNReal.ofReal ((n : ℝ) - Real.sqrt n)) x +
        (sublinearInnerCube n)ᶜ.indicator
          (fun _ ↦ ENNReal.ofReal (Real.sqrt n / ((n : ℝ) - 1))) x := by
    ext x
    by_cases hx : x ∈ sublinearInnerCube n
    · simp [hx]
    · simp [hx]
  have hpc' : sublinearP n (sublinearInnerCube n)ᶜ = ENNReal.ofReal (1 - (n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (sublinearP n) _),
      ← measureReal_def, sublinearP_real_compl_sublinearInnerCube hn1]
  have h1 : 0 ≤ (n : ℝ) - Real.sqrt n := (zero_lt_one.trans (sub_sqrt_gt_one hn)).le
  have h2 : 0 ≤ Real.sqrt n / ((n : ℝ) - 1) :=
    div_nonneg (Real.sqrt_nonneg n) (by linarith)
  have hsum_one :
      ((n : ℝ) - Real.sqrt n) * (n : ℝ)⁻¹ +
        (Real.sqrt n / ((n : ℝ) - 1)) * (1 - (n : ℝ)⁻¹) = 1 := by
    field_simp [hn_ne, hn1_ne]; ring
  refine ⟨?_⟩
  rw [sublinearQ_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hsplit,
    lintegral_add_left (measurable_const.indicator hmeas), lintegral_indicator hmeas,
    lintegral_indicator hmeas.compl, setLIntegral_const, setLIntegral_const,
    sublinearP_sublinearInnerCube hn1, hpc', ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_add (mul_nonneg h1 (inv_nonneg.mpr (Nat.cast_nonneg n)))
      (mul_nonneg h2 (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))),
    hsum_one, ENNReal.ofReal_one]

/-- `sublinearP n ≠ sublinearQ n` for every `n ≥ 3`. -/
theorem sublinearP_ne_sublinearQ {n : ℕ} (hn : 3 ≤ n) : sublinearP n ≠ sublinearQ n := by
  intro heq
  have h1 : sublinearP n (sublinearInnerCube n) = sublinearQ n (sublinearInnerCube n) :=
    congrArg (fun μ ↦ μ (sublinearInnerCube n)) heq
  rw [sublinearP_sublinearInnerCube (by omega), sublinearQ_sublinearInnerCube hn] at h1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h_eq := (ENNReal.ofReal_eq_ofReal_iff (inv_nonneg.mpr hn_pos.le)
    (mul_nonneg (zero_lt_one.trans (sub_sqrt_gt_one hn)).le
      (inv_nonneg.mpr hn_pos.le))).mp h1
  have h_gt : (n : ℝ)⁻¹ < ((n : ℝ) - Real.sqrt n) * (n : ℝ)⁻¹ :=
    (lt_mul_iff_one_lt_left (inv_pos.mpr hn_pos)).mpr (sub_sqrt_gt_one hn)
  linarith

end SublinearSetup

section SublinearKL

private lemma sublinearQ_eq_withDensity_one (n : ℕ) :
    (sublinearP n).withDensity (fun _ ↦ ENNReal.ofReal 1) = sublinearP n := by
  simp only [ENNReal.ofReal_one]
  exact withDensity_one

/-- `klDiv (sublinearP n) (sublinearQ n)` is finite for all `n ≥ 3`. -/
theorem klDiv_sublinearP_sublinearQ_ne_top {n : ℕ} (hn : 3 ≤ n) :
    klDiv (sublinearP n) (sublinearQ n) ≠ ∞ := by
  have := isProbabilityMeasure_sublinearP n
  have := isProbabilityMeasure_sublinearQ hn
  rw [klDiv_ne_top_iff]
  have hpq : sublinearP n ≪ sublinearQ n :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp (measurable_sublinearQDensity n)).aemeasurable
      (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (sublinearQDensity_pos hn x)).ne')
  refine ⟨hpq, ?_⟩
  have hrn : (sublinearP n).rnDeriv (sublinearQ n) =ᵐ[sublinearP n]
      fun x ↦ ENNReal.ofReal (1 / sublinearQDensity n x) := by
    simpa only [sublinearQ_eq_withDensity_one, sublinearQ_def] using
      rnDeriv_withDensity_ofReal_div (μ := sublinearP n) aemeasurable_const
        (measurable_sublinearQDensity n).aemeasurable (.of_forall fun _ ↦ zero_le_one)
        (.of_forall (sublinearQDensity_pos hn))
  have hae : (fun x ↦ Real.log ((sublinearP n).rnDeriv (sublinearQ n) x).toReal) =ᵐ[sublinearP n]
      fun x ↦ (sublinearInnerCube n).indicator
          (fun _ ↦ Real.log (1 / ((n : ℝ) - Real.sqrt n))) x +
        (sublinearInnerCube n)ᶜ.indicator
          (fun _ ↦ Real.log (((n : ℝ) - 1) / Real.sqrt n)) x := by
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (div_nonneg zero_le_one (sublinearQDensity_pos hn x).le)]
    by_cases hxc : x ∈ sublinearInnerCube n
    · simp [hxc]
    · simp [hxc]
  refine (((integrable_const _).indicator (measurableSet_sublinearInnerCube n)).add
    ((integrable_const _).indicator (measurableSet_sublinearInnerCube n).compl)).congr hae.symm

/-- `klDivBase b (sublinearP n) (sublinearQ n) > 0` for all `b > 1` and `n ≥ 3`. -/
theorem klDivBase_sublinearP_sublinearQ_pos {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 3 ≤ n) :
    0 < klDivBase b (sublinearP n) (sublinearQ n) := by
  have := isProbabilityMeasure_sublinearP n
  have := isProbabilityMeasure_sublinearQ hn
  have hne : klDiv (sublinearP n) (sublinearQ n) ≠ 0 :=
    mt klDiv_eq_zero_iff.mp (sublinearP_ne_sublinearQ hn)
  have hpos : 0 < (klDiv (sublinearP n) (sublinearQ n)).toReal :=
    ENNReal.toReal_pos hne (klDiv_sublinearP_sublinearQ_ne_top hn)
  rw [klDivBase_def]
  exact div_pos hpos (Real.log_pos hb)

/-- Exact formula for `klDivBase b (sublinearP n) (sublinearQ n)` for all `n ≥ 3`. -/
theorem klDivBase_sublinearP_sublinearQ_eq {b : ℝ} {n : ℕ} (hn : 3 ≤ n) :
    klDivBase b (sublinearP n) (sublinearQ n) =
      Real.logb b (((n : ℝ) - 1) / Real.sqrt n) +
        (n : ℝ)⁻¹ * Real.logb b (Real.sqrt n / (((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n))) := by
  have := isProbabilityMeasure_sublinearP n
  have := isProbabilityMeasure_sublinearQ hn
  have hn1 : 1 ≤ n := by omega
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h_sub_sqrt : 0 < (n : ℝ) - Real.sqrt n := zero_lt_one.trans (sub_sqrt_gt_one hn)
  have h_sqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have h_sub_one : 0 < (n : ℝ) - 1 := by linarith
  have hbridge : klDivBase b (sublinearP n) (sublinearQ n) =
      ∫ x, (1 : ℝ) * Real.logb b (1 / sublinearQDensity n x) ∂sublinearP n := by
    have hp_eq : (sublinearP n).withDensity (fun _ ↦ ENNReal.ofReal 1) = sublinearP n :=
      sublinearQ_eq_withDensity_one n
    have hq_eq : (sublinearP n).withDensity (fun x ↦ ENNReal.ofReal (sublinearQDensity n x)) =
        sublinearQ n := rfl
    have : IsFiniteMeasure ((sublinearP n).withDensity fun _ ↦ ENNReal.ofReal 1) := by
      rw [hp_eq]; infer_instance
    have : IsFiniteMeasure
        ((sublinearP n).withDensity fun x ↦ ENNReal.ofReal (sublinearQDensity n x)) :=
      show IsFiniteMeasure (sublinearQ n) from inferInstance
    have heq_univ :
        ((sublinearP n).withDensity (fun _ ↦ ENNReal.ofReal 1)) Set.univ =
          ((sublinearP n).withDensity (fun x ↦ ENNReal.ofReal (sublinearQDensity n x)))
            Set.univ := by
      rw [hp_eq, hq_eq, measure_univ, measure_univ]
    simpa only [hp_eq, hq_eq] using klDivBase_withDensity_ofReal (μ := sublinearP n) (b := b)
      aemeasurable_const (measurable_sublinearQDensity n).aemeasurable
      (.of_forall fun _ ↦ zero_lt_one) (.of_forall (sublinearQDensity_pos hn)) heq_univ
  have hsplit : (fun x ↦ (1 : ℝ) * Real.logb b (1 / sublinearQDensity n x)) =
      fun x ↦ (sublinearInnerCube n).indicator
          (fun _ ↦ Real.logb b (1 / ((n : ℝ) - Real.sqrt n))) x +
        (sublinearInnerCube n)ᶜ.indicator
          (fun _ ↦ Real.logb b (((n : ℝ) - 1) / Real.sqrt n)) x := by
    ext x
    by_cases hx : x ∈ sublinearInnerCube n
    · simp [hx]
    · simp [hx]
  have hmeas := measurableSet_sublinearInnerCube n
  rw [hbridge, hsplit,
    integral_add ((integrable_const _).indicator hmeas)
      ((integrable_const _).indicator hmeas.compl),
    integral_indicator hmeas, integral_indicator hmeas.compl, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, sublinearP_real_sublinearInnerCube hn1,
    sublinearP_real_compl_sublinearInnerCube hn1]
  have hdiv : Real.logb b (1 / ((n : ℝ) - Real.sqrt n)) -
      Real.logb b (((n : ℝ) - 1) / Real.sqrt n) =
      Real.logb b (Real.sqrt n / (((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n))) := by
    rw [← Real.logb_div (by positivity) (by positivity)]
    congr 1
    field_simp [h_sub_sqrt.ne', h_sqrt.ne', h_sub_one.ne']
  calc
    (n : ℝ)⁻¹ * Real.logb b (1 / ((n : ℝ) - Real.sqrt n)) +
        (1 - (n : ℝ)⁻¹) * Real.logb b (((n : ℝ) - 1) / Real.sqrt n) =
        Real.logb b (((n : ℝ) - 1) / Real.sqrt n) +
          (n : ℝ)⁻¹ * (Real.logb b (1 / ((n : ℝ) - Real.sqrt n)) -
            Real.logb b (((n : ℝ) - 1) / Real.sqrt n)) := by ring
    _ = Real.logb b (((n : ℝ) - 1) / Real.sqrt n) +
          (n : ℝ)⁻¹ * Real.logb b (Real.sqrt n / (((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n))) := by
      rw [hdiv]

/-- Natural-logarithm (`b = exp 1`) specialization of `klDivBase_sublinearP_sublinearQ_eq`. -/
theorem klDivBase_exp_one_sublinearP_sublinearQ_eq {n : ℕ} (hn : 3 ≤ n) :
    (klDiv (sublinearP n) (sublinearQ n)).toReal =
      Real.log (((n : ℝ) - 1) / Real.sqrt n) +
        (n : ℝ)⁻¹ * Real.log (Real.sqrt n / (((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n))) := by
  simpa [klDivBase_exp_one, Real.logb] using
    (klDivBase_sublinearP_sublinearQ_eq (b := Real.exp 1) hn)

private lemma tendsto_log_div_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h2sqrt : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt n) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hmul := (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsqrt_atTop)
    rw [mul_zero] at hmul
    exact hmul.congr fun _ ↦ (div_eq_mul_inv _ _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hlog_sqrt : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt n) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hn_pos.le]
    have hle : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
      rw [hlog_sqrt]
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    calc
      Real.log (n : ℝ) / (n : ℝ) ≤ (2 * Real.sqrt n) / (n : ℝ) :=
        div_le_div_of_nonneg_right hle hn_pos.le
      _ = 2 / Real.sqrt n := by
        rw [div_eq_div_iff hn_pos.ne' hsqrt_pos.ne']
        nlinarith [Real.mul_self_sqrt hn_pos.le]

private lemma tendsto_sublinear_remainder {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.logb b (Real.sqrt n / (((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n))))
      atTop (𝓝 0) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlogb_div : Tendsto (fun n : ℕ ↦ 2 * (Real.logb b (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 / Real.log b) * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_log_div_natCast_atTop.const_mul (2 / Real.log b)
    exact h1.congr fun n ↦ by simp only [Real.logb]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hlogb_div.neg) hlogb_div ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have h_sqrt : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr (by linarith)
    have h_sub_one : (n : ℝ) - 1 ≤ n := by linarith
    have h_sub_sqrt : (n : ℝ) - Real.sqrt n ≤ n := by linarith [Real.sqrt_nonneg n]
    have h_prod_pos : 0 < ((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n) :=
      mul_pos (by linarith) (zero_lt_one.trans (sub_sqrt_gt_one hn))
    have h_prod_le : ((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n) ≤ (n : ℝ) ^ 2 := by
      nlinarith
    have hfrac_ge : (n : ℝ) ^ (-2 : ℝ) ≤
        Real.sqrt n / (((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n)) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, inv_eq_one_div]
      exact div_le_div₀ (zero_le_one.trans h_sqrt) h_sqrt h_prod_pos h_prod_le
    have hlog := Real.logb_le_logb_of_le hb (Real.rpow_pos_of_pos hn_pos _) hfrac_ge
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog
    have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    linarith [show (n : ℝ)⁻¹ * (-2 * Real.logb b (n : ℝ)) = -(2 * (Real.logb b (n : ℝ) / n)) by
      ring]
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have h_sqrt_le : Real.sqrt n ≤ n := by linarith [sub_sqrt_gt_one hn]
    have h_prod_ge : 1 ≤ ((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n) := by
      have h1 : 1 ≤ (n : ℝ) - 1 := by linarith
      have h2 : 1 ≤ (n : ℝ) - Real.sqrt n := (sub_sqrt_gt_one hn).le
      nlinarith
    have hfrac_le : Real.sqrt n / (((n : ℝ) - 1) * ((n : ℝ) - Real.sqrt n)) ≤ n :=
      div_le_of_le_mul₀ (by positivity) hn_pos.le (by nlinarith)
    have hlog := Real.logb_le_logb_of_le hb
      (div_pos (Real.sqrt_pos.mpr hn_pos) (by linarith)) hfrac_le
    have hlog_nn : 0 ≤ Real.logb b (n : ℝ) := Real.logb_nonneg hb (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    refine hmul.trans ?_
    rw [← div_eq_inv_mul]
    linarith [div_nonneg hlog_nn hn_pos.le]

/-- `klDivBase b (sublinearP n) (sublinearQ n) - log_b √n → 0` for any `b > 1`. -/
theorem tendsto_klDivBase_sublinear_sub_logb_sqrt {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n ↦ klDivBase b (sublinearP n) (sublinearQ n) - Real.logb b (Real.sqrt n))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.logb b (1 - (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    rw [Real.log_one] at hlog
    simpa [Real.logb] using hlog.div_const (Real.log b)
  have hsum := h1.add (tendsto_sublinear_remainder hb)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1n_pos : 0 < 1 - (n : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hfrac : ((n : ℝ) - 1) / Real.sqrt n = Real.sqrt n * (1 - (n : ℝ)⁻¹) := by
    field_simp [hsqrt_pos.ne', hn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le, mul_comm]
  rw [klDivBase_sublinearP_sublinearQ_eq hn, hfrac,
    Real.logb_mul hsqrt_pos.ne' h1n_pos.ne']
  ring

/-- Sublinear asymptotic `D_b(p_n ‖ q_n) / log_b √n → 1` for any `b > 1`. -/
theorem tendsto_klDivBase_sublinear_div_logb_sqrt {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n ↦ klDivBase b (sublinearP n) (sublinearQ n) / Real.logb b (Real.sqrt n))
      atTop (𝓝 1) := by
  have hsqrt_log : Tendsto (fun n : ℕ ↦ Real.logb b (Real.sqrt n)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / Real.log b) atTop atTop :=
      Real.tendsto_log_atTop.atTop_div_const (Real.log_pos hb)
    exact (h1.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun _ ↦ rfl
  have hdiv : Tendsto (fun n : ℕ ↦
      (klDivBase b (sublinearP n) (sublinearQ n) - Real.logb b (Real.sqrt n)) /
        Real.logb b (Real.sqrt n)) atTop (𝓝 0) :=
    (tendsto_klDivBase_sublinear_sub_logb_sqrt hb).div_atTop hsqrt_log
  have hadd := hdiv.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [(tendsto_atTop.mp hsqrt_log) 1] with n hn
  have hne : Real.logb b (Real.sqrt n) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  field_simp [hne]; ring

/-- `D_b(p_n ‖ q_n) → ∞` for any `b > 1`. -/
theorem tendsto_klDivBase_sublinear_atTop {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n ↦ klDivBase b (sublinearP n) (sublinearQ n)) atTop atTop := by
  have hsqrt_log : Tendsto (fun n : ℕ ↦ Real.logb b (Real.sqrt n)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / Real.log b) atTop atTop :=
      Real.tendsto_log_atTop.atTop_div_const (Real.log_pos hb)
    exact (h1.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun _ ↦ rfl
  have hsum := (tendsto_klDivBase_sublinear_sub_logb_sqrt hb).add_atTop hsqrt_log
  exact hsum.congr fun n ↦ by ring

end SublinearKL

section SublinearGCSL

/-- **Constant-`δ` goodness** (Appendix C, `ISIT_arxiv.tex` L1835–1840): for any `b > 1`, any
constant `δ₀ > 0`, and any constant `ε₀ > 0`, `fun _ ↦ δ₀` is `ε₀`-good for
`(sublinearP, sublinearQ)`. -/
theorem isKLGood_sublinear_const {b δ₀ ε₀ : ℝ} (hb : 1 < b) (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) :
    isKLGood b sublinearP sublinearQ (fun _ ↦ δ₀) (fun _ ↦ ε₀) := by
  rw [isKLGood_iff]
  have hrem := (Metric.tendsto_atTop.mp (tendsto_sublinear_remainder hb)) δ₀ hδ₀
  have hinv : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ ≤ ε₀ := by
    filter_upwards [(tendsto_order.mp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).2
      ε₀ hε₀] with n hn
    exact hn.le
  filter_upwards [eventually_ge_atTop 3, eventually_atTop.mpr hrem, hinv] with n hn hn_rem hn_inv
  have := isProbabilityMeasure_sublinearP n
  have := isProbabilityMeasure_sublinearQ hn
  have hn1 : 1 ≤ n := by omega
  have hmem_ae : ∀ᵐ x ∂sublinearP n,
      (x ∈ klTypicalSet b (sublinearP n) (sublinearQ n) δ₀ ↔
        klDivBase b (sublinearP n) (sublinearQ n) - δ₀ ≤ Real.logb b (1 / sublinearQDensity n x) ∧
          Real.logb b (1 / sublinearQDensity n x) ≤
            klDivBase b (sublinearP n) (sublinearQ n) + δ₀) := by
    have hp_eq : (sublinearP n).withDensity (fun _ ↦ ENNReal.ofReal 1) = sublinearP n :=
      sublinearQ_eq_withDensity_one n
    have hq_eq : (sublinearP n).withDensity (fun x ↦ ENNReal.ofReal (sublinearQDensity n x)) =
        sublinearQ n := rfl
    simpa only [hp_eq, hq_eq] using eventually_mem_klTypicalSet_withDensity_iff
      (μ := sublinearP n) (b := b) (δ := δ₀) aemeasurable_const
      (measurable_sublinearQDensity n).aemeasurable (.of_forall fun _ ↦ zero_lt_one)
      (.of_forall (sublinearQDensity_pos hn))
  have hsub_ae : ∀ᵐ x ∂sublinearP n,
      x ∈ (sublinearInnerCube n)ᶜ → x ∈ klTypicalSet b (sublinearP n) (sublinearQ n) δ₀ := by
    filter_upwards [hmem_ae] with x hx hxc
    rw [hx]
    have hdens : Real.logb b (1 / sublinearQDensity n x) =
        Real.logb b (((n : ℝ) - 1) / Real.sqrt n) := by
      rw [sublinearQDensity_of_notMem hxc, one_div_div]
    rw [hdens, klDivBase_sublinearP_sublinearQ_eq hn]
    rw [Real.dist_eq, sub_zero, abs_lt] at hn_rem
    exact ⟨by linarith, by linarith⟩
  have hmono : (sublinearP n).real (sublinearInnerCube n)ᶜ ≤
      (sublinearP n).real (klTypicalSet b (sublinearP n) (sublinearQ n) δ₀) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  rw [sublinearP_real_compl_sublinearInnerCube hn1] at hmono
  linarith

/-- Sharp Generalized Chernoff–Stein asymptotic for the sublinear example for all `τ ∈ (0, 1)`:
`(-log_b β_τ^[n] - D_b(p_n ‖ q_n)) / D_b(p_n ‖ q_n) → 0`. -/
theorem tendsto_neg_logb_optTypeTwoError_sublinear {b τ : ℝ} (hb : 1 < b)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun n ↦
      (-Real.logb b (optTypeTwoError (sublinearP n) (sublinearQ n) τ) -
        klDivBase b (sublinearP n) (sublinearQ n)) /
        klDivBase b (sublinearP n) (sublinearQ n)) atTop (𝓝 0) := by
  refine generalized_chernoff_stein_of_Ioo_eventually hb hτ0 hτ1
    (.of_forall isProbabilityMeasure_sublinearP)
    ((eventually_ge_atTop 3).mono fun _ hn ↦ isProbabilityMeasure_sublinearQ hn)
    ((eventually_ge_atTop 3).mono fun _ hn ↦ klDiv_sublinearP_sublinearQ_ne_top hn)
    (tendsto_klDivBase_sublinear_atTop hb) fun ξ hξ ε₀ hε₀ ↦ ?_
  refine ⟨fun _ ↦ 1, isKLGood_sublinear_const hb one_pos hε₀, ?_⟩
  filter_upwards [(tendsto_atTop.mp (tendsto_klDivBase_sublinear_atTop hb)) (2 / ξ)] with n hn
  have := mul_le_mul_of_nonneg_left hn hξ.le
  have h_eq : ξ * (2 / ξ) = 2 := by field_simp [hξ.ne']
  linarith

/-- Little-o formulation `-log_b β_τ^[n] - D_b(p_n ‖ q_n) = o(D_b(p_n ‖ q_n))` for
`τ ∈ (0, 1)`. -/
theorem tendsto_neg_logb_optTypeTwoError_sublinear_isLittleO {b τ : ℝ} (hb : 1 < b)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (fun n ↦ -Real.logb b (optTypeTwoError (sublinearP n) (sublinearQ n) τ) -
      klDivBase b (sublinearP n) (sublinearQ n)) =o[atTop]
      fun n ↦ klDivBase b (sublinearP n) (sublinearQ n) := by
  have htend := tendsto_neg_logb_optTypeTwoError_sublinear hb hτ0 hτ1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp htend c hc),
    (tendsto_atTop.mp (tendsto_klDivBase_sublinear_atTop hb)) 1] with n hn hD1
  have hD_pos : 0 < klDivBase b (sublinearP n) (sublinearQ n) := lt_of_lt_of_le zero_lt_one hD1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hD_pos, div_lt_iff₀ hD_pos] at hn
  simpa [Real.norm_eq_abs, abs_of_pos hD_pos] using hn.le

/-- Ratio formulation `-log_b β_τ^[n] / D_b(p_n ‖ q_n) → 1` for `τ ∈ (0, 1)`. -/
theorem tendsto_neg_logb_optTypeTwoError_sublinear_div {b τ : ℝ} (hb : 1 < b)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (fun n ↦
      -Real.logb b (optTypeTwoError (sublinearP n) (sublinearQ n) τ) /
        klDivBase b (sublinearP n) (sublinearQ n)) atTop (𝓝 1) := by
  have htend := (tendsto_neg_logb_optTypeTwoError_sublinear hb hτ0 hτ1).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at htend
  refine htend.congr' <| ((tendsto_atTop.mp (tendsto_klDivBase_sublinear_atTop hb)) 1).mono
    fun n hn ↦ ?_
  have hD_ne : klDivBase b (sublinearP n) (sublinearQ n) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one hn).ne'
  field_simp [hD_ne]; ring

/-- Counterexample at `τ ≥ 1`: for every `n ≥ 3` and every `τ ≥ 1`, the strict optimal Type-II
error probability `optTypeTwoError (sublinearP n) (sublinearQ n) τ` vanishes identically. -/
theorem optTypeTwoError_sublinear_eq_zero_of_one_le {n : ℕ} {τ : ℝ} (hn : 3 ≤ n) (hτ : 1 ≤ τ) :
    optTypeTwoError (sublinearP n) (sublinearQ n) τ = 0 := by
  have := isProbabilityMeasure_sublinearP n
  have := isProbabilityMeasure_sublinearQ hn
  rcases hτ.eq_or_lt with rfl | hτ_gt
  · refine le_antisymm ?_ (optTypeTwoError_nonneg _ _ _)
    let B : ℕ → Set (Fin n → ℝ) := fun k ↦
      Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) ((k + 2 : ℝ)⁻¹)
    have hB_le : ∀ k ≥ n, optTypeTwoError (sublinearP n) (sublinearQ n) 1 ≤
        ((n : ℝ) - Real.sqrt n) * ((k + 2 : ℝ)⁻¹) ^ n := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hk_le_inv : (k + 2 : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n ≤ k + 2))
      have hinv_le_rpow : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(n : ℝ)⁻¹) := by
        have h1 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(n : ℝ)⁻¹) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
            (neg_le_neg (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega))))
        rwa [Real.rpow_neg_one] at h1
      have hk_le_rpow : (k + 2 : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(n : ℝ)⁻¹) := hk_le_inv.trans hinv_le_rpow
      have hk_le1 : (k + 2 : ℝ)⁻¹ ≤ 1 := hk_le_rpow.trans (rpow_neg_inv_le_one (by omega))
      have hB_meas : MeasurableSet (B k) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hB_sub : B k ⊆ sublinearInnerCube n :=
        Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right hk_le_rpow
      have hPB : (sublinearP n) (B k) = ENNReal.ofReal (((k + 2 : ℝ)⁻¹) ^ n) :=
        sublinearP_pi_Icc hk_pos.le hk_le1
      have hPB_real : (sublinearP n).real (B k) = ((k + 2 : ℝ)⁻¹) ^ n := by
        rw [measureReal_def, hPB, ENNReal.toReal_ofReal (pow_nonneg hk_pos.le _)]
      have hsum := measureReal_add_measureReal_compl (μ := sublinearP n) hB_meas
      rw [probReal_univ, hPB_real] at hsum
      have hBp : (sublinearP n).real (B k)ᶜ < 1 := by
        have hpow_pos : 0 < ((k + 2 : ℝ)⁻¹) ^ n := pow_pos hk_pos n
        linarith
      have hQB : (sublinearQ n) (B k) =
          ENNReal.ofReal (((n : ℝ) - Real.sqrt n) * ((k + 2 : ℝ)⁻¹) ^ n) := by
        have h0 : 0 ≤ (n : ℝ) - Real.sqrt n := (zero_lt_one.trans (sub_sqrt_gt_one hn)).le
        rw [sublinearQ_def, withDensity_apply _ hB_meas,
          setLIntegral_congr_fun hB_meas
            (fun x hx ↦ by rw [sublinearQDensity_of_mem (hB_sub hx)]),
          setLIntegral_const, hPB, ← ENNReal.ofReal_mul h0]
      have hQB_real : (sublinearQ n).real (B k) =
          ((n : ℝ) - Real.sqrt n) * ((k + 2 : ℝ)⁻¹) ^ n := by
        have h0 : 0 ≤ (n : ℝ) - Real.sqrt n := (zero_lt_one.trans (sub_sqrt_gt_one hn)).le
        rw [measureReal_def, hQB, ENNReal.toReal_ofReal (mul_nonneg h0 (pow_nonneg hk_pos.le _))]
      exact hQB_real ▸ optTypeTwoError_le_of_lt hB_meas hBp
    have htend : Tendsto (fun k : ℕ ↦ ((n : ℝ) - Real.sqrt n) * ((k + 2 : ℝ)⁻¹) ^ n)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hpow : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹) ^ n) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : n ≠ 0)] using hinv.pow n
      simpa only [mul_zero] using hpow.const_mul ((n : ℝ) - Real.sqrt n)
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨n, fun k hk ↦ hB_le k hk⟩)
  · refine le_antisymm ?_ (optTypeTwoError_nonneg _ _ _)
    have hBp : (sublinearP n).real (∅ : Set (Fin n → ℝ))ᶜ < τ := by
      simpa [probReal_univ] using hτ_gt
    simpa using optTypeTwoError_le_of_lt (q := sublinearQ n) MeasurableSet.empty hBp

/-- Counterexample at `τ ≥ 1`: for every `b > 1` and `τ ≥ 1`, the normalized log-error ratio
equals `-1` for every `n ≥ 3`, so the Appendix C asymptotic `-log β_τ^[n] = D_n + o(D_n)`
fails. -/
theorem not_sublinear_gcsl_of_one_le_tau {b τ : ℝ} (hb : 1 < b) (hτ : 1 ≤ τ) :
    (∀ n ≥ 3,
      (-Real.logb b (optTypeTwoError (sublinearP n) (sublinearQ n) τ) -
        klDivBase b (sublinearP n) (sublinearQ n)) /
        klDivBase b (sublinearP n) (sublinearQ n) = -1) ∧
    ¬ Tendsto (fun n ↦
      (-Real.logb b (optTypeTwoError (sublinearP n) (sublinearQ n) τ) -
        klDivBase b (sublinearP n) (sublinearQ n)) /
        klDivBase b (sublinearP n) (sublinearQ n)) atTop (𝓝 0) := by
  have hval : ∀ n ≥ 3,
      (-Real.logb b (optTypeTwoError (sublinearP n) (sublinearQ n) τ) -
        klDivBase b (sublinearP n) (sublinearQ n)) /
        klDivBase b (sublinearP n) (sublinearQ n) = -1 := by
    intro n hn
    have hD_ne : klDivBase b (sublinearP n) (sublinearQ n) ≠ 0 :=
      (klDivBase_sublinearP_sublinearQ_pos hb hn).ne'
    rw [optTypeTwoError_sublinear_eq_zero_of_one_le hn hτ, Real.logb_zero, neg_zero, zero_sub,
      neg_div, div_self hD_ne]
  refine ⟨hval, fun htend ↦ ?_⟩
  have hcontr : (-1 : ℝ) = 0 := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds htend
    ((eventually_ge_atTop 3).mono fun n hn ↦ (hval n hn).symm)
  norm_num at hcontr

end SublinearGCSL

end Papers.arxiv_2501_12066
