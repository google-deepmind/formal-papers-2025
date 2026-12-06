module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton Barnes, Alex Dytso, "Functional
   uniqueness and stability of Gaussian priors in optimal L1 estimation", arXiv:2511.16864 (v1),
   https://arxiv.org/abs/2511.16864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16864.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone Inversion Identities, Step Bounds, and Uniform Deviation Estimate

This module formalizes the unit-interval step-function bounds, Fubini/Tonelli area inversion
identities, and monotone uniform deviation bound from Section 3.2 (Eqs. (52)–(53), (58)–(59)) of
Barnes and Dytso, *Functional uniqueness and stability of Gaussian priors in optimal $L^1$
estimation* (`arXiv:2511.16864v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_16864.stepBound`, `Papers.arxiv_2511_16864.integral_stepBound_eq_tsum`,
  `Papers.arxiv_2511_16864.integrable_stepBound_mul_of_setIntegral_Icc_le`,
  `Papers.arxiv_2511_16864.integral_stepBound_mul_le_of_setIntegral_Icc_le`
* `Papers.arxiv_2511_16864.mul_le_and_lt_iff_inv_lt_and_le_div`,
  `Papers.arxiv_2511_16864.le_and_lt_mul_iff_div_lt_and_le_inv`,
  `Papers.arxiv_2511_16864.lintegral_Ioc_union_eq_lintegral_sub_inv`,
  `Papers.arxiv_2511_16864.integral_abs_sub_mul_eq_integral_abs_inv_sub_div`,
  `Papers.arxiv_2511_16864.integral_abs_intervalIntegral_le_integral_abs_inv_sub_div`
* `Papers.arxiv_2511_16864.integrable_abs_sub_mul_of_stepBound`,
  `Papers.arxiv_2511_16864.integral_abs_sub_mul_le_of_stepBound`
* `Papers.arxiv_2511_16864.abs_mul_sub_le_sqrt_two_mul_of_monotone`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2511_16864

/-! ### 1. Unit-Interval Step-Function Bounds (Section 3.2) -/

/-- The unit-interval step function `Δ(x) = b_i` for `x ∈ [i, i + 1)`, defined as `b ⌊x⌋`. -/
noncomputable def stepBound (b : ℤ → ℝ) (x : ℝ) : ℝ := b ⌊x⌋

/-- Function-level unfolding of `stepBound`. -/
theorem stepBound_def (b : ℤ → ℝ) : stepBound b = fun x ↦ b ⌊x⌋ := by rfl

/-- Pointwise evaluation of `stepBound`. -/
@[simp, grind =] theorem stepBound_apply (b : ℤ → ℝ) (x : ℝ) : stepBound b x = b ⌊x⌋ := by rfl

/-- Nonnegativity of `stepBound b` when all step coefficients `b i` are nonnegative. -/
theorem stepBound_nonneg {b : ℤ → ℝ} (hb : ∀ i : ℤ, 0 ≤ b i) (x : ℝ) : 0 ≤ stepBound b x :=
  hb ⌊x⌋

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable fun x ↦ ?_
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {⌊x⌋} = Set.Ico (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico]
  rw [hpre]
  exact measurableSet_Ico

/-- Borel measurability of `stepBound b`. -/
@[fun_prop] theorem measurable_stepBound (b : ℤ → ℝ) : Measurable (stepBound b) :=
  (measurable_from_top.comp measurable_int_floor : Measurable fun x : ℝ ↦ b ⌊x⌋)

/-- Weighted lintegral decomposition over unit integer intervals `[i, i + 1)`. -/
theorem lintegral_stepBound_mul {b : ℤ → ℝ} {w : ℝ → ℝ} (hw_nonneg : ∀ x : ℝ, 0 ≤ w x) :
    (∫⁻ x : ℝ, ENNReal.ofReal (stepBound b x * w x)) =
      ∑' i : ℤ, ENNReal.ofReal (b i) *
        ∫⁻ x in Set.Ico (i : ℝ) ((i : ℝ) + 1), ENNReal.ofReal (w x) := by
  have hiU : (⋃ i : ℤ, Set.Ico (i : ℝ) ((i : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj :
      Pairwise (Function.onFun Disjoint fun i : ℤ ↦ Set.Ico (i : ℝ) ((i : ℝ) + 1)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact hij ((Int.floor_eq_iff.mpr hxi).symm.trans (Int.floor_eq_iff.mpr hxj))
  have h1 : (∫⁻ x : ℝ, ENNReal.ofReal (stepBound b x * w x)) =
      ∫⁻ x in (⋃ i : ℤ, Set.Ico (i : ℝ) ((i : ℝ) + 1)),
        ENNReal.ofReal (stepBound b x * w x) := by
    rw [hiU, Measure.restrict_univ]
  rw [h1, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
  congr 1
  ext i
  have hcongr :
      (∫⁻ x in Set.Ico (i : ℝ) ((i : ℝ) + 1), ENNReal.ofReal (stepBound b x * w x)) =
        ∫⁻ x in Set.Ico (i : ℝ) ((i : ℝ) + 1), ENNReal.ofReal (b i) * ENNReal.ofReal (w x) :=
    setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      rw [stepBound_apply, Int.floor_eq_iff.mpr ⟨hx.1, hx.2⟩, ENNReal.ofReal_mul' (hw_nonneg x)]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Lintegral of `stepBound b` over `ℝ` equals `∑' i : ℤ, ENNReal.ofReal (b i)`. -/
theorem lintegral_stepBound {b : ℤ → ℝ} :
    (∫⁻ x : ℝ, ENNReal.ofReal (stepBound b x)) = ∑' i : ℤ, ENNReal.ofReal (b i) := by
  have h := lintegral_stepBound_mul (b := b) (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
  simp only [mul_one, ENNReal.ofReal_one, setLIntegral_one, Real.volume_Ico,
    add_sub_cancel_left] at h
  exact h

/-- When `b : ℤ → ℝ` is nonnegative and summable, `stepBound b` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_stepBound {b : ℤ → ℝ} (hb_nonneg : ∀ i : ℤ, 0 ≤ b i) (hb_sum : Summable b) :
    Integrable (stepBound b) volume := by
  refine ⟨(measurable_stepBound b).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (∫⁻ x : ℝ, ‖stepBound b x‖ₑ) = ∫⁻ x : ℝ, ENNReal.ofReal (stepBound b x) :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (stepBound_nonneg hb_nonneg x)
  rw [hcongr, lintegral_stepBound, ← ENNReal.ofReal_tsum_of_nonneg hb_nonneg hb_sum]
  exact ENNReal.ofReal_lt_top

/-- When `b : ℤ → ℝ` is nonnegative and summable, `∫ x : ℝ, stepBound b x = ∑' i : ℤ, b i`. -/
theorem integral_stepBound_eq_tsum {b : ℤ → ℝ} (hb_nonneg : ∀ i : ℤ, 0 ≤ b i)
    (hb_sum : Summable b) : (∫ x : ℝ, stepBound b x) = ∑' i : ℤ, b i := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (stepBound_nonneg hb_nonneg))
    (measurable_stepBound b).aestronglyMeasurable, lintegral_stepBound,
    ← ENNReal.ofReal_tsum_of_nonneg hb_nonneg hb_sum,
    ENNReal.toReal_ofReal (tsum_nonneg hb_nonneg)]

private lemma lintegral_stepBound_mul_le_of_setIntegral_Icc_le {b : ℤ → ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hb_nonneg : ∀ i : ℤ, 0 ≤ b i) (hb_sum : Summable b) (hw_nonneg : ∀ x : ℝ, 0 ≤ w x)
    (hw_int : ∀ i : ℤ, IntegrableOn w (Set.Icc (i : ℝ) ((i : ℝ) + 1)) volume)
    (hw_bound : ∀ i : ℤ, (∫ x in Set.Icc (i : ℝ) ((i : ℝ) + 1), w x) ≤ C) :
    (∫⁻ x : ℝ, ENNReal.ofReal (stepBound b x * w x)) ≤
      ENNReal.ofReal (C * ∑' i : ℤ, b i) := by
  have hC : 0 ≤ C :=
    le_trans (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hw_nonneg x) (hw_bound 0)
  rw [lintegral_stepBound_mul hw_nonneg, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg hC (hb_nonneg i)) (hb_sum.mul_left C)]
  refine tsum_le_tsum fun i ↦ ?_
  rw [mul_comm C (b i), ENNReal.ofReal_mul (hb_nonneg i)]
  refine mul_le_mul_right ?_ _
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (hw_int i) (Eventually.of_forall hw_nonneg)]
  exact ENNReal.ofReal_le_ofReal (hw_bound i)

/-- If `b : ℤ → ℝ` is nonnegative and summable and `w : ℝ → ℝ` is nonnegative, measurable, and
bounded in $L^1([i, i + 1])$ by `C`, then `x ↦ stepBound b x * w x` is integrable on `ℝ`. -/
theorem integrable_stepBound_mul_of_setIntegral_Icc_le {b : ℤ → ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hb_nonneg : ∀ i : ℤ, 0 ≤ b i) (hb_sum : Summable b) (hw_meas : Measurable w)
    (hw_nonneg : ∀ x : ℝ, 0 ≤ w x)
    (hw_int : ∀ i : ℤ, IntegrableOn w (Set.Icc (i : ℝ) ((i : ℝ) + 1)) volume)
    (hw_bound : ∀ i : ℤ, (∫ x in Set.Icc (i : ℝ) ((i : ℝ) + 1), w x) ≤ C) :
    Integrable (fun x : ℝ ↦ stepBound b x * w x) volume := by
  refine ⟨((measurable_stepBound b).mul hw_meas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (∫⁻ x : ℝ, ‖stepBound b x * w x‖ₑ) =
      ∫⁻ x : ℝ, ENNReal.ofReal (stepBound b x * w x) :=
    lintegral_congr fun x ↦
      Real.eNorm_eq_ofReal (mul_nonneg (stepBound_nonneg hb_nonneg x) (hw_nonneg x))
  rw [hcongr]
  exact lt_of_le_of_lt
    (lintegral_stepBound_mul_le_of_setIntegral_Icc_le hb_nonneg hb_sum hw_nonneg hw_int hw_bound)
    ENNReal.ofReal_lt_top

/-- Under the hypotheses of `integrable_stepBound_mul_of_setIntegral_Icc_le`,
`∫ x : ℝ, stepBound b x * w x ≤ C * ∑' i : ℤ, b i`. -/
theorem integral_stepBound_mul_le_of_setIntegral_Icc_le {b : ℤ → ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hb_nonneg : ∀ i : ℤ, 0 ≤ b i) (hb_sum : Summable b) (hw_meas : Measurable w)
    (hw_nonneg : ∀ x : ℝ, 0 ≤ w x)
    (hw_int : ∀ i : ℤ, IntegrableOn w (Set.Icc (i : ℝ) ((i : ℝ) + 1)) volume)
    (hw_bound : ∀ i : ℤ, (∫ x in Set.Icc (i : ℝ) ((i : ℝ) + 1), w x) ≤ C) :
    (∫ x : ℝ, stepBound b x * w x) ≤ C * ∑' i : ℤ, b i := by
  have hC : 0 ≤ C :=
    le_trans (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hw_nonneg x) (hw_bound 0)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ mul_nonneg (stepBound_nonneg hb_nonneg x) (hw_nonneg x))
    ((measurable_stepBound b).mul hw_meas).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (tsum_nonneg hb_nonneg))
    (lintegral_stepBound_mul_le_of_setIntegral_Icc_le hb_nonneg hb_sum hw_nonneg hw_int hw_bound)

/-! ### 2. Fubini/Tonelli Area Identities for Galois-Connected Monotone Functions -/

section FubiniInversion

variable {ψ ψ_inv : ℝ → ℝ}

private lemma monotone_of_le_iff_le_left (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) :
    Monotone ψ :=
  fun _ _ hy ↦ (hψ_inv _ _).mpr (hy.trans ((hψ_inv _ _).mp le_rfl))

private lemma monotone_of_le_iff_le_right (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) :
    Monotone ψ_inv :=
  fun _ _ hx ↦ (hψ_inv _ _).mp (((hψ_inv _ _).mpr le_rfl).trans hx)

/-- Upper slice equivalence: `a * y ≤ x ∧ x < ψ y ↔ ψ_inv x < y ∧ y ≤ x / a`. -/
theorem mul_le_and_lt_iff_inv_lt_and_le_div {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) (x y : ℝ) :
    a * y ≤ x ∧ x < ψ y ↔ ψ_inv x < y ∧ y ≤ x / a := by
  have hlt : x < ψ y ↔ ψ_inv x < y := by simpa only [not_le] using (hψ_inv x y).not
  rw [mul_comm a y, ← le_div_iff₀ ha, hlt, and_comm]

/-- Lower slice equivalence: `ψ y ≤ x ∧ x < a * y ↔ x / a < y ∧ y ≤ ψ_inv x`. -/
theorem le_and_lt_mul_iff_div_lt_and_le_inv {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) (x y : ℝ) :
    ψ y ≤ x ∧ x < a * y ↔ x / a < y ∧ y ≤ ψ_inv x := by
  rw [hψ_inv, mul_comm a y, ← div_lt_iff₀ ha, and_comm]

private lemma mem_Ico_min_max_iff (u v x : ℝ) :
    x ∈ Set.Ico (min u v) (max u v) ↔ (u ≤ x ∧ x < v) ∨ (v ≤ x ∧ x < u) := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv, Set.mem_Ico]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd (h'.1.trans_lt h'.2) (not_lt.mpr huv)⟩
  · rw [min_eq_right hvu, max_eq_left hvu, Set.mem_Ico]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd (h'.1.trans_lt h'.2) (not_lt.mpr hvu)) id⟩

private lemma mem_uIoc_iff (u v y : ℝ) :
    y ∈ Set.uIoc u v ↔ (v < y ∧ y ≤ u) ∨ (u < y ∧ y ≤ v) := by
  rw [Set.uIoc]
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv, Set.mem_Ioc]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd (h'.1.trans_le h'.2) (not_lt.mpr huv)) id⟩
  · rw [min_eq_right hvu, max_eq_left hvu, Set.mem_Ioc]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd (h'.1.trans_le h'.2) (not_lt.mpr hvu)⟩

/-- Weighted Tonelli slice identity for `0 < a`, Galois-connected `(ψ, ψ_inv)`, and nonnegative
measurable `w : ℝ → ℝ`. -/
theorem lintegral_Ioc_union_eq_lintegral_sub_inv {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x : ℝ, 0 ≤ w x) :
    (∫⁻ y : ℝ, ∫⁻ x in Set.uIoc (a * y) (ψ y), ENNReal.ofReal (w x)) =
      ∫⁻ x : ℝ, ENNReal.ofReal (|ψ_inv x - x / a| * w x) := by
  have hψ_meas : Measurable ψ := (monotone_of_le_iff_le_left hψ_inv).measurable
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (a * p.2 ≤ p.1 ∧ p.1 < ψ p.2) ∨ (ψ p.2 ≤ p.1 ∧ p.1 < a * p.2)}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_le (measurable_const.mul measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (hψ_meas.comp measurable_snd))).union
      ((measurableSet_le (hψ_meas.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_const.mul measurable_snd)))
  let F : ℝ → ℝ → ℝ≥0∞ :=
    fun y x ↦ S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (w p.1)) (x, y)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcomp : Function.uncurry F =
        (S.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (w p.1)) ∘ Prod.swap := by
      ext ⟨y, x⟩; rfl
    rw [hcomp]
    exact ((hw_meas.comp measurable_fst).ennreal_ofReal.indicator hS_meas).comp measurable_swap
  have hLHS : (∫⁻ y : ℝ, ∫⁻ x in Set.uIoc (a * y) (ψ y), ENNReal.ofReal (w x)) =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ, F y x := by
    refine lintegral_congr fun y ↦ ?_
    have hset : {x : ℝ | (x, y) ∈ S} = Set.Ico (min (a * y) (ψ y)) (max (a * y) (ψ y)) := by
      ext x; exact (mem_Ico_min_max_iff (a * y) (ψ y) x).symm
    have hind : (fun x : ℝ ↦ F y x) =
        (Set.Ico (min (a * y) (ψ y)) (max (a * y) (ψ y))).indicator
          (fun x : ℝ ↦ ENNReal.ofReal (w x)) := by
      ext x; simp only [F, ← hset, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hind, lintegral_indicator measurableSet_Ico,
      Set.uIoc, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  have hRHS :
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, F y x) = ∫⁻ x : ℝ, ENNReal.ofReal (|ψ_inv x - x / a| * w x) := by
    refine lintegral_congr fun x ↦ ?_
    have hset : {y : ℝ | (x, y) ∈ S} = Set.uIoc (x / a) (ψ_inv x) := by
      ext y
      simp only [S, Set.mem_ofPred_eq, mul_le_and_lt_iff_inv_lt_and_le_div ha hψ_inv,
        le_and_lt_mul_iff_div_lt_and_le_inv ha hψ_inv, mem_uIoc_iff (x / a) (ψ_inv x)]
    have hind : (fun y : ℝ ↦ F y x) =
        (Set.uIoc (x / a) (ψ_inv x)).indicator (fun _ : ℝ ↦ ENNReal.ofReal (w x)) := by
      ext y; simp only [F, ← hset, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hind, lintegral_indicator measurableSet_uIoc, setLIntegral_const,
      Real.volume_uIoc, mul_comm, ← ENNReal.ofReal_mul' (hw_nonneg x)]
  rw [hLHS, lintegral_lintegral_swap hF_meas.aemeasurable, hRHS]

/-- Unweighted Tonelli area identity for `|a * y - ψ y|` and `|ψ_inv x - x / a|`. -/
theorem lintegral_abs_sub_mul_eq_lintegral_abs_inv_sub_div {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) :
    (∫⁻ y : ℝ, ENNReal.ofReal |a * y - ψ y|) = ∫⁻ x : ℝ, ENNReal.ofReal |ψ_inv x - x / a| := by
  have h := lintegral_Ioc_union_eq_lintegral_sub_inv ha hψ_inv
    (w := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)
  simp only [ENNReal.ofReal_one, setLIntegral_one, Real.volume_uIoc, mul_one,
    abs_sub_comm (ψ _)] at h
  exact h

/-- Equivalence of integrability of `y ↦ |a * y - ψ y|` and `x ↦ |ψ_inv x - x / a|`. -/
theorem integrable_abs_sub_mul_iff_integrable_abs_inv_sub_div {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) :
    Integrable (fun y : ℝ ↦ |a * y - ψ y|) volume ↔
      Integrable (fun x : ℝ ↦ |ψ_inv x - x / a|) volume := by
  have hψ_meas : Measurable ψ := (monotone_of_le_iff_le_left hψ_inv).measurable
  have hψ_inv_meas : Measurable ψ_inv := (monotone_of_le_iff_le_right hψ_inv).measurable
  have hm1 : AEStronglyMeasurable (fun y : ℝ ↦ |a * y - ψ y|) volume :=
    (continuous_abs.measurable.comp
      ((measurable_const.mul measurable_id).sub hψ_meas)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x : ℝ ↦ |ψ_inv x - x / a|) volume :=
    (continuous_abs.measurable.comp
      (hψ_inv_meas.sub (measurable_id.div_const a))).aestronglyMeasurable
  simp only [Integrable, hm1, hm2, true_and, HasFiniteIntegral]
  have h1 : (∫⁻ y : ℝ, ‖|a * y - ψ y|‖ₑ) = ∫⁻ y : ℝ, ENNReal.ofReal |a * y - ψ y| :=
    lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (abs_nonneg _)
  have h2 : (∫⁻ x : ℝ, ‖|ψ_inv x - x / a|‖ₑ) = ∫⁻ x : ℝ, ENNReal.ofReal |ψ_inv x - x / a| :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (abs_nonneg _)
  rw [h1, h2, lintegral_abs_sub_mul_eq_lintegral_abs_inv_sub_div ha hψ_inv]

/-- Fubini area identity `∫ y : ℝ, |a * y - ψ y| = ∫ x : ℝ, |ψ_inv x - x / a|` (Eq. (52)). -/
theorem integral_abs_sub_mul_eq_integral_abs_inv_sub_div {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) :
    (∫ y : ℝ, |a * y - ψ y|) = ∫ x : ℝ, |ψ_inv x - x / a| := by
  have hψ_meas : Measurable ψ := (monotone_of_le_iff_le_left hψ_inv).measurable
  have hψ_inv_meas : Measurable ψ_inv := (monotone_of_le_iff_le_right hψ_inv).measurable
  have hm1 : AEStronglyMeasurable (fun y : ℝ ↦ |a * y - ψ y|) volume :=
    (continuous_abs.measurable.comp
      ((measurable_const.mul measurable_id).sub hψ_meas)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x : ℝ ↦ |ψ_inv x - x / a|) volume :=
    (continuous_abs.measurable.comp
      (hψ_inv_meas.sub (measurable_id.div_const a))).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _) hm1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _) hm2,
    lintegral_abs_sub_mul_eq_lintegral_abs_inv_sub_div ha hψ_inv]

private lemma nonneg_of_abs_sub_le_stepBound {a : ℝ} {ψ_inv : ℝ → ℝ} {b : ℤ → ℝ}
    (hbound : ∀ x : ℝ, |ψ_inv x - x / a| ≤ stepBound b x) (i : ℤ) : 0 ≤ b i := by
  have h := (abs_nonneg (ψ_inv i - (i : ℝ) / a)).trans (hbound i)
  rwa [stepBound_apply, Int.floor_intCast] at h

/-- If `|ψ_inv x - x / a| ≤ stepBound b x` with nonnegative summable `b`, then
`y ↦ |a * y - ψ y|` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_abs_sub_mul_of_stepBound {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x)
    {b : ℤ → ℝ} (hb_nonneg : ∀ i : ℤ, 0 ≤ b i) (hb_sum : Summable b)
    (hbound : ∀ x : ℝ, |ψ_inv x - x / a| ≤ stepBound b x) :
    Integrable (fun y : ℝ ↦ |a * y - ψ y|) volume := by
  rw [integrable_abs_sub_mul_iff_integrable_abs_inv_sub_div ha hψ_inv]
  have hψ_inv_meas : Measurable ψ_inv := (monotone_of_le_iff_le_right hψ_inv).measurable
  refine (integrable_stepBound hb_nonneg hb_sum).mono (continuous_abs.measurable.comp
    (hψ_inv_meas.sub (measurable_id.div_const a))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg (stepBound_nonneg hb_nonneg x)]
  exact hbound x

/-- Convenience variant of `integrable_abs_sub_mul_of_stepBound` deducing `0 ≤ b i` from
`|ψ_inv x - x / a| ≤ stepBound b x`. -/
theorem integrable_abs_sub_mul_of_stepBound' {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) {b : ℤ → ℝ} (hb_sum : Summable b)
    (hbound : ∀ x : ℝ, |ψ_inv x - x / a| ≤ stepBound b x) :
    Integrable (fun y : ℝ ↦ |a * y - ψ y|) volume :=
  integrable_abs_sub_mul_of_stepBound ha hψ_inv (nonneg_of_abs_sub_le_stepBound hbound)
    hb_sum hbound

/-- If `|ψ_inv x - x / a| ≤ stepBound b x` with nonnegative summable `b` and `∑' i, b i ≤ ε`,
then `∫ y : ℝ, |a * y - ψ y| ≤ ε` (Eqs. (52)–(53)). -/
theorem integral_abs_sub_mul_le_of_stepBound {a ε : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x)
    {b : ℤ → ℝ} (hb_nonneg : ∀ i : ℤ, 0 ≤ b i) (hb_sum : Summable b)
    (hb_le : (∑' i : ℤ, b i) ≤ ε) (hbound : ∀ x : ℝ, |ψ_inv x - x / a| ≤ stepBound b x) :
    (∫ y : ℝ, |a * y - ψ y|) ≤ ε := by
  have hint_lhs := integrable_abs_sub_mul_of_stepBound ha hψ_inv hb_nonneg hb_sum hbound
  have hint_rhs := (integrable_abs_sub_mul_iff_integrable_abs_inv_sub_div ha hψ_inv).mp hint_lhs
  rw [integral_abs_sub_mul_eq_integral_abs_inv_sub_div ha hψ_inv]
  calc
    (∫ x : ℝ, |ψ_inv x - x / a|) ≤ ∫ x : ℝ, stepBound b x :=
      integral_mono hint_rhs (integrable_stepBound hb_nonneg hb_sum) hbound
    _ = ∑' i : ℤ, b i := integral_stepBound_eq_tsum hb_nonneg hb_sum
    _ ≤ ε := hb_le

/-- Convenience variant of `integral_abs_sub_mul_le_of_stepBound` deducing `0 ≤ b i` from
`|ψ_inv x - x / a| ≤ stepBound b x`. -/
theorem integral_abs_sub_mul_le_of_stepBound' {a ε : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x) {b : ℤ → ℝ} (hb_sum : Summable b)
    (hb_le : (∑' i : ℤ, b i) ≤ ε) (hbound : ∀ x : ℝ, |ψ_inv x - x / a| ≤ stepBound b x) :
    (∫ y : ℝ, |a * y - ψ y|) ≤ ε :=
  integral_abs_sub_mul_le_of_stepBound ha hψ_inv (nonneg_of_abs_sub_le_stepBound hbound)
    hb_sum hb_le hbound

private lemma abs_intervalIntegral_eq_setIntegral_uIoc {w : ℝ → ℝ}
    (hw_nonneg : ∀ x : ℝ, 0 ≤ w x) (u v : ℝ) :
    |∫ x in u..v, w x| = ∫ x in Set.uIoc u v, w x := by
  rcases le_total u v with hle | hle
  · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hw_nonneg x)]
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle,
      Set.uIoc_comm, Set.uIoc_of_le hle,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hw_nonneg x)]

/-- Tonelli inversion bound for functions dominated by `|∫ x in (a * y)..(ψ y), w x|`. -/
theorem integral_le_of_le_abs_intervalIntegral {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x)
    {w g : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x : ℝ, 0 ≤ w x)
    (hg_int : Integrable g volume) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    (hg_le : ∀ y : ℝ, g y ≤ |∫ x in (a * y)..(ψ y), w x|)
    (hint : Integrable (fun x : ℝ ↦ |ψ_inv x - x / a| * w x) volume) :
    (∫ y : ℝ, g y) ≤ ∫ x : ℝ, |ψ_inv x - x / a| * w x := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (hw_nonneg x))
      hint.aestronglyMeasurable,
    ← lintegral_Ioc_union_eq_lintegral_sub_inv ha hψ_inv hw_meas hw_nonneg]
  refine ENNReal.toReal_mono ?_ (lintegral_mono fun y ↦ ?_)
  · rw [lintegral_Ioc_union_eq_lintegral_sub_inv ha hψ_inv hw_meas hw_nonneg]
    have hcongr : (∫⁻ x : ℝ, ENNReal.ofReal (|ψ_inv x - x / a| * w x)) =
        ∫⁻ x : ℝ, ‖|ψ_inv x - x / a| * w x‖ₑ :=
      lintegral_congr fun x ↦
        (Real.eNorm_eq_ofReal (mul_nonneg (abs_nonneg _) (hw_nonneg x))).symm
    rw [hcongr]
    exact hint.hasFiniteIntegral.ne
  · refine (ENNReal.ofReal_le_ofReal (hg_le y)).trans ?_
    rw [abs_intervalIntegral_eq_setIntegral_uIoc hw_nonneg]
    by_cases hw_int : IntegrableOn w (Set.uIoc (a * y) (ψ y)) volume
    · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nonneg))
    · rw [integral_undef hw_int, ENNReal.ofReal_zero]
      exact zero_le

/-- Tonelli inversion bound for weighted interval integrals:
`∫ y : ℝ, |∫ x in (a * y)..(ψ y), w x| ≤ ∫ x : ℝ, |ψ_inv x - x / a| * w x`. -/
theorem integral_abs_intervalIntegral_le_integral_abs_inv_sub_div {a : ℝ} (ha : 0 < a)
    (hψ_inv : ∀ x y : ℝ, ψ y ≤ x ↔ y ≤ ψ_inv x)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x : ℝ, 0 ≤ w x)
    (hint : Integrable (fun x : ℝ ↦ |ψ_inv x - x / a| * w x) volume) :
    (∫ y : ℝ, |∫ x in (a * y)..(ψ y), w x|) ≤ ∫ x : ℝ, |ψ_inv x - x / a| * w x := by
  by_cases hInt_lhs : Integrable (fun y : ℝ ↦ |∫ x in (a * y)..(ψ y), w x|) volume
  · exact integral_le_of_le_abs_intervalIntegral ha hψ_inv hw_meas hw_nonneg hInt_lhs
      (fun _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hint
  · rw [integral_undef hInt_lhs]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hw_nonneg x)

end FubiniInversion

/-! ### 3. Monotone Uniform Deviation Bound (Section 3.2) -/

private lemma integral_Icc_linear_sub_left {a y₀ δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    (∫ y in Set.Icc (y₀ - δ / a) y₀, a * (y - (y₀ - δ / a))) = δ ^ 2 / (2 * a) := by
  let c := y₀ - δ / a
  have hle : c ≤ y₀ := by dsimp [c]; linarith [div_nonneg hδ ha.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ y ∈ Set.uIcc c y₀,
      HasDerivAt (fun t : ℝ ↦ a * (t - c) ^ 2 / 2) (a * (y - c)) y := by
    intro y _
    have h1 := ((hasDerivAt_id' y).sub_const c).pow 2
    convert (h1.const_mul a).div_const 2 using 1
    dsimp
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ a * (y - c)) volume c y₀ :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable c y₀
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [c]
  field_simp [ha.ne']
  ring

private lemma integral_Icc_linear_sub_right {a y₀ δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    (∫ y in Set.Icc y₀ (y₀ + δ / a), a * ((y₀ + δ / a) - y)) = δ ^ 2 / (2 * a) := by
  let c := y₀ + δ / a
  have hle : y₀ ≤ c := by dsimp [c]; linarith [div_nonneg hδ ha.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ y ∈ Set.uIcc y₀ c,
      HasDerivAt (fun t : ℝ ↦ -a * (c - t) ^ 2 / 2) (a * (c - y)) y := by
    intro y _
    have h1 := ((hasDerivAt_const y c).sub (hasDerivAt_id' y)).pow 2
    convert (h1.const_mul (-a)).div_const 2 using 1
    dsimp
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ a * (c - y)) volume y₀ c :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable y₀ c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [c]
  field_simp [ha.ne']
  ring

/-- Uniform deviation bound for a monotone function close to a linear function in $L^1$:
if `0 < a`, `ψ : ℝ → ℝ` is monotone, `y ↦ |a * y - ψ y|` is integrable, and
`∫ y, |a * y - ψ y| ≤ ε`, then `|a * y - ψ y| ≤ √(2 * a * ε)` for every `y : ℝ` (Eq. (59)). -/
theorem abs_mul_sub_le_sqrt_two_mul_of_monotone {a ε : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ : Monotone ψ) (hint : Integrable (fun y : ℝ ↦ |a * y - ψ y|) volume)
    (hbound : (∫ y : ℝ, |a * y - ψ y|) ≤ ε) (y₀ : ℝ) :
    |a * y₀ - ψ y₀| ≤ Real.sqrt (2 * a * ε) := by
  let δ := |a * y₀ - ψ y₀|
  have hδ : 0 ≤ δ := abs_nonneg _
  suffices hsq : δ ^ 2 / (2 * a) ≤ ε by
    have h2 : δ ^ 2 ≤ 2 * a * ε := by linarith [(div_le_iff₀ (mul_pos two_pos ha)).mp hsq]
    change δ ≤ Real.sqrt (2 * a * ε)
    rw [← Real.sqrt_sq hδ]
    exact Real.sqrt_le_sqrt h2
  rcases le_total (ψ y₀) (a * y₀) with hcase | hcase
  · have hδ_eq : δ = a * y₀ - ψ y₀ := abs_of_nonneg (sub_nonneg.mpr hcase)
    have hlin_int : IntegrableOn (fun y : ℝ ↦ a * (y - (y₀ - δ / a)))
        (Set.Icc (y₀ - δ / a) y₀) volume :=
      (continuous_const.mul (continuous_id.sub continuous_const)).integrableOn_Icc
    calc
      δ ^ 2 / (2 * a) = ∫ y in Set.Icc (y₀ - δ / a) y₀, a * (y - (y₀ - δ / a)) :=
        (integral_Icc_linear_sub_left ha hδ).symm
      _ ≤ ∫ y in Set.Icc (y₀ - δ / a) y₀, |a * y - ψ y| := by
        refine setIntegral_mono_on hlin_int hint.integrableOn measurableSet_Icc fun y hy ↦ ?_
        have hψ_le : ψ y ≤ ψ y₀ := hψ hy.2
        have h1 : a * (y - (y₀ - (a * y₀ - ψ y₀) / a)) = a * y - ψ y₀ := by
          field_simp [ha.ne']
          ring
        have hdiff : a * (y - (y₀ - δ / a)) ≤ a * y - ψ y := by rw [hδ_eq]; linarith
        exact hdiff.trans (le_abs_self _)
      _ ≤ ∫ y : ℝ, |a * y - ψ y| :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ε := hbound
  · have hδ_eq : δ = ψ y₀ - a * y₀ := by
      change |a * y₀ - ψ y₀| = ψ y₀ - a * y₀
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hcase)
    have hlin_int : IntegrableOn (fun y : ℝ ↦ a * ((y₀ + δ / a) - y))
        (Set.Icc y₀ (y₀ + δ / a)) volume :=
      (continuous_const.mul (continuous_const.sub continuous_id)).integrableOn_Icc
    calc
      δ ^ 2 / (2 * a) = ∫ y in Set.Icc y₀ (y₀ + δ / a), a * ((y₀ + δ / a) - y) :=
        (integral_Icc_linear_sub_right ha hδ).symm
      _ ≤ ∫ y in Set.Icc y₀ (y₀ + δ / a), |a * y - ψ y| := by
        refine setIntegral_mono_on hlin_int hint.integrableOn measurableSet_Icc fun y hy ↦ ?_
        have hψ_ge : ψ y₀ ≤ ψ y := hψ hy.1
        have h1 : a * ((y₀ + (ψ y₀ - a * y₀) / a) - y) = ψ y₀ - a * y := by
          field_simp [ha.ne']
          ring
        have hdiff : a * ((y₀ + δ / a) - y) ≤ ψ y - a * y := by rw [hδ_eq]; linarith
        rw [abs_sub_comm]
        exact hdiff.trans (le_abs_self _)
      _ ≤ ∫ y : ℝ, |a * y - ψ y| :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ε := hbound

end Papers.arxiv_2511_16864
