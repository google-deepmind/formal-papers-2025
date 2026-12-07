module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamsahel Noureddine, Carole Rosier, "A
   Direct Approach for Detection of Bottom Topography in Shallow Water", arXiv:2510.03505 (v1),
   https://arxiv.org/abs/2510.03505, DOI: https://doi.org/10.1111/sapm.70290. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2510_03505.Characteristics
import PaperLib.Analysis.Real.OpenInterval
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive Bed-Slope Variation, Characteristic Integral Bounds, and Open-Interval Decomposition

This module formalizes the one-dimensional Jacobian change-of-variables estimates for bed-slope
integrals along shallow-water characteristic curves, the resulting pointwise lower bounds on the
Riemann invariants `R₁` and `R₂`, and the countable pairwise-disjoint open-interval decomposition
of the positive bed-slope locus `{x ∈ (a₁, a₂) | b'(x) > 0}` used in Section 3.1 of Lamsahel
Noureddine and Carole Rosier, *"A Direct Approach for Detection of Bottom Topography in Shallow
Water"*, `arXiv:2510.03505v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.03505».posSlopeSet`, `Papers.«arxiv-2510.03505».posBottomVariation`,
  `Papers.«arxiv-2510.03505».posBottomVariation_nonneg`: positive bed-slope locus and total
  positive bed-slope variation `∫_{x ∈ (a₁, a₂), b'(x) > 0} b'(x) dx`.
* `Papers.«arxiv-2510.03505».bottom_integral_right_char_eq_and_le`,
  `Papers.«arxiv-2510.03505».bottom_integral_left_char_le`: spatial change-of-variables identity
  and wave-speed upper bounds for `∫ b'(X_i(s)) ds`.
* `Papers.«arxiv-2510.03505».riemannInvRight_lower_bound`,
  `Papers.«arxiv-2510.03505».riemannInvLeft_lower_bound`: pointwise lower bounds on `R₁(t, x)` and
  `R₂(t, x)` in terms of upstream/downstream boundary data and `posBottomVariation`.
* `Papers.«arxiv-2510.03505».posBottomVariation_eq_tsum_of_openInterval_partition`,
  `Papers.«arxiv-2510.03505».exists_openInterval_decomposition_posSlopeSet`: countable
  pairwise-disjoint open-interval partition of `posSlopeSet` and series representation of
  `posBottomVariation`.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  Equations (19)–(22) (L355–379) and Equation (12) (L290–292).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_03505

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Positive bed-slope locus and variation -/

/-- Locus `{x ∈ (a₁, a₂) | b'(x) > 0}` where the bed profile has strictly positive slope. -/
def posSlopeSet (a₁ a₂ : ℝ) (b : ℝ → ℝ) : Set ℝ := {x ∈ Set.Ioo a₁ a₂ | 0 < deriv b x}

theorem posSlopeSet_def (a₁ a₂ : ℝ) (b : ℝ → ℝ) :
    posSlopeSet a₁ a₂ b = {x ∈ Set.Ioo a₁ a₂ | 0 < deriv b x} := by rfl

@[simp, grind =] theorem mem_posSlopeSet_iff {a₁ a₂ x : ℝ} {b : ℝ → ℝ} :
    x ∈ posSlopeSet a₁ a₂ b ↔ x ∈ Set.Ioo a₁ a₂ ∧ 0 < deriv b x := by rfl

/-- Total positive bed-slope variation `∫_{x ∈ (a₁, a₂), b'(x) > 0} b'(x) dx`. -/
def posBottomVariation (a₁ a₂ : ℝ) (b : ℝ → ℝ) : ℝ := ∫ x in posSlopeSet a₁ a₂ b, deriv b x

theorem posBottomVariation_def (a₁ a₂ : ℝ) (b : ℝ → ℝ) :
    posBottomVariation a₁ a₂ b = ∫ x in posSlopeSet a₁ a₂ b, deriv b x := by rfl

private lemma measurableSet_posSlopeSet (a₁ a₂ : ℝ) (b : ℝ → ℝ) :
    MeasurableSet (posSlopeSet a₁ a₂ b) :=
  measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_deriv b))

private lemma integral_max_deriv_eq_posBottomVariation (a₁ a₂ : ℝ) (b : ℝ → ℝ) :
    (∫ r in Set.Ioo a₁ a₂, max (deriv b r) 0) = posBottomVariation a₁ a₂ b := by
  rw [posBottomVariation_def, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator (measurableSet_posSlopeSet a₁ a₂ b)]
  congr 1 with r
  by_cases hr : r ∈ Set.Ioo a₁ a₂
  · by_cases hpos : 0 < deriv b r
    · rw [Set.indicator_of_mem hr,
        Set.indicator_of_mem (show r ∈ posSlopeSet a₁ a₂ b from ⟨hr, hpos⟩), max_eq_left hpos.le]
    · rw [Set.indicator_of_mem hr,
        Set.indicator_of_notMem (show r ∉ posSlopeSet a₁ a₂ b from fun h ↦ hpos h.2),
        max_eq_right (not_lt.mp hpos)]
  · rw [Set.indicator_of_notMem hr,
      Set.indicator_of_notMem (show r ∉ posSlopeSet a₁ a₂ b from fun h ↦ hr h.1)]

/-- Nonnegativity of the positive bed-slope variation `posBottomVariation a₁ a₂ b ≥ 0`. -/
theorem posBottomVariation_nonneg (a₁ a₂ : ℝ) (b : ℝ → ℝ) :
    0 ≤ posBottomVariation a₁ a₂ b :=
  setIntegral_nonneg (measurableSet_posSlopeSet a₁ a₂ b) fun _ hx ↦ hx.2.le

/-! ### Characteristic bed-slope integrals and Riemann-invariant lower bounds -/

/-- Change-of-variables identity and upper bound for the bed-slope integral along `X₁`. -/
theorem bottom_integral_right_char_eq_and_le
    {a₁ a₂ c₁ τ₁ t x : ℝ} {b X₁ : ℝ → ℝ} {lam₁ : ℝ → ℝ → ℝ}
    (hc₁ : 0 < c₁) (hτ₁ : τ₁ < t) (hx : x ∈ Set.Ioo a₁ a₂)
    (hX₁_cont : ContinuousOn X₁ (Set.Icc τ₁ t)) (hX₁_mono : StrictMonoOn X₁ (Set.Icc τ₁ t))
    (hX₁_τ : X₁ τ₁ = a₁) (hX₁_t : X₁ t = x)
    (hX₁_deriv : ∀ s ∈ Set.Ioo τ₁ t, HasDerivAt X₁ (lam₁ s (X₁ s)) s)
    (hlam₁_ge : ∀ s ∈ Set.Ioo τ₁ t, c₁ ≤ lam₁ s (X₁ s))
    (hdb_int : IntegrableOn (deriv b) (Set.Ioo a₁ a₂) volume) :
    (∫ s in τ₁..t, deriv b (X₁ s)) =
        (∫ r in a₁..x, deriv b r / lam₁ (Function.invFunOn X₁ (Set.Ioo τ₁ t) r) r) ∧
      (∫ s in τ₁..t, deriv b (X₁ s)) ≤ (1 / c₁) * posBottomVariation a₁ a₂ b := by
  let S : Set ℝ := Set.Ioo τ₁ t
  have hinj : Set.InjOn X₁ S := (hX₁_mono.mono Set.Ioo_subset_Icc_self).injOn
  have himg : X₁ '' S = Set.Ioo a₁ x := by
    ext r; refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hX₁_τ ▸ hX₁_mono ⟨le_rfl, hτ₁.le⟩ (Set.Ioo_subset_Icc_self hs) hs.1,
        hX₁_t ▸ hX₁_mono (Set.Ioo_subset_Icc_self hs) ⟨hτ₁.le, le_rfl⟩ hs.2⟩
    · obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hτ₁.le hX₁_cont
        (by rw [hX₁_τ, hX₁_t]; exact ⟨hr.1.le, hr.2.le⟩)
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 (by rintro rfl; exact hr.1.ne (hX₁_τ.symm.trans hsr)),
        lt_of_le_of_ne hs.2 (by rintro rfl; exact hr.2.ne (hsr.symm.trans hX₁_t))⟩, hsr⟩
  let g : ℝ → ℝ := fun r ↦ deriv b r / lam₁ (Function.invFunOn X₁ S r) r
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun s hs ↦ (hX₁_deriv s hs).hasDerivWithinAt) hinj g
  have hrhs_eq : (∫ s in S, |lam₁ s (X₁ s)| • g (X₁ s)) = ∫ s in S, deriv b (X₁ s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hpos : 0 < lam₁ s (X₁ s) := lt_of_lt_of_le hc₁ (hlam₁_ge s hs)
    dsimp [g]; rw [hinj.leftInvOn_invFunOn hs, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
  have heq : (∫ s in τ₁..t, deriv b (X₁ s)) = ∫ r in a₁..x, g r := by
    rw [intervalIntegral.integral_of_le hτ₁.le, intervalIntegral.integral_of_le hx.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← hrhs_eq, ← hjac, himg]
  refine ⟨heq, ?_⟩
  rw [heq, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  let invX : ℝ → ℝ := fun r ↦
    if r ≤ a₁ then τ₁ else if x ≤ r then t else Function.invFunOn X₁ S r
  have hinvX_mem : ∀ r ∈ Set.Ioo a₁ x, Function.invFunOn X₁ S r ∈ S :=
    fun r hr ↦ Function.invFunOn_mem (himg.symm.subset hr)
  have hinvX_eq : ∀ r ∈ Set.Ioo a₁ x, X₁ (Function.invFunOn X₁ S r) = r :=
    fun r hr ↦ Function.invFunOn_eq (himg.symm.subset hr)
  have hinvX_mono : Monotone invX := by
    intro r₁ r₂ hr₁₂
    dsimp [invX]
    by_cases h₂a : r₂ ≤ a₁
    · simp [h₂a, hr₁₂.trans h₂a]
    · by_cases h₁x : x ≤ r₁
      · have h₂x : x ≤ r₂ := h₁x.trans hr₁₂
        have h₁a : ¬ r₁ ≤ a₁ := by linarith [hx.1]
        simp [h₁a, h₂a, h₁x, h₂x]
      · by_cases h₁a : r₁ ≤ a₁
        · by_cases h₂x : x ≤ r₂
          · simp [h₁a, h₂a, h₂x, hτ₁.le]
          · simp only [h₁a, ↓reduceIte, h₂a, h₂x]
            exact (hinvX_mem r₂ ⟨lt_of_not_ge h₂a, lt_of_not_ge h₂x⟩).1.le
        · by_cases h₂x : x ≤ r₂
          · simp only [h₁a, ↓reduceIte, h₁x, h₂a, h₂x]
            exact (hinvX_mem r₁ ⟨lt_of_not_ge h₁a, lt_of_not_ge h₁x⟩).2.le
          · simp only [h₁a, ↓reduceIte, h₁x, h₂a, h₂x]
            have hm₁ := hinvX_mem r₁ ⟨lt_of_not_ge h₁a, lt_of_not_ge h₁x⟩
            have hm₂ := hinvX_mem r₂ ⟨lt_of_not_ge h₂a, lt_of_not_ge h₂x⟩
            have he₁ := hinvX_eq r₁ ⟨lt_of_not_ge h₁a, lt_of_not_ge h₁x⟩
            have he₂ := hinvX_eq r₂ ⟨lt_of_not_ge h₂a, lt_of_not_ge h₂x⟩
            refine not_lt.mp fun hlt ↦ ?_
            have := hX₁_mono (Set.Ioo_subset_Icc_self hm₂) (Set.Ioo_subset_Icc_self hm₁) hlt
            linarith
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo a₁ x)) := by
    have hm : Measurable (fun r ↦ deriv b r / deriv X₁ (invX r)) :=
      (measurable_deriv b).div ((measurable_deriv X₁).comp hinvX_mono.measurable)
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hmem : Function.invFunOn X₁ S r ∈ S := hinvX_mem r hr
    have hinv_eq : invX r = Function.invFunOn X₁ S r := by
      simp [invX, hr.1.not_ge, hr.2.not_ge]
    rw [hinv_eq, (hX₁_deriv _ hmem).deriv, hinvX_eq r hr]
  have hg_int : IntegrableOn g (Set.Ioo a₁ x) volume := by
    have hbound : IntegrableOn (fun r ↦ (1 / c₁) * ‖deriv b r‖) (Set.Ioo a₁ x) volume :=
      ((hdb_int.mono_set (Set.Ioo_subset_Ioo_right hx.2.le)).norm).const_mul (1 / c₁)
    refine hbound.mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    obtain ⟨s, hs, rfl⟩ := himg.symm.subset hr
    have hge : c₁ ≤ lam₁ s (X₁ s) := hlam₁_ge s hs
    have hpos : 0 < lam₁ s (X₁ s) := lt_of_lt_of_le hc₁ hge
    dsimp [g]
    rw [hinj.leftInvOn_invFunOn hs]
    simp only [abs_div, abs_of_pos hpos]
    rw [div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₁ hge) (abs_nonneg _)
  have hdb_max_int : IntegrableOn (fun r ↦ max (deriv b r) 0) (Set.Ioo a₁ a₂) volume :=
    hdb_int.sup (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hmax_sub := (hdb_max_int.mono_set (Set.Ioo_subset_Ioo_right hx.2.le)).const_mul (1 / c₁)
  have hpt : ∀ r ∈ Set.Ioo a₁ x, g r ≤ (1 / c₁) * max (deriv b r) 0 := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := himg.symm.subset hr
    have hge : c₁ ≤ lam₁ s (X₁ s) := hlam₁_ge s hs
    have hpos : 0 < lam₁ s (X₁ s) := lt_of_lt_of_le hc₁ hge
    dsimp [g]; rw [hinj.leftInvOn_invFunOn hs]
    rcases le_or_gt (deriv b (X₁ s)) 0 with hle | hgt
    · exact (div_nonpos_of_nonpos_of_nonneg hle hpos.le).trans
        (mul_nonneg (by positivity) (le_max_right _ _))
    · rw [max_eq_left hgt.le, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hgt.le hc₁ hge
  calc
    (∫ r in Set.Ioo a₁ x, g r)
        ≤ ∫ r in Set.Ioo a₁ x, (1 / c₁) * max (deriv b r) 0 :=
          setIntegral_mono_on hg_int hmax_sub measurableSet_Ioo hpt
    _ = (1 / c₁) * ∫ r in Set.Ioo a₁ x, max (deriv b r) 0 := integral_const_mul _ _
    _ ≤ (1 / c₁) * ∫ r in Set.Ioo a₁ a₂, max (deriv b r) 0 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hdb_max_int
            (Eventually.of_forall fun _ ↦ le_max_right _ _)
            (Eventually.of_forall (Set.Ioo_subset_Ioo_right hx.2.le))) (by positivity)
    _ = (1 / c₁) * posBottomVariation a₁ a₂ b := by rw [integral_max_deriv_eq_posBottomVariation]

/-- Upper bound for the bed-slope integral along a strictly decreasing left characteristic `X₂`. -/
theorem bottom_integral_left_char_le
    {a₁ a₂ c₂ τ₂ t x : ℝ} {b X₂ : ℝ → ℝ} {lam₂ : ℝ → ℝ → ℝ}
    (hc₂ : 0 < c₂) (hτ₂ : τ₂ < t) (hx : x ∈ Set.Ioo a₁ a₂)
    (hX₂_cont : ContinuousOn X₂ (Set.Icc τ₂ t)) (hX₂_anti : StrictAntiOn X₂ (Set.Icc τ₂ t))
    (hX₂_τ : X₂ τ₂ = a₂) (hX₂_t : X₂ t = x)
    (hX₂_deriv : ∀ s ∈ Set.Ioo τ₂ t, HasDerivAt X₂ (lam₂ s (X₂ s)) s)
    (hlam₂_le : ∀ s ∈ Set.Ioo τ₂ t, lam₂ s (X₂ s) ≤ -c₂)
    (hdb_int : IntegrableOn (deriv b) (Set.Ioo a₁ a₂) volume) :
    (∫ s in τ₂..t, deriv b (X₂ s)) ≤ (1 / c₂) * posBottomVariation a₁ a₂ b := by
  let S : Set ℝ := Set.Ioo τ₂ t
  have hinj : Set.InjOn X₂ S := (hX₂_anti.mono Set.Ioo_subset_Icc_self).injOn
  have himg : X₂ '' S = Set.Ioo x a₂ := by
    ext r; refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hX₂_t ▸ hX₂_anti (Set.Ioo_subset_Icc_self hs) ⟨hτ₂.le, le_rfl⟩ hs.2,
        hX₂_τ ▸ hX₂_anti ⟨le_rfl, hτ₂.le⟩ (Set.Ioo_subset_Icc_self hs) hs.1⟩
    · obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc' hτ₂.le hX₂_cont
        (by rw [hX₂_t, hX₂_τ]; exact ⟨hr.1.le, hr.2.le⟩)
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 (by rintro rfl; exact hr.2.ne (hsr.symm.trans hX₂_τ)),
        lt_of_le_of_ne hs.2 (by rintro rfl; exact hr.1.ne (hX₂_t.symm.trans hsr))⟩, hsr⟩
  let g : ℝ → ℝ := fun r ↦ deriv b r / (-lam₂ (Function.invFunOn X₂ S r) r)
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun s hs ↦ (hX₂_deriv s hs).hasDerivWithinAt) hinj g
  have hrhs_eq : (∫ s in S, |lam₂ s (X₂ s)| • g (X₂ s)) = ∫ s in S, deriv b (X₂ s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hneg : lam₂ s (X₂ s) < 0 := lt_of_le_of_lt (hlam₂_le s hs) (neg_lt_zero.mpr hc₂)
    dsimp [g]; rw [hinj.leftInvOn_invFunOn hs, abs_of_neg hneg,
      mul_div_cancel₀ _ (neg_pos.mpr hneg).ne']
  rw [intervalIntegral.integral_of_le hτ₂.le, integral_Ioc_eq_integral_Ioo, ← hrhs_eq, ← hjac, himg]
  let invX : ℝ → ℝ := fun r ↦
    if r ≤ x then t else if a₂ ≤ r then τ₂ else Function.invFunOn X₂ S r
  have hinvX_mem : ∀ r ∈ Set.Ioo x a₂, Function.invFunOn X₂ S r ∈ S :=
    fun r hr ↦ Function.invFunOn_mem (himg.symm.subset hr)
  have hinvX_eq : ∀ r ∈ Set.Ioo x a₂, X₂ (Function.invFunOn X₂ S r) = r :=
    fun r hr ↦ Function.invFunOn_eq (himg.symm.subset hr)
  have hinvX_anti : Antitone invX := by
    intro r₁ r₂ hr₁₂
    dsimp [invX]
    by_cases h₁x : r₁ ≤ x
    · by_cases h₂x : r₂ ≤ x
      · simp [h₁x, h₂x]
      · by_cases h₂a : a₂ ≤ r₂
        · simp [h₁x, h₂x, h₂a, hτ₂.le]
        · simp only [h₁x, ↓reduceIte, h₂x, h₂a]
          exact (hinvX_mem r₂ ⟨lt_of_not_ge h₂x, lt_of_not_ge h₂a⟩).2.le
    · have h₂x : ¬ r₂ ≤ x := fun h ↦ h₁x (hr₁₂.trans h)
      by_cases h₂a : a₂ ≤ r₂
      · by_cases h₁a : a₂ ≤ r₁
        · simp [h₁x, h₂x, h₁a, h₂a]
        · simp only [h₁x, ↓reduceIte, h₁a, h₂x, h₂a]
          exact (hinvX_mem r₁ ⟨lt_of_not_ge h₁x, lt_of_not_ge h₁a⟩).1.le
      · have h₁a : ¬ a₂ ≤ r₁ := fun h ↦ h₂a (h.trans hr₁₂)
        simp only [h₁x, ↓reduceIte, h₁a, h₂x, h₂a]
        have hm₁ := hinvX_mem r₁ ⟨lt_of_not_ge h₁x, lt_of_not_ge h₁a⟩
        have hm₂ := hinvX_mem r₂ ⟨lt_of_not_ge h₂x, lt_of_not_ge h₂a⟩
        have he₁ := hinvX_eq r₁ ⟨lt_of_not_ge h₁x, lt_of_not_ge h₁a⟩
        have he₂ := hinvX_eq r₂ ⟨lt_of_not_ge h₂x, lt_of_not_ge h₂a⟩
        refine not_lt.mp fun hlt ↦ ?_
        have := hX₂_anti (Set.Ioo_subset_Icc_self hm₁) (Set.Ioo_subset_Icc_self hm₂) hlt
        linarith
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo x a₂)) := by
    have hm : Measurable (fun r ↦ deriv b r / (-deriv X₂ (invX r))) :=
      (measurable_deriv b).div ((measurable_deriv X₂).comp hinvX_anti.measurable).neg
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hmem : Function.invFunOn X₂ S r ∈ S := hinvX_mem r hr
    have hinv_eq : invX r = Function.invFunOn X₂ S r := by
      simp [invX, hr.1.not_ge, hr.2.not_ge]
    rw [hinv_eq, (hX₂_deriv _ hmem).deriv, hinvX_eq r hr]
  have hg_int : IntegrableOn g (Set.Ioo x a₂) volume := by
    have hbound : IntegrableOn (fun r ↦ (1 / c₂) * ‖deriv b r‖) (Set.Ioo x a₂) volume :=
      ((hdb_int.mono_set (Set.Ioo_subset_Ioo_left hx.1.le)).norm).const_mul (1 / c₂)
    refine hbound.mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    obtain ⟨s, hs, rfl⟩ := himg.symm.subset hr
    have hge : c₂ ≤ -lam₂ s (X₂ s) := by linarith [hlam₂_le s hs]
    have hpos : 0 < -lam₂ s (X₂ s) := lt_of_lt_of_le hc₂ hge
    dsimp [g]
    rw [hinj.leftInvOn_invFunOn hs]
    simp only [abs_div, abs_of_pos hpos]
    rw [div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₂ hge) (abs_nonneg _)
  have hdb_max_int : IntegrableOn (fun r ↦ max (deriv b r) 0) (Set.Ioo a₁ a₂) volume :=
    hdb_int.sup (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hmax_sub := (hdb_max_int.mono_set (Set.Ioo_subset_Ioo_left hx.1.le)).const_mul (1 / c₂)
  have hpt : ∀ r ∈ Set.Ioo x a₂, g r ≤ (1 / c₂) * max (deriv b r) 0 := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := himg.symm.subset hr
    have hge : c₂ ≤ -lam₂ s (X₂ s) := by linarith [hlam₂_le s hs]
    have hpos : 0 < -lam₂ s (X₂ s) := lt_of_lt_of_le hc₂ hge
    dsimp [g]; rw [hinj.leftInvOn_invFunOn hs]
    rcases le_or_gt (deriv b (X₂ s)) 0 with hle | hgt
    · exact (div_nonpos_of_nonpos_of_nonneg hle hpos.le).trans
        (mul_nonneg (by positivity) (le_max_right _ _))
    · rw [max_eq_left hgt.le, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hgt.le hc₂ hge
  calc
    (∫ r in Set.Ioo x a₂, g r)
        ≤ ∫ r in Set.Ioo x a₂, (1 / c₂) * max (deriv b r) 0 :=
          setIntegral_mono_on hg_int hmax_sub measurableSet_Ioo hpt
    _ = (1 / c₂) * ∫ r in Set.Ioo x a₂, max (deriv b r) 0 := integral_const_mul _ _
    _ ≤ (1 / c₂) * ∫ r in Set.Ioo a₁ a₂, max (deriv b r) 0 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hdb_max_int
            (Eventually.of_forall fun _ ↦ le_max_right _ _)
            (Eventually.of_forall (Set.Ioo_subset_Ioo_left hx.1.le))) (by positivity)
    _ = (1 / c₂) * posBottomVariation a₁ a₂ b := by rw [integral_max_deriv_eq_posBottomVariation]

/-- Pointwise lower bound on `R₁(t, x)` in terms of upstream inlet data and `posBottomVariation`. -/
theorem riemannInvRight_lower_bound
    {g ts tf a₁ a₂ c₁ t x : ℝ} {b : ℝ → ℝ} {ζ u h : ℝ → ℝ → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hsol : IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y)
    (hpos : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, 0 < h s y)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hspd : HasRightCharSpeedLowerBoundOn g ts tf a₁ a₂ c₁ u h)
    (ht : t ∈ Set.Ioo (ts + (a₂ - a₁) / c₁) tf) (hx : x ∈ Set.Ioo a₁ a₂) :
    ∃ τ₁ ∈ Set.Ioo ts t,
      u τ₁ a₁ + 2 * Real.sqrt (g * h τ₁ a₁) - (g / c₁) * posBottomVariation a₁ a₂ b ≤
        riemannInvRight g u h t x := by
  obtain ⟨hc₁, hlam₁_ge⟩ := hasRightCharSpeedLowerBoundOn_iff.mp hspd
  have hlip := (locallyLipschitzOn_charSpeed_of_contDiffOn hg hpos hu_c1 hh_c1).1
  obtain ⟨τ₁, hτ₁, X₁, ⟨hX_cont, hX_mono⟩, ⟨hX_τ, hX_t⟩, hX_deriv, _⟩ :=
    exists_backward_right_characteristic hab hc₁ ht hx hlip hlam₁_ge
  have hR_eq : Function.uncurry (riemannInvRight g u h) =
      fun z ↦ Function.uncurry u z + 2 * Real.sqrt (g * Function.uncurry h z) :=
    funext fun z ↦ riemannInvRight_apply g u h z.1 z.2
  have hR_cont : ContinuousOn (Function.uncurry (riemannInvRight g u h))
      (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂) := by
    rw [hR_eq]
    exact hu_cont.add (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hh_cont)))
  have hR_c1 : ContDiffOn ℝ 1 (Function.uncurry (riemannInvRight g u h))
      (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂) := by
    rw [hR_eq]
    exact hu_c1.add (contDiffOn_const.mul ((contDiffOn_const.mul hh_c1).sqrt
      fun z hz ↦ (mul_pos hg (hpos z.1 hz.1 z.2 hz.2)).ne'))
  have hX_deriv' : ∀ s ∈ Set.Ioo τ₁ t,
      X₁ s ∈ Set.Ioo a₁ a₂ ∧ HasDerivAt X₁ (charSpeedRight g u h s (X₁ s)) s :=
    fun s hs ↦ ⟨⟨(hX_deriv s hs).1.1, (hX_deriv s hs).1.2.trans hx.2⟩, (hX_deriv s hs).2⟩
  have halong := riemannInv_along_characteristic_eq hτ₁.1 hτ₁.2 ht.2 hx hR_cont hR_c1 hX_cont
    (by rw [hX_τ]; exact ⟨le_rfl, hab.le⟩) hX_t hX_deriv'
    (fun s hs ↦ (riemann_invariant_balance_laws hg hsol hζ hpos
      ⟨hτ₁.1.trans hs.1, hs.2.trans ht.2⟩ (hX_deriv' s hs).1).2.2.1) hdb_cont
  have hint_le := (bottom_integral_right_char_eq_and_le hc₁ hτ₁.2 hx hX_cont hX_mono hX_τ hX_t
    (fun s hs ↦ (hX_deriv s hs).2)
    (fun s hs ↦ hlam₁_ge s ⟨hτ₁.1.trans hs.1, hs.2.trans ht.2⟩ (X₁ s) (hX_deriv' s hs).1)
    (hdb_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).2
  refine ⟨τ₁, hτ₁, ?_⟩
  rw [hX_τ, riemannInvRight_apply g u h τ₁ a₁] at halong
  have hg_mul : g * ∫ s in τ₁..t, deriv b (X₁ s) ≤ (g / c₁) * posBottomVariation a₁ a₂ b := by
    simpa only [← mul_assoc, mul_one_div] using mul_le_mul_of_nonneg_left hint_le hg.le
  linarith

/-- Pointwise lower bound on `R₂(t, x)` in terms of downstream outlet data and
`posBottomVariation`. -/
theorem riemannInvLeft_lower_bound
    {g ts tf a₁ a₂ c₂ t x : ℝ} {b : ℝ → ℝ} {ζ u h : ℝ → ℝ → ℝ}
    (hab : a₁ < a₂) (hg : 0 < g) (hc₂ : 0 < c₂)
    (hsol : IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y)
    (hpos : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, 0 < h s y)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂))
    (hspd₂ : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, charSpeedLeft g u h s y ≤ -c₂)
    (ht : t ∈ Set.Ioo (ts + (a₂ - a₁) / c₂) tf) (hx : x ∈ Set.Ioo a₁ a₂) :
    ∃ τ₂ ∈ Set.Ioo ts t,
      u τ₂ a₂ - 2 * Real.sqrt (g * h τ₂ a₂) - (g / c₂) * posBottomVariation a₁ a₂ b ≤
        riemannInvLeft g u h t x := by
  have hlip := (locallyLipschitzOn_charSpeed_of_contDiffOn hg hpos hu_c1 hh_c1).2
  obtain ⟨τ₂, hτ₂, X₂, ⟨hX_cont, hX_anti⟩, ⟨hX_τ, hX_t⟩, hX_deriv, _⟩ :=
    exists_backward_left_characteristic hab hc₂ ht hx hlip hspd₂
  have hR_eq : Function.uncurry (riemannInvLeft g u h) =
      fun z ↦ Function.uncurry u z - 2 * Real.sqrt (g * Function.uncurry h z) :=
    funext fun z ↦ riemannInvLeft_apply g u h z.1 z.2
  have hR_cont : ContinuousOn (Function.uncurry (riemannInvLeft g u h))
      (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂) := by
    rw [hR_eq]
    exact hu_cont.sub (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hh_cont)))
  have hR_c1 : ContDiffOn ℝ 1 (Function.uncurry (riemannInvLeft g u h))
      (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂) := by
    rw [hR_eq]
    exact hu_c1.sub (contDiffOn_const.mul ((contDiffOn_const.mul hh_c1).sqrt
      fun z hz ↦ (mul_pos hg (hpos z.1 hz.1 z.2 hz.2)).ne'))
  have hX_deriv' : ∀ s ∈ Set.Ioo τ₂ t,
      X₂ s ∈ Set.Ioo a₁ a₂ ∧ HasDerivAt X₂ (charSpeedLeft g u h s (X₂ s)) s :=
    fun s hs ↦ ⟨⟨hx.1.trans (hX_deriv s hs).1.1, (hX_deriv s hs).1.2⟩, (hX_deriv s hs).2⟩
  have halong := riemannInv_along_characteristic_eq hτ₂.1 hτ₂.2 ht.2 hx hR_cont hR_c1 hX_cont
    (by rw [hX_τ]; exact ⟨hab.le, le_rfl⟩) hX_t hX_deriv'
    (fun s hs ↦ (riemann_invariant_balance_laws hg hsol hζ hpos
      ⟨hτ₂.1.trans hs.1, hs.2.trans ht.2⟩ (hX_deriv' s hs).1).2.2.2) hdb_cont
  have hint_le := bottom_integral_left_char_le hc₂ hτ₂.2 hx hX_cont hX_anti hX_τ hX_t
    (fun s hs ↦ (hX_deriv s hs).2)
    (fun s hs ↦ hspd₂ s ⟨hτ₂.1.trans hs.1, hs.2.trans ht.2⟩ (X₂ s) (hX_deriv' s hs).1)
    (hdb_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  refine ⟨τ₂, hτ₂, ?_⟩
  rw [hX_τ, riemannInvLeft_apply g u h τ₂ a₂] at halong
  have hg_mul : g * ∫ s in τ₂..t, deriv b (X₂ s) ≤ (g / c₂) * posBottomVariation a₁ a₂ b := by
    simpa only [← mul_assoc, mul_one_div] using mul_le_mul_of_nonneg_left hint_le hg.le
  linarith

/-! ### Open-interval decomposition of the positive bed-slope locus -/

/-- Continuity of `b'` on `[a₁, a₂]` implies `IntegrableOn` on `posSlopeSet a₁ a₂ b`. -/
theorem integrableOn_deriv_posSlopeSet_of_continuousOn
    {a₁ a₂ : ℝ} {b : ℝ → ℝ} (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂)) :
    IntegrableOn (deriv b) (posSlopeSet a₁ a₂ b) volume :=
  hdb_cont.integrableOn_Icc.mono_set fun _ hx ↦ Set.Ioo_subset_Icc_self hx.1

/-- For any countable pairwise-disjoint open-interval partition `⋃ i, (α i, β i)` of
`posSlopeSet a₁ a₂ b` inside `[a₁, a₂]`, the increments `b (β i) - b (α i)` are summable and sum
to `posBottomVariation a₁ a₂ b`. -/
theorem posBottomVariation_eq_tsum_of_openInterval_partition
    {ι : Type*} [Countable ι] {a₁ a₂ : ℝ} {b : ℝ → ℝ} {α β : ι → ℝ}
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂))
    (hb_diff : ∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x)
    (hdb_int : IntegrableOn (deriv b) (posSlopeSet a₁ a₂ b) volume)
    (hbounds : ∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)))
    (hunion : (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b) :
    Summable (fun i ↦ b (β i) - b (α i)) ∧
      posBottomVariation a₁ a₂ b = ∑' i, (b (β i) - b (α i)) := by
  have hint_union : IntegrableOn (deriv b) (⋃ i, Set.Ioo (α i) (β i)) volume := by rwa [hunion]
  have hhasSum := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj hint_union
  rw [hunion, ← posBottomVariation_def] at hhasSum
  have hterm : ∀ i, (∫ x in Set.Ioo (α i) (β i), deriv b x) = b (β i) - b (α i) := fun i ↦ by
    obtain ⟨h1, h2, h3⟩ := hbounds i
    rcases eq_or_lt_of_le h2 with heq | _
    · rw [heq, Set.Ioo_self, setIntegral_empty, sub_self]
    · have hint_i : IntervalIntegrable (deriv b) volume (α i) (β i) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
          ((hint_union.mono_set (Set.subset_iUnion _ i)).congr_set_ae Ioo_ae_eq_Ioc.symm)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2
        (hb_cont.mono (Set.Icc_subset_Icc h1 h3))
        (fun x hx ↦ (hb_diff x ⟨lt_of_le_of_lt h1 hx.1, lt_of_lt_of_le hx.2 h3⟩).hasDerivAt)
        hint_i
      rwa [intervalIntegral.integral_of_le h2, integral_Ioc_eq_integral_Ioo] at hftc
  simp_rw [hterm] at hhasSum
  exact ⟨hhasSum.summable, hhasSum.tsum_eq.symm⟩

/-- Every `C¹` bed profile `b` on `[a₁, a₂]` (`a₁ < a₂`) admits a `ℕ`-indexed pairwise-disjoint
family of open intervals `(α i, β i) ⊆ (a₁, a₂)` partitioning `posSlopeSet a₁ a₂ b` whose interior
endpoints satisfy `b'(α i) = 0` and `b'(β i) = 0` and whose bed-elevation increments sum to
`posBottomVariation a₁ a₂ b`. -/
theorem exists_openInterval_decomposition_posSlopeSet
    {a₁ a₂ : ℝ} {b : ℝ → ℝ} (hab : a₁ < a₂)
    (hb_cont : ContinuousOn b (Set.Icc a₁ a₂))
    (hb_diff : ∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x)
    (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂)) :
    ∃ α β : ℕ → ℝ,
      (∀ i, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ a₂) ∧
      Pairwise (Disjoint on fun i ↦ Set.Ioo (α i) (β i)) ∧
      (⋃ i, Set.Ioo (α i) (β i)) = posSlopeSet a₁ a₂ b ∧
      (∀ i, α i < β i →
        (α i ∈ Set.Ioo a₁ a₂ → deriv b (α i) = 0) ∧
        (β i ∈ Set.Ioo a₁ a₂ → deriv b (β i) = 0)) ∧
      Summable (fun i ↦ b (β i) - b (α i)) ∧
      posBottomVariation a₁ a₂ b = ∑' i, (b (β i) - b (α i)) := by
  classical
  let U := posSlopeSet a₁ a₂ b
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦
    Filter.inter_mem (Ioo_mem_nhds hx.1.1 hx.1.2)
      ((hdb_cont.continuousAt (Icc_mem_nhds hx.1.1 hx.1.2)).eventually (Ioi_mem_nhds hx.2))
  obtain ⟨𝒞, hcount, hdisj_𝒞, hmem_𝒞, hunion_𝒞⟩ :=
    Real.isOpen_eq_sUnion_countable_openIntervals hU_open
  have hI_sub : ∀ I ∈ 𝒞, I ⊆ U := fun I hI _ hx ↦ hunion_𝒞 ▸ Set.mem_sUnion.mpr ⟨I, hI, hx⟩
  have hI_props : ∀ I ∈ 𝒞, a₁ ≤ sInf I ∧ sInf I < sSup I ∧ sSup I ≤ a₂ ∧
      I = Set.Ioo (sInf I) (sSup I) := by
    intro I hI
    have hopenI := hmem_𝒞 I hI
    obtain ⟨x₀, hx₀⟩ := hopenI.nonempty
    have hbdd_lo : BddBelow I := ⟨a₁, fun x hx ↦ (hI_sub I hI hx).1.1.le⟩
    have hbdd_hi : BddAbove I := ⟨a₂, fun x hx ↦ (hI_sub I hI hx).1.2.le⟩
    have hmem_Ioo : ∀ x ∈ I, sInf I < x ∧ x < sSup I := fun x hx ↦ by
      obtain ⟨l, r, hxlr, hlrI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopenI.isOpen.mem_nhds hx)
      have hl_mem : (l + x) / 2 ∈ I := hlrI ⟨by linarith [hxlr.1], by linarith [hxlr.1, hxlr.2]⟩
      have hr_mem : (x + r) / 2 ∈ I := hlrI ⟨by linarith [hxlr.1, hxlr.2], by linarith [hxlr.2]⟩
      exact ⟨lt_of_le_of_lt (csInf_le hbdd_lo hl_mem) (by linarith [hxlr.1]),
        lt_of_lt_of_le (by linarith [hxlr.2]) (le_csSup hbdd_hi hr_mem)⟩
    refine ⟨le_csInf ⟨x₀, hx₀⟩ fun x hx ↦ (hI_sub I hI hx).1.1.le,
      (hmem_Ioo x₀ hx₀).1.trans (hmem_Ioo x₀ hx₀).2,
      csSup_le ⟨x₀, hx₀⟩ fun x hx ↦ (hI_sub I hI hx).1.2.le,
      Set.Subset.antisymm (fun x hx ↦ hmem_Ioo x hx) fun x hx ↦ ?_⟩
    obtain ⟨y, hyI, hyx⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hx.1
    obtain ⟨z, hzI, hxz⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hx.2
    exact hopenI.ordConnected.out hyI hzI ⟨hyx.le, hxz.le⟩
  have hI_bdry : ∀ I ∈ 𝒞, (sInf I ∈ Set.Ioo a₁ a₂ → deriv b (sInf I) = 0) ∧
      (sSup I ∈ Set.Ioo a₁ a₂ → deriv b (sSup I) = 0) := by
    intro I hI
    obtain ⟨_, hlt, _, hI_eq⟩ := hI_props I hI
    let α₀ := sInf I
    let β₀ := sSup I
    have hI_eq' : I = Set.Ioo α₀ β₀ := hI_eq
    have hcl : closure I = Set.Icc α₀ β₀ := by rw [hI_eq', closure_Ioo hlt.ne]
    have hnot_mem : ∀ p ∈ closure I, p ∉ I → p ∉ U := by
      intro p hp_cl hp_notI hpU
      rw [← hunion_𝒞, Set.mem_sUnion] at hpU
      obtain ⟨J, hJ, hpJ⟩ := hpU
      have hne_inter : (J ∩ I).Nonempty := mem_closure_iff.mp hp_cl J (hmem_𝒞 J hJ).isOpen hpJ
      have hJI : J = I := by
        by_contra hne
        exact Set.not_nonempty_iff_eq_empty.mpr
          (Set.disjoint_iff_inter_eq_empty.mp (hdisj_𝒞 hJ hI hne)) hne_inter
      exact hp_notI (hJI ▸ hpJ)
    have hge_zero : ∀ p ∈ closure I, p ∈ Set.Ioo a₁ a₂ → 0 ≤ deriv b p := fun p hp_cl hp_Ioo ↦ by
      have : (𝓝[I] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp_cl
      exact ge_of_tendsto ((hdb_cont.continuousAt
        (Icc_mem_nhds hp_Ioo.1 hp_Ioo.2)).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hI_sub I hI hx).2.le)
    refine ⟨fun hinf_in ↦ ?_, fun hsup_in ↦ ?_⟩
    · have hcl_inf : α₀ ∈ closure I := hcl ▸ left_mem_Icc.mpr hlt.le
      have hnI : α₀ ∉ I := by rw [hI_eq']; exact fun h ↦ lt_irrefl _ h.1
      exact le_antisymm (not_lt.mp fun hp ↦ hnot_mem α₀ hcl_inf hnI ⟨hinf_in, hp⟩)
        (hge_zero α₀ hcl_inf hinf_in)
    · have hcl_sup : β₀ ∈ closure I := hcl ▸ right_mem_Icc.mpr hlt.le
      have hnI : β₀ ∉ I := by rw [hI_eq']; exact fun h ↦ lt_irrefl _ h.2
      exact le_antisymm (not_lt.mp fun hp ↦ hnot_mem β₀ hcl_sup hnI ⟨hsup_in, hp⟩)
        (hge_zero β₀ hcl_sup hsup_in)
  have : Countable 𝒞 := hcount.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat 𝒞
  let α : ℕ → ℝ := fun n ↦ if hn : ∃ c : 𝒞, f c = n then sInf hn.choose.1 else a₁
  let β : ℕ → ℝ := fun n ↦ if hn : ∃ c : 𝒞, f c = n then sSup hn.choose.1 else a₁
  have hbounds : ∀ n, a₁ ≤ α n ∧ α n ≤ β n ∧ β n ≤ a₂ := fun n ↦ by
    by_cases hn : ∃ c : 𝒞, f c = n
    · simp only [α, β, dite_eq_left hn]
      obtain ⟨h1, h2, h3, _⟩ := hI_props hn.choose.1 hn.choose.2
      exact ⟨h1, h2.le, h3⟩
    · simp only [α, β, dite_eq_right hn]; exact ⟨le_rfl, le_rfl, hab.le⟩
  have hIoo_eq : ∀ n, Set.Ioo (α n) (β n) =
      if hn : ∃ c : 𝒞, f c = n then hn.choose.1 else ∅ := fun n ↦ by
    by_cases hn : ∃ c : 𝒞, f c = n
    · simp only [α, β, dite_eq_left hn]; exact (hI_props hn.choose.1 hn.choose.2).2.2.2.symm
    · simp only [α, β, dite_eq_right hn, Set.Ioo_self]
  have hdisj : Pairwise (Disjoint on fun n ↦ Set.Ioo (α n) (β n)) := by
    intro m n hmn
    change Disjoint (Set.Ioo (α m) (β m)) (Set.Ioo (α n) (β n))
    rw [hIoo_eq m, hIoo_eq n]
    by_cases hm : ∃ c : 𝒞, f c = m
    · by_cases hn : ∃ c : 𝒞, f c = n
      · rw [dite_eq_left hm, dite_eq_left hn]
        refine hdisj_𝒞 hm.choose.2 hn.choose.2 fun heq ↦ hmn ?_
        rw [← hm.choose_spec, ← hn.choose_spec, Subtype.ext heq]
      · rw [dite_eq_right hn]; exact Set.disjoint_empty _
    · rw [dite_eq_right hm]; exact Set.empty_disjoint _
  have hunion : (⋃ n, Set.Ioo (α n) (β n)) = U := by
    ext x; rw [Set.mem_iUnion, ← hunion_𝒞, Set.mem_sUnion]; refine ⟨?_, ?_⟩
    · rintro ⟨n, hxn⟩; rw [hIoo_eq n] at hxn
      by_cases hn : ∃ c : 𝒞, f c = n
      · rw [dite_eq_left hn] at hxn; exact ⟨hn.choose.1, hn.choose.2, hxn⟩
      · rw [dite_eq_right hn] at hxn; exact False.elim hxn
    · rintro ⟨I, hI, hxI⟩
      let c : 𝒞 := ⟨I, hI⟩
      have hn : ∃ d : 𝒞, f d = f c := ⟨c, rfl⟩
      exact ⟨f c, by rw [hIoo_eq (f c), dite_eq_left hn, hf hn.choose_spec]; exact hxI⟩
  have hbdry : ∀ n, α n < β n →
      (α n ∈ Set.Ioo a₁ a₂ → deriv b (α n) = 0) ∧
      (β n ∈ Set.Ioo a₁ a₂ → deriv b (β n) = 0) := fun n hlt ↦ by
    by_cases hn : ∃ c : 𝒞, f c = n
    · simp only [α, β, dite_eq_left hn]; exact hI_bdry hn.choose.1 hn.choose.2
    · simp only [α, β, dite_eq_right hn] at hlt; exact False.elim (lt_irrefl _ hlt)
  obtain ⟨hsumm, htsum⟩ := posBottomVariation_eq_tsum_of_openInterval_partition hb_cont hb_diff
    (integrableOn_deriv_posSlopeSet_of_continuousOn hdb_cont) hbounds hdisj hunion
  exact ⟨α, β, hbounds, hdisj, hunion, hbdry, hsumm, htsum⟩

end Papers.arxiv_2510_03505
