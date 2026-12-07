module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06267.ODEFoundation
public import Papers.arxiv_2502_06267.Existence

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.LeftRightLim
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Benchmark Inflow Profiles, Jump-Set Computations, and Pointwise-Limit Counterexamples

This module formalizes the concrete periodic inflow examples and verifies under standard Lean
axioms that they genuinely inhabit `IsRegularData`, `IsPiecewiseRegularData`, and
`IsExistenceData`:

- Smooth cosine inflows `cosineInflow` ($c(t) = 1 - \tfrac{9}{10}\cos(2\pi t)$ with period $1$)
  and `cosineInflowUnitFreq` ($c(t) = 1 - \tfrac{9}{10}\cos(t)$ with period $2\pi$).
- Discontinuous $1$-periodic piecewise-affine and step inflows `sawtoothDownInflow`,
  `sawtoothUpInflow`, `stepInflow`, and `tentJumpInflow`, together with their exact upward and
  downward jump sets and atomic jump-mass logarithm $\tfrac{1}{2}\ln 3$.
- Explicit atomic sequences `atomRightApproachSeq` in `PeriodicStieltjes 1` whose pointwise
  limits lose right-continuity at $\tfrac{1}{2}$ (and at $0$ with positive right-hand limit at
  the origin), demonstrating why `PeriodicStieltjes.rightNormalize` is needed.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology

namespace Papers.arxiv_2502_06267

/-! ### Smooth cosine benchmark inflows -/

private lemma isRegularData_of_contDiff_unitWeight {T : ℝ} {c : ℝ → ℝ}
    (hT : 0 < T) (hper : Periodic c T) (hcd : ContDiff ℝ 1 c) (hpos : ∀ t, 0 < c t) :
    IsRegularData T c (fun _ ↦ 1) :=
  (isRegularData_iff T c (fun _ ↦ 1)).mpr
    ⟨hT, hper, fun _ ↦ rfl, hcd.contDiffOn.absolutelyContinuousOnInterval,
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval,
      ⟨∅, countable_empty, fun _ _ ↦ (hcd.differentiable one_ne_zero).differentiableAt,
        fun _ _ ↦ differentiableAt_const 1⟩, hpos, fun _ ↦ zero_lt_one⟩

/-- Smooth $1$-periodic cosine inflow $c(t) = 1 - \tfrac{9}{10}\cos(2\pi t)$. -/
def cosineInflow (t : ℝ) : ℝ := 1 - (9 / 10 : ℝ) * Real.cos (2 * Real.pi * t)

lemma cosineInflow_def :
    cosineInflow = fun t ↦ 1 - (9 / 10 : ℝ) * Real.cos (2 * Real.pi * t) := by rfl

@[simp] lemma cosineInflow_apply (t : ℝ) :
    cosineInflow t = 1 - (9 / 10 : ℝ) * Real.cos (2 * Real.pi * t) := by rfl

lemma cosineInflow_periodic : Periodic cosineInflow 1 := fun t ↦ by
  simp only [cosineInflow_apply]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

lemma cosineInflow_ge_one_tenth (t : ℝ) : (1 / 10 : ℝ) ≤ cosineInflow t := by
  have hcos := Real.cos_le_one (2 * Real.pi * t); simp only [cosineInflow_apply]; linarith

lemma cosineInflow_pos (t : ℝ) : 0 < cosineInflow t :=
  lt_of_lt_of_le (by norm_num) (cosineInflow_ge_one_tenth t)

lemma contDiff_cosineInflow {n : WithTop ℕ∞} : ContDiff ℝ n cosineInflow := by
  rw [cosineInflow_def]
  exact contDiff_const.sub
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- The $1$-periodic cosine inflow with unit weight satisfies the smooth regularity assumption. -/
theorem cosineInflow_isRegularData : IsRegularData 1 cosineInflow (fun _ ↦ 1) :=
  isRegularData_of_contDiff_unitWeight zero_lt_one cosineInflow_periodic
    contDiff_cosineInflow cosineInflow_pos

theorem cosineInflow_isExistenceData : IsExistenceData 1 cosineInflow (fun _ ↦ 1) :=
  cosineInflow_isRegularData.toIsExistenceData

theorem cosineInflow_isPiecewiseRegularData :
    IsPiecewiseRegularData 1 cosineInflow (fun _ ↦ 1) :=
  cosineInflow_isRegularData.toIsPiecewiseRegularData

/-- Smooth $2\pi$-periodic cosine inflow $c(t) = 1 - \tfrac{9}{10}\cos(t)$. -/
def cosineInflowUnitFreq (t : ℝ) : ℝ := 1 - (9 / 10 : ℝ) * Real.cos t

lemma cosineInflowUnitFreq_def :
    cosineInflowUnitFreq = fun t ↦ 1 - (9 / 10 : ℝ) * Real.cos t := by rfl

@[simp] lemma cosineInflowUnitFreq_apply (t : ℝ) :
    cosineInflowUnitFreq t = 1 - (9 / 10 : ℝ) * Real.cos t := by rfl

lemma cosineInflowUnitFreq_periodic : Periodic cosineInflowUnitFreq (2 * Real.pi) := fun t ↦ by
  simp only [cosineInflowUnitFreq_apply, Real.cos_add_two_pi]

lemma cosineInflowUnitFreq_pos (t : ℝ) : 0 < cosineInflowUnitFreq t := by
  have hcos := Real.cos_le_one t; simp only [cosineInflowUnitFreq_apply]; linarith

lemma contDiff_cosineInflowUnitFreq {n : WithTop ℕ∞} : ContDiff ℝ n cosineInflowUnitFreq := by
  rw [cosineInflowUnitFreq_def]; exact contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)

/-- The $2\pi$-periodic cosine inflow with unit weight satisfies the smooth regularity
assumption. -/
theorem cosineInflowUnitFreq_isRegularData :
    IsRegularData (2 * Real.pi) cosineInflowUnitFreq (fun _ ↦ 1) :=
  isRegularData_of_contDiff_unitWeight (by positivity) cosineInflowUnitFreq_periodic
    contDiff_cosineInflowUnitFreq cosineInflowUnitFreq_pos

theorem cosineInflowUnitFreq_isExistenceData :
    IsExistenceData (2 * Real.pi) cosineInflowUnitFreq (fun _ ↦ 1) :=
  cosineInflowUnitFreq_isRegularData.toIsExistenceData

theorem cosineInflowUnitFreq_isPiecewiseRegularData :
    IsPiecewiseRegularData (2 * Real.pi) cosineInflowUnitFreq (fun _ ↦ 1) :=
  cosineInflowUnitFreq_isRegularData.toIsPiecewiseRegularData

/-! ### Grid-affine infrastructure for $1$-periodic piecewise-regular inflows -/

private lemma costRatio_unitWeight (c : ℝ → ℝ) : costRatio c (fun _ ↦ 1) = c :=
  funext fun t ↦ by rw [costRatio_def, div_one]

private lemma mem_grid_cell {N : ℕ} (hN : 0 < (N : ℝ)) (t : ℝ) :
    t ∈ Ico ((⌊t * (N : ℝ)⌋ : ℝ) / N) (((⌊t * (N : ℝ)⌋ : ℝ) + 1) / N) :=
  ⟨(div_le_iff₀ hN).mpr (Int.floor_le (t * (N : ℝ))),
   (lt_div_iff₀ hN).mpr (Int.lt_floor_add_one (t * (N : ℝ)))⟩

private lemma fract_of_mem_grid_cell {N : ℕ} (hN : 0 < (N : ℝ)) {m k r : ℤ}
    (hm : m = (N : ℤ) * k + r) (hr0 : 0 ≤ r) (hrN : r < (N : ℤ))
    {t : ℝ} (ht : t ∈ Ico ((m : ℝ) / N) (((m : ℝ) + 1) / N)) :
    Int.fract t = t - k ∧ Int.fract t ∈ Ico ((r : ℝ) / N) (((r : ℝ) + 1) / N) := by
  have hm_cast : (m : ℝ) = (N : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hm
  have hr0_cast : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr1_cast : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hrN
  have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr
    ⟨le_trans (by rw [le_div_iff₀ hN, hm_cast]; linarith) ht.1,
     ht.2.trans_le (by rw [div_le_iff₀ hN, hm_cast]; linarith)⟩
  have hfr : Int.fract t = t - k := by
    have hsum := Int.fract_add_floor t; rw [hfl] at hsum; linarith
  exact ⟨hfr, by rw [hfr, div_le_iff₀ hN]; linarith [(div_le_iff₀ hN).mp ht.1, hm_cast],
    by rw [hfr, lt_div_iff₀ hN]; linarith [(lt_div_iff₀ hN).mp ht.2, hm_cast]⟩

private def IsGridAffine (N : ℕ) (A B : ℤ → ℝ) (c : ℝ → ℝ) : Prop :=
  0 < N ∧ Periodic c 1 ∧
    (∃ c_min > 0, ∃ c_max, ∀ t, c_min ≤ c t ∧ c t ≤ c_max) ∧
    (∀ (m : ℤ) {t : ℝ}, t ∈ Ico ((m : ℝ) / N) (((m : ℝ) + 1) / N) → c t = A m * t + B m)

private lemma IsGridAffine.N_pos {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) : 0 < N := h.1

private lemma IsGridAffine.periodic {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) : Periodic c 1 := h.2.1

private lemma IsGridAffine.exists_bounds {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) : ∃ c_min > 0, ∃ c_max, ∀ t, c_min ≤ c t ∧ c t ≤ c_max :=
  h.2.2.1

private lemma IsGridAffine.cell_eq {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) (m : ℤ) {t : ℝ}
    (ht : t ∈ Ico ((m : ℝ) / N) (((m : ℝ) + 1) / N)) : c t = A m * t + B m :=
  h.2.2.2 m ht

private lemma IsGridAffine.N_cast_pos {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) : 0 < (N : ℝ) := Nat.cast_pos.mpr h.N_pos

private lemma IsGridAffine.tendsto_right {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) (t : ℝ) : Tendsto c (𝓝[>] t) (𝓝 (c t)) := by
  have hN := h.N_cast_pos; let m : ℤ := ⌊t * (N : ℝ)⌋; have hm := mem_grid_cell hN t
  have hnhds : Ioo t (((m : ℝ) + 1) / N) ∈ 𝓝[>] t :=
    mem_nhdsWithin.mpr ⟨Iio (((m : ℝ) + 1) / N), isOpen_Iio, hm.2, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  rw [h.cell_eq m hm]
  exact ((((continuous_const.mul continuous_id).add
    continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ (h.cell_eq m ⟨hm.1.trans hs.1.le, hs.2⟩).symm)

private lemma IsGridAffine.rightLim_eq {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) (t : ℝ) : rightLim c t = c t :=
  rightLim_eq_of_tendsto (h.tendsto_right t)

private lemma IsGridAffine.tendsto_left_grid {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) (m : ℤ) :
    Tendsto c (𝓝[<] ((m : ℝ) / N)) (𝓝 (A (m - 1) * ((m : ℝ) / N) + B (m - 1))) := by
  have hN := h.N_cast_pos
  have hlt : (((m - 1 : ℤ) : ℝ) / N) < (m : ℝ) / N := by
    rw [div_lt_div_iff_of_pos_right hN]; push_cast; linarith
  exact ((((continuous_const.mul continuous_id).add
    continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hlt) fun s hs ↦
        (h.cell_eq (m - 1) ⟨hs.1.le, by convert hs.2 using 1; push_cast; ring⟩).symm)

private lemma IsGridAffine.limits_grid {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) (m : ℤ) :
    rightLim c ((m : ℝ) / N) = A m * ((m : ℝ) / N) + B m ∧
      leftLim c ((m : ℝ) / N) = A (m - 1) * ((m : ℝ) / N) + B (m - 1) := by
  have hN := h.N_cast_pos
  have hmem : (m : ℝ) / N ∈ Ico ((m : ℝ) / N) (((m : ℝ) + 1) / N) :=
    ⟨le_rfl, (div_lt_div_iff_of_pos_right hN).mpr (by linarith)⟩
  exact ⟨(h.rightLim_eq _).trans (h.cell_eq m hmem),
    leftLim_eq_of_tendsto (h.tendsto_left_grid m)⟩

private lemma IsGridAffine.off_grid {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) {t : ℝ} (ht : t ∉ Set.range (fun m : ℤ ↦ (m : ℝ) / N)) :
    Tendsto c (𝓝[<] t) (𝓝 (c t)) ∧ DifferentiableAt ℝ c t := by
  have hN := h.N_cast_pos; let m : ℤ := ⌊t * (N : ℝ)⌋; have hm := mem_grid_cell hN t
  have hlt : (m : ℝ) / N < t := lt_of_le_of_ne hm.1 (fun heq ↦ ht ⟨m, heq⟩)
  have hd : DifferentiableAt ℝ c t :=
    ((differentiableAt_id.const_mul (A m)).add
      (differentiableAt_const (B m))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt hm.2) fun s hs ↦ h.cell_eq m ⟨hs.1.le, hs.2⟩)
  exact ⟨hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hd⟩

private lemma IsGridAffine.ac_single {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) {m : ℤ} {u v : ℝ} (huv : u ≤ v)
    (hu : (m : ℝ) / N ≤ u) (hv : v ≤ ((m : ℝ) + 1) / N) (hcv : ContinuousAt c v) :
    AbsolutelyContinuousOnInterval c u v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact AbsolutelyContinuousOnInterval.rfl
  · refine AbsolutelyContinuousOnInterval.congr (f := fun t ↦ A m * t + B m)
      (((contDiff_const.mul contDiff_id).add
        contDiff_const).contDiffOn.absolutelyContinuousOnInterval) fun t ht ↦ ?_
    rw [uIcc_of_le huv] at ht
    rcases eq_or_lt_of_le ht.2 with rfl | htv
    · exact tendsto_nhds_unique (((((continuous_const.mul continuous_id).add
        continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hlt) fun s hs ↦
          (h.cell_eq m ⟨hu.trans hs.1.le, hs.2.trans_le hv⟩).symm))
        (hcv.tendsto.mono_left nhdsWithin_le_nhds)
    · exact (h.cell_eq m ⟨hu.trans ht.1, htv.trans_le hv⟩).symm

private lemma IsGridAffine.ac_cells {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) :
    ∀ (k : ℕ) {a b : ℝ}, a ≤ b → ⌊b * (N : ℝ)⌋ - ⌊a * (N : ℝ)⌋ ≤ (k : ℤ) →
      (∀ x ∈ Icc a b, ContinuousAt c x) → AbsolutelyContinuousOnInterval c a b
  | 0, a, b, hab, hk, hcont => by
    have hN := h.N_cast_pos
    have hmono := Int.floor_mono (mul_le_mul_of_nonneg_right hab hN.le)
    have heq_fl : ⌊b * (N : ℝ)⌋ = ⌊a * (N : ℝ)⌋ := by omega
    have hb : b ≤ ((⌊a * (N : ℝ)⌋ : ℝ) + 1) / N := by
      have hlt := (mem_grid_cell hN b).2; rw [heq_fl] at hlt; exact hlt.le
    exact h.ac_single hab (mem_grid_cell hN a).1 hb (hcont b ⟨hab, le_rfl⟩)
  | k + 1, a, b, hab, hk, hcont => by
    have hN := h.N_cast_pos
    by_cases hle : ⌊b * (N : ℝ)⌋ - ⌊a * (N : ℝ)⌋ ≤ (k : ℤ)
    · exact h.ac_cells k hab hle hcont
    · let m : ℤ := ⌊a * (N : ℝ)⌋; let mid : ℝ := ((m : ℝ) + 1) / N
      have ha_mid : a ≤ mid := (mem_grid_cell hN a).2.le
      have hm1_le : m + 1 ≤ ⌊b * (N : ℝ)⌋ := by omega
      have hmid_b : mid ≤ b := (div_le_iff₀ hN).mpr <|
        (show ((m : ℝ) + 1) ≤ (⌊b * (N : ℝ)⌋ : ℝ) by exact_mod_cast hm1_le).trans
          (Int.floor_le (b * (N : ℝ)))
      have hfl_mid : ⌊mid * (N : ℝ)⌋ = m + 1 := by
        rw [show mid * (N : ℝ) = ((m + 1 : ℤ) : ℝ) by
          dsimp only [mid]; rw [div_mul_cancel₀ _ hN.ne']; push_cast; ring, Int.floor_intCast]
      exact (h.ac_single ha_mid (mem_grid_cell hN a).1 le_rfl
        (hcont mid ⟨ha_mid, hmid_b⟩)).trans
        (h.ac_cells k hmid_b (by rw [hfl_mid]; omega)
          (fun x hx ↦ hcont x ⟨ha_mid.trans hx.1, hx.2⟩))

private lemma IsGridAffine.toIsExistenceData {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) : IsExistenceData 1 c (fun _ ↦ 1) := by
  have hN := h.N_cast_pos; obtain ⟨c_min, hc_min, c_max, hbd⟩ := h.exists_bounds
  have hfl_meas : Measurable (fun t : ℝ ↦ ⌊t * (N : ℝ)⌋) :=
    Int.measurable_floor.comp (measurable_id.mul_const (N : ℝ))
  have hc_meas : Measurable c := by
    rw [show c = fun t ↦ A ⌊t * (N : ℝ)⌋ * t + B ⌊t * (N : ℝ)⌋ from
      funext fun t ↦ h.cell_eq ⌊t * (N : ℝ)⌋ (mem_grid_cell hN t)]
    exact (((measurable_of_countable A).comp hfl_meas).mul measurable_id).add
      ((measurable_of_countable B).comp hfl_meas)
  have hc_pos : ∀ t, 0 < c t := fun t ↦ hc_min.trans_le (hbd t).1
  have hc_int : IntervalIntegrable c volume 0 1 := by
    rw [intervalIntegrable_iff]
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (uIoc 0 1) volume :=
      intervalIntegrable_iff.mp intervalIntegrable_const
    have h2 : IntegrableOn (fun t ↦ 1 * c t) (uIoc 0 1) volume :=
      h1.mul_bdd hc_meas.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hc_pos t).le]; exact (hbd t).2)
    simpa only [one_mul] using h2
  exact (isExistenceData_iff 1 c (fun _ ↦ 1)).mpr
    ⟨zero_lt_one, h.periodic, fun _ ↦ rfl, hc_int, intervalIntegrable_const,
      Eventually.of_forall (fun t ↦ (hc_pos t).le), Eventually.of_forall (fun _ ↦ zero_le_one),
      fun hc0 ↦ let ⟨t, ht⟩ := hc0.exists; (hc_pos t).ne' ht,
      fun hw0 ↦ let ⟨_, ht⟩ := hw0.exists; one_ne_zero ht, Or.inl (Eventually.of_forall hc_pos)⟩

private lemma IsGridAffine.toIsPiecewiseRegularData {N : ℕ} {A B : ℤ → ℝ} {c : ℝ → ℝ}
    (h : IsGridAffine N A B c) : IsPiecewiseRegularData 1 c (fun _ ↦ 1) := by
  have hN := h.N_cast_pos; obtain ⟨c_min, hc_min, _, hbd⟩ := h.exists_bounds
  have hc_pos : ∀ t, 0 < c t := fun t ↦ hc_min.trans_le (hbd t).1
  let S : Set ℝ := Set.range (fun m : ℤ ↦ (m : ℝ) / N)
  have hL_all : ∀ t : ℝ, ∃ cL > 0, Tendsto c (𝓝[<] t) (𝓝 cL) := fun t ↦ by
    by_cases htS : t ∈ S
    · rcases htS with ⟨m, rfl⟩
      exact ⟨_, hc_min.trans_le (ge_of_tendsto (h.tendsto_left_grid m)
        (Eventually.of_forall fun s ↦ (hbd s).1)), h.tendsto_left_grid m⟩
    · exact ⟨c t, hc_pos t, (h.off_grid htS).1⟩
  have hD_sub : jumpDiscontinuitySet c (fun _ ↦ 1) ⊆ S := fun t htD ↦ by
    by_contra htS
    rw [mem_jumpDiscontinuitySet_iff, costRatio_unitWeight, h.rightLim_eq t,
      leftLim_eq_of_tendsto (h.off_grid htS).1] at htD
    exact htD rfl
  have hfin : (jumpDiscontinuitySet c (fun _ ↦ 1) ∩ Ico 0 1).Finite := by
    refine (Set.finite_range (fun i : Fin N ↦ (i.1 : ℝ) / N)).subset fun t ht ↦ ?_
    obtain ⟨m, rfl⟩ := hD_sub ht.1
    have hm0 : 0 ≤ (m : ℝ) := by linarith [(le_div_iff₀ hN).mp ht.2.1]
    have hm0_z : 0 ≤ m := by exact_mod_cast hm0
    have hmN_z : m < (N : ℤ) := by exact_mod_cast (div_lt_one hN).mp ht.2.2
    refine ⟨⟨m.toNat, by omega⟩, ?_⟩
    dsimp only; rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0_z]
  refine (isPiecewiseRegularData_iff 1 c (fun _ ↦ 1)).mpr
    ⟨h.toIsExistenceData, fun t ↦ ⟨⟨c t, hc_pos t, h.tendsto_right t⟩,
      hL_all t, ⟨1, zero_lt_one, tendsto_const_nhds⟩, ⟨1, zero_lt_one, tendsto_const_nhds⟩⟩,
      hfin, ⟨S, Set.countable_range _, fun a b hab hsub ↦ ?_⟩⟩
  have hcont : ∀ x ∈ Icc a b, ContinuousAt c x := fun x hx ↦ by
    have hxD : x ∉ jumpDiscontinuitySet c (fun _ ↦ 1) := hsub hx
    rw [mem_jumpDiscontinuitySet_iff, costRatio_unitWeight, not_not, h.rightLim_eq x] at hxD
    obtain ⟨cL, _, hcL⟩ := hL_all x
    rw [show cL = c x from (leftLim_eq_of_tendsto hcL).symm.trans hxD.symm] at hcL
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨continuousWithinAt_Iio_iff_Iic.mp hcL,
       continuousWithinAt_Ioi_iff_Ici.mp (h.tendsto_right x)⟩
  exact ⟨h.ac_cells (⌊b * (N : ℝ)⌋ - ⌊a * (N : ℝ)⌋).toNat hab (by omega) hcont,
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval, fun t ht ↦
      ⟨(h.off_grid ht.2).2, differentiableAt_const 1⟩⟩

private lemma div_two_eq_half_iff (m : ℤ) :
    (∃ k : ℤ, (m : ℝ) / (2 : ℕ) = (1 / 2 : ℝ) + k) ↔ m % 2 = 1 :=
  ⟨fun ⟨k, hk⟩ ↦ by
    have hz : m = 2 * k + 1 := by
      exact_mod_cast (show (m : ℝ) = ((2 * k + 1 : ℤ) : ℝ) by push_cast at hk ⊢; linarith)
    omega,
   fun hm ↦ ⟨m / 2, by
    have hr : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + 1 := by
      exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
    push_cast; linarith⟩⟩

private lemma div_four_eq_offset_iff {r : ℤ} (hr : r = 1 ∨ r = 3) (m : ℤ) :
    (∃ k : ℤ, (m : ℝ) / (4 : ℕ) = (r : ℝ) / 4 + k) ↔ m % 4 = r :=
  ⟨fun ⟨k, hk⟩ ↦ by
    have hz : m = 4 * k + r := by
      exact_mod_cast (show (m : ℝ) = ((4 * k + r : ℤ) : ℝ) by push_cast at hk ⊢; linarith)
    omega,
   fun hm ↦ ⟨m / 4, by
    have hr_eq : (m : ℝ) = 4 * ((m / 4 : ℤ) : ℝ) + (r : ℝ) := by
      exact_mod_cast (show m = 4 * (m / 4) + r by omega)
    push_cast; linarith⟩⟩

/-! ### Shared helper for $1$-periodic two-branch `Int.fract` inflows -/

private def twoBranchFract (a₁ b₁ a₂ b₂ t : ℝ) : ℝ :=
  if Int.fract t < (1 / 2 : ℝ) then a₁ * Int.fract t + b₁ else a₂ * Int.fract t + b₂

private lemma twoBranchFract_gridAffine {a₁ b₁ a₂ b₂ c_min c_max : ℝ} (hc_min : 0 < c_min)
    (hbd : ∀ s ∈ Ico (0 : ℝ) 1,
      c_min ≤ (if s < (1 / 2 : ℝ) then a₁ * s + b₁ else a₂ * s + b₂) ∧
      (if s < (1 / 2 : ℝ) then a₁ * s + b₁ else a₂ * s + b₂) ≤ c_max) :
    IsGridAffine 2 (fun m ↦ if m % 2 = 0 then a₁ else a₂)
      (fun m ↦ if m % 2 = 0 then b₁ - a₁ * (m / 2 : ℤ) else b₂ - a₂ * (m / 2 : ℤ))
      (twoBranchFract a₁ b₁ a₂ b₂) :=
  ⟨by decide, fun t ↦ by simp only [twoBranchFract, Int.fract_add_one],
   ⟨c_min, hc_min, c_max, fun t ↦ hbd (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩⟩,
   fun m {t} ht ↦ by
    have hm : m = 2 * (m / 2) + m % 2 ∧ (m % 2 = 0 ∨ m % 2 = 1) := by omega
    rcases hm with ⟨hm_eq, hmod | hmod⟩
    · obtain ⟨hfr, _, hfr_lt⟩ := fract_of_mem_grid_cell (N := 2) (by norm_num)
        hm_eq (by omega) (by omega) ht
      have hlt : Int.fract t < (1 / 2 : ℝ) := by simpa [hmod] using hfr_lt
      rw [twoBranchFract, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hfr]
      simp only [hmod, ↓reduceIte]; ring
    · obtain ⟨hfr, hfr_ge, _⟩ := fract_of_mem_grid_cell (N := 2) (by norm_num)
        hm_eq (by omega) (by omega) ht
      have hge : ¬ Int.fract t < (1 / 2 : ℝ) := not_lt.mpr (by simpa [hmod] using hfr_ge)
      have hne : m % 2 ≠ 0 := by omega
      rw [twoBranchFract, ite_eq_right_iff.mpr (fun h ↦ absurd h hge), hfr]
      simp only [hne, ↓reduceIte]; ring⟩

private lemma twoBranchFract_limits_grid {a₁ b₁ a₂ b₂ : ℝ}
    (hsp : IsGridAffine 2 (fun m ↦ if m % 2 = 0 then a₁ else a₂)
      (fun m ↦ if m % 2 = 0 then b₁ - a₁ * (m / 2 : ℤ) else b₂ - a₂ * (m / 2 : ℤ))
      (twoBranchFract a₁ b₁ a₂ b₂)) (m : ℤ) :
    rightLim (twoBranchFract a₁ b₁ a₂ b₂) ((m : ℝ) / (2 : ℕ)) =
        (if m % 2 = 0 then b₁ else a₂ * (1 / 2) + b₂) ∧
      leftLim (twoBranchFract a₁ b₁ a₂ b₂) ((m : ℝ) / (2 : ℕ)) =
        (if m % 2 = 0 then a₂ + b₂ else a₁ * (1 / 2) + b₁) := by
  obtain ⟨hR0, hL0⟩ := hsp.limits_grid m
  let k : ℤ := m / 2; have hk_div : m / 2 = k := rfl
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  refine ⟨hR0.trans ?_, hL0.trans ?_⟩
  · rcases hm with h0 | h1
    · have hk : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show m = 2 * k by omega)
      simp only [h0, hk_div, ↓reduceIte]; rw [hk]; push_cast; ring
    · have hk : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (show m = 2 * k + 1 by omega)
      have hne : m % 2 ≠ 0 := by omega
      simp only [hne, hk_div, ↓reduceIte]; rw [hk]; push_cast; ring
  · rcases hm with h0 | h1
    · have hk : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show m = 2 * k by omega)
      have hm1 : (m - 1) % 2 ≠ 0 ∧ (m - 1) / 2 = k - 1 := by omega
      simp only [h0, hm1.1, hm1.2, ↓reduceIte]; rw [hk]; push_cast; ring
    · have hk : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (show m = 2 * k + 1 by omega)
      have hne : m % 2 ≠ 0 := by omega
      have hm1 : (m - 1) % 2 = 0 ∧ (m - 1) / 2 = k := by omega
      simp only [hne, hm1.1, hm1.2, ↓reduceIte]; rw [hk]; push_cast; ring

private lemma twoBranchFract_jumps {a₁ b₁ a₂ b₂ : ℝ}
    (hsp : IsGridAffine 2 (fun m ↦ if m % 2 = 0 then a₁ else a₂)
      (fun m ↦ if m % 2 = 0 then b₁ - a₁ * (m / 2 : ℤ) else b₂ - a₂ * (m / 2 : ℤ))
      (twoBranchFract a₁ b₁ a₂ b₂)) (h0 : b₁ = a₂ + b₂) :
    upwardJumps (twoBranchFract a₁ b₁ a₂ b₂) (fun _ ↦ 1) =
        (if a₁ * (1 / 2) + b₁ < a₂ * (1 / 2) + b₂ then
          {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} else ∅) ∧
      downwardJumps (twoBranchFract a₁ b₁ a₂ b₂) (fun _ ↦ 1) =
        (if a₂ * (1 / 2) + b₂ < a₁ * (1 / 2) + b₁ then
          {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} else ∅) := by
  let c := twoBranchFract a₁ b₁ a₂ b₂
  have hiff : ∀ t : ℝ,
      (leftLim c t < rightLim c t ↔
        (a₁ * (1 / 2) + b₁ < a₂ * (1 / 2) + b₂ ∧ ∃ k : ℤ, t = (1 / 2 : ℝ) + k)) ∧
      (rightLim c t < leftLim c t ↔
        (a₂ * (1 / 2) + b₂ < a₁ * (1 / 2) + b₁ ∧ ∃ k : ℤ, t = (1 / 2 : ℝ) + k)) := fun t ↦ by
    by_cases htS : t ∈ Set.range (fun m : ℤ ↦ (m : ℝ) / (2 : ℕ))
    · rcases htS with ⟨m, rfl⟩
      obtain ⟨hR, hL⟩ := twoBranchFract_limits_grid hsp m
      rw [hR, hL, div_two_eq_half_iff]
      have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hm with hm0 | hm1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h), ← h0]
        exact ⟨⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ by omega⟩,
          ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ by omega⟩⟩
      · have hne : m % 2 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        exact ⟨⟨fun h ↦ ⟨h, hm1⟩, fun h ↦ h.1⟩, ⟨fun h ↦ ⟨h, hm1⟩, fun h ↦ h.1⟩⟩
    · have hnot : ¬ ∃ k : ℤ, t = (1 / 2 : ℝ) + k := by
        rintro ⟨k, rfl⟩; exact htS ⟨2 * k + 1, by push_cast; ring⟩
      rw [hsp.rightLim_eq t, leftLim_eq_of_tendsto (hsp.off_grid htS).1]
      exact ⟨⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h.2 hnot⟩,
        ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h.2 hnot⟩⟩
  refine ⟨Set.ext fun t ↦ ?_, Set.ext fun t ↦ ?_⟩
  · rw [mem_upwardJumps_iff, costRatio_unitWeight, (hiff t).1]
    split_ifs with hlt
    · exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt, h⟩⟩
    · exact ⟨fun h ↦ absurd h.1 hlt, False.elim⟩
  · rw [mem_downwardJumps_iff, costRatio_unitWeight, (hiff t).2]
    split_ifs with hlt
    · exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt, h⟩⟩
    · exact ⟨fun h ↦ absurd h.1 hlt, False.elim⟩

/-! ### Sawtooth downward-jump inflow -/

/-- Increasing $1$-periodic sawtooth inflow taking values $s + 1$ for
$s = \{t\} \in [0, \tfrac{1}{2})$ and $s$ for $s = \{t\} \in [\tfrac{1}{2}, 1)$. -/
def sawtoothDownInflow (t : ℝ) : ℝ :=
  let s := Int.fract t; if s < (1 / 2 : ℝ) then s + 1 else s

lemma sawtoothDownInflow_def :
    sawtoothDownInflow = fun t ↦
      let s := Int.fract t; if s < (1 / 2 : ℝ) then s + 1 else s := by rfl

@[simp] lemma sawtoothDownInflow_apply (t : ℝ) :
    sawtoothDownInflow t =
      if Int.fract t < (1 / 2 : ℝ) then Int.fract t + 1 else Int.fract t := by rfl

private lemma sawtoothDownInflow_eq_twoBranch :
    sawtoothDownInflow = twoBranchFract 1 1 1 0 :=
  funext fun t ↦ by simp [sawtoothDownInflow_apply, twoBranchFract]

private lemma sawtoothDown_gridAffine :
    IsGridAffine 2 (fun m ↦ if m % 2 = 0 then 1 else 1)
      (fun m ↦ if m % 2 = 0 then 1 - 1 * (m / 2 : ℤ) else 0 - 1 * (m / 2 : ℤ))
      (twoBranchFract 1 1 1 0) :=
  twoBranchFract_gridAffine (c_min := 1 / 2) (c_max := 3 / 2) (by norm_num) fun _ hs ↦ by
    split_ifs <;> constructor <;> linarith [hs.1, hs.2]

lemma sawtoothDownInflow_of_mem_Ico_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) :
    sawtoothDownInflow t = t + 1 := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [sawtoothDownInflow_apply, hfr, ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]

lemma sawtoothDownInflow_of_mem_Ico_right {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    sawtoothDownInflow t = t := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨le_trans (by norm_num) ht.1, ht.2⟩
  rw [sawtoothDownInflow_apply, hfr, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.1))]

lemma sawtoothDownInflow_periodic : Periodic sawtoothDownInflow 1 := by
  rw [sawtoothDownInflow_eq_twoBranch]; exact sawtoothDown_gridAffine.periodic

/-- The downward-jump sawtooth inflow with unit weight satisfies the piecewise-regular data
assumption. -/
theorem sawtoothDownInflow_isPiecewiseRegularData :
    IsPiecewiseRegularData 1 sawtoothDownInflow (fun _ ↦ 1) := by
  rw [sawtoothDownInflow_eq_twoBranch]; exact sawtoothDown_gridAffine.toIsPiecewiseRegularData

theorem sawtoothDownInflow_isExistenceData :
    IsExistenceData 1 sawtoothDownInflow (fun _ ↦ 1) :=
  sawtoothDownInflow_isPiecewiseRegularData.toIsExistenceData

theorem upwardJumps_sawtoothDownInflow :
    upwardJumps sawtoothDownInflow (fun _ ↦ 1) = ∅ := by
  rw [sawtoothDownInflow_eq_twoBranch,
    (twoBranchFract_jumps sawtoothDown_gridAffine (by norm_num)).1]
  norm_num

theorem downwardJumps_sawtoothDownInflow :
    downwardJumps sawtoothDownInflow (fun _ ↦ 1) = {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} := by
  rw [sawtoothDownInflow_eq_twoBranch,
    (twoBranchFract_jumps sawtoothDown_gridAffine (by norm_num)).2]
  norm_num

theorem jumpDiscontinuitySet_sawtoothDownInflow :
    jumpDiscontinuitySet sawtoothDownInflow (fun _ ↦ 1) =
      {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} := by
  rw [jumpDiscontinuitySet_eq_union, upwardJumps_sawtoothDownInflow,
    downwardJumps_sawtoothDownInflow, empty_union]

/-- Exact logarithmic jump-size value $\tfrac{1}{2}\ln(\varphi(\tfrac{1}{2}-) /
\varphi(\tfrac{1}{2}+)) = \tfrac{1}{2}\ln 3$ for the downward-jump sawtooth inflow. -/
theorem sawtoothDownInflow_jump_log :
    (1 / 2 : ℝ) *
        Real.log (leftLim (costRatio sawtoothDownInflow (fun _ ↦ 1)) (1 / 2) /
          rightLim (costRatio sawtoothDownInflow (fun _ ↦ 1)) (1 / 2)) =
      (1 / 2 : ℝ) * Real.log 3 := by
  rw [costRatio_unitWeight, sawtoothDownInflow_eq_twoBranch]
  obtain ⟨hR, hL⟩ := twoBranchFract_limits_grid sawtoothDown_gridAffine 1
  have hhalf : ((1 : ℤ) : ℝ) / (2 : ℕ) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf] at hR hL; rw [hL, hR]; norm_num

lemma sawtoothDownInflow_strictMonoOn_left :
    StrictMonoOn sawtoothDownInflow (Ioo (0 : ℝ) (1 / 2)) := fun _ hx _ hy hxy ↦ by
  rw [sawtoothDownInflow_of_mem_Ico_left ⟨hx.1.le, hx.2⟩,
    sawtoothDownInflow_of_mem_Ico_left ⟨hy.1.le, hy.2⟩]; linarith

lemma sawtoothDownInflow_strictMonoOn_right :
    StrictMonoOn sawtoothDownInflow (Ioo (1 / 2 : ℝ) 1) := fun _ hx _ hy hxy ↦ by
  rw [sawtoothDownInflow_of_mem_Ico_right ⟨hx.1.le, hx.2⟩,
    sawtoothDownInflow_of_mem_Ico_right ⟨hy.1.le, hy.2⟩]; exact hxy

lemma sawtoothDownInflow_rightLim_lt_leftLim_half :
    rightLim sawtoothDownInflow (1 / 2) < leftLim sawtoothDownInflow (1 / 2) := by
  have hmem : (1 / 2 : ℝ) ∈ downwardJumps sawtoothDownInflow (fun _ ↦ 1) := by
    rw [downwardJumps_sawtoothDownInflow]; exact ⟨0, by simp⟩
  rwa [mem_downwardJumps_iff, costRatio_unitWeight] at hmem

/-! ### Sawtooth upward-jump inflow -/

/-- Decreasing $1$-periodic sawtooth inflow taking values $1 - s$ for
$s = \{t\} \in [0, \tfrac{1}{2})$ and $2 - s$ for $s = \{t\} \in [\tfrac{1}{2}, 1)$. -/
def sawtoothUpInflow (t : ℝ) : ℝ :=
  let s := Int.fract t; if s < (1 / 2 : ℝ) then 1 - s else 2 - s

lemma sawtoothUpInflow_def :
    sawtoothUpInflow = fun t ↦
      let s := Int.fract t; if s < (1 / 2 : ℝ) then 1 - s else 2 - s := by rfl

@[simp] lemma sawtoothUpInflow_apply (t : ℝ) :
    sawtoothUpInflow t =
      if Int.fract t < (1 / 2 : ℝ) then 1 - Int.fract t else 2 - Int.fract t := by rfl

private lemma sawtoothUpInflow_eq_twoBranch :
    sawtoothUpInflow = twoBranchFract (-1) 1 (-1) 2 := by
  ext t; simp only [sawtoothUpInflow_apply, twoBranchFract]; split_ifs <;> ring

private lemma sawtoothUp_gridAffine :
    IsGridAffine 2 (fun m ↦ if m % 2 = 0 then -1 else -1)
      (fun m ↦ if m % 2 = 0 then 1 - -1 * (m / 2 : ℤ) else 2 - -1 * (m / 2 : ℤ))
      (twoBranchFract (-1) 1 (-1) 2) :=
  twoBranchFract_gridAffine (c_min := 1 / 2) (c_max := 3 / 2) (by norm_num) fun _ hs ↦ by
    split_ifs <;> constructor <;> linarith [hs.1, hs.2]

lemma sawtoothUpInflow_of_mem_Ico_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) :
    sawtoothUpInflow t = 1 - t := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [sawtoothUpInflow_apply, hfr, ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]

lemma sawtoothUpInflow_of_mem_Ico_right {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    sawtoothUpInflow t = 2 - t := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨le_trans (by norm_num) ht.1, ht.2⟩
  rw [sawtoothUpInflow_apply, hfr, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.1))]

lemma sawtoothUpInflow_periodic : Periodic sawtoothUpInflow 1 := by
  rw [sawtoothUpInflow_eq_twoBranch]; exact sawtoothUp_gridAffine.periodic

/-- The upward-jump sawtooth inflow with unit weight satisfies the piecewise-regular data
assumption. -/
theorem sawtoothUpInflow_isPiecewiseRegularData :
    IsPiecewiseRegularData 1 sawtoothUpInflow (fun _ ↦ 1) := by
  rw [sawtoothUpInflow_eq_twoBranch]; exact sawtoothUp_gridAffine.toIsPiecewiseRegularData

theorem sawtoothUpInflow_isExistenceData :
    IsExistenceData 1 sawtoothUpInflow (fun _ ↦ 1) :=
  sawtoothUpInflow_isPiecewiseRegularData.toIsExistenceData

theorem upwardJumps_sawtoothUpInflow :
    upwardJumps sawtoothUpInflow (fun _ ↦ 1) = {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} := by
  rw [sawtoothUpInflow_eq_twoBranch, (twoBranchFract_jumps sawtoothUp_gridAffine (by norm_num)).1]
  norm_num

theorem downwardJumps_sawtoothUpInflow :
    downwardJumps sawtoothUpInflow (fun _ ↦ 1) = ∅ := by
  rw [sawtoothUpInflow_eq_twoBranch, (twoBranchFract_jumps sawtoothUp_gridAffine (by norm_num)).2]
  norm_num

theorem jumpDiscontinuitySet_sawtoothUpInflow :
    jumpDiscontinuitySet sawtoothUpInflow (fun _ ↦ 1) =
      {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} := by
  rw [jumpDiscontinuitySet_eq_union, upwardJumps_sawtoothUpInflow,
    downwardJumps_sawtoothUpInflow, union_empty]

/-! ### Three-regime step inflow -/

/-- $1$-periodic piecewise-constant step inflow taking values $\tfrac{1}{4}$ on $[0, \tfrac{1}{4})
\cup [\tfrac{3}{4}, 1)$ and $\tfrac{7}{4}$ on $[\tfrac{1}{4}, \tfrac{3}{4})$. -/
def stepInflow (t : ℝ) : ℝ :=
  let s := Int.fract t
  if s < (1 / 4 : ℝ) then (1 / 4 : ℝ) else if s < (3 / 4 : ℝ) then (7 / 4 : ℝ) else (1 / 4 : ℝ)

lemma stepInflow_def :
    stepInflow = fun t ↦
      let s := Int.fract t
      if s < (1 / 4 : ℝ) then (1 / 4 : ℝ)
      else if s < (3 / 4 : ℝ) then (7 / 4 : ℝ) else (1 / 4 : ℝ) := by rfl

@[simp] lemma stepInflow_apply (t : ℝ) :
    stepInflow t =
      if Int.fract t < (1 / 4 : ℝ) then (1 / 4 : ℝ)
      else if Int.fract t < (3 / 4 : ℝ) then (7 / 4 : ℝ) else (1 / 4 : ℝ) := by rfl

lemma stepInflow_of_mem_Ico_first {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 4)) :
    stepInflow t = 1 / 4 := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [stepInflow_apply, hfr]; split_ifs <;> linarith [ht.2]

lemma stepInflow_of_mem_Ico_mid {t : ℝ} (ht : t ∈ Ico (1 / 4 : ℝ) (3 / 4)) :
    stepInflow t = 7 / 4 := by
  have hfr : Int.fract t = t :=
    Int.fract_eq_self.mpr ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩
  rw [stepInflow_apply, hfr]; split_ifs <;> linarith [ht.1, ht.2]

lemma stepInflow_of_mem_Ico_last {t : ℝ} (ht : t ∈ Ico (3 / 4 : ℝ) 1) :
    stepInflow t = 1 / 4 := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨le_trans (by norm_num) ht.1, ht.2⟩
  rw [stepInflow_apply, hfr]; split_ifs <;> linarith [ht.1]

lemma stepInflow_periodic : Periodic stepInflow 1 := fun t ↦ by
  simp only [stepInflow_apply, Int.fract_add_one]

private def stepCellVal (m : ℤ) : ℝ :=
  if m % 4 = 1 ∨ m % 4 = 2 then (7 / 4 : ℝ) else (1 / 4 : ℝ)

private lemma stepInflow_gridAffine : IsGridAffine 4 (fun _ ↦ 0) stepCellVal stepInflow :=
  ⟨by decide, stepInflow_periodic, ⟨1 / 4, by norm_num, 7 / 4, fun t ↦ by
    simp only [stepInflow_apply]; split_ifs <;> norm_num⟩, fun m {t} ht ↦ by
    have hm : m = 4 * (m / 4) + m % 4 ∧
        (m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) := by omega
    rcases hm with ⟨hm_eq, hmod⟩
    obtain ⟨_, hfr_ge, hfr_lt⟩ := fract_of_mem_grid_cell (N := 4) (by norm_num)
      hm_eq (by omega) (by omega) ht
    rw [stepInflow_apply, stepCellVal, zero_mul, zero_add]
    rcases hmod with h0 | h1 | h2 | h3
    · have hno : ¬ (m % 4 = 1 ∨ m % 4 = 2) := by omega
      rw [h0] at hfr_lt; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
      split_ifs <;> norm_num at hfr_lt <;> linarith
    · have hyes : m % 4 = 1 ∨ m % 4 = 2 := Or.inl h1
      rw [h1] at hfr_ge hfr_lt; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyes h)]
      split_ifs <;> norm_num at hfr_ge hfr_lt <;> linarith
    · have hyes : m % 4 = 1 ∨ m % 4 = 2 := Or.inr h2
      rw [h2] at hfr_ge hfr_lt; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyes h)]
      split_ifs <;> norm_num at hfr_ge hfr_lt <;> linarith
    · have hno : ¬ (m % 4 = 1 ∨ m % 4 = 2) := by omega
      rw [h3] at hfr_ge; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
      split_ifs <;> norm_num at hfr_ge <;> linarith⟩

/-- The three-regime step inflow with unit weight satisfies the piecewise-regular data
assumption. -/
theorem stepInflow_isPiecewiseRegularData :
    IsPiecewiseRegularData 1 stepInflow (fun _ ↦ 1) :=
  stepInflow_gridAffine.toIsPiecewiseRegularData

theorem stepInflow_isExistenceData : IsExistenceData 1 stepInflow (fun _ ↦ 1) :=
  stepInflow_isPiecewiseRegularData.toIsExistenceData

private lemma stepInflow_jump_iff (t : ℝ) :
    (leftLim stepInflow t < rightLim stepInflow t ↔ ∃ k : ℤ, t = (1 / 4 : ℝ) + k) ∧
      (rightLim stepInflow t < leftLim stepInflow t ↔ ∃ k : ℤ, t = (3 / 4 : ℝ) + k) := by
  by_cases htS : t ∈ Set.range (fun m : ℤ ↦ (m : ℝ) / (4 : ℕ))
  · rcases htS with ⟨m, rfl⟩
    obtain ⟨hR, hL⟩ := stepInflow_gridAffine.limits_grid m
    simp only [zero_mul, zero_add] at hR hL
    have hq1 : (∃ k : ℤ, (m : ℝ) / (4 : ℕ) = (1 / 4 : ℝ) + k) ↔ m % 4 = 1 := by
      simpa using div_four_eq_offset_iff (r := 1) (Or.inl rfl) m
    have hq3 : (∃ k : ℤ, (m : ℝ) / (4 : ℕ) = (3 / 4 : ℝ) + k) ↔ m % 4 = 3 := by
      simpa using div_four_eq_offset_iff (r := 3) (Or.inr rfl) m
    rw [hR, hL, hq1, hq3]
    have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hm with h0 | h1 | h2 | h3
    · have hm1 : ¬ ((m - 1) % 4 = 1 ∨ (m - 1) % 4 = 2) := by omega
      simp only [stepCellVal, h0, hm1, ↓reduceIte]; norm_num
    · have hm1 : ¬ ((m - 1) % 4 = 1 ∨ (m - 1) % 4 = 2) := by omega
      simp only [stepCellVal, h1, hm1, true_or, ↓reduceIte]; norm_num
    · have hm1 : (m - 1) % 4 = 1 := by omega
      simp only [stepCellVal, h2, hm1, or_true, true_or, ↓reduceIte]; norm_num
    · have hm1 : (m - 1) % 4 = 2 := by omega
      simp only [stepCellVal, h3, hm1, or_true, ↓reduceIte]; norm_num
  · have hnot1 : ¬ ∃ k : ℤ, t = (1 / 4 : ℝ) + k := by
      rintro ⟨k, rfl⟩; exact htS ⟨4 * k + 1, by push_cast; ring⟩
    have hnot3 : ¬ ∃ k : ℤ, t = (3 / 4 : ℝ) + k := by
      rintro ⟨k, rfl⟩; exact htS ⟨4 * k + 3, by push_cast; ring⟩
    rw [stepInflow_gridAffine.rightLim_eq t,
      leftLim_eq_of_tendsto (stepInflow_gridAffine.off_grid htS).1]
    exact ⟨⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h hnot1⟩,
      ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h hnot3⟩⟩

theorem upwardJumps_stepInflow :
    upwardJumps stepInflow (fun _ ↦ 1) = {t : ℝ | ∃ k : ℤ, t = (1 / 4 : ℝ) + k} :=
  Set.ext fun t ↦ by
    rw [mem_upwardJumps_iff, costRatio_unitWeight]; exact (stepInflow_jump_iff t).1

theorem downwardJumps_stepInflow :
    downwardJumps stepInflow (fun _ ↦ 1) = {t : ℝ | ∃ k : ℤ, t = (3 / 4 : ℝ) + k} :=
  Set.ext fun t ↦ by
    rw [mem_downwardJumps_iff, costRatio_unitWeight]; exact (stepInflow_jump_iff t).2

theorem jumpDiscontinuitySet_stepInflow :
    jumpDiscontinuitySet stepInflow (fun _ ↦ 1) =
      {t : ℝ | ∃ k : ℤ, t = (1 / 4 : ℝ) + k} ∪ {t : ℝ | ∃ k : ℤ, t = (3 / 4 : ℝ) + k} := by
  rw [jumpDiscontinuitySet_eq_union, upwardJumps_stepInflow, downwardJumps_stepInflow]

/-! ### Non-monotone tent-jump inflow -/

/-- Non-monotone $1$-periodic tent-jump inflow taking values $1 + 3s$ for
$s = \{t\} \in [0, \tfrac{1}{2})$ and $3 - 2s$ for $s = \{t\} \in [\tfrac{1}{2}, 1)$. -/
def tentJumpInflow (t : ℝ) : ℝ :=
  let s := Int.fract t; if s < (1 / 2 : ℝ) then 1 + 3 * s else 3 - 2 * s

lemma tentJumpInflow_def :
    tentJumpInflow = fun t ↦
      let s := Int.fract t; if s < (1 / 2 : ℝ) then 1 + 3 * s else 3 - 2 * s := by rfl

@[simp] lemma tentJumpInflow_apply (t : ℝ) :
    tentJumpInflow t =
      if Int.fract t < (1 / 2 : ℝ) then 1 + 3 * Int.fract t else 3 - 2 * Int.fract t := by rfl

private lemma tentJumpInflow_eq_twoBranch :
    tentJumpInflow = twoBranchFract 3 1 (-2) 3 := by
  ext t; simp only [tentJumpInflow_apply, twoBranchFract]; split_ifs <;> ring

private lemma tentJump_gridAffine :
    IsGridAffine 2 (fun m ↦ if m % 2 = 0 then 3 else -2)
      (fun m ↦ if m % 2 = 0 then 1 - 3 * (m / 2 : ℤ) else 3 - -2 * (m / 2 : ℤ))
      (twoBranchFract 3 1 (-2) 3) :=
  twoBranchFract_gridAffine (c_min := 1) (c_max := 5 / 2) (by norm_num) fun _ hs ↦ by
    split_ifs <;> constructor <;> linarith [hs.1, hs.2]

lemma tentJumpInflow_of_mem_Ico_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) :
    tentJumpInflow t = 1 + 3 * t := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [tentJumpInflow_apply, hfr, ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]

lemma tentJumpInflow_of_mem_Ico_right {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    tentJumpInflow t = 3 - 2 * t := by
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨le_trans (by norm_num) ht.1, ht.2⟩
  rw [tentJumpInflow_apply, hfr, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.1))]

lemma tentJumpInflow_periodic : Periodic tentJumpInflow 1 := by
  rw [tentJumpInflow_eq_twoBranch]; exact tentJump_gridAffine.periodic

/-- The non-monotone tent-jump inflow with unit weight satisfies the piecewise-regular data
assumption. -/
theorem tentJumpInflow_isPiecewiseRegularData :
    IsPiecewiseRegularData 1 tentJumpInflow (fun _ ↦ 1) := by
  rw [tentJumpInflow_eq_twoBranch]; exact tentJump_gridAffine.toIsPiecewiseRegularData

theorem tentJumpInflow_isExistenceData :
    IsExistenceData 1 tentJumpInflow (fun _ ↦ 1) :=
  tentJumpInflow_isPiecewiseRegularData.toIsExistenceData

theorem upwardJumps_tentJumpInflow :
    upwardJumps tentJumpInflow (fun _ ↦ 1) = ∅ := by
  rw [tentJumpInflow_eq_twoBranch, (twoBranchFract_jumps tentJump_gridAffine (by norm_num)).1]
  norm_num

theorem downwardJumps_tentJumpInflow :
    downwardJumps tentJumpInflow (fun _ ↦ 1) = {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} := by
  rw [tentJumpInflow_eq_twoBranch, (twoBranchFract_jumps tentJump_gridAffine (by norm_num)).2]
  norm_num

theorem jumpDiscontinuitySet_tentJumpInflow :
    jumpDiscontinuitySet tentJumpInflow (fun _ ↦ 1) =
      {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} := by
  rw [jumpDiscontinuitySet_eq_union, upwardJumps_tentJumpInflow,
    downwardJumps_tentJumpInflow, empty_union]

lemma tentJumpInflow_not_monotoneOn_right :
    ¬ MonotoneOn tentJumpInflow (Ioo (1 / 2 : ℝ) 1) := by
  intro hmono
  have hle := hmono (a := 3 / 5) ⟨by norm_num, by norm_num⟩
    (b := 4 / 5) ⟨by norm_num, by norm_num⟩ (by norm_num)
  rw [tentJumpInflow_of_mem_Ico_right ⟨by norm_num, by norm_num⟩,
    tentJumpInflow_of_mem_Ico_right ⟨by norm_num, by norm_num⟩] at hle
  norm_num at hle

/-! ### Pointwise convergence vs right-continuity in $\mathcal{M}(1, 1)$ -/

lemma atomRightShift_mem_Ioc {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) (n : ℕ) :
    t₀ + 1 / ((n : ℝ) + 3) ∈ Ioc (0 : ℝ) 1 := by
  have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
  have hle : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩

/-- Unit-mass $1$-periodic atomic profiles $\alpha_n \in \mathcal{M}(1, 1)$ with atoms at
$t_0 + \tfrac{1}{n + 3} \downarrow t_0$ for $t_0 \in [0, \tfrac{1}{2}]$. -/
def atomRightApproachSeq (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) (n : ℕ) :
    PeriodicStieltjes 1 :=
  PeriodicStieltjes.atomAt zero_lt_one (t₀ + 1 / ((n : ℝ) + 3))
    (atomRightShift_mem_Ioc ht₀ n) 1 zero_le_one

lemma atomRightApproachSeq_def (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) (n : ℕ) :
    atomRightApproachSeq t₀ ht₀ n =
      PeriodicStieltjes.atomAt zero_lt_one (t₀ + 1 / ((n : ℝ) + 3))
        (atomRightShift_mem_Ioc ht₀ n) 1 zero_le_one := by rfl

@[simp] lemma atomRightApproachSeq_apply_one (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) (n : ℕ) :
    atomRightApproachSeq t₀ ht₀ n 1 = 1 :=
  PeriodicStieltjes.atomAt_apply_period zero_lt_one (t₀ + 1 / ((n : ℝ) + 3))
    (atomRightShift_mem_Ioc ht₀ n) 1 zero_le_one

/-- Pointwise limit $\beta_{t_0}(t) = \lfloor t \rfloor + \mathbf{1}_{(t_0, 1)}(\{t\})$ of
`atomRightApproachSeq t₀`, which is left-continuous rather than right-continuous at
$t_0 + \mathbb{Z}$. -/
def atomRightApproachLimit (t₀ t : ℝ) : ℝ :=
  (⌊t⌋ : ℝ) + if Int.fract t ≤ t₀ then 0 else 1

lemma atomRightApproachLimit_def (t₀ : ℝ) :
    atomRightApproachLimit t₀ = fun t ↦ (⌊t⌋ : ℝ) + if Int.fract t ≤ t₀ then 0 else 1 := by rfl

@[simp] lemma atomRightApproachLimit_apply (t₀ t : ℝ) :
    atomRightApproachLimit t₀ t = (⌊t⌋ : ℝ) + if Int.fract t ≤ t₀ then 0 else 1 := by rfl

lemma tendsto_atomRightApproachSeq {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) (t : ℝ) :
    Tendsto (fun n ↦ atomRightApproachSeq t₀ ht₀ n t) atTop
      (𝓝 (atomRightApproachLimit t₀ t)) := by
  let k : ℤ := ⌊t⌋; let s : ℝ := Int.fract t
  have hts : t = s + (k : ℝ) * 1 := by
    have hsum := Int.fract_add_floor t; dsimp only [k, s]; linarith
  have hseq : ∀ n : ℕ, atomRightApproachSeq t₀ ht₀ n t =
      atomRightApproachSeq t₀ ht₀ n s + (k : ℝ) := fun n ↦ by
    conv_lhs => rw [hts]
    rw [(atomRightApproachSeq t₀ ht₀ n).add_zsmul_period s k,
      atomRightApproachSeq_apply_one, mul_one]
  simp_rw [hseq, atomRightApproachLimit_apply]
  change Tendsto _ atTop (𝓝 ((k : ℝ) + if s ≤ t₀ then 0 else 1))
  by_cases hs : s ≤ t₀
  · have hzero : ∀ n : ℕ, atomRightApproachSeq t₀ ht₀ n s + (k : ℝ) = (k : ℝ) + 0 := fun n ↦ by
      have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
      have hmem : s ∈ Ico (0 : ℝ) (t₀ + 1 / ((n : ℝ) + 3)) := ⟨Int.fract_nonneg t, by linarith⟩
      rw [atomRightApproachSeq_def, PeriodicStieltjes.atomAt_apply_Ico zero_lt_one _ _ 1
        zero_le_one hmem]; ring
    simp_rw [hzero]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]; exact tendsto_const_nhds
  · have hsub_pos : 0 < s - t₀ := sub_pos.mpr (not_le.mp hs)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - t₀))
    have hev : (fun n : ℕ ↦ atomRightApproachSeq t₀ ht₀ n s + (k : ℝ)) =ᶠ[atTop]
        fun _ ↦ (k : ℝ) + 1 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn3_pos : 0 < (n : ℝ) + 3 := by positivity
      have hdiv_lt : 1 / ((n : ℝ) + 3) < s - t₀ := by
        rw [div_lt_iff₀ hn3_pos]
        have hN_lt : 1 < (N : ℝ) * (s - t₀) := (div_lt_iff₀ hsub_pos).mp hN
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        nlinarith
      have hmem : s ∈ Icc (t₀ + 1 / ((n : ℝ) + 3)) 1 := ⟨by linarith, (Int.fract_lt_one t).le⟩
      rw [atomRightApproachSeq_def, PeriodicStieltjes.atomAt_apply_Icc zero_lt_one _ _ 1
        zero_le_one hmem]; ring
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]; exact tendsto_const_nhds.congr' hev.symm

lemma atomRightApproachLimit_apply_and_rightLim {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) :
    atomRightApproachLimit t₀ t₀ = 0 ∧ rightLim (atomRightApproachLimit t₀) t₀ = 1 := by
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt ht₀.2 (by norm_num)
  have hfl0 : ⌊t₀⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; exact ht₀.1, by push_cast; linarith⟩
  have hfr0 : Int.fract t₀ = t₀ := Int.fract_eq_self.mpr ⟨ht₀.1, ht₀_lt1⟩
  have hval : atomRightApproachLimit t₀ t₀ = 0 := by
    rw [atomRightApproachLimit_apply, hfl0, hfr0,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num
  have hnhds : Ioo t₀ 1 ∈ 𝓝[>] t₀ :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht₀_lt1, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  refine ⟨hval, rightLim_eq_of_tendsto (tendsto_const_nhds.congr'
    (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ ?_))⟩
  have hs0 : 0 ≤ s := ht₀.1.trans hs.1.le
  have hfl : ⌊s⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; exact hs0, by push_cast; linarith [hs.2]⟩
  have hfr : Int.fract s = s := Int.fract_eq_self.mpr ⟨hs0, hs.2⟩
  rw [atomRightApproachLimit_apply, hfl, hfr,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs.1))]; norm_num

lemma atomRightApproachLimit_not_continuousWithinAt {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) (1 / 2)) :
    ¬ ContinuousWithinAt (atomRightApproachLimit t₀) (Ici t₀) t₀ := by
  intro hc
  obtain ⟨hval, hrlim⟩ := atomRightApproachLimit_apply_and_rightLim ht₀
  have heq : rightLim (atomRightApproachLimit t₀) t₀ = atomRightApproachLimit t₀ t₀ :=
    rightLim_eq_of_tendsto (hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
  linarith

/-- Under smooth regular data (`cosineInflow` with unit weight), there exists a sequence in
$\mathcal{M}(1, 1)$ converging pointwise everywhere on $\mathbb{R}$ whose pointwise limit $\beta$
still captures the limiting cost functional, yet fails right-continuity at $\tfrac{1}{2}$ and
therefore does not belong to $\mathcal{M}(1)$ prior to `PeriodicStieltjes.rightNormalize`. -/
theorem counterexample_lemma_pc_not_mem_M :
    IsRegularData 1 cosineInflow (fun _ ↦ 1) ∧
      ∃ (αSeq : ℕ → PeriodicStieltjes 1) (β : ℝ → ℝ),
        (∀ n, αSeq n 1 = 1 * 1) ∧
        (∀ t, Tendsto (fun n ↦ αSeq n t) atTop (𝓝 (β t))) ∧
        Tendsto (fun n ↦ costFunctional 1 1 1 cosineInflow (fun _ ↦ 1) (αSeq n))
          atTop (𝓝 (costFunctional 1 1 1 cosineInflow (fun _ ↦ 1) β)) ∧
        ¬ ContinuousWithinAt β (Ici (1 / 2)) (1 / 2) ∧
        ¬ ∃ α : PeriodicStieltjes 1, (α : ℝ → ℝ) = β := by
  have ht₀ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hα : ∀ n, atomRightApproachSeq (1 / 2) ht₀ n 1 = 1 * 1 := fun n ↦ by simp
  obtain ⟨_, _, _, hcost⟩ := tendsto_costFunctional_of_tendsto_pointwise
    cosineInflow_isExistenceData zero_lt_one zero_lt_one hα (tendsto_atomRightApproachSeq ht₀)
  refine ⟨cosineInflow_isRegularData, atomRightApproachSeq (1 / 2) ht₀,
    atomRightApproachLimit (1 / 2), hα, tendsto_atomRightApproachSeq ht₀, hcost,
    atomRightApproachLimit_not_continuousWithinAt ht₀, ?_⟩
  rintro ⟨α, hα_eq⟩
  exact atomRightApproachLimit_not_continuousWithinAt ht₀ (hα_eq ▸ α.right_continuous (1 / 2))

/-- At $t_0 = 0$, the pointwise limit $\beta_0$ of `atomRightApproachSeq 0` satisfies
$\beta_0(0) = 0$ and $\beta_0(1) = 1$ while $\beta_0(0+) = 1$, showing why
`PeriodicStieltjes.rightNormalize` must subtract $\beta(0+)$. -/
theorem counterexample_lemma_pc_rightLim_zero :
    ∃ (αSeq : ℕ → PeriodicStieltjes 1) (β : ℝ → ℝ),
      (∀ n, αSeq n 1 = 1 * 1) ∧
      (∀ t, Tendsto (fun n ↦ αSeq n t) atTop (𝓝 (β t))) ∧
      β 0 = 0 ∧ rightLim β 0 = 1 ∧
      ¬ ContinuousWithinAt β (Ici 0) 0 := by
  have ht₀ : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  obtain ⟨hval, hrlim⟩ := atomRightApproachLimit_apply_and_rightLim ht₀
  exact ⟨atomRightApproachSeq 0 ht₀, atomRightApproachLimit 0, fun n ↦ by simp,
    tendsto_atomRightApproachSeq ht₀, hval, hrlim,
    atomRightApproachLimit_not_continuousWithinAt ht₀⟩

end Papers.arxiv_2502_06267
