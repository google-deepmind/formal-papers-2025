module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slade Sanderson, "Superoptimal continued
   fractions", arXiv:2508.19743v2, https://arxiv.org/abs/2508.19743, DOI:
   https://doi.org/10.1090/proc/17626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19743.Superoptimal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Legendre and Hurwitz–Borel Superoptimal Continued Fractions

Formalizes Sections 3.2 and 3.2.1 (excluding the numerical example on `π - 3`) of S. Sanderson,
*Superoptimal continued fractions* (`arXiv:2508.19743v2`):

1. **Legendre continued fractions (`0 < ε₀ ≤ 1 / 2`)**: defines
   `legendreRegion ε₀ = Ω ∩ g⁻¹([0, ε₀))`, proves
   `nakadaMeasure.real (legendreRegion ε₀) = ε₀ / log 2` and
   `nakadaMeasure (frontier (legendreRegion ε₀)) = 0`, proves almost-sure
   `(ε₀, log 2 / ε₀)`-superoptimality, and characterizes the induced convergents for every
   irrational `x ∈ (0, 1)` entering `legendreRegion ε₀` infinitely often as
   `{q : ℚ | Real.approxCoeff x q < ε₀}` ordered with strictly increasing reduced denominators.
2. **Hurwitz–Borel continued fractions (`ε₀ = 1 / √5`)**: specializes to `hurwitzRegion`, proves
   global infinite entry for every irrational `x ∈ (0, 1)` via Borel's three-convergent theorem,
   and derives global convergence, denominator monotonicity, exact rational range, and almost-sure
   `(1 / √5, √5 * log 2)`-superoptimality.
3. **Iterated approximation-coefficient formula**: proves the closed-form identity for
   `approxFunc (nakadaMap^[n] z)` (`1 ≤ n`) under the sharp guard `∀ k < n, gaussMap^[k] z.1 ≠ 0`.
4. **Explicit Hurwitz–Borel partition and transfer matrices**: characterizes `hurwitzHitSet 1`,
   `hurwitzDelta21`, `hurwitzDelta22`, and `hurwitzHitSet 3`, proves `hurwitzHitSet n = ∅` for
   `n > 3` and `hittingTime hurwitzRegion z ≤ 3` off `z.1 = 1 / 2`, establishes floor formulas,
   emptiness of `hurwitzDelta22Digit a` for `a ∈ {1, 2, 3}`, nonemptiness of all other cells, and
   explicit transfer matrices `inducedMatrix hurwitzRegion` on every cell.
5. **Witnesses**: verifies non-vacuity on `(√5 - 1) / 2` and sharpness of the nonvanishing-orbit
   and boundary guards at `(0, 1 / 2)` and `(1 / 2, 0)`.

## Main declarations

- **Legendre**: `legendreRegion`, `legendreRegion_def`, `mem_legendreRegion_iff`,
  `measurableSet_legendreRegion`, `legendreRegion_subset_nakadaDomain`,
  `legendreRegion_subset_approxFunc_preimage`, `nakadaMeasure_real_legendreRegion`,
  `nakadaMeasure_frontier_legendreRegion`, `ae_isSuperoptimal_legendreCF`,
  `legendre_convs_strictMono_den_and_range`, `legendre_socf`.
- **Hurwitz–Borel**: `hurwitzRegion`, `hurwitzRegion_def`, `mem_hurwitzRegion_iff`,
  `measurableSet_hurwitzRegion`, `nakadaMeasure_real_hurwitzRegion`,
  `nakadaMeasure_frontier_hurwitzRegion`, `entersInfinitelyOften_hurwitzRegion_of_irrational`,
  `hurwitz_socf`, `approxFunc_iterate_nakadaMap`.
- **Partition & dynamical Borel/Hurwitz**: `hurwitzHitSet`, `hurwitzDelta21`, `hurwitzDelta22`,
  `hurwitzHitSet_one_eq_div`, `hurwitzHitSet_one_eq`, `hurwitzDelta21_eq_inter`,
  `hurwitzDelta21_eq`, `hurwitzDelta22_eq_inter`, `hurwitzDelta22_eq`,
  `hurwitzHitSet_two_eq_union`, `hurwitzHitSet_three_subset`, `hurwitzHitSet_three_fst_mem`,
  `hurwitzHitSet_three_eq_inter`, `hurwitzHitSet_three_eq`,
  `hurwitzHitSet_eq_empty_of_three_lt`, `hittingTime_hurwitzRegion_le_three`,
  `borel_of_hittingTime_hurwitzRegion_le_three`, `hurwitz_of_hittingTime_hurwitzRegion_le_three`,
  `hurwitzDelta1Digit`, `hurwitzDelta21Digit`, `hurwitzDelta22Digit`, `hurwitzDelta3Digit`,
  `mem_hurwitzDelta1Digit_iff`, `mem_hurwitzDelta21Digit_iff`, `mem_hurwitzDelta22Digit_iff`,
  `mem_hurwitzDelta3Digit_iff`, `hurwitzDelta22Digit_eq_empty`, `hurwitzDelta1Digit_nonempty`,
  `hurwitzDelta21Digit_nonempty`, `hurwitzDelta22Digit_nonempty`, `hurwitzDelta3Digit_nonempty`,
  `inducedMatrix_hurwitz_delta1`, `inducedMatrix_hurwitz_delta21`,
  `inducedMatrix_hurwitz_delta22`, `inducedMatrix_hurwitz_delta3`.
- **Witnesses**: `hurwitz_goldenRatio_witness`, `approxFunc_iterate_nakadaMap_guard_witness`,
  `hurwitz_half_boundary_witness`.

## Source correspondence

From `superoptimal_continued_fractions.tex`:

- `\label{Legendre continued fractions}` (`\label{leg_socf}`): `legendreRegion`,
  `nakadaMeasure_real_legendreRegion`, `nakadaMeasure_frontier_legendreRegion`,
  `ae_isSuperoptimal_legendreCF`, `legendre_convs_strictMono_den_and_range`, `legendre_socf`.
- `\label{Hurwitz--Borel continued fractions}` (`\label{hurwitz_socf}`, `\label{g(z_n)}`,
  `\label{Delta_1}`, `\label{Delta_2,1}`, `\label{Delta_2,2}`, `\label{Delta_3}`,
  `\label{Delta_1(a)}`, `\label{Delta_2,1(a)}`, `\label{Delta_2,2(a)}`, `\label{Delta_3(a)}`,
  `\label{M_Delta-hurwitz}`, `§3.2.1` remark): `hurwitzRegion`,
  `entersInfinitelyOften_hurwitzRegion_of_irrational`, `hurwitz_socf`,
  `approxFunc_iterate_nakadaMap`, `hurwitzHitSet`, `hurwitzDelta21`, `hurwitzDelta22`,
  `hurwitzHitSet_one_eq`, `hurwitzDelta21_eq`, `hurwitzDelta22_eq`, `hurwitzHitSet_three_eq`,
  `hurwitzHitSet_eq_empty_of_three_lt`, `hittingTime_hurwitzRegion_le_three`,
  `borel_of_hittingTime_hurwitzRegion_le_three`, `hurwitz_of_hittingTime_hurwitzRegion_le_three`,
  `hurwitzDelta1Digit`, `hurwitzDelta21Digit`, `hurwitzDelta22Digit`, `hurwitzDelta3Digit`,
  `hurwitzDelta22Digit_eq_empty`, `inducedMatrix_hurwitz_delta1`, `inducedMatrix_hurwitz_delta21`,
  `inducedMatrix_hurwitz_delta22`, `inducedMatrix_hurwitz_delta3`.
-/

@[expose] public section

open Filter Function GenContFract MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2508_19743

/-! ### 1. Legendre Continued Fractions (`0 < ε₀ ≤ 1 / 2`) -/

section LegendreCF

/-- The Legendre continued-fraction subregion `Δ = Ω ∩ g⁻¹([0, ε₀))` of Nakada's domain. -/
noncomputable def legendreRegion (ε₀ : ℝ) : Set (ℝ × ℝ) :=
  nakadaDomain ∩ approxFunc ⁻¹' Ico (0 : ℝ) ε₀

theorem legendreRegion_def (ε₀ : ℝ) :
    legendreRegion ε₀ = nakadaDomain ∩ approxFunc ⁻¹' Ico (0 : ℝ) ε₀ := rfl

@[simp, grind =]
theorem mem_legendreRegion_iff {ε₀ : ℝ} {z : ℝ × ℝ} :
    z ∈ legendreRegion ε₀ ↔ z ∈ nakadaDomain ∧ approxFunc z < ε₀ := by
  rw [legendreRegion_def, mem_inter_iff, mem_preimage, mem_Ico]
  exact ⟨fun ⟨hz, _, hlt⟩ ↦ ⟨hz, hlt⟩,
    fun ⟨hz, hlt⟩ ↦ ⟨hz, approxFunc_nonneg hz.1.1 hz.2.1, hlt⟩⟩

/-- Borel measurability of `legendreRegion ε₀`. -/
theorem measurableSet_legendreRegion (ε₀ : ℝ) : MeasurableSet (legendreRegion ε₀) :=
  measurableSet_nakadaDomain.inter (measurable_approxFunc measurableSet_Ico)

/-- Domain inclusion `legendreRegion ε₀ ⊆ nakadaDomain`. -/
theorem legendreRegion_subset_nakadaDomain (ε₀ : ℝ) : legendreRegion ε₀ ⊆ nakadaDomain :=
  inter_subset_left

/-- Preimage inclusion `legendreRegion ε₀ ⊆ approxFunc ⁻¹' Ico 0 ε₀`. -/
theorem legendreRegion_subset_approxFunc_preimage (ε₀ : ℝ) :
    legendreRegion ε₀ ⊆ approxFunc ⁻¹' Ico (0 : ℝ) ε₀ := inter_subset_right

private lemma one_sub_mul_pos {ε₀ x : ℝ} (hε_le : ε₀ ≤ 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 1 - ε₀ * x := by nlinarith

private lemma div_one_sub_mul_lt_one {ε₀ x : ℝ} (hε_le : ε₀ ≤ 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : ε₀ / (1 - ε₀ * x) < 1 := by
  rw [div_lt_one (one_sub_mul_pos hε_le hx0 hx1.le)]; nlinarith

private lemma mem_legendreRegion_iff_slice {ε₀ : ℝ} (hε_le : ε₀ ≤ 1 / 2) {z : ℝ × ℝ} :
    z ∈ legendreRegion ε₀ ↔ z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 ∈ Ico (0 : ℝ) (ε₀ / (1 - ε₀ * z.1)) := by
  rw [mem_legendreRegion_iff, mem_nakadaDomain_iff]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, _⟩⟩, hlt⟩
    have hsub := one_sub_mul_pos hε_le hx0 hx1.le
    rw [approxFunc_def, div_lt_iff₀ (by nlinarith : 0 < 1 + z.1 * z.2)] at hlt
    exact ⟨⟨hx0, hx1⟩, hy0, (lt_div_iff₀ hsub).mpr (by linarith)⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hylt⟩⟩
    have hsub := one_sub_mul_pos hε_le hx0 hx1.le
    have hy1 : z.2 < 1 := hylt.trans (div_one_sub_mul_lt_one hε_le hx0 hx1)
    have hmul := (lt_div_iff₀ hsub).mp hylt
    refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1.le⟩⟩, ?_⟩
    rw [approxFunc_def, div_lt_iff₀ (by nlinarith : 0 < 1 + z.1 * z.2)]; linarith

private lemma setIntegral_one_div_one_add_mul_sq_Ico {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    ∫ y in Ico (0 : ℝ) b, 1 / (1 + x * y) ^ 2 = b / (1 + x * b) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) b,
      HasDerivAt (fun t : ℝ ↦ t / (1 + x * t)) (1 / (1 + x * y) ^ 2) y := fun y hy ↦ by
    rw [uIcc_of_le hb] at hy
    have hden : 1 + x * y ≠ 0 := by nlinarith [hy.1]
    have hd := (hasDerivAt_id y).div
      ((hasDerivAt_const y 1).add ((hasDerivAt_id y).const_mul x)) hden
    convert hd using 1
    · ext t; simp
    · simp only [Pi.add_apply, id_eq]; field_simp [hden]; ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / (1 + x * y) ^ 2) volume 0 b :=
    ContinuousOn.intervalIntegrable_of_Icc hb <|
      continuousOn_const.div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
        fun y hy ↦ pow_ne_zero 2 (by nlinarith [hy.1])
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact Nakada measure of the Legendre subregion for `0 < ε₀ ≤ 1 / 2`:
`nakadaMeasure.real (legendreRegion ε₀) = ε₀ / Real.log 2`. -/
theorem nakadaMeasure_real_legendreRegion {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2) :
    nakadaMeasure.real (legendreRegion ε₀) = ε₀ / Real.log 2 := by
  have hmeas := measurableSet_legendreRegion ε₀
  rw [nakadaMeasure_real_apply hmeas, inter_eq_left.mpr (legendreRegion_subset_nakadaDomain ε₀)]
  have hint : Integrable ((legendreRegion ε₀).indicator nakadaDensity) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hmeas]
    exact (continuousOn_nakadaDensity.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      ((legendreRegion_subset_nakadaDomain ε₀).trans nakadaDomain_subset_Icc_prod_Icc)
  rw [← integral_indicator hmeas, Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, (legendreRegion ε₀).indicator nakadaDensity (x, y)) =
        (Ico (0 : ℝ) 1).indicator (fun _ ↦ ε₀ / Real.log 2) x := fun x ↦ by
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · have hsub := one_sub_mul_pos hε_le hx.1 hx.2.le
      have hb_pos : 0 < ε₀ / (1 - ε₀ * x) := div_pos hε₀ hsub
      have hslice : (fun y : ℝ ↦ (legendreRegion ε₀).indicator nakadaDensity (x, y)) =
          (Ico (0 : ℝ) (ε₀ / (1 - ε₀ * x))).indicator
            (fun y : ℝ ↦ (Real.log 2)⁻¹ * (1 / (1 + x * y) ^ 2)) := by
        ext y
        by_cases hy : y ∈ Ico (0 : ℝ) (ε₀ / (1 - ε₀ * x))
        · rw [indicator_of_mem ((mem_legendreRegion_iff_slice hε_le).mpr ⟨hx, hy⟩),
            indicator_of_mem hy, nakadaDensity_def, one_div, mul_inv, one_div]
        · rw [indicator_of_notMem fun h ↦ hy ((mem_legendreRegion_iff_slice hε_le).mp h).2,
            indicator_of_notMem hy]
      rw [hslice, integral_indicator measurableSet_Ico, integral_const_mul,
        setIntegral_one_div_one_add_mul_sq_Ico hx.1 hb_pos.le, indicator_of_mem hx]
      have hden_ne : 1 + x * (ε₀ / (1 - ε₀ * x)) ≠ 0 := by nlinarith [hx.1, hb_pos]
      have hval : (ε₀ / (1 - ε₀ * x)) / (1 + x * (ε₀ / (1 - ε₀ * x))) = ε₀ := by
        field_simp [hsub.ne', hden_ne]; ring
      rw [hval, div_eq_inv_mul]
    · have hzero : (fun y : ℝ ↦ (legendreRegion ε₀).indicator nakadaDensity (x, y)) = 0 := by
        ext y
        have hnot : (x, y) ∉ legendreRegion ε₀ := fun h ↦
          hx ((mem_legendreRegion_iff_slice hε_le).mp h).1
        simp [hnot]
      rw [hzero, Pi.zero_def, integral_zero, indicator_of_notMem hx]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico, sub_zero,
    max_eq_left zero_le_one, one_smul]

/-- The topological frontier of `legendreRegion ε₀` has `nakadaMeasure` zero for every
`ε₀ ≤ 1 / 2`. -/
theorem nakadaMeasure_frontier_legendreRegion {ε₀ : ℝ} (hε_le : ε₀ ≤ 1 / 2) :
    nakadaMeasure (frontier (legendreRegion ε₀)) = 0 := by
  rw [nakadaMeasure_eq_zero_iff]
  refine measure_mono_null inter_subset_left ?_
  set K : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {z : ℝ × ℝ | z.2 * (1 - ε₀ * z.1) ≤ ε₀}
  set U : Set (ℝ × ℝ) :=
    (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ∩ {z : ℝ × ℝ | z.2 * (1 - ε₀ * z.1) < ε₀}
  set Γ : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 * (1 - ε₀ * z.1) = ε₀}
  have hcont : Continuous fun z : ℝ × ℝ ↦ z.2 * (1 - ε₀ * z.1) :=
    continuous_snd.mul (continuous_const.sub (continuous_const.mul continuous_fst))
  have hK_closed : IsClosed K :=
    (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le hcont continuous_const)
  have hS_sub_K : legendreRegion ε₀ ⊆ K := fun z hz ↦ by
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hylt⟩⟩ := (mem_legendreRegion_iff_slice hε_le).mp hz
    exact ⟨⟨⟨hx0, hx1.le⟩, ⟨hy0, (hylt.trans (div_one_sub_mul_lt_one hε_le hx0 hx1)).le⟩⟩,
      ((lt_div_iff₀ (one_sub_mul_pos hε_le hx0 hx1.le)).mp hylt).le⟩
  have hU_open : IsOpen U :=
    (isOpen_Ioo.prod isOpen_Ioi).inter (isOpen_lt hcont continuous_const)
  have hU_sub_S : U ⊆ legendreRegion ε₀ := fun z ⟨⟨hx, hy0⟩, hmul⟩ ↦
    (mem_legendreRegion_iff_slice hε_le).mpr
      ⟨Ioo_subset_Ico_self hx, hy0.le,
        (lt_div_iff₀ (one_sub_mul_pos hε_le hx.1.le hx.2.le)).mpr hmul⟩
  have hfr_sub : frontier (legendreRegion ε₀) ⊆
      ({0, 1} ×ˢ Icc (0 : ℝ) 1) ∪ (Icc (0 : ℝ) 1 ×ˢ {0}) ∪ Γ := by
    intro z ⟨hz_cl, hz_nint⟩
    obtain ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hmul⟩ := hK_closed.closure_subset_iff.mpr hS_sub_K hz_cl
    have hz_notU : z ∉ U := fun hzU ↦ hz_nint (interior_maximal hU_sub_S hU_open hzU)
    by_cases hx_bd : z.1 = 0 ∨ z.1 = 1
    · exact Or.inl (Or.inl ⟨hx_bd, hy0, hy1⟩)
    · push Not at hx_bd
      have hx_oo : z.1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx0 (Ne.symm hx_bd.1), lt_of_le_of_ne hx1 hx_bd.2⟩
      by_cases hy_bd : z.2 = 0
      · exact Or.inl (Or.inr ⟨⟨hx0, hx1⟩, hy_bd⟩)
      · exact Or.inr ⟨⟨hx0, hx1⟩, le_antisymm hmul (not_lt.mp fun hlt ↦
          hz_notU ⟨⟨hx_oo, lt_of_le_of_ne hy0 (Ne.symm hy_bd)⟩, hlt⟩)⟩
  have h01 : (volume : Measure ℝ) {0, 1} = 0 :=
    ((Set.countable_singleton (1 : ℝ)).insert 0).measure_zero volume
  have hΓ_meas : MeasurableSet Γ :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (isClosed_eq hcont continuous_const).measurableSet
  have hΓ_zero : (volume : Measure (ℝ × ℝ)) Γ = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hΓ_meas]
    have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' Γ) = 0 := fun x ↦ by
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · have heq : Prod.mk x ⁻¹' Γ = {ε₀ / (1 - ε₀ * x)} := by
          ext y
          simp only [Γ, mem_preimage, mem_ofPred_eq, hx, true_and, mem_singleton_iff,
            eq_div_iff (one_sub_mul_pos hε_le hx.1 hx.2).ne']
        rw [heq, Real.volume_singleton]
      · have heq : Prod.mk x ⁻¹' Γ = ∅ := by
          ext y
          simp only [Γ, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun h _ ↦ hx h
        rw [heq, measure_empty]
    simp_rw [hsec]; exact lintegral_zero
  refine measure_mono_null hfr_sub (measure_union_null (measure_union_null ?_ ?_) hΓ_zero)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, h01, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Almost-sure `(ε₀, Real.log 2 / ε₀)`-superoptimality of the Legendre continued-fraction
contraction induced by `legendreRegion ε₀` (`0 < ε₀ ≤ 1 / 2`). -/
theorem ae_isSuperoptimal_legendreCF {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      EntersInfinitelyOften (legendreRegion ε₀) (x, 0) ∧
        IsSuperoptimal ε₀ (Real.log 2 / ε₀) x (inducedContraction (legendreRegion ε₀) x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmeas := nakadaMeasure_real_legendreRegion hε₀ hε_le
  exact ae_isSuperoptimal_inducedContraction (div_pos hlog2 hε₀)
    (nakadaMeasure_frontier_legendreRegion hε_le)
    ((legendreRegion_subset_approxFunc_preimage ε₀).trans (preimage_mono Ico_subset_Icc_self))
    (hmeas ▸ div_pos hε₀ hlog2) (by rw [hmeas, one_div_div])

/-- Deterministic characterization of the convergents of the Legendre induced contraction for any
irrational `x ∈ (0, 1)` entering `legendreRegion ε₀` infinitely often (`ε₀ ≤ 1 / 2`): their
reduced denominators are strictly increasing and their range equals
`{q : ℚ | Real.approxCoeff x q < ε₀}`. -/
theorem legendre_convs_strictMono_den_and_range {ε₀ : ℝ} (hε_le : ε₀ ≤ 1 / 2) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (hinf : EntersInfinitelyOften (legendreRegion ε₀) (x, 0)) :
    StrictMono (fun k : ℕ ↦ ((inducedContraction (legendreRegion ε₀) x).convs k).den) ∧
      Set.range (inducedContraction (legendreRegion ε₀) x).convs =
        {q : ℚ | Real.approxCoeff x q < ε₀} := by
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hx_fr : Int.fract x = x := Int.fract_eq_self.mpr hx_ico
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num [hx.1.le], by norm_num [hx.2]⟩
  have hdig : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit hx_ico).mp hx_irr
  refine ⟨strictMono_nat_of_lt_succ fun k ↦ ?_, ?_⟩
  · rw [inducedContraction_convs_den hx_irr hinf k,
      inducedContraction_convs_den hx_irr hinf (k + 1), hx_fr]
    have hlt_idx : inducedIndex (legendreRegion ε₀) x k <
        inducedIndex (legendreRegion ε₀) x (k + 1) :=
      strictMono_inducedIndex hinf (Nat.lt_succ_self k)
    rcases Nat.eq_zero_or_pos (inducedIndex (legendreRegion ε₀) x k) with h0 | hpos
    · rw [h0, cfDenSeq_zero]
      have hconv0 : (inducedContraction (legendreRegion ε₀) x).convs k = 0 := by
        rw [inducedContraction_convs hx_irr hinf k, h0,
          convergent_eq_cfNumSeqInt_div_cfDenSeq hx_irr, hfl, cfNumSeqInt_zero, cfDenSeq_zero]
        norm_num
      have happrox0 : Real.approxCoeff x 0 < ε₀ := by
        rw [← hconv0, approxCoeff_inducedContraction_convs hx hx_irr hinf k]
        exact (mem_legendreRegion_iff.mp (inducedOrbit_succ_mem hinf k)).2
      have hx_lt_half : x < 1 / 2 := by
        rw [Real.approxCoeff_def] at happrox0
        simp only [Rat.den_zero, Nat.cast_one, one_pow, one_mul, Rat.cast_zero, sub_zero,
          abs_of_pos hx.1] at happrox0
        exact happrox0.trans_le hε_le
      have ha1 : 2 ≤ cfDigit x 1 := by
        have h1 : (2 : ℤ) ≤ gaussDigit x := by
          rw [gaussDigit_eq_floor_inv, Int.le_floor]
          exact_mod_cast ((lt_inv_comm₀ (by norm_num) hx.1).mpr
            (by simpa [one_div] using hx_lt_half)).le
        have hdig1 : (cfDigit x 1 : ℤ) = gaussDigit x := by
          simpa using cfDigit_succ_cast_int hx_ico 0
        rw [← hdig1] at h1; exact_mod_cast h1
      have hle_den := cfDenSeq_mono (fun j hj _ ↦ hdig j hj)
        (Nat.succ_le_of_lt (h0 ▸ hlt_idx))
      rw [cfDenSeq_one] at hle_den; omega
    · exact cfDenSeq_strictMono_of_pos (fun j hj _ ↦ hdig j hj) hpos hlt_idx
  · ext q
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      rw [approxCoeff_inducedContraction_convs hx hx_irr hinf k]
      exact (mem_legendreRegion_iff.mp (inducedOrbit_succ_mem hinf k)).2
    · intro hq
      obtain ⟨n, hn⟩ := Real.exists_convs_eq_of_approxCoeff_lt_half (hq.trans_le hε_le)
      have hconv_eq : x.convergent n = q :=
        Rat.cast_injective (α := ℝ) (by rwa [← Real.convs_eq_convergent])
      have hmem_orb : nakadaMap^[n + 1] (x, 0) ∈ legendreRegion ε₀ := by
        refine mem_legendreRegion_iff.mpr
          ⟨iterate_nakadaMap_mem_nakadaDomain ⟨hx_ico, le_rfl, zero_le_one⟩ (n + 1), ?_⟩
        rw [← approxCoeff_convergent_eq_approxFunc_iterate_nakadaMap hx hx_irr
            (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, hconv_eq]
        exact hq
      obtain ⟨j, hj_mem, hj_eq⟩ :=
        (iterate_nakadaMap_mem_iff_exists_hitTimeSum hinf (n + 1) (by omega : 1 ≤ n + 1)
          (le_hitTimeSum_toNat hinf (n + 1))).mp hmem_orb
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj_mem).1
      refine ⟨k, ?_⟩
      rw [inducedContraction_convs hx_irr hinf k, inducedIndex_def, ← hj_eq, Nat.add_sub_cancel,
        hconv_eq]

/-- **Legendre superoptimal continued fractions**: for `0 < ε₀ ≤ 1 / 2` and Lebesgue-almost every
`x ∈ (0, 1)`, the orbit of `(x, 0)` enters `legendreRegion ε₀` infinitely often, the induced
contraction is `(ε₀, Real.log 2 / ε₀)`-superoptimal, and its convergents have strictly increasing
denominators and exhaust `{q : ℚ | Real.approxCoeff x q < ε₀}`. -/
theorem legendre_socf {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      EntersInfinitelyOften (legendreRegion ε₀) (x, 0) ∧
        IsSuperoptimal ε₀ (Real.log 2 / ε₀) x (inducedContraction (legendreRegion ε₀) x) ∧
        StrictMono (fun k : ℕ ↦ ((inducedContraction (legendreRegion ε₀) x).convs k).den) ∧
        Set.range (inducedContraction (legendreRegion ε₀) x).convs =
          {q : ℚ | Real.approxCoeff x q < ε₀} := by
  have hae_irr : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x := by
    have hrat : (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | ¬ Irrational x} = 0 := by
      refine measure_mono_null (fun x hx ↦ by by_contra hnr; exact hx hnr)
        (nonpos_iff_eq_zero.mp ?_)
      exact (Measure.restrict_apply_le _ _).trans_eq
        ((Set.countable_range (Rat.cast : ℚ → ℝ)).measure_zero volume)
    exact (ae_restrict_mem measurableSet_Ioo).and (ae_iff.mpr hrat)
  filter_upwards [hae_irr, ae_isSuperoptimal_legendreCF hε₀ hε_le] with x ⟨hx, hx_irr⟩ ⟨hinf, hso⟩
  obtain ⟨hsm, hrange⟩ := legendre_convs_strictMono_den_and_range hε_le hx hx_irr hinf
  exact ⟨hinf, hso, hsm, hrange⟩

end LegendreCF

/-! ### 2. Hurwitz–Borel Continued Fractions (`ε₀ = 1 / √5`) -/

section HurwitzBorelCF

private lemma sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt_five_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  nlinarith [sq_sqrt_five, sqrt_five_pos]

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by nlinarith [sq_sqrt_five, sqrt_five_pos]

private lemma inv_sqrt_five_pos : (0 : ℝ) < 1 / Real.sqrt 5 := div_pos zero_lt_one sqrt_five_pos

private lemma inv_sqrt_five_le_half : (1 : ℝ) / Real.sqrt 5 ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) two_lt_sqrt_five.le

/-- The Hurwitz–Borel subregion `Δ = Ω ∩ g⁻¹([0, 1 / √5))` of Nakada's domain. -/
noncomputable def hurwitzRegion : Set (ℝ × ℝ) :=
  legendreRegion (1 / Real.sqrt 5)

theorem hurwitzRegion_def : hurwitzRegion = legendreRegion (1 / Real.sqrt 5) := rfl

@[simp, grind =]
theorem mem_hurwitzRegion_iff {z : ℝ × ℝ} :
    z ∈ hurwitzRegion ↔ z ∈ nakadaDomain ∧ approxFunc z < 1 / Real.sqrt 5 := mem_legendreRegion_iff

/-- Borel measurability of `hurwitzRegion`. -/
theorem measurableSet_hurwitzRegion : MeasurableSet hurwitzRegion :=
  measurableSet_legendreRegion (1 / Real.sqrt 5)

/-- Exact Nakada measure `nakadaMeasure.real hurwitzRegion = 1 / (Real.sqrt 5 * Real.log 2)`. -/
theorem nakadaMeasure_real_hurwitzRegion :
    nakadaMeasure.real hurwitzRegion = 1 / (Real.sqrt 5 * Real.log 2) := by
  rw [hurwitzRegion_def, nakadaMeasure_real_legendreRegion inv_sqrt_five_pos inv_sqrt_five_le_half,
    div_div]

/-- The topological frontier of `hurwitzRegion` has `nakadaMeasure` zero. -/
theorem nakadaMeasure_frontier_hurwitzRegion : nakadaMeasure (frontier hurwitzRegion) = 0 :=
  nakadaMeasure_frontier_legendreRegion inv_sqrt_five_le_half

/-- By Borel's three-convergent theorem, the forward `nakadaMap`-orbit of `(x, 0)` enters
`hurwitzRegion` infinitely often for every irrational `x ∈ (0, 1)`. -/
theorem entersInfinitelyOften_hurwitzRegion_of_irrational {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x) :
    EntersInfinitelyOften hurwitzRegion (x, 0) := by
  intro M
  obtain ⟨k, hk_cases, hlt⟩ := exists_approxCoeff_lt_inv_sqrt_five_of_three_convs x M
  refine ⟨k + 1, by rcases hk_cases with rfl | rfl | rfl <;> omega, mem_hurwitzRegion_iff.mpr
    ⟨iterate_nakadaMap_mem_nakadaDomain ⟨Ioo_subset_Ico_self hx, le_rfl, zero_le_one⟩ (k + 1), ?_⟩⟩
  rw [← approxCoeff_convergent_eq_approxFunc_iterate_nakadaMap hx hx_irr (by omega : 1 ≤ k + 1),
    Nat.add_sub_cancel]
  exact hlt

/-- **Hurwitz–Borel superoptimal continued fractions**: for every irrational `x ∈ (0, 1)`, the
induced contraction on `hurwitzRegion` is a GCF-expansion of `x` whose convergents have strictly
increasing denominators and exhaust `{q : ℚ | Real.approxCoeff x q < 1 / Real.sqrt 5}`; moreover,
it is `(1 / Real.sqrt 5, Real.sqrt 5 * Real.log 2)`-superoptimal for Lebesgue-almost every
`x ∈ (0, 1)`. -/
theorem hurwitz_socf :
    (∀ x ∈ Ioo (0 : ℝ) 1, Irrational x →
      EntersInfinitelyOften hurwitzRegion (x, 0) ∧
        IsGcfExpansion x (inducedContraction hurwitzRegion x) ∧
        StrictMono (fun k : ℕ ↦ ((inducedContraction hurwitzRegion x).convs k).den) ∧
        Set.range (inducedContraction hurwitzRegion x).convs =
          {q : ℚ | Real.approxCoeff x q < 1 / Real.sqrt 5}) ∧
      ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        IsSuperoptimal (1 / Real.sqrt 5) (Real.sqrt 5 * Real.log 2) x
          (inducedContraction hurwitzRegion x) := by
  refine ⟨fun x hx hx_irr ↦ ?_, ?_⟩
  · have hinf := entersInfinitelyOften_hurwitzRegion_of_irrational hx hx_irr
    obtain ⟨hsm, hrange⟩ :=
      legendre_convs_strictMono_den_and_range inv_sqrt_five_le_half hx hx_irr hinf
    exact ⟨hinf, isGcfExpansion_inducedContraction hx_irr hinf, hsm, hrange⟩
  · filter_upwards [ae_isSuperoptimal_legendreCF inv_sqrt_five_pos inv_sqrt_five_le_half] with
      x ⟨_, hso⟩
    have hC : Real.log 2 / (1 / Real.sqrt 5) = Real.sqrt 5 * Real.log 2 := by
      rw [one_div, div_inv_eq_mul, mul_comm]
    simpa only [hurwitzRegion_def, hC] using hso

end HurwitzBorelCF

/-! ### 3. Iterated Approximation-Coefficient Formula -/

section IteratedApproxFunc

private lemma one_le_cfDigit_of_orbit_ne_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hgz : ∀ k < n, gaussMap^[k] x ≠ 0) : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j := by
  intro j hj1 hjn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [one_le_cfDigit_succ_iff hx k]
  exact lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx k).1 (Ne.symm (hgz k (by omega)))

/-- **Iterated approximation-coefficient formula** with sharp nonvanishing-orbit guard: for
`z ∈ nakadaDomain`, `1 ≤ n`, and `gaussMap^[k] z.1 ≠ 0` for all `k < n`,
`approxFunc (nakadaMap^[n] z)` equals
`(-1)^n * ((p_{n - 1} - q_{n - 1} * z.1) * (p_{n - 1} * z.2 + q_{n - 1})) / (1 + z.1 * z.2)`. -/
theorem approxFunc_iterate_nakadaMap {z : ℝ × ℝ} (hz : z ∈ nakadaDomain) {n : ℕ} (hn : 1 ≤ n)
    (hgz : ∀ k < n, gaussMap^[k] z.1 ≠ 0) :
    approxFunc (nakadaMap^[n] z) =
      (-1 : ℝ) ^ n *
        (((cfNumSeq (cfDigit z.1) (n - 1) : ℝ) - (cfDenSeq (cfDigit z.1) (n - 1) : ℝ) * z.1) *
          ((cfNumSeq (cfDigit z.1) (n - 1) : ℝ) * z.2 + (cfDenSeq (cfDigit z.1) (n - 1) : ℝ))) /
        (1 + z.1 * z.2) := by
  have hd := one_le_cfDigit_of_orbit_ne_zero hz.1 hgz
  have hnum_eq (m : ℕ) : cfNumSeqInt 0 (cfDigit z.1) m = (cfNumSeq (cfDigit z.1) m : ℤ) := by
    rw [show (0 : ℤ) = (cfDigit z.1 0 : ℤ) by simp, cfNumSeqInt_natCast]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hcas : (cfNumSeq (cfDigit z.1) m : ℝ) * cfDenSeq (cfDigit z.1) (m + 1) -
      (cfNumSeq (cfDigit z.1) (m + 1) : ℝ) * cfDenSeq (cfDigit z.1) m = (-1 : ℝ) ^ (m + 1) := by
    have h0 := cfNumSeqInt_mul_cfDenSeq_sub 0 (cfDigit z.1) m
    rw [hnum_eq m, hnum_eq (m + 1)] at h0; exact_mod_cast h0
  set p₁ : ℝ := (cfNumSeq (cfDigit z.1) m : ℝ)
  set q₁ : ℝ := (cfDenSeq (cfDigit z.1) m : ℝ)
  set p₂ : ℝ := (cfNumSeq (cfDigit z.1) (m + 1) : ℝ)
  set q₂ : ℝ := (cfDenSeq (cfDigit z.1) (m + 1) : ℝ)
  have hq₁_pos : 0 < q₁ := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj1 hjm ↦ hd j hj1 (by omega))
  have hq₂_pos : 0 < q₂ := Nat.cast_pos.mpr (cfDenSeq_pos hd)
  have hpy_pos : 0 < p₂ * z.2 + q₂ := by
    have hp₂_nn : 0 ≤ p₂ := Nat.cast_nonneg _
    nlinarith [hz.2.1]
  have hpqx_ne : p₁ - q₁ * z.1 ≠ 0 := by
    set t : ℝ := gaussMap^[m + 1] z.1
    have hmob : z.1 = (p₂ + t * p₁) / (q₂ + t * q₁) := by
      simpa [p₁, q₁, p₂, q₂, t] using eq_mobius_gaussMap hz.1 (n := m + 1) (by omega) hd
    have ht_nn : 0 ≤ t := (iterate_gaussMap_mem_Ico hz.1 (m + 1)).1
    have hden_pos : 0 < q₂ + t * q₁ := by nlinarith
    have hval : p₁ - q₁ * z.1 = (-1 : ℝ) ^ (m + 1) / (q₂ + t * q₁) := by
      conv_lhs => rw [hmob]
      field_simp [hden_pos.ne']; linear_combination hcas
    rw [hval]; exact div_ne_zero (pow_ne_zero _ (by norm_num)) hden_pos.ne'
  have hxy_pos : 0 < 1 + z.1 * z.2 := by nlinarith [hz.1.1, hz.2.1]
  have hfst : (nakadaMap^[m + 1] z).1 = (q₂ * z.1 - p₂) / (p₁ - q₁ * z.1) := by
    simpa [p₁, q₁, p₂, q₂] using iterate_nakadaMap_fst_eq_div hz.1 (n := m + 1) (by omega) hgz
  have hsnd : (nakadaMap^[m + 1] z).2 = (p₁ * z.2 + q₁) / (p₂ * z.2 + q₂) := by
    simpa [p₁, q₁, p₂, q₂] using
      iterate_nakadaMap_snd_eq_div hz.1 hz.2.1 (n := m + 1) (by omega) hgz
  have hden_eq : 1 + (nakadaMap^[m + 1] z).1 * (nakadaMap^[m + 1] z).2 =
      (-1 : ℝ) ^ (m + 1) * (1 + z.1 * z.2) / ((p₁ - q₁ * z.1) * (p₂ * z.2 + q₂)) := by
    rw [hfst, hsnd, div_mul_div_comm, one_add_div (mul_ne_zero hpqx_ne hpy_pos.ne')]
    congr 1
    linear_combination (1 + z.1 * z.2) * hcas
  have hsign_sq : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hsign_ne : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [approxFunc_def, hden_eq, hsnd, div_div_div_eq,
    show (p₁ * z.2 + q₁) * ((p₁ - q₁ * z.1) * (p₂ * z.2 + q₂)) =
      ((p₁ * z.2 + q₁) * (p₁ - q₁ * z.1)) * (p₂ * z.2 + q₂) by ring,
    show (p₂ * z.2 + q₂) * ((-1 : ℝ) ^ (m + 1) * (1 + z.1 * z.2)) =
      ((-1 : ℝ) ^ (m + 1) * (1 + z.1 * z.2)) * (p₂ * z.2 + q₂) by ring,
    mul_div_mul_right _ _ hpy_pos.ne',
    div_eq_div_iff (mul_ne_zero hsign_ne hxy_pos.ne') hxy_pos.ne']
  linear_combination -((p₁ - q₁ * z.1) * (p₁ * z.2 + q₁) * (1 + z.1 * z.2)) * hsign_sq

end IteratedApproxFunc

/-! ### 4. Explicit Partition and Transfer Matrices for `hurwitzRegion` -/

section HurwitzPartition

/-- The `n`-th hitting-time level set `Δ_n = {z ∈ hurwitzRegion | hittingTime hurwitzRegion z = n}`.
-/
noncomputable def hurwitzHitSet (n : ℕ) : Set (ℝ × ℝ) :=
  {z ∈ hurwitzRegion | hittingTime hurwitzRegion z = (n : ℕ∞)}

theorem hurwitzHitSet_def (n : ℕ) :
    hurwitzHitSet n = {z ∈ hurwitzRegion | hittingTime hurwitzRegion z = (n : ℕ∞)} := rfl

@[simp, grind =]
theorem mem_hurwitzHitSet_iff {n : ℕ} {z : ℝ × ℝ} :
    z ∈ hurwitzHitSet n ↔ z ∈ hurwitzRegion ∧ hittingTime hurwitzRegion z = (n : ℕ∞) := Iff.rfl

/-- The vertical-rectangle piece `Δ_{2,1} = Δ_2 ∩ V_1` of the hitting-time-`2` region. -/
noncomputable def hurwitzDelta21 : Set (ℝ × ℝ) := hurwitzHitSet 2 ∩ nakadaVerticalRect 1

theorem hurwitzDelta21_def : hurwitzDelta21 = hurwitzHitSet 2 ∩ nakadaVerticalRect 1 := rfl

@[simp, grind =]
theorem mem_hurwitzDelta21_iff {z : ℝ × ℝ} :
    z ∈ hurwitzDelta21 ↔ z ∈ hurwitzHitSet 2 ∧ z ∈ nakadaVerticalRect 1 := Iff.rfl

/-- The vertical-rectangle piece `Δ_{2,2} = Δ_2 ∩ V_2` of the hitting-time-`2` region. -/
noncomputable def hurwitzDelta22 : Set (ℝ × ℝ) := hurwitzHitSet 2 ∩ nakadaVerticalRect 2

theorem hurwitzDelta22_def : hurwitzDelta22 = hurwitzHitSet 2 ∩ nakadaVerticalRect 2 := rfl

@[simp, grind =]
theorem mem_hurwitzDelta22_iff {z : ℝ × ℝ} :
    z ∈ hurwitzDelta22 ↔ z ∈ hurwitzHitSet 2 ∧ z ∈ nakadaVerticalRect 2 := Iff.rfl

/-- The digit-`a` refinement `Δ_1(a) = Δ_1 ∩ V_a`. -/
noncomputable def hurwitzDelta1Digit (a : ℕ) : Set (ℝ × ℝ) :=
  hurwitzHitSet 1 ∩ nakadaVerticalRect a

theorem hurwitzDelta1Digit_def (a : ℕ) :
    hurwitzDelta1Digit a = hurwitzHitSet 1 ∩ nakadaVerticalRect a := rfl

/-- The digit-`a` refinement `Δ_{2,1}(a) = Δ_{2,1} ∩ 𝒢⁻¹(V_a)`. -/
noncomputable def hurwitzDelta21Digit (a : ℕ) : Set (ℝ × ℝ) :=
  hurwitzDelta21 ∩ nakadaMap ⁻¹' nakadaVerticalRect a

theorem hurwitzDelta21Digit_def (a : ℕ) :
    hurwitzDelta21Digit a = hurwitzDelta21 ∩ nakadaMap ⁻¹' nakadaVerticalRect a := rfl

/-- The digit-`a` refinement `Δ_{2,2}(a) = Δ_{2,2} ∩ 𝒢⁻¹(V_a)`. -/
noncomputable def hurwitzDelta22Digit (a : ℕ) : Set (ℝ × ℝ) :=
  hurwitzDelta22 ∩ nakadaMap ⁻¹' nakadaVerticalRect a

theorem hurwitzDelta22Digit_def (a : ℕ) :
    hurwitzDelta22Digit a = hurwitzDelta22 ∩ nakadaMap ⁻¹' nakadaVerticalRect a := rfl

/-- The digit-`a` refinement `Δ_3(a) = Δ_3 ∩ 𝒢⁻²(V_a)`. -/
noncomputable def hurwitzDelta3Digit (a : ℕ) : Set (ℝ × ℝ) :=
  hurwitzHitSet 3 ∩ nakadaMap^[2] ⁻¹' nakadaVerticalRect a

theorem hurwitzDelta3Digit_def (a : ℕ) :
    hurwitzDelta3Digit a = hurwitzHitSet 3 ∩ nakadaMap^[2] ⁻¹' nakadaVerticalRect a := rfl

private lemma mem_nakadaVerticalRect_iff_floor {z : ℝ × ℝ} (hz : z ∈ nakadaDomain)
    {a : ℕ} (ha : 1 ≤ a) : z ∈ nakadaVerticalRect a ↔ ⌊1 / z.1⌋ = (a : ℤ) := by
  rw [nakadaVerticalRect_def, mem_inter_iff, mem_prod, mem_Ioc, and_iff_left hz,
    and_iff_left hz.2, Int.floor_eq_iff, Int.cast_natCast]
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  constructor
  · rintro ⟨hlo, hhi⟩
    have hx_pos : 0 < z.1 := lt_trans (div_pos zero_lt_one ha1_pos) hlo
    exact ⟨(le_div_iff₀ hx_pos).mpr (by rwa [mul_comm, ← le_div_iff₀ ha_pos]),
      (div_lt_iff₀ hx_pos).mpr (by rwa [mul_comm, ← div_lt_iff₀ ha1_pos])⟩
  · rintro ⟨hle, hlt⟩
    have hx_pos : 0 < z.1 := one_div_pos.mp (lt_of_lt_of_le ha_pos hle)
    exact ⟨(div_lt_iff₀ ha1_pos).mpr (by rwa [mul_comm, ← div_lt_iff₀ hx_pos]),
      (le_div_iff₀ ha_pos).mpr (by rwa [mul_comm, ← le_div_iff₀ hx_pos])⟩

private lemma one_le_of_mem_nakadaVerticalRect {z : ℝ × ℝ} {a : ℕ}
    (hz : z ∈ nakadaVerticalRect a) : 1 ≤ a := by
  by_contra h0
  obtain rfl : a = 0 := by omega
  rw [nakadaVerticalRect_def, mem_inter_iff, mem_prod, mem_Ioc] at hz
  norm_num at hz; linarith [hz.1.1.1, hz.1.1.2]

private lemma gaussDigit_eq_of_mem_nakadaVerticalRect {z : ℝ × ℝ} {a : ℕ}
    (hz : z ∈ nakadaVerticalRect a) : gaussDigit z.1 = (a : ℤ) := by
  rw [gaussDigit_eq_floor_inv, ← one_div]
  exact (mem_nakadaVerticalRect_iff_floor hz.2 (one_le_of_mem_nakadaVerticalRect hz)).mp hz

private lemma cfDigit_one_eq_of_mem_nakadaVerticalRect {z : ℝ × ℝ} {a : ℕ}
    (hz : z ∈ nakadaVerticalRect a) : cfDigit z.1 1 = a := by
  have h1 : (cfDigit z.1 1 : ℤ) = (a : ℤ) := by
    rw [cfDigit_succ_cast_int hz.2.1 0, Function.iterate_zero_apply]
    exact gaussDigit_eq_of_mem_nakadaVerticalRect hz
  exact_mod_cast h1

private lemma gaussMap_eq_inv_sub {x : ℝ} {d : ℕ} (hd : gaussDigit x = (d : ℤ)) :
    gaussMap x = x⁻¹ - (d : ℝ) := by
  have h := gaussDigit_add_gaussMap x; rw [hd, Int.cast_natCast] at h; linarith

private lemma gaussMap_of_V1 {z : ℝ × ℝ} (hv1 : z ∈ nakadaVerticalRect 1) :
    1 / 2 < z.1 ∧ gaussDigit z.1 = 1 ∧ gaussMap z.1 = z.1⁻¹ - 1 ∧ 0 < gaussMap z.1 := by
  have hx_gt : 1 / 2 < z.1 := by have h := hv1.1.1.1; norm_num at h; exact h
  have hgd : gaussDigit z.1 = (1 : ℕ) := gaussDigit_eq_of_mem_nakadaVerticalRect hv1
  have hgm : gaussMap z.1 = z.1⁻¹ - 1 := by simpa using gaussMap_eq_inv_sub hgd
  exact ⟨hx_gt, by simpa using hgd, hgm,
    by rw [hgm, sub_pos]; exact (one_lt_inv₀ (by linarith)).mpr hv1.2.1.2⟩

private lemma gaussMap_of_V2 {z : ℝ × ℝ} (hv2 : z ∈ nakadaVerticalRect 2) (hx_ne : z.1 ≠ 1 / 2) :
    1 / 3 < z.1 ∧ z.1 < 1 / 2 ∧ gaussDigit z.1 = 2 ∧ gaussMap z.1 = z.1⁻¹ - 2 ∧
      0 < gaussMap z.1 := by
  have hx_gt : 1 / 3 < z.1 := by have h := hv2.1.1.1; norm_num at h; exact h
  have hx_lt : z.1 < 1 / 2 :=
    lt_of_le_of_ne (by have h := hv2.1.1.2; norm_num at h; exact h) hx_ne
  have hgd : gaussDigit z.1 = (2 : ℕ) := gaussDigit_eq_of_mem_nakadaVerticalRect hv2
  have hgm : gaussMap z.1 = z.1⁻¹ - 2 := by simpa using gaussMap_eq_inv_sub hgd
  exact ⟨hx_gt, hx_lt, by simpa using hgd, hgm, by
    rw [hgm, sub_pos, lt_inv_comm₀ (by norm_num) (by linarith)]; norm_num; exact hx_lt⟩

private lemma iterate_nakadaMap_zero_left (n : ℕ) (y : ℝ) : nakadaMap^[n] (0, y) = (0, y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, nakadaMap_zero_left]

private lemma hittingTime_hurwitzRegion_half_eq_top {y : ℝ} (hy0 : 0 ≤ y)
    (hy_le : y ≤ Real.sqrt 5 - 2) : hittingTime hurwitzRegion (1 / 2, y) = ⊤ := by
  rw [hittingTime_eq_top_iff]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hgd : gaussDigit (1 / 2 : ℝ) = 2 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
  have hgm : gaussMap (1 / 2 : ℝ) = 0 := by rw [gaussMap_eq_fract_inv]; norm_num
  have hstep : nakadaMap^[k + 1] ((1 / 2 : ℝ), y) = (0, (2 + y)⁻¹) := by
    rw [Function.iterate_succ_apply, nakadaMap_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0), hgm,
      hgd, Int.cast_ofNat, iterate_nakadaMap_zero_left]
  rw [hstep, mem_hurwitzRegion_iff, approxFunc_zero_left, not_and_or]
  exact Or.inr (not_lt.mpr (by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)))

/-- Rational-fraction characterization of `hurwitzHitSet 1`:
`Δ_1 = {z ∈ hurwitzRegion | z.1 / (1 + z.1 * z.2) < 1 / Real.sqrt 5}`. -/
theorem hurwitzHitSet_one_eq_div :
    hurwitzHitSet 1 = {z ∈ hurwitzRegion | z.1 / (1 + z.1 * z.2) < 1 / Real.sqrt 5} := by
  ext z
  simp only [mem_hurwitzHitSet_iff, mem_ofPred_eq, hittingTime_eq_nat_iff, le_refl, true_and,
    Function.iterate_one]
  refine and_congr_right fun hz ↦ ?_
  rw [and_iff_left fun _ h1 h2 ↦ by omega, mem_hurwitzRegion_iff,
    and_iff_right (mapsTo_nakadaMap_nakadaDomain hz.1)]
  by_cases hx0 : z.1 = 0
  · have hfix : nakadaMap z = z := by
      conv_lhs => rw [show z = (0, z.2) from Prod.ext hx0 rfl, nakadaMap_zero_left]
      exact Prod.ext hx0.symm rfl
    rw [hfix, hx0, zero_div]
    exact iff_of_true (mem_hurwitzRegion_iff.mp hz).2 inv_sqrt_five_pos
  · have hap := approxFunc_iterate_nakadaMap hz.1 (n := 1) le_rfl fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      exact hx0
    simp only [Function.iterate_one, pow_one, Nat.sub_self, cfNumSeq_zero, cfDigit_zero,
      Nat.cast_zero, cfDenSeq_zero, Nat.cast_one, zero_sub, one_mul, zero_mul, zero_add, mul_one,
      neg_one_mul, neg_neg] at hap
    rw [hap]

/-- Explicit boundary characterization of `hurwitzHitSet 1`:
`Δ_1 = {z ∈ hurwitzRegion | z.1 < 1 / (Real.sqrt 5 - z.2)}`. -/
theorem hurwitzHitSet_one_eq :
    hurwitzHitSet 1 = {z ∈ hurwitzRegion | z.1 < 1 / (Real.sqrt 5 - z.2)} := by
  rw [hurwitzHitSet_one_eq_div]
  ext z
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hz ↦ ?_
  rw [div_lt_div_iff₀ (by nlinarith [hz.1.1.1, hz.1.2.1]) sqrt_five_pos, one_mul,
    lt_div_iff₀ (by linarith [two_lt_sqrt_five, hz.1.2.2])]
  constructor <;> intro h <;> linarith

private lemma hittingTime_hurwitzRegion_eq_top_of_half {z : ℝ × ℝ} (hz : z ∈ hurwitzRegion)
    (hne1 : z ∉ hurwitzHitSet 1) (hhalf : z.1 = 1 / 2) : hittingTime hurwitzRegion z = ⊤ := by
  rw [hurwitzHitSet_one_eq] at hne1
  have hge : 1 / (Real.sqrt 5 - z.2) ≤ 1 / 2 := by
    rw [← hhalf]; exact not_lt.mp fun hlt ↦ hne1 ⟨hz, hlt⟩
  have hy_le : z.2 ≤ Real.sqrt 5 - 2 := by
    rw [div_le_div_iff₀ (by linarith [two_lt_sqrt_five, hz.1.2.2]) (by norm_num)] at hge; linarith
  rw [show z = (1 / 2, z.2) from Prod.ext hhalf rfl]
  exact hittingTime_hurwitzRegion_half_eq_top hz.1.2.1 hy_le

private lemma hittingTime_eq_two_iff_of_sdiff {z : ℝ × ℝ} (hz : z ∈ hurwitzRegion)
    (hne1 : z ∉ hurwitzHitSet 1) :
    hittingTime hurwitzRegion z = ((2 : ℕ) : ℕ∞) ↔
      approxFunc (nakadaMap^[2] z) < 1 / Real.sqrt 5 := by
  have hnot1 : nakadaMap^[1] z ∉ hurwitzRegion := fun h1 ↦
    hne1 ⟨hz, hittingTime_eq_nat_iff.mpr ⟨le_rfl, h1, fun _ h1' h2' ↦ by omega⟩⟩
  rw [hittingTime_eq_nat_iff]
  refine ⟨fun ⟨_, h2, _⟩ ↦ (mem_hurwitzRegion_iff.mp h2).2, fun hlt ↦
    ⟨by omega, mem_hurwitzRegion_iff.mpr ⟨iterate_nakadaMap_mem_nakadaDomain hz.1 2, hlt⟩,
      fun m hm1 hm2 ↦ by
        obtain rfl : m = 1 := by omega
        exact hnot1⟩⟩

private lemma approxFunc_iterate_two_of_V1 {z : ℝ × ℝ} (hv1 : z ∈ nakadaVerticalRect 1) :
    approxFunc (nakadaMap^[2] z) = (1 - z.1) * (z.2 + 1) / (1 + z.1 * z.2) := by
  obtain ⟨hx_gt, _, _, hgm_pos⟩ := gaussMap_of_V1 hv1
  have hap := approxFunc_iterate_nakadaMap hv1.2 (n := 2) (by omega) fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Function.iterate_zero_apply]; linarith
    · simpa using hgm_pos.ne'
  rw [show 2 - 1 = 1 by rfl, cfNumSeq_one, cfDenSeq_one,
    cfDigit_one_eq_of_mem_nakadaVerticalRect hv1] at hap
  simpa using hap

private lemma approxFunc_iterate_two_of_V2 {z : ℝ × ℝ} (hv2 : z ∈ nakadaVerticalRect 2)
    (hx_ne : z.1 ≠ 1 / 2) :
    approxFunc (nakadaMap^[2] z) = (1 - 2 * z.1) * (z.2 + 2) / (1 + z.1 * z.2) := by
  obtain ⟨hx_gt, _, _, _, hgm_pos⟩ := gaussMap_of_V2 hv2 hx_ne
  have hap := approxFunc_iterate_nakadaMap hv2.2 (n := 2) (by omega) fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Function.iterate_zero_apply]; linarith
    · simpa using hgm_pos.ne'
  rw [show 2 - 1 = 1 by rfl, cfNumSeq_one, cfDenSeq_one,
    cfDigit_one_eq_of_mem_nakadaVerticalRect hv2] at hap
  simpa using hap

private lemma hurwitzRegion_sdiff_one_subset_rect :
    hurwitzRegion \ hurwitzHitSet 1 ⊆ nakadaVerticalRect 1 ∪ nakadaVerticalRect 2 := by
  intro z ⟨hz, hnot1⟩
  rw [hurwitzHitSet_one_eq] at hnot1
  have hge : 1 / (Real.sqrt 5 - z.2) ≤ z.1 := not_lt.mp fun hlt ↦ hnot1 ⟨hz, hlt⟩
  have hx_gt : 1 / 3 < z.1 := by
    have h1 := one_div_lt_one_div_of_lt sqrt_five_pos sqrt_five_lt_three
    have h2 := one_div_le_one_div_of_le (by linarith [two_lt_sqrt_five, hz.1.2.2])
      (by linarith [hz.1.2.1] : Real.sqrt 5 - z.2 ≤ Real.sqrt 5)
    linarith
  rcases lt_or_ge (1 / 2 : ℝ) z.1 with hgt | hle
  · exact Or.inl ⟨⟨⟨by norm_num; linarith, by norm_num; exact hz.1.1.2.le⟩, hz.1.2⟩, hz.1⟩
  · exact Or.inr ⟨⟨⟨by norm_num; exact hx_gt, by norm_num; exact hle⟩, hz.1.2⟩, hz.1⟩

/-- Intermediate characterization of `hurwitzDelta21`:
`Δ_{2,1} = {z ∈ (Δ \ Δ_1) ∩ V_1 | (1 - z.1) * (z.2 + 1) / (1 + z.1 * z.2) < 1 / Real.sqrt 5}`. -/
theorem hurwitzDelta21_eq_inter :
    hurwitzDelta21 =
      {z ∈ (hurwitzRegion \ hurwitzHitSet 1) ∩ nakadaVerticalRect 1 |
        (1 - z.1) * (z.2 + 1) / (1 + z.1 * z.2) < 1 / Real.sqrt 5} := by
  ext z
  simp only [mem_hurwitzDelta21_iff, mem_hurwitzHitSet_iff, mem_ofPred_eq, mem_inter_iff,
    Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hz, hht⟩, hv1⟩
    have hne1 : z ∉ hurwitzHitSet 1 := fun h1 ↦ by
      have heq := hht.symm.trans h1.2; norm_cast at heq
    rw [hittingTime_eq_two_iff_of_sdiff hz hne1, approxFunc_iterate_two_of_V1 hv1] at hht
    exact ⟨⟨⟨hz, hne1⟩, hv1⟩, hht⟩
  · rintro ⟨⟨⟨hz, hne1⟩, hv1⟩, hlt⟩
    refine ⟨⟨hz, (hittingTime_eq_two_iff_of_sdiff hz hne1).mpr ?_⟩, hv1⟩
    rwa [approxFunc_iterate_two_of_V1 hv1]

/-- Explicit boundary characterization of `hurwitzDelta21`:
`Δ_{2,1} = {z ∈ hurwitzRegion | (√5 * z.2 + √5 - 1) / ((√5 + 1) * z.2 + √5) < z.1}`. -/
theorem hurwitzDelta21_eq :
    hurwitzDelta21 =
      {z ∈ hurwitzRegion |
        (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) / ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) < z.1} := by
  rw [hurwitzDelta21_eq_inter]
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨⟨hz, _⟩, _⟩, hlt⟩
    have hD : 0 < (Real.sqrt 5 + 1) * z.2 + Real.sqrt 5 := by nlinarith [sqrt_five_pos, hz.1.2.1]
    rw [div_lt_div_iff₀ (by nlinarith [hz.1.1.1, hz.1.2.1]) sqrt_five_pos, one_mul] at hlt
    exact ⟨hz, (div_lt_iff₀ hD).mpr (by linarith)⟩
  · rintro ⟨hz, hlt⟩
    have hx0 := hz.1.1.1; have hx1 := hz.1.1.2; have hy0 := hz.1.2.1; have hy1 := hz.1.2.2
    have hD : 0 < (Real.sqrt 5 + 1) * z.2 + Real.sqrt 5 := by nlinarith [sqrt_five_pos]
    have hmul := (div_lt_iff₀ hD).mp hlt
    have hx_gt_half : 1 / 2 < z.1 :=
      lt_trans (by rw [div_lt_div_iff₀ (by norm_num) hD]; nlinarith [two_lt_sqrt_five]) hlt
    have hv1 : z ∈ nakadaVerticalRect 1 :=
      ⟨⟨⟨by norm_num; exact hx_gt_half, by norm_num; exact hx1.le⟩, hz.1.2⟩, hz.1⟩
    have hsub : 0 < Real.sqrt 5 - z.2 := by linarith [two_lt_sqrt_five]
    have hnot1 : z ∉ hurwitzHitSet 1 := by
      rw [hurwitzHitSet_one_eq]; rintro ⟨_, hlt1⟩
      have h1 := (lt_div_iff₀ hsub).mp hlt1
      rcases le_or_gt z.2 ((Real.sqrt 5 - 1) / 2) with hy_le | hy_gt
      · have hP : 0 ≤ ((Real.sqrt 5 - 1) / 2 - z.2) *
            (Real.sqrt 5 * z.2 + (3 * Real.sqrt 5 - 5) / 2) :=
          mul_nonneg (by linarith) (by nlinarith [sqrt_five_pos, sq_sqrt_five])
        have hP_eq : (Real.sqrt 5 - z.2) * (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) -
            ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) =
            ((Real.sqrt 5 - 1) / 2 - z.2) * (Real.sqrt 5 * z.2 + (3 * Real.sqrt 5 - 5) / 2) := by
          ring_nf; simp only [sq_sqrt_five]; ring
        have h1_le_L : 1 / (Real.sqrt 5 - z.2) ≤
            (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) / ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) := by
          rw [div_le_div_iff₀ hsub hD, one_mul]; linarith
        linarith
      · have hgz : z.2 * Real.sqrt 5 < 1 + z.1 * z.2 := by
          have hg := (mem_hurwitzRegion_iff.mp hz).2
          rwa [approxFunc_def, div_lt_div_iff₀ (by nlinarith) sqrt_five_pos, one_mul] at hg
        have hquad : z.2 ^ 2 - Real.sqrt 5 * z.2 + 1 ≤ 0 := by
          have hfac : z.2 ^ 2 - Real.sqrt 5 * z.2 + 1 =
              (z.2 - (Real.sqrt 5 - 1) / 2) * (z.2 - (Real.sqrt 5 + 1) / 2) := by
            ring_nf; simp only [sq_sqrt_five]; ring
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [two_lt_sqrt_five])
        have hstep : z.2 ≤ (z.2 * Real.sqrt 5 - 1) * (Real.sqrt 5 - z.2) := by
          nlinarith [sq_sqrt_five, hquad]
        have hstep2 : (z.2 * Real.sqrt 5 - 1) * (Real.sqrt 5 - z.2) <
            (z.1 * z.2) * (Real.sqrt 5 - z.2) := by nlinarith [hsub, hgz]
        nlinarith [show (0 : ℝ) < z.2 by linarith [two_lt_sqrt_five], h1, hstep, hstep2]
    refine ⟨⟨⟨hz, hnot1⟩, hv1⟩, ?_⟩
    rw [div_lt_div_iff₀ (by nlinarith) sqrt_five_pos, one_mul]; linarith

/-- Intermediate characterization of `hurwitzDelta22` with the sharp `z.1 ≠ 1 / 2` guard:
`Δ_{2,2}` consists of points `z ∈ (Δ \ Δ_1) ∩ V_2` with `z.1 ≠ 1 / 2` satisfying
`(1 - 2 * z.1) * (z.2 + 2) / (1 + z.1 * z.2) < 1 / √5`. -/
theorem hurwitzDelta22_eq_inter :
    hurwitzDelta22 =
      {z ∈ (hurwitzRegion \ hurwitzHitSet 1) ∩ nakadaVerticalRect 2 |
        z.1 ≠ 1 / 2 ∧ (1 - 2 * z.1) * (z.2 + 2) / (1 + z.1 * z.2) < 1 / Real.sqrt 5} := by
  ext z
  simp only [mem_hurwitzDelta22_iff, mem_hurwitzHitSet_iff, mem_ofPred_eq, mem_inter_iff,
    Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hz, hht⟩, hv2⟩
    have hne1 : z ∉ hurwitzHitSet 1 := fun h1 ↦ by
      have heq := hht.symm.trans h1.2; norm_cast at heq
    have hx_ne : z.1 ≠ 1 / 2 := fun hhalf ↦ ENat.top_ne_natCast 2
      ((hittingTime_hurwitzRegion_eq_top_of_half hz hne1 hhalf).symm.trans hht)
    rw [hittingTime_eq_two_iff_of_sdiff hz hne1, approxFunc_iterate_two_of_V2 hv2 hx_ne] at hht
    exact ⟨⟨⟨hz, hne1⟩, hv2⟩, hx_ne, hht⟩
  · rintro ⟨⟨⟨hz, hne1⟩, hv2⟩, hx_ne, hlt⟩
    refine ⟨⟨hz, (hittingTime_eq_two_iff_of_sdiff hz hne1).mpr ?_⟩, hv2⟩
    rwa [approxFunc_iterate_two_of_V2 hv2 hx_ne]

/-- Explicit boundary characterization of `hurwitzDelta22` with the sharp strict upper bound
`z.1 < 1 / 2`: `Δ_{2,2} = {z ∈ hurwitzRegion | 1 / (Real.sqrt 5 - z.2) ≤ z.1 ∧ z.1 < 1 / 2}`. -/
theorem hurwitzDelta22_eq :
    hurwitzDelta22 = {z ∈ hurwitzRegion | 1 / (Real.sqrt 5 - z.2) ≤ z.1 ∧ z.1 < 1 / 2} := by
  rw [hurwitzDelta22_eq_inter]
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨⟨hz, hne1⟩, hv2⟩, hx_ne, _⟩
    rw [hurwitzHitSet_one_eq] at hne1
    exact ⟨hz, not_lt.mp fun hlt ↦ hne1 ⟨hz, hlt⟩,
      lt_of_le_of_ne (by have h := hv2.1.1.2; norm_num at h; exact h) hx_ne⟩
  · rintro ⟨hz, hge, hx_lt⟩
    have hy0 := hz.1.2.1
    have hsub : 0 < Real.sqrt 5 - z.2 := by linarith [two_lt_sqrt_five, hz.1.2.2]
    have hnot1 : z ∉ hurwitzHitSet 1 := by rw [hurwitzHitSet_one_eq]; rintro ⟨_, hlt⟩; linarith
    have hx_gt : 1 / 3 < z.1 := by
      have h1 := one_div_lt_one_div_of_lt sqrt_five_pos sqrt_five_lt_three
      have h2 := one_div_le_one_div_of_le hsub (by linarith : Real.sqrt 5 - z.2 ≤ Real.sqrt 5)
      linarith
    have hv2 : z ∈ nakadaVerticalRect 2 :=
      ⟨⟨⟨by norm_num; exact hx_gt, by norm_num; exact hx_lt.le⟩, hz.1.2⟩, hz.1⟩
    have h1_le := (div_le_iff₀ hsub).mp hge
    have hQ_pos : 0 < (z.2 + 2) ^ 2 - Real.sqrt 5 * (z.2 + 2) + 1 := by
      nlinarith [sq_sqrt_five, sqrt_five_lt_three]
    have hprod_pos : 0 < (Real.sqrt 5 - z.2) *
        ((1 + z.1 * z.2) - (1 - 2 * z.1) * (z.2 + 2) * Real.sqrt 5) := by
      have hge_step : (Real.sqrt 5 - z.2) *
          ((1 + z.1 * z.2) - (1 - 2 * z.1) * (z.2 + 2) * Real.sqrt 5) ≥
          1 * (z.2 + 2 * Real.sqrt 5 * (z.2 + 2)) +
            (Real.sqrt 5 - z.2) * (1 - Real.sqrt 5 * (z.2 + 2)) := by
        nlinarith [h1_le, show 0 < z.2 + 2 * Real.sqrt 5 * (z.2 + 2) by nlinarith [sqrt_five_pos]]
      have hid : 1 * (z.2 + 2 * Real.sqrt 5 * (z.2 + 2)) +
          (Real.sqrt 5 - z.2) * (1 - Real.sqrt 5 * (z.2 + 2)) =
          Real.sqrt 5 * ((z.2 + 2) ^ 2 - Real.sqrt 5 * (z.2 + 2) + 1) := by ring
      nlinarith [sqrt_five_pos, hQ_pos]
    refine ⟨⟨⟨hz, hnot1⟩, hv2⟩, hx_lt.ne, ?_⟩
    rw [div_lt_div_iff₀ (by nlinarith [hz.1.1.1]) sqrt_five_pos, one_mul]
    nlinarith [hsub, hprod_pos]

/-- Decomposition `hurwitzHitSet 2 = hurwitzDelta21 ∪ hurwitzDelta22` (following the standing
`tex:235` null-set excision of `{z.1 = 1 / 2}`, whose points enter finitely often). -/
theorem hurwitzHitSet_two_eq_union : hurwitzHitSet 2 = hurwitzDelta21 ∪ hurwitzDelta22 := by
  ext z
  simp only [mem_union, mem_hurwitzDelta21_iff, mem_hurwitzDelta22_iff]
  refine ⟨fun h2 ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have hne1 : z ∉ hurwitzHitSet 1 := fun h1 ↦ by
    have heq := h2.2.symm.trans h1.2; norm_cast at heq
  exact (hurwitzRegion_sdiff_one_subset_rect ⟨h2.1, hne1⟩).elim
    (fun hv1 ↦ Or.inl ⟨h2, hv1⟩) (fun hv2 ↦ Or.inr ⟨h2, hv2⟩)

private lemma sdiff_one_two_bounds {z : ℝ × ℝ} (hz : z ∈ hurwitzRegion)
    (hne1 : z ∉ hurwitzHitSet 1) (hne2 : z ∉ hurwitzHitSet 2) (hx_ne : z.1 ≠ 1 / 2) :
    1 / 2 < z.1 ∧ z.1 < 2 / 3 ∧ z.2 < (Real.sqrt 5 - 1) / 2 ∧
      z.1 * ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) ≤ Real.sqrt 5 * z.2 + Real.sqrt 5 - 1 := by
  have hy0 := hz.1.2.1; have hy1 := hz.1.2.2
  rw [hurwitzHitSet_one_eq] at hne1
  have hge1 : 1 / (Real.sqrt 5 - z.2) ≤ z.1 := not_lt.mp fun hlt ↦ hne1 ⟨hz, hlt⟩
  have hnot21 : z ∉ hurwitzDelta21 := fun h ↦ hne2 h.1
  have hnot22 : z ∉ hurwitzDelta22 := fun h ↦ hne2 h.1
  rw [hurwitzDelta22_eq] at hnot22
  have hx_gt : 1 / 2 < z.1 :=
    lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot22 ⟨hz, hge1, hlt⟩) hx_ne.symm
  rw [hurwitzDelta21_eq] at hnot21
  have hD : 0 < (Real.sqrt 5 + 1) * z.2 + Real.sqrt 5 := by nlinarith [sqrt_five_pos]
  have hx_le_L : z.1 ≤
      (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) / ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) :=
    not_lt.mp fun hlt ↦ hnot21 ⟨hz, hlt⟩
  have hmul := (le_div_iff₀ hD).mp hx_le_L
  have hL_lt : (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) / ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) <
      2 / 3 := by
    rw [div_lt_div_iff₀ hD (by norm_num)]
    nlinarith [sq_sqrt_five, two_lt_sqrt_five,
      show 2 * Real.sqrt 5 < 5 by nlinarith [sq_sqrt_five, sqrt_five_pos]]
  have hgz : z.2 * Real.sqrt 5 < 1 + z.1 * z.2 := by
    have hg := (mem_hurwitzRegion_iff.mp hz).2
    rwa [approxFunc_def, div_lt_div_iff₀ (by nlinarith [hz.1.1.1]) sqrt_five_pos, one_mul] at hg
  have hy_lt : z.2 < (Real.sqrt 5 - 1) / 2 := by
    have hstrict : (z.2 * Real.sqrt 5 - 1) * ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) <
        z.2 * (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) := by
      have h1 : (z.2 * Real.sqrt 5 - 1) * ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) <
          (z.1 * z.2) * ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) := by nlinarith [hD, hgz]
      have h2 : (z.1 * z.2) * ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) ≤
          z.2 * (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) := by nlinarith [hy0, hmul]
      linarith
    have hfac : z.2 * (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) -
        (z.2 * Real.sqrt 5 - 1) * ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) =
        ((Real.sqrt 5 - 1) / 2 - z.2) * (5 * z.2 + (5 + Real.sqrt 5) / 2) := by
      ring_nf; simp only [sq_sqrt_five]; ring
    nlinarith [show 0 < 5 * z.2 + (5 + Real.sqrt 5) / 2 by linarith [sqrt_five_pos]]
  exact ⟨hx_gt, hx_le_L.trans_lt hL_lt, hy_lt, hmul⟩

private lemma approxFunc_iterate_three_of_Ioo {z : ℝ × ℝ} (hz : z ∈ nakadaDomain)
    (hx_gt : 1 / 2 < z.1) (hx_lt : z.1 < 2 / 3) :
    z ∈ nakadaVerticalRect 1 ∩ nakadaMap ⁻¹' nakadaVerticalRect 1 ∧
      approxFunc (nakadaMap^[3] z) = (2 * z.1 - 1) * (z.2 + 2) / (1 + z.1 * z.2) := by
  have hv1 : z ∈ nakadaVerticalRect 1 :=
    ⟨⟨⟨by norm_num; exact hx_gt, by norm_num; exact hz.1.2.le⟩, hz.2⟩, hz⟩
  obtain ⟨_, _, hgm1, _⟩ := gaussMap_of_V1 hv1
  have hgm1_gt : 1 / 2 < gaussMap z.1 := by
    rw [hgm1]
    have hinv : (3 / 2 : ℝ) < z.1⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith)]; norm_num; exact hx_lt
    linarith
  have hv1_next : nakadaMap z ∈ nakadaVerticalRect 1 := by
    have hdom := mapsTo_nakadaMap_nakadaDomain hz
    exact ⟨⟨⟨by rw [nakadaMap_fst]; norm_num; exact hgm1_gt,
      by rw [nakadaMap_fst]; norm_num; exact (gaussMap_lt_one z.1).le⟩, hdom.2⟩, hdom⟩
  obtain ⟨_, _, _, hgm2_pos⟩ := gaussMap_of_V1 hv1_next
  rw [nakadaMap_fst] at hgm2_pos
  have hd1 := cfDigit_one_eq_of_mem_nakadaVerticalRect hv1
  have hd2 : cfDigit z.1 2 = 1 := by
    have h := cfDigit_one_eq_of_mem_nakadaVerticalRect hv1_next
    rwa [nakadaMap_fst, cfDigit_gaussMap z.1 0] at h
  have hap := approxFunc_iterate_nakadaMap hz (n := 3) (by omega) fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp only [Function.iterate_zero_apply]; linarith
    · simpa using (by linarith : gaussMap z.1 ≠ 0)
    · simpa [Function.iterate_succ_apply'] using hgm2_pos.ne'
  simp only [show 3 - 1 = 2 by rfl, cfNumSeq_add_two, cfNumSeq_one, cfNumSeq_zero, cfDigit_zero,
    cfDenSeq_add_two, cfDenSeq_one, cfDenSeq_zero, hd1, hd2, zero_add, mul_one, add_zero,
    Nat.cast_one, one_mul, show (-1 : ℝ) ^ 3 = -1 by norm_num] at hap
  refine ⟨⟨hv1, hv1_next⟩, ?_⟩
  rw [hap]; push_cast; ring

/-- Intermediate characterization of `hurwitzHitSet 3` with the sharp `z.1 ≠ 1 / 2` guard:
`Δ_3 = {z ∈ Δ \ (Δ_1 ∪ Δ_2) | z.1 ≠ 1 / 2 ∧ (2 * z.1 - 1) * (z.2 + 2) / (1 + z.1 * z.2) < 1 / √5}`.
-/
theorem hurwitzHitSet_three_eq_inter :
    hurwitzHitSet 3 =
      {z ∈ hurwitzRegion \ (hurwitzHitSet 1 ∪ hurwitzHitSet 2) |
        z.1 ≠ 1 / 2 ∧ (2 * z.1 - 1) * (z.2 + 2) / (1 + z.1 * z.2) < 1 / Real.sqrt 5} := by
  ext z
  simp only [mem_hurwitzHitSet_iff, mem_ofPred_eq, Set.mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨hz, hht⟩
    have hne1 : z ∉ hurwitzHitSet 1 := fun h ↦ by
      have heq := hht.symm.trans h.2; norm_cast at heq
    have hne2 : z ∉ hurwitzHitSet 2 := fun h ↦ by
      have heq := hht.symm.trans h.2; norm_cast at heq
    have hx_ne : z.1 ≠ 1 / 2 := fun hh ↦
      ENat.top_ne_natCast 3 ((hittingTime_hurwitzRegion_eq_top_of_half hz hne1 hh).symm.trans hht)
    obtain ⟨hx_gt, hx_lt, _, _⟩ := sdiff_one_two_bounds hz hne1 hne2 hx_ne
    refine ⟨⟨hz, hne1, hne2⟩, hx_ne, ?_⟩
    rw [← (approxFunc_iterate_three_of_Ioo hz.1 hx_gt hx_lt).2]
    exact (mem_hurwitzRegion_iff.mp (hittingTime_eq_nat_iff.mp hht).2.1).2
  · rintro ⟨⟨hz, hne1, hne2⟩, hx_ne, hlt⟩
    obtain ⟨hx_gt, hx_lt, _, _⟩ := sdiff_one_two_bounds hz hne1 hne2 hx_ne
    have hnot1 : nakadaMap^[1] z ∉ hurwitzRegion := fun h1 ↦
      hne1 ⟨hz, hittingTime_eq_nat_iff.mpr ⟨le_rfl, h1, fun _ h1' h2' ↦ by omega⟩⟩
    have hnot2 : nakadaMap^[2] z ∉ hurwitzRegion := fun h2 ↦
      hne2 ⟨hz, hittingTime_eq_nat_iff.mpr ⟨by omega, h2, fun m hm1 hm2 ↦ by
        obtain rfl : m = 1 := by omega
        exact hnot1⟩⟩
    refine ⟨hz, hittingTime_eq_nat_iff.mpr ⟨by omega,
      mem_hurwitzRegion_iff.mpr ⟨iterate_nakadaMap_mem_nakadaDomain hz.1 3, ?_⟩, fun m hm1 hm2 ↦ by
        rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl; exacts [hnot1, hnot2]⟩⟩
    rwa [(approxFunc_iterate_three_of_Ioo hz.1 hx_gt hx_lt).2]

/-- Explicit characterization of `hurwitzHitSet 3` with the sharp `z.1 ≠ 1 / 2` guard (reflecting
the standing `tex:235` null-set excision of `{z.1 = 1 / 2}`):
`Δ_3 = {z ∈ hurwitzRegion \ (hurwitzHitSet 1 ∪ hurwitzHitSet 2) | z.1 ≠ 1 / 2}`. -/
theorem hurwitzHitSet_three_eq :
    hurwitzHitSet 3 =
      {z ∈ hurwitzRegion \ (hurwitzHitSet 1 ∪ hurwitzHitSet 2) | z.1 ≠ 1 / 2} := by
  rw [hurwitzHitSet_three_eq_inter]
  have hcb5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, sq_sqrt_five]
  ext z; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_union, not_or]
  refine ⟨fun ⟨h, hne, _⟩ ↦ ⟨h, hne⟩,
    fun ⟨⟨hz, hne1, hne2⟩, hx_ne⟩ ↦ ⟨⟨hz, hne1, hne2⟩, hx_ne, ?_⟩⟩
  obtain ⟨_, _, hy_lt, hmul⟩ := sdiff_one_two_bounds hz hne1 hne2 hx_ne
  have hy0 := hz.1.2.1
  have hD : 0 < (Real.sqrt 5 + 1) * z.2 + Real.sqrt 5 := by nlinarith [sqrt_five_pos]
  have hR_pos : 0 < (5 - 2 * Real.sqrt 5) *
      ((Real.sqrt 5 - 1) / 2 - z.2) * ((Real.sqrt 5 - 1) / 2 + z.2 + 3) :=
    mul_pos (mul_pos (by nlinarith [sq_sqrt_five, sqrt_five_pos]) (by linarith))
      (by linarith [two_lt_sqrt_five])
  have hD_prod : 0 < ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) *
      ((1 + z.1 * z.2) - (2 * z.1 - 1) * (z.2 + 2) * Real.sqrt 5) := by
    have hge : ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) *
        ((1 + z.1 * z.2) - (2 * z.1 - 1) * (z.2 + 2) * Real.sqrt 5) ≥
        ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) * (1 + Real.sqrt 5 * (z.2 + 2)) -
          (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) * (2 * Real.sqrt 5 * (z.2 + 2) - z.2) := by
      nlinarith [hmul, show 0 < 2 * Real.sqrt 5 * (z.2 + 2) - z.2 by nlinarith [two_lt_sqrt_five]]
    have hid : ((Real.sqrt 5 + 1) * z.2 + Real.sqrt 5) * (1 + Real.sqrt 5 * (z.2 + 2)) -
        (Real.sqrt 5 * z.2 + Real.sqrt 5 - 1) * (2 * Real.sqrt 5 * (z.2 + 2) - z.2) =
        (5 - 2 * Real.sqrt 5) * ((Real.sqrt 5 - 1) / 2 - z.2) *
          ((Real.sqrt 5 - 1) / 2 + z.2 + 3) := by
      ring_nf; simp only [hcb5, sq_sqrt_five]; ring
    linarith
  rw [div_lt_div_iff₀ (by nlinarith [hz.1.1.1]) sqrt_five_pos, one_mul]
  nlinarith [hD, hD_prod]

/-- Every point of `hurwitzHitSet 3` satisfies `1 / 2 < z.1 ∧ z.1 < 2 / 3`. -/
theorem hurwitzHitSet_three_fst_mem {z : ℝ × ℝ} (hz : z ∈ hurwitzHitSet 3) :
    1 / 2 < z.1 ∧ z.1 < 2 / 3 := by
  rw [hurwitzHitSet_three_eq] at hz
  obtain ⟨⟨hzH, hne⟩, hx_ne⟩ := hz; rw [mem_union, not_or] at hne
  exact ⟨(sdiff_one_two_bounds hzH hne.1 hne.2 hx_ne).1,
    (sdiff_one_two_bounds hzH hne.1 hne.2 hx_ne).2.1⟩

/-- Cylinder inclusion `hurwitzHitSet 3 ⊆ V_1 ∩ 𝒢⁻¹(V_1)`. -/
theorem hurwitzHitSet_three_subset :
    hurwitzHitSet 3 ⊆ nakadaVerticalRect 1 ∩ nakadaMap ⁻¹' nakadaVerticalRect 1 := fun _ hz ↦
  let ⟨hgt, hlt⟩ := hurwitzHitSet_three_fst_mem hz
  (approxFunc_iterate_three_of_Ioo hz.1.1 hgt hlt).1

/-- Every hitting-time level set `hurwitzHitSet n` with `3 < n` is empty. -/
theorem hurwitzHitSet_eq_empty_of_three_lt {n : ℕ} (hn : 3 < n) : hurwitzHitSet n = ∅ := by
  ext z; simp only [mem_hurwitzHitSet_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hz, hht⟩
  have hne1 : z ∉ hurwitzHitSet 1 := fun h ↦ by
    have heq := hht.symm.trans h.2; norm_cast at heq; omega
  have hne2 : z ∉ hurwitzHitSet 2 := fun h ↦ by
    have heq := hht.symm.trans h.2; norm_cast at heq; omega
  have hx_ne : z.1 ≠ 1 / 2 := fun hhalf ↦
    ENat.top_ne_natCast n ((hittingTime_hurwitzRegion_eq_top_of_half hz hne1 hhalf).symm.trans hht)
  have h3 : z ∈ hurwitzHitSet 3 := by
    rw [hurwitzHitSet_three_eq]; exact ⟨⟨hz, fun hu ↦ hu.elim hne1 hne2⟩, hx_ne⟩
  have heq := hht.symm.trans h3.2; norm_cast at heq; omega

/-- Uniform hitting-time bound `hittingTime hurwitzRegion z ≤ 3` for all `z ∈ hurwitzRegion` with
`z.1 ≠ 1 / 2` (in particular, all irrational `z.1`). -/
theorem hittingTime_hurwitzRegion_le_three {z : ℝ × ℝ} (hz : z ∈ hurwitzRegion)
    (hx_ne : z.1 ≠ 1 / 2) : hittingTime hurwitzRegion z ≤ 3 := by
  by_cases h1 : z ∈ hurwitzHitSet 1
  · rw [h1.2]; exact le_of_lt (by norm_num)
  by_cases h2 : z ∈ hurwitzHitSet 2
  · rw [h2.2]; exact le_of_lt (by norm_num)
  have h3 : z ∈ hurwitzHitSet 3 := by
    rw [hurwitzHitSet_three_eq]; exact ⟨⟨hz, fun hu ↦ hu.elim h1 h2⟩, hx_ne⟩
  rw [h3.2]; exact le_rfl

private lemma borel_of_hittingTime_Ioo {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hy_irr : Irrational y)
    (n : ℕ) : ∃ k, (k = n ∨ k = n + 1 ∨ k = n + 2) ∧
      Real.approxCoeff y (y.convergent k) < 1 / Real.sqrt 5 := by
  classical
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ nakadaMap^[k] (y, 0) ∈ hurwitzRegion
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n),
    mem_hurwitzRegion_iff.mpr ⟨⟨Ioo_subset_Ico_self hy, le_rfl, zero_le_one⟩, by simp⟩⟩
  let k₀ := S.max' ⟨0, h0⟩
  have hk₀ := Finset.max'_mem S ⟨0, h0⟩
  have hk₀_le : k₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀).1)
  have hne_half : (nakadaMap^[k₀] (y, 0)).1 ≠ 1 / 2 := fun hh ↦ by
    have h0' : gaussMap^[k₀ + 1] y = 0 := by
      rw [Function.iterate_succ_apply', ← iterate_nakadaMap_fst (z := (y, 0)), hh,
        gaussMap_eq_fract_inv (1 / 2 : ℝ)]
      norm_num
    have hne : gaussMap^[k₀ + 1] y ≠ 0 := by
      simpa [Int.fract_eq_self.mpr (Ioo_subset_Ico_self hy)] using
        Irrational.iterate_gaussMap_fract_ne_zero hy_irr (k₀ + 1)
    exact hne h0'
  have hle3 := hittingTime_hurwitzRegion_le_three (Finset.mem_filter.mp hk₀).2 hne_half
  set d := (hittingTime hurwitzRegion (nakadaMap^[k₀] (y, 0))).toNat
  have hd_eq : hittingTime hurwitzRegion (nakadaMap^[k₀] (y, 0)) = (d : ℕ∞) :=
    (ENat.natCast_toNat (ne_top_of_le_ne_top (by norm_num) hle3)).symm
  have hd_pos : 1 ≤ d := by exact_mod_cast hd_eq ▸ one_le_hittingTime hurwitzRegion _
  have hd_le : d ≤ 3 := by exact_mod_cast hd_eq ▸ hle3
  have hhit : nakadaMap^[k₀ + d] (y, 0) ∈ hurwitzRegion := by
    rw [add_comm k₀ d, Function.iterate_add_apply]; exact (hittingTime_eq_nat_iff.mp hd_eq).2.1
  have hgt_n : n < k₀ + d := by
    by_contra! hle
    exact absurd (S.le_max' (k₀ + d) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hhit⟩)) (by omega)
  refine ⟨k₀ + d - 1, by omega, ?_⟩
  rw [approxCoeff_convergent_eq_approxFunc_iterate_nakadaMap hy hy_irr (n := k₀ + d) (by omega)]
  exact (mem_hurwitzRegion_iff.mp hhit).2

/-- **Dynamical proof of Borel's theorem** (`§3.2.1` remark): derives the three-convergent
property directly from `hittingTime_hurwitzRegion_le_three` and `approxFunc` along orbits. -/
theorem borel_of_hittingTime_hurwitzRegion_le_three {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ k, (k = n ∨ k = n + 1 ∨ k = n + 2) ∧
      Real.approxCoeff x (x.convergent k) < 1 / Real.sqrt 5 := by
  set y : ℝ := Int.fract x
  have hy_irr : Irrational y := by rw [show y = x - ⌊x⌋ from rfl]; exact hx.sub_intCast ⌊x⌋
  have hy_oo : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (Int.fract_nonneg x) fun h0 ↦
    hy_irr.ne_int 0 (by simpa using h0.symm), Int.fract_lt_one x⟩
  obtain ⟨k, hk, hlt⟩ := borel_of_hittingTime_Ioo hy_oo hy_irr n
  have hq_pos : 0 < cfDenSeq (cfDigit y) k :=
    cfDenSeq_pos (n := k) fun j hj _ ↦ one_le_cfDigit_fract hx hj
  have hq_ne : (cfDenSeq (cfDigit y) k : ℝ) ≠ 0 := by positivity
  refine ⟨k, hk, ?_⟩
  rw [show Real.approxCoeff x (x.convergent k) = Real.approxCoeff y (y.convergent k) from by
    rw [convergent_eq_cfNumSeqInt_div_cfDenSeq hx k,
      convergent_eq_cfNumSeqInt_div_cfDenSeq hy_irr k,
      Int.fract_fract, Int.floor_fract, Real.approxCoeff_cfConvergent_eq x ⌊x⌋ (cfDigit y) hq_pos,
      Real.approxCoeff_cfConvergent_eq y 0 (cfDigit y) hq_pos, cfNumSeqInt_def, cfNumSeqInt_def,
      zero_mul, zero_add]
    congr 1; push_cast
    rw [add_div, mul_div_cancel_right₀ _ hq_ne, ← sub_sub, Int.self_sub_floor x]]
  exact hlt

/-- **Dynamical proof of Hurwitz's theorem** (`§3.2.1` remark): derives infinitely many rationals
with `Real.approxCoeff x q < 1 / √5` directly from `borel_of_hittingTime_hurwitzRegion_le_three`. -/
theorem hurwitz_of_hittingTime_hurwitzRegion_le_three {x : ℝ} (hx : Irrational x) :
    {q : ℚ | Real.approxCoeff x q < 1 / Real.sqrt 5}.Infinite := by
  by_contra hnot
  have hfin := Set.not_infinite.mp hnot
  obtain ⟨k, hk, hlt⟩ :=
    borel_of_hittingTime_hurwitzRegion_le_three hx (hfin.toFinset.sup Rat.den + 1)
  have hle_sup := Finset.le_sup (f := Rat.den) (hfin.mem_toFinset.mpr hlt)
  have hk_le : k ≤ (x.convergent k).den := by
    rw [den_convergent_eq_cfDenSeq hx k]; exact le_cfDenSeq fun j hj _ ↦ one_le_cfDigit_fract hx hj
  omega

/-- Floor characterization of `hurwitzDelta1Digit a` for `1 ≤ a`:
`z ∈ Δ_1(a) ↔ z ∈ Δ_1 ∧ ⌊1 / z.1⌋ = a`. -/
theorem mem_hurwitzDelta1Digit_iff {a : ℕ} (ha : 1 ≤ a) {z : ℝ × ℝ} :
    z ∈ hurwitzDelta1Digit a ↔ z ∈ hurwitzHitSet 1 ∧ ⌊1 / z.1⌋ = (a : ℤ) :=
  and_congr_right fun h1 ↦ mem_nakadaVerticalRect_iff_floor h1.1.1 ha

/-- Floor characterization of `hurwitzDelta21Digit a` for `1 ≤ a`:
`z ∈ Δ_{2,1}(a) ↔ z ∈ Δ_{2,1} ∧ ⌊z.1 / (1 - z.1)⌋ = a`. -/
theorem mem_hurwitzDelta21Digit_iff {a : ℕ} (ha : 1 ≤ a) {z : ℝ × ℝ} :
    z ∈ hurwitzDelta21Digit a ↔ z ∈ hurwitzDelta21 ∧ ⌊z.1 / (1 - z.1)⌋ = (a : ℤ) := by
  rw [hurwitzDelta21Digit_def, mem_inter_iff, mem_preimage]
  refine and_congr_right fun h21 ↦ ?_
  rw [mem_nakadaVerticalRect_iff_floor (mapsTo_nakadaMap_nakadaDomain h21.1.1.1) ha, nakadaMap_fst]
  obtain ⟨hx_gt, _, hgm, _⟩ := gaussMap_of_V1 h21.2
  have hinv : 1 / gaussMap z.1 = z.1 / (1 - z.1) := by
    rw [hgm]; field_simp [show z.1 ≠ 0 by linarith, show 1 - z.1 ≠ 0 by linarith [h21.1.1.1.1.2]]
  rw [hinv]

/-- Floor characterization of `hurwitzDelta22Digit a` for `1 ≤ a`:
`z ∈ Δ_{2,2}(a) ↔ z ∈ Δ_{2,2} ∧ ⌊z.1 / (1 - 2 * z.1)⌋ = a`. -/
theorem mem_hurwitzDelta22Digit_iff {a : ℕ} (ha : 1 ≤ a) {z : ℝ × ℝ} :
    z ∈ hurwitzDelta22Digit a ↔ z ∈ hurwitzDelta22 ∧ ⌊z.1 / (1 - 2 * z.1)⌋ = (a : ℤ) := by
  rw [hurwitzDelta22Digit_def, mem_inter_iff, mem_preimage]
  refine and_congr_right fun h22 ↦ ?_
  rw [mem_nakadaVerticalRect_iff_floor (mapsTo_nakadaMap_nakadaDomain h22.1.1.1) ha, nakadaMap_fst]
  have hx_lt : z.1 < 1 / 2 := (by rw [hurwitzDelta22_eq] at h22; exact h22.2.2)
  obtain ⟨hx_gt, _, _, hgm, _⟩ := gaussMap_of_V2 h22.2 hx_lt.ne
  have hinv : 1 / gaussMap z.1 = z.1 / (1 - 2 * z.1) := by
    rw [hgm]; field_simp [show z.1 ≠ 0 by linarith, show 1 - 2 * z.1 ≠ 0 by linarith]
  rw [hinv]

/-- Floor characterization of `hurwitzDelta3Digit a` for `1 ≤ a`:
`z ∈ Δ_3(a) ↔ z ∈ Δ_3 ∧ ⌊(1 - z.1) / (2 * z.1 - 1)⌋ = a`. -/
theorem mem_hurwitzDelta3Digit_iff {a : ℕ} (ha : 1 ≤ a) {z : ℝ × ℝ} :
    z ∈ hurwitzDelta3Digit a ↔ z ∈ hurwitzHitSet 3 ∧ ⌊(1 - z.1) / (2 * z.1 - 1)⌋ = (a : ℤ) := by
  rw [hurwitzDelta3Digit_def, mem_inter_iff, mem_preimage]
  refine and_congr_right fun h3 ↦ ?_
  rw [mem_nakadaVerticalRect_iff_floor (iterate_nakadaMap_mem_nakadaDomain h3.1.1 2) ha,
    iterate_nakadaMap_fst]
  obtain ⟨hx_gt, hx_lt⟩ := hurwitzHitSet_three_fst_mem h3
  obtain ⟨hv1, hv1_next⟩ := hurwitzHitSet_three_subset h3
  obtain ⟨_, _, hgm1, hgm1_pos⟩ := gaussMap_of_V1 hv1
  obtain ⟨_, _, hgm2, _⟩ := gaussMap_of_V1 hv1_next
  rw [nakadaMap_fst] at hgm2
  have hinv : 1 / gaussMap^[2] z.1 = (1 - z.1) / (2 * z.1 - 1) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hgm2, hgm1]
    have hgm1_ne : z.1⁻¹ - 1 ≠ 0 := by rw [← hgm1]; exact hgm1_pos.ne'
    field_simp [show z.1 ≠ 0 by linarith, show 1 - z.1 ≠ 0 by linarith,
      show 2 * z.1 - 1 ≠ 0 by linarith, hgm1_ne]
    ring
  rw [hinv]

/-- Emptiness of `hurwitzDelta22Digit a` for `a ∈ {1, 2, 3}`. -/
theorem hurwitzDelta22Digit_eq_empty {a : ℕ} (ha : a ∈ ({1, 2, 3} : Finset ℕ)) :
    hurwitzDelta22Digit a = ∅ := by
  have ha13 : 1 ≤ a ∧ a ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  ext z
  simp only [mem_empty_iff_false, iff_false]
  intro hz
  obtain ⟨h22, hfl⟩ := (mem_hurwitzDelta22Digit_iff ha13.1).mp hz
  rw [hurwitzDelta22_eq] at h22
  obtain ⟨hzH, hge, hx_lt⟩ := h22
  have hlt4 : z.1 / (1 - 2 * z.1) < 4 := by
    have hlt := (Int.floor_eq_iff.mp hfl).2
    have ha3R : (a : ℝ) ≤ 3 := by exact_mod_cast ha13.2
    push_cast at hlt; linarith
  have hx_lt49 : z.1 < 4 / 9 := by
    have hmul := (div_lt_iff₀ (by linarith : 0 < 1 - 2 * z.1)).mp hlt4; linarith
  have h49_lt : (4 : ℝ) / 9 < 1 / Real.sqrt 5 := by
    rw [div_lt_div_iff₀ (by norm_num) sqrt_five_pos]; nlinarith [sq_sqrt_five, sqrt_five_pos]
  have hinv_le := one_div_le_one_div_of_le (by linarith [two_lt_sqrt_five, hzH.1.2.2])
    (by linarith [hzH.1.2.1] : Real.sqrt 5 - z.2 ≤ Real.sqrt 5)
  linarith

private lemma mem_hurwitzRegion_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (x, 0) ∈ hurwitzRegion :=
  mem_hurwitzRegion_iff.mpr
    ⟨⟨⟨hx0, hx1⟩, ⟨le_rfl, zero_le_one⟩⟩, by rw [approxFunc_zero_right]; exact inv_sqrt_five_pos⟩

/-- Nonemptiness of `hurwitzDelta1Digit a` for every `1 ≤ a`. -/
theorem hurwitzDelta1Digit_nonempty {a : ℕ} (ha : 1 ≤ a) : (hurwitzDelta1Digit a).Nonempty := by
  rcases ha.eq_or_lt with rfl | ha2
  · refine ⟨(11 / 20, 1 / 2), (mem_hurwitzDelta1Digit_iff le_rfl).mpr
      ⟨?_, by rw [Int.floor_eq_iff]; norm_num⟩⟩
    rw [hurwitzHitSet_one_eq]
    refine ⟨mem_hurwitzRegion_iff.mpr
      ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩, ?_⟩
    · rw [approxFunc_def, div_lt_div_iff₀ (by norm_num) sqrt_five_pos]
      nlinarith [sq_sqrt_five, sqrt_five_pos]
    · rw [lt_div_iff₀ (by linarith [two_lt_sqrt_five])]; nlinarith [sq_sqrt_five, sqrt_five_pos]
  · set x : ℝ := 2 / (2 * (a : ℝ) + 1)
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    have hden_pos : 0 < 2 * (a : ℝ) + 1 := by positivity
    refine ⟨(x, 0), (mem_hurwitzDelta1Digit_iff ha).mpr ⟨?_, by
      rw [Int.floor_eq_iff, Int.cast_natCast, one_div_div]; exact ⟨by linarith, by linarith⟩⟩⟩
    rw [hurwitzHitSet_one_eq]
    refine ⟨mem_hurwitzRegion_zero (by positivity) ((div_lt_one hden_pos).mpr (by linarith)), ?_⟩
    rw [sub_zero, div_lt_div_iff₀ hden_pos sqrt_five_pos]; nlinarith [sq_sqrt_five, sqrt_five_pos]

/-- Nonemptiness of `hurwitzDelta21Digit a` for every `1 ≤ a`. -/
theorem hurwitzDelta21Digit_nonempty {a : ℕ} (ha : 1 ≤ a) : (hurwitzDelta21Digit a).Nonempty := by
  set x : ℝ := (2 * (a : ℝ) + 1) / (2 * (a : ℝ) + 3)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hden_pos : 0 < 2 * (a : ℝ) + 3 := by positivity
  have hratio : x / (1 - x) = (2 * (a : ℝ) + 1) / 2 := by
    dsimp [x]; field_simp [hden_pos.ne']; ring
  refine ⟨(x, 0), (mem_hurwitzDelta21Digit_iff ha).mpr ⟨?_, by
    rw [hratio, Int.floor_eq_iff, Int.cast_natCast]; exact ⟨by linarith, by linarith⟩⟩⟩
  rw [hurwitzDelta21_eq]
  refine ⟨mem_hurwitzRegion_zero (by positivity) ((div_lt_one hden_pos).mpr (by linarith)), ?_⟩
  dsimp [x]; rw [mul_zero, zero_add, mul_zero, zero_add, div_lt_div_iff₀ sqrt_five_pos hden_pos]
  nlinarith [sq_sqrt_five, sqrt_five_pos]

/-- Nonemptiness of `hurwitzDelta22Digit a` for every `4 ≤ a`. -/
theorem hurwitzDelta22Digit_nonempty {a : ℕ} (ha : 4 ≤ a) : (hurwitzDelta22Digit a).Nonempty := by
  set x : ℝ := (2 * (a : ℝ) + 1) / (4 * (a : ℝ) + 4)
  have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hden_pos : 0 < 4 * (a : ℝ) + 4 := by positivity
  have hratio : x / (1 - 2 * x) = (2 * (a : ℝ) + 1) / 2 := by
    dsimp [x]; field_simp [hden_pos.ne']; ring
  refine ⟨(x, 0), (mem_hurwitzDelta22Digit_iff (by omega)).mpr ⟨?_, by
    rw [hratio, Int.floor_eq_iff, Int.cast_natCast]; exact ⟨by linarith, by linarith⟩⟩⟩
  rw [hurwitzDelta22_eq]
  refine ⟨mem_hurwitzRegion_zero (by positivity) ((div_lt_one hden_pos).mpr (by linarith)), ?_, ?_⟩
  · rw [sub_zero, div_le_div_iff₀ sqrt_five_pos hden_pos]; nlinarith [sq_sqrt_five, sqrt_five_pos]
  · rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith

private lemma mem_hurwitzHitSet_three_of_lin {x y : ℝ}
    (hx_gt : 1 / 2 < x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : y * Real.sqrt 5 < 1 + x * y) (h2 : 1 ≤ x * (Real.sqrt 5 - y))
    (h3 : x * ((Real.sqrt 5 + 1) * y + Real.sqrt 5) ≤ Real.sqrt 5 * y + Real.sqrt 5 - 1) :
    (x, y) ∈ hurwitzHitSet 3 := by
  rw [hurwitzHitSet_three_eq]
  have hzH : (x, y) ∈ hurwitzRegion := mem_hurwitzRegion_iff.mpr
    ⟨⟨⟨by linarith, hx1⟩, ⟨hy0, hy1⟩⟩, by
      rw [approxFunc_def, div_lt_div_iff₀ (by nlinarith) sqrt_five_pos, one_mul]; exact h1⟩
  have hge1 := (div_le_iff₀ (by linarith [two_lt_sqrt_five])).mpr h2
  have hleL := (le_div_iff₀ (by nlinarith [sqrt_five_pos])).mpr h3
  refine ⟨⟨hzH, fun hu ↦ hu.elim ?_ ?_⟩, hx_gt.ne'⟩
  · rw [hurwitzHitSet_one_eq]; rintro ⟨_, hlt⟩; linarith
  · rw [hurwitzHitSet_two_eq_union, mem_union, hurwitzDelta21_eq, hurwitzDelta22_eq]
    rintro (⟨_, hlt⟩ | ⟨_, _, hlt⟩) <;> linarith

/-- Nonemptiness of `hurwitzDelta3Digit a` for every `1 ≤ a`. -/
theorem hurwitzDelta3Digit_nonempty {a : ℕ} (ha : 1 ≤ a) : (hurwitzDelta3Digit a).Nonempty := by
  have h3cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a := by omega
  rcases h3cases with rfl | rfl | rfl | ha4
  · refine ⟨(8 / 13, 3 / 5), (mem_hurwitzDelta3Digit_iff le_rfl).mpr
      ⟨mem_hurwitzHitSet_three_of_lin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ?_ ?_ ?_, by rw [Int.floor_eq_iff]; norm_num⟩⟩
      <;> nlinarith [sq_sqrt_five, sqrt_five_pos]
  · refine ⟨(3 / 5, 1 / 2), (mem_hurwitzDelta3Digit_iff (by omega)).mpr
      ⟨mem_hurwitzHitSet_three_of_lin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ?_ ?_ ?_, by rw [Int.floor_eq_iff]; norm_num⟩⟩
      <;> nlinarith [sq_sqrt_five, sqrt_five_pos]
  · refine ⟨(4 / 7, 1 / 3), (mem_hurwitzDelta3Digit_iff (by omega)).mpr
      ⟨mem_hurwitzHitSet_three_of_lin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ?_ ?_ ?_, by rw [Int.floor_eq_iff]; norm_num⟩⟩
      <;> nlinarith [sq_sqrt_five, sqrt_five_pos]
  · set x : ℝ := (2 * (a : ℝ) + 3) / (4 * (a : ℝ) + 4)
    have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha4
    have hden_pos : 0 < 4 * (a : ℝ) + 4 := by positivity
    refine ⟨(x, 0), (mem_hurwitzDelta3Digit_iff ha).mpr ⟨?_, ?_⟩⟩
    · refine mem_hurwitzHitSet_three_of_lin
        (by rw [div_lt_div_iff₀ (by norm_num) hden_pos]; linarith)
        ((div_lt_one hden_pos).mpr (by linarith)) le_rfl zero_le_one (by norm_num) ?_ ?_
      · rw [sub_zero, ← div_le_iff₀ sqrt_five_pos, div_le_div_iff₀ sqrt_five_pos hden_pos]
        nlinarith [sq_sqrt_five, sqrt_five_pos]
      · dsimp only [x]
        rw [mul_zero, zero_add, mul_zero, zero_add, ← le_div_iff₀ sqrt_five_pos,
          div_le_div_iff₀ hden_pos sqrt_five_pos]
        nlinarith [sq_sqrt_five, sqrt_five_pos]
    · have hratio : (1 - x) / (2 * x - 1) = (2 * (a : ℝ) + 1) / 2 := by
        dsimp only [x]; field_simp [hden_pos.ne']; ring
      rw [hratio, Int.floor_eq_iff, Int.cast_natCast]; exact ⟨by linarith, by linarith⟩

/-- Explicit induced transfer matrix on `hurwitzDelta1Digit a`: `[[0, 1], [1, a]]`. -/
theorem inducedMatrix_hurwitz_delta1 {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ hurwitzDelta1Digit a) :
    inducedMatrix hurwitzRegion z = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (0 : ℤ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => (a : ℤ) := by
  have hht : (hittingTime hurwitzRegion z).toNat = 1 := by rw [hz.1.2]; rfl
  rw [inducedMatrix_def, hht, cfBlockMatrix_def, show List.Ico 1 2 = [1] by rfl,
    List.map_singleton, cfDigit_one_eq_of_mem_nakadaVerticalRect hz.2, cfMatrixProd_singleton]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit induced transfer matrix on `hurwitzDelta21Digit a`: `[[1, a], [1, a + 1]]`. -/
theorem inducedMatrix_hurwitz_delta21 {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ hurwitzDelta21Digit a) :
    inducedMatrix hurwitzRegion z = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (1 : ℤ) | 0, 1 => (a : ℤ) | 1, 0 => 1 | 1, 1 => (a : ℤ) + 1 := by
  have hht : (hittingTime hurwitzRegion z).toNat = 2 := by rw [hz.1.1.2]; rfl
  have hd2 : cfDigit z.1 2 = a := by
    have h := cfDigit_one_eq_of_mem_nakadaVerticalRect hz.2
    rwa [nakadaMap_fst, cfDigit_gaussMap z.1 0] at h
  rw [inducedMatrix_def, hht, cfBlockMatrix_def, show List.Ico 1 3 = [1, 2] by rfl,
    List.map_cons, List.map_singleton, cfDigit_one_eq_of_mem_nakadaVerticalRect hz.1.2, hd2,
    cfMatrixProd_cons, cfMatrixProd_singleton]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Explicit induced transfer matrix on `hurwitzDelta22Digit a`: `[[1, a], [2, 2 * a + 1]]`. -/
theorem inducedMatrix_hurwitz_delta22 {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ hurwitzDelta22Digit a) :
    inducedMatrix hurwitzRegion z = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => (a : ℤ) | 1, 0 => 2 | 1, 1 => 2 * (a : ℤ) + 1 := by
  have hht : (hittingTime hurwitzRegion z).toNat = 2 := by rw [hz.1.1.2]; rfl
  have hd2 : cfDigit z.1 2 = a := by
    have h := cfDigit_one_eq_of_mem_nakadaVerticalRect hz.2
    rwa [nakadaMap_fst, cfDigit_gaussMap z.1 0] at h
  rw [inducedMatrix_def, hht, cfBlockMatrix_def, show List.Ico 1 3 = [1, 2] by rfl,
    List.map_cons, List.map_singleton, cfDigit_one_eq_of_mem_nakadaVerticalRect hz.1.2, hd2,
    cfMatrixProd_cons, cfMatrixProd_singleton]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, two_mul, add_comm, add_assoc]

/-- Explicit induced transfer matrix on `hurwitzDelta3Digit a`: `[[1, a + 1], [2, 2 * a + 1]]`. -/
theorem inducedMatrix_hurwitz_delta3 {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ hurwitzDelta3Digit a) :
    inducedMatrix hurwitzRegion z = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => (a : ℤ) + 1 | 1, 0 => 2 | 1, 1 => 2 * (a : ℤ) + 1 := by
  have hht : (hittingTime hurwitzRegion z).toNat = 3 := by rw [hz.1.2]; rfl
  obtain ⟨hv1, hv1_next⟩ := hurwitzHitSet_three_subset hz.1
  have hd2 : cfDigit z.1 2 = 1 := by
    have h := cfDigit_one_eq_of_mem_nakadaVerticalRect hv1_next
    rwa [nakadaMap_fst, cfDigit_gaussMap z.1 0] at h
  have hd3 : cfDigit z.1 3 = a := by
    have h := cfDigit_one_eq_of_mem_nakadaVerticalRect hz.2
    rwa [iterate_nakadaMap_fst, Function.iterate_succ_apply', Function.iterate_one,
      cfDigit_gaussMap (gaussMap z.1) 0, cfDigit_gaussMap z.1 1] at h
  rw [inducedMatrix_def, hht, cfBlockMatrix_def, show List.Ico 1 4 = [1, 2, 3] by rfl,
    List.map_cons, List.map_cons, List.map_singleton,
    cfDigit_one_eq_of_mem_nakadaVerticalRect hv1, hd2, hd3,
    cfMatrixProd_cons, cfMatrixProd_cons, cfMatrixProd_singleton]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, two_mul, add_comm, add_assoc]

end HurwitzPartition

/-! ### 5. Domain-Authentic Witnesses and Guard-Sharpness Counterexamples -/

section Witnesses

/-- **Joint intended-domain witness on `x = (√5 - 1) / 2`**: `(x, 0)` lies in
`hurwitzDelta21Digit 1`, has transfer matrix `[[1, 1], [1, 2]]`, enters `hurwitzRegion` infinitely
often, and generates a GCF-expansion whose convergents exhaust
`{q : ℚ | Real.approxCoeff x q < 1 / √5}` in strictly increasing denominator order. -/
theorem hurwitz_goldenRatio_witness :
    let x : ℝ := (Real.sqrt 5 - 1) / 2
    (x, 0) ∈ hurwitzDelta21Digit 1 ∧ inducedMatrix hurwitzRegion (x, 0) = Matrix.of (fun i j ↦
      match i, j with | 0, 0 => (1 : ℤ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2) ∧
      EntersInfinitelyOften hurwitzRegion (x, 0) ∧
      IsGcfExpansion x (inducedContraction hurwitzRegion x) ∧
      StrictMono (fun k : ℕ ↦ ((inducedContraction hurwitzRegion x).convs k).den) ∧
      Set.range (inducedContraction hurwitzRegion x).convs =
        {q : ℚ | Real.approxCoeff x q < 1 / Real.sqrt 5} := by
  set x : ℝ := (Real.sqrt 5 - 1) / 2 with hx_def
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [two_lt_sqrt_five], by linarith [sqrt_five_lt_three]⟩
  have hx_irr : Irrational x := by
    convert Real.goldenConj_irrational.neg using 1; simp only [Real.goldenConj]; ring
  have hmem21 : (x, 0) ∈ hurwitzDelta21Digit 1 := by
    refine (mem_hurwitzDelta21Digit_iff le_rfl).mpr ⟨?_, ?_⟩
    · rw [hurwitzDelta21_eq]
      refine ⟨mem_hurwitzRegion_zero hx_oo.1.le hx_oo.2, ?_⟩
      rw [mul_zero, zero_add, mul_zero, zero_add, div_lt_iff₀ sqrt_five_pos, hx_def]
      nlinarith [sq_sqrt_five, two_lt_sqrt_five]
    · have hratio : x / (1 - x) = (Real.sqrt 5 + 1) / 2 := by
        rw [div_eq_iff (by linarith [hx_oo.2]), hx_def]; nlinarith [sq_sqrt_five]
      rw [hratio, Int.floor_eq_iff]; norm_num
      exact ⟨by linarith [two_lt_sqrt_five], by linarith [sqrt_five_lt_three]⟩
  obtain ⟨hinf, hgcf, hsm, hrange⟩ := hurwitz_socf.1 x hx_oo hx_irr
  exact ⟨hmem21, by simpa using inducedMatrix_hurwitz_delta21 hmem21, hinf, hgcf, hsm, hrange⟩

/-- **Guard-sharpness witness for `approxFunc_iterate_nakadaMap`**: at
`z = (0, 1 / 2) ∈ nakadaDomain` and `n = 1`, `approxFunc (nakadaMap^[1] z) = 1 / 2`, whereas the
unguarded rational formula evaluates to `0`. -/
theorem approxFunc_iterate_nakadaMap_guard_witness :
    let z : ℝ × ℝ := (0, 1 / 2)
    z ∈ nakadaDomain ∧ approxFunc (nakadaMap^[1] z) = 1 / 2 ∧
      (-1 : ℝ) ^ 1 *
        (((cfNumSeq (cfDigit z.1) 0 : ℝ) - (cfDenSeq (cfDigit z.1) 0 : ℝ) * z.1) *
          ((cfNumSeq (cfDigit z.1) 0 : ℝ) * z.2 + (cfDenSeq (cfDigit z.1) 0 : ℝ))) /
        (1 + z.1 * z.2) = 0 :=
  ⟨⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩⟩, by simp, by simp⟩

/-- **Boundary-sharpness witness for `hurwitzDelta22`**: `(1 / 2, 0)` belongs to
`(hurwitzRegion \ hurwitzHitSet 1) ∩ nakadaVerticalRect 2` and satisfies
`1 / (Real.sqrt 5 - 0) ≤ 1 / 2`, yet `hittingTime hurwitzRegion (1 / 2, 0) = ⊤`, so
`(1 / 2, 0) ∉ hurwitzDelta22` and `(1 / 2, 0) ∉ hurwitzHitSet 3`. -/
theorem hurwitz_half_boundary_witness :
    let z : ℝ × ℝ := (1 / 2, 0)
    z ∈ (hurwitzRegion \ hurwitzHitSet 1) ∩ nakadaVerticalRect 2 ∧ 1 / (Real.sqrt 5 - z.2) ≤ z.1 ∧
      hittingTime hurwitzRegion z = ⊤ ∧ z ∉ hurwitzDelta22 ∧ z ∉ hurwitzHitSet 3 := by
  set z : ℝ × ℝ := (1 / 2, 0)
  have hzH : z ∈ hurwitzRegion := mem_hurwitzRegion_zero (by norm_num) (by norm_num)
  have hge : 1 / (Real.sqrt 5 - z.2) ≤ z.1 := by simpa [z] using inv_sqrt_five_le_half
  have hne1 : z ∉ hurwitzHitSet 1 := by rw [hurwitzHitSet_one_eq]; rintro ⟨_, hlt⟩; linarith
  have hv2 : z ∈ nakadaVerticalRect 2 :=
    ⟨⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩, hzH.1⟩
  have htop : hittingTime hurwitzRegion z = ⊤ :=
    hittingTime_hurwitzRegion_half_eq_top le_rfl (by linarith [two_lt_sqrt_five])
  exact ⟨⟨⟨hzH, hne1⟩, hv2⟩, hge, htop,
    fun h22 ↦ ENat.top_ne_natCast 2 (htop.symm.trans h22.1.2),
    fun h3 ↦ ENat.top_ne_natCast 3 (htop.symm.trans h3.2)⟩

end Witnesses

end Papers.arxiv_2508_19743
