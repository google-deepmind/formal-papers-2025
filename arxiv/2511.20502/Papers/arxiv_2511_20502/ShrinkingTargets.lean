module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Jové, Mateo Mencía, "On the
   convergence of boundary points for hyperbolic inner functions", arXiv:2511.20502,
   https://arxiv.org/abs/2511.20502. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerFunction.Radial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Shrinking Targets and Möbius Recentering on the Unit Circle

Formalizes Section 2 of Anna Jové and Mateo Mencía, *"On the convergence of boundary points for
hyperbolic inner functions"* (`arXiv:2511.20502`), built directly on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`Metric.ball (0 : ℂ) 1`, `Complex.unitCircleSet`,
`Complex.unitCircleMeasure`, `Complex.innerRadialMap`, `Complex.IsInnerFunction`,
`TauCeti.planarPoissonIntegral`).

## Main declarations

- `openCircleArc`, `closedCircleArc`, `IsCircleArc`, `arcLength`: arcs of `∂𝔻` and their
  unnormalized arc length (`|I| = 2π λ(I)`).
- `IsShrinkingTarget`, `HitsTarget`: Definition 2.1.
- `ae_not_hitsTarget_of_summable`: Lemma 2.2, proved unconditionally under standard
  Lean axioms for all sequences of holomorphic self-maps of `𝔻` fixing `0`.
- `moebiusAtOrigin`, `moebiusAtOriginInv`, `two_mul_sin_half_arcLength_preimage_moebiusAtOrigin`:
  Lemma 2.3 on the Möbius recentering `M_n` sending `0` to `f^[n] 0` and the chord
  formula for `|M_n⁻¹(J_n)|`.

## Source correspondence

- `main.tex` (`arXiv:2511.20502v2`), Section 2:
  - Definition 2.1 (`110–117`): `IsShrinkingTarget`, `HitsTarget`.
  - Lemma 2.2 (`121–127`): `ae_not_hitsTarget_of_summable`.
  - Lemma 2.3 (`132–143`): `moebiusAtOrigin`,
    `two_mul_sin_half_arcLength_preimage_moebiusAtOrigin`.

## Formalization Notes

None in Section 2 (note `\theta` in `\theta_n < \varphi_n < \theta + 2\pi` at `main.tex:137`
is understood as `\theta_n`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2511_20502

/-! ### Circle Arcs, Arc Length, and Shrinking Targets (Definition 2.1) -/

section CircleArcs

/-- Open arc `(e^{iθ}, e^{iφ})` on `Complex.unitCircleSet`. -/
@[expose] def openCircleArc (θ φ : ℝ) : Set ℂ :=
  Complex.unitCircleParam '' Set.Ioo θ φ

/-- Closed arc `[e^{iθ}, e^{iφ}]` on `Complex.unitCircleSet`. -/
@[expose] def closedCircleArc (θ φ : ℝ) : Set ℂ :=
  Complex.unitCircleParam '' Set.Icc θ φ

/-- Definitional formula for `openCircleArc`. -/
theorem openCircleArc_def (θ φ : ℝ) :
    openCircleArc θ φ = Complex.unitCircleParam '' Set.Ioo θ φ := rfl

/-- Definitional formula for `closedCircleArc`. -/
theorem closedCircleArc_def (θ φ : ℝ) :
    closedCircleArc θ φ = Complex.unitCircleParam '' Set.Icc θ φ := rfl

/-- An arc `I ⊆ ∂𝔻` parameterized by endpoints `θ ≤ φ ≤ θ + 2π`, allowing open, closed, or
half-open endpoint conventions. -/
@[expose] def IsCircleArc (I : Set ℂ) : Prop :=
  ∃ θ φ : ℝ, θ ≤ φ ∧ φ ≤ θ + 2 * π ∧ openCircleArc θ φ ⊆ I ∧ I ⊆ closedCircleArc θ φ

/-- Unnormalized arc length `|I| = 2π λ(I)` relative to `Complex.unitCircleMeasure`. -/
@[expose] def arcLength (I : Set ℂ) : ℝ :=
  2 * π * Complex.unitCircleMeasure.real I

/-- Definitional formula for `arcLength`. -/
theorem arcLength_def (I : Set ℂ) :
    arcLength I = 2 * π * Complex.unitCircleMeasure.real I := rfl

/-- `arcLength` is nonnegative. -/
theorem arcLength_nonneg (I : Set ℂ) : 0 ≤ arcLength I :=
  mul_nonneg Real.two_pi_pos.le measureReal_nonneg

/-- `arcLength` is bounded above by `2 * π`. -/
theorem arcLength_le_two_pi (I : Set ℂ) : arcLength I ≤ 2 * π := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hle : Complex.unitCircleMeasure.real I ≤ 1 := measureReal_le_one
  rw [arcLength_def]
  nlinarith [Real.two_pi_pos]

/-- `arcLength` is monotone on arbitrary sets (`unitCircleMeasure` is finite). -/
theorem arcLength_mono {I J : Set ℂ} (hIJ : I ⊆ J) : arcLength I ≤ arcLength J := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  exact mul_le_mul_of_nonneg_left (measureReal_mono hIJ) Real.two_pi_pos.le

theorem closedCircleArc_subset_unitCircleSet (θ φ : ℝ) :
    closedCircleArc θ φ ⊆ Complex.unitCircleSet := by
  rintro _ ⟨t, _, rfl⟩
  exact Complex.unitCircleParam_mem_unitCircleSet t

theorem openCircleArc_subset_closedCircleArc (θ φ : ℝ) :
    openCircleArc θ φ ⊆ closedCircleArc θ φ :=
  Set.image_mono Set.Ioo_subset_Icc_self

theorem openCircleArc_subset_unitCircleSet (θ φ : ℝ) :
    openCircleArc θ φ ⊆ Complex.unitCircleSet :=
  (openCircleArc_subset_closedCircleArc θ φ).trans (closedCircleArc_subset_unitCircleSet θ φ)

theorem IsCircleArc.subset_unitCircleSet {I : Set ℂ} (hI : IsCircleArc I) :
    I ⊆ Complex.unitCircleSet := by
  rcases hI with ⟨θ, φ, _, _, _, hsub⟩
  exact hsub.trans (closedCircleArc_subset_unitCircleSet θ φ)

theorem isClosed_closedCircleArc (θ φ : ℝ) : IsClosed (closedCircleArc θ φ) :=
  (isCompact_Icc.image Complex.continuous_unitCircleParam).isClosed

theorem measurableSet_closedCircleArc (θ φ : ℝ) : MeasurableSet (closedCircleArc θ φ) :=
  (isClosed_closedCircleArc θ φ).measurableSet

theorem openCircleArc_isCircleArc {θ φ : ℝ} (hθφ : θ ≤ φ) (hφθ : φ ≤ θ + 2 * π) :
    IsCircleArc (openCircleArc θ φ) :=
  ⟨θ, φ, hθφ, hφθ, Subset.rfl, openCircleArc_subset_closedCircleArc θ φ⟩

theorem closedCircleArc_isCircleArc {θ φ : ℝ} (hθφ : θ ≤ φ) (hφθ : φ ≤ θ + 2 * π) :
    IsCircleArc (closedCircleArc θ φ) :=
  ⟨θ, φ, hθφ, hφθ, openCircleArc_subset_closedCircleArc θ φ, Subset.rfl⟩

theorem unitCircleParam_add_two_pi_mul_int (t : ℝ) (k : ℤ) :
    Complex.unitCircleParam (t + 2 * π * k) = Complex.unitCircleParam t := by
  rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def,
    show Complex.I * ((t + 2 * π * (k : ℝ) : ℝ) : ℂ) =
      Complex.I * (t : ℂ) + (k : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem unitCircleParam_periodic : Function.Periodic Complex.unitCircleParam (2 * π) :=
  fun t ↦ by simpa [Int.cast_one, mul_one] using unitCircleParam_add_two_pi_mul_int t 1

theorem unitCircleParam_eq_iff_exists_int {t u : ℝ} :
    Complex.unitCircleParam t = Complex.unitCircleParam u ↔
      ∃ k : ℤ, t = u + 2 * π * k := by
  rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : (t : ℂ) = (u : ℂ) + (2 * π * (k : ℝ) : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hk)
    exact_mod_cast hmul
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

theorem exists_mem_Ico_unitCircleParam_eq {z : ℂ} (hz : z ∈ Complex.unitCircleSet)
    (a : ℝ) : ∃ t ∈ Set.Ico a (a + 2 * π), Complex.unitCircleParam t = z := by
  obtain ⟨θ, _, rfl⟩ : z ∈ circleMap 0 1 '' Set.Ioc 0 (2 * π) := by
    rw [image_circleMap_Ioc, abs_one]
    exact Complex.unitCircleSet_def ▸ hz
  rw [← Complex.unitCircleParam_eq_circleMap]
  let k : ℤ := Int.floor ((θ - a) / (2 * π))
  have hk_le : (k : ℝ) ≤ (θ - a) / (2 * π) := Int.floor_le _
  have hlt_k : (θ - a) / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2pi := Real.two_pi_pos
  have ha1 : a ≤ θ - 2 * π * k := by
    have := (le_div_iff₀ h2pi).mp hk_le
    linarith
  have ha2 : θ - 2 * π * k < a + 2 * π := by
    have := (div_lt_iff₀ h2pi).mp hlt_k
    linarith
  refine ⟨θ - 2 * π * k, ⟨ha1, ha2⟩, ?_⟩
  simpa [sub_eq_add_neg, mul_neg] using unitCircleParam_add_two_pi_mul_int θ (-k)

private lemma unitCircleParam_mem_closedCircleArc_iff {θ φ t : ℝ} (hφθ : φ ≤ θ + 2 * π)
    (ht : t ∈ Set.Ioo θ (θ + 2 * π)) :
    Complex.unitCircleParam t ∈ closedCircleArc θ φ ↔ t ≤ φ := by
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    obtain ⟨k, hk⟩ := unitCircleParam_eq_iff_exists_int.mp hu_eq.symm
    have hlt1 : -(2 * π) < t - u := by linarith [ht.1, hu.2, hφθ]
    have hlt2 : t - u < 2 * π := by linarith [ht.2, hu.1]
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
    have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    subst hk0
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    linarith [hu.2]
  · intro htle
    exact ⟨t, ⟨ht.1.le, htle⟩, rfl⟩

private lemma openCircleArc_eq_unitCircleSet_diff {θ φ : ℝ} (hθφ : θ ≤ φ)
    (hφθ : φ ≤ θ + 2 * π) :
    openCircleArc θ φ =
      if θ = φ then ∅
      else Complex.unitCircleSet \ closedCircleArc φ (θ + 2 * π) := by
  split_ifs with hEq
  · subst hEq
    simp [openCircleArc_def]
  · have hlt : θ < φ := lt_of_le_of_ne hθφ hEq
    ext z
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨Complex.unitCircleParam_mem_unitCircleSet t, ?_⟩
      rintro ⟨u, ⟨hu1, hu2⟩, hu_eq⟩
      obtain ⟨k, hk⟩ := unitCircleParam_eq_iff_exists_int.mp hu_eq
      have hsub1 : -(2 * π) < u - t := by linarith
      have hsub2 : u - t < 2 * π := by linarith
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
      have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
        omega
      subst hk0
      simp only [Int.cast_zero, mul_zero, add_zero] at hk
      linarith
    · rintro ⟨hzS, hzNot⟩
      obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_unitCircleParam_eq hzS φ
      have hgt : θ + 2 * π < t := by
        by_contra hle
        push Not at hle
        exact hzNot ⟨t, ⟨ht.1, hle⟩, rfl⟩
      refine ⟨t - 2 * π, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      simpa [sub_eq_add_neg, mul_neg] using unitCircleParam_add_two_pi_mul_int t (-1)

theorem measurableSet_openCircleArc (θ φ : ℝ) (hθφ : θ ≤ φ) (hφθ : φ ≤ θ + 2 * π) :
    MeasurableSet (openCircleArc θ φ) := by
  rw [openCircleArc_eq_unitCircleSet_diff hθφ hφθ]
  split_ifs
  · exact MeasurableSet.empty
  · exact Complex.measurableSet_unitCircleSet.diff (measurableSet_closedCircleArc φ (θ + 2 * π))

theorem IsCircleArc.measurableSet {I : Set ℂ} (hI : IsCircleArc I) : MeasurableSet I := by
  rcases hI with ⟨θ, φ, hθφ, hφθ, hsub1, hsub2⟩
  have hdiff : (I \ openCircleArc θ φ) ⊆
      ({Complex.unitCircleParam θ, Complex.unitCircleParam φ} : Set ℂ) := by
    rintro z ⟨hzI, hzNot⟩
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hsub2 hzI
    rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · exact Set.mem_insert _ _
    · rcases eq_or_lt_of_le ht2 with rfl | ht2_lt
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · exact (hzNot ⟨t, ⟨ht1_lt, ht2_lt⟩, rfl⟩).elim
  have hfin : (I \ openCircleArc θ φ).Finite :=
    (Set.Finite.insert _ (Set.finite_singleton _)).subset hdiff
  have heq : I = openCircleArc θ φ ∪ (I \ openCircleArc θ φ) :=
    (Set.union_sdiff_cancel hsub1).symm
  rw [heq]
  exact (measurableSet_openCircleArc θ φ hθφ hφθ).union hfin.measurableSet

private lemma unitCircleMeasure_real_eq_intervalIntegral {s : Set ℂ} (hs : MeasurableSet s)
    (a : ℝ) :
    Complex.unitCircleMeasure.real s =
      (2 * π)⁻¹ * ∫ t in a..(a + 2 * π), s.indicator (fun _ : ℂ ↦ (1 : ℝ))
        (Complex.unitCircleParam t) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hmeas : Complex.unitCircleMeasure.real s =
      ∫ z, s.indicator (fun _ : ℂ ↦ (1 : ℝ)) z ∂Complex.unitCircleMeasure := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [hmeas, Complex.integral_unitCircleMeasure_eq, smul_eq_mul]
  congr 1
  have hper : Function.Periodic
      (fun t : ℝ ↦ s.indicator (fun _ : ℂ ↦ (1 : ℝ)) (Complex.unitCircleParam t)) (2 * π) :=
    fun t ↦ by simp [unitCircleParam_periodic t]
  simpa [zero_add] using hper.intervalIntegral_add_eq 0 a

theorem arcLength_eq_sub_of_isCircleArc {I : Set ℂ} {θ φ : ℝ} (hθφ : θ ≤ φ)
    (hφθ : φ ≤ θ + 2 * π) (hsub1 : openCircleArc θ φ ⊆ I)
    (hsub2 : I ⊆ closedCircleArc θ φ) :
    arcLength I = φ - θ := by
  have hI : IsCircleArc I := ⟨θ, φ, hθφ, hφθ, hsub1, hsub2⟩
  rw [arcLength_def, unitCircleMeasure_real_eq_intervalIntegral hI.measurableSet θ,
    ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hle : θ ≤ θ + 2 * π := by linarith [Real.two_pi_pos]
  rw [intervalIntegral.integral_of_le hle,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae : (fun t : ℝ ↦ I.indicator (fun _ : ℂ ↦ (1 : ℝ)) (Complex.unitCircleParam t))
      =ᵐ[volume.restrict (Set.Ioo θ (θ + 2 * π))]
      (Set.Ioo θ φ).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hnull : (volume : Measure ℝ) {t : ℝ | ¬(t ≠ φ)} = 0 := by
      simp [measure_singleton φ]
    filter_upwards [ae_iff.mpr hnull] with t ht hmem
    have hneq : t ≠ φ := ht
    rcases lt_or_gt_of_ne hneq with ht_lt | ht_gt
    · have hp : Complex.unitCircleParam t ∈ openCircleArc θ φ := ⟨t, ⟨hmem.1, ht_lt⟩, rfl⟩
      simp [hsub1 hp, hmem.1, ht_lt]
    · have hp_not : Complex.unitCircleParam t ∉ closedCircleArc θ φ := by
        rw [unitCircleParam_mem_closedCircleArc_iff hφθ hmem]
        exact not_le.mpr ht_gt
      have hpI : Complex.unitCircleParam t ∉ I := fun h ↦ hp_not (hsub2 h)
      simp [hpI, ht_gt.le]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hφθ),
    setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hθφ)]

theorem arcLength_openCircleArc {θ φ : ℝ} (hθφ : θ ≤ φ) (hφθ : φ ≤ θ + 2 * π) :
    arcLength (openCircleArc θ φ) = φ - θ :=
  arcLength_eq_sub_of_isCircleArc hθφ hφθ Subset.rfl (openCircleArc_subset_closedCircleArc θ φ)

theorem arcLength_closedCircleArc {θ φ : ℝ} (hθφ : θ ≤ φ) (hφθ : φ ≤ θ + 2 * π) :
    arcLength (closedCircleArc θ φ) = φ - θ :=
  arcLength_eq_sub_of_isCircleArc hθφ hφθ (openCircleArc_subset_closedCircleArc θ φ) Subset.rfl

/-- Definition 2.1(i): `(I n)` is a shrinking target if each `I n` is an arc of `∂𝔻` and
`|I_n| → 0` as `n → ∞`. -/
@[expose] def IsShrinkingTarget (I : ℕ → Set ℂ) : Prop :=
  (∀ n : ℕ, IsCircleArc (I n)) ∧ Tendsto (fun n : ℕ ↦ arcLength (I n)) atTop (𝓝 0)

/-- Definition 2.1(ii): `(F_n(ζ))` hits the target `(I n)` if `F_n^*(ζ) ∈ I_n` infinitely
often. -/
@[expose] def HitsTarget (F : ℕ → ℂ → ℂ) (I : ℕ → Set ℂ) (ζ : ℂ) : Prop :=
  ∃ᶠ n : ℕ in atTop, Complex.innerRadialMap (F n) ζ ∈ I n

theorem isShrinkingTarget_def (I : ℕ → Set ℂ) :
    IsShrinkingTarget I ↔
      (∀ n : ℕ, IsCircleArc (I n)) ∧ Tendsto (fun n : ℕ ↦ arcLength (I n)) atTop (𝓝 0) :=
  Iff.rfl

theorem hitsTarget_def (F : ℕ → ℂ → ℂ) (I : ℕ → Set ℂ) (ζ : ℂ) :
    HitsTarget F I ζ ↔ ∃ᶠ n : ℕ in atTop, Complex.innerRadialMap (F n) ζ ∈ I n :=
  Iff.rfl

end CircleArcs

/-! ### Lemma 2.2: Borel–Cantelli Non-Hitting Criterion -/

section BEFA

private def radialSeq (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2)

private lemma radialSeq_pos (m : ℕ) : 0 < radialSeq m := by
  have h : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (m : ℕ) : radialSeq m < 1 :=
  sub_lt_self 1 (by positivity)

private lemma radialSeq_mul_mem_ball (m : ℕ) {ξ : ℂ} (hξ : ξ ∈ Complex.unitCircleSet) :
    (radialSeq m : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos m).le,
    Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
  exact radialSeq_lt_one m

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) := by
  have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun m ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 : Tendsto radialSeq atTop (𝓝 1) := by
    change Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
    (Eventually.of_forall radialSeq_lt_one)

private lemma unitCircleMeasure_preimage_closed_le {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hF_maps : MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hF0 : F 0 = 0)
    {K : Set ℂ} (hKc : IsClosed K) (hKs : K ⊆ Complex.unitCircleSet) :
    Complex.unitCircleMeasure (Complex.innerRadialMap F ⁻¹' K) ≤ Complex.unitCircleMeasure K := by
  classical
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  by_cases hKne : K.Nonempty
  · let g : ℕ → ℂ → ℝ := fun k z ↦ max 0 (1 - ((k + 1 : ℕ) : ℝ) * Metric.infDist z K)
    have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))
    have hg_nonneg : ∀ k z, 0 ≤ g k z := fun k z ↦ le_max_left _ _
    have hg_le_one : ∀ k z, g k z ≤ 1 := fun k z ↦
      max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg))
    have hg_on_K : ∀ k, ∀ z ∈ K, g k z = 1 := fun k z hz ↦ by
      simp [g, Metric.infDist_zero_of_mem hz]
    have hbh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) F :=
      ⟨hF_diff, 1, zero_le_one, fun z hz ↦ (mem_ball_zero_iff.mp (hF_maps hz)).le⟩
    have hrad := Complex.ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh
    have hrest : Complex.unitCircleMeasure.restrict Complex.unitCircleSet =
        Complex.unitCircleMeasure := by
      ext s hs
      rw [Measure.restrict_apply hs]
      exact measure_congr (Complex.ae_mem_unitCircleSet.mono fun x hx ↦ by simp [hx])
    have hmean : ∀ k : ℕ,
        Complex.unitCircleMeasure.real (Complex.innerRadialMap F ⁻¹' K) ≤
          ∫ ξ, g k ξ ∂Complex.unitCircleMeasure := by
      intro k
      let u : ℂ → ℝ := TauCeti.planarPoissonIntegral (g k) 0 1
      let U : ℂ → ℝ := fun w ↦ if w ∈ ball (0 : ℂ) 1 then u w else g k w
      have hu_nonneg : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ u w := fun w hw ↦
        TauCeti.planarPoissonIntegral_nonneg (by simpa using hw) fun z _ ↦ hg_nonneg k z
      have hu_le_one : ∀ w ∈ ball (0 : ℂ) 1, u w ≤ 1 := fun w hw ↦ by
        calc u w ≤ TauCeti.planarPoissonIntegral (fun _ ↦ 1) 0 1 w :=
              TauCeti.planarPoissonIntegral_mono
                ((hg_cont k).continuousOn.circleIntegrable zero_le_one)
                (continuousOn_const.circleIntegrable zero_le_one) (by simpa using hw)
                fun z _ ↦ hg_le_one k z
          _ = 1 := TauCeti.planarPoissonIntegral_const (by simpa using hw) 1
      have hU_nonneg : ∀ w, 0 ≤ U w := fun w ↦ by
        dsimp only [U]; split_ifs with hw
        · exact hu_nonneg w hw
        · exact hg_nonneg k w
      have hU_le_one : ∀ w, U w ≤ 1 := fun w ↦ by
        dsimp only [U]; split_ifs with hw
        · exact hu_le_one w hw
        · exact hg_le_one k w
      have hF_an : AnalyticOnNhd ℂ
          (fun z ↦ Real.circleAverage
            (fun ζ ↦ herglotzRieszKernel 0 z ζ • (g k ζ : ℂ)) 0 1) (ball (0 : ℂ) 1) :=
        (analyticOnNhd_circleAverage_herglotzRieszKernel_smul
          ((Complex.continuous_ofReal.comp (hg_cont k)).continuousOn.circleIntegrable
            zero_le_one)).mono fun z hz hzs ↦
          (mem_ball_zero_iff.mp hz).ne (by simpa [mem_sphere_zero_iff_norm] using hzs)
      have hu_eq_re : ∀ w ∈ ball (0 : ℂ) 1,
          u w = (Real.circleAverage
            (fun ζ ↦ herglotzRieszKernel 0 w ζ • (g k ζ : ℂ)) 0 1).re := fun w hw ↦ by
        dsimp only [u]
        rw [TauCeti.planarPoissonIntegral_def,
          re_circleAverage_herglotzRieszKernel_smul
            ((hg_cont k).continuousOn.circleIntegrable zero_le_one)
            (by simpa [mem_sphere_zero_iff_norm] using (mem_ball_zero_iff.mp hw).ne)]
        exact Real.circleAverage_congr_sphere fun ζ _ ↦ by
          simp [poissonKernel_eq_re_herglotzRieszKernel]
      have hu_harm : HarmonicOnNhd u (ball (0 : ℂ) 1) :=
        (TauCeti.harmonicOnNhd_planarPoissonIntegral
          ((hg_cont k).continuousOn.circleIntegrable zero_le_one)).mono fun z hz hzs ↦
          (mem_ball_zero_iff.mp hz).ne (by simpa [mem_sphere_zero_iff_norm] using hzs)
      have hmean_m : ∀ m : ℕ,
          ∫ ξ, u (F ((radialSeq m : ℂ) * ξ)) ∂Complex.unitCircleMeasure = u 0 := fun m ↦ by
        have hr0 := radialSeq_pos m
        have hr1 := radialSeq_lt_one m
        have hharm_r : HarmonicOnNhd (fun z : ℂ ↦ u (F ((radialSeq m : ℂ) * z)))
            (closedBall (0 : ℂ) 1) := by
          intro z hz
          have hmz : (radialSeq m : ℂ) * z ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
            nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
          have hscale : AnalyticAt ℂ (fun y : ℂ ↦ (radialSeq m : ℂ) * y) z :=
            analyticAt_const.mul analyticAt_id
          have hcomp := ((hF_an (F ((radialSeq m : ℂ) * z)) (hF_maps hmz)).comp
            ((hF_diff.analyticOnNhd isOpen_ball) _ hmz)).comp hscale
          have hopen : IsOpen ((fun y : ℂ ↦ (radialSeq m : ℂ) * y) ⁻¹' ball (0 : ℂ) 1) :=
            isOpen_ball.preimage (continuous_const.mul continuous_id)
          have heq_loc : (fun y : ℂ ↦ u (F ((radialSeq m : ℂ) * y))) =ᶠ[𝓝 z]
              fun y ↦ (Real.circleAverage
                (fun ζ ↦ herglotzRieszKernel 0 (F ((radialSeq m : ℂ) * y)) ζ • (g k ζ : ℂ))
                0 1).re := by
            filter_upwards [hopen.mem_nhds hmz] with y hy
            exact hu_eq_re (F ((radialSeq m : ℂ) * y)) (hF_maps hy)
          exact (harmonicAt_congr_nhds heq_loc).mpr hcomp.harmonicAt_re
        have hca := hharm_r.circleAverage_poissonKernel_smul (mem_ball_self one_pos)
        simp only [mul_zero, hF0] at hca
        rw [Complex.integral_unitCircleMeasure_eq_circleAverage, ← hca]
        refine Real.circleAverage_congr_sphere fun ξ hξ ↦ ?_
        have hξn : ‖ξ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hξ
        simp [poissonKernel_def, hξn]
      have hseq_meas : ∀ m : ℕ,
          AEStronglyMeasurable (fun ξ : ℂ ↦ u (F ((radialSeq m : ℂ) * ξ)))
            Complex.unitCircleMeasure := fun m ↦ by
        have hcont_r : ContinuousOn (fun ξ : ℂ ↦ u (F ((radialSeq m : ℂ) * ξ)))
            Complex.unitCircleSet := by
          have hu_c : ContinuousOn u (ball (0 : ℂ) 1) :=
            fun w hw ↦ (hu_harm w hw).1.continuousAt.continuousWithinAt
          exact hu_c.comp (hF_diff.continuousOn.comp
            (continuous_const.mul continuous_id).continuousOn fun ξ hξ ↦
              radialSeq_mul_mem_ball m hξ) fun ξ hξ ↦ hF_maps (radialSeq_mul_mem_ball m hξ)
        exact hrest ▸ hcont_r.aestronglyMeasurable Complex.measurableSet_unitCircleSet
      have hseq_tend : ∀ᵐ ξ ∂Complex.unitCircleMeasure,
          Tendsto (fun m : ℕ ↦ u (F ((radialSeq m : ℂ) * ξ))) atTop
            (𝓝 (U (Complex.innerRadialMap F ξ))) := by
        filter_upwards [Complex.ae_mem_unitCircleSet, hrad] with ξ hξ hξ_rad
        have hseq_lim : Tendsto (fun m : ℕ ↦ F ((radialSeq m : ℂ) * ξ)) atTop
            (𝓝 (Complex.innerRadialMap F ξ)) := hξ_rad.comp tendsto_radialSeq
        have hnorm_le : ‖Complex.innerRadialMap F ξ‖ ≤ 1 :=
          Complex.norm_innerRadialMap_le zero_le_one
            (fun z hz ↦ (mem_ball_zero_iff.mp (hF_maps hz)).le) ξ
        rcases hnorm_le.lt_or_eq with hlt | heq
        · have hmem : Complex.innerRadialMap F ξ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
          dsimp only [U]
          split_ifs
          exact (hu_harm _ hmem).1.continuousAt.tendsto.comp hseq_lim
        · have hsph : Complex.innerRadialMap F ξ ∈ sphere (0 : ℂ) (|(1 : ℝ)|) := by
            simpa [mem_sphere_zero_iff_norm] using heq
          have hnot_mem : Complex.innerRadialMap F ξ ∉ ball (0 : ℂ) 1 := by simp [heq]
          have hwithin : Tendsto (fun m : ℕ ↦ F ((radialSeq m : ℂ) * ξ)) atTop
              (𝓝[ball (0 : ℂ) |1|] Complex.innerRadialMap F ξ) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (Eventually.of_forall fun m ↦ by
                simpa using hF_maps (radialSeq_mul_mem_ball m hξ))
          dsimp only [U]
          split_ifs
          exact (TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1)
            (hg_cont k).continuousOn hsph).comp hwithin
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        hseq_meas (integrable_const _) (fun m ↦ Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦ by
          have hmem := hF_maps (radialSeq_mul_mem_ball m hξ)
          rw [Real.norm_of_nonneg (hu_nonneg _ hmem)]
          exact hu_le_one _ hmem) hseq_tend
      have hu0_eq_int : ∫ ξ, U (Complex.innerRadialMap F ξ) ∂Complex.unitCircleMeasure = u 0 :=
        tendsto_nhds_unique hdom (tendsto_const_nhds.congr fun m ↦ (hmean_m m).symm)
      have hu0_gk : u 0 = ∫ ξ, g k ξ ∂Complex.unitCircleMeasure := by
        dsimp only [u]
        rw [TauCeti.planarPoissonIntegral_def,
          ← Complex.integral_unitCircleMeasure_eq_circleAverage]
        refine integral_congr_ae (Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
        have hξn : ‖ξ‖ = 1 := Complex.mem_unitCircleSet_iff.mp hξ
        simp [poissonKernel_def, hξn]
      have hpre_meas : MeasurableSet (Complex.innerRadialMap F ⁻¹' K) :=
        (Complex.measurable_innerRadialMap hF_diff.continuousOn) hKc.measurableSet
      have hU_meas : Measurable U :=
        Measurable.dite
          hu_harm.continuousOn.domRestrict.measurable
          ((hg_cont k).measurable.comp measurable_subtype_coe)
          measurableSet_ball
      have hU_int : Integrable (fun ξ ↦ U (Complex.innerRadialMap F ξ)) Complex.unitCircleMeasure :=
        Integrable.of_bound
          (hU_meas.comp
            (Complex.measurable_innerRadialMap hF_diff.continuousOn)).aestronglyMeasurable
          1 (Eventually.of_forall fun ξ ↦ by
            rw [Real.norm_of_nonneg (hU_nonneg _)]; exact hU_le_one _)
      have hind_le : (Complex.innerRadialMap F ⁻¹' K).indicator (fun _ : ℂ ↦ (1 : ℝ)) ≤
          fun ξ ↦ U (Complex.innerRadialMap F ξ) := by
        intro ξ
        by_cases hξK : Complex.innerRadialMap F ξ ∈ K
        · have hnot_lt : ¬‖Complex.innerRadialMap F ξ‖ < 1 := by
            linarith [Complex.mem_unitCircleSet_iff.mp (hKs hξK)]
          simp [hξK, U, hg_on_K k _ hξK, hnot_lt]
        · simp [hξK, hU_nonneg]
      calc Complex.unitCircleMeasure.real (Complex.innerRadialMap F ⁻¹' K)
          = ∫ ξ, (Complex.innerRadialMap F ⁻¹' K).indicator (fun _ : ℂ ↦ (1 : ℝ)) ξ
              ∂Complex.unitCircleMeasure := by
            rw [integral_indicator hpre_meas, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ ξ, U (Complex.innerRadialMap F ξ) ∂Complex.unitCircleMeasure :=
            integral_mono ((integrable_const (1 : ℝ)).indicator hpre_meas) hU_int hind_le
        _ = ∫ ξ, g k ξ ∂Complex.unitCircleMeasure := hu0_eq_int.trans hu0_gk
    have hlim_gk : Tendsto (fun k : ℕ ↦ ∫ ξ, g k ξ ∂Complex.unitCircleMeasure) atTop
        (𝓝 (Complex.unitCircleMeasure.real K)) := by
      have hind_eq : Complex.unitCircleMeasure.real K =
          ∫ ξ, K.indicator (fun _ : ℂ ↦ (1 : ℝ)) ξ ∂Complex.unitCircleMeasure := by
        rw [integral_indicator hKc.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      rw [hind_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hg_cont k).aestronglyMeasurable) (integrable_const _)
        (fun k ↦ Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (hg_nonneg k ξ)]; exact hg_le_one k ξ)
        (Eventually.of_forall fun ξ ↦ ?_)
      by_cases hξK : ξ ∈ K
      · simp [hξK, hg_on_K _ _ hξK]
      · simp only [Set.indicator_of_notMem hξK]
        have hd_pos : 0 < Metric.infDist ξ K :=
          (hKc.notMem_iff_infDist_pos hKne).mp hξK
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist ξ K)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        have hle : 1 ≤ ((k + 1 : ℕ) : ℝ) * Metric.infDist ξ K := by
          have hk1 : 1 / Metric.infDist ξ K ≤ ((k + 1 : ℕ) : ℝ) :=
            hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hk)
          exact (div_le_iff₀ hd_pos).mp hk1
        exact max_eq_left (sub_nonpos.mpr hle)
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_gk (Eventually.of_forall hmean)
  · have hempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst hempty
    simp

/-- **Lemma 2.2** (`arXiv:2511.20502v2`, Section 2, citing Benini–Evdoridou–Fagella–Rippon–
Stallard 2024, Theorem A): if `(F n)` is a sequence of holomorphic self-maps of `Metric.ball 0 1`
fixing `0` and `(I n)` is a shrinking target in `∂𝔻` with `∑' n, arcLength (I n)` convergent,
then `F_n^*(ζ)` fails to hit `(I n)` for `Complex.unitCircleMeasure`-almost every `ζ`. -/
theorem ae_not_hitsTarget_of_summable {F : ℕ → ℂ → ℂ}
    (hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1))
    (hF_maps : ∀ n : ℕ, MapsTo (F n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hF0 : ∀ n : ℕ, F n 0 = 0)
    {I : ℕ → Set ℂ} (hI : IsShrinkingTarget I)
    (hsum : Summable (fun n : ℕ ↦ arcLength (I n))) :
    ∀ᵐ ζ ∂Complex.unitCircleMeasure, ¬ HitsTarget F I ζ := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hbound : ∀ n : ℕ,
      Complex.unitCircleMeasure {ζ : ℂ | Complex.innerRadialMap (F n) ζ ∈ I n} ≤
        ENNReal.ofReal ((2 * π)⁻¹ * arcLength (I n)) := by
    intro n
    rcases hI.1 n with ⟨θ, φ, hθφ, hφθ, hsub1, hsub2⟩
    have hK_closed : IsClosed (closedCircleArc θ φ) := isClosed_closedCircleArc θ φ
    have hK_sub : closedCircleArc θ φ ⊆ Complex.unitCircleSet :=
      closedCircleArc_subset_unitCircleSet θ φ
    have hpre : {ζ : ℂ | Complex.innerRadialMap (F n) ζ ∈ I n} ⊆
        Complex.innerRadialMap (F n) ⁻¹' closedCircleArc θ φ :=
      fun _ hζ ↦ hsub2 hζ
    have hlen : arcLength (closedCircleArc θ φ) = arcLength (I n) :=
      (arcLength_closedCircleArc hθφ hφθ).trans
        (arcLength_eq_sub_of_isCircleArc hθφ hφθ hsub1 hsub2).symm
    have hreal : Complex.unitCircleMeasure.real (closedCircleArc θ φ) =
        (2 * π)⁻¹ * arcLength (I n) := by
      rw [← hlen, arcLength_def, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    calc Complex.unitCircleMeasure {ζ : ℂ | Complex.innerRadialMap (F n) ζ ∈ I n}
        ≤ Complex.unitCircleMeasure (Complex.innerRadialMap (F n) ⁻¹' closedCircleArc θ φ) :=
          measure_mono hpre
      _ ≤ Complex.unitCircleMeasure (closedCircleArc θ φ) :=
          unitCircleMeasure_preimage_closed_le (hF_diff n) (hF_maps n) (hF0 n) hK_closed hK_sub
      _ = ENNReal.ofReal (Complex.unitCircleMeasure.real (closedCircleArc θ φ)) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal ((2 * π)⁻¹ * arcLength (I n)) := by rw [hreal]
  have hsum_meas :
      ∑' n : ℕ, Complex.unitCircleMeasure {ζ : ℂ | Complex.innerRadialMap (F n) ζ ∈ I n} ≠ ⊤ := by
    have hsum_r : Summable (fun n : ℕ ↦ (2 * π)⁻¹ * arcLength (I n)) :=
      hsum.mul_left (2 * π)⁻¹
    have hnn : ∀ n : ℕ, 0 ≤ (2 * π)⁻¹ * arcLength (I n) := fun n ↦
      mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (arcLength_nonneg _)
    exact (calc ∑' n : ℕ, Complex.unitCircleMeasure {ζ : ℂ | Complex.innerRadialMap (F n) ζ ∈ I n}
        ≤ ∑' n : ℕ, ENNReal.ofReal ((2 * π)⁻¹ * arcLength (I n)) :=
          tsum_le_tsum hbound
      _ = ENNReal.ofReal (∑' n : ℕ, (2 * π)⁻¹ * arcLength (I n)) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn hsum_r).symm
      _ < ⊤ := ENNReal.ofReal_lt_top).ne
  have hae := ae_eventually_notMem hsum_meas
  filter_upwards [hae] with ζ hζ hhit
  rw [HitsTarget, frequently_atTop] at hhit
  obtain ⟨N, hN⟩ := eventually_atTop.mp hζ
  obtain ⟨n, hn, hmem⟩ := hhit N
  exact hN n hn hmem

end BEFA

/-! ### Lemma 2.3: Möbius Recentering and Circle Arc Chord Length -/

section MoebiusRecentering

/-- The disk automorphism `M_n(z) = (z + f^[n] 0) / (1 + conj(f^[n] 0) * z)` mapping `0` to
`f^[n] 0` (Lemma 2.3). -/
@[expose] def moebiusAtOrigin (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (z + f^[n] 0) / (1 + starRingEnd ℂ (f^[n] 0) * z)

/-- The inverse disk automorphism `M_n⁻¹(w) = (w - f^[n] 0) / (1 - conj(f^[n] 0) * w)` mapping
`f^[n] 0` to `0`. -/
@[expose] def moebiusAtOriginInv (f : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (w - f^[n] 0) / (1 - starRingEnd ℂ (f^[n] 0) * w)

theorem moebiusAtOrigin_def (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    moebiusAtOrigin f n z = (z + f^[n] 0) / (1 + starRingEnd ℂ (f^[n] 0) * z) := rfl

theorem moebiusAtOriginInv_def (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    moebiusAtOriginInv f n w = (w - f^[n] 0) / (1 - starRingEnd ℂ (f^[n] 0) * w) := rfl

@[simp, grind =]
theorem moebiusAtOrigin_zero (f : ℂ → ℂ) : moebiusAtOrigin f 0 = id := by
  ext z; simp [moebiusAtOrigin]

@[simp, grind =]
theorem moebiusAtOriginInv_zero (f : ℂ → ℂ) : moebiusAtOriginInv f 0 = id := by
  ext w; simp [moebiusAtOriginInv]

@[simp, grind =]
theorem moebiusAtOrigin_apply_zero (f : ℂ → ℂ) (n : ℕ) :
    moebiusAtOrigin f n 0 = f^[n] 0 := by
  simp [moebiusAtOrigin]

@[simp, grind =]
theorem moebiusAtOriginInv_apply_iterate_zero (f : ℂ → ℂ) (n : ℕ) :
    moebiusAtOriginInv f n (f^[n] 0) = 0 := by
  simp [moebiusAtOriginInv]

theorem mapsTo_ball_moebiusAtOrigin {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ) :
    MapsTo (moebiusAtOrigin f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha : ‖-(f^[n] 0)‖ < 1 := by
    simpa using mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  intro z hz
  have hm := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hz
  dsimp only [moebiusAtOrigin]
  simpa [sub_neg_eq_add, map_neg, neg_mul] using hm

theorem mapsTo_ball_moebiusAtOriginInv {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ) :
    MapsTo (moebiusAtOriginInv f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha : ‖f^[n] 0‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha

theorem differentiableOn_moebiusAtOriginInv {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ) :
    DifferentiableOn ℂ (moebiusAtOriginInv f n) (ball (0 : ℂ) 1) := by
  have ha : ‖f^[n] 0‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha

private lemma norm_unitDiscMoebius_on_unitCircle {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Complex.unitCircleSet) :
    ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ = 1 := by
  have hz1 : ‖z‖ = 1 := Complex.mem_unitCircleSet_iff.mp hz
  have hden : (1 : ℂ) - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hzc : z * starRingEnd ℂ z = 1 := by rw [mul_comm, Complex.conj_mul', hz1]; norm_num
  have heq : z * (1 - starRingEnd ℂ a * z) = (starRingEnd ℂ z - starRingEnd ℂ a) * z ^ 2 := by
    calc z * (1 - starRingEnd ℂ a * z)
        = (z * starRingEnd ℂ z) * z - starRingEnd ℂ a * z ^ 2 := by rw [hzc]; ring
      _ = (starRingEnd ℂ z - starRingEnd ℂ a) * z ^ 2 := by ring
  have hn := congrArg norm heq
  rw [norm_mul, norm_mul, norm_pow, hz1, one_mul, one_pow, mul_one, ← map_sub,
    Complex.norm_conj] at hn
  exact hn.symm

theorem mapsTo_unitCircleSet_moebiusAtOriginInv {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ) :
    MapsTo (moebiusAtOriginInv f n) Complex.unitCircleSet Complex.unitCircleSet := fun z hz ↦ by
  have ha : ‖f^[n] 0‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  rw [Complex.mem_unitCircleSet_iff]
  exact norm_unitDiscMoebius_on_unitCircle ha hz

theorem mapsTo_unitCircleSet_moebiusAtOrigin {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ) :
    MapsTo (moebiusAtOrigin f n) Complex.unitCircleSet Complex.unitCircleSet := fun z hz ↦ by
  have ha : ‖-(f^[n] 0)‖ < 1 := by
    simpa using mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  rw [Complex.mem_unitCircleSet_iff]
  simpa [moebiusAtOrigin, sub_neg_eq_add, map_neg, neg_mul] using
    norm_unitDiscMoebius_on_unitCircle ha hz

theorem moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    moebiusAtOrigin f n (moebiusAtOriginInv f n w) = w := by
  set a : ℂ := f^[n] 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hden : (1 : ℂ) - starRingEnd ℂ a * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1 ha
  have ha1 : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  dsimp only [moebiusAtOrigin, moebiusAtOriginInv, a]
  have hnum : (w - a) / (1 - starRingEnd ℂ a * w) + a =
      w * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) := by
    rw [div_add' _ _ _ hden]; congr 1; ring
  have hden' : (1 : ℂ) + starRingEnd ℂ a * ((w - a) / (1 - starRingEnd ℂ a * w)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) := by
    rw [mul_div_assoc', one_add_div hden]; congr 1; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ w ha1]

theorem moebiusAtOriginInv_moebiusAtOrigin_of_mem_closedBall {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    moebiusAtOriginInv f n (moebiusAtOrigin f n z) = z := by
  set a : ℂ := f^[n] 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hden : (1 : ℂ) + starRingEnd ℂ a * z ≠ 0 := by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1
        (show ‖-a‖ < 1 by simpa using ha)
  have ha1 : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  dsimp only [moebiusAtOrigin, moebiusAtOriginInv, a]
  have hnum : (z + a) / (1 + starRingEnd ℂ a * z) - a =
      z * (1 - starRingEnd ℂ a * a) / (1 + starRingEnd ℂ a * z) := by
    rw [div_sub' hden]; congr 1; ring
  have hden' : (1 : ℂ) - starRingEnd ℂ a * ((z + a) / (1 + starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 + starRingEnd ℂ a * z) := by
    rw [mul_div_assoc', one_sub_div hden]; congr 1; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ z ha1]

theorem continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {ζ : ℂ} (hζ : ζ ∈ Complex.unitCircleSet) :
    ContinuousAt (moebiusAtOriginInv f n) ζ := by
  set a : ℂ := f^[n] 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  have hden : (1 : ℂ) - starRingEnd ℂ a * ζ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (Complex.mem_unitCircleSet_iff.mp hζ).le ha
  exact (continuousAt_id.sub continuousAt_const).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden

theorem innerRadialMap_moebiusAtOriginInv_of_mem_unitCircleSet {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {ζ : ℂ} (hζ : ζ ∈ Complex.unitCircleSet) :
    Complex.innerRadialMap (moebiusAtOriginInv f n) ζ = moebiusAtOriginInv f n ζ :=
  Complex.innerRadialMap_of_continuousAt hζ
    (continuousAt_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n hζ)

theorem ae_innerRadialMap_moebiusAtOriginInv_comp {f g : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    (hg : Complex.IsInnerFunction g) :
    Complex.innerRadialMap (moebiusAtOriginInv f n ∘ g) =ᵐ[Complex.unitCircleMeasure]
      moebiusAtOriginInv f n ∘ Complex.innerRadialMap g := by
  have hbh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (moebiusAtOriginInv f n) :=
    ⟨differentiableOn_moebiusAtOriginInv hmaps n, 1, zero_le_one,
      fun z hz ↦ (mem_ball_zero_iff.mp (mapsTo_ball_moebiusAtOriginInv hmaps n hz)).le⟩
  filter_upwards [hg.ae_innerRadialMap_comp hbh, hg.ae_mem_unitCircleSet_innerRadialMap] with
    ξ hcomp hmem
  rw [hcomp, Function.comp_apply, Function.comp_apply,
    innerRadialMap_moebiusAtOriginInv_of_mem_unitCircleSet hmaps n hmem]

private lemma norm_unitCircleParam_sub_unitCircleParam {α β : ℝ} (hαβ : α ≤ β)
    (hβα : β ≤ α + 2 * π) :
    ‖Complex.unitCircleParam β - Complex.unitCircleParam α‖ = 2 * Real.sin ((β - α) / 2) := by
  set d : ℝ := (β - α) / 2
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hdpi : d ≤ π := by dsimp [d]; linarith
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hdpi
  have hsin_diff : Complex.exp ((d : ℂ) * Complex.I) - Complex.exp (-(d : ℂ) * Complex.I) =
      2 * ((Real.sin d : ℝ) : ℂ) * Complex.I := by
    have hneg : -(d : ℂ) * Complex.I = ((-d : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp : Complex.unitCircleParam β - Complex.unitCircleParam α =
      Complex.unitCircleParam ((α + β) / 2) * (2 * ((Real.sin d : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def, Complex.unitCircleParam_def]
    have h1 : Complex.I * (β : ℂ) =
        Complex.I * (((α + β) / 2 : ℝ) : ℂ) + (d : ℂ) * Complex.I := by
      dsimp [d]; push_cast; ring
    have h2 : Complex.I * (α : ℂ) =
        Complex.I * (((α + β) / 2 : ℝ) : ℂ) + (-(d : ℂ) * Complex.I) := by
      dsimp [d]; push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, hsin_diff]
  rw [hexp, norm_mul, norm_mul, norm_mul,
    Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet _),
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsin_nn, Complex.norm_I]
  ring

private lemma hasDerivAt_moebius_unitCircleParam {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Complex.unitCircleParam s - a) /
        (1 - starRingEnd ℂ a * Complex.unitCircleParam s))
      (Complex.I * (((1 - ‖a‖ ^ 2) / ‖Complex.unitCircleParam t - a‖ ^ 2 : ℝ) : ℂ) *
        ((Complex.unitCircleParam t - a) /
          (1 - starRingEnd ℂ a * Complex.unitCircleParam t))) t := by
  set z : ℂ := Complex.unitCircleParam t
  have hz1 : ‖z‖ = 1 :=
    Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet t)
  have hzc : z * starRingEnd ℂ z = 1 := by rw [mul_comm, Complex.conj_mul', hz1]; norm_num
  have hden : (1 : ℂ) - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha
  have hz_deriv : HasDerivAt Complex.unitCircleParam (Complex.I * z) t := by
    rw [funext Complex.unitCircleParam_def]
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [Complex.unitCircleParam_def, z, mul_comm] using h1.cexp
  have hm_deriv := (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hden).scomp t hz_deriv
  refine hm_deriv.congr_deriv ?_
  have hnorm_den : ‖(1 : ℂ) - starRingEnd ℂ a * z‖ = ‖z - a‖ := by
    have heq : z * (1 - starRingEnd ℂ a * z) = (starRingEnd ℂ z - starRingEnd ℂ a) * z ^ 2 := by
      calc z * (1 - starRingEnd ℂ a * z)
          = (z * starRingEnd ℂ z) * z - starRingEnd ℂ a * z ^ 2 := by rw [hzc]; ring
        _ = (starRingEnd ℂ z - starRingEnd ℂ a) * z ^ 2 := by ring
    have hn := congrArg norm heq
    rw [norm_mul, norm_mul, norm_pow, hz1, one_mul, one_pow, mul_one, ← map_sub,
      Complex.norm_conj] at hn
    exact hn
  have hden_sq : ((‖z - a‖ ^ 2 : ℝ) : ℂ) =
      (1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ z) := by
    rw [← hnorm_den, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_sub, map_one, map_mul, Complex.conj_conj, mul_comm]
  have ha_sq : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ a * a := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hden2 : (1 : ℂ) - a * starRingEnd ℂ z ≠ 0 := by
    intro h0
    have := congrArg (starRingEnd ℂ) h0
    simp only [map_sub, map_one, map_mul, Complex.conj_conj, map_zero] at this
    exact hden this
  have hcast : (((1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 : ℝ) : ℂ) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((‖z - a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [smul_eq_mul, hcast, ha_sq, hden_sq]
  have hden_prod : ((1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ z)) *
      (1 - starRingEnd ℂ a * z) ≠ 0 := mul_ne_zero (mul_ne_zero hden hden2) hden
  have h1 : Complex.I * z * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) =
      (Complex.I * z * (1 - starRingEnd ℂ a * a)) / (1 - starRingEnd ℂ a * z) ^ 2 := by ring
  have h2 : Complex.I *
      ((1 - starRingEnd ℂ a * a) / ((1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ z))) *
      ((z - a) / (1 - starRingEnd ℂ a * z)) =
      (Complex.I * (1 - starRingEnd ℂ a * a) * (z - a)) /
        (((1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ z)) * (1 - starRingEnd ℂ a * z)) := by
    rw [mul_assoc, div_mul_div_comm, mul_div]
    ring
  rw [h1, h2, div_eq_div_iff (pow_ne_zero 2 hden) hden_prod]
  simp only [sq]
  calc Complex.I * z * (1 - starRingEnd ℂ a * a) *
        (((1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ z)) * (1 - starRingEnd ℂ a * z))
      = Complex.I * (1 - starRingEnd ℂ a * a) * (z - a * (z * starRingEnd ℂ z)) *
          ((1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ a * z)) := by ring
    _ = Complex.I * (1 - starRingEnd ℂ a * a) * (z - a) *
          ((1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ a * z)) := by
        rw [hzc, mul_one]

/-- **Lemma 2.3** (`arXiv:2511.20502v2`, Section 2, citing Benini–Evdoridou–Fagella–Rippon–
Stallard 2024, Theorem 5.1): for any holomorphic self-map `f` of `Metric.ball 0 1`, `n : ℕ`, and
open arc `J = openCircleArc θ φ` (`θ < φ < θ + 2π`), the image `I = moebiusAtOriginInv f n '' J`
is a circle arc satisfying
`2 * sin (|I| / 2) = |M_n⁻¹(e^{iφ}) - M_n⁻¹(e^{iθ})|`. -/
theorem two_mul_sin_half_arcLength_preimage_moebiusAtOrigin {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (n : ℕ)
    {θ φ : ℝ} (hθφ : θ < φ) (hφθ : φ < θ + 2 * π) :
    let J := openCircleArc θ φ
    let I := moebiusAtOriginInv f n '' J
    IsCircleArc I ∧
      2 * Real.sin (arcLength I / 2) =
        ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
          moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖ ∧
      ‖moebiusAtOriginInv f n (Complex.unitCircleParam φ) -
        moebiusAtOriginInv f n (Complex.unitCircleParam θ)‖ =
        (1 - ‖f^[n] 0‖ ^ 2) * ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖ /
          (‖f^[n] 0 - Complex.unitCircleParam φ‖ * ‖f^[n] 0 - Complex.unitCircleParam θ‖) := by
  intro J I
  set a : ℂ := f^[n] 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hmaps.iterate n (mem_ball_self one_pos))
  let γ : ℝ → ℂ := fun t ↦ moebiusAtOriginInv f n (Complex.unitCircleParam t)
  have hγ_mem : ∀ t : ℝ, γ t ∈ Complex.unitCircleSet := fun t ↦
    mapsTo_unitCircleSet_moebiusAtOriginInv hmaps n (Complex.unitCircleParam_mem_unitCircleSet t)
  have hγ_per : ∀ t : ℝ, γ (t + 2 * π) = γ t := fun t ↦ by
    dsimp only [γ]; rw [unitCircleParam_periodic t]
  have hγ_inj : InjOn γ (Set.Ico θ (θ + 2 * π)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hinv_eq := congrArg (moebiusAtOrigin f n) heq
    dsimp only [γ] at hinv_eq
    rw [moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hmaps n
        (mem_closedBall_zero_iff.mpr
          (Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet t₁)).le),
      moebiusAtOrigin_moebiusAtOriginInv_of_mem_closedBall hmaps n
        (mem_closedBall_zero_iff.mpr
          (Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet t₂)).le)]
      at hinv_eq
    obtain ⟨k, hk⟩ := unitCircleParam_eq_iff_exists_int.mp hinv_eq
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [ht₁.1, ht₂.2, Real.two_pi_pos]
    have hk_lt : (k : ℝ) < 1 := by nlinarith [ht₁.2, ht₂.1, Real.two_pi_pos]
    have hk0 : k = 0 := by
      have hlt1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hlt2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    subst hk0
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    exact hk
  obtain ⟨α, _, hα_eq⟩ := exists_mem_Ico_unitCircleParam_eq (hγ_mem θ) 0
  let v : ℝ → ℝ := fun t ↦ (1 - ‖a‖ ^ 2) / ‖Complex.unitCircleParam t - a‖ ^ 2
  have hv_cont : Continuous v := by
    refine continuous_const.div
      ((Complex.continuous_unitCircleParam.sub continuous_const).norm.pow 2)
      fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
    have h1 : ‖a‖ = 1 := by
      rw [← sub_eq_zero.mp h0,
        Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet t)]
    linarith
  have hv_pos : ∀ t : ℝ, 0 < v t := fun t ↦ by
    refine div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha)
      (pow_pos (norm_pos_iff.mpr fun h0 ↦ ?_) 2)
    have h1 : ‖a‖ = 1 := by
      rw [← sub_eq_zero.mp h0,
        Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet t)]
    linarith
  let Φ : ℝ → ℝ := fun t ↦ α + ∫ s in θ..t, v s
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (v t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable θ t)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt).const_add α
  have hΦ_mono : StrictMono Φ := strictMono_of_deriv_pos fun t ↦
    (hΦ_deriv t).deriv ▸ hv_pos t
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv t).continuousAt
  have hγ_lift : ∀ t : ℝ, γ t = Complex.unitCircleParam (Φ t) := by
    let q : ℝ → ℂ := fun t ↦ γ t * Complex.exp (-Complex.I * (Φ t : ℂ))
    have hq_deriv : ∀ t : ℝ, HasDerivAt q 0 t := fun t ↦ by
      have h1 : HasDerivAt γ (Complex.I * ((v t : ℝ) : ℂ) * γ t) t :=
        hasDerivAt_moebius_unitCircleParam ha t
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (Φ s : ℂ)))
          ((-Complex.I * ((v t : ℝ) : ℂ)) * Complex.exp (-Complex.I * (Φ t : ℂ))) t :=
        ((hΦ_deriv t).ofReal_comp.const_mul (-Complex.I)).cexp.congr_deriv (by ring)
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hq_const : ∀ t : ℝ, q t = q θ := fun t ↦
      convex_univ.is_const_of_fderivWithin_eq_zero
        (fun s _ ↦ (hq_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [fderivWithin_univ, (hq_deriv s).hasFDerivAt.fderiv]; simp)
        (mem_univ t) (mem_univ θ)
    have hq_theta : q θ = 1 := by
      dsimp only [q, Φ]
      rw [intervalIntegral.integral_same, add_zero, ← hα_eq, Complex.unitCircleParam_def,
        ← Complex.exp_add]
      have h0 : Complex.I * (α : ℂ) + -Complex.I * (α : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    intro t
    have hqt : γ t * Complex.exp (-Complex.I * (Φ t : ℂ)) = 1 := (hq_const t).trans hq_theta
    rw [Complex.unitCircleParam_def]
    calc γ t
        = γ t * (Complex.exp (-Complex.I * (Φ t : ℂ)) * Complex.exp (Complex.I * (Φ t : ℂ))) := by
          rw [← Complex.exp_add, show -Complex.I * (Φ t : ℂ) + Complex.I * (Φ t : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = (γ t * Complex.exp (-Complex.I * (Φ t : ℂ))) * Complex.exp (Complex.I * (Φ t : ℂ)) := by
          ring
      _ = Complex.exp (Complex.I * (Φ t : ℂ)) := by rw [hqt, one_mul]
  have hΦ_period : Φ (θ + 2 * π) = Φ θ + 2 * π := by
    have heq : Complex.unitCircleParam (Φ (θ + 2 * π)) = Complex.unitCircleParam (Φ θ) := by
      rw [← hγ_lift, ← hγ_lift, hγ_per θ]
    obtain ⟨k, hk⟩ := unitCircleParam_eq_iff_exists_int.mp heq
    have hlt : Φ θ < Φ (θ + 2 * π) := hΦ_mono (by linarith [Real.two_pi_pos])
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
      exact_mod_cast this
    have hk_le1 : k ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      have hmem_ivt : Φ θ + 2 * π ∈ Set.Icc (Φ θ) (Φ (θ + 2 * π)) :=
        ⟨by linarith [Real.two_pi_pos], by nlinarith [Real.two_pi_pos]⟩
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        intermediate_value_Icc (by linarith [Real.two_pi_pos] : θ ≤ θ + 2 * π)
          hΦ_cont.continuousOn hmem_ivt
      have hs_lt : s < θ + 2 * π := by
        refine lt_of_le_of_ne hs_mem.2 fun hEq ↦ ?_
        subst hEq; nlinarith [Real.two_pi_pos]
      have hs_gt : θ < s := by
        refine lt_of_le_of_ne hs_mem.1 fun hEq ↦ ?_
        subst hEq; linarith [Real.two_pi_pos]
      have hγs : γ s = γ θ := by
        rw [hγ_lift, hs_eq, unitCircleParam_periodic, ← hγ_lift]
      exact absurd (hγ_inj ⟨hs_gt.le, hs_lt⟩ ⟨le_rfl, by linarith [Real.two_pi_pos]⟩ hγs)
        hs_gt.ne'
    have hk1 : k = 1 := by omega
    subst hk1; simpa using hk
  set β : ℝ := Φ φ
  have hΦ_theta : Φ θ = α := by dsimp [Φ]; rw [intervalIntegral.integral_same, add_zero]
  have hα_lt_β : α < β := hΦ_theta ▸ hΦ_mono hθφ
  have hβ_lt_α : β < α + 2 * π := by
    have hlt := hΦ_mono hφθ
    rwa [hΦ_period, hΦ_theta] at hlt
  have hI_eq : I = openCircleArc α β := by
    ext z
    simp only [I, J, openCircleArc_def, Set.mem_image]
    constructor
    · rintro ⟨w, ⟨t, ht_mem, rfl⟩, rfl⟩
      refine ⟨Φ t, ⟨?_, hΦ_mono ht_mem.2⟩, (hγ_lift t).symm⟩
      rw [← hΦ_theta]
      exact hΦ_mono ht_mem.1
    · rintro ⟨u, hu_mem, rfl⟩
      have hu_mem' : u ∈ Set.Icc (Φ θ) (Φ φ) := by
        rw [hΦ_theta]; exact Set.Ioo_subset_Icc_self hu_mem
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hθφ.le hΦ_cont.continuousOn hu_mem'
      have ht_oo : t ∈ Set.Ioo θ φ := by
        refine ⟨lt_of_le_of_ne ht_mem.1 fun h0 ↦ ?_, lt_of_le_of_ne ht_mem.2 fun h0 ↦ ?_⟩
        · subst h0; rw [hΦ_theta] at ht_eq; linarith [hu_mem.1]
        · subst h0; linarith [hu_mem.2]
      refine ⟨Complex.unitCircleParam t, ⟨t, ht_oo, rfl⟩, ?_⟩
      change γ t = Complex.unitCircleParam u
      rw [hγ_lift t, ht_eq]
  have hα_def : Complex.unitCircleParam α = moebiusAtOriginInv f n (Complex.unitCircleParam θ) :=
    hα_eq
  have hβ_def : Complex.unitCircleParam β = moebiusAtOriginInv f n (Complex.unitCircleParam φ) :=
    (hγ_lift φ).symm
  refine ⟨hI_eq ▸ openCircleArc_isCircleArc hα_lt_β.le hβ_lt_α.le, ?_, ?_⟩
  · rw [hI_eq, arcLength_openCircleArc hα_lt_β.le hβ_lt_α.le, ← hα_def, ← hβ_def,
      norm_unitCircleParam_sub_unitCircleParam hα_lt_β.le hβ_lt_α.le]
  · set u : ℂ := Complex.unitCircleParam φ
    set v₀ : ℂ := Complex.unitCircleParam θ
    have hu1 : ‖u‖ = 1 :=
      Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet φ)
    have hv1 : ‖v₀‖ = 1 :=
      Complex.mem_unitCircleSet_iff.mp (Complex.unitCircleParam_mem_unitCircleSet θ)
    have hden_u : (1 : ℂ) - starRingEnd ℂ a * u ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hu1.le ha
    have hden_v : (1 : ℂ) - starRingEnd ℂ a * v₀ ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hv1.le ha
    have hsub := TauCeti.unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula a hden_u hden_v
    have ha_sq : 1 - starRingEnd ℂ a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hnorm_u : ‖(1 : ℂ) - starRingEnd ℂ a * u‖ = ‖a - u‖ := by
      have huc : u * starRingEnd ℂ u = 1 := by rw [mul_comm, Complex.conj_mul', hu1]; norm_num
      have heq : u * (1 - starRingEnd ℂ a * u) = (starRingEnd ℂ u - starRingEnd ℂ a) * u ^ 2 := by
        calc u * (1 - starRingEnd ℂ a * u)
            = (u * starRingEnd ℂ u) * u - starRingEnd ℂ a * u ^ 2 := by rw [huc]; ring
          _ = (starRingEnd ℂ u - starRingEnd ℂ a) * u ^ 2 := by ring
      have hn := congrArg norm heq
      rw [norm_mul, norm_mul, norm_pow, hu1, one_mul, one_pow, mul_one, ← map_sub,
        Complex.norm_conj] at hn
      exact hn.trans (norm_sub_rev u a)
    have hnorm_v : ‖(1 : ℂ) - starRingEnd ℂ a * v₀‖ = ‖a - v₀‖ := by
      have hvc : v₀ * starRingEnd ℂ v₀ = 1 := by rw [mul_comm, Complex.conj_mul', hv1]; norm_num
      have heq : v₀ * (1 - starRingEnd ℂ a * v₀) =
          (starRingEnd ℂ v₀ - starRingEnd ℂ a) * v₀ ^ 2 := by
        calc v₀ * (1 - starRingEnd ℂ a * v₀)
            = (v₀ * starRingEnd ℂ v₀) * v₀ - starRingEnd ℂ a * v₀ ^ 2 := by rw [hvc]; ring
          _ = (starRingEnd ℂ v₀ - starRingEnd ℂ a) * v₀ ^ 2 := by ring
      have hn := congrArg norm heq
      rw [norm_mul, norm_mul, norm_pow, hv1, one_mul, one_pow, mul_one, ← map_sub,
        Complex.norm_conj] at hn
      exact hn.trans (norm_sub_rev v₀ a)
    dsimp only [moebiusAtOriginInv]
    rw [hsub, ha_sq, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le,
      hnorm_u, hnorm_v]

end MoebiusRecentering

end Papers.arxiv_2511_20502
