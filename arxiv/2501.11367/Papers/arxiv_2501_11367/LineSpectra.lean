module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11367.Basic
public import Papers.arxiv_2501_11367.Projections

import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede

/-!
# Line Spectra for Half-Integer Two-Segment Measures

Parseval identity for integer shifts of `unitSinc`, Fourier transform and almost-everywhere
injectivity of the anti-diagonal projection `projLine antiDiagUnitVec` on `twoSegmentMeasure t`,
the explicit line spectrum for half-integer parameters `t ≥ 0`, and intended-domain non-vacuity
witnesses.

## Main declarations

* `Papers.arxiv_2501_11367.tsum_unitSinc_add_int_sq`: unit-interval Parseval identity
  `∑' n : ℤ, unitSinc (u + n) ^ 2 = 1`.
* `Papers.arxiv_2501_11367.antiDiagUnitVec`, `Papers.arxiv_2501_11367.antiDiagUnitVec_def`,
  `Papers.arxiv_2501_11367.norm_antiDiagUnitVec`,
  `Papers.arxiv_2501_11367.projLine_antiDiagUnitVec_horiz`,
  `Papers.arxiv_2501_11367.projLine_antiDiagUnitVec_vert`,
  `Papers.arxiv_2501_11367.smul_antiDiagUnitVec_coord`: unit vector along `y = -x` and its
  axis projection and scaling formulas.
* `Papers.arxiv_2501_11367.fourierMeasureReal_projMeasure_antiDiag`,
  `Papers.arxiv_2501_11367.ae_inj_antiDiagUnitVec_twoSegmentMeasure`: exact Fourier transform and
  `twoSegmentMeasure t`-almost-everywhere injectivity (`0 ≤ t`) of the anti-diagonal projection.
* `Papers.arxiv_2501_11367.halfIntRealSpectrum`,
  `Papers.arxiv_2501_11367.halfIntRealSpectrum_def`,
  `Papers.arxiv_2501_11367.mem_halfIntRealSpectrum_iff`,
  `Papers.arxiv_2501_11367.halfIntLineSpectrum`,
  `Papers.arxiv_2501_11367.halfIntLineSpectrum_def`,
  `Papers.arxiv_2501_11367.mem_halfIntLineSpectrum_iff`,
  `Papers.arxiv_2501_11367.isSpectralPairReal_projMeasure_antiDiag_of_half_int`,
  `Papers.arxiv_2501_11367.isSpectralPair_twoSegmentMeasure_antiDiag_iff`,
  `Papers.arxiv_2501_11367.isSpectralPair_twoSegmentMeasure_halfIntLineSpectrum`,
  `Papers.arxiv_2501_11367.exists_isSpectralPair_line_of_half_int`,
  `Papers.arxiv_2501_11367.isSpectralMeasure_twoSegmentMeasure_of_half_int`:
  explicit real and planar line spectra for half-integer `t ≥ 0`.
* `Papers.arxiv_2501_11367.isSpectralMeasure_twoSegmentMeasure_zero`,
  `Papers.arxiv_2501_11367.isSpectralMeasure_twoSegmentMeasure_half`,
  `Papers.arxiv_2501_11367.isSpectralMeasure_twoSegmentMeasure_one`,
  `Papers.arxiv_2501_11367.exists_joint_th_projections_witness`:
  benchmark spectrality witnesses (`t = 0, 1 / 2, 1`) and joint non-vacuity witness for the
  planar line-projection equivalence on `twoSegmentMeasure (1 / 2)`.

## Source correspondence

* `sticks.tex`:
  * Section 1.2 (line 284): `isSpectralMeasure_twoSegmentMeasure_zero`.
  * `\label{th:projections}` (lines 308–312): `exists_joint_th_projections_witness`.
  * Section 3, Corollary 3.1 (`\label{c:two-segments}`, lines 473–493):
    `isSpectralPairReal_projMeasure_antiDiag_of_half_int`,
    `exists_isSpectralPair_line_of_half_int`,
    `isSpectralMeasure_twoSegmentMeasure_of_half_int`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_11367

/-! ### 1. Unit-interval Parseval identity for `unitSinc` -/

section UnitSincParseval

/-- Unit-interval Parseval identity for `unitSinc`: for every `u : ℝ`, the shifted squares
`(unitSinc (u + n)) ^ 2` are summable over `n : ℤ` and sum to `1`. -/
theorem tsum_unitSinc_add_int_sq (u : ℝ) :
    Summable (fun n : ℤ ↦ unitSinc (u + n) ^ 2) ∧ (∑' n : ℤ, unitSinc (u + n) ^ 2) = 1 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (unitCubeIco 1)
  have hpair : IsSpectralPair μ (Set.range (zLatticeVec (d := 1))) :=
    isSpectralPair_restrict_unitCubeIco 1
  have hprob : IsProbabilityMeasure μ := hpair.isProbabilityMeasure
  let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ u)
  have hQ : spectralSum μ (Set.range (zLatticeVec (d := 1))) ξ = 1 :=
    (isSpectralPair_iff_spectralSum_eq_one μ _).mp hpair ξ
  have hsum_range :
      Summable fun l : Set.range (zLatticeVec (d := 1)) ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 :=
    summable_of_spectralSum_eq_one hQ
  let e : ℤ ≃ Set.range (zLatticeVec (d := 1)) :=
    (Equiv.funUnique (Fin 1) ℤ).symm.trans (Equiv.ofInjective _ (zLatticeVec_injective 1))
  have hfour_sq :
      ∀ v : EuclideanSpace ℝ (Fin 1), ‖fourierMeasure μ v‖ ^ 2 = unitSinc (v 0) ^ 2 := by
    intro v
    have hμ_eq :
        μ = volume.restrict {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} := by
      dsimp only [μ]
      rw [unitCubeIco_def 1]
    rw [hμ_eq, fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) v, Fin.prod_univ_one]
    have hint_eq :
        (∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * v 0 * t : ℝ) * Complex.I)) =
          ∫ s in (0 : ℝ)..(0 + 1), Complex.exp (-(2 * Real.pi * Complex.I) * (v 0 * s : ℂ)) := by
      rw [zero_add]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 1
      push_cast
      ring
    rw [hint_eq, integral_exp_Icc_unit 0 (v 0), norm_mul, Complex.ofReal_zero, mul_zero,
      zero_add, mul_one]
    have hexp : ‖Complex.exp (-(Real.pi * Complex.I) * (v 0 : ℂ))‖ = 1 := by
      rw [show -(Real.pi * Complex.I) * (v 0 : ℂ) =
        ((-(Real.pi * v 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ n : ℤ, ‖fourierMeasure μ (ξ + (e n).1)‖ ^ 2 = unitSinc (u + n) ^ 2 := fun n ↦ by
    rw [hfour_sq]
    have hcoord : (ξ + (e n).1) 0 = u + n := by
      change (ξ + zLatticeVec ((Equiv.funUnique (Fin 1) ℤ).symm n)) 0 = u + n
      simp [ξ, PiLp.add_apply, zLatticeVec_apply]
    rw [hcoord]
  refine ⟨(e.summable_iff.mpr hsum_range).congr hterm, ?_⟩
  rw [← tsum_congr hterm,
    e.tsum_eq (fun l : Set.range (zLatticeVec (d := 1)) ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2),
    ← spectralSum_def]
  exact hQ

end UnitSincParseval

/-! ### 2. Anti-diagonal line projection of `twoSegmentMeasure t` -/

section AntiDiagonalProjection

/-- Unit vector `(1 / √2, -1 / √2)` along the anti-diagonal line `y = -x`. -/
@[expose] def antiDiagUnitVec : EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt 2) • WithLp.toLp 2 ![1, -1]

/-- Definitional unfolding of `antiDiagUnitVec`. -/
theorem antiDiagUnitVec_def :
    antiDiagUnitVec = (1 / Real.sqrt 2) • WithLp.toLp 2 ![1, -1] := rfl

@[simp, grind =]
theorem antiDiagUnitVec_apply_zero : antiDiagUnitVec 0 = 1 / Real.sqrt 2 := by
  simp [antiDiagUnitVec_def]

@[simp, grind =]
theorem antiDiagUnitVec_apply_one : antiDiagUnitVec 1 = -(1 / Real.sqrt 2) := by
  simp [antiDiagUnitVec_def]

/-- `antiDiagUnitVec` has unit Euclidean norm. -/
@[simp]
theorem norm_antiDiagUnitVec : ‖antiDiagUnitVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [antiDiagUnitVec_apply_zero, antiDiagUnitVec_apply_one]
  rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

@[simp, grind =]
theorem projLine_antiDiagUnitVec_horiz (x : ℝ) :
    projLine antiDiagUnitVec (horizEmbed x) = x / Real.sqrt 2 := by
  rw [projLine_def, inner_horizEmbed_right, antiDiagUnitVec_apply_zero]
  ring

@[simp, grind =]
theorem projLine_antiDiagUnitVec_vert (y : ℝ) :
    projLine antiDiagUnitVec (vertEmbed y) = -(y / Real.sqrt 2) := by
  rw [projLine_def, inner_vertEmbed_right, antiDiagUnitVec_apply_one]
  ring

/-- Coordinates of a scalar multiple `r • antiDiagUnitVec`. -/
theorem smul_antiDiagUnitVec_coord (r : ℝ) :
    (r • antiDiagUnitVec) 0 = r / Real.sqrt 2 ∧
      (r • antiDiagUnitVec) 1 = -(r / Real.sqrt 2) := by
  constructor <;> simp [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]

/-- Exact Fourier transform of the anti-diagonal projection of `twoSegmentMeasure t`. -/
theorem fourierMeasureReal_projMeasure_antiDiag (t ξ : ℝ) :
    fourierMeasureReal (projMeasure antiDiagUnitVec (twoSegmentMeasure t)) ξ =
      ((unitSinc (ξ / Real.sqrt 2) *
        Real.cos (Real.pi * (ξ / Real.sqrt 2) * (2 * t + 1)) : ℝ) : ℂ) := by
  rw [fourierMeasureReal_projMeasure, fourierMeasure_twoSegmentMeasure,
    (smul_antiDiagUnitVec_coord ξ).1, (smul_antiDiagUnitVec_coord ξ).2, unitSinc_neg]
  set η : ℝ := ξ / Real.sqrt 2
  set θ : ℝ := Real.pi * η * (2 * t + 1)
  have harg1 :
      -(Real.pi * Complex.I) * ((η : ℂ) * (2 * (t : ℂ) + 1)) = ((-θ : ℝ) : ℂ) * Complex.I := by
    dsimp only [θ]
    push_cast
    ring
  have harg2 :
      -(Real.pi * Complex.I) * ((-(η : ℂ)) * (2 * (t : ℂ) + 1)) = (θ : ℂ) * Complex.I := by
    dsimp only [θ]
    push_cast
    ring
  rw [Complex.ofReal_neg, harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_mul]
  ring

/-- For `0 ≤ t`, the orthogonal projection `projLine antiDiagUnitVec` is injective almost
everywhere with respect to `twoSegmentMeasure t`. -/
theorem ae_inj_antiDiagUnitVec_twoSegmentMeasure {t : ℝ} (ht : 0 ≤ t) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet S ∧ twoSegmentMeasure t Sᶜ = 0 ∧ Set.InjOn (projLine antiDiagUnitVec) S := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (horizEmbed '' Set.Ioo t (t + 1)) ∪ (vertEmbed '' Set.Ioo t (t + 1))
  have hS_meas : MeasurableSet S :=
    (measurableEmbedding_horizEmbed.measurableSet_image.mpr measurableSet_Ioo).union
      (measurableEmbedding_vertEmbed.measurableSet_image.mpr measurableSet_Ioo)
  have hIoo_null : halfLebesgueIcc t (Set.Ioo t (t + 1))ᶜ = 0 := by
    rw [halfLebesgueIcc_def, smul_apply, Measure.restrict_apply' measurableSet_Icc]
    have hsub : (Set.Ioo t (t + 1))ᶜ ∩ Set.Icc t (t + 1) ⊆ ({t, t + 1} : Set ℝ) := by
      rintro x ⟨hx_not, hx_le, hx_ge⟩
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hx_not ⟨lt_of_le_of_ne hx_le (Ne.symm hnot.1), lt_of_le_of_ne hx_ge hnot.2⟩
    have hvol : volume ((Set.Ioo t (t + 1))ᶜ ∩ Set.Icc t (t + 1)) = 0 :=
      measure_mono_null hsub ((Set.toFinite ({t, t + 1} : Set ℝ)).measure_zero volume)
    rw [hvol, smul_zero]
  have hS_null : twoSegmentMeasure t Sᶜ = 0 := by
    rw [twoSegmentMeasure_def, symmAdditiveMeasure_apply _ hS_meas.compl]
    have hh_null : halfLebesgueIcc t (horizEmbed ⁻¹' Sᶜ) = 0 :=
      measure_mono_null (t := (Set.Ioo t (t + 1))ᶜ)
        (fun x hx hxI ↦ hx (Or.inl (Set.mem_image_of_mem horizEmbed hxI))) hIoo_null
    have hv_null : halfLebesgueIcc t (vertEmbed ⁻¹' Sᶜ) = 0 :=
      measure_mono_null (t := (Set.Ioo t (t + 1))ᶜ)
        (fun y hy hyI ↦ hy (Or.inr (Set.mem_image_of_mem vertEmbed hyI))) hIoo_null
    rw [hh_null, hv_null, add_zero]
  have hS_inj : Set.InjOn (projLine antiDiagUnitVec) S := by
    intro p hp q hq hpq
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rcases hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hq with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [projLine_antiDiagUnitVec_horiz, projLine_antiDiagUnitVec_horiz] at hpq
      rw [(div_left_inj₀ hsqrt_pos.ne').mp hpq]
    · rw [projLine_antiDiagUnitVec_horiz, projLine_antiDiagUnitVec_vert] at hpq
      have hpos : 0 < x / Real.sqrt 2 := div_pos (lt_of_le_of_lt ht hx.1) hsqrt_pos
      have hneg : -(y' / Real.sqrt 2) < 0 :=
        neg_lt_zero.mpr (div_pos (lt_of_le_of_lt ht hy'.1) hsqrt_pos)
      linarith
    · rw [projLine_antiDiagUnitVec_vert, projLine_antiDiagUnitVec_horiz] at hpq
      have hneg : -(y / Real.sqrt 2) < 0 :=
        neg_lt_zero.mpr (div_pos (lt_of_le_of_lt ht hy.1) hsqrt_pos)
      have hpos : 0 < x' / Real.sqrt 2 := div_pos (lt_of_le_of_lt ht hx'.1) hsqrt_pos
      linarith
    · rw [projLine_antiDiagUnitVec_vert, projLine_antiDiagUnitVec_vert] at hpq
      rw [(div_left_inj₀ hsqrt_pos.ne').mp (neg_inj.mp hpq)]
  exact ⟨S, hS_meas, hS_null, hS_inj⟩

end AntiDiagonalProjection

/-! ### 3. Explicit line spectrum for half-integer `t ≥ 0` -/

section HalfIntSpectrum

/-- Real spectrum `√2 · (ℤ ∪ (ℤ + (2 * (2 * t + 1))⁻¹))` for the anti-diagonal projection of
`twoSegmentMeasure t` when `t ≥ 0` is a half-integer. -/
@[expose] def halfIntRealSpectrum (t : ℝ) : Set ℝ :=
  (fun η : ℝ ↦ Real.sqrt 2 * η) ''
    (Set.range (Int.cast : ℤ → ℝ) ∪ Set.range (fun n : ℤ ↦ (n : ℝ) + (2 * (2 * t + 1))⁻¹))

/-- Definitional unfolding of `halfIntRealSpectrum`. -/
theorem halfIntRealSpectrum_def (t : ℝ) :
    halfIntRealSpectrum t =
      (fun η : ℝ ↦ Real.sqrt 2 * η) ''
        (Set.range (Int.cast : ℤ → ℝ) ∪ Set.range (fun n : ℤ ↦ (n : ℝ) + (2 * (2 * t + 1))⁻¹)) :=
  rfl

/-- Membership characterization for `halfIntRealSpectrum`. -/
theorem mem_halfIntRealSpectrum_iff {t r : ℝ} :
    r ∈ halfIntRealSpectrum t ↔
      (∃ n : ℤ, r = Real.sqrt 2 * (n : ℝ)) ∨
        ∃ n : ℤ, r = Real.sqrt 2 * ((n : ℝ) + (2 * (2 * t + 1))⁻¹) := by
  rw [halfIntRealSpectrum_def]
  constructor
  · rintro ⟨η, ⟨n, rfl⟩ | ⟨n, rfl⟩, rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨(n : ℝ), Or.inl ⟨n, rfl⟩, rfl⟩
    · exact ⟨(n : ℝ) + (2 * (2 * t + 1))⁻¹, Or.inr ⟨n, rfl⟩, rfl⟩

/-- Planar line spectrum `(fun r ↦ r • antiDiagUnitVec) '' halfIntRealSpectrum t` contained in the
anti-diagonal line `y = -x`. -/
@[expose] def halfIntLineSpectrum (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun r : ℝ ↦ r • antiDiagUnitVec) '' halfIntRealSpectrum t

/-- Definitional unfolding of `halfIntLineSpectrum`. -/
theorem halfIntLineSpectrum_def (t : ℝ) :
    halfIntLineSpectrum t = (fun r : ℝ ↦ r • antiDiagUnitVec) '' halfIntRealSpectrum t := rfl

@[simp, grind =]
theorem mem_halfIntLineSpectrum_iff {t : ℝ} {l : EuclideanSpace ℝ (Fin 2)} :
    l ∈ halfIntLineSpectrum t ↔ ∃ r ∈ halfIntRealSpectrum t, r • antiDiagUnitVec = l := by
  rw [halfIntLineSpectrum_def]
  rfl

private lemma cos_add_int_mul_pi_sq (θ : ℝ) (m : ℤ) :
    Real.cos (θ + m * Real.pi) ^ 2 = Real.cos θ ^ 2 := by
  rw [Real.cos_add, Real.sin_int_mul_pi, mul_zero, sub_zero, mul_pow]
  have hsc := Real.sin_sq_add_cos_sq (m * Real.pi)
  rw [Real.sin_int_mul_pi, zero_pow two_ne_zero, zero_add] at hsc
  rw [hsc, mul_one]

private lemma exists_finset_support_twoSegmentMeasure (t : ℝ) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      (twoSegmentMeasure t).support = ⋃ p ∈ s, segment ℝ p.1 p.2 := by
  classical
  refine ⟨{(horizEmbed t, horizEmbed (t + 1)), (vertEmbed t, vertEmbed (t + 1))}, ?_⟩
  rw [support_twoSegmentMeasure, Finset.set_biUnion_insert, Finset.set_biUnion_singleton]

/-- When `0 ≤ t` is a half-integer, `halfIntRealSpectrum t` is a real spectrum of the
anti-diagonal projection `projMeasure antiDiagUnitVec (twoSegmentMeasure t)`. -/
theorem isSpectralPairReal_projMeasure_antiDiag_of_half_int {t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_half : ∃ k : ℤ, t = (k : ℝ) / 2) :
    IsSpectralPairReal (projMeasure antiDiagUnitVec (twoSegmentMeasure t))
      (halfIntRealSpectrum t) := by
  obtain ⟨k, rfl⟩ := ht_half
  have hprob :
      IsProbabilityMeasure (projMeasure antiDiagUnitVec (twoSegmentMeasure ((k : ℝ) / 2))) :=
    isProbabilityMeasure_projMeasure antiDiagUnitVec (twoSegmentMeasure ((k : ℝ) / 2))
  rw [isSpectralPairReal_iff_spectralSumReal_eq_one]
  intro ξ
  let M : ℝ := 2 * ((k : ℝ) / 2) + 1
  have hM_eq : M = (k : ℝ) + 1 := by
    dsimp only [M]
    ring
  have hM_pos : 0 < M := by
    dsimp only [M]
    linarith
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let f : ℤ ⊕ ℤ → ℝ :=
    Sum.elim (fun n : ℤ ↦ Real.sqrt 2 * (n : ℝ))
      (fun n : ℤ ↦ Real.sqrt 2 * ((n : ℝ) + (2 * M)⁻¹))
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases a with n₁ | n₁ <;> rcases b with n₂ | n₂
    · simp only [f, Sum.elim_inl] at hab
      exact congrArg Sum.inl (Int.cast_injective (mul_left_cancel₀ hsqrt_ne hab))
    · simp only [f, Sum.elim_inl, Sum.elim_inr] at hab
      have h1 := mul_left_cancel₀ hsqrt_ne hab
      have h2 := congrArg (· * (2 * M)) h1
      have h2M_ne : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM_ne
      rw [add_mul, inv_mul_cancel₀ h2M_ne] at h2
      have hZ : ((2 * (k + 1) * (n₁ - n₂) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        rw [← hM_eq]
        linarith
      have hZ' : 2 * (k + 1) * (n₁ - n₂) = 1 := Int.cast_injective hZ
      rw [mul_assoc] at hZ'
      omega
    · simp only [f, Sum.elim_inr, Sum.elim_inl] at hab
      have h1 := mul_left_cancel₀ hsqrt_ne hab
      have h2 := congrArg (· * (2 * M)) h1
      have h2M_ne : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM_ne
      rw [add_mul, inv_mul_cancel₀ h2M_ne] at h2
      have hZ : ((2 * (k + 1) * (n₂ - n₁) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        rw [← hM_eq]
        linarith
      have hZ' : 2 * (k + 1) * (n₂ - n₁) = 1 := Int.cast_injective hZ
      rw [mul_assoc] at hZ'
      omega
    · simp only [f, Sum.elim_inr] at hab
      have h1 := add_right_cancel (mul_left_cancel₀ hsqrt_ne hab)
      exact congrArg Sum.inr (Int.cast_injective h1)
  have hf_range : Set.range f = halfIntRealSpectrum ((k : ℝ) / 2) := by
    ext r
    rw [Set.mem_range, mem_halfIntRealSpectrum_iff]
    constructor
    · rintro ⟨n | n, rfl⟩
      · exact Or.inl ⟨n, rfl⟩
      · exact Or.inr ⟨n, rfl⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨Sum.inl n, rfl⟩
      · exact ⟨Sum.inr n, rfl⟩
  let e : ℤ ⊕ ℤ ≃ ↥(halfIntRealSpectrum ((k : ℝ) / 2)) :=
    (Equiv.ofInjective f hf_inj).trans (Set.equivOfEq hf_range)
  let u : ℝ := ξ / Real.sqrt 2
  have hterm : ∀ η : ℝ,
      ‖fourierMeasureReal (projMeasure antiDiagUnitVec (twoSegmentMeasure ((k : ℝ) / 2)))
          (ξ + Real.sqrt 2 * η)‖ ^ 2 =
        unitSinc (u + η) ^ 2 * Real.cos (Real.pi * (u + η) * M) ^ 2 := fun η ↦ by
    rw [fourierMeasureReal_projMeasure_antiDiag]
    have hdiv : (ξ + Real.sqrt 2 * η) / Real.sqrt 2 = u + η := by
      dsimp only [u]
      rw [add_div, mul_div_cancel_left₀ η hsqrt_ne]
    rw [hdiv, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  let g : ℤ ⊕ ℤ → ℝ := fun z ↦
    ‖fourierMeasureReal (projMeasure antiDiagUnitVec (twoSegmentMeasure ((k : ℝ) / 2)))
      (ξ + (e z).1)‖ ^ 2
  have hgl : ∀ n : ℤ, g (Sum.inl n) = unitSinc (u + n) ^ 2 * Real.cos (Real.pi * u * M) ^ 2 :=
    fun n ↦ by
      have he : (e (Sum.inl n)).1 = Real.sqrt 2 * (n : ℝ) := by
        simp [e, f]
      dsimp only [g]
      rw [he, hterm]
      have harg : Real.pi * (u + n) * M = Real.pi * u * M + ((n * (k + 1) : ℤ) : ℝ) * Real.pi := by
        rw [hM_eq]
        push_cast
        ring
      rw [harg, cos_add_int_mul_pi_sq]
  have hgr : ∀ n : ℤ,
      g (Sum.inr n) =
        unitSinc ((u + (2 * M)⁻¹) + n) ^ 2 * Real.sin (Real.pi * u * M) ^ 2 := fun n ↦ by
    have he : (e (Sum.inr n)).1 = Real.sqrt 2 * ((n : ℝ) + (2 * M)⁻¹) := by
      simp [e, f]
    dsimp only [g]
    rw [he, hterm]
    have hu_shift : u + ((n : ℝ) + (2 * M)⁻¹) = (u + (2 * M)⁻¹) + n := by ring
    have harg :
        Real.pi * (u + ((n : ℝ) + (2 * M)⁻¹)) * M =
          (Real.pi * u * M + Real.pi / 2) + ((n * (k + 1) : ℤ) : ℝ) * Real.pi := by
      have hcancel : Real.pi * (2 * M)⁻¹ * M = Real.pi / 2 := by
        field_simp [hM_ne]
      calc Real.pi * (u + ((n : ℝ) + (2 * M)⁻¹)) * M
          = Real.pi * u * M + Real.pi * (2 * M)⁻¹ * M + Real.pi * n * M := by ring
        _ = (Real.pi * u * M + Real.pi / 2) + ((n * (k + 1) : ℤ) : ℝ) * Real.pi := by
          rw [hcancel, hM_eq]
          push_cast
          ring
    rw [harg, cos_add_int_mul_pi_sq, Real.cos_add_pi_div_two, neg_sq, hu_shift]
  have hsum_l : Summable (g ∘ Sum.inl) := by
    simpa only [Function.comp_def, hgl] using
      (tsum_unitSinc_add_int_sq u).1.mul_right (Real.cos (Real.pi * u * M) ^ 2)
  have hsum_r : Summable (g ∘ Sum.inr) := by
    simpa only [Function.comp_def, hgr] using
      (tsum_unitSinc_add_int_sq (u + (2 * M)⁻¹)).1.mul_right (Real.sin (Real.pi * u * M) ^ 2)
  rw [spectralSumReal_def, ← e.tsum_eq]
  change ∑' z : ℤ ⊕ ℤ, g z = 1
  rw [Summable.tsum_sum hsum_l hsum_r]
  have htsum_l : (∑' n : ℤ, g (Sum.inl n)) = Real.cos (Real.pi * u * M) ^ 2 := by
    simp_rw [hgl]
    rw [tsum_mul_right, (tsum_unitSinc_add_int_sq u).2, one_mul]
  have htsum_r : (∑' n : ℤ, g (Sum.inr n)) = Real.sin (Real.pi * u * M) ^ 2 := by
    simp_rw [hgr]
    rw [tsum_mul_right, (tsum_unitSinc_add_int_sq (u + (2 * M)⁻¹)).2, one_mul]
  rw [htsum_l, htsum_r, Real.cos_sq_add_sin_sq]

/-- For `0 ≤ t`, `(fun r ↦ r • antiDiagUnitVec) '' Λ` is a spectrum of `twoSegmentMeasure t`
if and only if `Λ` is a real spectrum of the anti-diagonal projection
`projMeasure antiDiagUnitVec (twoSegmentMeasure t)`. -/
theorem isSpectralPair_twoSegmentMeasure_antiDiag_iff {t : ℝ} (ht : 0 ≤ t) (Λ : Set ℝ) :
    IsSpectralPair (twoSegmentMeasure t) ((fun r : ℝ ↦ r • antiDiagUnitVec) '' Λ) ↔
      IsSpectralPairReal (projMeasure antiDiagUnitVec (twoSegmentMeasure t)) Λ :=
  isSpectralPair_image_smul_iff_isSpectralPairReal (exists_finset_support_twoSegmentMeasure t)
    norm_antiDiagUnitVec (ae_inj_antiDiagUnitVec_twoSegmentMeasure ht) Λ

/-- For every half-integer `t ≥ 0`, `(twoSegmentMeasure t, halfIntLineSpectrum t)` is a spectral
pair. -/
theorem isSpectralPair_twoSegmentMeasure_halfIntLineSpectrum {t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_half : ∃ k : ℤ, t = (k : ℝ) / 2) :
    IsSpectralPair (twoSegmentMeasure t) (halfIntLineSpectrum t) := by
  rw [halfIntLineSpectrum_def, isSpectralPair_twoSegmentMeasure_antiDiag_iff ht_nonneg]
  exact isSpectralPairReal_projMeasure_antiDiag_of_half_int ht_nonneg ht_half

/-- Every `twoSegmentMeasure t` with half-integer `t ≥ 0` admits a spectrum contained in the
anti-diagonal line `{l | l 1 = -l 0}`. -/
theorem exists_isSpectralPair_line_of_half_int {t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_half : ∃ k : ℤ, t = (k : ℝ) / 2) :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin 2)),
      IsSpectralPair (twoSegmentMeasure t) Λ ∧ ∀ l ∈ Λ, l 1 = -l 0 := by
  refine ⟨halfIntLineSpectrum t,
    isSpectralPair_twoSegmentMeasure_halfIntLineSpectrum ht_nonneg ht_half, fun l hl ↦ ?_⟩
  obtain ⟨r, _, rfl⟩ := mem_halfIntLineSpectrum_iff.mp hl
  rw [(smul_antiDiagUnitVec_coord r).1, (smul_antiDiagUnitVec_coord r).2]

/-- Every `twoSegmentMeasure t` with half-integer `t ≥ 0` is a spectral measure. -/
theorem isSpectralMeasure_twoSegmentMeasure_of_half_int {t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_half : ∃ k : ℤ, t = (k : ℝ) / 2) :
    IsSpectralMeasure (twoSegmentMeasure t) :=
  ⟨halfIntLineSpectrum t, isSpectralPair_twoSegmentMeasure_halfIntLineSpectrum ht_nonneg ht_half⟩

end HalfIntSpectrum

/-! ### 4. Benchmark non-vacuity witnesses -/

section BenchmarkWitnesses

/-- Benchmark witness at `t = 0`: the L-shaped measure `twoSegmentMeasure 0` is spectral. -/
theorem isSpectralMeasure_twoSegmentMeasure_zero : IsSpectralMeasure (twoSegmentMeasure 0) :=
  isSpectralMeasure_twoSegmentMeasure_of_half_int le_rfl ⟨0, by norm_num⟩

/-- Benchmark witness at `t = 1 / 2`: `twoSegmentMeasure (1 / 2)` is spectral. -/
theorem isSpectralMeasure_twoSegmentMeasure_half :
    IsSpectralMeasure (twoSegmentMeasure (1 / 2)) :=
  isSpectralMeasure_twoSegmentMeasure_of_half_int (by norm_num) ⟨1, by norm_num⟩

/-- Benchmark witness at `t = 1`: `twoSegmentMeasure 1` is spectral. -/
theorem isSpectralMeasure_twoSegmentMeasure_one : IsSpectralMeasure (twoSegmentMeasure 1) :=
  isSpectralMeasure_twoSegmentMeasure_of_half_int zero_le_one ⟨2, by norm_num⟩

/-- Joint intended-domain non-vacuity witness: all hypotheses of the planar line-projection
equivalence hold simultaneously on `twoSegmentMeasure (1 / 2)` along `antiDiagUnitVec`, with
explicit spectrum `halfIntRealSpectrum (1 / 2)`. -/
theorem exists_joint_th_projections_witness :
    ∃ (u : EuclideanSpace ℝ (Fin 2))
      (s : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (S : Set (EuclideanSpace ℝ (Fin 2))) (Λ : Set ℝ),
      IsProbabilityMeasure (twoSegmentMeasure (1 / 2)) ∧
        (twoSegmentMeasure (1 / 2)).support = ⋃ p ∈ s, segment ℝ p.1 p.2 ∧
        ‖u‖ = 1 ∧
        MeasurableSet S ∧
        twoSegmentMeasure (1 / 2) Sᶜ = 0 ∧
        Set.InjOn (projLine u) S ∧
        IsSpectralPairReal (projMeasure u (twoSegmentMeasure (1 / 2))) Λ ∧
        IsSpectralPair (twoSegmentMeasure (1 / 2)) ((fun r : ℝ ↦ r • u) '' Λ) := by
  have ht0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hth : ∃ k : ℤ, (1 / 2 : ℝ) = (k : ℝ) / 2 := ⟨1, by norm_num⟩
  obtain ⟨s, hs⟩ := exists_finset_support_twoSegmentMeasure (1 / 2)
  obtain ⟨S, hS_meas, hS_null, hS_inj⟩ := ae_inj_antiDiagUnitVec_twoSegmentMeasure ht0
  have hreal : IsSpectralPairReal (projMeasure antiDiagUnitVec (twoSegmentMeasure (1 / 2)))
      (halfIntRealSpectrum (1 / 2)) :=
    isSpectralPairReal_projMeasure_antiDiag_of_half_int ht0 hth
  have hpair : IsSpectralPair (twoSegmentMeasure (1 / 2))
      ((fun r : ℝ ↦ r • antiDiagUnitVec) '' halfIntRealSpectrum (1 / 2)) :=
    (isSpectralPair_image_smul_iff_isSpectralPairReal ⟨s, hs⟩ norm_antiDiagUnitVec
      ⟨S, hS_meas, hS_null, hS_inj⟩ (halfIntRealSpectrum (1 / 2))).mpr hreal
  exact ⟨antiDiagUnitVec, s, S, halfIntRealSpectrum (1 / 2),
    instIsProbabilityMeasureTwoSegmentMeasure (1 / 2), hs, norm_antiDiagUnitVec,
    hS_meas, hS_null, hS_inj, hreal, hpair⟩

end BenchmarkWitnesses

end Papers.arxiv_2501_11367
