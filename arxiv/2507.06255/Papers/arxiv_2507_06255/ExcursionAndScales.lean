module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravabati Chingangbam, "On the statistical
   nature of Betti numbers and Euler characteristic of smooth random fields", arXiv:2507.06255,
   https://arxiv.org/abs/2507.06255v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Excursion Sets, Spectral Moments, Coherence Scales, and Packing Fractions

This module formalizes the foundational definitions and asymptotic scaling laws of Section 2 of
Pravabati Chingangbam, *On the statistical nature of Betti numbers and Euler characteristic of
smooth random fields* (`arXiv:2507.06255v1`):

1. **Excursion sets**: for a real-valued field `f : M → ℝ`, scale `σ₀ : ℝ`, and normalized
   threshold `ν : ℝ`, `excursionSet f σ₀ ν = {x ∈ M | ν * σ₀ ≤ f x}`, together with threshold
   antitonicity (`σ₀ > 0`) and sign-reversal duality under `f ↦ -f`.
2. **Spectral moments and coherence length**: the unsmoothed and Gaussian-kernel-smoothed spectral
   variances `spectralMoment` and `smoothedSpectralMoment` on `(0, ∞)`, and the squared
   characteristic scale `r_c^2 = σ₀^2 / σ₁^2` canceling the
   prefactor `1 / (2 π^2)`.
3. **Packing fraction and observation-scale limits**: `packingFraction L r_c d = (L / r_c) ^ d`
   and the four asymptotic regimes of Table 1 as the survey
   extent `L → ∞` or smoothing scale `R_s → 0⁺` for scale-free (`Type 1`) versus intrinsic-cutoff
   (`Type 2`) power spectra.

## Main declarations

* `Papers.arxiv_2507_06255.excursionSet`, `Papers.arxiv_2507_06255.excursionSet_def`,
  `Papers.arxiv_2507_06255.mem_excursionSet_iff`,
  `Papers.arxiv_2507_06255.excursionSet_antitone`,
  `Papers.arxiv_2507_06255.excursionSet_neg_eq`.
* `Papers.arxiv_2507_06255.spectralMoment`, `Papers.arxiv_2507_06255.spectralMoment_def`,
  `Papers.arxiv_2507_06255.smoothedSpectralMoment`,
  `Papers.arxiv_2507_06255.smoothedSpectralMoment_def`,
  `Papers.arxiv_2507_06255.coherenceScaleSq_eq_spectral_ratio`.
* `Papers.arxiv_2507_06255.packingFraction`, `Papers.arxiv_2507_06255.packingFraction_def`,
  `Papers.arxiv_2507_06255.packingFraction_type1_large_extent`,
  `Papers.arxiv_2507_06255.tendsto_packingFraction_type1_large_extent_of_asymptotic`,
  `Papers.arxiv_2507_06255.packingFraction_type1_large_extent_bounded`,
  `Papers.arxiv_2507_06255.tendsto_packingFraction_type1_small_smoothing`,
  `Papers.arxiv_2507_06255.tendsto_packingFraction_type1_small_smoothing_of_upper`,
  `Papers.arxiv_2507_06255.tendsto_packingFraction_type1_small_smoothing_of_asymptotic`,
  `Papers.arxiv_2507_06255.tendsto_packingFraction_type2_large_extent`,
  `Papers.arxiv_2507_06255.packingFraction_type2_small_smoothing`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2507.06255v1`, Section 2):

* Excursion set definition (lines 206, 504, 683): `excursionSet`, `excursionSet_antitone`,
  `excursionSet_neg_eq`.
* Spectral variances (Section 2, lines 215–226): `spectralMoment`,
  `smoothedSpectralMoment`, `coherenceScaleSq_eq_spectral_ratio`.
* Packing fraction and Table 1 (Section 2, lines 245–296):
  `packingFraction`, `packingFraction_type1_large_extent`,
  `tendsto_packingFraction_type1_large_extent_of_asymptotic`,
  `packingFraction_type1_large_extent_bounded`,
  `tendsto_packingFraction_type1_small_smoothing`,
  `tendsto_packingFraction_type1_small_smoothing_of_upper`,
  `tendsto_packingFraction_type1_small_smoothing_of_asymptotic`,
  `tendsto_packingFraction_type2_large_extent`,
  `packingFraction_type2_small_smoothing`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2507_06255

/-! ### Excursion sets -/

/-- The excursion set `𝒬^{(ν)} = {x ∈ M | ν * σ₀ ≤ f x}` of a real-valued field `f : M → ℝ` with
scale parameter `σ₀` at normalized threshold `ν`. -/
@[expose] def excursionSet {M : Type*} (f : M → ℝ) (σ₀ ν : ℝ) : Set M :=
  {x : M | ν * σ₀ ≤ f x}

/-- Definitional unfolding of `excursionSet`. -/
theorem excursionSet_def {M : Type*} (f : M → ℝ) (σ₀ ν : ℝ) :
    excursionSet f σ₀ ν = {x : M | ν * σ₀ ≤ f x} :=
  rfl

/-- Membership characterization for `excursionSet`. -/
@[simp]
theorem mem_excursionSet_iff {M : Type*} {f : M → ℝ} {σ₀ ν : ℝ} {x : M} :
    x ∈ excursionSet f σ₀ ν ↔ ν * σ₀ ≤ f x :=
  Iff.rfl

/-- Raising the normalized threshold `ν` shrinks the excursion set whenever `0 ≤ σ₀`. -/
theorem excursionSet_antitone {M : Type*} (f : M → ℝ) {σ₀ : ℝ} (hσ : 0 ≤ σ₀) :
    Antitone (excursionSet f σ₀) := by
  intro ν₁ ν₂ hν x hx
  exact (mul_le_mul_of_nonneg_right hν hσ).trans hx

/-- Negating the field `f ↦ -f` and threshold `ν ↦ -ν` transforms the excursion set into the
sublevel set `{x | f x ≤ ν * σ₀}`, which is the complement of the strict excursion set
`{x | ν * σ₀ < f x}`. -/
theorem excursionSet_neg_eq {M : Type*} (f : M → ℝ) (σ₀ ν : ℝ) :
    excursionSet (-f) σ₀ (-ν) = {x : M | ν * σ₀ < f x}ᶜ := by
  ext x
  simp only [mem_excursionSet_iff, Pi.neg_apply, neg_mul, neg_le_neg_iff, mem_compl_iff,
    mem_ofPred_eq, not_lt]

/-- At zero threshold `ν = 0`, the excursion set is `{x | 0 ≤ f x}` regardless of `σ₀`. -/
@[simp]
theorem excursionSet_zero {M : Type*} (f : M → ℝ) (σ₀ : ℝ) :
    excursionSet f σ₀ 0 = {x : M | 0 ≤ f x} := by
  ext x
  simp [excursionSet]

/-! ### Spectral moments and coherence length scale -/

/-- The `n`-th spectral variance `σ_n^2 = ∫_{k ∈ (0, ∞)} (k^2 / (2 π^2)) k^{2n} P(k) dk` of an
isotropic random field on `ℝ^3` with power spectrum `P : ℝ → ℝ`. -/
@[expose] def spectralMoment (P : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ k in Ioi (0 : ℝ), (k ^ 2 / (2 * Real.pi ^ 2)) * k ^ (2 * n) * P k

/-- Definitional unfolding of `spectralMoment`. -/
theorem spectralMoment_def (P : ℝ → ℝ) (n : ℕ) :
    spectralMoment P n =
      ∫ k in Ioi (0 : ℝ), (k ^ 2 / (2 * Real.pi ^ 2)) * k ^ (2 * n) * P k :=
  rfl

/-- The `n`-th smoothed spectral variance
`σ_n^2(R_s) = ∫_{k ∈ (0, ∞)} (k^2 / (2 π^2)) k^{2n} P(k) W(k R_s)^2 dk` with window transform
`W : ℝ → ℝ` at smoothing scale `R_s : ℝ`. -/
@[expose] def smoothedSpectralMoment (P W : ℝ → ℝ) (R_s : ℝ) (n : ℕ) : ℝ :=
  ∫ k in Ioi (0 : ℝ), (k ^ 2 / (2 * Real.pi ^ 2)) * k ^ (2 * n) * P k * W (k * R_s) ^ 2

/-- Definitional unfolding of `smoothedSpectralMoment`. -/
theorem smoothedSpectralMoment_def (P W : ℝ → ℝ) (R_s : ℝ) (n : ℕ) :
    smoothedSpectralMoment P W R_s n =
      ∫ k in Ioi (0 : ℝ), (k ^ 2 / (2 * Real.pi ^ 2)) * k ^ (2 * n) * P k * W (k * R_s) ^ 2 :=
  rfl

/-- When `W ≡ 1` (unsmoothed limit), `smoothedSpectralMoment` reduces to `spectralMoment`. -/
@[simp]
theorem smoothedSpectralMoment_one (P : ℝ → ℝ) (R_s : ℝ) (n : ℕ) :
    smoothedSpectralMoment P (fun _ ↦ 1) R_s n = spectralMoment P n := by
  simp [smoothedSpectralMoment, spectralMoment]

/-- The squared coherence length scale `r_c^2 = σ₀^2 / σ₁^2` simplifies to the ratio of the
`k^2`-weighted and `k^4`-weighted smoothed spectral integrals, canceling the common prefactor
`1 / (2 π^2)`. -/
theorem coherenceScaleSq_eq_spectral_ratio (P W : ℝ → ℝ) (R_s : ℝ) :
    smoothedSpectralMoment P W R_s 0 / smoothedSpectralMoment P W R_s 1 =
      (∫ k in Ioi (0 : ℝ), k ^ 2 * P k * W (k * R_s) ^ 2) /
        (∫ k in Ioi (0 : ℝ), k ^ 4 * P k * W (k * R_s) ^ 2) := by
  have hpi : (2 * Real.pi ^ 2) ≠ 0 := by positivity
  have h0 : smoothedSpectralMoment P W R_s 0 =
      (2 * Real.pi ^ 2)⁻¹ * ∫ k in Ioi (0 : ℝ), k ^ 2 * P k * W (k * R_s) ^ 2 := by
    rw [smoothedSpectralMoment_def, ← integral_const_mul]
    congr 1 with k
    simp only [Nat.mul_zero, pow_zero, mul_one]
    ring
  have h1 : smoothedSpectralMoment P W R_s 1 =
      (2 * Real.pi ^ 2)⁻¹ * ∫ k in Ioi (0 : ℝ), k ^ 4 * P k * W (k * R_s) ^ 2 := by
    rw [smoothedSpectralMoment_def, ← integral_const_mul]
    congr 1 with k
    ring
  rw [h0, h1, mul_div_mul_left _ _ (inv_ne_zero hpi)]

/-! ### Packing fraction and asymptotic scaling limits (Table 1) -/

/-- The dimensionless packing fraction `q = (L / r_c)^d` measuring the number of coherence-scale
structures of diameter `r_c` fitting inside a `d`-dimensional region of linear extent `L`. -/
@[expose] def packingFraction (L r_c : ℝ) (d : ℕ) : ℝ :=
  (L / r_c) ^ d

/-- Definitional unfolding of `packingFraction`. -/
theorem packingFraction_def (L r_c : ℝ) (d : ℕ) :
    packingFraction L r_c d = (L / r_c) ^ d :=
  rfl

/-- **Table 1, Row 1 (Type 1 spectrum, `L → ∞` with `R_s` fixed)**: when the power spectrum has no
intrinsic physical scale so `r_c(L) = c * L` (`c ≠ 0`), the packing fraction `q = c^{-d}` is
independent of `L` for all `L ≠ 0`. -/
theorem packingFraction_type1_large_extent {c L : ℝ} (hc : c ≠ 0) (hL : L ≠ 0) (d : ℕ) :
    packingFraction L (c * L) d = (c⁻¹) ^ d := by
  rw [packingFraction_def]
  congr 1
  field_simp [hc, hL]

/-- **Table 1, Row 1 (Type 1 spectrum, `L → ∞` with `R_s` fixed, asymptotic proportionality)**:
when `r_c(L)` is asymptotically proportional to `L` (`r_c(L) / L → c` with `c ≠ 0`), the
packing fraction `q(L, r_c(L), d)` converges to the finite constant `(c⁻¹) ^ d`. -/
theorem tendsto_packingFraction_type1_large_extent_of_asymptotic {r_c : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hr : Tendsto (fun L : ℝ ↦ r_c L / L) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun L : ℝ ↦ packingFraction L (r_c L) d) atTop (𝓝 ((c⁻¹) ^ d)) := by
  have hratio : Tendsto (fun L : ℝ ↦ L / r_c L) atTop (𝓝 c⁻¹) :=
    (hr.inv₀ hc).congr (fun L ↦ inv_div (r_c L) L)
  simpa [packingFraction_def] using hratio.pow d

/-- **Table 1, Row 1 (Type 1 spectrum, two-sided proportionality `r_c(L) = Θ(L)`)**:
when `0 < c₁` and eventually `c₁ * L ≤ r_c L ≤ c₂ * L` as `L → ∞`, the packing fraction
`q(L, r_c(L), d)` remains bounded between `(c₂⁻¹) ^ d` and `(c₁⁻¹) ^ d`. -/
theorem packingFraction_type1_large_extent_bounded {r_c : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hlo : ∀ᶠ L in atTop, c₁ * L ≤ r_c L)
    (hhi : ∀ᶠ L in atTop, r_c L ≤ c₂ * L) (d : ℕ) :
    ∀ᶠ L in atTop, (c₂⁻¹) ^ d ≤ packingFraction L (r_c L) d ∧
      packingFraction L (r_c L) d ≤ (c₁⁻¹) ^ d := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlo, hhi] with L hL hloL hhiL
  have hrc_pos : 0 < r_c L := lt_of_lt_of_le (mul_pos hc₁ hL) hloL
  have hc₂L_pos : 0 < c₂ * L := lt_of_lt_of_le hrc_pos hhiL
  have hc₂_pos : 0 < c₂ := pos_of_mul_pos_left hc₂L_pos hL.le
  have hinv_lo : c₂⁻¹ ≤ L / r_c L := by
    calc
      c₂⁻¹ = L / (c₂ * L) := by field_simp [hc₂_pos.ne', hL.ne']
      _ ≤ L / r_c L := div_le_div_of_nonneg_left hL.le hrc_pos hhiL
  have hinv_hi : L / r_c L ≤ c₁⁻¹ := by
    calc
      L / r_c L ≤ L / (c₁ * L) := div_le_div_of_nonneg_left hL.le (mul_pos hc₁ hL) hloL
      _ = c₁⁻¹ := by field_simp [hc₁.ne', hL.ne']
  unfold packingFraction
  exact ⟨pow_le_pow_left₀ (inv_pos.mpr hc₂_pos).le hinv_lo d,
    pow_le_pow_left₀ (div_pos hL hrc_pos).le hinv_hi d⟩

/-- **Table 1, Row 3 (Type 1 spectrum, `R_s → 0⁺` with `L > 0` fixed)**: when `r_c(R_s) = c * R_s`
(`c > 0`) in dimension `d ≥ 1`, the packing fraction `q(L, c * R_s, d)` diverges to `+∞` as
`R_s → 0⁺`. -/
theorem tendsto_packingFraction_type1_small_smoothing {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun R_s : ℝ ↦ packingFraction L (c * R_s) d) (𝓝[>] 0) atTop := by
  have hbase : Tendsto (fun R_s : ℝ ↦ L / (c * R_s)) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun R_s : ℝ ↦ c * R_s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hid : Tendsto (fun R_s : ℝ ↦ R_s) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using (tendsto_const_nhds (x := c)).mul hid
      · filter_upwards [self_mem_nhdsWithin] with R_s hR
        exact mul_pos hc hR
    exact Tendsto.const_mul_atTop hL (tendsto_inv_nhdsGT_zero.comp hmul)
  unfold packingFraction
  exact (tendsto_pow_atTop (by omega : d ≠ 0)).comp hbase

/-- **Table 1, Row 3 (Type 1 spectrum, `R_s → 0⁺` with `L > 0` fixed, upper proportionality)**:
whenever `0 < r_c(R_s) ≤ c * R_s` eventually as `R_s → 0⁺` (`c > 0`) in dimension `d ≥ 1`,
`q(L, r_c(R_s), d) → +∞`. -/
theorem tendsto_packingFraction_type1_small_smoothing_of_upper {r_c : ℝ → ℝ} {c L : ℝ}
    (hc : 0 < c) (hpos : ∀ᶠ R_s in 𝓝[>] 0, 0 < r_c R_s)
    (hupper : ∀ᶠ R_s in 𝓝[>] 0, r_c R_s ≤ c * R_s)
    (hL : 0 < L) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun R_s : ℝ ↦ packingFraction L (r_c R_s) d) (𝓝[>] 0) atTop := by
  have hle : ∀ᶠ R_s in 𝓝[>] 0, packingFraction L (c * R_s) d ≤ packingFraction L (r_c R_s) d := by
    filter_upwards [self_mem_nhdsWithin, hpos, hupper] with R_s hR hrc_pos hrc_le
    have hdiv : L / (c * R_s) ≤ L / r_c R_s :=
      div_le_div_of_nonneg_left hL.le hrc_pos hrc_le
    exact pow_le_pow_left₀ (div_pos hL (mul_pos hc hR)).le hdiv d
  exact tendsto_atTop_mono' _ hle (tendsto_packingFraction_type1_small_smoothing hc hL hd)

/-- **Table 1, Row 3 (Type 1 spectrum, `R_s → 0⁺` with `L > 0` fixed, asymptotic proportionality)**:
when `r_c(R_s)` is asymptotically proportional to `R_s` (`r_c(R_s) / R_s → c` as `R_s → 0⁺` with
`0 < c`) in dimension `d ≥ 1`, the packing fraction `q(L, r_c(R_s), d)` diverges to `+∞`. -/
theorem tendsto_packingFraction_type1_small_smoothing_of_asymptotic {r_c : ℝ → ℝ} {c L : ℝ}
    (hc : 0 < c) (hr : Tendsto (fun R_s : ℝ ↦ r_c R_s / R_s) (𝓝[>] 0) (𝓝 c))
    (hL : 0 < L) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun R_s : ℝ ↦ packingFraction L (r_c R_s) d) (𝓝[>] 0) atTop := by
  have hpos : ∀ᶠ R_s in 𝓝[>] 0, 0 < r_c R_s := by
    filter_upwards [self_mem_nhdsWithin, hr.eventually (Ioi_mem_nhds hc)] with R_s hR hq
    exact (div_pos_iff_of_pos_right hR).mp hq
  have hupper : ∀ᶠ R_s in 𝓝[>] 0, r_c R_s ≤ (c + 1) * R_s := by
    filter_upwards [self_mem_nhdsWithin, hr.eventually (Iio_mem_nhds (lt_add_one c))]
      with R_s hR hq
    exact (div_le_iff₀ hR).mp hq.le
  exact tendsto_packingFraction_type1_small_smoothing_of_upper (by positivity) hpos hupper hL hd

/-- **Table 1, Row 2 (Type 2 spectrum, `L → ∞` with `R_s` fixed)**: when an intrinsic physical
cutoff keeps `r_c = r₀ > 0` constant in dimension `d ≥ 1`, the packing fraction `q(L, r₀, d)`
diverges to `+∞` as `L → ∞`. -/
theorem tendsto_packingFraction_type2_large_extent {r₀ : ℝ} (hr : 0 < r₀) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun L : ℝ ↦ packingFraction L r₀ d) atTop atTop := by
  have hbase : Tendsto (fun L : ℝ ↦ L / r₀) atTop atTop := by
    simpa [div_eq_mul_inv] using Tendsto.atTop_mul_const (inv_pos.mpr hr) tendsto_id
  unfold packingFraction
  exact (tendsto_pow_atTop (by omega : d ≠ 0)).comp hbase

/-- **Table 1, Row 4 (Type 2 spectrum, `R_s → 0⁺` with `L` fixed)**: when an intrinsic physical
cutoff keeps `r_c = r₀` independent of `R_s`, the packing fraction `q(L, r₀, d)` remains
constant as `R_s → 0⁺`. -/
theorem packingFraction_type2_small_smoothing (L r₀ : ℝ) (d : ℕ) :
    Tendsto (fun _ : ℝ ↦ packingFraction L r₀ d) (𝓝[>] 0) (𝓝 (packingFraction L r₀ d)) :=
  tendsto_const_nhds

end Papers.arxiv_2507_06255
