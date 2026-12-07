module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rendon Restrepo, O. Gressel, "An
   efficient spectral Poisson solver for the nirvana-III code: the shearing-box case with
   vertical vacuum boundary conditions", arXiv:2510.10070 (v2),
   https://arxiv.org/abs/2510.10070v2, DOI: https://doi.org/10.1051/0004-6361/202557659. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10070.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real-Space 1D Poisson and Screened Helmholtz Green's Functions (`arXiv:2510.10070v2`)

Formalization of Section 2.3 (Equations (7)–(12) and Footnote 1) of S. Rendon Restrepo and
O. Gressel, *"An efficient spectral Poisson solver for the nirvana-III code: the shearing-box case
with vertical vacuum boundary conditions"* (`arXiv:2510.10070v2`, `A&A` 706, A65, 2026).

## Main declarations

* `integral_green1D_mul_split`, `greenConvolution1D_zero_eq_split`: splitting of the 1D free-space
  Green's function convolution at the evaluation point `z ∈ [-L_z/2, L_z/2]`.
* `hasDerivAt_greenConvolution1D_zero`, `deriv2_greenConvolution1D_zero`: first derivative and
  1D Poisson ODE `d²Φ/dz² = 4 π G ρ(z)` inside `(-L_z/2, L_z/2)` (`aa57659-25.tex`, Eqs. (7)–(8)
  and line 220).
* `greenConvolution1D_zero_eq_of_gt`, `deriv_greenConvolution1D_zero_of_gt`,
  `deriv2_greenConvolution1D_zero_of_gt`, `deriv_greenConvolution1D_zero_of_lt`,
  `deriv2_greenConvolution1D_zero_of_lt`, `greenConvolution1D_zero_antisymm_far_field`: exterior
  linear behavior, constant gravitational acceleration, and far-field force antisymmetry
  `dΦ/dz(-∞) = -dΦ/dz(+∞)` (`aa57659-25.tex`, lines 221–225 & 355).
* `greenConvolution1D_zero_const_slab`: parabolic potential equivalence for a uniform-density slab
  up to an additive constant (`aa57659-25.tex`, Footnote 1).
* `greenConvolution1D_helmholtz_eq_split`, `hasDerivAt_greenConvolution1D_helmholtz`,
  `deriv2_greenConvolution1D_helmholtz`, `deriv2_greenConvolution1D_helmholtz_of_lt_abs`:
  screened 1D Helmholtz Green's function convolution ODE `(d²/dz² - k²) Φ̃(z) = 4 π G ρ̃(z)` on
  `(-L_z/2, L_z/2)` and homogeneous equation in the vacuum exterior (`aa57659-25.tex`,
  Eqs. (9)–(11)).
* `abs_greenConvolution1D_helmholtz_le`, `tendsto_greenConvolution1D_helmholtz_atTop`,
  `tendsto_greenConvolution1D_helmholtz_atBot`: exponential vertical decay at `z → ±∞` for `k > 0`.
* `truncatedGreen1D_eq_helmholtzGreen1D_of_abs_le`,
  `truncatedGreenConvolution1D_eq_greenConvolution1D`: first VGF trick proving invariance of the
  vertical convolution on `[-L_z/2, L_z/2]` under rectangular truncation `L = α L_z` with `α > 1`
  (`aa57659-25.tex`, Eq. (12)).

## Source correspondence

Compiled source `aa57659-25.tex` (`arXiv:2510.10070v2`), Section 2.3,
Equations (7)–(12) and Footnote 1.
-/

public section

namespace Papers.arxiv_2510_10070

open MeasureTheory Set Real Filter Topology

/-! ### Section 2.3 (Eqs. (7)–(8), line 220 & Footnote 1): 1D Poisson Green's Function -/

/-- Identification of the 1D free-space Green's function `𝒢_{1D}(z, z')` with the `k = 0` screened
Helmholtz Green's function `𝒢_0(z - z')` (`aa57659-25.tex`, Eqs. (8) and (10)). -/
theorem green1D_eq_helmholtzGreen1D_zero (z z' : ℝ) :
    green1D z z' = helmholtzGreen1D 0 (z - z') := by
  rw [green1D_def, helmholtzGreen1D_zero]

/-- Splitting the 1D free-space Green's function integral at `z ∈ [-L_z/2, L_z/2]` into lower
and upper sub-intervals where `|z - z'|` has definite sign. -/
theorem integral_green1D_mul_split {Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Icc (-Lz / 2) (Lz / 2))
    (hρ : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2)) :
    ∫ z' in (-Lz / 2)..(Lz / 2), green1D z z' * ρ z' =
      (1 / 2) * (∫ z' in (-Lz / 2)..z, (z - z') * ρ z') +
        (1 / 2) * (∫ z' in z..(Lz / 2), (z' - z) * ρ z') := by
  have hcont : Continuous (fun z' ↦ green1D z z') := by simp only [green1D_def]; fun_prop
  have hint : IntervalIntegrable (fun z' ↦ green1D z z' * ρ z') volume (-Lz / 2) (Lz / 2) :=
    hρ.continuousOn_mul hcont.continuousOn
  have hab : -Lz / 2 ≤ Lz / 2 := hz.1.trans hz.2
  have hsub : uIcc (-Lz / 2) (Lz / 2) = Icc (-Lz / 2) (Lz / 2) := uIcc_of_le hab
  have hsub1 : uIcc (-Lz / 2) z ⊆ uIcc (-Lz / 2) (Lz / 2) := by
    rw [hsub]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hz
  have hsub2 : uIcc z (Lz / 2) ⊆ uIcc (-Lz / 2) (Lz / 2) := by
    rw [hsub]; exact uIcc_subset_Icc hz (right_mem_Icc.mpr hab)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have hleft :
      ∫ z' in (-Lz / 2)..z, green1D z z' * ρ z' =
        (1 / 2) * ∫ z' in (-Lz / 2)..z, (z - z') * ρ z' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.1] at hz'
    rw [green1D_def, abs_of_nonneg (sub_nonneg.mpr hz'.2)]
    ring
  have hright :
      ∫ z' in z..(Lz / 2), green1D z z' * ρ z' =
        (1 / 2) * ∫ z' in z..(Lz / 2), (z' - z) * ρ z' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.2] at hz'
    rw [green1D_def, abs_of_nonpos (sub_nonpos.mpr hz'.1), neg_sub]
    ring
  rw [hleft, hright]

/-- Piece-wise representation of `greenConvolution1D G Lz 0 ρ z` for `z ∈ [-L_z/2, L_z/2]`. -/
theorem greenConvolution1D_zero_eq_split {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Icc (-Lz / 2) (Lz / 2))
    (hρ : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2)) :
    greenConvolution1D G Lz 0 ρ z =
      2 * π * G *
        ((∫ z' in (-Lz / 2)..z, (z - z') * ρ z') +
          (∫ z' in z..(Lz / 2), (z' - z) * ρ z')) := by
  rw [greenConvolution1D_def]
  have hcongr :
      ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D 0 (z - z') * ρ z' =
        ∫ z' in (-Lz / 2)..(Lz / 2), green1D z z' * ρ z' :=
    intervalIntegral.integral_congr fun z' _ ↦ by rw [green1D_eq_helmholtzGreen1D_zero]
  rw [hcongr, integral_green1D_mul_split hz hρ]
  ring

private lemma hasDerivAt_integral_sub_mul_left {a b z : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hρ : ContinuousOn ρ (Icc a b)) (hz : z ∈ Ioo a b) :
    HasDerivAt (fun w ↦ ∫ z' in a..w, (w - z') * ρ z') (∫ z' in a..z, ρ z') z := by
  have hρ_int : IntervalIntegrable ρ volume a b := hρ.intervalIntegrable_of_Icc hab.le
  have hρz_int : IntervalIntegrable (fun z' ↦ z' * ρ z') volume a b :=
    hρ_int.continuousOn_mul continuous_id.continuousOn
  have hsub_int : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hz_mem : z ∈ Icc a b := Ioo_subset_Icc_self hz
  have hsub_az : uIcc a z ⊆ uIcc a b := by
    rw [hsub_int]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hz_mem
  have hca_ρ : ContinuousAt ρ z := hρ.continuousAt (Icc_mem_nhds hz.1 hz.2)
  have hsm_ρ : StronglyMeasurableAtFilter ρ (nhds z) volume :=
    (hρ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz
  have h1 : HasDerivAt (fun w ↦ ∫ z' in a..w, ρ z') (ρ z) z :=
    intervalIntegral.integral_hasDerivAt_right (hρ_int.mono_set hsub_az) hsm_ρ hca_ρ
  have h2 : HasDerivAt (fun w ↦ ∫ z' in a..w, z' * ρ z') (z * ρ z) z := by
    have hc : ContinuousAt (fun z' ↦ z' * ρ z') z := continuousAt_id.mul hca_ρ
    have hsm : StronglyMeasurableAtFilter (fun z' ↦ z' * ρ z') (nhds z) volume :=
      ((continuousOn_id.mul hρ).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo z hz
    exact intervalIntegral.integral_hasDerivAt_right (hρz_int.mono_set hsub_az) hsm hc
  have hcomb : HasDerivAt
      (fun w ↦ w * (∫ z' in a..w, ρ z') - (∫ z' in a..w, z' * ρ z'))
      (∫ z' in a..z, ρ z') z :=
    (((hasDerivAt_id z).mul h1).sub h2).congr_deriv (by simp only [id_eq]; ring)
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
  have hsub_aw : uIcc a w ⊆ uIcc a b := by
    rw [hsub_int]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hw)
  have hρ_w : IntervalIntegrable ρ volume a w := hρ_int.mono_set hsub_aw
  have hρz_w : IntervalIntegrable (fun z' ↦ z' * ρ z') volume a w := hρz_int.mono_set hsub_aw
  have hlin : ∫ z' in a..w, (w - z') * ρ z' =
      ∫ z' in a..w, (w * ρ z' - z' * ρ z') :=
    intervalIntegral.integral_congr fun z' _ ↦ by ring
  rw [hlin, intervalIntegral.integral_sub (hρ_w.const_mul w) hρz_w,
    intervalIntegral.integral_const_mul]

private lemma hasDerivAt_integral_sub_mul_right {a b z : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (hρ : ContinuousOn ρ (Icc a b)) (hz : z ∈ Ioo a b) :
    HasDerivAt (fun w ↦ ∫ z' in w..b, (z' - w) * ρ z') (-(∫ z' in z..b, ρ z')) z := by
  have hρ_int : IntervalIntegrable ρ volume a b := hρ.intervalIntegrable_of_Icc hab.le
  have hρz_int : IntervalIntegrable (fun z' ↦ z' * ρ z') volume a b :=
    hρ_int.continuousOn_mul continuous_id.continuousOn
  have hsub_int : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hz_mem : z ∈ Icc a b := Ioo_subset_Icc_self hz
  have hsub_zb : uIcc z b ⊆ uIcc a b := by
    rw [hsub_int]; exact uIcc_subset_Icc hz_mem (right_mem_Icc.mpr hab.le)
  have hca_ρ : ContinuousAt ρ z := hρ.continuousAt (Icc_mem_nhds hz.1 hz.2)
  have hsm_ρ : StronglyMeasurableAtFilter ρ (nhds z) volume :=
    (hρ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz
  have h1 : HasDerivAt (fun w ↦ ∫ z' in w..b, ρ z') (-ρ z) z :=
    intervalIntegral.integral_hasDerivAt_left (hρ_int.mono_set hsub_zb) hsm_ρ hca_ρ
  have h2 : HasDerivAt (fun w ↦ ∫ z' in w..b, z' * ρ z') (-(z * ρ z)) z := by
    have hc : ContinuousAt (fun z' ↦ z' * ρ z') z := continuousAt_id.mul hca_ρ
    have hsm : StronglyMeasurableAtFilter (fun z' ↦ z' * ρ z') (nhds z) volume :=
      ((continuousOn_id.mul hρ).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo z hz
    exact intervalIntegral.integral_hasDerivAt_left (hρz_int.mono_set hsub_zb) hsm hc
  have hcomb : HasDerivAt
      (fun w ↦ (∫ z' in w..b, z' * ρ z') - w * (∫ z' in w..b, ρ z'))
      (-(∫ z' in z..b, ρ z')) z :=
    (h2.sub ((hasDerivAt_id z).mul h1)).congr_deriv (by simp only [id_eq]; ring)
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
  have hsub_wb : uIcc w b ⊆ uIcc a b := by
    rw [hsub_int]; exact uIcc_subset_Icc (Ioo_subset_Icc_self hw) (right_mem_Icc.mpr hab.le)
  have hρ_w : IntervalIntegrable ρ volume w b := hρ_int.mono_set hsub_wb
  have hρz_w : IntervalIntegrable (fun z' ↦ z' * ρ z') volume w b := hρz_int.mono_set hsub_wb
  have hlin : ∫ z' in w..b, (z' - w) * ρ z' =
      ∫ z' in w..b, (z' * ρ z' - w * ρ z') :=
    intervalIntegral.integral_congr fun z' _ ↦ by ring
  rw [hlin, intervalIntegral.integral_sub hρz_w (hρ_w.const_mul w),
    intervalIntegral.integral_const_mul]

/-- First derivative of the 1D Poisson convolution potential inside `(-L_z/2, L_z/2)`
(`aa57659-25.tex`, Sect. 2.3, Eq. (8) & line 220). -/
theorem hasDerivAt_greenConvolution1D_zero {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hρ : ContinuousOn ρ (Icc (-Lz / 2) (Lz / 2)))
    (hz : z ∈ Ioo (-Lz / 2) (Lz / 2)) :
    HasDerivAt (greenConvolution1D G Lz 0 ρ)
      (2 * π * G * ((∫ z' in (-Lz / 2)..z, ρ z') - (∫ z' in z..(Lz / 2), ρ z'))) z := by
  have hab : -Lz / 2 < Lz / 2 := by linarith
  have hρ_int : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2) :=
    hρ.intervalIntegrable_of_Icc hab.le
  have hl := hasDerivAt_integral_sub_mul_left hab hρ hz
  have hr := hasDerivAt_integral_sub_mul_right hab hρ hz
  have hsum : HasDerivAt
      (fun w ↦ 2 * π * G *
        ((∫ z' in (-Lz / 2)..w, (w - z') * ρ z') +
          (∫ z' in w..(Lz / 2), (z' - w) * ρ z')))
      (2 * π * G * ((∫ z' in (-Lz / 2)..z, ρ z') - (∫ z' in z..(Lz / 2), ρ z'))) z :=
    ((hl.add hr).const_mul (2 * π * G)).congr_deriv (by ring)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
  exact greenConvolution1D_zero_eq_split (Ioo_subset_Icc_self hw) hρ_int

/-- Second derivative of the 1D Poisson convolution potential inside `(-L_z/2, L_z/2)`:
`d²Φ/dz² = 4 π G ρ(z)` (`aa57659-25.tex`, Sect. 2.3, Eqs. (7)–(8) & line 220). -/
theorem deriv2_greenConvolution1D_zero {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hρ : ContinuousOn ρ (Icc (-Lz / 2) (Lz / 2)))
    (hz : z ∈ Ioo (-Lz / 2) (Lz / 2)) :
    deriv2 (greenConvolution1D G Lz 0 ρ) z = 4 * π * G * ρ z := by
  have hab : -Lz / 2 < Lz / 2 := by linarith
  have hρ_int : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2) :=
    hρ.intervalIntegrable_of_Icc hab.le
  have hsub_int : uIcc (-Lz / 2) (Lz / 2) = Icc (-Lz / 2) (Lz / 2) := uIcc_of_le hab.le
  have hz_mem : z ∈ Icc (-Lz / 2) (Lz / 2) := Ioo_subset_Icc_self hz
  have hsub1 : uIcc (-Lz / 2) z ⊆ uIcc (-Lz / 2) (Lz / 2) := by
    rw [hsub_int]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hz_mem
  have hsub2 : uIcc z (Lz / 2) ⊆ uIcc (-Lz / 2) (Lz / 2) := by
    rw [hsub_int]; exact uIcc_subset_Icc hz_mem (right_mem_Icc.mpr hab.le)
  have hca_ρ : ContinuousAt ρ z := hρ.continuousAt (Icc_mem_nhds hz.1 hz.2)
  have hsm_ρ : StronglyMeasurableAtFilter ρ (nhds z) volume :=
    (hρ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz
  have h1 : HasDerivAt (fun w ↦ ∫ z' in (-Lz / 2)..w, ρ z') (ρ z) z :=
    intervalIntegral.integral_hasDerivAt_right (hρ_int.mono_set hsub1) hsm_ρ hca_ρ
  have h2 : HasDerivAt (fun w ↦ ∫ z' in w..(Lz / 2), ρ z') (-ρ z) z :=
    intervalIntegral.integral_hasDerivAt_left (hρ_int.mono_set hsub2) hsm_ρ hca_ρ
  have hd2 : HasDerivAt
      (fun w ↦ 2 * π * G * ((∫ z' in (-Lz / 2)..w, ρ z') - (∫ z' in w..(Lz / 2), ρ z')))
      (4 * π * G * ρ z) z :=
    ((h1.sub h2).const_mul (2 * π * G)).congr_deriv (by ring)
  have heq : deriv (greenConvolution1D G Lz 0 ρ) =ᶠ[nhds z]
      fun w ↦ 2 * π * G * ((∫ z' in (-Lz / 2)..w, ρ z') - (∫ z' in w..(Lz / 2), ρ z')) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact (hasDerivAt_greenConvolution1D_zero hLz hρ hw).deriv
  rw [deriv2_apply, heq.deriv_eq, hd2.deriv]

/-- Above the slab (`z > L_z/2`), the 1D Poisson convolution potential reduces to the linear
function `2 π G ∫_{-L_z/2}^{L_z/2} (z - z') ρ(z') dz'` (`aa57659-25.tex`, lines 221–225). -/
theorem greenConvolution1D_zero_eq_of_gt {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 < z) :
    greenConvolution1D G Lz 0 ρ z =
      2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), (z - z') * ρ z' := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  rw [greenConvolution1D_def]
  have hcongr :
      ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D 0 (z - z') * ρ z' =
        (1 / 2) * ∫ z' in (-Lz / 2)..(Lz / 2), (z - z') * ρ z' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hab] at hz'
    rw [helmholtzGreen1D_zero, abs_of_pos (by linarith [hz'.2])]
    ring
  rw [hcongr]
  ring

/-- Below the slab (`z < -L_z/2`), the 1D Poisson convolution potential reduces to the linear
function `2 π G ∫_{-L_z/2}^{L_z/2} (z' - z) ρ(z') dz'` (`aa57659-25.tex`, lines 221–225). -/
theorem greenConvolution1D_zero_eq_of_lt {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hz : z < -Lz / 2) :
    greenConvolution1D G Lz 0 ρ z =
      2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), (z' - z) * ρ z' := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  rw [greenConvolution1D_def]
  have hcongr :
      ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D 0 (z - z') * ρ z' =
        (1 / 2) * ∫ z' in (-Lz / 2)..(Lz / 2), (z' - z) * ρ z' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hab] at hz'
    rw [helmholtzGreen1D_zero, abs_of_neg (by linarith [hz'.1]), neg_sub]
    ring
  rw [hcongr]
  ring

/-- Constant gravitational acceleration above the slab (`z > L_z/2`) (`aa57659-25.tex`,
lines 221–225 & 355). -/
theorem deriv_greenConvolution1D_zero_of_gt {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hρ : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2))
    (hz : Lz / 2 < z) :
    deriv (greenConvolution1D G Lz 0 ρ) z =
      2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), ρ z' := by
  have hρz : IntervalIntegrable (fun z' ↦ z' * ρ z') volume (-Lz / 2) (Lz / 2) :=
    hρ.continuousOn_mul continuous_id.continuousOn
  set M := ∫ z' in (-Lz / 2)..(Lz / 2), ρ z'
  set P := ∫ z' in (-Lz / 2)..(Lz / 2), z' * ρ z'
  have hd : HasDerivAt (fun w ↦ 2 * π * G * (w * M - P)) (2 * π * G * M) z :=
    ((((hasDerivAt_id z).mul_const M).sub_const P).const_mul (2 * π * G)).congr_deriv (by ring)
  have heq : greenConvolution1D G Lz 0 ρ =ᶠ[nhds z] fun w ↦ 2 * π * G * (w * M - P) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    rw [greenConvolution1D_zero_eq_of_gt hLz hw]
    have hlin : ∫ z' in (-Lz / 2)..(Lz / 2), (w - z') * ρ z' =
        ∫ z' in (-Lz / 2)..(Lz / 2), (w * ρ z' - z' * ρ z') :=
      intervalIntegral.integral_congr fun z' _ ↦ by ring
    rw [hlin, intervalIntegral.integral_sub (hρ.const_mul w) hρz,
      intervalIntegral.integral_const_mul]
  exact (hd.congr_of_eventuallyEq heq).deriv

/-- Vanishing second derivative `d²Φ/dz² = 0` in the upper vacuum exterior `z > L_z/2`. -/
theorem deriv2_greenConvolution1D_zero_of_gt {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hρ : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2))
    (hz : Lz / 2 < z) :
    deriv2 (greenConvolution1D G Lz 0 ρ) z = 0 := by
  have heq : deriv (greenConvolution1D G Lz 0 ρ) =ᶠ[nhds z]
      fun _ ↦ 2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), ρ z' := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact deriv_greenConvolution1D_zero_of_gt hLz hρ hw
  rw [deriv2_apply, heq.deriv_eq, deriv_const]

/-- Constant gravitational acceleration below the slab (`z < -L_z/2`) (`aa57659-25.tex`,
lines 221–225 & 355). -/
theorem deriv_greenConvolution1D_zero_of_lt {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hρ : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2))
    (hz : z < -Lz / 2) :
    deriv (greenConvolution1D G Lz 0 ρ) z =
      -(2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), ρ z') := by
  have hρz : IntervalIntegrable (fun z' ↦ z' * ρ z') volume (-Lz / 2) (Lz / 2) :=
    hρ.continuousOn_mul continuous_id.continuousOn
  set M := ∫ z' in (-Lz / 2)..(Lz / 2), ρ z'
  set P := ∫ z' in (-Lz / 2)..(Lz / 2), z' * ρ z'
  have hd : HasDerivAt (fun w ↦ 2 * π * G * (P - w * M)) (-(2 * π * G * M)) z :=
    ((((hasDerivAt_const z P).sub ((hasDerivAt_id z).mul_const M))).const_mul
      (2 * π * G)).congr_deriv (by ring)
  have heq : greenConvolution1D G Lz 0 ρ =ᶠ[nhds z] fun w ↦ 2 * π * G * (P - w * M) := by
    filter_upwards [Iio_mem_nhds hz] with w hw
    rw [greenConvolution1D_zero_eq_of_lt hLz hw]
    have hlin : ∫ z' in (-Lz / 2)..(Lz / 2), (z' - w) * ρ z' =
        ∫ z' in (-Lz / 2)..(Lz / 2), (z' * ρ z' - w * ρ z') :=
      intervalIntegral.integral_congr fun z' _ ↦ by ring
    rw [hlin, intervalIntegral.integral_sub hρz (hρ.const_mul w),
      intervalIntegral.integral_const_mul]
  exact (hd.congr_of_eventuallyEq heq).deriv

/-- Vanishing second derivative `d²Φ/dz² = 0` in the lower vacuum exterior `z < -L_z/2`. -/
theorem deriv2_greenConvolution1D_zero_of_lt {G Lz : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hρ : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2))
    (hz : z < -Lz / 2) :
    deriv2 (greenConvolution1D G Lz 0 ρ) z = 0 := by
  have heq : deriv (greenConvolution1D G Lz 0 ρ) =ᶠ[nhds z]
      fun _ ↦ -(2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), ρ z') := by
    filter_upwards [Iio_mem_nhds hz] with w hw
    exact deriv_greenConvolution1D_zero_of_lt hLz hρ hw
  rw [deriv2_apply, heq.deriv_eq, deriv_const]

/-- Far-field antisymmetry `dΦ/dz(z₁) = -dΦ/dz(z₂)` of the 1D vertical force below and above
the slab (`aa57659-25.tex`, lines 221–225 & 355). -/
theorem greenConvolution1D_zero_antisymm_far_field {G Lz : ℝ} {ρ : ℝ → ℝ} {z₁ z₂ : ℝ}
    (hLz : 0 < Lz) (hρ : IntervalIntegrable ρ volume (-Lz / 2) (Lz / 2))
    (hz₁ : z₁ < -Lz / 2) (hz₂ : Lz / 2 < z₂) :
    deriv (greenConvolution1D G Lz 0 ρ) z₁ = -deriv (greenConvolution1D G Lz 0 ρ) z₂ := by
  rw [deriv_greenConvolution1D_zero_of_lt hLz hρ hz₁,
    deriv_greenConvolution1D_zero_of_gt hLz hρ hz₂]

/-- Parabolic potential equivalence for a uniform-density slab `ρ(z) = ρ₀` on `[-L_z/2, L_z/2]`,
matching `sashaBackgroundPotential G ρ0 0 z` up to the additive constant `π G ρ₀ L_z² / 2`
(`aa57659-25.tex`, Sect. 2.3, Footnote 1). -/
theorem greenConvolution1D_zero_const_slab {G Lz ρ0 z : ℝ}
    (hz : z ∈ Icc (-Lz / 2) (Lz / 2)) :
    greenConvolution1D G Lz 0 (fun _ ↦ ρ0) z =
      sashaBackgroundPotential G ρ0 0 z + π * G * ρ0 * (Lz ^ 2 / 2) := by
  have hρ : IntervalIntegrable (fun _ : ℝ ↦ ρ0) volume (-Lz / 2) (Lz / 2) :=
    intervalIntegrable_const
  rw [greenConvolution1D_zero_eq_split hz hρ, sashaBackgroundPotential_def]
  have hint_z : ∀ a b : ℝ, IntervalIntegrable (fun z' : ℝ ↦ z' * ρ0) volume a b := fun a b ↦
    (continuous_id.mul continuous_const).intervalIntegrable a b
  have hleft :
      ∫ z' in (-Lz / 2)..z, (z - z') * ρ0 =
        ρ0 * (z ^ 2 / 2 + z * Lz / 2 + Lz ^ 2 / 8) := by
    have hrew : ∫ z' in (-Lz / 2)..z, (z - z') * ρ0 =
        ∫ z' in (-Lz / 2)..z, (z * ρ0 - z' * ρ0) :=
      intervalIntegral.integral_congr fun z' _ ↦ by ring
    rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const (hint_z (-Lz / 2) z),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hright :
      ∫ z' in z..(Lz / 2), (z' - z) * ρ0 =
        ρ0 * (z ^ 2 / 2 - z * Lz / 2 + Lz ^ 2 / 8) := by
    have hrew : ∫ z' in z..(Lz / 2), (z' - z) * ρ0 =
        ∫ z' in z..(Lz / 2), (z' * ρ0 - z * ρ0) :=
      intervalIntegral.integral_congr fun z' _ ↦ by ring
    rw [hrew, intervalIntegral.integral_sub (hint_z z (Lz / 2)) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
    simp only [smul_eq_mul]
    ring
  rw [hleft, hright]
  ring

/-! ### Section 2.3 (Eqs. (9)–(11)): Screened 1D Helmholtz Green's Function -/

/-- Exponential-factor splitting of the screened 1D Helmholtz convolution at
`z ∈ [-L_z/2, L_z/2]` for `k ≠ 0` (`aa57659-25.tex`, Eqs. (10)–(11)). -/
theorem greenConvolution1D_helmholtz_eq_split {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hk : k ≠ 0) (hz : z ∈ Icc (-Lz / 2) (Lz / 2))
    (hρ : IntervalIntegrable ρtilde volume (-Lz / 2) (Lz / 2)) :
    greenConvolution1D G Lz k ρtilde z =
      -(2 * π * G / k) *
        (Real.exp (-k * z) * (∫ z' in (-Lz / 2)..z, Real.exp (k * z') * ρtilde z') +
          Real.exp (k * z) * (∫ z' in z..(Lz / 2), Real.exp (-k * z') * ρtilde z')) := by
  have hcont : Continuous (fun z' ↦ helmholtzGreen1D k (z - z')) := by
    simp only [helmholtzGreen1D_of_ne_zero hk]; fun_prop
  have hint : IntervalIntegrable (fun z' ↦ helmholtzGreen1D k (z - z') * ρtilde z')
      volume (-Lz / 2) (Lz / 2) :=
    hρ.continuousOn_mul hcont.continuousOn
  have hab : -Lz / 2 ≤ Lz / 2 := hz.1.trans hz.2
  have hsub : uIcc (-Lz / 2) (Lz / 2) = Icc (-Lz / 2) (Lz / 2) := uIcc_of_le hab
  have hsub1 : uIcc (-Lz / 2) z ⊆ uIcc (-Lz / 2) (Lz / 2) := by
    rw [hsub]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hz
  have hsub2 : uIcc z (Lz / 2) ⊆ uIcc (-Lz / 2) (Lz / 2) := by
    rw [hsub]; exact uIcc_subset_Icc hz (right_mem_Icc.mpr hab)
  rw [greenConvolution1D_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have hleft :
      ∫ z' in (-Lz / 2)..z, helmholtzGreen1D k (z - z') * ρtilde z' =
        -(1 / (2 * k)) * Real.exp (-k * z) *
          ∫ z' in (-Lz / 2)..z, Real.exp (k * z') * ρtilde z' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.1] at hz'
    rw [helmholtzGreen1D_of_ne_zero hk, abs_of_nonneg (sub_nonneg.mpr hz'.2),
      show -k * (z - z') = -k * z + k * z' by ring, Real.exp_add]
    ring
  have hright :
      ∫ z' in z..(Lz / 2), helmholtzGreen1D k (z - z') * ρtilde z' =
        -(1 / (2 * k)) * Real.exp (k * z) *
          ∫ z' in z..(Lz / 2), Real.exp (-k * z') * ρtilde z' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.2] at hz'
    rw [helmholtzGreen1D_of_ne_zero hk, abs_of_nonpos (sub_nonpos.mpr hz'.1), neg_sub,
      show -k * (z' - z) = k * z + -k * z' by ring, Real.exp_add]
    ring
  rw [hleft, hright]
  field_simp [hk]
  ring

private lemma hasDerivAt_exp_integral_left {a b k z : ℝ} {ρtilde : ℝ → ℝ}
    (hab : a < b) (hρ : ContinuousOn ρtilde (Icc a b)) (hz : z ∈ Ioo a b) :
    HasDerivAt
      (fun w ↦ Real.exp (-k * w) * ∫ z' in a..w, Real.exp (k * z') * ρtilde z')
      (-k * Real.exp (-k * z) * (∫ z' in a..z, Real.exp (k * z') * ρtilde z') + ρtilde z) z := by
  have hcont_exp : Continuous (fun z' : ℝ ↦ Real.exp (k * z')) := by fun_prop
  have hint_all : IntervalIntegrable (fun z' ↦ Real.exp (k * z') * ρtilde z') volume a b :=
    (hρ.intervalIntegrable_of_Icc hab.le).continuousOn_mul hcont_exp.continuousOn
  have hsub : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hsub_az : uIcc a z ⊆ uIcc a b := by
    rw [hsub]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hz)
  have hca : ContinuousAt (fun z' ↦ Real.exp (k * z') * ρtilde z') z :=
    hcont_exp.continuousAt.mul (hρ.continuousAt (Icc_mem_nhds hz.1 hz.2))
  have hsm : StronglyMeasurableAtFilter (fun z' ↦ Real.exp (k * z') * ρtilde z') (nhds z) volume :=
    ((hcont_exp.continuousOn.mul hρ).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      isOpen_Ioo z hz
  have hint_deriv : HasDerivAt (fun w ↦ ∫ z' in a..w, Real.exp (k * z') * ρtilde z')
      (Real.exp (k * z) * ρtilde z) z :=
    intervalIntegral.integral_hasDerivAt_right (hint_all.mono_set hsub_az) hsm hca
  have hexp_deriv : HasDerivAt (fun w ↦ Real.exp (-k * w)) (-k * Real.exp (-k * z)) z :=
    (((hasDerivAt_id z).const_mul (-k)).exp).congr_deriv (by simp only [id_eq]; ring)
  have hexp_cancel : Real.exp (-k * z) * Real.exp (k * z) = 1 := by
    rw [← Real.exp_add]; simp
  refine (hexp_deriv.mul hint_deriv).congr_deriv ?_
  calc
    -k * Real.exp (-k * z) * (∫ z' in a..z, Real.exp (k * z') * ρtilde z') +
        Real.exp (-k * z) * (Real.exp (k * z) * ρtilde z)
        = -k * Real.exp (-k * z) * (∫ z' in a..z, Real.exp (k * z') * ρtilde z') +
            (Real.exp (-k * z) * Real.exp (k * z)) * ρtilde z := by ring
    _ = -k * Real.exp (-k * z) * (∫ z' in a..z, Real.exp (k * z') * ρtilde z') + ρtilde z := by
          rw [hexp_cancel, one_mul]

private lemma hasDerivAt_exp_integral_right {a b k z : ℝ} {ρtilde : ℝ → ℝ}
    (hab : a < b) (hρ : ContinuousOn ρtilde (Icc a b)) (hz : z ∈ Ioo a b) :
    HasDerivAt
      (fun w ↦ Real.exp (k * w) * ∫ z' in w..b, Real.exp (-k * z') * ρtilde z')
      (k * Real.exp (k * z) * (∫ z' in z..b, Real.exp (-k * z') * ρtilde z') - ρtilde z) z := by
  have hcont_exp : Continuous (fun z' : ℝ ↦ Real.exp (-k * z')) := by fun_prop
  have hint_all : IntervalIntegrable (fun z' ↦ Real.exp (-k * z') * ρtilde z') volume a b :=
    (hρ.intervalIntegrable_of_Icc hab.le).continuousOn_mul hcont_exp.continuousOn
  have hsub : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hsub_zb : uIcc z b ⊆ uIcc a b := by
    rw [hsub]; exact uIcc_subset_Icc (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr hab.le)
  have hca : ContinuousAt (fun z' ↦ Real.exp (-k * z') * ρtilde z') z :=
    hcont_exp.continuousAt.mul (hρ.continuousAt (Icc_mem_nhds hz.1 hz.2))
  have hsm : StronglyMeasurableAtFilter (fun z' ↦ Real.exp (-k * z') * ρtilde z') (nhds z) volume :=
    ((hcont_exp.continuousOn.mul hρ).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      isOpen_Ioo z hz
  have hint_deriv : HasDerivAt (fun w ↦ ∫ z' in w..b, Real.exp (-k * z') * ρtilde z')
      (-(Real.exp (-k * z) * ρtilde z)) z :=
    intervalIntegral.integral_hasDerivAt_left (hint_all.mono_set hsub_zb) hsm hca
  have hexp_deriv : HasDerivAt (fun w ↦ Real.exp (k * w)) (k * Real.exp (k * z)) z :=
    (((hasDerivAt_id z).const_mul k).exp).congr_deriv (by simp only [id_eq]; ring)
  have hexp_cancel : Real.exp (k * z) * Real.exp (-k * z) = 1 := by
    rw [← Real.exp_add]; simp
  refine (hexp_deriv.mul hint_deriv).congr_deriv ?_
  calc
    k * Real.exp (k * z) * (∫ z' in z..b, Real.exp (-k * z') * ρtilde z') +
        Real.exp (k * z) * -(Real.exp (-k * z) * ρtilde z)
        = k * Real.exp (k * z) * (∫ z' in z..b, Real.exp (-k * z') * ρtilde z') -
            (Real.exp (k * z) * Real.exp (-k * z)) * ρtilde z := by ring
    _ = k * Real.exp (k * z) * (∫ z' in z..b, Real.exp (-k * z') * ρtilde z') - ρtilde z := by
          rw [hexp_cancel, one_mul]

/-- First derivative of the screened 1D Helmholtz convolution potential inside `(-L_z/2, L_z/2)`
for `k ≠ 0` (`aa57659-25.tex`, Sect. 2.3, Eqs. (9)–(11)). -/
theorem hasDerivAt_greenConvolution1D_helmholtz {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hρ : ContinuousOn ρtilde (Icc (-Lz / 2) (Lz / 2)))
    (hz : z ∈ Ioo (-Lz / 2) (Lz / 2)) :
    HasDerivAt (greenConvolution1D G Lz k ρtilde)
      (2 * π * G *
        (Real.exp (-k * z) * (∫ z' in (-Lz / 2)..z, Real.exp (k * z') * ρtilde z') -
          Real.exp (k * z) * (∫ z' in z..(Lz / 2), Real.exp (-k * z') * ρtilde z'))) z := by
  have hab : -Lz / 2 < Lz / 2 := by linarith
  have hρ_int : IntervalIntegrable ρtilde volume (-Lz / 2) (Lz / 2) :=
    hρ.intervalIntegrable_of_Icc hab.le
  have hl := hasDerivAt_exp_integral_left (k := k) hab hρ hz
  have hr := hasDerivAt_exp_integral_right (k := k) hab hρ hz
  have hsum : HasDerivAt
      (fun w ↦ -(2 * π * G / k) *
        (Real.exp (-k * w) * (∫ z' in (-Lz / 2)..w, Real.exp (k * z') * ρtilde z') +
          Real.exp (k * w) * (∫ z' in w..(Lz / 2), Real.exp (-k * z') * ρtilde z')))
      (2 * π * G *
        (Real.exp (-k * z) * (∫ z' in (-Lz / 2)..z, Real.exp (k * z') * ρtilde z') -
          Real.exp (k * z) * (∫ z' in z..(Lz / 2), Real.exp (-k * z') * ρtilde z'))) z := by
    refine ((hl.add hr).const_mul (-(2 * π * G / k))).congr_deriv ?_
    field_simp [hk]
    ring
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
  exact greenConvolution1D_helmholtz_eq_split hk (Ioo_subset_Icc_self hw) hρ_int

/-- Second-order screened 1D Helmholtz ODE `(d²/dz² - k²) Φ̃(z) = 4 π G ρ̃(z)` on
`(-L_z/2, L_z/2)` for `k ≠ 0` (`aa57659-25.tex`, Sect. 2.3, Eqs. (9)–(11)). -/
theorem deriv2_greenConvolution1D_helmholtz {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hρ : ContinuousOn ρtilde (Icc (-Lz / 2) (Lz / 2)))
    (hz : z ∈ Ioo (-Lz / 2) (Lz / 2)) :
    deriv2 (greenConvolution1D G Lz k ρtilde) z -
      k ^ 2 * greenConvolution1D G Lz k ρtilde z = 4 * π * G * ρtilde z := by
  have hab : -Lz / 2 < Lz / 2 := by linarith
  have hρ_int : IntervalIntegrable ρtilde volume (-Lz / 2) (Lz / 2) :=
    hρ.intervalIntegrable_of_Icc hab.le
  have hl := hasDerivAt_exp_integral_left (k := k) hab hρ hz
  have hr := hasDerivAt_exp_integral_right (k := k) hab hρ hz
  have hd2 : HasDerivAt
      (fun w ↦ 2 * π * G *
        (Real.exp (-k * w) * (∫ z' in (-Lz / 2)..w, Real.exp (k * z') * ρtilde z') -
          Real.exp (k * w) * (∫ z' in w..(Lz / 2), Real.exp (-k * z') * ρtilde z')))
      (k ^ 2 * greenConvolution1D G Lz k ρtilde z + 4 * π * G * ρtilde z) z := by
    refine ((hl.sub hr).const_mul (2 * π * G)).congr_deriv ?_
    rw [greenConvolution1D_helmholtz_eq_split hk (Ioo_subset_Icc_self hz) hρ_int]
    field_simp [hk]
    ring
  have heq : deriv (greenConvolution1D G Lz k ρtilde) =ᶠ[nhds z]
      fun w ↦ 2 * π * G *
        (Real.exp (-k * w) * (∫ z' in (-Lz / 2)..w, Real.exp (k * z') * ρtilde z') -
          Real.exp (k * w) * (∫ z' in w..(Lz / 2), Real.exp (-k * z') * ρtilde z')) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact (hasDerivAt_greenConvolution1D_helmholtz hLz hk hρ hw).deriv
  rw [deriv2_apply, heq.deriv_eq, hd2.deriv]
  ring

/-- Homogeneous Helmholtz ODE `(d²/dz² - k²) Φ̃(z) = 0` in the upper vacuum exterior `z > L_z/2`. -/
theorem deriv2_greenConvolution1D_helmholtz_of_gt {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hz : Lz / 2 < z) :
    deriv2 (greenConvolution1D G Lz k ρtilde) z -
      k ^ 2 * greenConvolution1D G Lz k ρtilde z = 0 := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  set C := -(2 * π * G / k) * ∫ z' in (-Lz / 2)..(Lz / 2), Real.exp (k * z') * ρtilde z'
  have hformula : ∀ w : ℝ, Lz / 2 < w →
      greenConvolution1D G Lz k ρtilde w = C * Real.exp (-k * w) := by
    intro w hw
    rw [greenConvolution1D_def]
    have hcongr :
        ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (w - z') * ρtilde z' =
          -(1 / (2 * k)) * Real.exp (-k * w) *
            ∫ z' in (-Lz / 2)..(Lz / 2), Real.exp (k * z') * ρtilde z' := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
      rw [uIcc_of_le hab] at hz'
      rw [helmholtzGreen1D_of_ne_zero hk, abs_of_pos (by linarith [hz'.2]),
        show -k * (w - z') = -k * w + k * z' by ring, Real.exp_add]
      ring
    rw [hcongr]
    dsimp [C]
    field_simp [hk]
    ring
  have hd1 : ∀ w : ℝ, Lz / 2 < w →
      deriv (greenConvolution1D G Lz k ρtilde) w = C * (-k * Real.exp (-k * w)) := by
    intro w hw
    have hd : HasDerivAt (fun u ↦ C * Real.exp (-k * u)) (C * (-k * Real.exp (-k * w))) w :=
      ((((hasDerivAt_id w).const_mul (-k)).exp).const_mul C).congr_deriv
        (by simp only [id_eq]; ring)
    have heq : greenConvolution1D G Lz k ρtilde =ᶠ[nhds w] fun u ↦ C * Real.exp (-k * u) := by
      filter_upwards [Ioi_mem_nhds hw] with u hu
      exact hformula u hu
    exact (hd.congr_of_eventuallyEq heq).deriv
  have hd2 : HasDerivAt (fun u ↦ C * (-k * Real.exp (-k * u)))
      (k ^ 2 * (C * Real.exp (-k * z))) z :=
    (((((hasDerivAt_id z).const_mul (-k)).exp).const_mul (-k)).const_mul C).congr_deriv
      (by simp only [id_eq]; ring)
  have heq2 : deriv (greenConvolution1D G Lz k ρtilde) =ᶠ[nhds z]
      fun u ↦ C * (-k * Real.exp (-k * u)) := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    exact hd1 u hu
  rw [deriv2_apply, heq2.deriv_eq, hd2.deriv, hformula z hz]
  ring

/-- Homogeneous Helmholtz ODE `(d²/dz² - k²) Φ̃(z) = 0` in the lower vacuum exterior
`z < -L_z/2`. -/
theorem deriv2_greenConvolution1D_helmholtz_of_lt {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hz : z < -Lz / 2) :
    deriv2 (greenConvolution1D G Lz k ρtilde) z -
      k ^ 2 * greenConvolution1D G Lz k ρtilde z = 0 := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  set C := -(2 * π * G / k) * ∫ z' in (-Lz / 2)..(Lz / 2), Real.exp (-k * z') * ρtilde z'
  have hformula : ∀ w : ℝ, w < -Lz / 2 →
      greenConvolution1D G Lz k ρtilde w = C * Real.exp (k * w) := by
    intro w hw
    rw [greenConvolution1D_def]
    have hcongr :
        ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (w - z') * ρtilde z' =
          -(1 / (2 * k)) * Real.exp (k * w) *
            ∫ z' in (-Lz / 2)..(Lz / 2), Real.exp (-k * z') * ρtilde z' := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
      rw [uIcc_of_le hab] at hz'
      rw [helmholtzGreen1D_of_ne_zero hk, abs_of_neg (by linarith [hz'.1]), neg_sub,
        show -k * (z' - w) = k * w + -k * z' by ring, Real.exp_add]
      ring
    rw [hcongr]
    dsimp [C]
    field_simp [hk]
    ring
  have hd1 : ∀ w : ℝ, w < -Lz / 2 →
      deriv (greenConvolution1D G Lz k ρtilde) w = C * (k * Real.exp (k * w)) := by
    intro w hw
    have hd : HasDerivAt (fun u ↦ C * Real.exp (k * u)) (C * (k * Real.exp (k * w))) w :=
      ((((hasDerivAt_id w).const_mul k).exp).const_mul C).congr_deriv
        (by simp only [id_eq]; ring)
    have heq : greenConvolution1D G Lz k ρtilde =ᶠ[nhds w] fun u ↦ C * Real.exp (k * u) := by
      filter_upwards [Iio_mem_nhds hw] with u hu
      exact hformula u hu
    exact (hd.congr_of_eventuallyEq heq).deriv
  have hd2 : HasDerivAt (fun u ↦ C * (k * Real.exp (k * u)))
      (k ^ 2 * (C * Real.exp (k * z))) z :=
    (((((hasDerivAt_id z).const_mul k).exp).const_mul k).const_mul C).congr_deriv
      (by simp only [id_eq]; ring)
  have heq2 : deriv (greenConvolution1D G Lz k ρtilde) =ᶠ[nhds z]
      fun u ↦ C * (k * Real.exp (k * u)) := by
    filter_upwards [Iio_mem_nhds hz] with u hu
    exact hd1 u hu
  rw [deriv2_apply, heq2.deriv_eq, hd2.deriv, hformula z hz]
  ring

/-- Homogeneous Helmholtz ODE `(d²/dz² - k²) Φ̃(z) = 0` everywhere outside the vertical box
`|z| > L_z/2` (`aa57659-25.tex`, Sect. 2.3, Eqs. (9)–(11)). -/
theorem deriv2_greenConvolution1D_helmholtz_of_lt_abs {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hz : Lz / 2 < |z|) :
    deriv2 (greenConvolution1D G Lz k ρtilde) z -
      k ^ 2 * greenConvolution1D G Lz k ρtilde z = 0 := by
  rcases lt_abs.mp hz with hgt | hlt
  · exact deriv2_greenConvolution1D_helmholtz_of_gt hLz hk hgt
  · exact deriv2_greenConvolution1D_helmholtz_of_lt hLz hk (by linarith)

/-- Exponential exterior bound for the screened 1D Helmholtz convolution when `k > 0` and
`|z| ≥ L_z/2` (`aa57659-25.tex`, Sect. 2.3, lines 246–250). -/
theorem abs_greenConvolution1D_helmholtz_le {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hk : 0 < k)
    (hρ : IntervalIntegrable ρtilde volume (-Lz / 2) (Lz / 2)) (hz : Lz / 2 ≤ |z|) :
    |greenConvolution1D G Lz k ρtilde z| ≤
      (2 * π * |G| / k) * Real.exp (-k * (|z| - Lz / 2)) *
        ∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'| := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith [hLz]
  have hk_ne : k ≠ 0 := hk.ne'
  rw [greenConvolution1D_def, abs_mul]
  have h4pi : |4 * π * G| = 4 * π * |G| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rw [h4pi]
  have hcont : Continuous (fun z' ↦ helmholtzGreen1D k (z - z')) := by
    simp only [helmholtzGreen1D_of_ne_zero hk_ne]; fun_prop
  have hint : IntervalIntegrable (fun z' ↦ helmholtzGreen1D k (z - z') * ρtilde z')
      volume (-Lz / 2) (Lz / 2) :=
    hρ.continuousOn_mul hcont.continuousOn
  set C := (1 / (2 * k)) * Real.exp (-k * (|z| - Lz / 2))
  have hmono :
      ∫ z' in (-Lz / 2)..(Lz / 2), |helmholtzGreen1D k (z - z') * ρtilde z'| ≤
        ∫ z' in (-Lz / 2)..(Lz / 2), C * |ρtilde z'| := by
    refine intervalIntegral.integral_mono_on hab hint.abs (hρ.abs.const_mul C) fun z' hz' ↦ ?_
    have hz'_abs : |z'| ≤ Lz / 2 := abs_le.mpr ⟨by linarith [hz'.1], hz'.2⟩
    have hsep : |z| - Lz / 2 ≤ |z - z'| := by
      have htri : |z| - |z'| ≤ |z - z'| := abs_sub_abs_le_abs_sub z z'
      linarith
    have hexp : Real.exp (-k * |z - z'|) ≤ Real.exp (-k * (|z| - Lz / 2)) := by
      have hpos : 0 ≤ |z| - Lz / 2 := sub_nonneg.mpr hz
      exact Real.exp_le_exp.mpr (by nlinarith [hpos])
    rw [abs_mul, helmholtzGreen1D_of_ne_zero hk_ne, abs_mul, abs_neg,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    dsimp [C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) (abs_nonneg _)
  have habs_int :
      |∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (z - z') * ρtilde z'| ≤
        C * ∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'| :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (hmono.trans_eq (intervalIntegral.integral_const_mul C _))
  calc
    4 * π * |G| * |∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (z - z') * ρtilde z'|
        ≤ 4 * π * |G| * (C * ∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'|) :=
          mul_le_mul_of_nonneg_left habs_int (by positivity)
    _ = (2 * π * |G| / k) * Real.exp (-k * (|z| - Lz / 2)) *
          ∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'| := by
        dsimp [C]; field_simp [hk_ne]; ring

private lemma tendsto_exp_neg_abs_sub {k c : ℝ} (hk : 0 < k) {l : Filter ℝ}
    (hl : Tendsto (fun z : ℝ ↦ |z|) l atTop) :
    Tendsto (fun z : ℝ ↦ Real.exp (-k * (|z| - c))) l (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hsub : Tendsto (fun z : ℝ ↦ |z| - c) l atTop :=
    tendsto_atTop_add_const_right l (-c) hl
  rw [tendsto_atBot]
  intro b
  filter_upwards [tendsto_atTop.mp hsub (-b / k)] with z hz
  have h2 : -b ≤ k * (|z| - c) := by
    have := (div_le_iff₀ hk).mp hz
    linarith
  linarith

/-- Vacuum decay `Φ̃(z) → 0` as `z → +∞` for `k > 0` (`aa57659-25.tex`, Sect. 2.3, line 249). -/
theorem tendsto_greenConvolution1D_helmholtz_atTop {G Lz k : ℝ} {ρtilde : ℝ → ℝ}
    (hLz : 0 < Lz) (hk : 0 < k)
    (hρ : IntervalIntegrable ρtilde volume (-Lz / 2) (Lz / 2)) :
    Tendsto (greenConvolution1D G Lz k ρtilde) atTop (nhds 0) := by
  set M := (2 * π * |G| / k) * ∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'|
  have hlim : Tendsto (fun z : ℝ ↦ M * Real.exp (-k * (|z| - Lz / 2))) atTop (nhds 0) := by
    simpa [M] using (tendsto_exp_neg_abs_sub (c := Lz / 2) hk tendsto_abs_atTop_atTop).const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (Lz / 2)] with z hz
  rw [Real.norm_eq_abs]
  have hle := abs_greenConvolution1D_helmholtz_le (G := G) hLz hk hρ (hz.trans (le_abs_self z))
  linarith [show (2 * π * |G| / k) * Real.exp (-k * (|z| - Lz / 2)) *
      (∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'|) = M * Real.exp (-k * (|z| - Lz / 2)) by
      dsimp [M]; ring]

/-- Vacuum decay `Φ̃(z) → 0` as `z → -∞` for `k > 0` (`aa57659-25.tex`, Sect. 2.3, line 249). -/
theorem tendsto_greenConvolution1D_helmholtz_atBot {G Lz k : ℝ} {ρtilde : ℝ → ℝ}
    (hLz : 0 < Lz) (hk : 0 < k)
    (hρ : IntervalIntegrable ρtilde volume (-Lz / 2) (Lz / 2)) :
    Tendsto (greenConvolution1D G Lz k ρtilde) atBot (nhds 0) := by
  set M := (2 * π * |G| / k) * ∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'|
  have hlim : Tendsto (fun z : ℝ ↦ M * Real.exp (-k * (|z| - Lz / 2))) atBot (nhds 0) := by
    simpa [M] using (tendsto_exp_neg_abs_sub (c := Lz / 2) hk tendsto_abs_atBot_atTop).const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_le_atBot (-Lz / 2)] with z hz
  rw [Real.norm_eq_abs]
  have habs_z : Lz / 2 ≤ |z| := by rw [le_abs]; right; linarith
  have hle := abs_greenConvolution1D_helmholtz_le (G := G) hLz hk hρ habs_z
  linarith [show (2 * π * |G| / k) * Real.exp (-k * (|z| - Lz / 2)) *
      (∫ z' in (-Lz / 2)..(Lz / 2), |ρtilde z'|) = M * Real.exp (-k * (|z| - Lz / 2)) by
      dsimp [M]; ring]

/-! ### Section 2.3 (Eq. (12)): Rectangular Truncation Invariance (First VGF Trick) -/

/-- Inside the support window `|r| ≤ L` (with `L > 0`), the truncated Green's function
`𝒢^L(r) = rect(r / (2L)) 𝒢_k(r)` coincides with `𝒢_k(r)` (`aa57659-25.tex`, Eq. (12)). -/
theorem truncatedGreen1D_eq_helmholtzGreen1D_of_abs_le {L k r : ℝ}
    (hL : 0 < L) (hr : |r| ≤ L) :
    truncatedGreen1D L k r = helmholtzGreen1D k r := by
  rw [truncatedGreen1D_def, rectWindow_def]
  have h2L : 0 < 2 * L := by linarith
  have hwin : |r / (2 * L)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2L, div_le_div_iff₀ h2L (by norm_num)]
    linarith
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hwin h, one_mul]

/-- Outside the support window `|r| > L` (with `L > 0`), the truncated Green's function
`𝒢^L(r)` vanishes (`aa57659-25.tex`, Eq. (12)). -/
theorem truncatedGreen1D_eq_zero_of_lt_abs {L k r : ℝ}
    (hL : 0 < L) (hr : L < |r|) :
    truncatedGreen1D L k r = 0 := by
  rw [truncatedGreen1D_def, rectWindow_def]
  have h2L : 0 < 2 * L := by linarith
  have hwin : ¬ |r / (2 * L)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2L, div_le_div_iff₀ h2L (by norm_num)]
    linarith
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwin, zero_mul]

/-- First VGF trick: for an enclosure `L = α L_z` with `α > 1` and `z ∈ [-L_z/2, L_z/2]`,
replacing `𝒢_k` by the truncated kernel `𝒢^L` leaves the vertical convolution integral
unchanged (`aa57659-25.tex`, Sect. 2.3, Eq. (12), lines 258–266). -/
theorem truncatedGreenConvolution1D_eq_greenConvolution1D {G Lz α L k : ℝ}
    {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hα : 1 < α) (hL : L = α * Lz) (hz : z ∈ Icc (-Lz / 2) (Lz / 2)) :
    truncatedGreenConvolution1D G Lz L k ρtilde z = greenConvolution1D G Lz k ρtilde z := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  have hL_pos : 0 < L := by rw [hL]; exact mul_pos (by linarith) hLz
  have hLz_le_L : Lz ≤ L := by rw [hL]; nlinarith
  rw [truncatedGreenConvolution1D_def, greenConvolution1D_def]
  congr 1
  refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
  rw [uIcc_of_le hab] at hz'
  have hdiff : |z - z'| ≤ L := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
  rw [truncatedGreen1D_eq_helmholtzGreen1D_of_abs_le hL_pos hdiff]

end Papers.arxiv_2510_10070
