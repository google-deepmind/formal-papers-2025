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
import Papers.arxiv_2510_10070.GreensFunction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Shifted Gaussian Analytic Test (`arXiv:2510.10070v2`)

Formalization of Section 3.1 (Equations (16)–(18) & lines 355–364) of S. Rendon Restrepo and
O. Gressel, *"An efficient spectral Poisson solver for the nirvana-III code: the shearing-box case
with vertical vacuum boundary conditions"* (`arXiv:2510.10070v2`, `A&A` 706, A65, 2026).

## Main declarations

* `hasDerivAt_gaussianPotential1D`, `deriv2_gaussianPotential1D`,
  `deriv2_gaussianPotential1D_eq_poisson`, `gaussianPotential1D_antisymm_boundary_deriv`,
  `gaussianPotential1D_eq_greenConvolution1D`: first and second derivatives, interior 1D Poisson
  equation, boundary force antisymmetry, and exact 1D Green's function convolution equivalence.
* `gaussianGlobalPotential1D`, `gaussianGlobalPotential1D_eq_of_mem`,
  `deriv2_gaussianGlobalPotential1D_eq_poisson`, `deriv2_gaussianGlobalPotential1D_of_lt_abs`,
  `differentiable_gaussianGlobalPotential1D`, `continuous_deriv_gaussianGlobalPotential1D`,
  `gaussianGlobalPotential1D_antisymm_far_field`: global vacuum extension with `C¹` boundary
  matching at `z = ±L_z/2` and far-field force antisymmetry.
-/

public section

namespace Papers.arxiv_2510_10070

open MeasureTheory Set Real Filter

/-! ### Private Calculus and Normalization Helpers -/

private lemma continuous_erf : Continuous TauCeti.Real.erf :=
  continuous_iff_continuousAt.mpr fun x ↦ (TauCeti.Real.hasDerivAt_erf x).continuousAt

private lemma gaussian_normalization_factor :
    √(π / 2) * (2 / √π) * (1 / √2) = 1 := by
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sqrt_div Real.pi_nonneg 2]
  calc (√π / √2) * (2 / √π) * (1 / √2) = (√π / √π) * (2 / (√2 * √2)) := by ring
    _ = 1 := by rw [div_self hpi, hsq2]; norm_num

private lemma hasDerivAt_erf_shift (z0 z : ℝ) :
    HasDerivAt (fun w ↦ TauCeti.Real.erf ((w - z0) / √2))
      (2 / √π * (1 / √2) * Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2)) z := by
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlin : HasDerivAt (fun w ↦ (w - z0) / √2) (1 / √2) z := by
    simpa [id_eq] using ((hasDerivAt_id z).sub_const z0).div_const √2
  refine ((TauCeti.Real.hasDerivAt_erf ((z - z0) / √2)).comp z hlin).congr_deriv ?_
  rw [div_pow, hsq2]; ring

private lemma hasDerivAt_piecewise_Icc {a b : ℝ} (hab : a < b)
    (f f_bot f_in f_top : ℝ → ℝ)
    (h_bot : ∀ w ≤ a, f w = f_bot w) (h_in : ∀ w ∈ Icc a b, f w = f_in w)
    (h_top : ∀ w ≥ b, f w = f_top w) :
    (∀ z ∈ Ioo a b, ∀ d : ℝ, HasDerivAt f_in d z → HasDerivAt f d z) ∧
    (∀ z : ℝ, b < z → ∀ d : ℝ, HasDerivAt f_top d z → HasDerivAt f d z) ∧
    (∀ z : ℝ, z < a → ∀ d : ℝ, HasDerivAt f_bot d z → HasDerivAt f d z) ∧
    (∀ d : ℝ, HasDerivAt f_in d b → HasDerivAt f_top d b → HasDerivAt f d b) ∧
    (∀ d : ℝ, HasDerivAt f_bot d a → HasDerivAt f_in d a → HasDerivAt f d a) := by
  refine ⟨fun z hz d hd ↦ hd.congr_of_eventuallyEq ?_,
    fun z hz d hd ↦ hd.congr_of_eventuallyEq ?_,
    fun z hz d hd ↦ hd.congr_of_eventuallyEq ?_, fun d h1 h2 ↦ ?_, fun d h1 h2 ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw; exact h_in w (Ioo_subset_Icc_self hw)
  · filter_upwards [Ioi_mem_nhds hz] with w hw; exact h_top w hw.le
  · filter_upwards [Iio_mem_nhds hz] with w hw; exact h_bot w hw.le
  · have hu := ((h1.hasDerivWithinAt (s := Iic b)).congr_of_eventuallyEq
      (by filter_upwards [inter_mem_nhdsWithin (Iic b) (Ioi_mem_nhds hab)] with w hw
          exact h_in w ⟨hw.2.le, hw.1⟩) (h_in b (right_mem_Icc.mpr hab.le))).union
      ((h2.hasDerivWithinAt (s := Ici b)).congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with w hw; exact h_top w hw)
        (h_top b le_rfl))
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · have hu := ((h1.hasDerivWithinAt (s := Iic a)).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with w hw; exact h_bot w hw)
      (h_bot a le_rfl)).union
      ((h2.hasDerivWithinAt (s := Ici a)).congr_of_eventuallyEq
        (by filter_upwards [inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds hab)] with w hw
            exact h_in w ⟨hw.1, hw.2.le⟩) (h_in a (left_mem_Icc.mpr hab.le)))
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu


/-! ### Section 3.1 (Eqs. (16)–(18) & lines 355–364): 1D Vertical Shifted Gaussian Test -/

/-- First derivative of the 1D shifted Gaussian gravitational potential (`aa57659-25.tex`,
Sect. 3.1, Eqs. (17)–(18)). -/
theorem hasDerivAt_gaussianPotential1D (G Lz z0 z : ℝ) :
    HasDerivAt (gaussianPotential1D G Lz z0)
      (4 * π * G * (√(π / 2) * TauCeti.Real.erf ((z - z0) / √2) + gaussianSlope1D Lz z0)) z := by
  have hsub : HasDerivAt (fun w ↦ w - z0) 1 z := by
    simpa [id_eq] using (hasDerivAt_id z).sub_const z0
  have hterm1 : HasDerivAt (fun w ↦ √(π / 2) * (w - z0) * TauCeti.Real.erf ((w - z0) / √2))
      (√(π / 2) * TauCeti.Real.erf ((z - z0) / √2) +
        (z - z0) * Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2)) z := by
    refine ((hsub.const_mul √(π / 2)).mul (hasDerivAt_erf_shift z0 z)).congr_deriv ?_
    calc √(π / 2) * 1 * TauCeti.Real.erf ((z - z0) / √2) +
          √(π / 2) * (z - z0) * (2 / √π * (1 / √2) * Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2))
        = √(π / 2) * TauCeti.Real.erf ((z - z0) / √2) +
            (√(π / 2) * (2 / √π) * (1 / √2)) *
              ((z - z0) * Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2)) := by ring
      _ = _ := by rw [gaussian_normalization_factor, one_mul]
  have hterm2 : HasDerivAt (fun w ↦ Real.exp (-(1 / 2 : ℝ) * (w - z0) ^ 2))
      (-(z - z0) * Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2)) z := by
    have hsq : HasDerivAt (fun w ↦ -(1 / 2 : ℝ) * (w - z0) ^ 2) (-(z - z0)) z :=
      ((hsub.pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    exact hsq.exp.congr_deriv (by ring)
  have hterm3 : HasDerivAt (fun w ↦ gaussianSlope1D Lz z0 * w) (gaussianSlope1D Lz z0) z := by
    simpa [id_eq] using (hasDerivAt_id z).const_mul (gaussianSlope1D Lz z0)
  rw [funext (gaussianPotential1D_def G Lz z0)]
  exact (((hterm1.add hterm2).add hterm3).const_mul (4 * π * G)).congr_deriv (by ring)

/-- Second derivative `d²Φ/dz² = 4 π G exp(-(1/2)(z - z₀)²)` of the 1D shifted Gaussian
potential (`aa57659-25.tex`, Sect. 3.1, Eqs. (16)–(17)). -/
theorem deriv2_gaussianPotential1D (G Lz z0 z : ℝ) :
    deriv2 (gaussianPotential1D G Lz z0) z =
      4 * π * G * Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2) := by
  rw [deriv2_apply, show deriv (gaussianPotential1D G Lz z0) = fun w ↦
    4 * π * G * (√(π / 2) * TauCeti.Real.erf ((w - z0) / √2) + gaussianSlope1D Lz z0)
    from funext fun w ↦ (hasDerivAt_gaussianPotential1D G Lz z0 w).deriv]
  refine ((((hasDerivAt_erf_shift z0 z).const_mul √(π / 2)).add_const
    (gaussianSlope1D Lz z0)).const_mul (4 * π * G)).deriv.trans ?_
  calc 4 * π * G * (√(π / 2) * (2 / √π * (1 / √2) * Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2)))
      = 4 * π * G * ((√(π / 2) * (2 / √π) * (1 / √2)) *
          Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2)) := by ring
    _ = _ := by rw [gaussian_normalization_factor, one_mul]

/-- Inside `[-L_z/2, L_z/2]`, the 1D shifted Gaussian potential solves the 1D Poisson equation
`d²Φ/dz² = 4 π G ρ(z)` (`aa57659-25.tex`, Sect. 3.1, Eqs. (16)–(17)). -/
theorem deriv2_gaussianPotential1D_eq_poisson {G Lz z0 z : ℝ}
    (hz : z ∈ Icc (-Lz / 2) (Lz / 2)) :
    deriv2 (gaussianPotential1D G Lz z0) z = 4 * π * G * gaussianDensity1D Lz z0 z := by
  rw [deriv2_gaussianPotential1D, gaussianDensity1D_def, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]

/-- Symmetric boundary gravitational force `dΦ/dz(-L_z/2) = -dΦ/dz(+L_z/2)` enforced by the
slope parameter `a` (`aa57659-25.tex`, Sect. 3.1, line 355 & Eq. (18)). -/
theorem gaussianPotential1D_antisymm_boundary_deriv (G Lz z0 : ℝ) :
    deriv (gaussianPotential1D G Lz z0) (-Lz / 2) =
      -deriv (gaussianPotential1D G Lz z0) (Lz / 2) := by
  rw [(hasDerivAt_gaussianPotential1D G Lz z0 (-Lz / 2)).deriv,
    (hasDerivAt_gaussianPotential1D G Lz z0 (Lz / 2)).deriv, gaussianSlope1D_def]
  ring

private lemma hasDerivAt_gaussian1D_antideriv (z z0 z' : ℝ) :
    HasDerivAt
      (fun w ↦ (z - z0) * √(π / 2) * TauCeti.Real.erf ((w - z0) / √2) +
        Real.exp (-(1 / 2 : ℝ) * (w - z0) ^ 2))
      ((z - z') * Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2)) z' := by
  have hsub : HasDerivAt (fun w ↦ w - z0) 1 z' := by
    simpa [id_eq] using (hasDerivAt_id z').sub_const z0
  have hsq : HasDerivAt (fun w ↦ -(1 / 2 : ℝ) * (w - z0) ^ 2) (-(z' - z0)) z' :=
    ((hsub.pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hexp := hsq.exp
  refine (((hasDerivAt_erf_shift z0 z').const_mul ((z - z0) * √(π / 2))).add hexp).congr_deriv ?_
  calc (z - z0) * √(π / 2) * (2 / √π * (1 / √2) * Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2)) +
        Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2) * -(z' - z0)
      = ((z - z0) * (√(π / 2) * (2 / √π) * (1 / √2)) - (z' - z0)) *
          Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2) := by ring
    _ = _ := by rw [gaussian_normalization_factor]; ring

/-- Exact agreement between the 1D free-space Green's function convolution and the analytic
shifted Gaussian potential up to an explicit `z`-independent integration constant
(`aa57659-25.tex`, Sect. 3.1, Eqs. (17)–(18) & line 364). -/
theorem gaussianPotential1D_eq_greenConvolution1D {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : z ∈ Icc (-Lz / 2) (Lz / 2)) :
    greenConvolution1D G Lz 0 (gaussianDensity1D Lz z0) z =
      gaussianPotential1D G Lz z0 z +
        4 * π * G *
          ((1 / 2 : ℝ) * √(π / 2) * z0 *
            (TauCeti.Real.erf ((-Lz / 2 - z0) / √2) + TauCeti.Real.erf ((Lz / 2 - z0) / √2)) -
            (1 / 2 : ℝ) *
              (Real.exp (-(1 / 2 : ℝ) * (-Lz / 2 - z0) ^ 2) +
                Real.exp (-(1 / 2 : ℝ) * (Lz / 2 - z0) ^ 2))) := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  have hcont_g : Continuous (fun z' ↦ (z - z') * Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2)) := by
    fun_prop
  let F : ℝ → ℝ := fun w ↦
    (z - z0) * √(π / 2) * TauCeti.Real.erf ((w - z0) / √2) +
      Real.exp (-(1 / 2 : ℝ) * (w - z0) ^ 2)
  have hftc_l := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z' _ ↦ hasDerivAt_gaussian1D_antideriv z z0 z') (hcont_g.intervalIntegrable (-Lz / 2) z)
  have hftc_r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z' _ ↦ (hasDerivAt_gaussian1D_antideriv z z0 z').neg)
    (hcont_g.neg.intervalIntegrable z (Lz / 2))
  dsimp only [Pi.neg_apply] at hftc_r
  have hleft :
      ∫ z' in (-Lz / 2)..z, helmholtzGreen1D 0 (z - z') * gaussianDensity1D Lz z0 z' =
        (1 / 2 : ℝ) * (F z - F (-Lz / 2)) := by
    rw [← hftc_l, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.1] at hz'
    rw [helmholtzGreen1D_zero, gaussianDensity1D_def,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hz'.1, hz'.2.trans hz.2⟩).elim,
      abs_of_nonneg (sub_nonneg.mpr hz'.2)]
    ring
  have hright :
      ∫ z' in z..(Lz / 2), helmholtzGreen1D 0 (z - z') * gaussianDensity1D Lz z0 z' =
        (1 / 2 : ℝ) * ((-F (Lz / 2)) - (-F z)) := by
    rw [← hftc_r, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.2] at hz'
    rw [helmholtzGreen1D_zero, gaussianDensity1D_def,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hz.1.trans hz'.1, hz'.2⟩).elim,
      abs_of_nonpos (sub_nonpos.mpr hz'.1)]
    ring
  have hcont_aux :
      Continuous (fun z' ↦ helmholtzGreen1D 0 (z - z') * Real.exp (-(1 / 2 : ℝ) * (z' -
        z0) ^ 2)) := by
    simp only [helmholtzGreen1D_zero]; fun_prop
  have hint_all :
      IntervalIntegrable (fun z' ↦ helmholtzGreen1D 0 (z - z') * gaussianDensity1D Lz z0 z')
        volume (-Lz / 2) (Lz / 2) :=
    (hcont_aux.continuousOn.congr fun z' hz' ↦ by
      rw [gaussianDensity1D_def,
        ite_eq_left_iff.mpr fun h ↦ (h hz').elim]).intervalIntegrable_of_Icc hab
  have hint_l :
      IntervalIntegrable (fun z' ↦ helmholtzGreen1D 0 (z - z') * gaussianDensity1D Lz z0 z')
        volume (-Lz / 2) z :=
    hint_all.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hz)
  have hint_r :
      IntervalIntegrable (fun z' ↦ helmholtzGreen1D 0 (z - z') * gaussianDensity1D Lz z0 z')
        volume z (Lz / 2) :=
    hint_all.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hz (right_mem_Icc.mpr hab))
  rw [greenConvolution1D_def, ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r,
    hleft, hright, gaussianPotential1D_def, gaussianSlope1D_def]
  dsimp only [F]; ring

/-- Global 1D gravitational potential extending `gaussianPotential1D` to all of `ℝ`,
including the upper and lower vacuum regions `|z| > L_z/2`, by subtracting the constant
integration offset from the free-space 1D Green's function convolution
(`aa57659-25.tex`, Sect. 3.1, lines 355–364 & Eqs. (17)–(18)). -/
noncomputable def gaussianGlobalPotential1D (G Lz z0 z : ℝ) : ℝ :=
  greenConvolution1D G Lz 0 (gaussianDensity1D Lz z0) z -
    4 * π * G *
      ((1 / 2 : ℝ) * √(π / 2) * z0 *
        (TauCeti.Real.erf ((-Lz / 2 - z0) / √2) + TauCeti.Real.erf ((Lz / 2 - z0) / √2)) -
        (1 / 2 : ℝ) *
          (Real.exp (-(1 / 2 : ℝ) * (-Lz / 2 - z0) ^ 2) +
            Real.exp (-(1 / 2 : ℝ) * (Lz / 2 - z0) ^ 2)))

/-- Unfolding lemma for `gaussianGlobalPotential1D`. -/
theorem gaussianGlobalPotential1D_def (G Lz z0 z : ℝ) :
    gaussianGlobalPotential1D G Lz z0 z =
      greenConvolution1D G Lz 0 (gaussianDensity1D Lz z0) z -
        4 * π * G *
          ((1 / 2 : ℝ) * √(π / 2) * z0 *
            (TauCeti.Real.erf ((-Lz / 2 - z0) / √2) + TauCeti.Real.erf ((Lz / 2 - z0) / √2)) -
            (1 / 2 : ℝ) *
              (Real.exp (-(1 / 2 : ℝ) * (-Lz / 2 - z0) ^ 2) +
                Real.exp (-(1 / 2 : ℝ) * (Lz / 2 - z0) ^ 2))) := by
  unfold gaussianGlobalPotential1D; rfl

private lemma gaussianDensity1D_intervalIntegrable (Lz z0 : ℝ) :
    IntervalIntegrable (gaussianDensity1D Lz z0) volume (-Lz / 2) (Lz / 2) := by
  by_cases hab : -Lz / 2 ≤ Lz / 2
  · have haux : Continuous (fun z : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2)) := by fun_prop
    exact (haux.continuousOn.congr fun z hz ↦ by
      rw [gaussianDensity1D_def,
        ite_eq_left_iff.mpr fun h ↦ (h hz).elim]).intervalIntegrable_of_Icc hab
  · have hzero : gaussianDensity1D Lz z0 = fun _ ↦ (0 : ℝ) := funext fun z ↦ by
      rw [gaussianDensity1D_def, ite_eq_right_iff.mpr fun h ↦ (hab (h.1.trans h.2)).elim]
    rw [hzero]
    exact intervalIntegrable_const

private lemma integral_gaussianDensity1D {G Lz z0 : ℝ} (hLz : 0 < Lz) :
    2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), gaussianDensity1D Lz z0 z' =
      4 * π * G *
        (√(π / 2) * TauCeti.Real.erf ((Lz / 2 - z0) / √2) + gaussianSlope1D Lz z0) := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  have hcont : Continuous (fun z' : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2)) := by fun_prop
  have hderiv : ∀ z' : ℝ,
      HasDerivAt (fun w ↦ √(π / 2) * TauCeti.Real.erf ((w - z0) / √2))
        (Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2)) z' := fun z' ↦ by
    refine ((hasDerivAt_erf_shift z0 z').const_mul √(π / 2)).congr_deriv ?_
    calc √(π / 2) * (2 / √π * (1 / √2) * Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2))
        = (√(π / 2) * (2 / √π) * (1 / √2)) * Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2) := by ring
      _ = _ := by rw [gaussian_normalization_factor, one_mul]
  have hcongr :
      ∫ z' in (-Lz / 2)..(Lz / 2), gaussianDensity1D Lz z0 z' =
        ∫ z' in (-Lz / 2)..(Lz / 2), Real.exp (-(1 / 2 : ℝ) * (z' - z0) ^ 2) := by
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hab] at hz'
    rw [gaussianDensity1D_def, ite_eq_left_iff.mpr fun h ↦ (h hz').elim]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z' _ ↦ hderiv z') (hcont.intervalIntegrable (-Lz / 2) (Lz / 2)), gaussianSlope1D_def]
  ring

/-- Inside `[-L_z/2, L_z/2]`, `gaussianGlobalPotential1D` coincides identically with
`gaussianPotential1D` (`aa57659-25.tex`, Sect. 3.1, Eqs. (17)–(18)). -/
theorem gaussianGlobalPotential1D_eq_of_mem {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : z ∈ Icc (-Lz / 2) (Lz / 2)) :
    gaussianGlobalPotential1D G Lz z0 z = gaussianPotential1D G Lz z0 z := by
  rw [gaussianGlobalPotential1D_def, gaussianPotential1D_eq_greenConvolution1D hLz hz]; ring

private lemma gaussianGlobalPotential1D_eq_linear_ext {G Lz z0 zb s z : ℝ}
    (hLz : 0 < Lz) (hzb : zb ∈ Icc (-Lz / 2) (Lz / 2))
    (habs : ∀ z' ∈ Icc (-Lz / 2) (Lz / 2), |z - z'| = s * (z - z'))
    (habs_b : ∀ z' ∈ Icc (-Lz / 2) (Lz / 2), |zb - z'| = s * (zb - z')) :
    gaussianGlobalPotential1D G Lz z0 z =
      gaussianPotential1D G Lz z0 zb +
        s * deriv (gaussianPotential1D G Lz z0) (Lz / 2) * (z - zb) := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  have hρ := gaussianDensity1D_intervalIntegrable Lz z0
  have hcont1 : Continuous (fun z' ↦ helmholtzGreen1D 0 (zb - z')) := by
    simp only [helmholtzGreen1D_zero]; fun_prop
  have hcongr :
      ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D 0 (z - z') * gaussianDensity1D Lz z0 z' =
        ∫ z' in (-Lz / 2)..(Lz / 2),
          (helmholtzGreen1D 0 (zb - z') * gaussianDensity1D Lz z0 z' +
            ((1 / 2 : ℝ) * s * (z - zb)) * gaussianDensity1D Lz z0 z') := by
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hab] at hz'
    rw [helmholtzGreen1D_zero, helmholtzGreen1D_zero, habs z' hz', habs_b z' hz']
    ring
  have hsplit :
      greenConvolution1D G Lz 0 (gaussianDensity1D Lz z0) z =
        greenConvolution1D G Lz 0 (gaussianDensity1D Lz z0) zb +
          s * (2 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), gaussianDensity1D Lz z0 z') *
            (z - zb) := by
    rw [greenConvolution1D_def, greenConvolution1D_def, hcongr,
      intervalIntegral.integral_add (hρ.continuousOn_mul hcont1.continuousOn) (hρ.const_mul _),
      intervalIntegral.integral_const_mul]
    ring
  rw [gaussianGlobalPotential1D_def, hsplit, gaussianPotential1D_eq_greenConvolution1D hLz hzb,
    integral_gaussianDensity1D hLz, (hasDerivAt_gaussianPotential1D G Lz z0 (Lz / 2)).deriv]
  ring

/-- Above the slab (`z ≥ L_z/2`), `gaussianGlobalPotential1D` reduces to the linear vacuum
continuation matching `gaussianPotential1D` and its derivative at `z = L_z/2`
(`aa57659-25.tex`, Sect. 3.1, lines 355–359). -/
theorem gaussianGlobalPotential1D_eq_of_ge {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 ≤ z) :
    gaussianGlobalPotential1D G Lz z0 z =
      gaussianPotential1D G Lz z0 (Lz / 2) +
        deriv (gaussianPotential1D G Lz z0) (Lz / 2) * (z - Lz / 2) := by
  simpa using gaussianGlobalPotential1D_eq_linear_ext (G := G) (z0 := z0) (s := 1) hLz
    ⟨by linarith, le_rfl⟩
    (fun z' hz' ↦ by rw [one_mul, abs_of_nonneg (by linarith [hz'.2, hz])])
    (fun z' hz' ↦ by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hz'.2)])

/-- Below the slab (`z ≤ -L_z/2`), `gaussianGlobalPotential1D` reduces to the linear vacuum
continuation matching `gaussianPotential1D` and its derivative at `z = -L_z/2`
(`aa57659-25.tex`, Sect. 3.1, lines 355–359). -/
theorem gaussianGlobalPotential1D_eq_of_le {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : z ≤ -Lz / 2) :
    gaussianGlobalPotential1D G Lz z0 z =
      gaussianPotential1D G Lz z0 (-Lz / 2) +
        deriv (gaussianPotential1D G Lz z0) (-Lz / 2) * (z - (-Lz / 2)) := by
  rw [gaussianPotential1D_antisymm_boundary_deriv]
  simpa using gaussianGlobalPotential1D_eq_linear_ext (G := G) (z0 := z0) (s := -1) hLz
    ⟨le_rfl, by linarith⟩
    (fun z' hz' ↦ by rw [abs_of_nonpos (by linarith [hz'.1, hz])]; ring)
    (fun z' hz' ↦ by rw [abs_of_nonpos (sub_nonpos.mpr hz'.1)]; ring)

/-- Interior 1D Poisson equation `d²Φ_global/dz² = 4 π G ρ(z)` for `z ∈ (-L_z/2, L_z/2)`
(`aa57659-25.tex`, Sect. 3.1, Eqs. (16)–(17)). -/
theorem deriv2_gaussianGlobalPotential1D_eq_poisson {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : z ∈ Ioo (-Lz / 2) (Lz / 2)) :
    deriv2 (gaussianGlobalPotential1D G Lz z0) z = 4 * π * G * gaussianDensity1D Lz z0 z := by
  have heq : gaussianGlobalPotential1D G Lz z0 =ᶠ[nhds z] gaussianPotential1D G Lz z0 := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact gaussianGlobalPotential1D_eq_of_mem hLz (Ioo_subset_Icc_self hw)
  rw [deriv2_apply, heq.deriv.deriv_eq, ← deriv2_apply,
    deriv2_gaussianPotential1D_eq_poisson (Ioo_subset_Icc_self hz)]

private lemma deriv_gaussianGlobalPotential1D_eq (G Lz z0 : ℝ) :
    deriv (gaussianGlobalPotential1D G Lz z0) =
      deriv (greenConvolution1D G Lz 0 (gaussianDensity1D Lz z0)) := by
  ext w
  rw [show gaussianGlobalPotential1D G Lz z0 = fun u ↦
    greenConvolution1D G Lz 0 (gaussianDensity1D Lz z0) u - _ from
      funext (gaussianGlobalPotential1D_def G Lz z0), deriv_sub_const]

/-- Upper vacuum Laplace equation `d²Φ_global/dz² = 0` for `z > L_z/2`
(`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem deriv2_gaussianGlobalPotential1D_of_gt {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 < z) :
    deriv2 (gaussianGlobalPotential1D G Lz z0) z = 0 := by
  rw [deriv2_apply, deriv_gaussianGlobalPotential1D_eq, ← deriv2_apply]
  exact deriv2_greenConvolution1D_zero_of_gt hLz (gaussianDensity1D_intervalIntegrable Lz z0) hz

/-- Lower vacuum Laplace equation `d²Φ_global/dz² = 0` for `z < -L_z/2`
(`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem deriv2_gaussianGlobalPotential1D_of_lt {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : z < -Lz / 2) :
    deriv2 (gaussianGlobalPotential1D G Lz z0) z = 0 := by
  rw [deriv2_apply, deriv_gaussianGlobalPotential1D_eq, ← deriv2_apply]
  exact deriv2_greenConvolution1D_zero_of_lt hLz (gaussianDensity1D_intervalIntegrable Lz z0) hz

/-- Exterior vacuum Laplace equation `d²Φ_global/dz² = 0` everywhere outside `[-L_z/2, L_z/2]`
(`|z| > L_z/2`) (`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem deriv2_gaussianGlobalPotential1D_of_lt_abs {G Lz z0 z : ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 < |z|) :
    deriv2 (gaussianGlobalPotential1D G Lz z0) z = 0 := by
  rcases lt_abs.mp hz with hgt | hlt
  · exact deriv2_gaussianGlobalPotential1D_of_gt hLz hgt
  · exact deriv2_gaussianGlobalPotential1D_of_lt hLz (by linarith)

/-- Global first derivative of `gaussianGlobalPotential1D` across interior, boundary, and vacuum
regions, proving `C¹` matching at `z = ±L_z/2` (`aa57659-25.tex`, Sect. 3.1, lines 355–359). -/
theorem hasDerivAt_gaussianGlobalPotential1D {G Lz z0 : ℝ} (hLz : 0 < Lz) (z : ℝ) :
    HasDerivAt (gaussianGlobalPotential1D G Lz z0)
      (4 * π * G *
        (√(π / 2) * TauCeti.Real.erf ((max (-Lz / 2) (min (Lz / 2) z) - z0) / √2) +
          gaussianSlope1D Lz z0)) z := by
  have hab : -Lz / 2 < Lz / 2 := by linarith
  set d_top := deriv (gaussianPotential1D G Lz z0) (Lz / 2)
  set d_bot := deriv (gaussianPotential1D G Lz z0) (-Lz / 2)
  have hd_top : ∀ w : ℝ, HasDerivAt
      (fun u ↦ gaussianPotential1D G Lz z0 (Lz / 2) + d_top * (u - Lz / 2)) d_top w := fun w ↦
    ((((hasDerivAt_id w).sub_const (Lz / 2)).const_mul d_top).const_add _).congr_deriv (by ring)
  have hd_bot : ∀ w : ℝ, HasDerivAt
      (fun u ↦ gaussianPotential1D G Lz z0 (-Lz / 2) + d_bot * (u - (-Lz / 2))) d_bot w := fun w ↦
    ((((hasDerivAt_id w).sub_const (-Lz / 2)).const_mul d_bot).const_add _).congr_deriv (by ring)
  have hp := hasDerivAt_piecewise_Icc hab (gaussianGlobalPotential1D G Lz z0) _
    (gaussianPotential1D G Lz z0) _ (fun w hw ↦ gaussianGlobalPotential1D_eq_of_le hLz hw)
    (fun w hw ↦ gaussianGlobalPotential1D_eq_of_mem hLz hw)
    (fun w hw ↦ gaussianGlobalPotential1D_eq_of_ge hLz hw)
  rcases lt_trichotomy z (-Lz / 2) with hlt | rfl | hgt
  · rw [min_eq_right (by linarith), max_eq_left hlt.le,
      ← (hasDerivAt_gaussianPotential1D G Lz z0 (-Lz / 2)).deriv]
    exact hp.2.2.1 z hlt d_bot (hd_bot z)
  · rw [min_eq_right hab.le, max_eq_left le_rfl,
      ← (hasDerivAt_gaussianPotential1D G Lz z0 (-Lz / 2)).deriv]
    exact hp.2.2.2.2 d_bot (hd_bot (-Lz / 2))
      (hasDerivAt_gaussianPotential1D G Lz z0 (-Lz / 2)).differentiableAt.hasDerivAt
  · rcases lt_trichotomy z (Lz / 2) with hlt2 | rfl | hgt2
    · rw [min_eq_right hlt2.le, max_eq_right hgt.le]
      exact hp.1 z ⟨hgt, hlt2⟩ _ (hasDerivAt_gaussianPotential1D G Lz z0 z)
    · rw [min_eq_left le_rfl, max_eq_right hab.le,
        ← (hasDerivAt_gaussianPotential1D G Lz z0 (Lz / 2)).deriv]
      exact hp.2.2.2.1 d_top
        (hasDerivAt_gaussianPotential1D G Lz z0 (Lz / 2)).differentiableAt.hasDerivAt
        (hd_top (Lz / 2))
    · rw [min_eq_left hgt2.le, max_eq_right hab.le,
        ← (hasDerivAt_gaussianPotential1D G Lz z0 (Lz / 2)).deriv]
      exact hp.2.1 z hgt2 d_top (hd_top z)

/-- `C¹` boundary derivative matching at `z = L_z/2`: the global 1D potential is differentiable
across the top boundary with derivative equal to `dΦ_int/dz(L_z/2)`
(`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem hasDerivAt_gaussianGlobalPotential1D_top {G Lz z0 : ℝ} (hLz : 0 < Lz) :
    HasDerivAt (gaussianGlobalPotential1D G Lz z0)
      (deriv (gaussianPotential1D G Lz z0) (Lz / 2)) (Lz / 2) := by
  have hd := hasDerivAt_gaussianGlobalPotential1D (G := G) (z0 := z0) hLz (Lz / 2)
  rwa [min_eq_left le_rfl, max_eq_right (by linarith),
    ← (hasDerivAt_gaussianPotential1D G Lz z0 (Lz / 2)).deriv] at hd

/-- `C¹` boundary derivative matching at `z = -L_z/2`: the global 1D potential is differentiable
across the bottom boundary with derivative equal to `dΦ_int/dz(-L_z/2)`
(`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem hasDerivAt_gaussianGlobalPotential1D_bot {G Lz z0 : ℝ} (hLz : 0 < Lz) :
    HasDerivAt (gaussianGlobalPotential1D G Lz z0)
      (deriv (gaussianPotential1D G Lz z0) (-Lz / 2)) (-Lz / 2) := by
  have hd := hasDerivAt_gaussianGlobalPotential1D (G := G) (z0 := z0) hLz (-Lz / 2)
  rwa [min_eq_right (by linarith), max_eq_left le_rfl,
    ← (hasDerivAt_gaussianPotential1D G Lz z0 (-Lz / 2)).deriv] at hd

/-- Global differentiability of `gaussianGlobalPotential1D` on all of `ℝ`
(`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem differentiable_gaussianGlobalPotential1D {G Lz z0 : ℝ} (hLz : 0 < Lz) :
    Differentiable ℝ (gaussianGlobalPotential1D G Lz z0) :=
  fun z ↦ (hasDerivAt_gaussianGlobalPotential1D hLz z).differentiableAt

/-- Global continuity of `gaussianGlobalPotential1D` on all of `ℝ`
(`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem continuous_gaussianGlobalPotential1D {G Lz z0 : ℝ} (hLz : 0 < Lz) :
    Continuous (gaussianGlobalPotential1D G Lz z0) :=
  (differentiable_gaussianGlobalPotential1D hLz).continuous

/-- Global `C¹` regularity: the derivative `dΦ_global/dz` of `gaussianGlobalPotential1D` is
continuous on all of `ℝ` (`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem continuous_deriv_gaussianGlobalPotential1D {G Lz z0 : ℝ} (hLz : 0 < Lz) :
    Continuous (deriv (gaussianGlobalPotential1D G Lz z0)) := by
  rw [show deriv (gaussianGlobalPotential1D G Lz z0) = fun z ↦ 4 * π * G *
    (√(π / 2) * TauCeti.Real.erf ((max (-Lz / 2) (min (Lz / 2) z) - z0) / √2) +
      gaussianSlope1D Lz z0) from funext fun z ↦ (hasDerivAt_gaussianGlobalPotential1D hLz z).deriv]
  have harg : Continuous (fun z : ℝ ↦ (max (-Lz / 2) (min (Lz / 2) z) - z0) / √2) :=
    ((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const).div_const √2
  exact ((continuous_erf.comp harg).const_mul √(π / 2) |>.add continuous_const).const_mul
    (4 * π * G)

/-- Far-field force antisymmetry `dΦ_global/dz(z₁) = -dΦ_global/dz(z₂)` for all `z₁ < -L_z/2`
and `z₂ > L_z/2` (`aa57659-25.tex`, Sect. 3.1, line 355). -/
theorem gaussianGlobalPotential1D_antisymm_far_field {G Lz z0 z₁ z₂ : ℝ}
    (hLz : 0 < Lz) (hz₁ : z₁ < -Lz / 2) (hz₂ : Lz / 2 < z₂) :
    deriv (gaussianGlobalPotential1D G Lz z0) z₁ =
      -deriv (gaussianGlobalPotential1D G Lz z0) z₂ := by
  rw [deriv_gaussianGlobalPotential1D_eq]
  exact greenConvolution1D_zero_antisymm_far_field hLz
    (gaussianDensity1D_intervalIntegrable Lz z0) hz₁ hz₂


end Papers.arxiv_2510_10070
