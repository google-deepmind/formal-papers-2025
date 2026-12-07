module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.ExteriorDivergence
public import Papers.arxiv_2508_12492.SelfSimilarReduction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Shadow Wave Weak Mass Asymptotics and Spacetime Splitting Helpers

Formalizes global Taylor remainder bounds on compactly supported test functions, core/exterior
spacetime integral splitting across `‖x‖ = ε t`, `IsLocallyUniformlyBigO` combinators, and the
master weak mass residual asymptotic expansion from Section 2 of Nedeljkov and Ružičić
(`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines 238–346):

1. **Test-function Taylor bounds, asymptotic combinators, and cone splitting**:
   - `exists_testFunction_taylor_bounds`, `isBigO_nhdsGT_id_of_Ioo`,
     `IsLocallyUniformlyBigO.mono_rpow`, `IsLocallyUniformlyBigO.mul_rpow`,
     `isLocallyUniformlyBigO_mul_of_sq`, `integral_Ioi_split_core_exterior`.
2. **Master weak mass asymptotic expansion**:
   - `weakMassResidual_asymptotic`: proves that for any radial mass-conserving outer profile
     `(ρ1, u1)` with `ρ1(ε t, t) = O(ε⁻²)` and `ρ1(ε t, t) u1(ε t, t) = O(ε⁻²)`, and any power-law
     core `ρ_ε(t) = α(t) ε⁻³`, `u_ε(t) = β(t) ε^ν` (`ν ≥ 1`), the weak mass residual `I(ε, φ)`
     expands to `O(ε)` as
     `4 π ∫_a^b t² ((t / 3) α'(t) + α(t) + ε² ρ1(ε t, t) u1(ε t, t)) φ(0, t) dt`
     (with no `-α(t) β(t)` contribution even when `ν = 1`, because the core radial velocity
     `u_ε(t) ω(x)` has weak divergence cancelling its spherical boundary flux).
   Momentum asymptotics and repaired shadow wave collapse theorems are proved in
   `Papers.arxiv_2508_12492.ShadowWaveMomentum`, and concrete PDE benchmarks together with
   genuine-carrier counterexamples are proved in `Papers.arxiv_2508_12492.ShadowWaveBenchmarks`.

## Main declarations

- `Papers.arxiv_2508_12492.exists_testFunction_taylor_bounds`
- `Papers.arxiv_2508_12492.isBigO_nhdsGT_id_of_Ioo`
- `Papers.arxiv_2508_12492.IsLocallyUniformlyBigO.mono_rpow`
- `Papers.arxiv_2508_12492.IsLocallyUniformlyBigO.mul_rpow`
- `Papers.arxiv_2508_12492.isLocallyUniformlyBigO_mul_of_sq`
- `Papers.arxiv_2508_12492.integral_Ioi_split_core_exterior`
- `Papers.arxiv_2508_12492.weakMassResidual_asymptotic`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 2:
- Weak asymptotic expansion of the mass residual `I`: `weakMassResidual_asymptotic`.

## Formalization Notes

In `arXiv:2508.12492v1` Section 2 (`\label{thm:sdw}` and `\label{thm:sdw0}`, lines 330–332,
489–492, and 542–545), for `ν = 1` the core convective term is integrated by parts as if
`u_ε(t) ω(x)` had zero spatial divergence, omitting `div(ω) = 2 / ‖x‖` whose core ball integral
cancels the boundary flux `-4 π t² α(t) β(t)`. As proved in `weakMassResidual_asymptotic` (and
refuted for the unedited equation by `disproof_thm_sdw_and_sdw0_mass` in `ShadowWaveBenchmarks`),
there is no `-α(t) β(t)` term for any `ν ≥ 1`.
-/

namespace Papers.arxiv_2508_12492

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Asymptotics
open scoped Real ENNReal Distributions

/-! ### 1. Global Taylor Bounds for Test Functions and Asymptotic Combinators -/

section Helpers

/-- Uniform `C⁰`, `C¹`, spatial Lipschitz, spatial gradient-Lipschitz, and quadratic spatial Taylor
bounds for any compactly supported smooth test function `φ ∈ 𝓓(spacetimeDomain, ℝ)`. -/
theorem exists_testFunction_taylor_bounds (φ : 𝓓(spacetimeDomain, ℝ)) :
    ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∃ M₂ ≥ 0,
      (∀ p, |φ p| ≤ M₀) ∧
      (∀ p, ‖fderiv ℝ φ p‖ ≤ M₁) ∧
      (∀ x t, |φ (x, t) - φ (0, t)| ≤ M₁ * ‖x‖) ∧
      (∀ x t, ‖fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)‖ ≤ M₂ * ‖x‖) ∧
      (∀ x t, |φ (x, t) - φ (0, t) - fderiv ℝ φ (0, t) (x, 0)| ≤ M₂ * ‖x‖ ^ 2) := by
  have hd1_cd : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (φ.contDiff.of_le (by simp : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right
      (m := (1 : ℕ∞)) (by norm_num)
  have hd2_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) := hd1_cd.continuous_fderiv one_ne_zero
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn φ.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hd1_cd.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hd2_cont.continuousOn
  let M₀ := max C₀ 0
  let M₁ := max C₁ 0
  let M₂ := max C₂ 0
  have hM₀ : ∀ p, |φ p| ≤ M₀ := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact (Real.norm_eq_abs _ ▸ hC₀ p hp).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact le_max_right _ _
  have hM₁ : ∀ p, ‖fderiv ℝ φ p‖ ≤ M₁ := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact (hC₁ p hp).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hp, norm_zero]; exact le_max_right _ _
  have hM₂ : ∀ p, ‖fderiv ℝ (fderiv ℝ φ) p‖ ≤ M₂ := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact (hC₂ p hp).trans (le_max_left _ _)
    · have hp' : p ∉ tsupport (fderiv ℝ φ) := fun h ↦ hp (tsupport_fderiv_subset ℝ h)
      rw [fderiv_of_notMem_tsupport ℝ hp', norm_zero]; exact le_max_right _ _
  have hdiff0 : Differentiable ℝ φ := φ.contDiff.differentiable (by simp)
  have hdiff1 : Differentiable ℝ (fderiv ℝ φ) := hd1_cd.differentiable (by simp)
  have hnorm_sub : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      ‖(x, t) - ((0 : EuclideanSpace ℝ (Fin 3)), t)‖ = ‖x‖ := fun x t ↦ by
    have hsub : (x, t) - ((0 : EuclideanSpace ℝ (Fin 3)), t) = (x, 0) := by ext <;> simp
    rw [hsub, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg x)]
  have hlip0 : ∀ x t, |φ (x, t) - φ (0, t)| ≤ M₁ * ‖x‖ := fun x t ↦ by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun p _ ↦ hdiff0 p)
      (fun p _ ↦ hM₁ p) convex_univ (mem_univ (0, t)) (mem_univ (x, t))
    rwa [Real.norm_eq_abs, hnorm_sub] at h
  have hlip1 : ∀ p q : EuclideanSpace ℝ (Fin 3) × ℝ,
      ‖fderiv ℝ φ q - fderiv ℝ φ p‖ ≤ M₂ * ‖q - p‖ := fun p q ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff1 z)
      (fun z _ ↦ hM₂ z) convex_univ (mem_univ p) (mem_univ q)
  have htaylor2 : ∀ x t, |φ (x, t) - φ (0, t) - fderiv ℝ φ (0, t) (x, 0)| ≤ M₂ * ‖x‖ ^ 2 :=
    fun x t ↦ by
      let s := segment ℝ ((0 : EuclideanSpace ℝ (Fin 3)), t) (x, t)
      have hseg : ∀ z ∈ s, ‖fderiv ℝ φ z - fderiv ℝ φ (0, t)‖ ≤ M₂ * ‖x‖ := fun z hz ↦ by
        rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
        have hzsub : u • ((0 : EuclideanSpace ℝ (Fin 3)), t) + v • (x, t) - (0, t) =
            v • (x, 0) := by
          have hu' : u = 1 - v := by linarith
          subst hu'
          ext <;> simp [sub_smul]
        calc ‖fderiv ℝ φ (u • (0, t) + v • (x, t)) - fderiv ℝ φ (0, t)‖
            ≤ M₂ * ‖u • ((0 : EuclideanSpace ℝ (Fin 3)), t) + v • (x, t) - (0, t)‖ :=
              hlip1 (0, t) _
          _ = M₂ * (v * ‖x‖) := by
              rw [hzsub, norm_smul, Real.norm_of_nonneg hv, Prod.norm_mk, norm_zero,
                max_eq_left (norm_nonneg x)]
          _ ≤ M₂ * (1 * ‖x‖) := by
              have hv1 : v ≤ 1 := by linarith
              have hM₂0 : 0 ≤ M₂ := le_max_right _ _
              gcongr
          _ = M₂ * ‖x‖ := by ring
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ ↦ hdiff0 z) hseg
        (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      have hsub : (x, t) - ((0 : EuclideanSpace ℝ (Fin 3)), t) = (x, 0) := by ext <;> simp
      rw [hsub, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg x), Real.norm_eq_abs] at h
      linarith [show M₂ * ‖x‖ * ‖x‖ = M₂ * ‖x‖ ^ 2 by ring]
  exact ⟨M₀, le_max_right _ _, M₁, le_max_right _ _, M₂, le_max_right _ _,
    hM₀, hM₁, hlip0, fun x t ↦ by simpa [hnorm_sub] using hlip1 (0, t) (x, t), htaylor2⟩

/-- Criterion for `f =O[𝓝[>] 0] id` from a linear bound `|f(ε)| ≤ C ε` on `(0, ε₀)`. -/
theorem isBigO_nhdsGT_id_of_Ioo {f : ℝ → ℝ} {C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbd : ∀ eps ∈ Set.Ioo 0 ε₀, |f eps| ≤ C * eps) :
    f =O[𝓝[>] (0 : ℝ)] id := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with eps heps
  simpa [Real.norm_eq_abs, abs_of_pos heps.1] using hbd eps heps

private lemma abs_mul_le_abs_add_abs_mul_sq (r u : ℝ) :
    |r * u| ≤ |r| + |r * u ^ 2| := by
  rcases le_or_gt |u| 1 with hu | hu
  · calc |r * u| = |r| * |u| := abs_mul r u
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg r)
      _ ≤ |r| + |r * u ^ 2| := by linarith [abs_nonneg (r * u ^ 2)]
  · calc |r * u| = |r| * |u| := abs_mul r u
      _ ≤ |r| * (|u| * |u|) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg u) hu.le) (abs_nonneg r)
      _ = |r| * u ^ 2 := by rw [← sq, sq_abs]
      _ = |r * u ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      _ ≤ |r| + |r * u ^ 2| := by linarith [abs_nonneg r]

/-- Monotonicity of `IsLocallyUniformlyBigO` in the `ε`-power weight as `ε → 0⁺`: if `q ≤ p`,
then `O(ε^p)` implies `O(ε^q)`. -/
theorem IsLocallyUniformlyBigO.mono_rpow {g : ℝ → ℝ → ℝ} {p q : ℝ} (hq : q ≤ p)
    (hg : IsLocallyUniformlyBigO g (fun eps ↦ eps ^ p)) :
    IsLocallyUniformlyBigO g (fun eps ↦ eps ^ q) := by
  intro a b ha hab
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hg a b ha hab
  refine ⟨C, hC, min ε₀ 1, lt_min hε₀ zero_lt_one, fun eps heps t ht ↦ ?_⟩
  have heps_pos : 0 < eps := heps.1
  have heps_le1 : eps ≤ 1 := (lt_of_lt_of_le heps.2 (min_le_right _ _)).le
  have h1 := hbd eps ⟨heps_pos, lt_of_lt_of_le heps.2 (min_le_left _ _)⟩ t ht
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos p)] at h1
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos q)]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge heps_pos heps_le1 hq) hC.le)

/-- Product rule for `IsLocallyUniformlyBigO` with `ε`-power weights as `ε → 0⁺`. -/
theorem IsLocallyUniformlyBigO.mul_rpow {g₁ g₂ : ℝ → ℝ → ℝ} {p₁ p₂ : ℝ}
    (hg₁ : IsLocallyUniformlyBigO g₁ (fun eps ↦ eps ^ p₁))
    (hg₂ : IsLocallyUniformlyBigO g₂ (fun eps ↦ eps ^ p₂)) :
    IsLocallyUniformlyBigO (fun eps t ↦ g₁ eps t * g₂ eps t) (fun eps ↦ eps ^ (p₁ + p₂)) := by
  intro a b ha hab
  obtain ⟨C₁, hC₁, ε₁, hε₁, hbd₁⟩ := hg₁ a b ha hab
  obtain ⟨C₂, hC₂, ε₂, hε₂, hbd₂⟩ := hg₂ a b ha hab
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun eps heps t ht ↦ ?_⟩
  have heps_pos : 0 < eps := heps.1
  have h1 := hbd₁ eps ⟨heps_pos, lt_of_lt_of_le heps.2 (min_le_left _ _)⟩ t ht
  have h2 := hbd₂ eps ⟨heps_pos, lt_of_lt_of_le heps.2 (min_le_right _ _)⟩ t ht
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos p₁)] at h1
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos p₂)] at h2
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps_pos (p₁ + p₂)), Real.rpow_add heps_pos]
  calc |g₁ eps t| * |g₂ eps t|
      ≤ (C₁ * eps ^ p₁) * (C₂ * eps ^ p₂) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁.le (Real.rpow_pos_of_pos heps_pos p₁).le)
    _ = C₁ * C₂ * (eps ^ p₁ * eps ^ p₂) := by ring

/-- Pointwise interpolation `|ρ₁ u₁| ≤ |ρ₁| + |ρ₁ u₁²|` transfers any `IsLocallyUniformlyBigO`
bound from `ρ₁` and `ρ₁ u₁²` to `ρ₁ u₁`. -/
theorem isLocallyUniformlyBigO_mul_of_sq {ρ1 u1 : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hρ : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) w)
    (hρu2 : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2) w) :
    IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t) w := by
  intro a b ha hab
  obtain ⟨C₁, hC₁, ε₁, hε₁, hbd₁⟩ := hρ a b ha hab
  obtain ⟨C₂, hC₂, ε₂, hε₂, hbd₂⟩ := hρu2 a b ha hab
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun eps heps t ht ↦ ?_⟩
  have h1 := hbd₁ eps ⟨heps.1, lt_of_lt_of_le heps.2 (min_le_left _ _)⟩ t ht
  have h2 := hbd₂ eps ⟨heps.1, lt_of_lt_of_le heps.2 (min_le_right _ _)⟩ t ht
  calc |ρ1 (eps * t) t * u1 (eps * t) t|
      ≤ |ρ1 (eps * t) t| + |ρ1 (eps * t) t * u1 (eps * t) t ^ 2| :=
        abs_mul_le_abs_add_abs_mul_sq _ _
    _ ≤ C₁ * |w eps| + C₂ * |w eps| := add_le_add h1 h2
    _ = (C₁ + C₂) * |w eps| := by ring

private lemma norm_radialUnitDir_le_one (x : EuclideanSpace ℝ (Fin 3)) :
    ‖CompressibleEuler.radialUnitDir x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [CompressibleEuler.radialUnitDir_zero]
  · exact (CompressibleEuler.norm_radialUnitDir hx).le

private lemma abs_radialUnitDir_coord_le_one (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    |(CompressibleEuler.radialUnitDir x).ofLp j| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ j).trans (norm_radialUnitDir_le_one x)

private lemma measurable_radialUnitDir :
    Measurable (CompressibleEuler.radialUnitDir (d := 3)) :=
  (continuous_norm.measurable.inv).smul measurable_id

/-- Splits a spacetime integral on `ℝ³ × (0, ∞)` supported in `closedBall 0 R₀ ×ˢ Ioo a b` across
the shadow wave cone `‖x‖ = ε t` into a core `a..b` ball integral and an exterior `{ε t ≤ ‖x‖}`
integral. -/
theorem integral_Ioi_split_core_exterior {eps R₀ a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    {F_core F_ext : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hsupp_core : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b →
      F_core p = 0)
    (hsupp_ext : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b →
      F_ext p = 0)
    (hint_core_prod : Integrable
      ({p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}.indicator F_core) volume)
    (hext_cont : ContinuousOn F_ext
      ({p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩
        (closedBall 0 R₀ ×ˢ Set.Icc a b)))
    (hint_core_slice : ∀ t > 0,
      IntegrableOn (fun x ↦ F_core (x, t)) (ball 0 (eps * t)) volume) :
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : EuclideanSpace ℝ (Fin 3),
        (if ‖x‖ < eps * t then F_core (x, t) else F_ext (x, t))) =
      (∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) +
      (∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
        F_ext (x, t)) := by
  let U_core : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}
  let U_ext : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖}
  have hU_ext_meas : MeasurableSet U_ext := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le (measurable_const.mul measurable_snd)
      (continuous_norm.measurable.comp measurable_fst))
  let K' : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {p | eps * p.2 ≤ ‖p.1‖} ∩ (closedBall 0 R₀ ×ˢ Set.Icc a b)
  have hK'_cpt : IsCompact K' := ((isCompact_closedBall 0 R₀).prod isCompact_Icc).inter_left
    (isClosed_le (continuous_const.mul continuous_snd) (continuous_norm.comp continuous_fst))
  have hK'_sub : K' ⊆ U_ext ∩ (closedBall 0 R₀ ×ˢ Set.Icc a b) :=
    fun p hp ↦ ⟨⟨lt_of_lt_of_le ha hp.2.2.1, hp.1⟩, hp.2⟩
  have hint_ext_prod : Integrable (U_ext.indicator F_ext) volume := by
    have hK'i : Integrable (K'.indicator F_ext) volume :=
      ((hext_cont.mono hK'_sub).integrableOn_compact hK'_cpt).integrable_indicator
        hK'_cpt.isClosed.measurableSet
    have heq : EqOn (U_ext.indicator F_ext) (U_ext.indicator (K'.indicator F_ext)) univ :=
      fun p _ ↦ by
        by_cases hpU : p ∈ U_ext
        · by_cases hpK : p ∈ K'
          · simp [hpU, hpK]
          · rw [indicator_of_mem hpU, indicator_of_mem hpU, indicator_of_notMem hpK]
            exact hsupp_ext p fun hm ↦ hpK ⟨hpU.2, hm.1, Ioo_subset_Icc_self hm.2⟩
        · simp [hpU]
    exact ((hK'i.norm.mono' (hK'i.aestronglyMeasurable.indicator hU_ext_meas)
      (ae_of_all _ fun p ↦ by by_cases hp : p ∈ U_ext <;> simp [hp])).congr
      (ae_of_all _ fun p ↦ (heq (mem_univ p)).symm))
  have hint_core_prod' : Integrable (U_core.indicator F_core)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hint_ext_prod' : Integrable (U_ext.indicator F_ext)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hI_core_int : Integrable (fun t : ℝ ↦
      ∫ x : EuclideanSpace ℝ (Fin 3), U_core.indicator F_core (x, t)) volume :=
    hint_core_prod'.integral_prod_right
  have hI_ext_int : Integrable (fun t : ℝ ↦
      ∫ x : EuclideanSpace ℝ (Fin 3), U_ext.indicator F_ext (x, t)) volume :=
    hint_ext_prod'.integral_prod_right
  have hcore_eq : ∀ t > 0,
      (∫ x : EuclideanSpace ℝ (Fin 3), U_core.indicator F_core (x, t)) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t) := fun t ht ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ U_core.indicator F_core (x, t)) =
        (ball 0 (eps * t)).indicator (fun x ↦ F_core (x, t)) := by
      ext x
      by_cases hx : ‖x‖ < eps * t
      · rw [indicator_of_mem (show (x, t) ∈ U_core from ⟨ht, hx⟩),
          indicator_of_mem (mem_ball_zero_iff.mpr hx)]
      · rw [indicator_of_notMem (show (x, t) ∉ U_core from fun h ↦ hx h.2),
          indicator_of_notMem (fun h ↦ hx (mem_ball_zero_iff.mp h))]
    rw [heq, integral_indicator measurableSet_ball]
  have hext_eq : ∀ t > 0,
      (∫ x : EuclideanSpace ℝ (Fin 3), U_ext.indicator F_ext (x, t)) =
      ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖}, F_ext (x, t) := fun t ht ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ U_ext.indicator F_ext (x, t)) =
        {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖}.indicator (fun x ↦ F_ext (x, t)) := by
      ext x
      by_cases hx : eps * t ≤ ‖x‖
      · rw [indicator_of_mem (show (x, t) ∈ U_ext from ⟨ht, hx⟩), indicator_of_mem hx]
      · rw [indicator_of_notMem (show (x, t) ∉ U_ext from fun h ↦ hx h.2), indicator_of_notMem hx]
    rw [heq, integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]
  have hint_ext_slice : ∀ t > 0,
      IntegrableOn (fun x ↦ F_ext (x, t)) {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖} volume :=
    fun t ht ↦ by
      let Kt : Set (EuclideanSpace ℝ (Fin 3)) :=
        {x | eps * t ≤ ‖x‖} ∩ closedBall 0 R₀
      have hKt_cpt : IsCompact Kt := (isCompact_closedBall 0 R₀).inter_left
        (isClosed_le continuous_const continuous_norm)
      by_cases htab : t ∈ Set.Ioo a b
      · have hKt_cont : ContinuousOn (fun x ↦ F_ext (x, t)) Kt :=
          (hext_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun x hx ↦ ⟨⟨ht, hx.1⟩, hx.2, Ioo_subset_Icc_self htab⟩)
        have hKt_int : Integrable (Kt.indicator (fun x ↦ F_ext (x, t))) volume :=
          (hKt_cont.integrableOn_compact hKt_cpt).integrable_indicator
            hKt_cpt.isClosed.measurableSet
        refine (integrable_indicator_iff
          (measurableSet_le measurable_const continuous_norm.measurable)).mp ?_
        refine hKt_int.congr (ae_of_all _ fun x ↦ ?_)
        by_cases hx1 : eps * t ≤ ‖x‖
        · by_cases hx2 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀
          · simp [Kt, hx1, hx2]
          · rw [indicator_of_notMem (show x ∉ Kt from fun h ↦ hx2 h.2), indicator_of_mem hx1]
            exact (hsupp_ext (x, t) fun hm ↦ hx2 hm.1).symm
        · rw [indicator_of_notMem (show x ∉ Kt from fun h ↦ hx1 h.1), indicator_of_notMem hx1]
      · have h0 : ∀ x, F_ext (x, t) = 0 := fun x ↦
          hsupp_ext (x, t) fun hm ↦ htab hm.2
        simp [h0]
  have hslice_sum : EqOn
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
        (if ‖x‖ < eps * t then F_core (x, t) else F_ext (x, t)))
      (fun t : ℝ ↦
        (∫ x : EuclideanSpace ℝ (Fin 3), U_core.indicator F_core (x, t)) +
        (∫ x : EuclideanSpace ℝ (Fin 3), U_ext.indicator F_ext (x, t)))
      (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [hcore_eq t ht, hext_eq t ht]
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      if ‖x‖ < eps * t then F_core (x, t) else F_ext (x, t)
    have hg_ball : IntegrableOn g (ball 0 (eps * t)) volume :=
      (hint_core_slice t ht).congr_fun
        (fun x hx ↦ by simp [g, mem_ball_zero_iff.mp hx]) measurableSet_ball
    have hcompl_eq : (ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t))ᶜ =
        {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖} := by
      ext x; simp
    have hg_compl : IntegrableOn g (ball 0 (eps * t))ᶜ volume := by
      rw [hcompl_eq]
      exact (hint_ext_slice t ht).congr_fun
        (fun x (hx : eps * t ≤ ‖x‖) ↦ by simp [g, not_lt.mpr hx])
        (measurableSet_le measurable_const continuous_norm.measurable)
    have hg_univ : Integrable g volume := by
      rw [← integrableOn_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t))]
      exact hg_ball.union hg_compl
    have hsplit : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), g x) +
        (∫ x in (ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t))ᶜ, g x) = ∫ x, g x :=
      integral_add_compl measurableSet_ball hg_univ
    have h1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), g x =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t) :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        simp [g, mem_ball_zero_iff.mp hx]
    have h2 : ∫ x in (ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t))ᶜ, g x =
        ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖}, F_ext (x, t) := by
      rw [hcompl_eq]
      exact setIntegral_congr_fun (measurableSet_le measurable_const continuous_norm.measurable)
        fun x (hx : eps * t ≤ ‖x‖) ↦ by simp [g, not_lt.mpr hx]
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_sum,
    integral_add hI_core_int.integrableOn hI_ext_int.integrableOn]
  congr 1
  · have hcore_Ioc : (∫ t in Set.Ioi (0 : ℝ),
        ∫ x : EuclideanSpace ℝ (Fin 3), U_core.indicator F_core (x, t)) =
        ∫ t in Set.Ioc a b,
          ∫ x : EuclideanSpace ℝ (Fin 3), U_core.indicator F_core (x, t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases htIoc : t ∈ Set.Ioc a b
      · rw [indicator_of_mem (lt_trans ha htIoc.1), indicator_of_mem htIoc]
      · rw [indicator_of_notMem htIoc]
        by_cases htpos : t ∈ Set.Ioi (0 : ℝ)
        · rw [indicator_of_mem htpos]
          have h0 : ∀ x, U_core.indicator F_core (x, t) = 0 := fun x ↦ by
            by_cases hx : (x, t) ∈ U_core
            · rw [indicator_of_mem hx]
              exact hsupp_core (x, t) fun hm ↦ htIoc (Ioo_subset_Ioc_self hm.2)
            · exact indicator_of_notMem hx _
          simp [h0]
        · exact indicator_of_notMem htpos _
    rw [hcore_Ioc, ← intervalIntegral.integral_of_le hab.le]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hab.le] at ht
    exact hcore_eq t (lt_trans ha ht.1)
  · exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hext_eq t ht

private lemma integral_exterior_ball_mass_divergence {eps : ℝ} (heps : 0 < eps)
    {ρ1 u1 : ℝ → ℝ → ℝ}
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hmass : IsRadialMassSol ρ1 u1)
    (φ : 𝓓(spacetimeDomain, ℝ)) {R₀ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆ closedBall 0 R₀ ×ˢ Set.Ioo a b) :
    -(∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
        (ρ1 ‖x‖ t * fderiv ℝ φ (x, t) (0, 1) +
          ρ1 ‖x‖ t * fderiv ℝ φ (x, t) (u1 ‖x‖ t • CompressibleEuler.radialUnitDir x, 0))) =
      ∫ t in a..b, (eps * t) ^ 2 * (-(eps * ρ1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_const.mul continuous_snd) (continuous_norm.comp continuous_fst))
  have hO : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hmemU : ∀ p ∈ U, (‖p.1‖, p.2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun p hp ↦ ⟨lt_trans (mul_pos heps hp.1) hp.2, hp.1⟩
  have hneU : ∀ p ∈ U, p.1 ≠ 0 := fun p hp ↦ norm_ne_zero_iff.mp (by nlinarith [heps, hp.1, hp.2])
  have hρ_cd := contDiffOn_radialTimeScalar hρ1 heps
  have hu_cd := contDiffOn_radialTimeScalar hu1 heps
  have hω_cd : ∀ k : Fin 3, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (CompressibleEuler.radialUnitDir p.1).ofLp k) U := contDiffOn_radialUnitDir_coord heps
  have hρ_da : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry ρ1) (‖p.1‖, p.2) := fun p hp ↦
    (hρ1.differentiableOn one_ne_zero _ (hmemU p hp)).differentiableAt (hO.mem_nhds (hmemU p hp))
  have hu_da : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry u1) (‖p.1‖, p.2) := fun p hp ↦
    (hu1.differentiableOn one_ne_zero _ (hmemU p hp)).differentiableAt (hO.mem_nhds (hmemU p hp))
  have hvel_lin : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ, ∀ c : ℝ,
      fderiv ℝ φ p (c • CompressibleEuler.radialUnitDir p.1, 0) =
        ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir p.1).ofLp j) *
          fderiv ℝ φ p (EuclideanSpace.single j 1, 0) := fun p c ↦ by
    have hv : (c • CompressibleEuler.radialUnitDir p.1, (0 : ℝ)) =
        ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir p.1).ofLp j) •
          (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      ext k
      simp only [Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply, Prod.smul_fst,
        PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro j _ hjk; simp [EuclideanSpace.single, Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hv, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]
  have hsupp_zero : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b →
      fderiv ℝ φ p = 0 := fun p hp ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦ hp (hsupp h)
  let K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {p | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩ (closedBall 0 R₀ ×ˢ Set.Icc a b)
  have hmemK : ∀ p ∈ K, (‖p.1‖, p.2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun p hp ↦ ⟨lt_of_lt_of_le (mul_pos heps hp.1.1) hp.1.2, hp.1.1⟩
  have hradK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      CompressibleEuler.radialUnitDir p.1) K :=
    (((continuous_norm.comp continuous_fst).continuousOn.inv₀ (fun p hp ↦
      show ‖p.1‖ ≠ 0 by nlinarith [heps, hp.1.1, hp.1.2])).smul
      continuous_fst.continuousOn).congr (fun _ _ ↦ rfl)
  have hρK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖p.1‖ p.2) K :=
    hρ1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) hmemK
  have huK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖p.1‖ p.2) K :=
    hu1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) hmemK
  have hdφK : ∀ v, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ φ p v) K :=
    fun _ ↦ ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  let G₀ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ ρ1 ‖p.1‖ p.2
  let Gj : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun j p ↦
    ρ1 ‖p.1‖ p.2 * u1 ‖p.1‖ p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp j
  let F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
    -(ρ1 ‖p.1‖ p.2 * fderiv ℝ φ p (0, 1) +
      ρ1 ‖p.1‖ p.2 * fderiv ℝ φ p (u1 ‖p.1‖ p.2 • CompressibleEuler.radialUnitDir p.1, 0))
  have hF_c : ContinuousOn F K := ((hρK.mul (hdφK (0, 1))).add (hρK.mul (ContinuousOn.congr
    (continuousOn_finsetSum _ fun j _ ↦ (huK.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
      j).comp_continuousOn hradK)).mul (hdφK _)) fun p _ ↦ hvel_lin p _))).neg
  have hlim := extCutoff_ibp_limit heps ha hab φ hsupp (G₀ := G₀) (Gj := Gj) (S := 0) (F := F)
    (c := fun r t ↦ -eps * ρ1 r t + ρ1 r t * u1 r t) 0 0 hρ_cd
    (fun j ↦ (hρ_cd.mul hu_cd).mul (hω_cd j)) hF_c
    (fun p hp ↦ by simp [F, hsupp_zero p hp])
    (fun p _ ↦ by
      simp only [F, G₀, Gj, Pi.zero_apply, zero_mul, add_zero, hvel_lin, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ by ring)
    ((continuousOn_const.mul hρ1.continuousOn).add (hρ1.continuousOn.mul hu1.continuousOn))
    (fun p hp ↦ by
      rcases p with ⟨x, t⟩
      have hx := hneU (x, t) hp; have hnr := norm_pos_iff.mpr hx
      have hρd := hρ_da (x, t) hp; have hud := hu_da (x, t) hp
      dsimp only at hx hnr hρd hud
      have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖q.1‖ q.2)
          (x, t) :=
        ((hρ_cd.differentiableOn one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp))
      have h2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖q.1‖ q.2)
          (x, t) :=
        ((hu_cd.differentiableOn one_ne_zero (x, t) hp).differentiableAt (hU.mem_nhds hp))
      have hGjd : ∀ j : Fin 3, fderiv ℝ (Gj j) (x, t) (EuclideanSpace.single j 1, 0) =
          (deriv (fun s ↦ ρ1 s t) ‖x‖ * u1 ‖x‖ t +
            ρ1 ‖x‖ t * deriv (fun s ↦ u1 s t) ‖x‖) *
            ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2 +
          ρ1 ‖x‖ t * u1 ‖x‖ t *
            ((1 - ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2) / ‖x‖) := fun j ↦ by
        change fderiv ℝ (((fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖q.1‖ q.2) *
            (fun q ↦ u1 ‖q.1‖ q.2)) *
            fun q ↦ (CompressibleEuler.radialUnitDir q.1).ofLp j) (x, t) _ = _
        rw [fderiv_mul (h1.mul h2) (radialUnitDir_coord_partials hx t j).1, add_apply, smul_apply,
          smul_apply, fderiv_mul h1 h2, add_apply, smul_apply, smul_apply, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, (radialTimeScalar_partials hx hρd).2 j,
          (radialTimeScalar_partials hx hud).2 j, (radialUnitDir_coord_partials hx t j).2.2 j]
        simp only [↓reduceIte, Pi.mul_apply]; ring
      have hωsq := CompressibleEuler.sum_sq_radialUnitDir hx
      rw [(radialTimeScalar_partials hx hρd).1]
      simp_rw [hGjd, Finset.sum_add_distrib, ← Finset.mul_sum, hωsq, mul_one, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, hωsq]
      have hm := hmass ‖x‖ hnr t hp.1
      rw [CompressibleEuler.radialConservativeMassResidual_def] at hm
      change _ = (0 : ℝ); convert hm using 1; ring)
    (fun η hη p hp ↦ by
      rcases p with ⟨x, t⟩
      have hx := hneU (x, t) hp
      dsimp only at hx
      have hep := extCutoff_partials (eps := eps) hη hx t
      have hωsq := CompressibleEuler.sum_sq_radialUnitDir hx
      dsimp only
      simp only [G₀, Gj, hep.1, hep.2, pow_zero, mul_one]
      have hs : ∑ j : Fin 3, ρ1 ‖x‖ t * u1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp j *
          (η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
            (CompressibleEuler.radialUnitDir x).ofLp j) =
          η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
            (ρ1 ‖x‖ t * u1 ‖x‖ t) := by
        calc _ = η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
            (ρ1 ‖x‖ t * u1 ‖x‖ t) *
            ∑ j : Fin 3, ((CompressibleEuler.radialUnitDir x).ofLp j) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by rw [hωsq, mul_one]
      rw [hs]; ring)
  simp only [F, pow_zero, one_mul, neg_mul] at hlim ⊢
  simp_rw [integral_neg] at hlim
  exact hlim

end Helpers

/-! ### 2. Master Weak Mass and Momentum Asymptotic Expansions -/

section WeakAsymptotics

/-- Master weak mass residual expansion (`I(ε, φ)` in Section 2): for `ρ_ε(t) = α(t) ε⁻³` and
`u_ε(t) = β(t) ε^ν` (`ν ≥ 1`) paired with any radial mass-conserving outer profile `(ρ1, u1)`
satisfying `ρ1(ε t, t) = O(ε⁻²)` and `ρ1(ε t, t) u1(ε t, t) = O(ε⁻²)`, the weak mass residual
expands to `O(ε)` as `4 π ∫_a^b t² ((t / 3) α'(t) + α(t) + ε² ρ1(ε t, t) u1(ε t, t)) φ(0, t) dt`,
with zero `-α(t) β(t)` core convective term for all `ν ≥ 1`. -/
theorem weakMassResidual_asymptotic {α β : ℝ → ℝ} {ν : ℝ} {ρ1 u1 : ℝ → ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hmass : IsRadialMassSol ρ1 u1)
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)))
    (φ : 𝓓(spacetimeDomain, ℝ)) {R₀ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      closedBall 0 R₀ ×ˢ Set.Ioo a b) :
    (fun eps ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν)
        ρ1 u1 eps φ -
      4 * Real.pi * ∫ t in a..b,
        t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
          φ (0, t)) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨M₀, hM₀, M₁, hM₁, M₂, hM₂, hφ_bd, hdφ_bd, hφ_lip, hdφ_lip, _⟩ :=
    exists_testFunction_taylor_bounds φ
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  have hα_cont : ContinuousOn α (Set.Icc a b) := hα.continuousOn.mono hIcc_sub
  have hα'_cont : ContinuousOn (deriv α) (Set.Icc a b) :=
    (hα.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hIcc_sub
  have hβ_cont : ContinuousOn β (Set.Icc a b) := hβ.mono hIcc_sub
  obtain ⟨Cα_raw, hCα_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  obtain ⟨Cβ_raw, hCβ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ_cont
  let Cα := max Cα_raw 0
  let Cβ := max Cβ_raw 0
  have hCα0 : 0 ≤ Cα := le_max_right _ _
  have hCβ0 : 0 ≤ Cβ := le_max_right _ _
  have hα_bd : ∀ t ∈ Set.Icc a b, |α t| ≤ Cα := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hCα_raw t ht).trans (le_max_left _ _)
  have hβ_bd : ∀ t ∈ Set.Icc a b, |β t| ≤ Cβ := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hCβ_raw t ht).trans (le_max_left _ _)
  obtain ⟨Cρ, hCρ, ερ, hερ, hρ_bd⟩ := hρ1_O a b ha hab.le
  obtain ⟨Cm, hCm, εm, hεm, hm_bd⟩ := hm1_O a b ha hab.le
  let ε₀ : ℝ := min 1 (min ερ εm)
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (lt_min hερ hεm)
  have hvel_lin : ∀ (p : EuclideanSpace ℝ (Fin 3) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      fderiv ℝ φ p (c • CompressibleEuler.radialUnitDir x, 0) =
        ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir x).ofLp j) *
          fderiv ℝ φ p (EuclideanSpace.single j 1, 0) := fun p x c ↦ by
    have hv : (c • CompressibleEuler.radialUnitDir x, (0 : ℝ)) =
        ∑ j : Fin 3, (c * (CompressibleEuler.radialUnitDir x).ofLp j) •
          (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      ext k
      simp only [Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply, Prod.smul_fst,
        PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro j _ hjk; simp [EuclideanSpace.single, Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hv, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [map_smul, smul_eq_mul]
  let C_core : ℝ := (4 * Real.pi / 3) * M₂ * Cα * b ^ 4 +
    (4 * Real.pi / 3) * M₂ * Cα * Cβ * b ^ 4
  let C_ext : ℝ := 4 * Real.pi * M₀ * Cρ * b ^ 2 + 4 * Real.pi * M₁ * Cm * b ^ 3
  refine isBigO_nhdsGT_id_of_Ioo hε₀ (C := (C_core + C_ext) * (b - a)) fun eps heps ↦ ?_
  have heps_pos : 0 < eps := heps.1
  have heps_le1 : eps ≤ 1 := (lt_of_lt_of_le heps.2 (min_le_left _ _)).le
  have heps_ρ : eps ∈ Set.Ioo 0 ερ :=
    ⟨heps_pos, lt_of_lt_of_le heps.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heps_m : eps ∈ Set.Ioo 0 εm :=
    ⟨heps_pos, lt_of_lt_of_le heps.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  let ρEps : ℝ → ℝ := fun t ↦ α t * eps ^ (-3 : ℝ)
  let uEps : ℝ → ℝ := fun t ↦ β t * eps ^ ν
  let F_core : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
    ρEps p.2 * fderiv ℝ φ p (0, 1) +
      ρEps p.2 * fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)
  let F_ext : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦
    ρ1 ‖p.1‖ p.2 * fderiv ℝ φ p (0, 1) +
      ρ1 ‖p.1‖ p.2 * fderiv ℝ φ p (u1 ‖p.1‖ p.2 • CompressibleEuler.radialUnitDir p.1, 0)
  have hsupp_zero : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b →
      φ p = 0 ∧ fderiv ℝ φ p = 0 := fun p hp ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hp (hsupp h),
      fderiv_of_notMem_tsupport ℝ fun h ↦ hp (hsupp h)⟩
  have hint_core_slice : ∀ t > 0,
      IntegrableOn (fun x ↦ F_core (x, t)) (ball 0 (eps * t)) volume := fun t _ ↦ by
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * fderiv ℝ φ (x, t) (0, 1)) :=
      measurable_const.mul (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).comp (continuous_id.prodMk continuous_const)).measurable
    have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ρEps t * fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) =
          fun x ↦ ρEps t * ∑ j : Fin 3, (uEps t * (CompressibleEuler.radialUnitDir x).ofLp j) *
            fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0) :=
        funext fun x ↦ by rw [hvel_lin (x, t) x (uEps t)]
      rw [heq]
      refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
        measurable_radialUnitDir)).mul
        (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
          continuous_const).comp (continuous_id.prodMk continuous_const)).measurable
    refine IntegrableOn.of_bound measure_ball_lt_top (hm1.add hm2).aestronglyMeasurable
      (|ρEps t| * M₁ + |ρEps t| * (|uEps t| * M₁)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hb1 : |ρEps t * fderiv ℝ φ (x, t) (0, 1)| ≤ |ρEps t| * M₁ := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |fderiv ℝ φ (x, t) (0, 1)|
          ≤ ‖fderiv ℝ φ (x, t)‖ * ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ :=
            Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * 1 := by
            have hn1 : ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ = 1 := by
              simp [Prod.norm_mk]
            rw [hn1]; gcongr; exact hdφ_bd (x, t)
        _ = M₁ := mul_one M₁
    have hb2 : |ρEps t * fderiv ℝ φ (x, t)
        (uEps t • CompressibleEuler.radialUnitDir x, 0)| ≤ |ρEps t| * (|uEps t| * M₁) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)|
          ≤ ‖fderiv ℝ φ (x, t)‖ * ‖(uEps t • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ :=
            Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * |uEps t| := by
            have hn2 : ‖(uEps t • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ ≤ |uEps t| := by
              rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
                Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (norm_radialUnitDir_le_one x)
            exact mul_le_mul (hdφ_bd (x, t)) hn2 (norm_nonneg _) hM₁
        _ = |uEps t| * M₁ := mul_comm _ _
    exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  have hint_core_prod : Integrable
      ({p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}.indicator F_core)
      volume := by
    let U_core : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}
    let K_c : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * b) ×ˢ Set.Ioc a b
    have hKc_meas : MeasurableSet K_c := measurableSet_ball.prod measurableSet_Ioc
    have hKc_sub : Set.MapsTo Prod.snd K_c (Set.Icc a b) :=
      fun _ hp ↦ Ioc_subset_Icc_self hp.2
    have hFc_asm : AEStronglyMeasurable F_core (volume.restrict K_c) := by
      have hρc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρEps p.2) K_c :=
        ((hα_cont.comp continuous_snd.continuousOn hKc_sub).mul continuousOn_const)
      have huc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ uEps p.2) K_c :=
        ((hβ_cont.comp continuous_snd.continuousOn hKc_sub).mul continuousOn_const)
      have hd1 : ContinuousOn (fun p ↦ fderiv ℝ φ p (0, 1)) K_c :=
        (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
      have h1 : AEStronglyMeasurable (fun p ↦ ρEps p.2 * fderiv ℝ φ p (0, 1))
          (volume.restrict K_c) := (hρc.mul hd1).aestronglyMeasurable hKc_meas
      have h2_eq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          ρEps p.2 * fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)) =
          fun p ↦ ρEps p.2 * ∑ j : Fin 3,
            (uEps p.2 * (CompressibleEuler.radialUnitDir p.1).ofLp j) *
              fderiv ℝ φ p (EuclideanSpace.single j 1, 0) :=
        funext fun p ↦ by rw [hvel_lin p p.1 (uEps p.2)]
      have h2 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          ρEps p.2 * fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0))
          (volume.restrict K_c) := by
        rw [h2_eq]
        refine (hρc.aestronglyMeasurable hKc_meas).mul
          (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_)
        exact ((huc.aestronglyMeasurable hKc_meas).mul
          (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
            (measurable_radialUnitDir.comp measurable_fst)).aestronglyMeasurable)).mul
          ((((φ.contDiff.continuous_fderiv (by simp)).clm_apply
            continuous_const).continuousOn).aestronglyMeasurable hKc_meas)
      exact h1.add h2
    have hU_meas : MeasurableSet U_core := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (continuous_norm.measurable.comp measurable_fst)
        (measurable_const.mul measurable_snd))
    let B_const : ℝ := Cα * eps ^ (-3 : ℝ) * M₁ + Cα * eps ^ (-3 : ℝ) * (Cβ * eps ^ ν * M₁)
    have hKc_fin : volume K_c < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioc_lt_top
    have hKc_int : IntegrableOn (fun p ↦ U_core.indicator F_core p) K_c volume := by
      refine IntegrableOn.of_bound hKc_fin (hFc_asm.indicator hU_meas) B_const
        (ae_restrict_of_forall_mem hKc_meas fun p hp ↦ ?_)
      by_cases hpU : p ∈ U_core
      · rw [indicator_of_mem hpU, Real.norm_eq_abs]
        have htIcc : p.2 ∈ Set.Icc a b := Ioc_subset_Icc_self hp.2
        have hρ_le : |ρEps p.2| ≤ Cα * eps ^ (-3 : ℝ) := by
          dsimp [ρEps]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps_pos (-3))]
          exact mul_le_mul_of_nonneg_right (hα_bd p.2 htIcc)
            (Real.rpow_pos_of_pos heps_pos (-3)).le
        have hu_le : |uEps p.2| ≤ Cβ * eps ^ ν := by
          dsimp [uEps]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps_pos ν)]
          exact mul_le_mul_of_nonneg_right (hβ_bd p.2 htIcc)
            (Real.rpow_pos_of_pos heps_pos ν).le
        have hd1_le : |fderiv ℝ φ p (0, 1)| ≤ M₁ := by
          calc |fderiv ℝ φ p (0, 1)|
              ≤ ‖fderiv ℝ φ p‖ * ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ :=
                Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
            _ ≤ M₁ * 1 := by simp [Prod.norm_mk, hdφ_bd p]
            _ = M₁ := mul_one M₁
        have hd2_le : |fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)| ≤
            Cβ * eps ^ ν * M₁ := by
          calc |fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)|
              ≤ ‖fderiv ℝ φ p‖ * ‖(uEps p.2 • CompressibleEuler.radialUnitDir p.1, (0 : ℝ))‖ :=
                Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
            _ ≤ M₁ * |uEps p.2| := by
                have hn : ‖(uEps p.2 • CompressibleEuler.radialUnitDir p.1, (0 : ℝ))‖ ≤
                    |uEps p.2| := by
                  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
                    Real.norm_eq_abs]
                  exact mul_le_of_le_one_right (abs_nonneg _) (norm_radialUnitDir_le_one p.1)
                exact mul_le_mul (hdφ_bd p) hn (norm_nonneg _) hM₁
            _ = |uEps p.2| * M₁ := mul_comm _ _
            _ ≤ (Cβ * eps ^ ν) * M₁ := mul_le_mul_of_nonneg_right hu_le hM₁
        have hB_pos : 0 ≤ Cα * eps ^ (-3 : ℝ) :=
          mul_nonneg hCα0 (Real.rpow_pos_of_pos heps_pos (-3)).le
        calc |F_core p|
            ≤ |ρEps p.2| * |fderiv ℝ φ p (0, 1)| +
                |ρEps p.2| *
                  |fderiv ℝ φ p (uEps p.2 • CompressibleEuler.radialUnitDir p.1, 0)| := by
              dsimp [F_core]; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (Cα * eps ^ (-3 : ℝ)) * M₁ +
                (Cα * eps ^ (-3 : ℝ)) * (Cβ * eps ^ ν * M₁) :=
              add_le_add (mul_le_mul hρ_le hd1_le (abs_nonneg _) hB_pos)
                (mul_le_mul hρ_le hd2_le (abs_nonneg _) hB_pos)
          _ = B_const := by ring
      · rw [indicator_of_notMem hpU, norm_zero]
        dsimp [B_const]
        positivity
    refine (integrableOn_iff_integrable_of_support_subset (s := K_c) ?_).mp hKc_int
    intro p hp
    rw [Function.mem_support] at hp
    by_cases hpU : p ∈ U_core
    · rw [indicator_of_mem hpU] at hp
      have hmem_supp : p ∈ closedBall 0 R₀ ×ˢ Set.Ioo a b :=
        by_contra fun hn ↦ hp (by simp [F_core, (hsupp_zero p hn).2])
      exact ⟨mem_ball_zero_iff.mpr (hpU.2.trans (mul_lt_mul_of_pos_left hmem_supp.2.2 heps_pos)),
        Ioo_subset_Ioc_self hmem_supp.2⟩
    · exact absurd (indicator_of_notMem hpU _) hp
  let K_ext : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {p | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩ (closedBall 0 R₀ ×ˢ Set.Icc a b)
  have hext_cont : ContinuousOn F_ext K_ext := by
    have hmemK : ∀ p ∈ K_ext, (‖p.1‖, p.2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
      fun p hp ↦ ⟨lt_of_lt_of_le (mul_pos heps_pos hp.1.1) hp.1.2, hp.1.1⟩
    have hradK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        CompressibleEuler.radialUnitDir p.1) K_ext :=
      (((continuous_norm.comp continuous_fst).continuousOn.inv₀ (fun p hp ↦
        show ‖p.1‖ ≠ 0 by nlinarith [heps_pos, hp.1.1, hp.1.2])).smul
        continuous_fst.continuousOn).congr (fun _ _ ↦ rfl)
    have hρK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ρ1 ‖p.1‖ p.2) K_ext :=
      hρ1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
        continuous_snd.continuousOn) hmemK
    have huK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u1 ‖p.1‖ p.2) K_ext :=
      hu1.continuousOn.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
        continuous_snd.continuousOn) hmemK
    have hdφK : ∀ v, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ φ p v) K_ext :=
      fun _ ↦ ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    exact (hρK.mul (hdφK (0, 1))).add (hρK.mul (ContinuousOn.congr
      (continuousOn_finsetSum _ fun j _ ↦ (huK.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
        j).comp_continuousOn hradK)).mul (hdφK _)) fun p _ ↦ hvel_lin p p.1 _))
  have hres_split : weakMassResidual ρEps uEps ρ1 u1 eps φ =
      -(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) +
      ∫ t in a..b, (eps * t) ^ 2 * (-(eps * ρ1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere := by
    have hpt : ∀ x t, sdwRho ρEps ρ1 eps x t * fderiv ℝ φ (x, t) (0, 1) +
        sdwRho ρEps ρ1 eps x t * fderiv ℝ φ (x, t) (sdwU uEps u1 eps x t, 0) =
        if ‖x‖ < eps * t then F_core (x, t) else F_ext (x, t) := fun x t ↦ by
      rw [sdwRho_def, sdwU_def]; split_ifs <;> rfl
    rw [weakMassResidual_def]
    simp_rw [hpt]
    rw [integral_Ioi_split_core_exterior ha hab
      (fun p hp ↦ by dsimp [F_core]; rw [(hsupp_zero p hp).2]; simp)
      (fun p hp ↦ by dsimp [F_ext]; rw [(hsupp_zero p hp).2]; simp)
      hint_core_prod hext_cont hint_core_slice, neg_add,
      integral_exterior_ball_mass_divergence heps_pos hρ1 hu1 hmass φ ha hab hsupp]
  -- Core integral evaluation and remainder bound
  let main_time : ℝ → ℝ := fun t ↦
    (4 * Real.pi / 3) * α t * t ^ 3 * fderiv ℝ φ (0, t) (0, 1)
  let rem_core : ℝ → ℝ := fun t ↦
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) - main_time t
  have hmain_time_ibp : -(∫ t in a..b, main_time t) =
      4 * Real.pi * ∫ t in a..b, t ^ 2 * ((t / 3) * deriv α t + α t) * φ (0, t) := by
    let G : ℝ → ℝ := fun t ↦ (4 * Real.pi / 3) * α t * t ^ 3 * φ (0, t)
    let f1 : ℝ → ℝ := fun t ↦ 4 * Real.pi * t ^ 2 * ((t / 3) * deriv α t + α t) * φ (0, t)
    have hG_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt G (f1 t + main_time t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht
      have ht_pos : 0 < t := hIcc_sub ht
      have hdα : HasDerivAt α (deriv α t) t :=
        ((hα.differentiableOn one_ne_zero t ht_pos).differentiableAt
          (isOpen_Ioi.mem_nhds ht_pos)).hasDerivAt
      have hdt3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have hdφ0 : HasDerivAt (fun τ : ℝ ↦ φ (0, τ)) (fderiv ℝ φ (0, t) (0, 1)) t := by
        have h1 : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (fderiv ℝ φ (0, t)) (0, t) :=
          (φ.contDiff.differentiable (by simp) (0, t)).hasFDerivAt
        have h2 : HasFDerivAt (fun τ : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin 3)), τ))
            ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
          (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) t).prodMk (hasFDerivAt_id t)
        exact (h1.comp t h2).hasDerivAt.congr_deriv (by simp)
      refine ((((hdα.const_mul (4 * Real.pi / 3)).mul hdt3).mul hdφ0).congr_deriv ?_)
      dsimp [f1, main_time]; ring
    have hf1_int : IntervalIntegrable f1 volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact ((continuousOn_const.mul (continuousOn_pow 2)).mul
        (((continuousOn_id.div_const 3).mul hα'_cont).add hα_cont)).mul
        (φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hmt_int : IntervalIntegrable main_time volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact (((continuousOn_const.mul hα_cont).mul (continuousOn_pow 3)).mul
        ((((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
          (continuous_const.prodMk continuous_id)).continuousOn))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hf1_int.add hmt_int)
    have hGa : G a = 0 := by
      have ha0 : φ (0, a) = 0 := (hsupp_zero (0, a) fun hm ↦ lt_irrefl a hm.2.1).1
      simp [G, ha0]
    have hGb : G b = 0 := by
      have hb0 : φ (0, b) = 0 := (hsupp_zero (0, b) fun hm ↦ lt_irrefl b hm.2.2).1
      simp [G, hb0]
    rw [intervalIntegral.integral_add hf1_int hmt_int, hGa, hGb, sub_zero] at hftc
    have hmul : 4 * Real.pi * ∫ t in a..b, t ^ 2 * ((t / 3) * deriv α t + α t) * φ (0, t) =
        ∫ t in a..b, f1 t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by dsimp [f1]; ring
    linarith
  have hrem_core_bd : ∀ t ∈ Set.Ioc a b, |rem_core t| ≤ C_core * eps := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
    have ht_pos : 0 < t := hIcc_sub htIcc
    have ht_le_b : t ≤ b := ht.2
    -- Split F_core(x, t) on ball 0 (eps * t)
    have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * fderiv ℝ φ (x, t) (0, 1)) (ball 0 (eps * t)) volume :=
      (((continuous_const.mul (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).comp (continuous_id.prodMk continuous_const))).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 (eps * t))).mono_set
        ball_subset_closedBall)
    have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0))
        (ball 0 (eps * t)) volume :=
      ((hint_core_slice t ht_pos).sub hint1).congr_fun
        (fun x _ ↦ by dsimp [F_core]; ring) measurableSet_ball
    have hint1_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * fderiv ℝ φ (0, t) (0, 1)) (ball 0 (eps * t)) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hc_eq : (∫ _x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
        ρEps t * fderiv ℝ φ (0, t) (0, 1)) = main_time t := by
      have := coreMass_eq heps_pos ht_pos.le α
      dsimp [ρEps, main_time]
      rw [integral_mul_const, this]
    have hball0 : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
        ρEps t * fderiv ℝ φ (0, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) = 0 := by
      have hlin0 : ∀ x : EuclideanSpace ℝ (Fin 3),
          ρEps t * fderiv ℝ φ (0, t) (uEps t • CompressibleEuler.radialUnitDir x, 0) =
          ∑ j : Fin 3, (ρEps t * uEps t * fderiv ℝ φ (0, t) (EuclideanSpace.single j 1, 0)) *
            (CompressibleEuler.radialUnitDir x).ofLp j := fun x ↦ by
        rw [hvel_lin (0, t) x (uEps t), Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hlin0]
      have hint_j : ∀ j : Fin 3, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (ρEps t * uEps t * fderiv ℝ φ (0, t) (EuclideanSpace.single j 1, 0)) *
            (CompressibleEuler.radialUnitDir x).ofLp j) (ball 0 (eps * t)) volume := fun j ↦ by
        refine Integrable.const_mul ?_ _
        exact IntegrableOn.of_bound measure_ball_lt_top
          (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
            measurable_radialUnitDir).aestronglyMeasurable) 1
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_radialUnitDir_coord_le_one x j)
      rw [integral_finsetSum _ fun j _ ↦ hint_j j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, integral_ball_radialUnitDir_eq_zero (eps * t) j, mul_zero]
    have hint2_0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ρEps t * fderiv ℝ φ (0, t) (uEps t • CompressibleEuler.radialUnitDir x, 0))
        (ball 0 (eps * t)) volume := by
      have hlin0 : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ρEps t * fderiv ℝ φ (0, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) =
          fun x ↦ ∑ j : Fin 3,
            (ρEps t * uEps t * fderiv ℝ φ (0, t) (EuclideanSpace.single j 1, 0)) *
              (CompressibleEuler.radialUnitDir x).ofLp j := funext fun x ↦ by
        rw [hvel_lin (0, t) x (uEps t), Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin0]
      refine integrable_finsetSum _ fun j _ ↦ Integrable.const_mul ?_ _
      exact IntegrableOn.of_bound measure_ball_lt_top
        (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
          measurable_radialUnitDir).aestronglyMeasurable) 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_radialUnitDir_coord_le_one x j)
    have hrem_split : rem_core t =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
            (uEps t • CompressibleEuler.radialUnitDir x, 0)) := by
      have hsub1 : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * fderiv ℝ φ (x, t) (0, 1)) - main_time t =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1) := by
        rw [← hc_eq, ← integral_sub hint1 hint1_c]
        refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
        simp; ring
      have hsub2 : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
              (uEps t • CompressibleEuler.radialUnitDir x, 0) := by
        have hsub0 : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
              ρEps t * fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) =
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
              ρEps t * fderiv ℝ φ (x, t) (uEps t • CompressibleEuler.radialUnitDir x, 0)) -
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
              ρEps t * fderiv ℝ φ (0, t) (uEps t • CompressibleEuler.radialUnitDir x, 0) := by
          rw [hball0, sub_zero]
        rw [hsub0, ← integral_sub hint2 hint2_0]
        refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
        simp; ring
      dsimp [rem_core, F_core]
      rw [integral_add hint1 hint2]
      linarith
    have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 (eps * t)) *
        eps ^ (-3 : ℝ) = (4 * Real.pi / 3) * t ^ 3 := by
      have h1 := coreMass_eq heps_pos ht_pos.le (fun _ ↦ (1 : ℝ))
      simpa [one_mul, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using h1
    have hb_part1 : |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
        ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)| ≤
        ((4 * Real.pi / 3) * M₂ * Cα * b ^ 4) * eps := by
      have hpt_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ‖ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)‖ ≤
          (|α t| * M₂ * (eps * t)) * eps ^ (-3 : ℝ) := fun x hx ↦ by
        rw [mem_ball_zero_iff] at hx
        rw [Real.norm_eq_abs, abs_mul]
        dsimp [ρEps]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps_pos (-3))]
        have hd_le : |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)| ≤ M₂ * (eps * t) := by
          calc |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)|
              ≤ ‖fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)‖ *
                  ‖((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))‖ :=
                Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M₂ * ‖x‖) * 1 := by simpa [Prod.norm_mk] using hdφ_lip x t
            _ ≤ M₂ * (eps * t) := by linarith [mul_le_mul_of_nonneg_left hx.le hM₂]
        calc |α t| * eps ^ (-3 : ℝ) * |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)|
            ≤ |α t| * eps ^ (-3 : ℝ) * (M₂ * (eps * t)) :=
              mul_le_mul_of_nonneg_left hd_le
                (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos heps_pos (-3)).le)
          _ = (|α t| * M₂ * (eps * t)) * eps ^ (-3 : ℝ) := by ring
      have hni := norm_setIntegral_le_of_norm_le_const
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) measure_ball_lt_top hpt_bd
      rw [Real.norm_eq_abs] at hni
      have hαt := hα_bd t htIcc
      have ht4 : t ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ht_pos.le ht_le_b 4
      calc |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)|
          ≤ (|α t| * M₂ * (eps * t)) *
              ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 (eps * t)) *
                eps ^ (-3 : ℝ)) := hni.trans_eq (by ring)
        _ = ((4 * Real.pi / 3) * M₂ * |α t| * t ^ 4) * eps := by rw [hvol_eq]; ring
        _ ≤ ((4 * Real.pi / 3) * M₂ * Cα * b ^ 4) * eps := by
            have h1 : |α t| * t ^ 4 ≤ Cα * b ^ 4 :=
              mul_le_mul hαt ht4 (pow_nonneg ht_pos.le 4) hCα0
            have h2 : 0 ≤ (4 * Real.pi / 3) * M₂ := by positivity
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) heps_pos.le
            linarith
    have hb_part2 : |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
        ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
          (uEps t • CompressibleEuler.radialUnitDir x, 0)| ≤
        ((4 * Real.pi / 3) * M₂ * Cα * Cβ * b ^ 4) * eps := by
      have hpt_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
          ‖ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
              (uEps t • CompressibleEuler.radialUnitDir x, 0)‖ ≤
          (|α t| * |β t| * eps ^ ν * M₂ * (eps * t)) * eps ^ (-3 : ℝ) := fun x hx ↦ by
        rw [mem_ball_zero_iff] at hx
        rw [Real.norm_eq_abs, abs_mul]
        dsimp [ρEps, uEps]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps_pos (-3))]
        have hd_le : |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
            ((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, 0)| ≤
            M₂ * (eps * t) * (|β t| * eps ^ ν) := by
          calc |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
                ((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, 0)|
              ≤ ‖fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)‖ *
                  ‖((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ :=
                Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M₂ * ‖x‖) * (|β t| * eps ^ ν) := by
                have hn : ‖((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, (0 : ℝ))‖ ≤
                    |β t| * eps ^ ν := by
                  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
                    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps_pos ν)]
                  exact mul_le_of_le_one_right
                    (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos heps_pos ν).le)
                    (norm_radialUnitDir_le_one x)
                exact mul_le_mul (hdφ_lip x t) hn (norm_nonneg _)
                  (mul_nonneg hM₂ (norm_nonneg x))
            _ ≤ (M₂ * (eps * t)) * (|β t| * eps ^ ν) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le hM₂)
                  (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos heps_pos ν).le)
        calc |α t| * eps ^ (-3 : ℝ) *
              |(fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
                ((β t * eps ^ ν) • CompressibleEuler.radialUnitDir x, 0)|
            ≤ |α t| * eps ^ (-3 : ℝ) * (M₂ * (eps * t) * (|β t| * eps ^ ν)) :=
              mul_le_mul_of_nonneg_left hd_le
                (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos heps_pos (-3)).le)
          _ = (|α t| * |β t| * eps ^ ν * M₂ * (eps * t)) * eps ^ (-3 : ℝ) := by ring
      have hni := norm_setIntegral_le_of_norm_le_const
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) measure_ball_lt_top hpt_bd
      rw [Real.norm_eq_abs] at hni
      have hν_le1 : eps ^ ν ≤ 1 := Real.rpow_le_one heps_pos.le heps_le1 (by linarith)
      have hαt := hα_bd t htIcc
      have hβt := hβ_bd t htIcc
      have ht4 : t ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ht_pos.le ht_le_b 4
      have hprod_bd : |α t| * |β t| * t ^ 4 * eps ^ ν ≤ Cα * Cβ * b ^ 4 := by
        calc |α t| * |β t| * t ^ 4 * eps ^ ν
            ≤ Cα * Cβ * b ^ 4 * 1 :=
              mul_le_mul
                (mul_le_mul (mul_le_mul hαt hβt (abs_nonneg _) hCα0) ht4
                  (pow_nonneg ht_pos.le 4) (mul_nonneg hCα0 hCβ0))
                hν_le1 (Real.rpow_pos_of_pos heps_pos ν).le
                (mul_nonneg (mul_nonneg hCα0 hCβ0) (pow_nonneg (lt_trans ha hab).le 4))
          _ = Cα * Cβ * b ^ 4 := mul_one _
      calc |∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
              (uEps t • CompressibleEuler.radialUnitDir x, 0)|
          ≤ (|α t| * |β t| * eps ^ ν * M₂ * (eps * t)) *
              ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 (eps * t)) *
                eps ^ (-3 : ℝ)) := hni.trans_eq (by ring)
        _ = ((4 * Real.pi / 3) * M₂ * (|α t| * |β t| * t ^ 4 * eps ^ ν)) * eps := by
            rw [hvol_eq]; ring
        _ ≤ ((4 * Real.pi / 3) * M₂ * Cα * Cβ * b ^ 4) * eps := by
            have hpre : 0 ≤ (4 * Real.pi / 3) * M₂ := by positivity
            have h1 := mul_le_mul_of_nonneg_left hprod_bd hpre
            have h2 := mul_le_mul_of_nonneg_right h1 heps_pos.le
            linarith
    rw [hrem_split]
    calc |(∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t)) (0, 1)) +
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
            ρEps t * (fderiv ℝ φ (x, t) - fderiv ℝ φ (0, t))
              (uEps t • CompressibleEuler.radialUnitDir x, 0))|
        ≤ _ + _ := abs_add_le _ _
      _ ≤ ((4 * Real.pi / 3) * M₂ * Cα * b ^ 4) * eps +
            ((4 * Real.pi / 3) * M₂ * Cα * Cβ * b ^ 4) * eps := add_le_add hb_part1 hb_part2
      _ = C_core * eps := by dsimp [C_core]; ring
  let ext_integrand : ℝ → ℝ := fun t ↦
    (eps * t) ^ 2 * (-(eps * ρ1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t) *
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere
  let ext_lead : ℝ → ℝ := fun t ↦
    4 * Real.pi * (t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) * φ (0, t))
  have hext_rem_bd : ∀ t ∈ Set.Ioc a b, |ext_integrand t - ext_lead t| ≤ C_ext * eps :=
    fun t ht ↦ by
      have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
      have ht_pos : 0 < t := hIcc_sub htIcc
      have ht_le_b : t ≤ b := ht.2
      have hφ_sph_cont : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t)) :=
        φ.continuous.comp
          (((continuous_const (y := eps * t)).smul continuous_subtype_val).prodMk
            (continuous_const (y := t)))
      have hφ_sph_int : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t)) volume.toSphere :=
        hφ_sph_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hφ0_sph_int : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          φ (0, t)) volume.toSphere := integrable_const _
      have hlead_sph : (eps * t) ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t) *
          (∫ _θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ (0, t) ∂volume.toSphere) =
          ext_lead t := by
        rw [integral_const, smul_eq_mul, volume_toSphere_fin_three]
        dsimp [ext_lead]; ring
      have hdiff_eq : ext_integrand t - ext_lead t =
          (eps * t) ^ 2 * (-(eps * ρ1 (eps * t) t)) *
            (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) +
          (eps * t) ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t) *
            (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              (φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) - φ (0, t))
              ∂volume.toSphere) := by
        dsimp [ext_integrand]
        rw [← hlead_sph, integral_sub hφ_sph_int hφ0_sph_int]
        ring
      have hpow2 : eps ^ (2 : ℕ) * eps ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_natCast eps 2, ← Real.rpow_add heps_pos]; norm_num
      have hρ_le := hρ_bd eps heps_ρ t htIcc
      rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-2))] at hρ_le
      have hm_le := hm_bd eps heps_m t htIcc
      rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-2))] at hm_le
      have hsph1 : |∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere| ≤
          4 * Real.pi * M₀ := by
        have hni := norm_integral_le_of_norm_le_const
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) (C := M₀)
          (ae_of_all _ fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ by
            rw [Real.norm_eq_abs]
            exact hφ_bd ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t))
        rw [Real.norm_eq_abs, volume_toSphere_fin_three] at hni
        linarith
      have hsph2 : |∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) - φ (0, t)) ∂volume.toSphere| ≤
          4 * Real.pi * M₁ * (eps * t) := by
        have hni := norm_integral_le_of_norm_le_const
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) (C := M₁ * (eps * t))
          (ae_of_all _ fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ by
            rw [Real.norm_eq_abs]
            have hnθ : ‖(eps * t) • (θ : EuclideanSpace ℝ (Fin 3))‖ = eps * t := by
              rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one,
                Real.norm_of_nonneg (mul_nonneg heps_pos.le ht_pos.le)]
            simpa [hnθ] using hφ_lip ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3))) t)
        rw [Real.norm_eq_abs, volume_toSphere_fin_three] at hni
        linarith
      have he1 : |(eps * t) ^ 2 * (-(eps * ρ1 (eps * t) t)) *
          (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere)| ≤
          (4 * Real.pi * M₀ * Cρ * b ^ 2) * eps := by
        rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (pow_pos (mul_pos heps_pos ht_pos) 2),
          abs_of_pos heps_pos]
        have ht2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_b 2
        calc (eps * t) ^ 2 * (eps * |ρ1 (eps * t) t|) *
              |∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
                φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere|
            ≤ (eps * t) ^ 2 * (eps * (Cρ * eps ^ (-2 : ℝ))) * (4 * Real.pi * M₀) := by
              gcongr
          _ = (4 * Real.pi * M₀ * Cρ * t ^ 2) * (eps ^ (2 : ℕ) * eps ^ (-2 : ℝ)) * eps := by ring
          _ = (4 * Real.pi * M₀ * Cρ * t ^ 2) * eps := by rw [hpow2, mul_one]
          _ ≤ (4 * Real.pi * M₀ * Cρ * b ^ 2) * eps := by gcongr
      have he2 : |(eps * t) ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t) *
          (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) - φ (0, t)) ∂volume.toSphere)| ≤
          (4 * Real.pi * M₁ * Cm * b ^ 3) * eps := by
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos (mul_pos heps_pos ht_pos) 2)]
        have ht3 : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht_pos.le ht_le_b 3
        calc (eps * t) ^ 2 * |ρ1 (eps * t) t * u1 (eps * t) t| *
              |∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
                (φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) - φ (0, t)) ∂volume.toSphere|
            ≤ (eps * t) ^ 2 * (Cm * eps ^ (-2 : ℝ)) * (4 * Real.pi * M₁ * (eps * t)) := by
              gcongr
          _ = (4 * Real.pi * M₁ * Cm * t ^ 3) * (eps ^ (2 : ℕ) * eps ^ (-2 : ℝ)) * eps := by ring
          _ = (4 * Real.pi * M₁ * Cm * t ^ 3) * eps := by rw [hpow2, mul_one]
          _ ≤ (4 * Real.pi * M₁ * Cm * b ^ 3) * eps := by gcongr
      rw [hdiff_eq]
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ (4 * Real.pi * M₀ * Cρ * b ^ 2) * eps + (4 * Real.pi * M₁ * Cm * b ^ 3) * eps :=
            add_le_add he1 he2
        _ = C_ext * eps := by dsimp [C_ext]; ring
  have hFcore_int_ab : IntervalIntegrable
      (fun t ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t))
      volume a b := by
    let U_core : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ ‖p.1‖ < eps * p.2}
    have hp : Integrable (U_core.indicator F_core)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume : Measure ℝ)) := by
      rwa [← Measure.volume_eq_prod]
    have h1 : IntervalIntegrable
        (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 3), U_core.indicator F_core (x, t)) volume a b :=
      hp.integral_prod_right.intervalIntegrable
    refine h1.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab.le] at ht
    have ht_pos : 0 < t := lt_trans ha ht.1
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ U_core.indicator F_core (x, t)) =
        (ball 0 (eps * t)).indicator (fun x ↦ F_core (x, t)) := by
      ext x
      by_cases hx : ‖x‖ < eps * t
      · rw [indicator_of_mem (show (x, t) ∈ U_core from ⟨ht_pos, hx⟩),
          indicator_of_mem (mem_ball_zero_iff.mpr hx)]
      · rw [indicator_of_notMem (show (x, t) ∉ U_core from fun h ↦ hx h.2),
          indicator_of_notMem (fun h ↦ hx (mem_ball_zero_iff.mp h))]
    rw [heq, integral_indicator measurableSet_ball]
  have hmt_int_ab : IntervalIntegrable main_time volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    exact (((continuousOn_const.mul hα_cont).mul (continuousOn_pow 3)).mul
      ((((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_const.prodMk continuous_id)).continuousOn))
  have hrem_int_ab : IntervalIntegrable rem_core volume a b := hFcore_int_ab.sub hmt_int_ab
  have hext_int_ab : IntervalIntegrable ext_integrand volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    have hmem_ab : ∀ t ∈ Set.Icc a b, (eps * t, t) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
      fun t ht ↦ ⟨mul_pos heps_pos (hIcc_sub ht), hIcc_sub ht⟩
    have hc1 : ContinuousOn (fun t : ℝ ↦ ρ1 (eps * t) t) (Set.Icc a b) :=
      hρ1.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn.prodMk
        continuousOn_id) hmem_ab
    have hc2 : ContinuousOn (fun t : ℝ ↦ u1 (eps * t) t) (Set.Icc a b) :=
      hu1.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn.prodMk
        continuousOn_id) hmem_ab
    have hsph_c : Continuous (fun t : ℝ ↦
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere) := by
      have hjc : Continuous (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          φ ((eps * q.1) • (q.2 : EuclideanSpace ℝ (Fin 3)), q.1)) :=
        φ.continuous.comp ((((continuous_const.mul continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst)
      refine continuous_of_dominated (bound := fun _ ↦ M₀)
        (fun t ↦ (hjc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hφ_bd _)
        (integrable_const M₀)
        (ae_of_all _ fun _ ↦ hjc.comp (continuous_id.prodMk continuous_const))
    exact ((((continuous_const.mul continuous_id).pow 2).continuousOn.mul
      (((continuousOn_const.mul hc1).neg).add (hc1.mul hc2))).mul hsph_c.continuousOn)
  have hext_lead_int_ab : IntervalIntegrable ext_lead volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    have hmem_ab : ∀ t ∈ Set.Icc a b, (eps * t, t) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
      fun t ht ↦ ⟨mul_pos heps_pos (hIcc_sub ht), hIcc_sub ht⟩
    have hc1 : ContinuousOn (fun t : ℝ ↦ ρ1 (eps * t) t) (Set.Icc a b) :=
      hρ1.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn.prodMk
        continuousOn_id) hmem_ab
    have hc2 : ContinuousOn (fun t : ℝ ↦ u1 (eps * t) t) (Set.Icc a b) :=
      hu1.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn.prodMk
        continuousOn_id) hmem_ab
    exact continuousOn_const.mul ((((continuousOn_pow 2).mul
      ((continuousOn_const.mul hc1).mul hc2)).mul
      (φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn))
  have hf1_int_ab : IntervalIntegrable
      (fun t ↦ t ^ 2 * ((t / 3) * deriv α t + α t) * φ (0, t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    exact (((continuousOn_pow 2).mul
      (((continuousOn_id.div_const 3).mul hα'_cont).add hα_cont)).mul
      (φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
  have hf2_int_ab : IntervalIntegrable
      (fun t ↦ t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) * φ (0, t)) volume a b := by
    have heq : (fun t ↦ t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) * φ (0, t)) =
        fun t ↦ (4 * Real.pi)⁻¹ * ext_lead t := by
      ext t; dsimp [ext_lead]; field_simp [Real.pi_ne_zero]
    rw [heq]; exact hext_lead_int_ab.const_mul _
  have htarget_split : 4 * Real.pi * ∫ t in a..b,
        t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
          φ (0, t) =
      (4 * Real.pi * ∫ t in a..b, t ^ 2 * ((t / 3) * deriv α t + α t) * φ (0, t)) +
        ∫ t in a..b, ext_lead t := by
    have hadd_f : (fun t ↦ t ^ 2 *
        ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) * φ (0, t)) =
        fun t ↦ t ^ 2 * ((t / 3) * deriv α t + α t) * φ (0, t) +
          t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) * φ (0, t) := by
      ext t; ring
    rw [hadd_f, intervalIntegral.integral_add hf1_int_ab hf2_int_ab, mul_add]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
  have hcore_decomp : -(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
        F_core (x, t)) =
      -(∫ t in a..b, rem_core t) +
        4 * Real.pi * ∫ t in a..b, t ^ 2 * ((t / 3) * deriv α t + α t) * φ (0, t) := by
    have h1 : (fun t ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) =
        fun t ↦ rem_core t + main_time t := funext fun t ↦ by dsimp [rem_core]; ring
    rw [h1, intervalIntegral.integral_add hrem_int_ab hmt_int_ab, neg_add, hmain_time_ibp]
  have h_ext_sub : (∫ t in a..b, ext_integrand t) - (∫ t in a..b, ext_lead t) =
      ∫ t in a..b, (ext_integrand t - ext_lead t) :=
    (intervalIntegral.integral_sub hext_int_ab hext_lead_int_ab).symm
  have htotal_diff : weakMassResidual ρEps uEps ρ1 u1 eps φ -
      4 * Real.pi * ∫ t in a..b,
        t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
          φ (0, t) =
      -(∫ t in a..b, rem_core t) + ∫ t in a..b, (ext_integrand t - ext_lead t) := by
    have hrs : weakMassResidual ρEps uEps ρ1 u1 eps φ =
        -(∫ t in a..b, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), F_core (x, t)) +
        ∫ t in a..b, ext_integrand t := hres_split
    linarith [hrs, hcore_decomp, htarget_split, h_ext_sub]
  have hbi1 : |∫ t in a..b, rem_core t| ≤ C_core * eps * (b - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_core * eps) fun t ht ↦ by
      rw [Set.uIoc_of_le hab.le] at ht
      rw [Real.norm_eq_abs]; exact hrem_core_bd t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)] at h
  have hbi2 : |∫ t in a..b, (ext_integrand t - ext_lead t)| ≤ C_ext * eps * (b - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_ext * eps) fun t ht ↦ by
      rw [Set.uIoc_of_le hab.le] at ht
      rw [Real.norm_eq_abs]; exact hext_rem_bd t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)] at h
  rw [htotal_diff]
  calc |-(∫ t in a..b, rem_core t) + ∫ t in a..b, (ext_integrand t - ext_lead t)|
      ≤ |∫ t in a..b, rem_core t| + |∫ t in a..b, (ext_integrand t - ext_lead t)| := by
        simpa [abs_neg] using abs_add_le (-(∫ t in a..b, rem_core t))
          (∫ t in a..b, (ext_integrand t - ext_lead t))
    _ ≤ C_core * eps * (b - a) + C_ext * eps * (b - a) := add_le_add hbi1 hbi2
    _ = (C_core + C_ext) * (b - a) * eps := by ring

end WeakAsymptotics

end

end

end Papers.arxiv_2508_12492
