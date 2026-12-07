module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_04331.Defs
public import Papers.arxiv_2504_04331.DiagCurvature
public import Papers.arxiv_2504_04331.DiagMetric
public import Papers.arxiv_2504_04331.DiagSymmetry
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Weak Gravitational Lensing and Equatorial Null Geodesics in Lorentz Gauge Theory

Formalization of the equatorial optical-geometry Gauss–Bonnet deflection analysis and the
equatorial 4D null-geodesic orbital derivation in the Lorentz Gauge Theory black hole spacetime,
including explicit counterexamples and repaired statements for the three asymptotic/orbital
discrepancies (`A₀ = 1` leakage in circle asymptotics, Gauss–Bonnet boundary relation, and
unperturbed orbital amplitude).

## Main declarations

- `opticalDiag`, `opticalMetric_gaussianCurvature`, `withMetric_opticalMetric_gaussianCurvature`,
  `lgtGaussianCurvature`, `lgtOpticalMetric_gaussianCurvature`: Gaussian optical curvature
  `K = R / 2 = (1 / 2) * (F * F'' - (1 / 2) * (F')^2)` and specialization to LGT.
- `opticalCircle`, `opticalCircleWithMetric`, `opticalCircleInwardNormal`,
  `geodesicCurvature_opticalCircleWithMetric`, `lgtCircleKappa`, `lgtCircleSpeed`: circle
  geodesic curvature, arc-length speed, and large-`R` limits `1 / A₀^2`, `A₀`, `1 / A₀`.
- `opticalAreaElement_isBigO`, `paper_weakDeflection_truncated_integral`,
  `lgt_corrected_gaussBonnet_bulk_integral`: optical area element asymptotics, truncated
  deflection integrals, and corrected Gauss–Bonnet relation yielding `π (A₀ - 1) + 4 A₀^4 M / b`.
- `energyAlong`, `angMomAlong`, `deriv_energyAlong_eq_zero`, `deriv_angMomAlong_eq_zero`,
  `radial_null_geodesic_eq`, `orbital_eq_firstOrder`, `orbital_eq_secondOrder`: equatorial null
  geodesic conservation laws and orbital ODEs.
- `u₀_true`, `u₀_paper`, `δu_paper`, `δu_true`, `u_true`: perturbative null orbital analysis
  and corrected leading-order deflection shift.
-/

public section

open Asymptotics Bundle CovariantDerivative FiberBundle Filter Manifold MeasureTheory Set
open TauCeti TauCeti.Manifold TopologicalSpace
open scoped BigOperators ContDiff Interval Manifold Topology InnerProductSpace

noncomputable section

namespace Papers.arxiv_2504_04331

local instance instT2SpaceWithMetric {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hpos : ∀ i, ∀ x ∈ U, 0 < d i x) :
    T2Space (TauCeti.WithMetric (diagRiemannianMetric U d hd hpos)) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

local instance instT2SpaceWithMetricLgtOptical (A₀ mS mP : ℝ) :
    T2Space (TauCeti.WithMetric (lgtOpticalMetric A₀ mS mP)) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

section OpticalGaussianCurvature

/-- Diagonal coefficients `(F(r)⁻², r² / F(r))` of a 2D static spherically symmetric optical
metric. -/
def opticalDiag (F : ℝ → ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, x => ((F (x 0)) ^ 2)⁻¹
  | 1, x => (x 0) ^ 2 / F (x 0)

@[simp] theorem opticalDiag_zero (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    opticalDiag F 0 x = ((F (x 0)) ^ 2)⁻¹ := by rfl

@[simp] theorem opticalDiag_one (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    opticalDiag F 1 x = (x 0) ^ 2 / F (x 0) := by rfl

theorem opticalDiag_eq_lgtOpticalDiag (A₀ mS mP : ℝ) :
    opticalDiag (lgtLapse A₀ mS mP) = lgtOpticalDiag A₀ mS mP := by
  ext i x; fin_cases i <;> simp

private lemma fderiv_comp_coordProj {n : ℕ} {i : Fin n} {φ : ℝ → ℝ} {d : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : HasDerivAt φ d (x i)) (j : Fin n) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i)) x (coordBasis n j) =
      if j = i then d else 0 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i)) = φ ∘ coordProj n i := by
    funext y; simp
  have hφ' : HasDerivAt φ d (coordProj n i x) := by simpa [coordProj_apply] using hφ
  have hfd :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i)) (d • coordProj n i) x := by
    rw [heq]; exact hφ'.comp_hasFDerivAt x (coordProj n i).hasFDerivAt
  rw [hfd.fderiv]; simp [coordProj_apply, coordBasis_apply, eq_comm]

private lemma opticalDiag_fderiv {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : ℝ → ℝ} (hF : ∀ y ∈ U, ContDiffAt ℝ ∞ F (y 0))
    (hpos : ∀ y ∈ U, 0 < y 0 ∧ 0 < F (y 0)) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ U) :
    (∀ j : Fin 2, fderiv ℝ (opticalDiag F 0) y (coordBasis 2 j) =
      if j = 0 then -2 * deriv F (y 0) / (F (y 0)) ^ 3 else 0) ∧
    (∀ j : Fin 2, fderiv ℝ (opticalDiag F 1) y (coordBasis 2 j) =
      if j = 0 then (2 * y 0 * F (y 0) - (y 0) ^ 2 * deriv F (y 0)) / (F (y 0)) ^ 2 else 0) := by
  have hyF := (hF y hy).differentiableAt (by simp)
  have hFy : F (y 0) ≠ 0 := (hpos y hy).2.ne'
  have hd0 : HasDerivAt (fun r : ℝ ↦ ((F r) ^ 2)⁻¹) (-2 * deriv F (y 0) / (F (y 0)) ^ 3)
      (y 0) := by
    refine ((hyF.hasDerivAt.fun_pow 2).inv (pow_ne_zero 2 hFy)).congr_deriv ?_
    field_simp [hFy]; ring
  have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / F r)
      ((2 * y 0 * F (y 0) - (y 0) ^ 2 * deriv F (y 0)) / (F (y 0)) ^ 2) (y 0) := by
    refine ((hasDerivAt_pow 2 (y 0)).div hyF.hasDerivAt hFy).congr_deriv ?_; ring
  have hev0 : opticalDiag F 0 = fun z ↦ ((F (z 0)) ^ 2)⁻¹ := funext fun z ↦ by simp
  have hev1 : opticalDiag F 1 = fun z ↦ (z 0) ^ 2 / F (z 0) := funext fun z ↦ by simp
  exact ⟨fun j ↦ by rw [hev0]; exact fderiv_comp_coordProj hd0 j,
    fun j ↦ by rw [hev1]; exact fderiv_comp_coordProj hd1 j⟩

private lemma diagChristoffel_opticalDiag {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : ℝ → ℝ} (hF : ∀ y ∈ U, ContDiffAt ℝ ∞ F (y 0))
    (hpos : ∀ y ∈ U, 0 < y 0 ∧ 0 < F (y 0)) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ U) :
    diagChristoffel (opticalDiag F) y 1 0 0 = 0 ∧
    diagChristoffel (opticalDiag F) y 1 0 1 = (y 0)⁻¹ - deriv F (y 0) / (2 * F (y 0)) ∧
    diagChristoffel (opticalDiag F) y 0 1 1 = -(y 0 * F (y 0)) + (y 0) ^ 2 * deriv F (y 0) / 2 ∧
    diagChristoffel (opticalDiag F) y 0 0 0 = -(deriv F (y 0) / F (y 0)) ∧
    diagChristoffel (opticalDiag F) y 0 0 1 = 0 ∧
    diagChristoffel (opticalDiag F) y 1 1 1 = 0 := by
  have hr : y 0 ≠ 0 := (hpos y hy).1.ne'
  have hFy : F (y 0) ≠ 0 := (hpos y hy).2.ne'
  obtain ⟨hf0, hf1⟩ := opticalDiag_fderiv hF hpos hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [diagChristoffel_def]
  · simp [hf0]
  · simp only [Fin.isValue, hf1, ↓reduceIte, zero_ne_one, opticalDiag_one]
    field_simp [hr, hFy]; ring
  · simp only [Fin.isValue, hf1, ↓reduceIte, one_ne_zero, opticalDiag_zero]
    field_simp [hFy]; ring
  · simp only [Fin.isValue, hf0, ↓reduceIte, opticalDiag_zero]
    field_simp [hFy]; ring
  · simp [hf0]
  · simp [hf1]

private lemma diagRiem_opticalDiag_self {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (F : ℝ → ℝ) (x : U) (m c a : Fin 2) : diagRiem (opticalDiag F) x.1 m c a a = 0 := by
  rw [diagRiem_def, sub_self, zero_add]
  exact Finset.sum_eq_zero fun l _ ↦ sub_self _

/-- Gaussian optical curvature `K = R / 2` of the general 2D optical metric
`(F(r)⁻², r² / F(r))` equals `(1 / 2) * (F r * F'' r - (1 / 2) * (F' r) ^ 2)`. -/
theorem opticalMetric_gaussianCurvature
    (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 0))
    (hpos : ∀ x ∈ U, 0 < x 0 ∧ 0 < F (x 0))
    (hd : ∀ i, ContDiffOn ℝ ∞ (opticalDiag F i) U)
    (hd_pos : ∀ i, ∀ x ∈ U, 0 < opticalDiag F i x)
    (x : U) :
    (diagRiemannianMetric U (opticalDiag F) hd hd_pos).scalarCurvature x / 2 =
      (1 / 2) * (F (x.1 0) * deriv (deriv F) (x.1 0) -
        (1 / 2) * (deriv F (x.1 0)) ^ 2) := by
  rw [diagRiemannianMetric_scalarCurvature, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    diagRiem_opticalDiag_self, diagRiem_opticalDiag_self, zero_add, add_zero]
  have hxF : ContDiffAt ℝ ∞ F (x.1 0) := hF x.1 x.2
  have hxF_d1 : DifferentiableAt ℝ F (x.1 0) := hxF.differentiableAt (by simp)
  have hxF_d2 : DifferentiableAt ℝ (deriv F) (x.1 0) :=
    (hxF.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  have hr : x.1 0 ≠ 0 := (hpos x.1 x.2).1.ne'
  have hFx : F (x.1 0) ≠ 0 := (hpos x.1 x.2).2.ne'
  have hcont_F : ∀ᶠ y in nhds x.1, y ∈ U := U.isOpen.mem_nhds x.2
  have hfderiv_100 :
      fderiv ℝ (fun y ↦ diagChristoffel (opticalDiag F) y 1 0 0) x.1 (coordBasis 2 1) = 0 := by
    have hev : (fun y ↦ diagChristoffel (opticalDiag F) y 1 0 0) =ᶠ[nhds x.1]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hcont_F] with y hy; exact (diagChristoffel_opticalDiag hF hpos hy).1
    rw [hev.fderiv_eq]; simp
  have hfderiv_010 :
      fderiv ℝ (fun y ↦ diagChristoffel (opticalDiag F) y 0 1 0) x.1 (coordBasis 2 1) = 0 := by
    have hev : (fun y ↦ diagChristoffel (opticalDiag F) y 0 1 0) =ᶠ[nhds x.1]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hcont_F] with y hy
      rw [diagChristoffel_symm]; exact (diagChristoffel_opticalDiag hF hpos hy).2.2.2.2.1
    rw [hev.fderiv_eq]; simp
  have hfderiv_101 :
      fderiv ℝ (fun y ↦ diagChristoffel (opticalDiag F) y 1 0 1) x.1 (coordBasis 2 0) =
        -(x.1 0 ^ 2)⁻¹ -
          (deriv (deriv F) (x.1 0) * F (x.1 0) - (deriv F (x.1 0)) ^ 2) /
            (2 * (F (x.1 0)) ^ 2) := by
    have hd_psi : HasDerivAt (fun r ↦ r⁻¹ - deriv F r / (2 * F r))
        (-(x.1 0 ^ 2)⁻¹ -
          (deriv (deriv F) (x.1 0) * F (x.1 0) - (deriv F (x.1 0)) ^ 2) /
            (2 * (F (x.1 0)) ^ 2)) (x.1 0) := by
      refine ((hasDerivAt_inv hr).sub (hxF_d2.hasDerivAt.div (hxF_d1.hasDerivAt.const_mul 2)
        (mul_ne_zero two_ne_zero hFx))).congr_deriv ?_
      field_simp [hr, hFx]
    have hev : (fun y ↦ diagChristoffel (opticalDiag F) y 1 0 1) =ᶠ[nhds x.1]
        fun y ↦ (y 0)⁻¹ - deriv F (y 0) / (2 * F (y 0)) := by
      filter_upwards [hcont_F] with y hy; exact (diagChristoffel_opticalDiag hF hpos hy).2.1
    rw [hev.fderiv_eq, fderiv_comp_coordProj hd_psi 0]; simp
  have hfderiv_011 :
      fderiv ℝ (fun y ↦ diagChristoffel (opticalDiag F) y 0 1 1) x.1 (coordBasis 2 0) =
        -(F (x.1 0) + x.1 0 * deriv F (x.1 0)) +
          (2 * x.1 0 * deriv F (x.1 0) + (x.1 0) ^ 2 * deriv (deriv F) (x.1 0)) / 2 := by
    have hd_psi : HasDerivAt (fun r ↦ -(r * F r) + r ^ 2 * deriv F r / 2)
        (-(F (x.1 0) + x.1 0 * deriv F (x.1 0)) +
          (2 * x.1 0 * deriv F (x.1 0) + (x.1 0) ^ 2 * deriv (deriv F) (x.1 0)) / 2)
        (x.1 0) := by
      refine ((((hasDerivAt_id (x.1 0)).mul hxF_d1.hasDerivAt).neg).add
        (((hasDerivAt_pow 2 (x.1 0)).mul hxF_d2.hasDerivAt).div_const 2)).congr_deriv ?_
      simp [pow_one]
    have hev : (fun y ↦ diagChristoffel (opticalDiag F) y 0 1 1) =ᶠ[nhds x.1]
        fun y ↦ -(y 0 * F (y 0)) + (y 0) ^ 2 * deriv F (y 0) / 2 := by
      filter_upwards [hcont_F] with y hy; exact (diagChristoffel_opticalDiag hF hpos hy).2.2.1
    rw [hev.fderiv_eq, fderiv_comp_coordProj hd_psi 0]; simp
  obtain ⟨hΓ100, hΓ101, hΓ011, hΓ000, hΓ001, hΓ111⟩ := diagChristoffel_opticalDiag hF hpos x.2
  have hΓ110 : diagChristoffel (opticalDiag F) x.1 1 1 0 =
      (x.1 0)⁻¹ - deriv F (x.1 0) / (2 * F (x.1 0)) := by rw [diagChristoffel_symm]; exact hΓ101
  have hΓ010 : diagChristoffel (opticalDiag F) x.1 0 1 0 = 0 := by
    rw [diagChristoffel_symm]; exact hΓ001
  have hR1010 : diagRiem (opticalDiag F) x.1 1 0 1 0 =
      (F (x.1 0) * deriv (deriv F) (x.1 0) - (1 / 2) * (deriv F (x.1 0)) ^ 2) /
        (2 * (F (x.1 0)) ^ 2) := by
    rw [diagRiem_def, Fin.sum_univ_two, hfderiv_100, hfderiv_101,
      hΓ100, hΓ000, hΓ001, hΓ110, hΓ101, hΓ111]
    field_simp [hr, hFx]; ring
  have hR0101 : diagRiem (opticalDiag F) x.1 0 1 0 1 =
      ((x.1 0) ^ 2 / F (x.1 0)) *
        ((F (x.1 0) * deriv (deriv F) (x.1 0) - (1 / 2) * (deriv F (x.1 0)) ^ 2) / 2) := by
    rw [diagRiem_def, Fin.sum_univ_two, hfderiv_011, hfderiv_010,
      hΓ011, hΓ000, hΓ010, hΓ110, hΓ001, hΓ111]
    field_simp [hr, hFx]; ring
  rw [hR1010, hR0101, opticalDiag_zero, opticalDiag_one]
  field_simp [hr, hFx]; ring

/-- Gaussian optical curvature `K = R / 2` on `TauCeti.WithMetric` for the general 2D optical
metric `(F(r)⁻², r² / F(r))`. -/
theorem withMetric_opticalMetric_gaussianCurvature
    (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 0))
    (hpos : ∀ x ∈ U, 0 < x 0 ∧ 0 < F (x 0))
    (hd : ∀ i, ContDiffOn ℝ ∞ (opticalDiag F i) U)
    (hd_pos : ∀ i, ∀ x ∈ U, 0 < opticalDiag F i x)
    (y : TauCeti.WithMetric (diagRiemannianMetric U (opticalDiag F) hd hd_pos)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (TauCeti.WithMetric (diagRiemannianMetric U (opticalDiag F) hd hd_pos))).scalarCurvature y /
        2 =
      (1 / 2) * (F (y.ofWithMetric.1 0) * deriv (deriv F) (y.ofWithMetric.1 0) -
        (1 / 2) * (deriv F (y.ofWithMetric.1 0)) ^ 2) := by
  rw [withMetric_diagRiemannianMetric_scalarCurvature]
  simpa only [diagRiemannianMetric_scalarCurvature] using
    opticalMetric_gaussianCurvature U F hF hpos hd hd_pos y.ofWithMetric

/-- Explicit Gaussian optical curvature of the LGT optical metric. -/
def lgtGaussianCurvature (A₀ mS mP r : ℝ) : ℝ :=
  3 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4 * r ^ 4) -
    mS / (4 * Real.pi * A₀ ^ 2 * mP ^ 2 * r ^ 3)

theorem lgtGaussianCurvature_def (A₀ mS mP r : ℝ) :
    lgtGaussianCurvature A₀ mS mP r =
      3 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4 * r ^ 4) -
        mS / (4 * Real.pi * A₀ ^ 2 * mP ^ 2 * r ^ 3) := by rfl

theorem lgtGaussianCurvature_eq_mass (A₀ mS mP r : ℝ) (hmP : mP ≠ 0) :
    lgtGaussianCurvature A₀ mS mP r =
      3 * (lgtMass mS mP) ^ 2 / r ^ 4 - 2 * lgtMass mS mP / (A₀ ^ 2 * r ^ 3) := by
  rw [lgtGaussianCurvature_def, lgtMass_def]
  field_simp [Real.pi_ne_zero, hmP]; ring

/-- The Gaussian optical curvature `R / 2` of `lgtOpticalMetric A₀ mS mP` equals
`lgtGaussianCurvature A₀ mS mP r`. -/
theorem lgtOpticalMetric_gaussianCurvature {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0)
    (x : lgtOpticalDomain A₀ mS mP) :
    (lgtOpticalMetric A₀ mS mP).scalarCurvature x / 2 =
      lgtGaussianCurvature A₀ mS mP (x.1 0) := by
  have hF : ∀ y ∈ lgtOpticalDomain A₀ mS mP, ContDiffAt ℝ ∞ (lgtLapse A₀ mS mP) (y 0) :=
    fun y hy ↦ (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).contDiffAt
      (isOpen_Ioi.mem_nhds ((mem_lgtOpticalDomain_iff A₀ mS mP y).mp hy).1)
  have hpos : ∀ y ∈ lgtOpticalDomain A₀ mS mP, 0 < y 0 ∧ 0 < lgtLapse A₀ mS mP (y 0) :=
    fun y hy ↦ (mem_lgtOpticalDomain_iff A₀ mS mP y).mp hy
  have hd : ∀ i, ContDiffOn ℝ ∞ (opticalDiag (lgtLapse A₀ mS mP) i) (lgtOpticalDomain A₀ mS mP) :=
    fun i ↦ by rw [opticalDiag_eq_lgtOpticalDiag]; exact contDiffOn_lgtOpticalDiag A₀ mS mP i
  have hd_pos : ∀ i, ∀ y ∈ lgtOpticalDomain A₀ mS mP,
      0 < opticalDiag (lgtLapse A₀ mS mP) i y :=
    fun i y hy ↦ by rw [opticalDiag_eq_lgtOpticalDiag]; exact lgtOpticalDiag_pos A₀ mS mP i y hy
  have heq : lgtOpticalMetric A₀ mS mP =
      diagRiemannianMetric (lgtOpticalDomain A₀ mS mP) (opticalDiag (lgtLapse A₀ mS mP))
        hd hd_pos := by
    rw [lgtOpticalMetric_def]; congr 1; exact (opticalDiag_eq_lgtOpticalDiag A₀ mS mP).symm
  rw [heq, opticalMetric_gaussianCurvature _ _ hF hpos hd hd_pos x]
  have hr : x.1 0 ≠ 0 := ((mem_lgtOpticalDomain_iff A₀ mS mP x.1).mp x.2).1.ne'
  rw [lgtLapse_deriv A₀ mS mP hr, lgtLapse_deriv2 A₀ mS mP hr, lgtLapse_def,
    lgtGaussianCurvature_def]
  field_simp [hA, hmP, Real.pi_ne_zero, hr]; ring

/-- The Gaussian optical curvature on `TauCeti.WithMetric (lgtOpticalMetric A₀ mS mP)` equals
`lgtGaussianCurvature A₀ mS mP r`. -/
theorem withMetric_lgtOpticalMetric_gaussianCurvature {A₀ mS mP : ℝ}
    (hA : A₀ ≠ 0) (hmP : mP ≠ 0)
    (y : TauCeti.WithMetric (lgtOpticalMetric A₀ mS mP)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (TauCeti.WithMetric (lgtOpticalMetric A₀ mS mP))).scalarCurvature y / 2 =
      lgtGaussianCurvature A₀ mS mP (y.ofWithMetric.1 0) := by
  let gm := lgtOpticalMetric A₀ mS mP
  let _ : RiemannianBundle (fun x : lgtOpticalDomain A₀ mS mP ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) := ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun x : lgtOpticalDomain A₀ mS mP ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (WithMetric.ofWithMetric : WithMetric gm → _) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun z ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun z u v ↦ (WithMetric.inner_def z u v).symm }
  rw [← hiso.scalarCurvature_map y,
    ← Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      gm rfl y.ofWithMetric]
  exact lgtOpticalMetric_gaussianCurvature hA hmP y.ofWithMetric

end OpticalGaussianCurvature

section CircleGeodesicCurvature

/-- Coordinate circle `C_R(φ) = (R, φ)` in `lgtOpticalDomain A₀ mS mP`. -/
def opticalCircle {A₀ mS mP R : ℝ} (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R)
    (φ : ℝ) : lgtOpticalDomain A₀ mS mP :=
  ⟨WithLp.toLp 2 ![R, φ], (mem_lgtOpticalDomain_iff A₀ mS mP _).mpr ⟨hR, hfR⟩⟩

@[simp] theorem opticalCircle_coord0 {A₀ mS mP R : ℝ} (hR : 0 < R)
    (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) : ((opticalCircle hR hfR φ).1 0) = R := by rfl

@[simp] theorem opticalCircle_coord1 {A₀ mS mP R : ℝ} (hR : 0 < R)
    (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) : ((opticalCircle hR hfR φ).1 1) = φ := by rfl

/-- The coordinate circle `C_R` viewed in `TauCeti.WithMetric (lgtOpticalMetric A₀ mS mP)`. -/
def opticalCircleWithMetric {A₀ mS mP R : ℝ} (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R)
    (φ : ℝ) : TauCeti.WithMetric (lgtOpticalMetric A₀ mS mP) :=
  TauCeti.WithMetric.toWithMetric (lgtOpticalMetric A₀ mS mP) (opticalCircle hR hfR φ)

/-- Inward unit radial normal `n_R = -f(R) ∂_r` along `opticalCircleWithMetric`. -/
def opticalCircleInwardNormal {A₀ mS mP R : ℝ} (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R)
    (φ : ℝ) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircleWithMetric hR hfR φ) :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (TauCeti.WithMetric.toWithMetric (lgtOpticalMetric A₀ mS mP)) (opticalCircle hR hfR φ)
    (-(lgtLapse A₀ mS mP R) • coordVec (lgtOpticalDomain A₀ mS mP) 0 (opticalCircle hR hfR φ))

theorem opticalCircle_contMDiff {A₀ mS mP R : ℝ} (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (opticalCircle hR hfR) := by
  intro φ
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hval : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val ∘ opticalCircle hR hfR) := by
    rw [contMDiff_iff_contDiff]
    have heq : (Subtype.val ∘ opticalCircle hR hfR) =
        fun τ : ℝ ↦ R • coordBasis 2 0 + τ • coordBasis 2 1 := by
      funext τ; ext i; fin_cases i <;> simp [opticalCircle]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact hval φ

theorem opticalCircle_velocity {A₀ mS mP R : ℝ} (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R)
    (φ : ℝ) :
    curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircle hR hfR) φ =
      coordVec (lgtOpticalDomain A₀ mS mP) 1 (opticalCircle hR hfR φ) := by
  have hmd := (opticalCircle_contMDiff hR hfR).mdifferentiable (by simp) φ
  have hcomp : curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val ∘ opticalCircle hR hfR) Set.univ φ =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        Subtype.val (opticalCircle hR hfR φ)
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (opticalCircle hR hfR) Set.univ φ) :=
    curveVelocityWithin_map (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      uniqueDiffWithinAt_univ hmd.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ, curveVelocity_eq_deriv,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomp
  apply (openTangentEquiv (opticalCircle hR hfR φ)).injective
  rw [openTangentEquiv_coordVec, openTangentEquiv_apply, NormedSpace.fromTangentSpace_apply,
    ← hcomp]
  have heq : (Subtype.val ∘ opticalCircle hR hfR) =
      fun τ : ℝ ↦ R • coordBasis 2 0 + τ • coordBasis 2 1 := by
    funext τ; ext i; fin_cases i <;> simp [opticalCircle]
  have hline : HasDerivAt (Subtype.val ∘ opticalCircle hR hfR) (coordBasis 2 1) φ := by
    rw [heq]
    simpa using ((hasDerivAt_id φ).smul_const (coordBasis 2 1)).const_add (R • coordBasis 2 0)
  exact hline.deriv

private lemma mfderiv_ofWithMetric_curveVelocity_opticalCircle {A₀ mS mP R : ℝ}
    (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        WithMetric.ofWithMetric (opticalCircleWithMetric hR hfR φ)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircleWithMetric hR hfR) φ) =
      curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircle hR hfR) φ := by
  have hγw_c : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (opticalCircleWithMetric hR hfR) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := lgtOpticalMetric A₀ mS mP)).comp
      (opticalCircle_contMDiff hR hfR)
  have hmd := (hγw_c.mdifferentiable (by simp) φ).mdifferentiableWithinAt (s := Set.univ)
  have h1 := curveVelocityWithin_map (s := Set.univ)
    (TauCeti.WithMetric.contMDiff_ofWithMetric (g := lgtOpticalMetric A₀ mS mP)
      |>.mdifferentiableAt one_ne_zero) uniqueDiffWithinAt_univ hmd
  have hcomp : (WithMetric.ofWithMetric : WithMetric (lgtOpticalMetric A₀ mS mP) → _) ∘
      opticalCircleWithMetric hR hfR = opticalCircle hR hfR := rfl
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ, hcomp] at h1
  exact h1.symm

theorem norm_opticalCircleInwardNormal {A₀ mS mP R : ℝ} (hR : 0 < R)
    (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) :
    ‖opticalCircleInwardNormal hR hfR φ‖ = 1 := by
  have hsq : ‖opticalCircleInwardNormal hR hfR φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def]
    have hmfd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        WithMetric.ofWithMetric (opticalCircleWithMetric hR hfR φ)
        (opticalCircleInwardNormal hR hfR φ) =
        -(lgtLapse A₀ mS mP R) •
          coordVec (lgtOpticalDomain A₀ mS mP) 0 (opticalCircle hR hfR φ) :=
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric _ _
    have hof : (opticalCircleWithMetric hR hfR φ).ofWithMetric = opticalCircle hR hfR φ := rfl
    rw [hmfd, hof, lgtOpticalMetric_def, diagRiemannianMetric_inner]
    simp only [Fin.sum_univ_two, Fin.isValue, map_smul, PiLp.smul_apply, smul_eq_mul,
      openTangentEquiv_coordVec, coordBasis_apply, ↓reduceIte, mul_one, zero_ne_one, mul_zero,
      add_zero, lgtOpticalDiag_zero, opticalCircle_coord0]
    field_simp [hfR.ne']
  nlinarith [norm_nonneg (opticalCircleInwardNormal hR hfR φ)]

theorem inner_opticalCircleInwardNormal_curveVelocity {A₀ mS mP R : ℝ} (hR : 0 < R)
    (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) :
    inner ℝ (opticalCircleInwardNormal hR hfR φ)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircleWithMetric hR hfR) φ) = 0 := by
  rw [TauCeti.WithMetric.inner_def]
  have hmfd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      WithMetric.ofWithMetric (opticalCircleWithMetric hR hfR φ)
      (opticalCircleInwardNormal hR hfR φ) =
      -(lgtLapse A₀ mS mP R) •
        coordVec (lgtOpticalDomain A₀ mS mP) 0 (opticalCircle hR hfR φ) :=
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric _ _
  have hof : (opticalCircleWithMetric hR hfR φ).ofWithMetric = opticalCircle hR hfR φ := rfl
  rw [hmfd, mfderiv_ofWithMetric_curveVelocity_opticalCircle hR hfR φ, hof,
    opticalCircle_velocity, lgtOpticalMetric_def, diagRiemannianMetric_inner]
  simp

theorem norm_curveVelocity_opticalCircleWithMetric {A₀ mS mP R : ℝ} (hR : 0 < R)
    (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) :
    ‖curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircleWithMetric hR hfR) φ‖ =
      R / Real.sqrt (lgtLapse A₀ mS mP R) := by
  have hsq : ‖curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (opticalCircleWithMetric hR hfR) φ‖ ^ 2 = (R / Real.sqrt (lgtLapse A₀ mS mP R)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def]
    have hof : (opticalCircleWithMetric hR hfR φ).ofWithMetric = opticalCircle hR hfR φ := rfl
    rw [mfderiv_ofWithMetric_curveVelocity_opticalCircle hR hfR φ, hof, opticalCircle_velocity,
      lgtOpticalMetric_def, diagRiemannianMetric_inner]
    simp [div_pow, Real.sq_sqrt hfR.le]
  have hrhs : 0 ≤ R / Real.sqrt (lgtLapse A₀ mS mP R) :=
    div_nonneg hR.le (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg
    (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircleWithMetric hR hfR) φ)]

/-- Signed geodesic curvature of `C_R` relative to the inward unit radial normal in
`TauCeti.WithMetric (lgtOpticalMetric A₀ mS mP)`. -/
theorem geodesicCurvature_opticalCircleWithMetric {A₀ mS mP R : ℝ}
    (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) :
    TauCeti.Manifold.geodesicCurvature (opticalCircleWithMetric hR hfR)
        (opticalCircleInwardNormal hR hfR) φ =
      lgtLapse A₀ mS mP R / R - deriv (lgtLapse A₀ mS mP) R / 2 := by
  let gm := lgtOpticalMetric A₀ mS mP
  let γ := opticalCircle hR hfR
  let γw := opticalCircleWithMetric hR hfR
  let _ : RiemannianBundle (fun x : lgtOpticalDomain A₀ mS mP ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) := ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun x : lgtOpticalDomain A₀ mS mP ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (WithMetric.ofWithMetric : WithMetric gm → _) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun z ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun z u v ↦ (WithMetric.inner_def z u v).symm }
  let g := diagMetric (lgtOpticalDomain A₀ mS mP) (lgtOpticalDiag A₀ mS mP)
    (contDiffOn_lgtOpticalDiag A₀ mS mP) fun i y hy ↦ (lgtOpticalDiag_pos A₀ mS mP i y hy).ne'
  let covU := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (lgtOpticalDomain A₀ mS mP)
  have hg_inner : ∀ y (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y),
      g y u v = inner ℝ u v := fun y u v ↦ by
    change g y u v = gm.inner y u v
    dsimp only [gm]; rw [lgtOpticalMetric_def, diagRiemannianMetric_inner]
    exact diagMetric_apply _ _ _ _ y u v
  have hcovU : g.IsLeviCivitaConnection covU :=
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      hg_inner).mpr (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection _)
  have hγ_c2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 γ Set.univ :=
    ((opticalCircle_contMDiff hR hfR).of_le (by simp)).contMDiffOn
  have hγw_c2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 γw Set.univ :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hγ_c2
  have hacc : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      WithMetric.ofWithMetric (γw φ)
      (CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (WithMetric gm)) γw φ) =
      CovariantDerivative.acceleration covU γ φ := by
    have h1 := hiso.mfderiv_accelerationWithin uniqueDiffOn_univ hγw_c2 (mem_univ φ)
    have hcomp : (WithMetric.ofWithMetric : WithMetric gm → _) ∘ γw = γ := rfl
    rwa [hcomp, CovariantDerivative.accelerationWithin_univ,
      CovariantDerivative.accelerationWithin_univ] at h1
  have hn : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      WithMetric.ofWithMetric (γw φ) (opticalCircleInwardNormal hR hfR φ) =
      -(lgtLapse A₀ mS mP R) • coordVec (lgtOpticalDomain A₀ mS mP) 0 (γ φ) :=
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric _ _
  rw [TauCeti.Manifold.geodesicCurvature_def, ← real_inner_self_eq_norm_sq,
    WithMetric.inner_def (γw φ), WithMetric.inner_def (γw φ), hacc, hn,
    mfderiv_ofWithMetric_curveVelocity_opticalCircle hR hfR φ]
  change gm.inner (γ φ) (CovariantDerivative.acceleration covU γ φ)
      (-(lgtLapse A₀ mS mP R) • coordVec (lgtOpticalDomain A₀ mS mP) 0 (γ φ)) /
      gm.inner (γ φ) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ φ)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ φ) = _
  dsimp only [gm]
  rw [lgtOpticalMetric_def, diagRiemannianMetric_inner, diagRiemannianMetric_inner]
  have hd0 : deriv (fun τ : ℝ ↦ (opticalCircle hR hfR τ).1 0) = fun _ ↦ 0 := by funext τ; simp
  have hd1 : deriv (fun τ : ℝ ↦ (opticalCircle hR hfR τ).1 1) = fun _ ↦ 1 := by funext τ; simp
  have hdd0 : deriv (deriv (fun τ : ℝ ↦ (opticalCircle hR hfR τ).1 0)) φ = 0 := by rw [hd0]; simp
  have hdd1 : deriv (deriv (fun τ : ℝ ↦ (opticalCircle hR hfR τ).1 1)) φ = 0 := by rw [hd1]; simp
  have hF : ∀ y ∈ lgtOpticalDomain A₀ mS mP, ContDiffAt ℝ ∞ (lgtLapse A₀ mS mP) (y 0) :=
    fun y hy ↦ (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).contDiffAt
      (isOpen_Ioi.mem_nhds ((mem_lgtOpticalDomain_iff A₀ mS mP y).mp hy).1)
  have hpos : ∀ y ∈ lgtOpticalDomain A₀ mS mP, 0 < y 0 ∧ 0 < lgtLapse A₀ mS mP (y 0) :=
    fun y hy ↦ (mem_lgtOpticalDomain_iff A₀ mS mP y).mp hy
  have hΓ011 : diagChristoffel (lgtOpticalDiag A₀ mS mP) (opticalCircle hR hfR φ).1 0 1 1 =
      -(R * lgtLapse A₀ mS mP R) + R ^ 2 * deriv (lgtLapse A₀ mS mP) R / 2 := by
    rw [← opticalDiag_eq_lgtOpticalDiag]
    simpa using (diagChristoffel_opticalDiag hF hpos (opticalCircle hR hfR φ).2).2.2.1
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    diagMetric_acceleration_coord _ _ _ _ hcovU isOpen_univ hγ_c2 (mem_univ φ) 0,
    diagMetric_acceleration_coord _ _ _ _ hcovU isOpen_univ hγ_c2 (mem_univ φ) 1,
    opticalCircle_velocity]
  dsimp only [γ]
  rw [map_smul, openTangentEquiv_coordVec, openTangentEquiv_coordVec, hdd0, hdd1]
  simp only [Fin.isValue, lgtOpticalDiag_zero, lgtOpticalDiag_one, opticalCircle_coord0,
    PiLp.smul_apply, smul_eq_mul, coordBasis_apply, ↓reduceIte, mul_one, one_ne_zero,
    zero_ne_one, mul_zero, zero_add, add_zero]
  simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, zero_add, mul_one, hd0, hd1, hΓ011]
  field_simp [hfR.ne', hR.ne']; ring

theorem geodesicCurvature_opticalCircleWithMetric_eq {A₀ mS mP R : ℝ}
    (hA : A₀ ≠ 0) (hmP : mP ≠ 0) (hR : 0 < R) (hfR : 0 < lgtLapse A₀ mS mP R) (φ : ℝ) :
    TauCeti.Manifold.geodesicCurvature (opticalCircleWithMetric hR hfR)
        (opticalCircleInwardNormal hR hfR) φ =
      1 / (A₀ ^ 2 * R) - 3 * mS / (8 * Real.pi * mP ^ 2 * R ^ 2) := by
  rw [geodesicCurvature_opticalCircleWithMetric hR hfR φ,
    lgtLapse_deriv A₀ mS mP hR.ne', lgtLapse_def]
  field_simp [hA, hmP, Real.pi_ne_zero, hR.ne']; ring

/-- Geodesic curvature of the optical circle `C_R` as a function of `R`, evaluated via
`TauCeti.Manifold.geodesicCurvature` on the exterior domain and extended by `0`. -/
def lgtCircleKappa (A₀ mS mP R : ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < lgtLapse A₀ mS mP R then
    TauCeti.Manifold.geodesicCurvature (opticalCircleWithMetric h.1 h.2)
      (opticalCircleInwardNormal h.1 h.2) 0
  else 0

/-- Arc-length coordinate speed `dt / dφ = ‖C_R'(0)‖` of the optical circle `C_R`. -/
def lgtCircleSpeed (A₀ mS mP R : ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < lgtLapse A₀ mS mP R then
    ‖curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (opticalCircleWithMetric h.1 h.2) 0‖
  else 0

theorem eventually_mem_lgtOpticalDomain_circle {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ 0 < lgtLapse A₀ mS mP R := by
  obtain ⟨M₀, hM₀_pos, hM₀_hor⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ lgtHorizon A₀ mS mP < M₀ :=
    ⟨max 1 (lgtHorizon A₀ mS mP + 1), by positivity,
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩
  filter_upwards [Ioi_mem_atTop M₀] with R hR
  have hR_pos : 0 < R := hM₀_pos.trans hR
  exact ⟨hR_pos, (lgtLapse_pos_iff hA hmP hR_pos).mpr (hM₀_hor.trans hR)⟩

theorem tendsto_mul_lgtCircleKappa {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0) :
    Tendsto (fun R : ℝ ↦ R * lgtCircleKappa A₀ mS mP R) atTop (nhds (1 / A₀ ^ 2)) := by
  have hlim : Tendsto (fun R : ℝ ↦ 1 / A₀ ^ 2 - 3 * mS / (8 * Real.pi * mP ^ 2 * R))
      atTop (nhds (1 / A₀ ^ 2)) := by
    have h0 := (tendsto_const_nhds (x := 3 * mS / (8 * Real.pi * mP ^ 2))).mul
      tendsto_inv_atTop_zero
    rw [mul_zero] at h0
    have heq : (fun R : ℝ ↦ 1 / A₀ ^ 2 - 3 * mS / (8 * Real.pi * mP ^ 2 * R)) =
        fun R : ℝ ↦ 1 / A₀ ^ 2 - (3 * mS / (8 * Real.pi * mP ^ 2)) * R⁻¹ := by funext R; ring
    rw [heq]
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / A₀ ^ 2)).sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_lgtOpticalDomain_circle (mS := mS) hA hmP] with R hR
  simp only [lgtCircleKappa, hR.1, hR.2, and_self, ↓reduceDIte,
    geodesicCurvature_opticalCircleWithMetric_eq hA hmP hR.1 hR.2]
  field_simp [hR.1.ne']

theorem tendsto_lgtCircleSpeed_div {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmP : mP ≠ 0) :
    Tendsto (fun R : ℝ ↦ lgtCircleSpeed A₀ mS mP R / R) atTop (nhds A₀) := by
  have hf_lim : Tendsto (lgtLapse A₀ mS mP) atTop (nhds (1 / A₀ ^ 2)) := by
    have h0 := (tendsto_const_nhds (x := mS / (4 * Real.pi * mP ^ 2))).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h0
    have heq : lgtLapse A₀ mS mP =
        fun R : ℝ ↦ 1 / A₀ ^ 2 - (mS / (4 * Real.pi * mP ^ 2)) * R⁻¹ := by
      funext R; rw [lgtLapse_def]; ring
    rw [heq]
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / A₀ ^ 2)).sub h0
  have hsqrt : Tendsto (fun R : ℝ ↦ Real.sqrt (lgtLapse A₀ mS mP R)) atTop (nhds (1 / A₀)) := by
    have h := (Real.continuous_sqrt.continuousAt).tendsto.comp hf_lim
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hA.le] at h
  have hinv := hsqrt.inv₀ (one_div_ne_zero hA.ne')
  rw [one_div, inv_inv] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_mem_lgtOpticalDomain_circle (mS := mS) hA.ne' hmP] with R hR
  simp only [lgtCircleSpeed, hR.1, hR.2, and_self, ↓reduceDIte,
    norm_curveVelocity_opticalCircleWithMetric hR.1 hR.2]
  field_simp [hR.1.ne']

theorem tendsto_lgtCircleKappa_mul_speed {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmP : mP ≠ 0) :
    Tendsto (fun R : ℝ ↦ lgtCircleKappa A₀ mS mP R * lgtCircleSpeed A₀ mS mP R)
      atTop (nhds (1 / A₀)) := by
  have hprod := (tendsto_mul_lgtCircleKappa (A₀ := A₀) (mS := mS) (mP := mP) hA.ne' hmP).mul
    (tendsto_lgtCircleSpeed_div (A₀ := A₀) (mS := mS) (mP := mP) hA hmP)
  rw [(show (1 / A₀ ^ 2) * A₀ = 1 / A₀ by field_simp [hA.ne'])] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_mem_lgtOpticalDomain_circle (mS := mS) hA.ne' hmP] with R hR
  field_simp [hR.1.ne']

/-- Counterexample for the large-`R` circle limits (`A₀ = 2, mS = 8 π, mP = 1`):
`R κ(C_R) → 1/4 ≠ 1`, `(dt / dφ) / R → 2 ≠ 1`, and `κ(C_R) (dt / dφ) → 1/2 ≠ 1`. -/
theorem erratum2a_circle_limits_counterexample :
    ¬ Tendsto (fun R : ℝ ↦ R * lgtCircleKappa 2 (8 * Real.pi) 1 R) atTop (nhds 1) ∧
    ¬ Tendsto (fun R : ℝ ↦ lgtCircleSpeed 2 (8 * Real.pi) 1 R / R) atTop (nhds 1) ∧
    ¬ Tendsto (fun R : ℝ ↦ lgtCircleKappa 2 (8 * Real.pi) 1 R *
      lgtCircleSpeed 2 (8 * Real.pi) 1 R) atTop (nhds 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := tendsto_nhds_unique h (tendsto_mul_lgtCircleKappa (by norm_num) one_ne_zero)
    norm_num at this
  · have := tendsto_nhds_unique h (tendsto_lgtCircleSpeed_div (by norm_num) one_ne_zero)
    norm_num at this
  · have := tendsto_nhds_unique h (tendsto_lgtCircleKappa_mul_speed (by norm_num) one_ne_zero)
    norm_num at this

end CircleGeodesicCurvature

section AreaElementAndDeflectionIntegrals

/-- Large-`r` expansion of the optical surface area element `r / f(r)^(3/2)`. -/
theorem opticalAreaElement_isBigO {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmP : mP ≠ 0) :
    (fun r : ℝ ↦ r / (lgtLapse A₀ mS mP r) ^ ((3 : ℝ) / 2) -
      (3 * A₀ ^ 5 * mS / (8 * Real.pi * mP ^ 2) + A₀ ^ 3 * r)) =O[atTop]
      (fun r : ℝ ↦ r⁻¹) := by
  let c : ℝ := mS / (4 * Real.pi * mP ^ 2)
  let C : ℝ := A₀ ^ 3 * (A₀ ^ 2 * c) ^ 2 * (16 * Real.sqrt 2)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ici_mem_atTop (max 1 (2 * (A₀ ^ 2 * |c|)))] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)
  let u : ℝ := A₀ ^ 2 * c / r
  have hu_abs : |u| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hA, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    linarith [le_trans (le_max_right (1 : ℝ) (2 * (A₀ ^ 2 * |c|))) hr]
  obtain ⟨hu_ge, hu_le⟩ := abs_le.mp hu_abs
  have h1u_pos : 0 < 1 - u := by linarith
  have hf_eq : lgtLapse A₀ mS mP r = (1 - u) / A₀ ^ 2 := by
    rw [lgtLapse_def]; simp only [u, c]; field_simp [hA.ne', hr_pos.ne']
  let y : ℝ := Real.sqrt (1 - u)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr h1u_pos
  have hy_sq : y ^ 2 = 1 - u := Real.sq_sqrt h1u_pos.le
  have hy_inv_sq : y⁻¹ ^ 2 ≤ 2 := by
    rw [inv_pow]; exact (inv_le_comm₀ (pow_pos hy_pos 2) (by positivity)).mpr (by linarith)
  have hrpow : (lgtLapse A₀ mS mP r) ^ ((3 : ℝ) / 2) = y ^ 3 / A₀ ^ 3 := by
    rw [hf_eq, Real.div_rpow h1u_pos.le (sq_nonneg A₀),
      show (1 - u) ^ ((3 : ℝ) / 2) = y ^ 3 by
        rw [show ((3 : ℝ) / 2) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num, mul_comm,
          Real.rpow_mul h1u_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast],
      show (A₀ ^ 2) ^ ((3 : ℝ) / 2) = A₀ ^ 3 by
        rw [← Real.rpow_natCast A₀ 2, ← Real.rpow_mul hA.le]; norm_num]
  have hdiff_eq : r / (lgtLapse A₀ mS mP r) ^ ((3 : ℝ) / 2) -
      (3 * A₀ ^ 5 * mS / (8 * Real.pi * mP ^ 2) + A₀ ^ 3 * r) =
      A₀ ^ 3 * r * (y ^ 3)⁻¹ * (1 - (1 + 3 / 2 * u) * y ^ 3) := by
    rw [hrpow]; simp only [u, c]
    field_simp [hA.ne', hr_pos.ne', hy_pos.ne', Real.pi_ne_zero, hmP]; ring
  have hden_ge : 1 ≤ 1 + (1 + 3 / 2 * u) * y ^ 3 := by
    linarith [mul_nonneg (show 0 ≤ 1 + 3 / 2 * u by linarith) (pow_nonneg hy_pos.le 3)]
  have hnum_alg : 1 - ((1 + 3 / 2 * u) * y ^ 3) ^ 2 =
      u ^ 2 * (15 / 4 - 5 / 4 * u - 15 / 4 * u ^ 2 + 9 / 4 * u ^ 3) := by
    have hy6 : (y ^ 3) ^ 2 = (1 - u) ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, hy_sq]
    rw [mul_pow, hy6]; ring
  have hpoly_bound : |15 / 4 - 5 / 4 * u - 15 / 4 * u ^ 2 + 9 / 4 * u ^ 3| ≤ 8 := by
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hu3 : -(1 / 8 : ℝ) ≤ u ^ 3 ∧ u ^ 3 ≤ 1 / 8 := abs_le.mp <| by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg u) hu_abs 3).trans (by norm_num)
    rw [abs_le]; constructor <;> linarith [sq_nonneg u]
  have h1m_bound : |1 - (1 + 3 / 2 * u) * y ^ 3| ≤ 8 * u ^ 2 := by
    have hden_pos : 0 < 1 + (1 + 3 / 2 * u) * y ^ 3 := by linarith
    rw [eq_div_of_mul_eq hden_pos.ne' (show (1 - (1 + 3 / 2 * u) * y ^ 3) *
        (1 + (1 + 3 / 2 * u) * y ^ 3) = 1 - ((1 + 3 / 2 * u) * y ^ 3) ^ 2 by ring),
      abs_div, abs_of_pos hden_pos, hnum_alg, abs_mul, abs_pow, sq_abs]
    calc (u ^ 2 * |15 / 4 - 5 / 4 * u - 15 / 4 * u ^ 2 + 9 / 4 * u ^ 3|) /
          (1 + (1 + 3 / 2 * u) * y ^ 3)
        ≤ (u ^ 2 * 8) / 1 := by gcongr
      _ = 8 * u ^ 2 := by ring
  have hy3_bound : (y ^ 3)⁻¹ ≤ 2 * Real.sqrt 2 := by
    have hinv_le : y⁻¹ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hy_pos.le), inv_pow]
      exact Real.sqrt_le_sqrt (by rw [← inv_pow]; exact hy_inv_sq)
    have hpow : (y⁻¹) ^ 3 ≤ (Real.sqrt 2) ^ 3 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hy_pos.le) hinv_le 3
    have hsq2 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [inv_pow] at hpow; linarith
  rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
  calc |A₀ ^ 3 * r * (y ^ 3)⁻¹ * (1 - (1 + 3 / 2 * u) * y ^ 3)|
      = A₀ ^ 3 * r * (y ^ 3)⁻¹ * |1 - (1 + 3 / 2 * u) * y ^ 3| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hA 3), abs_of_pos hr_pos,
          abs_of_pos (inv_pos.mpr (pow_pos hy_pos 3))]
    _ ≤ A₀ ^ 3 * r * (2 * Real.sqrt 2) * (8 * u ^ 2) := by gcongr
    _ = C * r⁻¹ := by
        simp only [C, u]; field_simp [hr_pos.ne']; ring

/-- Exact algebraic decomposition of the truncated Gauss–Bonnet integrand
`-(K_LGT(r) * (3 A₀^5 m_S / (8 π m_P^2) + A₀^3 r))` into `O(1/r²)`, `O(1/r³)`, and
`O(1/r⁴)` terms. -/
theorem paper_truncated_integrand_eq (A₀ mS mP r : ℝ) (hr : r ≠ 0) :
    -(lgtGaussianCurvature A₀ mS mP r * (3 * A₀ ^ 5 * mS / (8 * Real.pi * mP ^ 2) + A₀ ^ 3 * r)) =
      (A₀ * mS / (4 * Real.pi * mP ^ 2)) * r ^ (-2 : ℤ) +
        (3 * A₀ ^ 3 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4)) * r ^ (-3 : ℤ) -
        (9 * A₀ ^ 5 * mS ^ 3 / (512 * Real.pi ^ 3 * mP ^ 6)) * r ^ (-4 : ℤ) := by
  rw [lgtGaussianCurvature_def]
  by_cases hA : A₀ = 0; · subst hA; simp
  by_cases hmP : mP = 0; · subst hmP; simp
  simp only [zpow_neg]; field_simp [hr, hA, hmP, Real.pi_ne_zero]; ring

private lemma zpow_neg_succ_integrable_and_integral {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ r ^ (-(k + 1 : ℤ))) (Ioi a) ∧
      ∫ r : ℝ in Ioi a, r ^ (-(k + 1 : ℤ)) = (a ^ k)⁻¹ / k := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun r : ℝ ↦ -(r ^ (-(k : ℤ))) / k)
      (x ^ (-(k + 1 : ℤ))) x := fun x hx ↦ by
    refine ((hasDerivAt_zpow (-(k : ℤ)) x
      (Or.inl (lt_of_lt_of_le ha hx).ne')).neg.div_const (k : ℝ)).congr_deriv ?_
    rw [show -(k : ℤ) - 1 = -(k + 1 : ℤ) by omega]; push_cast; field_simp [hk_ne]
  have hpos : ∀ x ∈ Ioi a, 0 ≤ x ^ (-(k + 1 : ℤ)) := fun x hx ↦
    zpow_nonneg (lt_of_lt_of_le ha hx.out.le).le _
  have htend : Tendsto (fun r : ℝ ↦ -(r ^ (-(k : ℤ))) / k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
    rw [show (fun r : ℝ ↦ -(r ^ (-(k : ℤ))) / k) = fun r : ℝ ↦ -((r ^ k)⁻¹) / k by
      funext r; simp]
    simpa only [neg_zero, zero_div] using h0.neg.div_const (k : ℝ)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
  simp only [zpow_neg, zpow_natCast]; ring

private lemma integral_Ioi_zpow_neg_two {a : ℝ} (ha : 0 < a) :
    ∫ r : ℝ in Ioi a, r ^ (-2 : ℤ) = a⁻¹ := by
  simpa using (zpow_neg_succ_integrable_and_integral ha 1 (by norm_num)).2

private lemma integral_Ioi_zpow_neg_three {a : ℝ} (ha : 0 < a) :
    ∫ r : ℝ in Ioi a, r ^ (-3 : ℤ) = (a ^ 2)⁻¹ / 2 := by
  simpa using (zpow_neg_succ_integrable_and_integral ha 2 (by norm_num)).2

private lemma ae_mem_Ioo_of_uIoc {b : ℝ} (hb : 0 < b) :
    ∀ᵐ φ : ℝ, φ ∈ Ι (0 : ℝ) b → φ ∈ Ioo 0 b := by
  filter_upwards [ae_iff.mpr (by simp : volume {φ : ℝ | ¬φ ≠ b} = 0)] with φ hne hmem
  rw [uIoc_of_le hb.le] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩

/-- Paper's truncated `O(1/r²) + O(1/r³)` weak-deflection integral over `r ∈ (b / sin φ, ∞)` and
`φ ∈ [0, π]`. -/
theorem paper_weakDeflection_truncated_integral {A₀ mS mP b : ℝ} (hb : 0 < b) :
    (∫ φ in (0 : ℝ)..Real.pi,
      ∫ r in Ioi (b / Real.sin φ),
        ((A₀ * mS / (4 * Real.pi * mP ^ 2)) * r ^ (-2 : ℤ) +
          (3 * A₀ ^ 3 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4)) * r ^ (-3 : ℤ))) =
      A₀ * mS / (2 * Real.pi * b * mP ^ 2) +
        3 * A₀ ^ 3 * mS ^ 2 / (256 * Real.pi * b ^ 2 * mP ^ 4) := by
  let c₁ : ℝ := A₀ * mS / (4 * Real.pi * mP ^ 2)
  let c₂ : ℝ := 3 * A₀ ^ 3 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4)
  have hae : ∀ᵐ φ : ℝ, φ ∈ Ι (0 : ℝ) Real.pi →
      (∫ r in Ioi (b / Real.sin φ), (c₁ * r ^ (-2 : ℤ) + c₂ * r ^ (-3 : ℤ))) =
        c₁ * (Real.sin φ / b) + c₂ * ((Real.sin φ) ^ 2 / (2 * b ^ 2)) := by
    filter_upwards [ae_mem_Ioo_of_uIoc Real.pi_pos] with φ hmem hφ_uIoc
    have hφ := hmem hφ_uIoc
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have ha : 0 < b / Real.sin φ := div_pos hb hsin
    have hint1 : IntegrableOn (fun r : ℝ ↦ c₁ * r ^ (-2 : ℤ)) (Ioi (b / Real.sin φ)) :=
      (zpow_neg_succ_integrable_and_integral ha 1 (by norm_num)).1.const_mul c₁
    have hint2 : IntegrableOn (fun r : ℝ ↦ c₂ * r ^ (-3 : ℤ)) (Ioi (b / Real.sin φ)) :=
      (zpow_neg_succ_integrable_and_integral ha 2 (by norm_num)).1.const_mul c₂
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_Ioi_zpow_neg_two ha, integral_Ioi_zpow_neg_three ha]
    field_simp [hb.ne', hsin.ne']
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
    show (fun φ : ℝ ↦ c₁ * (Real.sin φ / b)) = fun φ ↦ (c₁ / b) * Real.sin φ by funext φ; ring,
    show (fun φ : ℝ ↦ c₂ * ((Real.sin φ) ^ 2 / (2 * b ^ 2))) =
      fun φ ↦ (c₂ / (2 * b ^ 2)) * (Real.sin φ) ^ 2 by funext φ; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin, integral_sin_sq]
  simp only [Real.cos_zero, Real.cos_pi, Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, c₁, c₂]
  field_simp [hb.ne', Real.pi_ne_zero]; ring

theorem paper_weakDeflection_truncated_integral_eq_mass {A₀ mS mP b : ℝ}
    (hmP : mP ≠ 0) (hb : 0 < b) :
    (∫ φ in (0 : ℝ)..Real.pi,
      ∫ r in Ioi (b / Real.sin φ),
        ((A₀ * mS / (4 * Real.pi * mP ^ 2)) * r ^ (-2 : ℤ) +
          (3 * A₀ ^ 3 * mS ^ 2 / (64 * Real.pi ^ 2 * mP ^ 4)) * r ^ (-3 : ℤ))) =
      4 * A₀ * lgtMass mS mP / b +
        3 * Real.pi * A₀ ^ 3 * (lgtMass mS mP) ^ 2 / (4 * b ^ 2) := by
  rw [paper_weakDeflection_truncated_integral hb, lgtMass_def]
  field_simp [hb.ne', hmP, Real.pi_ne_zero]; ring

/-- Corrected leading-order Gauss–Bonnet bulk integral using the true unperturbed trajectory
`r₀(φ) = b / (A₀ sin(φ / A₀))` over `φ ∈ [0, π A₀]`. -/
theorem lgt_corrected_gaussBonnet_bulk_integral {A₀ mS mP b : ℝ}
    (hA : 0 < A₀) (hb : 0 < b) (hmP : mP ≠ 0) :
    (∫ φ in (0 : ℝ)..(Real.pi * A₀),
      ∫ r in Ioi (b / (A₀ * Real.sin (φ / A₀))),
        (-(-mS / (4 * Real.pi * A₀ ^ 2 * mP ^ 2 * r ^ 3) * (A₀ ^ 3 * r)))) =
      4 * A₀ ^ 3 * lgtMass mS mP / b := by
  let c : ℝ := A₀ * mS / (4 * Real.pi * mP ^ 2)
  have hintegrand (r : ℝ) :
      -(-mS / (4 * Real.pi * A₀ ^ 2 * mP ^ 2 * r ^ 3) * (A₀ ^ 3 * r)) = c * r ^ (-2 : ℤ) := by
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [c, zpow_neg]; field_simp [hr, hA.ne', hmP, Real.pi_ne_zero]
  simp_rw [hintegrand]
  have hae : ∀ᵐ φ : ℝ, φ ∈ Ι (0 : ℝ) (Real.pi * A₀) →
      (∫ r in Ioi (b / (A₀ * Real.sin (φ / A₀))), c * r ^ (-2 : ℤ)) =
        c * (A₀ * Real.sin (φ / A₀) / b) := by
    filter_upwards [ae_mem_Ioo_of_uIoc (mul_pos Real.pi_pos hA)] with φ hmem hφ_uIoc
    have hφ := hmem hφ_uIoc
    have hsin : 0 < Real.sin (φ / A₀) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos hφ.1 hA) ((div_lt_iff₀ hA).mpr hφ.2)
    rw [integral_const_mul, integral_Ioi_zpow_neg_two (div_pos hb (mul_pos hA hsin))]
    field_simp [hb.ne', hA.ne', hsin.ne']
  rw [intervalIntegral.integral_congr_ae hae,
    show (fun φ : ℝ ↦ c * (A₀ * Real.sin (φ / A₀) / b)) =
      fun φ ↦ (c * A₀ / b) * Real.sin (φ / A₀) by funext φ; ring,
    intervalIntegral.integral_const_mul]
  have hsin_int : (∫ φ in (0 : ℝ)..(Real.pi * A₀), Real.sin (φ / A₀)) = 2 * A₀ := by
    have hcomp_div := intervalIntegral.integral_comp_div Real.sin hA.ne'
      (a := 0) (b := Real.pi * A₀)
    simp only [zero_div, mul_div_cancel_right₀ _ hA.ne', integral_sin, Real.cos_zero,
      Real.cos_pi, smul_eq_mul] at hcomp_div
    linarith
  rw [hsin_int]; simp only [c, lgtMass_def]
  field_simp [hb.ne', hA.ne', hmP, Real.pi_ne_zero]; ring

/-- Corrected asymptotic Gauss–Bonnet deflection formula using `κ(C_R) dt / dφ → 1 / A₀`:
`π + ∫_0^(π + α) (1 / A₀) dφ - bulkIntegral = 2 π` yields
`α = π (A₀ - 1) + 4 A₀^4 M / b`. -/
theorem lgt_corrected_gaussBonnet_deflection_iff {A₀ mS mP b α : ℝ}
    (hA : 0 < A₀) (hb : 0 < b) (hmP : mP ≠ 0) :
    Real.pi + (∫ _ in (0 : ℝ)..(Real.pi + α), (1 / A₀)) -
      (∫ φ in (0 : ℝ)..(Real.pi * A₀),
        ∫ r in Ioi (b / (A₀ * Real.sin (φ / A₀))),
          (-(-mS / (4 * Real.pi * A₀ ^ 2 * mP ^ 2 * r ^ 3) * (A₀ ^ 3 * r)))) = 2 * Real.pi ↔
      α = Real.pi * (A₀ - 1) + 4 * A₀ ^ 4 * lgtMass mS mP / b := by
  rw [lgt_corrected_gaussBonnet_bulk_integral hA hb hmP, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  constructor
  · intro h
    have h' := congrArg (fun z ↦ A₀ * z) (show (Real.pi + α) * (1 / A₀) =
      Real.pi + 4 * A₀ ^ 3 * lgtMass mS mP / b by linarith)
    field_simp [hA.ne'] at h' ⊢; linarith
  · intro h; subst h; field_simp [hA.ne', hb.ne']; ring

end AreaElementAndDeflectionIntegrals

section EquatorialNullGeodesics

/-- Energy `E = f(r(λ)) t'(λ)` along a curve in `lgtDomain4D A₀ mS mP`. -/
def energyAlong (A₀ mS mP : ℝ) (γ : ℝ → lgtDomain4D A₀ mS mP) (t : ℝ) : ℝ :=
  lgtLapse A₀ mS mP ((γ t).1 1) * deriv (fun τ : ℝ ↦ (γ τ).1 0) t

theorem energyAlong_def (A₀ mS mP : ℝ) (γ : ℝ → lgtDomain4D A₀ mS mP) (t : ℝ) :
    energyAlong A₀ mS mP γ t =
      lgtLapse A₀ mS mP ((γ t).1 1) * deriv (fun τ : ℝ ↦ (γ τ).1 0) t := by rfl

/-- Angular momentum `L = r(λ)^2 φ'(λ)` along a curve in `lgtDomain4D A₀ mS mP`. -/
def angMomAlong {A₀ mS mP : ℝ} (γ : ℝ → lgtDomain4D A₀ mS mP) (t : ℝ) : ℝ :=
  ((γ t).1 1) ^ 2 * deriv (fun τ : ℝ ↦ (γ τ).1 3) t

theorem angMomAlong_def {A₀ mS mP : ℝ} (γ : ℝ → lgtDomain4D A₀ mS mP) (t : ℝ) :
    angMomAlong γ t = ((γ t).1 1) ^ 2 * deriv (fun τ : ℝ ↦ (γ τ).1 3) t := by rfl

private lemma lgtDiag4D_fderiv {A₀ mS mP : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ lgtDomain4D A₀ mS mP) :
    (∀ j : Fin 4, fderiv ℝ (lgtDiag4D A₀ mS mP 0) x (coordBasis 4 j) =
      if j = 1 then -deriv (lgtLapse A₀ mS mP) (x 1) else 0) ∧
    (∀ j : Fin 4, fderiv ℝ (lgtDiag4D A₀ mS mP 1) x (coordBasis 4 j) =
      if j = 1 then -deriv (lgtLapse A₀ mS mP) (x 1) / (lgtLapse A₀ mS mP (x 1)) ^ 2 else 0) ∧
    (∀ j : Fin 4, fderiv ℝ (lgtDiag4D A₀ mS mP 2) x (coordBasis 4 j) =
      if j = 1 then 2 * x 1 else 0) ∧
    (∀ j : Fin 4, fderiv ℝ (lgtDiag4D A₀ mS mP 3) x (coordBasis 4 j) =
      if j = 1 then 2 * x 1 * (Real.sin (x 2)) ^ 2
      else if j = 2 then (x 1) ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0) := by
  have hx_mem := (mem_lgtDomain4D_iff A₀ mS mP x).mp hx
  have hf : lgtLapse A₀ mS mP (x 1) ≠ 0 := hx_mem.2.1
  have hd_f : DifferentiableAt ℝ (lgtLapse A₀ mS mP) (x 1) :=
    ((contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ h ↦ ne_of_gt h).contDiffAt
      (isOpen_Ioi.mem_nhds hx_mem.1)).differentiableAt (by simp)
  have h3_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1) ^ 2 * (Real.sin (y 2)) ^ 2)
      ((2 * x 1 * (Real.sin (x 2)) ^ 2) • coordProj 4 1 +
        ((x 1) ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2))) • coordProj 4 2) x := by
    have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1) ^ 2)
        ((2 * x 1) • coordProj 4 1) x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1) ^ 2) =
          (fun r : ℝ ↦ r ^ 2) ∘ coordProj 4 1 by funext y; simp]
      refine ((hasDerivAt_pow 2 (coordProj 4 1 x)).comp_hasFDerivAt x
        (coordProj 4 1).hasFDerivAt).congr_fderiv ?_
      ext v; simp [coordProj_apply, pow_one]
    have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (Real.sin (y 2)) ^ 2)
        ((2 * Real.sin (x 2) * Real.cos (x 2)) • coordProj 4 2) x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦ (Real.sin (y 2)) ^ 2) =
          (fun t : ℝ ↦ (Real.sin t) ^ 2) ∘ coordProj 4 2 by funext y; simp]
      refine (((Real.hasDerivAt_sin (coordProj 4 2 x)).fun_pow 2).comp_hasFDerivAt x
        (coordProj 4 2).hasFDerivAt).congr_fderiv ?_
      ext v; simp [coordProj_apply, pow_one]
    refine (ha.mul hb).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, coordProj_apply]; ring
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [show lgtDiag4D A₀ mS mP 0 = fun y ↦ -lgtLapse A₀ mS mP (y 1) by funext y; simp]
    exact fderiv_comp_coordProj hd_f.hasDerivAt.neg j
  · rw [show lgtDiag4D A₀ mS mP 1 = fun y ↦ (lgtLapse A₀ mS mP (y 1))⁻¹ by funext y; simp]
    exact fderiv_comp_coordProj ((hd_f.hasDerivAt.inv hf).congr_deriv (by rw [neg_div])) j
  · rw [show lgtDiag4D A₀ mS mP 2 = fun y ↦ (y 1) ^ 2 by funext y; simp]
    exact fderiv_comp_coordProj ((hasDerivAt_pow 2 (x 1)).congr_deriv (by simp)) j
  · rw [show lgtDiag4D A₀ mS mP 3 = fun y ↦ (y 1) ^ 2 * (Real.sin (y 2)) ^ 2 by funext y; simp,
      h3_fd.fderiv]
    fin_cases j <;> simp [coordProj_apply, coordBasis_apply]

private lemma contDiffAt_coord_of_contMDiffOn {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 γ s)
    {t : ℝ} (ht : t ∈ s) (i : Fin n) : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (γ τ).1 i) t := by
  have hγc : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (γ τ).1) t :=
    contMDiffAt_iff_contDiffAt.mp
      (contMDiff_subtype_val.contMDiffAt.comp t (hγ.contMDiffAt (hs.mem_nhds ht)))
  simpa only [Function.comp_def, coordProj_apply] using
    (coordProj n i).contDiff.contDiffAt.comp t hγc

/-- Conservation of energy along any geodesic of `lgtMetric4D`: `d/dλ (f(r(λ)) t'(λ)) = 0`. -/
theorem deriv_energyAlong_eq_zero {A₀ mS mP : ℝ} {γ : ℝ → lgtDomain4D A₀ mS mP} {s : Set ℝ}
    (hs : IsOpen s) (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (energyAlong A₀ mS mP γ) 0 t ∧ deriv (energyAlong A₀ mS mP γ) t = 0 := by
  rw [lgtMetric4D_def, diagMetric_isPseudoGeodesicCurveOn_iff_of_isOpen _ _ _ _ hs] at hγ
  have hcoord0 := hγ.2 t ht 0
  have ht_cd := contDiffAt_coord_of_contMDiffOn hs hγ.1 ht 0
  have hr_cd := contDiffAt_coord_of_contMDiffOn hs hγ.1 ht 1
  obtain ⟨hr_pos, hf_ne, _⟩ := (mem_lgtDomain4D_iff A₀ mS mP (γ t).1).mp (γ t).2
  have hf_cd : ContDiffAt ℝ ∞ (lgtLapse A₀ mS mP) ((γ t).1 1) :=
    (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ h ↦ ne_of_gt h).contDiffAt
      (isOpen_Ioi.mem_nhds hr_pos)
  have hE_diff := ((hf_cd.differentiableAt (by simp)).hasDerivAt.comp t
    (hr_cd.differentiableAt (by norm_num)).hasDerivAt).fun_mul
      ((ht_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨hf0, hf1, hf2, hf3⟩ := lgtDiag4D_fderiv (γ t).2
  have hΓ0 (i j : Fin 4) : diagChristoffel (lgtDiag4D A₀ mS mP) (γ t).1 0 i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
        deriv (lgtLapse A₀ mS mP) ((γ t).1 1) / (2 * lgtLapse A₀ mS mP ((γ t).1 1))
      else 0 := by
    rw [diagChristoffel_def]
    fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, lgtDiag4D_zero]
  have hΓ_sum :
      (∑ i : Fin 4, ∑ j : Fin 4,
        diagChristoffel (lgtDiag4D A₀ mS mP) (γ t).1 0 i j *
          deriv (fun τ : ℝ ↦ (γ τ).1 i) t * deriv (fun τ : ℝ ↦ (γ τ).1 j) t) =
        (deriv (lgtLapse A₀ mS mP) ((γ t).1 1) / lgtLapse A₀ mS mP ((γ t).1 1)) *
          deriv (fun τ : ℝ ↦ (γ τ).1 0) t * deriv (fun τ : ℝ ↦ (γ τ).1 1) t := by
    simp only [Fin.sum_univ_four, hΓ0]; norm_num; ring
  rw [hΓ_sum] at hcoord0
  have hderiv0 : (deriv (lgtLapse A₀ mS mP) ((γ t).1 1) * deriv (fun τ : ℝ ↦ (γ τ).1 1) t) *
      deriv (fun τ : ℝ ↦ (γ τ).1 0) t +
      lgtLapse A₀ mS mP ((γ t).1 1) * deriv (deriv (fun τ : ℝ ↦ (γ τ).1 0)) t = 0 := by
    have hmul := congrArg (fun z ↦ lgtLapse A₀ mS mP ((γ t).1 1) * z) hcoord0
    field_simp [hf_ne] at hmul; linarith
  have hfinal := hE_diff.congr_deriv hderiv0
  exact ⟨hfinal, hfinal.deriv⟩

/-- Energy is constant on every connected open parameter set along a geodesic of `lgtMetric4D`. -/
theorem energyAlong_const_of_isPreconnected {A₀ mS mP : ℝ} {γ : ℝ → lgtDomain4D A₀ mS mP}
    {s : Set ℝ} (hs : IsOpen s) (hs_conn : IsPreconnected s)
    (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s) :
    ∃ E : ℝ, ∀ t ∈ s, energyAlong A₀ mS mP γ t = E :=
  hs.exists_is_const_of_deriv_eq_zero hs_conn
    (fun _ ht ↦ (deriv_energyAlong_eq_zero hs hγ ht).1.differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (deriv_energyAlong_eq_zero hs hγ ht).2)

/-- Conservation of angular momentum along an equatorial geodesic (`θ ≡ π / 2`):
`d/dλ (r(λ)^2 φ'(λ)) = 0`. -/
theorem deriv_angMomAlong_eq_zero {A₀ mS mP : ℝ} {γ : ℝ → lgtDomain4D A₀ mS mP} {s : Set ℝ}
    (hs : IsOpen s) (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (angMomAlong γ) 0 t ∧ deriv (angMomAlong γ) t = 0 := by
  rw [lgtMetric4D_def, diagMetric_isPseudoGeodesicCurveOn_iff_of_isOpen _ _ _ _ hs] at hγ
  have hcoord3 := hγ.2 t ht 3
  have hr_cd := contDiffAt_coord_of_contMDiffOn hs hγ.1 ht 1
  have hφ_cd := contDiffAt_coord_of_contMDiffOn hs hγ.1 ht 3
  have hr_pos : 0 < (γ t).1 1 := ((mem_lgtDomain4D_iff A₀ mS mP (γ t).1).mp (γ t).2).1
  have hr2_diff : HasDerivAt (fun τ : ℝ ↦ ((γ τ).1 1) ^ 2)
      (2 * (γ t).1 1 * deriv (fun τ : ℝ ↦ (γ τ).1 1) t) t := by
    refine ((hr_cd.differentiableAt (by norm_num)).hasDerivAt.fun_pow 2).congr_deriv ?_
    simp [pow_one]
  have hL_diff := hr2_diff.fun_mul
    ((hφ_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨hf0, hf1, hf2, hf3⟩ := lgtDiag4D_fderiv (γ t).2
  have hΓ3 (i j : Fin 4) : diagChristoffel (lgtDiag4D A₀ mS mP) (γ t).1 3 i j =
      if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then ((γ t).1 1)⁻¹ else 0 := by
    rw [diagChristoffel_def]
    fin_cases i <;> fin_cases j <;>
      simp [hf0, hf1, hf2, hf3, lgtDiag4D_three, heq t ht, Real.sin_pi_div_two] <;>
      field_simp [hr_pos.ne']
  have hΓ_sum :
      (∑ i : Fin 4, ∑ j : Fin 4,
        diagChristoffel (lgtDiag4D A₀ mS mP) (γ t).1 3 i j *
          deriv (fun τ : ℝ ↦ (γ τ).1 i) t * deriv (fun τ : ℝ ↦ (γ τ).1 j) t) =
        (2 / (γ t).1 1) * deriv (fun τ : ℝ ↦ (γ τ).1 1) t *
          deriv (fun τ : ℝ ↦ (γ τ).1 3) t := by
    simp only [Fin.sum_univ_four, hΓ3]; norm_num; ring
  rw [hΓ_sum] at hcoord3
  have hderiv0 : (2 * (γ t).1 1 * deriv (fun τ : ℝ ↦ (γ τ).1 1) t) *
      deriv (fun τ : ℝ ↦ (γ τ).1 3) t +
      ((γ t).1 1) ^ 2 * deriv (deriv (fun τ : ℝ ↦ (γ τ).1 3)) t = 0 := by
    have hmul := congrArg (fun z ↦ ((γ t).1 1) ^ 2 * z) hcoord3
    field_simp [hr_pos.ne'] at hmul; linear_combination (γ t).1 1 * hmul
  have hfinal := hL_diff.congr_deriv hderiv0
  exact ⟨hfinal, hfinal.deriv⟩

/-- Angular momentum is constant on every connected open parameter set along an equatorial
geodesic of `lgtMetric4D`. -/
theorem angMomAlong_const_of_isPreconnected {A₀ mS mP : ℝ} {γ : ℝ → lgtDomain4D A₀ mS mP}
    {s : Set ℝ} (hs : IsOpen s) (hs_conn : IsPreconnected s)
    (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2) :
    ∃ L : ℝ, ∀ t ∈ s, angMomAlong γ t = L :=
  hs.exists_is_const_of_deriv_eq_zero hs_conn
    (fun _ ht ↦
      (deriv_angMomAlong_eq_zero hs hγ heq ht).1.differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (deriv_angMomAlong_eq_zero hs hγ heq ht).2)

private lemma coord_curveVelocity_eq_deriv {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 γ s)
    {t : ℝ} (ht : t ∈ s) (i : Fin n) :
    openTangentEquiv (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) i =
      deriv (fun τ : ℝ ↦ (γ τ).1 i) t := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t :=
    (hγ.contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt two_ne_zero
  have hcomp :
      curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Subtype.val ∘ γ) Set.univ t =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          Subtype.val (γ t)
          (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ Set.univ t) :=
    curveVelocityWithin_map (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      uniqueDiffWithinAt_univ hmd.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ, curveVelocity_eq_deriv,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomp
  have hov : openTangentEquiv (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) =
      deriv (fun τ : ℝ ↦ (γ τ).1) t := by
    rw [openTangentEquiv_apply, NormedSpace.fromTangentSpace_apply, ← hcomp]; rfl
  rw [hov]
  have hd : DifferentiableAt ℝ (fun τ : ℝ ↦ (γ τ).1) t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp t hmd)
  have hproj : HasDerivAt (fun τ : ℝ ↦ coordProj n i (γ τ).1)
      (coordProj n i (deriv (fun τ ↦ (γ τ).1) t)) t :=
    (coordProj n i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  simpa only [coordProj_apply] using hproj.deriv.symm

/-- Radial null geodesic equation `r'(λ)² = E² - (L² / r²) f(r)` along an equatorial null
geodesic. -/
theorem radial_null_geodesic_eq {A₀ mS mP : ℝ} {γ : ℝ → lgtDomain4D A₀ mS mP} {s : Set ℝ}
    (hs : IsOpen s) (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2) {t : ℝ} (ht : t ∈ s)
    (hnull : lgtMetric4D A₀ mS mP (γ t)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t) = 0) :
    (deriv (fun τ : ℝ ↦ (γ τ).1 1) t) ^ 2 =
      (energyAlong A₀ mS mP γ t) ^ 2 -
        ((angMomAlong γ t) ^ 2 / ((γ t).1 1) ^ 2) * lgtLapse A₀ mS mP ((γ t).1 1) := by
  have hc2 := hγ.contMDiffOn
  have hθ_deriv : deriv (fun τ : ℝ ↦ (γ τ).1 2) t = 0 := by
    have hev : (fun τ : ℝ ↦ (γ τ).1 2) =ᶠ[nhds t] fun _ ↦ Real.pi / 2 := by
      filter_upwards [hs.mem_nhds ht] with τ hτ; exact heq τ hτ
    rw [hev.deriv_eq, deriv_const]
  rw [lgtMetric4D_def, diagMetric_apply, Fin.sum_univ_four] at hnull
  rw [coord_curveVelocity_eq_deriv hs hc2 ht 0, coord_curveVelocity_eq_deriv hs hc2 ht 1,
    coord_curveVelocity_eq_deriv hs hc2 ht 2, coord_curveVelocity_eq_deriv hs hc2 ht 3] at hnull
  obtain ⟨hr_pos, hf_ne, _⟩ := (mem_lgtDomain4D_iff A₀ mS mP (γ t).1).mp (γ t).2
  simp only [Fin.isValue, lgtDiag4D_zero, lgtDiag4D_one, lgtDiag4D_two, lgtDiag4D_three,
    heq t ht, Real.sin_pi_div_two, one_pow, mul_one, hθ_deriv, mul_zero, add_zero] at hnull
  rw [energyAlong_def, angMomAlong_def]
  have hmul := congrArg (fun z ↦ lgtLapse A₀ mS mP ((γ t).1 1) * z) hnull
  field_simp [hf_ne, hr_pos.ne'] at hmul ⊢; linarith

/-- Preservation of the null radial equation from a single null instant on a connected open
parameter set. -/
theorem radial_null_geodesic_eq_of_isPreconnected {A₀ mS mP : ℝ}
    {γ : ℝ → lgtDomain4D A₀ mS mP} {s : Set ℝ}
    (hs : IsOpen s) (hs_conn : IsPreconnected s)
    (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hnull : lgtMetric4D A₀ mS mP (γ t₀)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t₀)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t₀) = 0) :
    (deriv (fun τ : ℝ ↦ (γ τ).1 1) t) ^ 2 =
      (energyAlong A₀ mS mP γ t) ^ 2 -
        ((angMomAlong γ t) ^ 2 / ((γ t).1 1) ^ 2) * lgtLapse A₀ mS mP ((γ t).1 1) := by
  have hconst := hγ.apply_curveVelocityWithin_eq_of_isPreconnected hs_conn ht ht₀
  rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht),
    curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht₀)] at hconst
  exact radial_null_geodesic_eq hs hγ heq ht (hconst.trans hnull)

/-- First-order orbital equation `(du/dφ)² = 1/b² - u²/A₀² + (m_S / (4 π m_P²)) u³`
for the inverse radius `u(φ) = 1 / r(Λ(φ))` along an equatorial null geodesic. -/
theorem orbital_eq_firstOrder {A₀ mS mP E L : ℝ} (hmP : mP ≠ 0) (hL : L ≠ 0)
    {γ : ℝ → lgtDomain4D A₀ mS mP} {s J : Set ℝ} {Λ : ℝ → ℝ}
    (hs : IsOpen s) (hJ : IsOpen J)
    (hγ : (lgtMetric4D A₀ mS mP).IsPseudoGeodesicCurveOn γ s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2)
    (hEL : ∀ τ ∈ s, energyAlong A₀ mS mP γ τ = E ∧ angMomAlong γ τ = L)
    (hnull : ∀ τ ∈ s, lgtMetric4D A₀ mS mP (γ τ)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ τ)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ τ) = 0)
    (hmaps : MapsTo Λ J s) (hinv : ∀ φ ∈ J, (γ (Λ φ)).1 3 = φ)
    (hΛ : ContDiffOn ℝ 1 Λ J) {φ : ℝ} (hφ : φ ∈ J) :
    let b : ℝ := L / E
    let u : ℝ → ℝ := fun ψ ↦ ((γ (Λ ψ)).1 1)⁻¹
    (deriv u φ) ^ 2 =
      1 / b ^ 2 - (u φ) ^ 2 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2) * (u φ) ^ 3 := by
  dsimp only
  set u : ℝ → ℝ := fun ψ ↦ ((γ (Λ ψ)).1 1)⁻¹
  have hΛ_mem : Λ φ ∈ s := hmaps hφ
  have hΛ_diff : DifferentiableAt ℝ Λ φ :=
    (hΛ.contDiffAt (hJ.mem_nhds hφ)).differentiableAt one_ne_zero
  have hr_cd := contDiffAt_coord_of_contMDiffOn hs hγ.contMDiffOn hΛ_mem 1
  have hφ_cd := contDiffAt_coord_of_contMDiffOn hs hγ.contMDiffOn hΛ_mem 3
  have hr_pos : 0 < (γ (Λ φ)).1 1 :=
    ((mem_lgtDomain4D_iff A₀ mS mP (γ (Λ φ)).1).mp (γ (Λ φ)).2).1
  have hφ_comp : HasDerivAt (fun ψ ↦ (γ (Λ ψ)).1 3) 1 φ := by
    refine (hasDerivAt_id φ).congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds hφ] with ψ hψ; exact hinv ψ hψ
  have hchain_eq : deriv (fun τ ↦ (γ τ).1 3) (Λ φ) * deriv Λ φ = 1 :=
    ((hφ_cd.differentiableAt (by norm_num)).hasDerivAt.comp φ hΛ_diff.hasDerivAt).unique hφ_comp
  have hL_val : angMomAlong γ (Λ φ) = L := (hEL (Λ φ) hΛ_mem).2
  have hu_deriv : HasDerivAt u
      (-(deriv (fun τ ↦ (γ τ).1 1) (Λ φ) * deriv Λ φ) / ((γ (Λ φ)).1 1) ^ 2) φ := by
    have hr_comp := (hr_cd.differentiableAt (by norm_num)).hasDerivAt.comp φ hΛ_diff.hasDerivAt
    refine (hr_comp.inv hr_pos.ne').congr_deriv ?_; dsimp only [Function.comp_def]
  have hr'_eq : deriv (fun τ ↦ (γ τ).1 1) (Λ φ) = -L * deriv u φ := by
    rw [hu_deriv.deriv]; rw [angMomAlong_def] at hL_val
    have h1 : ((γ (Λ φ)).1 1) ^ 2 * (deriv (fun τ ↦ (γ τ).1 3) (Λ φ) * deriv Λ φ) =
        L * deriv Λ φ := by linear_combination (deriv Λ φ) * hL_val
    rw [hchain_eq, mul_one] at h1
    have hΛ' : deriv Λ φ = ((γ (Λ φ)).1 1) ^ 2 / L :=
      eq_div_of_mul_eq hL (by linear_combination -h1)
    rw [hΛ']; field_simp [hL, hr_pos.ne']
  have hrad := radial_null_geodesic_eq hs hγ heq hΛ_mem (hnull (Λ φ) hΛ_mem)
  rw [(hEL (Λ φ) hΛ_mem).1, hL_val, hr'_eq, lgtLapse_def] at hrad
  by_cases hA : A₀ = 0
  · subst hA
    simp only [u, zero_pow two_ne_zero, div_zero, sub_zero] at hrad ⊢
    field_simp [hL, hmP, Real.pi_ne_zero, hr_pos.ne'] at hrad ⊢; linarith [hrad]
  · simp only [u] at hrad ⊢
    field_simp [hL, hA, hmP, Real.pi_ne_zero, hr_pos.ne'] at hrad ⊢; linarith [hrad]

/-- Second-order orbital equation `d²u/dφ² + u / A₀² = (3 m_S / (8 π m_P²)) u²` obtained by
differentiating the first-order orbital equation where `du / dφ ≠ 0`. -/
theorem orbital_eq_secondOrder {A₀ mS mP b : ℝ} {u : ℝ → ℝ} {φ : ℝ}
    (hu_cd : ContDiffAt ℝ 2 u φ)
    (horb : (fun ψ ↦ (deriv u ψ) ^ 2) =ᶠ[nhds φ]
      fun ψ ↦ 1 / b ^ 2 - (u ψ) ^ 2 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2) * (u ψ) ^ 3)
    (hdu_ne : deriv u φ ≠ 0) :
    deriv (deriv u) φ + u φ / A₀ ^ 2 = (3 * mS / (8 * Real.pi * mP ^ 2)) * (u φ) ^ 2 := by
  have hu_diff : DifferentiableAt ℝ u φ := hu_cd.differentiableAt (by norm_num)
  have hdu_diff : DifferentiableAt ℝ (deriv u) φ :=
    (hu_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlhs : HasDerivAt (fun ψ ↦ (deriv u ψ) ^ 2) (2 * deriv u φ * deriv (deriv u) φ) φ := by
    refine (hdu_diff.hasDerivAt.fun_pow 2).congr_deriv ?_; ring
  have hrhs : HasDerivAt
      (fun ψ ↦ 1 / b ^ 2 - (u ψ) ^ 2 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2) * (u ψ) ^ 3)
      (-(2 * u φ * deriv u φ) / A₀ ^ 2 +
        mS / (4 * Real.pi * mP ^ 2) * (3 * (u φ) ^ 2 * deriv u φ)) φ := by
    have h2 : HasDerivAt (fun ψ ↦ (u ψ) ^ 2 / A₀ ^ 2) (2 * u φ * deriv u φ / A₀ ^ 2) φ := by
      refine ((hu_diff.hasDerivAt.fun_pow 2).div_const (A₀ ^ 2)).congr_deriv ?_; ring
    have h3 : HasDerivAt (fun ψ ↦ mS / (4 * Real.pi * mP ^ 2) * (u ψ) ^ 3)
        (mS / (4 * Real.pi * mP ^ 2) * (3 * (u φ) ^ 2 * deriv u φ)) φ := by
      refine ((hu_diff.hasDerivAt.fun_pow 3).const_mul (mS / (4 * Real.pi * mP ^ 2))).congr_deriv
        (by ring)
    exact (((hasDerivAt_const φ (1 / b ^ 2)).fun_sub h2).fun_add h3).congr_deriv (by ring)
  have heq := (hlhs.congr_of_eventuallyEq horb.symm).unique hrhs
  simp only [div_eq_mul_inv, mul_inv] at heq
  have hcancel : deriv u φ * (2 * deriv (deriv u) φ + 2 * (u φ * (A₀ ^ 2)⁻¹) -
      3 * (mS * (4⁻¹ * Real.pi⁻¹ * (mP ^ 2)⁻¹)) * (u φ) ^ 2) = 0 := by
    linear_combination heq
  have hzero := (mul_eq_zero.mp hcancel).resolve_left hdu_ne
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination hzero * (2 : ℝ)⁻¹

end EquatorialNullGeodesics

section PerturbativeOrbitsAndErratum2c

/-- Corrected zeroth-order straight-line solution `u₀_true(φ) = (A₀ / b) sin(φ / A₀)` solving
both the harmonic ODE and the `m_S = 0` null equation. -/
def u₀_true (A₀ b φ : ℝ) : ℝ := (A₀ / b) * Real.sin (φ / A₀)

/-- Paper's unperturbed orbit `u₀_paper(φ) = (1 / b) sin(φ / A₀)` lacking the amplitude factor
`A₀`. -/
def u₀_paper (A₀ b φ : ℝ) : ℝ := (1 / b) * Real.sin (φ / A₀)

/-- Paper's particular first-order correction `δu_p(φ)` using `u₀_paper`. -/
def δu_paper (A₀ mS mP b φ : ℝ) : ℝ :=
  3 * mS * A₀ ^ 2 / (16 * Real.pi * mP ^ 2 * b ^ 2) +
    (mS * A₀ ^ 2 / (16 * Real.pi * mP ^ 2 * b ^ 2)) * Real.cos (2 * φ / A₀)

/-- Corrected first-order particular correction `δu_true(φ)` using `u₀_true`. -/
def δu_true (A₀ M b φ : ℝ) : ℝ :=
  3 * A₀ ^ 4 * M / (2 * b ^ 2) + (A₀ ^ 4 * M / (2 * b ^ 2)) * Real.cos (2 * φ / A₀)

/-- Corrected first-order perturbative orbit `u_true = u₀_true + δu_true`. -/
def u_true (A₀ M b φ : ℝ) : ℝ := u₀_true A₀ b φ + δu_true A₀ M b φ

private lemma hasDerivAt_sin_mul (c k φ : ℝ) :
    HasDerivAt (fun ψ : ℝ ↦ c * Real.sin (k * ψ)) (c * k * Real.cos (k * φ)) φ := by
  refine (((Real.hasDerivAt_sin (k * φ)).comp φ (by
    simpa using (hasDerivAt_id φ).const_mul k)).const_mul c).congr_deriv ?_; ring

private lemma hasDerivAt_cos_mul (c k φ : ℝ) :
    HasDerivAt (fun ψ : ℝ ↦ c * Real.cos (k * ψ)) (-(c * k) * Real.sin (k * φ)) φ := by
  refine (((Real.hasDerivAt_cos (k * φ)).comp φ (by
    simpa using (hasDerivAt_id φ).const_mul k)).const_mul c).congr_deriv ?_; ring

private lemma deriv2_three_add_cos_two_div {K A₀ : ℝ} (hA : A₀ ≠ 0) (φ : ℝ) :
    deriv (deriv (fun ψ : ℝ ↦ 3 * K + K * Real.cos (2 * ψ / A₀))) φ +
        (3 * K + K * Real.cos (2 * φ / A₀)) / A₀ ^ 2 =
      (6 * K / A₀ ^ 2) * (Real.sin (φ / A₀)) ^ 2 := by
  have hfun : (fun ψ : ℝ ↦ 3 * K + K * Real.cos (2 * ψ / A₀)) =
      fun ψ ↦ 3 * K + K * Real.cos ((2 / A₀) * ψ) := by funext ψ; ring_nf
  have hd1_eq : deriv (fun ψ ↦ 3 * K + K * Real.cos (2 * ψ / A₀)) =
      fun ψ ↦ -(2 * K / A₀) * Real.sin ((2 / A₀) * ψ) := by
    funext ψ; rw [hfun]
    refine ((hasDerivAt_cos_mul K (2 / A₀) ψ).const_add (3 * K)).deriv.trans ?_; ring_nf
  have hd2 : deriv (deriv (fun ψ : ℝ ↦ 3 * K + K * Real.cos (2 * ψ / A₀))) φ =
      -(4 * K / A₀ ^ 2) * Real.cos (2 * φ / A₀) := by
    rw [hd1_eq, (hasDerivAt_sin_mul (-(2 * K / A₀)) (2 / A₀) φ).deriv]; ring_nf
  have hcos2 : Real.cos (2 * φ / A₀) = 1 - 2 * (Real.sin (φ / A₀)) ^ 2 := by
    rw [show 2 * φ / A₀ = 2 * (φ / A₀) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (φ / A₀)]
  rw [hd2, hcos2]; field_simp [hA]; ring

/-- `u₀_true` satisfies both the harmonic ODE `u'' + u / A₀² = 0` and the `m_S = 0` first-order
null orbital equation `(u')² + u² / A₀² = 1 / b²`. -/
theorem u₀_true_solves_both {A₀ b : ℝ} (hA : A₀ ≠ 0) (φ : ℝ) :
    deriv (deriv (u₀_true A₀ b)) φ + u₀_true A₀ b φ / A₀ ^ 2 = 0 ∧
      (deriv (u₀_true A₀ b) φ) ^ 2 + (u₀_true A₀ b φ) ^ 2 / A₀ ^ 2 = 1 / b ^ 2 := by
  have hfun : u₀_true A₀ b = fun ψ ↦ (A₀ / b) * Real.sin ((1 / A₀) * ψ) := by
    funext ψ; simp only [u₀_true]; ring_nf
  have hd1_eq : deriv (u₀_true A₀ b) = fun ψ ↦ (1 / b) * Real.cos ((1 / A₀) * ψ) := by
    funext ψ; rw [hfun]
    refine (hasDerivAt_sin_mul (A₀ / b) (1 / A₀) ψ).deriv.trans ?_; field_simp [hA]
  have hd2 : deriv (deriv (u₀_true A₀ b)) φ = -(1 / (A₀ * b)) * Real.sin (φ / A₀) := by
    rw [hd1_eq, (hasDerivAt_cos_mul (1 / b) (1 / A₀) φ).deriv]; ring_nf
  constructor
  · rw [hd2, u₀_true]; field_simp [hA]; ring
  · rw [hd1_eq, u₀_true]; dsimp only
    have hsum : Real.cos (φ / A₀) ^ 2 + Real.sin (φ / A₀) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (φ / A₀)]
    rw [show 1 / A₀ * φ = φ / A₀ by ring]; field_simp [hA]; rw [hsum, one_div]

/-- `u₀_paper` solves the second-order harmonic ODE `u'' + u / A₀² = 0`, yet fails the `m_S = 0`
null orbital equation `(u')² + u² / A₀² = 1 / b²` at `φ = 0` whenever `A₀² ≠ 1`. -/
theorem u₀_paper_harmonic_and_null_failure {A₀ b : ℝ} (hA : A₀ ≠ 0) (hb : b ≠ 0) :
    (∀ φ : ℝ, deriv (deriv (u₀_paper A₀ b)) φ + u₀_paper A₀ b φ / A₀ ^ 2 = 0) ∧
      (A₀ ^ 2 ≠ 1 →
        (deriv (u₀_paper A₀ b) 0) ^ 2 + (u₀_paper A₀ b 0) ^ 2 / A₀ ^ 2 ≠ 1 / b ^ 2) := by
  have hfun : u₀_paper A₀ b = fun ψ ↦ (1 / b) * Real.sin ((1 / A₀) * ψ) := by
    funext ψ; simp only [u₀_paper]; ring_nf
  have hd1_eq : deriv (u₀_paper A₀ b) = fun ψ ↦ (1 / (A₀ * b)) * Real.cos ((1 / A₀) * ψ) := by
    funext ψ; rw [hfun]; refine (hasDerivAt_sin_mul (1 / b) (1 / A₀) ψ).deriv.trans ?_; ring
  constructor
  · intro φ
    have hd2 : deriv (deriv (u₀_paper A₀ b)) φ = -(1 / (A₀ ^ 2 * b)) * Real.sin (φ / A₀) := by
      rw [hd1_eq, (hasDerivAt_cos_mul (1 / (A₀ * b)) (1 / A₀) φ).deriv]; ring_nf
    rw [hd2, u₀_paper]; field_simp [hA]; ring
  · intro hA1 hnull
    rw [hd1_eq, u₀_paper] at hnull
    simp only [mul_zero, zero_div, Real.cos_zero, mul_one, Real.sin_zero] at hnull
    have hmul := congrArg (fun z ↦ z * (A₀ ^ 2 * b ^ 2)) hnull
    field_simp [hA, hb] at hmul; norm_num at hmul; exact hA1 hmul.symm

/-- Explicit Erratum 2c counterexample at `A₀ = 2, b = 1, φ = 0`:
`(u₀_paper'(0))² + (u₀_paper 0)² / 2² = 1/4 ≠ 1`. -/
theorem erratum2c_u₀_paper_counterexample :
    (deriv (u₀_paper 2 1) 0) ^ 2 + (u₀_paper 2 1 0) ^ 2 / (2 : ℝ) ^ 2 = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ 1 / (1 : ℝ) ^ 2 := by
  have hd0 : deriv (u₀_paper 2 1) 0 = 1 / 2 := by
    rw [show u₀_paper 2 1 = fun ψ ↦ (1 / 1 : ℝ) * Real.sin ((1 / 2 : ℝ) * ψ) by
      funext ψ; simp only [u₀_paper]; ring_nf]
    simpa using (hasDerivAt_sin_mul 1 (1 / 2) 0).deriv
  rw [hd0, u₀_paper]; norm_num

/-- `δu_paper` satisfies `δu_p'' + δu_p / A₀² = (3 m_S / (8 π m_P²)) (u₀_paper)²`. -/
theorem δu_paper_solves_ode {A₀ mS mP b : ℝ} (hA : A₀ ≠ 0) (φ : ℝ) :
    deriv (deriv (δu_paper A₀ mS mP b)) φ + δu_paper A₀ mS mP b φ / A₀ ^ 2 =
      (3 * mS / (8 * Real.pi * mP ^ 2)) * (u₀_paper A₀ b φ) ^ 2 := by
  let K : ℝ := mS * A₀ ^ 2 / (16 * Real.pi * mP ^ 2 * b ^ 2)
  rw [show δu_paper A₀ mS mP b = fun ψ ↦ 3 * K + K * Real.cos (2 * ψ / A₀) by
      funext ψ; dsimp only [δu_paper, K]; ring,
    deriv2_three_add_cos_two_div hA φ, u₀_paper]
  simp only [K]
  by_cases hb : b = 0; · subst hb; simp
  by_cases hmP : mP = 0; · subst hmP; simp
  field_simp [hA, hb, hmP, Real.pi_ne_zero]; ring

/-- `δu_true` satisfies `δu_true'' + δu_true / A₀² = 3 M (u₀_true)²`. -/
theorem δu_true_solves_ode {A₀ M b : ℝ} (hA : A₀ ≠ 0) (φ : ℝ) :
    deriv (deriv (δu_true A₀ M b)) φ + δu_true A₀ M b φ / A₀ ^ 2 =
      3 * M * (u₀_true A₀ b φ) ^ 2 := by
  let K : ℝ := A₀ ^ 4 * M / (2 * b ^ 2)
  rw [show δu_true A₀ M b = fun ψ ↦ 3 * K + K * Real.cos (2 * ψ / A₀) by
      funext ψ; dsimp only [δu_true, K]; ring,
    deriv2_three_add_cos_two_div hA φ, u₀_true]
  simp only [K]
  by_cases hb : b = 0; · subst hb; simp
  field_simp [hA, hb]; ring

theorem δu_true_solves_lgt_ode {A₀ mS mP b : ℝ} (hA : A₀ ≠ 0) (φ : ℝ) :
    deriv (deriv (δu_true A₀ (lgtMass mS mP) b)) φ +
        δu_true A₀ (lgtMass mS mP) b φ / A₀ ^ 2 =
      (3 * mS / (8 * Real.pi * mP ^ 2)) * (u₀_true A₀ b φ) ^ 2 := by
  rw [δu_true_solves_ode hA φ, lgtMass_def]; ring

theorem u_true_symm {A₀ M b : ℝ} (hA : A₀ ≠ 0) (φ : ℝ) :
    u_true A₀ M b (Real.pi * A₀ - φ) = u_true A₀ M b φ := by
  simp only [u_true, u₀_true, δu_true]
  rw [show (Real.pi * A₀ - φ) / A₀ = Real.pi - φ / A₀ by field_simp [hA],
    show 2 * (Real.pi * A₀ - φ) / A₀ = 2 * Real.pi - 2 * φ / A₀ by field_simp [hA],
    Real.sin_pi_sub, Real.cos_two_pi_sub]

/-- Linearized asymptotic equation `u_true(0) + u_true'(0) φ = 0` near `φ = 0` yields
`φ₁ = -2 A₀^4 M / b`, and by reflection symmetry `φ₂ = π A₀ + 2 A₀^4 M / b`, giving total
leading-order deflection `α_true = π (A₀ - 1) + 4 A₀^4 M / b`. -/
theorem u_true_linearized_deflection {A₀ M b φ : ℝ} (hA : A₀ ≠ 0) (hb : b ≠ 0) :
    (u_true A₀ M b 0 + deriv (u_true A₀ M b) 0 * φ = 0 ↔ φ = -(2 * A₀ ^ 4 * M / b)) ∧
    ((Real.pi * A₀ + 2 * A₀ ^ 4 * M / b) - (-(2 * A₀ ^ 4 * M / b)) - Real.pi =
      Real.pi * (A₀ - 1) + 4 * A₀ ^ 4 * M / b) := by
  have hd_u0 : HasDerivAt (u₀_true A₀ b) (1 / b) 0 := by
    rw [show u₀_true A₀ b = fun ψ ↦ (A₀ / b) * Real.sin ((1 / A₀) * ψ) by
      funext ψ; simp only [u₀_true]; ring_nf]
    refine (hasDerivAt_sin_mul (A₀ / b) (1 / A₀) 0).congr_deriv ?_; simp; field_simp [hA]
  have hd_du : HasDerivAt (δu_true A₀ M b) 0 0 := by
    let K : ℝ := A₀ ^ 4 * M / (2 * b ^ 2)
    rw [show δu_true A₀ M b = fun ψ ↦ 3 * K + K * Real.cos ((2 / A₀) * ψ) by
      funext ψ; simp only [δu_true, K]; ring_nf]
    refine ((hasDerivAt_cos_mul K (2 / A₀) 0).const_add (3 * K)).congr_deriv ?_; simp
  have hd_utrue : deriv (u_true A₀ M b) 0 = 1 / b := by
    rw [show u_true A₀ M b = u₀_true A₀ b + δu_true A₀ M b from rfl,
      (hd_u0.add hd_du).deriv, add_zero]
  have hval0 : u_true A₀ M b 0 = 2 * A₀ ^ 4 * M / b ^ 2 := by
    simp only [u_true, u₀_true, δu_true, zero_div, Real.sin_zero, mul_zero, zero_add,
      Real.cos_zero, mul_one]; ring
  constructor
  · rw [hval0, hd_utrue,
      show 2 * A₀ ^ 4 * M / b ^ 2 + (1 / b) * φ = (φ + 2 * A₀ ^ 4 * M / b) / b by
        field_simp [hb]; ring,
      div_eq_zero_iff, or_iff_left hb, add_eq_zero_iff_eq_neg]
  · ring

/-- At `A₀ = 2`, the corrected leading-order deflection `π (A₀ - 1) + 4 A₀^4 M / b` differs
strictly from the paper's `4 A₀ M / b` (`π + 64 M / b ≠ 8 M / b`). -/
theorem erratum2c_deflection_mismatch {M b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    Real.pi * ((2 : ℝ) - 1) + 4 * (2 : ℝ) ^ 4 * M / b ≠ 4 * (2 : ℝ) * M / b := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMb : 0 < M / b := div_pos hM hb
  intro h; have hsub : Real.pi + 56 * (M / b) = 0 := by linear_combination h
  linarith

end PerturbativeOrbitsAndErratum2c

section NonVacuityWitnesses

private lemma lgtLapse_witness : lgtLapse 2 (8 * Real.pi) 1 10 = 1 / 20 := by
  rw [lgtLapse_def]; field_simp [Real.pi_ne_zero]; norm_num

/-- Explicit equatorial point in `lgtOpticalDomain 2 (8 * Real.pi) 1`. -/
def opticalWitnessPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]

theorem opticalWitnessPoint_mem : opticalWitnessPoint ∈ lgtOpticalDomain 2 (8 * Real.pi) 1 := by
  rw [mem_lgtOpticalDomain_iff, opticalWitnessPoint]
  change (0 : ℝ) < 10 ∧ 0 < lgtLapse 2 (8 * Real.pi) 1 10
  rw [lgtLapse_witness]; norm_num

/-- Explicit equatorial point `(t, r, θ, φ) = (0, 10, π / 2, 0)` in
`lgtExterior4D 2 (8 * Real.pi) 1`. -/
def lgt4DEquatorialWitnessPoint : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 10, Real.pi / 2, 0]

theorem lgt4DEquatorialWitnessPoint_mem :
    lgt4DEquatorialWitnessPoint ∈ lgtExterior4D 2 (8 * Real.pi) 1 := by
  rw [mem_lgtExterior4D_iff, lgt4DEquatorialWitnessPoint]
  change (0 : ℝ) < 10 ∧ 0 < lgtLapse 2 (8 * Real.pi) 1 10 ∧ Real.sin (Real.pi / 2) ≠ 0
  rw [lgtLapse_witness, Real.sin_pi_div_two]; norm_num

theorem lgt4DEquatorialWitnessPoint_mem_domain :
    lgt4DEquatorialWitnessPoint ∈ lgtDomain4D 2 (8 * Real.pi) 1 := by
  have hm := (mem_lgtExterior4D_iff 2 (8 * Real.pi) 1 lgt4DEquatorialWitnessPoint).mp
    lgt4DEquatorialWitnessPoint_mem
  exact (mem_lgtDomain4D_iff 2 (8 * Real.pi) 1 lgt4DEquatorialWitnessPoint).mpr
    ⟨hm.1, hm.2.1.ne', hm.2.2⟩

/-- Explicit nonzero equatorial null tangent vector `30 ∂_t + ∂_r + (1 / 2) ∂_φ` at
`r = 10, θ = π / 2` for `lgtMetric4D 2 (8 * Real.pi) 1`. -/
def lgt4DNullWitnessVec :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (⟨lgt4DEquatorialWitnessPoint, lgt4DEquatorialWitnessPoint_mem_domain⟩ :
        lgtDomain4D 2 (8 * Real.pi) 1) :=
  (30 : ℝ) • coordVec (lgtDomain4D 2 (8 * Real.pi) 1) 0
      ⟨lgt4DEquatorialWitnessPoint, lgt4DEquatorialWitnessPoint_mem_domain⟩ +
    coordVec (lgtDomain4D 2 (8 * Real.pi) 1) 1
      ⟨lgt4DEquatorialWitnessPoint, lgt4DEquatorialWitnessPoint_mem_domain⟩ +
    (1 / 2 : ℝ) • coordVec (lgtDomain4D 2 (8 * Real.pi) 1) 3
      ⟨lgt4DEquatorialWitnessPoint, lgt4DEquatorialWitnessPoint_mem_domain⟩

theorem lgt4DNullWitnessVec_ne_zero : lgt4DNullWitnessVec ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v ↦ openTangentEquiv
    (⟨lgt4DEquatorialWitnessPoint, lgt4DEquatorialWitnessPoint_mem_domain⟩ :
      lgtDomain4D 2 (8 * Real.pi) 1) v 1) h0
  simp only [lgt4DNullWitnessVec, map_add, map_smul, map_zero, PiLp.add_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul, openTangentEquiv_coordVec, coordBasis_apply] at h1
  norm_num at h1

theorem lgt4DNullWitnessVec_isNull :
    lgtMetric4D 2 (8 * Real.pi) 1
      (⟨lgt4DEquatorialWitnessPoint, lgt4DEquatorialWitnessPoint_mem_domain⟩ :
        lgtDomain4D 2 (8 * Real.pi) 1)
      lgt4DNullWitnessVec lgt4DNullWitnessVec = 0 := by
  rw [lgtMetric4D_def, diagMetric_apply, Fin.sum_univ_four]
  have h1 : lgt4DEquatorialWitnessPoint 1 = 10 := rfl
  have h2 : lgt4DEquatorialWitnessPoint 2 = Real.pi / 2 := rfl
  have hc (k : Fin 4) : openTangentEquiv
      (⟨lgt4DEquatorialWitnessPoint, lgt4DEquatorialWitnessPoint_mem_domain⟩ :
        lgtDomain4D 2 (8 * Real.pi) 1) lgt4DNullWitnessVec k =
      if k = 0 then 30 else if k = 1 then 1 else if k = 3 then 1 / 2 else 0 := by
    fin_cases k <;> simp [lgt4DNullWitnessVec]
  simp only [hc, lgtDiag4D_zero, lgtDiag4D_one, lgtDiag4D_two, lgtDiag4D_three, h1, h2,
    lgtLapse_witness, Real.sin_pi_div_two]
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2504_04331

end
