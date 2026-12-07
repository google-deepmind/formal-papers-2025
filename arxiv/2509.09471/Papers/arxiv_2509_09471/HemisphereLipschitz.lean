module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09471.MinimalBoundary
public import Papers.arxiv_2509_09471.MinimalImmersion
public import TauCeti.Analysis.Calculus.DensityLength
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Enneper–Weierstrass Data and Inverse Lipschitz Bound in an Open Hemisphere

This file formalizes Section 3 (`\label{sec:minimal}`, `main.tex:899-964`) of David Kalaj,
*Boundary Schwarz lemmas for holomorphic and conformal minimal disks* (`arXiv:2509.09471v4`):

- `unitNormal3`: unit normal `(∂_x F × ∂_y F) / ‖∂_x F × ∂_y F‖` of a conformal minimal disk
  `F : ℂ → EuclideanSpace ℝ (Fin 3)`.
- `hemisphereAlign`: explicit orientation-preserving linear isometry equivalence of `ℝ³` mapping
  any unit pole `ν₀` to `-e₂`.
- `weierstrassPhi`, `weierstrassP`, `weierstrassQ`: Enneper–Weierstrass representation
  (`eq:weierstrass-data`, `main.tex:900-907`), radial/conformal factor formula
  (`eq:radial-factor`, `main.tex:915`), and exact unit-normal sign theorem (with an explicit
  counterexample `enneper_weierstrass_normal_sign_counterexample` documenting the mixed-sign
  display in `main.tex:909-911`).
- `intrinsicSurfaceDist`, `hemisphere_interior_norm_fderiv_ge`, `hemisphere_inverse_lipschitz`:
  Corollary `cor:hemisphere-lipschitz` (`main.tex:919-964`), proving the interior differential
  lower bound (`eq:interior-lower-bound`) and inverse Lipschitz bound with respect to `d_{F(𝔻)}`.
- `witness_hemisphere_lipschitz`: explicit non-centered extremal witness at `n = 3`.

## Formalization Notes

The unit-normal display at `main.tex:909-911` mixes south-pole (`1 - |q|²`) and north-pole
(`2 Re q, 2 Im q`) signs and is not orthogonal to the tangent plane; see
`unitNormal3_eq_weierstrass` and `enneper_weierstrass_normal_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2509_09471

open Complex Filter Metric Set InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ComplexConjugate Matrix

/-! ### Unit Normal, Cross-Product Algebra, and Open-Hemisphere Alignment -/

/-- The cross-product normal `∂_x F × ∂_y F` of a map `F : ℂ → ℝ³` at `z`. -/
noncomputable def normalCross3 (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp (fderiv ℝ F z 1) ⨯₃ WithLp.ofLp (fderiv ℝ F z I))

/-- Defining formula for `normalCross3`. -/
theorem normalCross3_def (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    normalCross3 F z =
      WithLp.toLp 2 (WithLp.ofLp (fderiv ℝ F z 1) ⨯₃ WithLp.ofLp (fderiv ℝ F z I)) := by
  rw [normalCross3]

/-- Unit normal vector `(∂_x F × ∂_y F) / ‖∂_x F × ∂_y F‖` of `F : ℂ → ℝ³` at `z`. -/
noncomputable def unitNormal3 (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖normalCross3 F z‖⁻¹ • normalCross3 F z

/-- Defining formula for `unitNormal3`. -/
theorem unitNormal3_def (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    unitNormal3 F z = ‖normalCross3 F z‖⁻¹ • normalCross3 F z := by
  rw [unitNormal3]

private lemma cross_norm_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)‖ ^ 2 =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  have h1 : ∀ x y : EuclideanSpace ℝ (Fin 3), ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [← real_inner_self_eq_norm_sq, h1, WithLp.ofLp_toLp, cross_dot_cross,
    ← h1 a a, ← h1 b b, ← h1 a b, ← h1 b a,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

private lemma normalCross3_norm {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖normalCross3 F z‖ = ‖fderiv ℝ F z‖ ^ 2 := by
  have hsq : ‖normalCross3 F z‖ ^ 2 = (‖fderiv ℝ F z‖ ^ 2) ^ 2 := by
    rw [normalCross3_def, cross_norm_sq, hF.norm_fderiv_one hz, hF.norm_fderiv_I hz,
      hF.inner_fderiv_one_I hz]
    ring
  nlinarith only [hsq, norm_nonneg (normalCross3 F z), sq_nonneg ‖fderiv ℝ F z‖]

private lemma normalCross3_ne_zero {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    normalCross3 F z ≠ 0 := by
  rw [← norm_pos_iff, normalCross3_norm hF hz]
  exact pow_pos (hF.norm_fderiv_pos hz) 2

/-- For a conformal minimal immersion into `ℝ³`, `unitNormal3 F z` has unit Euclidean norm. -/
theorem norm_unitNormal3 {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖unitNormal3 F z‖ = 1 := by
  rw [unitNormal3_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (normalCross3_ne_zero hF hz))]

private def reflCoord0 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![-(x 0), x 1, x 2]
    invFun := fun x ↦ WithLp.toLp 2 ![-(x 0), x 1, x 2]
    left_inv := fun x ↦ by
      ext i; fin_cases i <;> simp
    right_inv := fun x ↦ by
      ext i; fin_cases i <;> simp
    map_add' := fun x y ↦ by
      ext i; fin_cases i <;> simp; ring
    map_smul' := fun r x ↦ by
      ext i; fin_cases i <;> simp
    norm_map' := fun x ↦ by
      change ‖WithLp.toLp 2 ![-(x 0), x 1, x 2]‖ = ‖x‖
      have hsq : ‖WithLp.toLp 2 ![-(x 0), x 1, x 2]‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-(x 0), x 1, x 2]), norm_nonneg x] }

private noncomputable def householderRefl (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ x - (2 * ⟪u, x⟫_ℝ) • u
    invFun := fun x ↦ x - (2 * ⟪u, x⟫_ℝ) • u
    left_inv := fun x ↦ by
      have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      simp only [inner_sub_right, real_inner_smul_right, h1, mul_one]
      rw [show 2 * (⟪u, x⟫_ℝ - 2 * ⟪u, x⟫_ℝ) = -(2 * ⟪u, x⟫_ℝ) by ring, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    right_inv := fun x ↦ by
      have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      simp only [inner_sub_right, real_inner_smul_right, h1, mul_one]
      rw [show 2 * (⟪u, x⟫_ℝ - 2 * ⟪u, x⟫_ℝ) = -(2 * ⟪u, x⟫_ℝ) by ring, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    map_add' := fun x y ↦ by
      simp only [inner_add_right, mul_add, add_smul]
      abel
    map_smul' := fun r x ↦ by
      simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
      ring_nf
    norm_map' := fun x ↦ by
      change ‖x - (2 * ⟪u, x⟫_ℝ) • u‖ = ‖x‖
      have hsq : ‖x - (2 * ⟪u, x⟫_ℝ) • u‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one,
          real_inner_smul_right, real_inner_comm x u]
        ring
      nlinarith only [hsq, norm_nonneg (x - (2 * ⟪u, x⟫_ℝ) • u), norm_nonneg x] }

private lemma reflCoord0_cross (a b : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (reflCoord0 a) ⨯₃ WithLp.ofLp (reflCoord0 b) =
      -(WithLp.ofLp (reflCoord0 (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)))) := by
  ext i
  fin_cases i <;> simp [reflCoord0, cross_apply] <;> ring

private lemma householderRefl_cross {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (a b : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (householderRefl u hu a) ⨯₃ WithLp.ofLp (householderRefl u hu b) =
      -(WithLp.ofLp (householderRefl u hu (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)))) := by
  have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hdot : ∀ x : EuclideanSpace ℝ (Fin 3), ⟪u, x⟫_ℝ = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [dotProduct, Fin.sum_univ_three]
  have ha : ∀ k : Fin 3, (householderRefl u hu a) k = a k - 2 * ⟪u, a⟫_ℝ * u k := fun _ ↦ rfl
  have hb : ∀ k : Fin 3, (householderRefl u hu b) k = b k - 2 * ⟪u, b⟫_ℝ * u k := fun _ ↦ rfl
  have hc : ∀ k : Fin 3,
      -(householderRefl u hu (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b))) k =
        -((WithLp.ofLp a ⨯₃ WithLp.ofLp b) k -
          2 * ⟪u, WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)⟫_ℝ * u k) := fun _ ↦ rfl
  ext i
  fin_cases i
  · change (WithLp.ofLp (householderRefl u hu a) ⨯₃ WithLp.ofLp (householderRefl u hu b)) 0 =
      -(householderRefl u hu (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b))) 0
    rw [hc 0]
    simp [cross_apply, ha, hb, hdot]
    linear_combination -2 * (a 1 * b 2 - a 2 * b 1) * husq
  · change (WithLp.ofLp (householderRefl u hu a) ⨯₃ WithLp.ofLp (householderRefl u hu b)) 1 =
      -(householderRefl u hu (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b))) 1
    rw [hc 1]
    simp [cross_apply, ha, hb, hdot]
    linear_combination -2 * (a 2 * b 0 - a 0 * b 2) * husq
  · change (WithLp.ofLp (householderRefl u hu a) ⨯₃ WithLp.ofLp (householderRefl u hu b)) 2 =
      -(householderRefl u hu (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b))) 2
    rw [hc 2]
    simp [cross_apply, ha, hb, hdot]
    linear_combination -2 * (a 0 * b 1 - a 1 * b 0) * husq

/-- Explicit orientation-preserving linear isometry equivalence of `ℝ³` sending a unit pole `ν₀`
to `-e₂` (`-EuclideanSpace.basisFun (Fin 3) ℝ 2`). -/
noncomputable def hemisphereAlign (ν₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 2
  if h : ν₀ = -e₂ then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
  else
    let w : EuclideanSpace ℝ (Fin 3) := ν₀ + e₂
    let hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h0 ↦ h (eq_neg_of_add_eq_zero_left h0))
    let u : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw]
    (householderRefl u hu).trans reflCoord0

/-- `hemisphereAlign ν₀` maps any unit vector `ν₀` to `-e₂`. -/
theorem hemisphereAlign_apply_self {ν₀ : EuclideanSpace ℝ (Fin 3)} (hν₀ : ‖ν₀‖ = 1) :
    hemisphereAlign ν₀ ν₀ = -(EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 2
  by_cases h : ν₀ = -e₂
  · simp [hemisphereAlign, h, e₂]
  · simp only [hemisphereAlign, e₂, h, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
    set w : EuclideanSpace ℝ (Fin 3) := ν₀ + e₂
    have hw_ne : w ≠ 0 := fun h0 ↦ h (eq_neg_of_add_eq_zero_left h0)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have he₂ : ‖e₂‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 + ⟪ν₀, e₂⟫_ℝ) := by
      rw [show w = ν₀ + e₂ from rfl, norm_add_sq_real, hν₀, he₂]
      ring
    have hinner : ⟪ν₀, w⟫_ℝ = ‖w‖ ^ 2 / 2 := by
      rw [show w = ν₀ + e₂ from rfl, inner_add_right, real_inner_self_eq_norm_sq, hν₀]
      linarith only [hw_sq]
    have huw : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hHH : householderRefl (‖w‖⁻¹ • w) huw ν₀ = -e₂ := by
      simp only [householderRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left]
      rw [real_inner_comm, hinner, smul_smul]
      have hcoef : 2 * (‖w‖⁻¹ * (‖w‖ ^ 2 / 2)) * ‖w‖⁻¹ = 1 := by
        field_simp [hw_pos.ne']
      rw [hcoef, one_smul]
      simp [w]
    rw [hHH]
    ext i
    fin_cases i <;> simp [reflCoord0, e₂, EuclideanSpace.basisFun_apply]

/-- `hemisphereAlign ν₀` preserves Euclidean cross products. -/
theorem hemisphereAlign_cross (ν₀ a b : EuclideanSpace ℝ (Fin 3)) :
    hemisphereAlign ν₀ (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)) =
      WithLp.toLp 2
        (WithLp.ofLp (hemisphereAlign ν₀ a) ⨯₃ WithLp.ofLp (hemisphereAlign ν₀ b)) := by
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 2
  by_cases h : ν₀ = -e₂
  · simp [hemisphereAlign, h, e₂]
  · simp only [hemisphereAlign, e₂, h, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
    have hu_norm : ‖‖ν₀ + e₂‖⁻¹ • (ν₀ + e₂)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦ h (eq_neg_of_add_eq_zero_left h0))]
    have hH := householderRefl_cross hu_norm a b
    have hJ := reflCoord0_cross
      (householderRefl (‖ν₀ + e₂‖⁻¹ • (ν₀ + e₂)) hu_norm a)
      (householderRefl (‖ν₀ + e₂‖⁻¹ • (ν₀ + e₂)) hu_norm b)
    have hneg : ∀ z : EuclideanSpace ℝ (Fin 3),
        WithLp.toLp 2 (-(WithLp.ofLp z)) = -z := fun z ↦ WithLp.ofLp_injective (p := 2) rfl
    have hneg_ofLp : ∀ z : EuclideanSpace ℝ (Fin 3), (-z).ofLp = -z.ofLp := fun _ ↦ rfl
    apply WithLp.ofLp_injective
    dsimp only
    rw [WithLp.ofLp_toLp, hJ, hH, hneg, map_neg, hneg_ofLp, neg_neg]

private lemma linearIsometry_fderiv_comp
    {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {F : ℂ → EuclideanSpace ℝ (Fin 3)} {z : ℂ} (hF : DifferentiableAt ℝ F z) (v : ℂ) :
    fderiv ℝ (R ∘ F) z v = R (fderiv ℝ F z v) := by
  have hc := (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    hF.hasFDerivAt).fderiv
  rw [show (R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘ F =
      (R.toContinuousLinearEquiv.toContinuousLinearMap) ∘ F from rfl, hc,
    ContinuousLinearMap.comp_apply]
  rfl

private lemma comp_isConformalMinimalImmersion
    {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {F : ℂ → EuclideanSpace ℝ (Fin 3)} (hF : IsConformalMinimalImmersion F) :
    IsConformalMinimalImmersion (R ∘ F) := by
  rw [isConformalMinimalImmersion_iff]
  refine ⟨hF.harmonicOnNhd.comp_CLM R.toContinuousLinearEquiv.toContinuousLinearMap, fun z hz ↦ ?_⟩
  have hR : ConformalAt R (F z) :=
    ⟨R.toContinuousLinearEquiv.toContinuousLinearMap,
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt,
      R.toLinearIsometry.isConformalMap⟩
  exact hR.comp z (hF.conformalAt hz)

private lemma unitNormal3_comp_of_cross
    {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ a b, R (WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)) =
      WithLp.toLp 2 (WithLp.ofLp (R a) ⨯₃ WithLp.ofLp (R b)))
    {F : ℂ → EuclideanSpace ℝ (Fin 3)} (hF : IsConformalMinimalImmersion F)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    unitNormal3 (R ∘ F) z = R (unitNormal3 F z) := by
  have hnc : normalCross3 (R ∘ F) z = R (normalCross3 F z) := by
    rw [normalCross3_def, normalCross3_def, linearIsometry_fderiv_comp (hF.differentiableAt hz) 1,
      linearIsometry_fderiv_comp (hF.differentiableAt hz) I, ← hR]
  rw [unitNormal3_def, unitNormal3_def, hnc, R.norm_map, R.map_smul]

/-! ### Enneper–Weierstrass Data (`eq:weierstrass-data`, `eq:radial-factor`) -/

/-- Holomorphic coordinate derivative `Φ_k(z) = ∂_x F_k(z) - i ∂_y F_k(z)`. -/
noncomputable def weierstrassPhi (F : ℂ → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) (z : ℂ) : ℂ :=
  ((fderiv ℝ F z 1) k : ℂ) - I * ((fderiv ℝ F z I) k : ℂ)

/-- Defining formula for `weierstrassPhi`. -/
theorem weierstrassPhi_def (F : ℂ → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) (z : ℂ) :
    weierstrassPhi F k z = ((fderiv ℝ F z 1) k : ℂ) - I * ((fderiv ℝ F z I) k : ℂ) := by
  rw [weierstrassPhi]

/-- Holomorphic one-form factor `p(z) = Φ₀(z) - i Φ₁(z)` in `eq:weierstrass-data`. -/
noncomputable def weierstrassP (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) : ℂ :=
  weierstrassPhi F 0 z - I * weierstrassPhi F 1 z

/-- Defining formula for `weierstrassP`. -/
theorem weierstrassP_def (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    weierstrassP F z = weierstrassPhi F 0 z - I * weierstrassPhi F 1 z := by
  rw [weierstrassP]

/-- Stereographic Gauss-map coordinate `q(z) = Φ₂(z) / p(z)` in `eq:weierstrass-data`. -/
noncomputable def weierstrassQ (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) : ℂ :=
  weierstrassPhi F 2 z / weierstrassP F z

/-- Defining formula for `weierstrassQ`. -/
theorem weierstrassQ_def (F : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    weierstrassQ F z = weierstrassPhi F 2 z / weierstrassP F z := by
  rw [weierstrassQ]

/-- For a conformal minimal immersion `F : 𝔻 → ℝ³`, each `weierstrassPhi F k` is analytic on
`ball 0 1`. -/
theorem analyticOnNhd_weierstrassPhi {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) (k : Fin 3) :
    AnalyticOnNhd ℂ (weierstrassPhi F k) (ball (0 : ℂ) 1) := by
  intro z hz
  have hharm : HarmonicAt (fun w ↦ F w k) z :=
    (hF.harmonicOnNhd z hz).comp_CLM (EuclideanSpace.proj k)
  have han := HarmonicAt.analyticAt_complex_partial hharm
  have heq : (fun w ↦ fderiv ℝ (fun u ↦ F u k) w 1 - I * fderiv ℝ (fun u ↦ F u k) w I) =ᶠ[𝓝 z]
      weierstrassPhi F k := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hfd : ∀ v : ℂ, fderiv ℝ (fun u ↦ F u k) w v = (fderiv ℝ F w v) k := fun v ↦ by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp w
        (hF.differentiableAt hw).hasFDerivAt).fderiv
      rw [show (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ F = fun u ↦ F u k from rfl] at hc
      rw [hc, ContinuousLinearMap.comp_apply]
      rfl
    simp [weierstrassPhi_def, hfd 1, hfd I]
  exact han.congr heq

/-- Conformality gives `∑ k, Φ_k(z)^2 = 0` on `ball 0 1`. -/
theorem weierstrassPhi_sum_sq_eq_zero {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weierstrassPhi F 0 z ^ 2 + weierstrassPhi F 1 z ^ 2 + weierstrassPhi F 2 z ^ 2 = 0 := by
  set u := fderiv ℝ F z 1
  set v := fderiv ℝ F z I
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = ⟪u, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      dotProduct, Fin.sum_univ_three]
  have hnorm : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by rw [hF.norm_fderiv_one_eq_I hz]
  have horth : ⟪u, v⟫_ℝ = 0 := hF.inner_fderiv_one_I hz
  have hre_phi : ∀ k : Fin 3, (weierstrassPhi F k z).re = u k := fun k ↦ by
    simp [weierstrassPhi_def, u]
  have him_phi : ∀ k : Fin 3, (weierstrassPhi F k z).im = -v k := fun k ↦ by
    simp [weierstrassPhi_def, v]
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.mul_re, hre_phi, him_phi, Complex.zero_re]
    linarith only [hu2, hv2, hnorm]
  · simp only [sq, Complex.add_im, Complex.mul_im, hre_phi, him_phi, Complex.zero_im]
    linarith only [huv, horth]

/-- Key algebraic identity: `|Φ₀ - i Φ₁|² - |Φ₀ + i Φ₁|² = -4 (∂_x F × ∂_y F)₂`. -/
theorem norm_sq_weierstrassP_sub_sq {F : ℂ → EuclideanSpace ℝ (Fin 3)} (z : ℂ) :
    ‖weierstrassP F z‖ ^ 2 - ‖weierstrassPhi F 0 z + I * weierstrassPhi F 1 z‖ ^ 2 =
      -4 * (normalCross3 F z) 2 := by
  set u := fderiv ℝ F z 1
  set v := fderiv ℝ F z I
  have hp_sq : ‖weierstrassP F z‖ ^ 2 =
      (u 0 - v 1) ^ 2 + (v 0 + u 1) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [weierstrassP_def, weierstrassPhi_def, u, v, sq]
    ring
  have hr_sq : ‖weierstrassPhi F 0 z + I * weierstrassPhi F 1 z‖ ^ 2 =
      (u 0 + v 1) ^ 2 + (u 1 - v 0) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [weierstrassPhi_def, u, v, sq]
    ring
  have hc2 : (normalCross3 F z) 2 = u 0 * v 1 - u 1 * v 0 := by
    simp [normalCross3_def, cross_apply, u, v]
  rw [hp_sq, hr_sq, hc2]
  ring

/-- When `(unitNormal3 F z) 2 < 0`, `weierstrassP F z ≠ 0` and `‖weierstrassQ F z‖ < 1`. -/
theorem weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hn : (unitNormal3 F z) 2 < 0) :
    weierstrassP F z ≠ 0 ∧ ‖weierstrassQ F z‖ < 1 := by
  have hnc2 : (normalCross3 F z) 2 < 0 := by
    have hpos : 0 < ‖normalCross3 F z‖ := norm_pos_iff.mpr (normalCross3_ne_zero hF hz)
    have heq : (unitNormal3 F z) 2 = ‖normalCross3 F z‖⁻¹ * (normalCross3 F z) 2 := by
      simp [unitNormal3_def]
    rw [heq] at hn
    rcases mul_neg_iff.mp hn with ⟨_, hlt⟩ | ⟨hneg, _⟩
    · exact hlt
    · exact False.elim (hneg.not_ge (inv_nonneg.mpr hpos.le))
  have hdiff := norm_sq_weierstrassP_sub_sq (F := F) z
  have hp_pos : 0 < ‖weierstrassP F z‖ := by
    have h1 : ‖weierstrassPhi F 0 z + I * weierstrassPhi F 1 z‖ ^ 2 < ‖weierstrassP F z‖ ^ 2 := by
      linarith only [hdiff, hnc2]
    have h2 : 0 < ‖weierstrassP F z‖ ^ 2 :=
      lt_of_le_of_lt (sq_nonneg _) h1
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by rw [← h0] at h2; simp at h2
  have hp_ne : weierstrassP F z ≠ 0 := norm_ne_zero_iff.mp hp_pos.ne'
  have hprod : weierstrassP F z * (weierstrassPhi F 0 z + I * weierstrassPhi F 1 z) =
      -(weierstrassPhi F 2 z ^ 2) := by
    have h0 := weierstrassPhi_sum_sq_eq_zero hF hz
    rw [weierstrassP_def]
    linear_combination h0 - weierstrassPhi F 1 z ^ 2 * I_sq
  have hq_sq : -(weierstrassQ F z ^ 2) =
      (weierstrassPhi F 0 z + I * weierstrassPhi F 1 z) / weierstrassP F z := by
    rw [weierstrassQ_def, div_pow, ← neg_div, div_eq_div_iff (pow_ne_zero 2 hp_ne) hp_ne]
    linear_combination -weierstrassP F z * hprod
  have hq4 : ‖weierstrassQ F z‖ ^ 4 < 1 := by
    have h1 : ‖weierstrassQ F z‖ ^ 4 =
        ‖weierstrassPhi F 0 z + I * weierstrassPhi F 1 z‖ ^ 2 / ‖weierstrassP F z‖ ^ 2 := by
      have h := congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hq_sq
      simp only [norm_neg, norm_pow, norm_div, div_pow] at h
      rw [show ‖weierstrassQ F z‖ ^ 4 = (‖weierstrassQ F z‖ ^ 2) ^ 2 by ring, h]
    rw [h1, div_lt_one (pow_pos hp_pos 2)]
    linarith only [hdiff, hnc2]
  have hq1 : ‖weierstrassQ F z‖ < 1 := by
    by_contra hge
    push Not at hge
    have h4 : 1 ≤ ‖weierstrassQ F z‖ ^ 4 := one_le_pow₀ hge
    linarith only [hq4, h4]
  exact ⟨hp_ne, hq1⟩

/-- If `(unitNormal3 F z) 2 < 0` on `ball 0 1`, then `weierstrassP F` and `weierstrassQ F` are
analytic on `ball 0 1`. -/
theorem analyticOnNhd_weierstrassPQ {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) (hn : ∀ z ∈ ball (0 : ℂ) 1, (unitNormal3 F z) 2 < 0) :
    AnalyticOnNhd ℂ (weierstrassP F) (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (weierstrassQ F) (ball (0 : ℂ) 1) := by
  have hp_an : AnalyticOnNhd ℂ (weierstrassP F) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_weierstrassPhi hF 0).sub
      (analyticOnNhd_const.mul (analyticOnNhd_weierstrassPhi hF 1))
  refine ⟨hp_an, fun z hz ↦ ?_⟩
  exact (analyticOnNhd_weierstrassPhi hF 2 z hz).div (hp_an z hz)
    (weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one hF hz (hn z hz)).1

/-- **Enneper–Weierstrass representation (`eq:weierstrass-data`, differential form,
`main.tex:900-907`)**: `Φ = ((1/2)(1 - q²)p, (i/2)(1 + q²)p, q p)`. -/
theorem weierstrassPhi_eq {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hn : (unitNormal3 F z) 2 < 0) :
    let p := weierstrassP F z
    let q := weierstrassQ F z
    weierstrassPhi F 0 z = (1 / 2 : ℂ) * (1 - q ^ 2) * p ∧
      weierstrassPhi F 1 z = (I / 2 : ℂ) * (1 + q ^ 2) * p ∧
      weierstrassPhi F 2 z = q * p := by
  intro p q
  have hp_ne : p ≠ 0 := (weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one hF hz hn).1
  have h2 : weierstrassPhi F 2 z = q * p := by
    simp [q, p, weierstrassQ_def, div_mul_cancel₀ _ hp_ne]
  have hsum := weierstrassPhi_sum_sq_eq_zero hF hz
  have hprod : p * (weierstrassPhi F 0 z + I * weierstrassPhi F 1 z) = -(q ^ 2 * p ^ 2) := by
    rw [h2] at hsum
    change (weierstrassPhi F 0 z - I * weierstrassPhi F 1 z) *
      (weierstrassPhi F 0 z + I * weierstrassPhi F 1 z) = -(q ^ 2 * p ^ 2)
    linear_combination hsum - weierstrassPhi F 1 z ^ 2 * I_sq
  have hr : weierstrassPhi F 0 z + I * weierstrassPhi F 1 z = -(q ^ 2) * p := by
    apply mul_left_cancel₀ hp_ne
    linear_combination hprod
  have hp_eq : weierstrassPhi F 0 z - I * weierstrassPhi F 1 z = p := (weierstrassP_def F z).symm
  refine ⟨?_, ?_, h2⟩
  · linear_combination (hr + hp_eq) / 2
  · have hsub : (2 : ℂ) * I * weierstrassPhi F 1 z = -(q ^ 2 + 1) * p := by
      linear_combination hr - hp_eq
    have hmul : (2 : ℂ) * weierstrassPhi F 1 z = I * (1 + q ^ 2) * p := by
      calc (2 : ℂ) * weierstrassPhi F 1 z = -I * (2 * I * weierstrassPhi F 1 z) := by
            linear_combination 2 * weierstrassPhi F 1 z * I_sq
        _ = -I * (-(q ^ 2 + 1) * p) := by rw [hsub]
        _ = I * (1 + q ^ 2) * p := by ring
    linear_combination hmul / 2

/-- **Enneper–Weierstrass integral representation (`eq:weierstrass-data`, `main.tex:900-907`)**:
`F z - F 0 = Re ∫₀¹ z · ((1/2)(1 - q²)p, (i/2)(1 + q²)p, q p)(tz) dt`. -/
theorem weierstrass_integral_formula {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) (hn : ∀ z ∈ ball (0 : ℂ) 1, (unitNormal3 F z) 2 < 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    let p := weierstrassP F
    let q := weierstrassQ F
    F z 0 - F 0 0 =
      ∫ t in (0 : ℝ)..1, (z * ((1 / 2 : ℂ) * (1 - q ((t : ℂ) * z) ^ 2) * p ((t : ℂ) * z))).re ∧
    F z 1 - F 0 1 =
      ∫ t in (0 : ℝ)..1, (z * ((I / 2 : ℂ) * (1 + q ((t : ℂ) * z) ^ 2) * p ((t : ℂ) * z))).re ∧
    F z 2 - F 0 2 =
      ∫ t in (0 : ℝ)..1, (z * (q ((t : ℂ) * z) * p ((t : ℂ) * z))).re := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hder : ∀ (k : Fin 3) (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1),
      HasDerivAt (fun s : ℝ ↦ F ((s : ℂ) * z) k) (z * weierstrassPhi F k ((t : ℂ) * z)).re t := by
    intro k t ht
    have htz := hseg t ht
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp ((t : ℂ) * z)
      (hF.differentiableAt htz).hasFDerivAt
    have hd := hc.comp_hasDerivAt t hs
    have hval : (fderiv ℝ F ((t : ℂ) * z) z) k =
        (z * weierstrassPhi F k ((t : ℂ) * z)).re := by
      have hz_eq : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
      conv_lhs => rw [hz_eq, map_add, map_smul, map_smul]
      simp [weierstrassPhi_def, Complex.mul_re]
    have hd' : HasDerivAt (fun s : ℝ ↦ F ((s : ℂ) * z) k) ((fderiv ℝ F ((t : ℂ) * z) z) k) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        EuclideanSpace.coe_proj] using hd
    rwa [hval] at hd'
  have hint : ∀ k : Fin 3,
      IntervalIntegrable (fun t : ℝ ↦ (z * weierstrassPhi F k ((t : ℂ) * z)).re)
        MeasureTheory.volume 0 1 := by
    intro k
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hc : ContinuousOn (fun t : ℝ ↦ weierstrassPhi F k ((t : ℂ) * z)) (Icc 0 1) :=
      (analyticOnNhd_weierstrassPhi hF k).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ hseg t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    exact (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hc))
  have hftc : ∀ k : Fin 3,
      F z k - F 0 k = ∫ t in (0 : ℝ)..1, (z * weierstrassPhi F k ((t : ℂ) * z)).re := by
    intro k
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (hder k) (hint k)
    simpa using h1.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hftc 0]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [(weierstrassPhi_eq hF (hseg t ht) (hn _ (hseg t ht))).1]
  · rw [hftc 1]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [(weierstrassPhi_eq hF (hseg t ht) (hn _ (hseg t ht))).2.1]
  · rw [hftc 2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [(weierstrassPhi_eq hF (hseg t ht) (hn _ (hseg t ht))).2.2]

/-- **Conformal factor formula (`eq:radial-factor`, `main.tex:914-916`)**:
`‖dF(z)‖ = (1 / 2) * ‖p(z)‖ * (1 + ‖q(z)‖^2)` at every `z ∈ ball 0 1`. -/
theorem norm_fderiv_eq_radial_factor {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hn : (unitNormal3 F z) 2 < 0) :
    ‖fderiv ℝ F z‖ = (1 / 2) * ‖weierstrassP F z‖ * (1 + ‖weierstrassQ F z‖ ^ 2) := by
  set p := weierstrassP F z
  set q := weierstrassQ F z
  obtain ⟨h0, h1, h2⟩ := weierstrassPhi_eq hF hz hn
  have hsum_phi : ‖weierstrassPhi F 0 z‖ ^ 2 + ‖weierstrassPhi F 1 z‖ ^ 2 +
      ‖weierstrassPhi F 2 z‖ ^ 2 = 2 * ‖fderiv ℝ F z‖ ^ 2 := by
    have hcomp : ∀ k : Fin 3, ‖weierstrassPhi F k z‖ ^ 2 =
        ((fderiv ℝ F z 1) k) ^ 2 + ((fderiv ℝ F z I) k) ^ 2 := fun k ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [weierstrassPhi_def, sq]
    have hu : ‖fderiv ℝ F z 1‖ ^ 2 =
        ((fderiv ℝ F z 1) 0) ^ 2 + ((fderiv ℝ F z 1) 1) ^ 2 + ((fderiv ℝ F z 1) 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    have hv : ‖fderiv ℝ F z I‖ ^ 2 =
        ((fderiv ℝ F z I) 0) ^ 2 + ((fderiv ℝ F z I) 1) ^ 2 + ((fderiv ℝ F z I) 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    have h1n : ‖fderiv ℝ F z 1‖ ^ 2 = ‖fderiv ℝ F z‖ ^ 2 := by rw [hF.norm_fderiv_one hz]
    have hIn : ‖fderiv ℝ F z I‖ ^ 2 = ‖fderiv ℝ F z‖ ^ 2 := by rw [hF.norm_fderiv_I hz]
    rw [hcomp 0, hcomp 1, hcomp 2]
    linarith only [hu, hv, h1n, hIn]
  have hsum_pq : ‖weierstrassPhi F 0 z‖ ^ 2 + ‖weierstrassPhi F 1 z‖ ^ 2 +
      ‖weierstrassPhi F 2 z‖ ^ 2 = (1 / 2) * ‖p‖ ^ 2 * (1 + ‖q‖ ^ 2) ^ 2 := by
    rw [h0, h1, h2, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow,
      mul_pow, mul_pow, show ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by norm_num,
      show ‖(I / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by
        rw [norm_div, Complex.norm_I, Complex.norm_ofNat]; norm_num,
      ← Complex.normSq_eq_norm_sq (1 - q ^ 2), ← Complex.normSq_eq_norm_sq (1 + q ^ 2),
      ← Complex.normSq_eq_norm_sq q]
    have hid : Complex.normSq (1 - q ^ 2) + Complex.normSq (1 + q ^ 2) =
        2 * (1 + Complex.normSq q ^ 2) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im, sq, Complex.mul_re, Complex.mul_im]
      ring
    calc (1 / 4 : ℝ) * Complex.normSq (1 - q ^ 2) * ‖p‖ ^ 2 +
          (1 / 4 : ℝ) * Complex.normSq (1 + q ^ 2) * ‖p‖ ^ 2 +
          Complex.normSq q * ‖p‖ ^ 2
        = ((1 / 4 : ℝ) * (Complex.normSq (1 - q ^ 2) + Complex.normSq (1 + q ^ 2)) +
            Complex.normSq q) * ‖p‖ ^ 2 := by ring
      _ = (1 / 2) * ‖p‖ ^ 2 * (1 + Complex.normSq q) ^ 2 := by rw [hid]; ring
  have hsq : ‖fderiv ℝ F z‖ ^ 2 = ((1 / 2) * ‖p‖ * (1 + ‖q‖ ^ 2)) ^ 2 := by
    linarith only [hsum_phi, hsum_pq]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Radial derivative form of `eq:radial-factor` (`main.tex:915`)**:
`‖(d/dr) F(r ζ)‖ = ‖dF(r ζ)‖ = (1 / 2) * ‖p(r ζ)‖ * (1 + ‖q(r ζ)‖^2)`. -/
theorem norm_deriv_radial_eq_radial_factor {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hn : (unitNormal3 F ((r : ℂ) * ζ)) 2 < 0) :
    ‖deriv (fun s : ℝ ↦ F ((s : ℂ) * ζ)) r‖ =
      (1 / 2) * ‖weierstrassP F ((r : ℂ) * ζ)‖ * (1 + ‖weierstrassQ F ((r : ℂ) * ζ)‖ ^ 2) := by
  have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  have hmem : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ1, mul_one]
    exact hr1
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ζ) ζ r := by
    simpa using (hasDerivAt_id r).ofReal_comp.mul_const ζ
  have hd := (hF.differentiableAt hmem).hasFDerivAt.comp_hasDerivAt r hs
  rw [show (fun s : ℝ ↦ F ((s : ℂ) * ζ)) = F ∘ fun s : ℝ ↦ (s : ℂ) * ζ from rfl,
    hd.deriv, hF.norm_fderiv_apply hmem ζ, hζ1, mul_one,
    norm_fderiv_eq_radial_factor hF hmem hn]

/-- Exact unit normal formula under `eq:weierstrass-data`:
`unitNormal3 F z = (1 + |q|²)^{-1} (2 Re q, 2 Im q, |q|² - 1)` (`main.tex:909-911` erratum note:
the prose display writes `1 - |q|²` instead of `|q|² - 1`, mixing signs of both orientations). -/
theorem unitNormal3_eq_weierstrass {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hn : (unitNormal3 F z) 2 < 0) :
    let q := weierstrassQ F z
    unitNormal3 F z =
      ((1 + ‖q‖ ^ 2)⁻¹ : ℝ) • WithLp.toLp 2 ![2 * q.re, 2 * q.im, ‖q‖ ^ 2 - 1] := by
  intro q
  set p := weierstrassP F z
  have hp_ne : p ≠ 0 := (weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one hF hz hn).1
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  obtain ⟨h0, h1, h2⟩ := weierstrassPhi_eq hF hz hn
  set u := fderiv ℝ F z 1
  set v := fderiv ℝ F z I
  have him_prod : ∀ j k : Fin 3,
      u j * v k - u k * v j = (weierstrassPhi F j z * conj (weierstrassPhi F k z)).im := by
    intro j k
    simp [weierstrassPhi_def, Complex.mul_im]
    ring
  have hnorm_c : ‖normalCross3 F z‖ = (1 / 4 : ℝ) * ‖p‖ ^ 2 * (1 + ‖q‖ ^ 2) ^ 2 := by
    rw [normalCross3_norm hF hz, norm_fderiv_eq_radial_factor hF hz hn]
    ring
  have hnc_eq : normalCross3 F z =
      ((1 / 4 : ℝ) * ‖p‖ ^ 2 * (1 + ‖q‖ ^ 2)) •
        WithLp.toLp 2 ![2 * q.re, 2 * q.im, ‖q‖ ^ 2 - 1] := by
    have hp2 : ‖p‖ ^ 2 = Complex.normSq p := (Complex.normSq_eq_norm_sq p).symm
    have hq2 : ‖q‖ ^ 2 = Complex.normSq q := (Complex.normSq_eq_norm_sq q).symm
    ext i
    fin_cases i
    · have hc0 : (normalCross3 F z) 0 =
          (weierstrassPhi F 1 z * conj (weierstrassPhi F 2 z)).im := by
        simpa [normalCross3_def, cross_apply] using him_prod 1 2
      change (normalCross3 F z) 0 =
        ((1 / 4 : ℝ) * ‖p‖ ^ 2 * (1 + ‖q‖ ^ 2)) * (2 * q.re)
      rw [hc0, h1, h2, hp2, hq2]
      simp [sq, Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
      ring
    · have hc1 : (normalCross3 F z) 1 =
          (weierstrassPhi F 2 z * conj (weierstrassPhi F 0 z)).im := by
        simpa [normalCross3_def, cross_apply] using him_prod 2 0
      change (normalCross3 F z) 1 =
        ((1 / 4 : ℝ) * ‖p‖ ^ 2 * (1 + ‖q‖ ^ 2)) * (2 * q.im)
      rw [hc1, h2, h0, hp2, hq2]
      simp [sq, Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
      ring
    · have hc2 : (normalCross3 F z) 2 =
          (weierstrassPhi F 0 z * conj (weierstrassPhi F 1 z)).im := by
        simpa [normalCross3_def, cross_apply] using him_prod 0 1
      have hI2 : conj (I / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) * I := by
        rw [map_div₀, Complex.conj_I, show (starRingEnd ℂ) (2 : ℂ) = 2 from map_ofNat _ 2]
        push_cast; ring
      change (normalCross3 F z) 2 =
        ((1 / 4 : ℝ) * ‖p‖ ^ 2 * (1 + ‖q‖ ^ 2)) * (‖q‖ ^ 2 - 1)
      rw [hc2, h0, h1, hq2, hp2, map_mul, map_mul, hI2]
      simp [sq, Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
      ring
  have h1q : 0 < 1 + ‖q‖ ^ 2 := by positivity
  rw [unitNormal3_def, hnorm_c, hnc_eq, smul_smul]
  congr 1
  field_simp [hp_pos.ne', h1q.ne']

/-- **Counterexample to the mixed-sign normal display (`main.tex:909-911`)**:
for the linear conformal minimal immersion `F_ex : 𝔻 → B³` with Enneper–Weierstrass data
`p(z) = 1` and `q(z) = 1/2`, the prose display `n_display = (1/(1+|q|²))(2 Re q, 2 Im q, 1 - |q|²)`
equals `(4/5, 0, 3/5)`, which has nonzero inner product `3/5` with `∂_x F_ex(0) = (3/8, 0, 1/2)`
and therefore is not orthogonal to the tangent plane. -/
theorem enneper_weierstrass_normal_sign_counterexample :
    let F_ex : ℂ → EuclideanSpace ℝ (Fin 3) :=
      fun z ↦ WithLp.toLp 2 ![((3 / 8 : ℂ) * z).re, ((5 * I / 8 : ℂ) * z).re, ((1 / 2 : ℂ) * z).re]
    IsConformalMinimalImmersion F_ex ∧ MapsTo F_ex (ball (0 : ℂ) 1) (ball 0 1) ∧
      weierstrassP F_ex 0 = 1 ∧ weierstrassQ F_ex 0 = (1 / 2 : ℂ) ∧
      unitNormal3 F_ex 0 = WithLp.toLp 2 ![4 / 5, 0, -3 / 5] ∧
      let n_display : EuclideanSpace ℝ (Fin 3) :=
        ((1 + ‖weierstrassQ F_ex 0‖ ^ 2)⁻¹ : ℝ) •
          WithLp.toLp 2 ![2 * (weierstrassQ F_ex 0).re, 2 * (weierstrassQ F_ex 0).im,
            1 - ‖weierstrassQ F_ex 0‖ ^ 2]
      ⟪fderiv ℝ F_ex 0 1, n_display⟫_ℝ = 3 / 5 := by
  intro F_ex
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := F_ex
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp [F_ex, mul_add]
      map_smul' := fun r z ↦ by
        ext i; fin_cases i <;> simp [F_ex, Complex.real_smul, Complex.mul_re] <;> ring
      cont := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i; fin_cases i <;>
          exact Complex.continuous_re.comp (continuous_const.mul continuous_id) }
  have hF_fd : ∀ z, HasFDerivAt F_ex L z := fun z ↦ L.hasFDerivAt
  have hL_norm : ∀ z : ℂ, ‖L z‖ = (5 / 8 : ℝ) * ‖z‖ := fun z ↦ by
    have h0 : ((3 / 8 : ℂ) * z).re = (3 / 8 : ℝ) * z.re := by
      rw [show (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) by norm_num]; simp
    have h1 : ((5 * I / 8 : ℂ) * z).re = -(5 / 8 : ℝ) * z.im := by
      rw [show (5 * I / 8 : ℂ) = ((5 / 8 : ℝ) : ℂ) * I by push_cast; ring, mul_assoc,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re]
      ring
    have h2 : ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]; simp
    have hsq : ‖L z‖ ^ 2 = ((5 / 8 : ℝ) * ‖z‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      change ‖(F_ex z) 0‖ ^ 2 + ‖(F_ex z) 1‖ ^ 2 + ‖(F_ex z) 2‖ ^ 2 = ((5 / 8 : ℝ) * ‖z‖) ^ 2
      have hc0 : (F_ex z) 0 = (3 / 8 : ℝ) * z.re := h0
      have hc1 : (F_ex z) 1 = -(5 / 8 : ℝ) * z.im := h1
      have hc2 : (F_ex z) 2 = (1 / 2 : ℝ) * z.re := h2
      rw [hc0, hc1, hc2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs]
      have hz := (Complex.normSq_eq_norm_sq z).symm
      rw [Complex.normSq_apply] at hz
      linarith only [hz, show ((3 / 8 : ℝ) * z.re) ^ 2 + (-(5 / 8 : ℝ) * z.im) ^ 2 +
        ((1 / 2 : ℝ) * z.re) ^ 2 = (5 / 8 : ℝ) ^ 2 * (z.re * z.re + z.im * z.im) by ring]
    exact (sq_eq_sq₀ (norm_nonneg (L z)) (by positivity)).mp hsq
  have hF_cmi : IsConformalMinimalImmersion F_ex := by
    rw [isConformalMinimalImmersion_iff]
    refine ⟨fun z _ ↦ ?_, fun z _ ↦ ?_⟩
    · have hre : ∀ c : ℂ, HarmonicAt (fun w : ℂ ↦ (c * w).re) z := fun c ↦
        (analyticAt_const.mul analyticAt_id).harmonicAt_re
      rw [show F_ex = fun w ↦
          ((3 / 8 : ℂ) * w).re • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
            ((5 * I / 8 : ℂ) * w).re • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
            ((1 / 2 : ℂ) * w).re • EuclideanSpace.basisFun (Fin 3) ℝ 2 by
        ext w i; fin_cases i <;> simp [F_ex, EuclideanSpace.basisFun_apply]]
      let s0 := (hre (3 / 8 : ℂ)).comp_CLM
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ 0))
      let s1 := (hre (5 * I / 8 : ℂ)).comp_CLM
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ 1))
      let s2 := (hre (1 / 2 : ℂ)).comp_CLM
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ 2))
      exact (s0.add s1).add s2
    · let li : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        { toFun := fun v ↦ (8 / 5 : ℝ) • L v
          map_add' := fun a b ↦ by simp [smul_add]
          map_smul' := fun r a ↦ by simp only [RingHom.id_apply, L.map_smul]; rw [smul_comm]
          norm_map' := fun v ↦ by
            change ‖(8 / 5 : ℝ) • L v‖ = ‖v‖
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), hL_norm]; ring }
      refine ⟨L, hF_fd z, ⟨5 / 8, by norm_num, li, ?_⟩⟩
      ext1 v
      change L v = (5 / 8 : ℝ) • ((8 / 5 : ℝ) • L v)
      rw [smul_smul]; norm_num
  have hmaps : MapsTo F_ex (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    change ‖L z‖ < 1
    rw [hL_norm]; linarith only [hz]
  have hfd0 : fderiv ℝ F_ex 0 = L := (hF_fd 0).fderiv
  have hP0 : weierstrassP F_ex 0 = 1 := by
    rw [weierstrassP_def, weierstrassPhi_def, weierstrassPhi_def, hfd0]
    apply Complex.ext <;> simp [L, F_ex]; norm_num
  have hQ0 : weierstrassQ F_ex 0 = (1 / 2 : ℂ) := by
    rw [weierstrassQ_def, hP0, div_one, weierstrassPhi_def, hfd0]
    apply Complex.ext <;> simp [L, F_ex]
  have hN0 : unitNormal3 F_ex 0 = WithLp.toLp 2 ![4 / 5, 0, -3 / 5] := by
    have hn : (unitNormal3 F_ex 0) 2 < 0 := by
      have hnc : (normalCross3 F_ex 0) 2 = -15 / 64 := by
        rw [normalCross3_def, hfd0]
        simp [L, F_ex, cross_apply]; norm_num
      have hpos : 0 < ‖normalCross3 F_ex 0‖ :=
        norm_pos_iff.mpr (normalCross3_ne_zero hF_cmi (by simp))
      rw [unitNormal3_def, PiLp.smul_apply, smul_eq_mul, hnc]
      nlinarith only [inv_pos.mpr hpos]
    rw [unitNormal3_eq_weierstrass hF_cmi (by simp) hn, hQ0]
    ext i
    fin_cases i <;> simp <;> norm_num
  refine ⟨hF_cmi, hmaps, hP0, hQ0, hN0, ?_⟩
  intro n_display
  rw [hfd0, show n_display = WithLp.toLp 2 ![4 / 5, 0, 3 / 5] by
    dsimp [n_display]; rw [hQ0]; ext i; fin_cases i <;> simp <;> norm_num]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    dotProduct, Fin.sum_univ_three]
  simp [L, F_ex]; norm_num

/-! ### Intrinsic Distance and Corollary `cor:hemisphere-lipschitz` -/

/-- Intrinsic path metric `d_{F(𝔻)}` on the minimal surface `F(𝔻) ⊂ ℝ³`, defined as the
infimum of Euclidean arc lengths `TauCeti.densityLength (fun _ ↦ 1) σ 0 1` over `C¹` curves
`σ : [0, 1] → F(𝔻)` joining `x` and `y`. -/
noncomputable def intrinsicSurfaceDist (F : ℂ → EuclideanSpace ℝ (Fin 3))
    (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf ((fun σ ↦ TauCeti.densityLength (fun _ ↦ (1 : ℝ)) σ 0 1) ''
    {σ : ℝ → EuclideanSpace ℝ (Fin 3) |
      ContDiffOn ℝ 1 σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (F '' ball (0 : ℂ) 1) ∧
      σ 0 = x ∧ σ 1 = y})

/-- Defining formula for `intrinsicSurfaceDist`. -/
theorem intrinsicSurfaceDist_def (F : ℂ → EuclideanSpace ℝ (Fin 3))
    (x y : EuclideanSpace ℝ (Fin 3)) :
    intrinsicSurfaceDist F x y =
      sInf ((fun σ ↦ TauCeti.densityLength (fun _ ↦ (1 : ℝ)) σ 0 1) ''
        {σ : ℝ → EuclideanSpace ℝ (Fin 3) |
          ContDiffOn ℝ 1 σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (F '' ball (0 : ℂ) 1) ∧
          σ 0 = x ∧ σ 1 = y}) := by
  rw [intrinsicSurfaceDist]

/-- Intrinsic distance is nonnegative. -/
theorem intrinsicSurfaceDist_nonneg (F : ℂ → EuclideanSpace ℝ (Fin 3))
    (x y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ intrinsicSurfaceDist F x y := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨σ, _, rfl⟩
  exact TauCeti.densityLength_nonneg fun _ _ ↦ zero_le_one

private lemma contDiffOn_isConformalMinimal_one {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) : ContDiffOn ℝ 1 F (ball (0 : ℂ) 1) :=
  hF.harmonicOnNhd.contDiffOn.of_le (by norm_num)

private lemma exists_admissible_curve {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ 1 σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (F '' ball (0 : ℂ) 1) ∧
      σ 0 = F z ∧ σ 1 = F w := by
  let seg : ℝ → ℂ := fun t ↦ (1 - t : ℝ) • z + (t : ℝ) • w
  refine ⟨F ∘ seg, ?_, ?_, by simp [seg], by simp [seg]⟩
  · have hseg_c : ContDiff ℝ 1 seg :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    refine (contDiffOn_isConformalMinimal_one hF).comp hseg_c.contDiffOn fun t ht ↦ ?_
    rw [mem_ball_zero_iff]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    calc ‖seg t‖ ≤ ‖(1 - t) • z‖ + ‖t • w‖ := norm_add_le _ _
      _ = (1 - t) * ‖z‖ + t * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mt, Real.norm_of_nonneg ht0]
      _ < (1 - t) * 1 + t * 1 := by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · linarith only [hz1]
          · nlinarith only [h1mt, ht_pos, hz1, hw1]
      _ = 1 := by ring
  · intro t ht
    refine ⟨seg t, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    calc ‖seg t‖ ≤ ‖(1 - t) • z‖ + ‖t • w‖ := norm_add_le _ _
      _ = (1 - t) * ‖z‖ + t * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mt, Real.norm_of_nonneg ht0]
      _ < (1 - t) * 1 + t * 1 := by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · linarith only [hz1]
          · nlinarith only [h1mt, ht_pos, hz1, hw1]
      _ = 1 := by ring

/-- **Interior lower bound `eq:interior-lower-bound` (`main.tex:921-926`)** in rigid-motion form:
if a cross-product-preserving rigid motion `R` makes `(unitNormal3 (R ∘ F) z) 2 < 0` on `𝔻`,
`F` extends differentiably to `𝕋` with `F(𝕋) ⊂ 𝕊²`, and `(weierstrassP (R ∘ F),`
`weierstrassQ (R ∘ F))` extend continuously to `closedBall 0 1`, then
`(1/2) * (1 - ‖F 0‖) / (1 + ‖F 0‖) ≤ ‖fderiv ℝ F z‖` for all `z ∈ ball 0 1`. -/
theorem hemisphere_interior_norm_fderiv_ge_of_rigidMotion {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hdiff : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ∃ dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ)
    (hsph : MapsTo F (sphere (0 : ℂ) 1) (sphere 0 1))
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hn : ∀ z ∈ ball (0 : ℂ) 1, (unitNormal3 (R ∘ F) z) 2 < 0)
    (hp_ext : ∃ p_ext : ℂ → ℂ,
      ContinuousOn p_ext (closedBall (0 : ℂ) 1) ∧ EqOn p_ext (weierstrassP (R ∘ F)) (ball 0 1))
    (hq_ext : ∃ q_ext : ℂ → ℂ,
      ContinuousOn q_ext (closedBall (0 : ℂ) 1) ∧ EqOn q_ext (weierstrassQ (R ∘ F)) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) * ((1 - ‖F 0‖) / (1 + ‖F 0‖)) ≤ ‖fderiv ℝ F z‖ := by
  let G := R ∘ F
  have hG : IsConformalMinimalImmersion G := comp_isConformalMinimalImmersion hF
  obtain ⟨p_ext, hp_cont, hp_eq⟩ := hp_ext
  obtain ⟨q_ext, hq_cont, hq_eq⟩ := hq_ext
  let c : ℝ := (1 - ‖F 0‖) / (1 + ‖F 0‖)
  have hc_pos : 0 < c := by
    have hF0 : ‖F 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (by simp))
    exact div_pos (sub_pos.mpr hF0) (by linarith only [norm_nonneg (F 0)])
  have hp_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, c ≤ ‖p_ext ζ‖ := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
    obtain ⟨dFζ, hdFζ⟩ := hdiff ζ hζ
    have hc_le : c ≤ ‖dFζ‖ := minimal_boundary_schwarz hF hmaps hζ (hsph hζ) hdFζ
    let dGζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      R.toContinuousLinearEquiv.toContinuousLinearMap.comp dFζ
    have hdGζ : HasFDerivWithinAt G dGζ (ball (0 : ℂ) 1) ζ :=
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivWithinAt.comp ζ hdFζ
        (mapsTo_univ _ _)
    have hnorm_dG : ‖dGζ‖ = ‖dFζ‖ := by
      apply le_antisymm
      · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          change ‖R (dFζ v)‖ ≤ ‖dFζ‖ * ‖v‖
          rw [R.norm_map]; exact dFζ.le_opNorm v
      · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          have h1 := dGζ.le_opNorm v
          change ‖R (dFζ v)‖ ≤ ‖dGζ‖ * ‖v‖ at h1
          rwa [R.norm_map] at h1
    have htend_G : Tendsto (fun r : ℝ ↦ ‖fderiv ℝ G ((r : ℂ) * ζ)‖) (𝓝[<] 1) (𝓝 ‖dGζ‖) :=
      (hG.tendsto_fderiv_radial hζ hdGζ).norm
    have hrad_mem : ∀ {r : ℝ}, 0 < r → r < 1 → (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      intro r hr0 hr1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ1, mul_one]
      exact hr1
    have hrad_tend : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] 1)
        (𝓝[closedBall (0 : ℂ) 1] ζ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const ζ
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact ball_subset_closedBall (hrad_mem hr0 hr1)
    have hq_lim : Tendsto (fun r : ℝ ↦ q_ext ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 (q_ext ζ)) :=
      (hq_cont ζ (sphere_subset_closedBall hζ)).tendsto.comp hrad_tend
    have hp_lim : Tendsto (fun r : ℝ ↦ p_ext ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 (p_ext ζ)) :=
      (hp_cont ζ (sphere_subset_closedBall hζ)).tendsto.comp hrad_tend
    have hq_norm_le : ‖q_ext ζ‖ ≤ 1 := by
      refine le_of_tendsto hq_lim.norm ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hm := hrad_mem hr0 hr1
      rw [hq_eq hm]
      exact (weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one hG hm (hn _ hm)).2.le
    have hfac_lim : Tendsto
        (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖p_ext ((r : ℂ) * ζ)‖ * (1 + ‖q_ext ((r : ℂ) * ζ)‖ ^ 2))
        (𝓝[<] 1) (𝓝 ((1 / 2 : ℝ) * ‖p_ext ζ‖ * (1 + ‖q_ext ζ‖ ^ 2))) :=
      ((tendsto_const_nhds.mul hp_lim.norm).mul
        (tendsto_const_nhds.add (hq_lim.norm.pow 2)))
    have hcongr : (fun r : ℝ ↦ ‖fderiv ℝ G ((r : ℂ) * ζ)‖) =ᶠ[𝓝[<] 1]
        fun r : ℝ ↦ (1 / 2 : ℝ) * ‖p_ext ((r : ℂ) * ζ)‖ * (1 + ‖q_ext ((r : ℂ) * ζ)‖ ^ 2) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hm := hrad_mem hr0 hr1
      rw [norm_fderiv_eq_radial_factor hG hm (hn _ hm), hp_eq hm, hq_eq hm]
    have hbd_eq : ‖dGζ‖ = (1 / 2 : ℝ) * ‖p_ext ζ‖ * (1 + ‖q_ext ζ‖ ^ 2) :=
      tendsto_nhds_unique (htend_G.congr' hcongr) hfac_lim
    have hfac_le : (1 / 2 : ℝ) * (1 + ‖q_ext ζ‖ ^ 2) ≤ 1 := by
      nlinarith only [hq_norm_le, norm_nonneg (q_ext ζ)]
    calc c ≤ ‖dFζ‖ := hc_le
      _ = ‖dGζ‖ := hnorm_dG.symm
      _ = ‖p_ext ζ‖ * ((1 / 2 : ℝ) * (1 + ‖q_ext ζ‖ ^ 2)) := by rw [hbd_eq]; ring
      _ ≤ ‖p_ext ζ‖ * 1 := mul_le_mul_of_nonneg_left hfac_le (norm_nonneg _)
      _ = ‖p_ext ζ‖ := mul_one _
  have hp_ne : ∀ w ∈ closedBall (0 : ℂ) 1, p_ext w ≠ 0 := by
    intro w hw
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
    · have hw_b : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      rw [hp_eq hw_b]
      exact (weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one hG hw_b (hn w hw_b)).1
    · have hw_s : w ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
      exact norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hp_sph w hw_s))
  let g : ℂ → ℂ := fun w ↦ (p_ext w)⁻¹
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    intro w hw
    have hp_an := (analyticOnNhd_weierstrassPQ hG hn).1 w hw
    have hp_ne_w := (weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one hG hw (hn w hw)).1
    have hinv : DifferentiableAt ℂ (fun u ↦ (weierstrassP G u)⁻¹) w :=
      hp_an.differentiableAt.inv hp_ne_w
    have hev : (fun u ↦ (weierstrassP G u)⁻¹) =ᶠ[𝓝[ball (0 : ℂ) 1] w] g := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      dsimp only [g, G]; rw [hp_eq hu]
    exact (hinv.differentiableWithinAt).congr_of_eventuallyEq hev.symm
      (by dsimp only [g, G]; rw [hp_eq hw])
  have hg_cont : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hp_cont.inv₀ hp_ne
  have hg_dc : DiffContOnCl ℂ g (ball (0 : ℂ) 1) := ⟨hg_diff, hg_cont⟩
  have hg_front : ∀ ζ ∈ frontier (ball (0 : ℂ) 1), ‖g ζ‖ ≤ c⁻¹ := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
    rw [show ‖g ζ‖ = ‖p_ext ζ‖⁻¹ from norm_inv (p_ext ζ)]
    exact inv_anti₀ hc_pos (hp_sph ζ hζ)
  have hz_le : ‖g z‖ ≤ c⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_dc hg_front
      (subset_closure hz)
  have hpz_ge : c ≤ ‖weierstrassP G z‖ := by
    rw [show g z = (weierstrassP G z)⁻¹ by dsimp only [g, G]; rw [hp_eq hz], norm_inv] at hz_le
    have hp_pos : 0 < ‖weierstrassP G z‖ :=
      norm_pos_iff.mpr (weierstrassP_ne_zero_and_norm_weierstrassQ_lt_one hG hz (hn z hz)).1
    exact (inv_le_inv₀ hp_pos hc_pos).mp hz_le
  have hnorm_G : ‖fderiv ℝ G z‖ = ‖fderiv ℝ F z‖ := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [show fderiv ℝ G z v = R (fderiv ℝ F z v) from
          linearIsometry_fderiv_comp (hF.differentiableAt hz) v, R.norm_map]
        exact (fderiv ℝ F z).le_opNorm v
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        have h1 := (fderiv ℝ G z).le_opNorm v
        rwa [show fderiv ℝ G z v = R (fderiv ℝ F z v) from
          linearIsometry_fderiv_comp (hF.differentiableAt hz) v, R.norm_map] at h1
  rw [← hnorm_G, norm_fderiv_eq_radial_factor hG hz (hn z hz)]
  have hq_ge : (1 : ℝ) ≤ 1 + ‖weierstrassQ G z‖ ^ 2 := by
    linarith only [sq_nonneg ‖weierstrassQ G z‖]
  nlinarith only [hpz_ge, hq_ge, hc_pos]

/-- **Corollary `cor:hemisphere-lipschitz` (interior lower bound `eq:interior-lower-bound`,
`main.tex:921-926`)**: for a conformal minimal disk `F : 𝔻 → B³` whose unit normals lie in the
open hemisphere `{n : ⟪n, ν₀⟫ > 0}`, extending differentiably to `𝕋` with `F(𝕋) ⊂ 𝕊²` and with
Weierstrass data extending continuously to `closedBall 0 1`,
`(1/2) * (1 - ‖F 0‖) / (1 + ‖F 0‖) ≤ ‖dF(z)‖` for all `z ∈ ball 0 1`. -/
theorem hemisphere_interior_norm_fderiv_ge {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hdiff : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ∃ dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ)
    (hsph : MapsTo F (sphere (0 : ℂ) 1) (sphere 0 1))
    {ν₀ : EuclideanSpace ℝ (Fin 3)} (hν₀ : ‖ν₀‖ = 1)
    (hhem : ∀ z ∈ ball (0 : ℂ) 1, 0 < ⟪unitNormal3 F z, ν₀⟫_ℝ)
    (hp_ext : ∃ p_ext : ℂ → ℂ,
      ContinuousOn p_ext (closedBall (0 : ℂ) 1) ∧
      EqOn p_ext (weierstrassP (hemisphereAlign ν₀ ∘ F)) (ball 0 1))
    (hq_ext : ∃ q_ext : ℂ → ℂ,
      ContinuousOn q_ext (closedBall (0 : ℂ) 1) ∧
      EqOn q_ext (weierstrassQ (hemisphereAlign ν₀ ∘ F)) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) * ((1 - ‖F 0‖) / (1 + ‖F 0‖)) ≤ ‖fderiv ℝ F z‖ := by
  refine hemisphere_interior_norm_fderiv_ge_of_rigidMotion hF hmaps hdiff hsph
    (hemisphereAlign ν₀) (fun w hw ↦ ?_) hp_ext hq_ext hz
  rw [unitNormal3_comp_of_cross (hemisphereAlign_cross ν₀) hF hw]
  have he2 : (hemisphereAlign ν₀ (unitNormal3 F w)) 2 =
      ⟪hemisphereAlign ν₀ (unitNormal3 F w), EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ := by
    rw [← EuclideanSpace.basisFun_inner (Fin 3) ℝ (hemisphereAlign ν₀ (unitNormal3 F w)) 2,
      real_inner_comm]
  rw [he2, ← neg_neg (EuclideanSpace.basisFun (Fin 3) ℝ 2), inner_neg_right,
    ← hemisphereAlign_apply_self hν₀, LinearIsometryEquiv.inner_map_map]
  linarith only [hhem w hw]

/-- **Corollary `cor:hemisphere-lipschitz` (intrinsic Lipschitz bound, `main.tex:927-964`)**:
if `F : 𝔻 → B³` is a conformal minimal embedding satisfying a uniform interior lower bound
`c₀ ≤ ‖dF(z)‖` (`0 < c₀`), then `‖z - w‖ ≤ c₀⁻¹ * d_{F(𝔻)}(F z, F w)` for all `z, w ∈ 𝔻`. -/
theorem inverse_lipschitz_of_interior_norm_fderiv_ge {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F)
    (hF_emb : Topology.IsEmbedding ((ball (0 : ℂ) 1).domRestrict F))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hbd : ∀ z ∈ ball (0 : ℂ) 1, c₀ ≤ ‖fderiv ℝ F z‖)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖z - w‖ ≤ c₀⁻¹ * intrinsicSurfaceDist F (F z) (F w) := by
  have hne : ((fun σ ↦ TauCeti.densityLength (fun _ ↦ (1 : ℝ)) σ 0 1) ''
      {σ : ℝ → EuclideanSpace ℝ (Fin 3) |
        ContDiffOn ℝ 1 σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (F '' ball (0 : ℂ) 1) ∧
        σ 0 = F z ∧ σ 1 = F w}).Nonempty := by
    obtain ⟨σ, hσ⟩ := exists_admissible_curve hF hz hw
    exact ⟨_, ⟨σ, hσ, rfl⟩⟩
  have hle_all : ∀ L ∈ (fun σ ↦ TauCeti.densityLength (fun _ ↦ (1 : ℝ)) σ 0 1) ''
      {σ : ℝ → EuclideanSpace ℝ (Fin 3) |
        ContDiffOn ℝ 1 σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (F '' ball (0 : ℂ) 1) ∧
        σ 0 = F z ∧ σ 1 = F w}, c₀ * ‖z - w‖ ≤ L := by
    rintro _ ⟨σ, ⟨hσ_c1, hσ_img, hσ0, hσ1⟩, rfl⟩
    let γ : ℝ → ℂ := Function.invFunOn F (ball (0 : ℂ) 1) ∘ σ
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦
      Function.invFunOn_mem (hσ_img ht)
    have hFγ : ∀ t ∈ Icc (0 : ℝ) 1, F (γ t) = σ t := fun t ht ↦
      Function.invFunOn_eq (hσ_img ht)
    have hγ0 : γ 0 = z := congrArg Subtype.val (hF_emb.injective
      (a₁ := ⟨γ 0, hγ_mem 0 ⟨le_rfl, zero_le_one⟩⟩) (a₂ := ⟨z, hz⟩) (by
        change F (γ 0) = F z; rw [hFγ 0 ⟨le_rfl, zero_le_one⟩, hσ0]))
    have hγ1 : γ 1 = w := congrArg Subtype.val (hF_emb.injective
      (a₁ := ⟨γ 1, hγ_mem 1 ⟨zero_le_one, le_rfl⟩⟩) (a₂ := ⟨w, hw⟩) (by
        change F (γ 1) = F w; rw [hFγ 1 ⟨zero_le_one, le_rfl⟩, hσ1]))
    have hγ_cont : ContinuousOn γ (Icc 0 1) := by
      let γ₀ : Icc (0 : ℝ) 1 → ball (0 : ℂ) 1 := fun t ↦ ⟨γ t.1, hγ_mem t.1 t.2⟩
      have hcomp : Continuous ((ball (0 : ℂ) 1).domRestrict F ∘ γ₀) := by
        rw [show (ball (0 : ℂ) 1).domRestrict F ∘ γ₀ = fun t : Icc (0 : ℝ) 1 ↦ σ t.1 from
          funext fun t ↦ hFγ t.1 t.2]
        exact continuousOn_iff_continuous_domRestrict.mp hσ_c1.continuousOn
      have hcont₀ : Continuous γ₀ := hF_emb.continuous_iff.mpr hcomp
      exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hcont₀)
    have hγ_diff : ∀ t ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ γ t ∧ fderiv ℝ F (γ t) (deriv γ t) = deriv σ t := by
      intro t ht
      have hz₀ : γ t ∈ ball (0 : ℂ) 1 := hγ_mem t ⟨ht.1.le, ht.2.le⟩
      set a := ‖fderiv ℝ F (γ t)‖ ^ 2
      have ha_ne : ‖fderiv ℝ F (γ t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hF.norm_fderiv_pos hz₀).ne'
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
        (a⁻¹ : ℝ) • ((innerSL ℝ (fderiv ℝ F (γ t) 1)).smulRight (1 : ℂ) +
          (innerSL ℝ (fderiv ℝ F (γ t) I)).smulRight I)
      have hLF : L.comp (fderiv ℝ F (γ t)) = ContinuousLinearMap.id ℝ ℂ := by
        have h0 : ⟪fderiv ℝ F (γ t) I, fderiv ℝ F (γ t) 1⟫_ℝ = 0 := by
          rw [real_inner_comm, hF.inner_fderiv_one_I hz₀]
        have hL1 : L (fderiv ℝ F (γ t) 1) = 1 := by
          dsimp only [L, a]
          rw [smul_apply, add_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
            hF.norm_fderiv_one hz₀, h0, zero_smul, add_zero, smul_smul,
            inv_mul_cancel₀ ha_ne, one_smul]
        have hLI : L (fderiv ℝ F (γ t) I) = I := by
          dsimp only [L, a]
          rw [smul_apply, add_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
            hF.norm_fderiv_I hz₀, hF.inner_fderiv_one_I hz₀, zero_smul, zero_add, smul_smul,
            inv_mul_cancel₀ ha_ne, one_smul]
        ext1 v
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
        conv_lhs => rw [ContinuousLinearMap.comp_apply, hv, map_add, map_smul, map_smul,
          map_add, map_smul, map_smul, hL1, hLI]
        rw [ContinuousLinearMap.id_apply, ← hv]
      let g : ℂ → ℂ := L ∘ F
      have hg_cd : ContDiffAt ℝ 2 g (γ t) :=
        L.contDiff.contDiffAt.comp (γ t)
          (hF.harmonicOnNhd.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz₀))
      have hg_fd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) (γ t) := by
        have h1 := L.hasFDerivAt.comp (γ t) (hF.differentiableAt hz₀).hasFDerivAt
        rwa [show L.comp (fderiv ℝ F (γ t)) = ContinuousLinearMap.id ℝ ℂ from hLF] at h1
      have hg_strict := hg_cd.hasStrictFDerivAt hg_fd (by norm_num)
      let φ := hg_strict.toOpenPartialHomeomorph g
      have hγt_src : γ t ∈ φ.source := hg_strict.mem_toOpenPartialHomeomorph_source
      have hφ_coe : ⇑φ = g := hg_strict.toOpenPartialHomeomorph_coe
      have hφt_tgt : φ (γ t) ∈ φ.target := by
        rw [hφ_coe]
        exact hg_strict.image_mem_toOpenPartialHomeomorph_target
      have hφ_symm_diff : DifferentiableAt ℝ φ.symm (L (σ t)) := by
        have hsymm := φ.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ ℂ) hφt_tgt (by
          rw [φ.left_inv hγt_src, hφ_coe]; exact hg_fd)
        rw [hφ_coe] at hsymm
        simpa only [g, Function.comp_apply, hFγ t ⟨ht.1.le, ht.2.le⟩] using hsymm.differentiableAt
      have hσ_diff : DifferentiableAt ℝ σ t :=
        (hσ_c1.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt
          (Icc_mem_nhds ht.1 ht.2)
      have hγ_cat : ContinuousAt γ t := hγ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hev_eq : (fun s ↦ φ.symm (L (σ s))) =ᶠ[𝓝 t] γ := by
        filter_upwards [hγ_cat.eventually (φ.open_source.mem_nhds hγt_src),
          Ioo_mem_nhds ht.1 ht.2] with s hs_src hs_Ioo
        have hFs : F (γ s) = σ s := hFγ s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
        have hφs : φ (γ s) = L (σ s) := by
          rw [hφ_coe]; simp [g, hFs]
        rw [← hφs, φ.left_inv hs_src]
      have hγ_d : DifferentiableAt ℝ γ t :=
        (hφ_symm_diff.comp t (L.differentiableAt.comp t hσ_diff)).congr_of_eventuallyEq
          hev_eq.symm
      have hev_Fγ : F ∘ γ =ᶠ[𝓝 t] σ := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hFγ s ⟨hs.1.le, hs.2.le⟩
      have hcomp_d := (hF.differentiableAt hz₀).hasFDerivAt.comp_hasDerivAt t hγ_d.hasDerivAt
      have hcomp_eq : fderiv ℝ F (γ t) (deriv γ t) = deriv (F ∘ γ) t := hcomp_d.deriv.symm
      rw [hcomp_eq, hev_Fγ.deriv_eq]
      exact ⟨hγ_d, rfl⟩
    have hint_σ : IntervalIntegrable (fun t : ℝ ↦ c₀⁻¹ * ‖deriv σ t‖) MeasureTheory.volume 0 1 := by
      have hfd_cont :
          ContinuousOn (fun t : ℝ ↦ c₀⁻¹ * ‖fderivWithin ℝ σ (Icc 0 1) t 1‖) (Icc 0 1) := by
        have happly :
            Continuous (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) :=
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (1 : ℝ)).continuous
        exact continuousOn_const.mul
          (happly.comp_continuousOn
            (hσ_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).norm
      have hint0 :
          IntervalIntegrable (fun t : ℝ ↦ c₀⁻¹ * ‖fderivWithin ℝ σ (Icc 0 1) t 1‖)
            MeasureTheory.volume 0 1 :=
        hfd_cont.intervalIntegrable_of_Icc zero_le_one
      refine hint0.congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one, Filter.EventuallyEq,
        MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hne1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hne1] with t ht_ne ht_Ioc
      have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
      have hσ_diff : DifferentiableAt ℝ σ t :=
        (hσ_c1.differentiableOn one_ne_zero t ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩).differentiableAt
          (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
      have hfw : fderivWithin ℝ σ (Icc 0 1) t = fderiv ℝ σ t :=
        fderivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
      have hd_eq : fderiv ℝ σ t 1 = deriv σ t := by
        simp [hσ_diff.hasDerivAt.hasFDerivAt.fderiv]
      rw [hfw, hd_eq]
    have hIcc : Set.uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have hIoo : Set.uIoo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := Set.uIoo_of_le zero_le_one
    have hdisp := TauCeti.norm_sub_le_densityLength (ρ := fun _ ↦ c₀⁻¹) (γ := σ) (u := γ)
      (a := 0) (b := 1)
      (hIcc ▸ hγ_cont)
      (fun t ht ↦ (hγ_diff t (hIoo ▸ ht)).1.differentiableWithinAt)
      (Filter.Eventually.of_forall fun t ht ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := hIoo ▸ ht
        have hz₀ : γ t ∈ ball (0 : ℂ) 1 := hγ_mem t ⟨ht'.1.le, ht'.2.le⟩
        have hstep : c₀ * ‖deriv γ t‖ ≤ ‖deriv σ t‖ := by
          rw [← (hγ_diff t ht').2, hF.norm_fderiv_apply hz₀ (deriv γ t)]
          exact mul_le_mul_of_nonneg_right (hbd _ hz₀) (norm_nonneg _)
        exact (le_inv_mul_iff₀ hc₀).mpr hstep)
      hint_σ
    have hlen : TauCeti.densityLength (fun _ ↦ c₀⁻¹) σ 0 1 =
        c₀⁻¹ * TauCeti.densityLength (fun _ ↦ (1 : ℝ)) σ 0 1 := by
      rw [TauCeti.densityLength_def, TauCeti.densityLength_def]
      simp only [one_mul, MeasureTheory.integral_const_mul]
    rw [hγ1, hγ0, norm_sub_rev, hlen] at hdisp
    exact (le_inv_mul_iff₀ hc₀).mp hdisp
  rw [intrinsicSurfaceDist_def]
  exact (le_inv_mul_iff₀ hc₀).mpr (le_csInf hne hle_all)

/-- Any continuous map on `closedBall 0 1` that is injective on `ball 0 1`, maps `ball 0 1`
into `ball 0 1`, and maps `sphere 0 1` into `sphere 0 1` restricts to a topological embedding
on `ball 0 1`. -/
theorem isEmbedding_of_injOn_continuousOn_closedBall {n : ℕ}
    {F : ℂ → EuclideanSpace ℝ (Fin n)} (hinj : InjOn F (ball (0 : ℂ) 1))
    (hcont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hsph : MapsTo F (sphere (0 : ℂ) 1) (sphere 0 1)) :
    Topology.IsEmbedding ((ball (0 : ℂ) 1).domRestrict F) := by
  let f : ball (0 : ℂ) 1 → EuclideanSpace ℝ (Fin n) := (ball (0 : ℂ) 1).domRestrict F
  have hf_inj : Function.Injective f := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ h ↦ Subtype.ext (hinj hz₁ hz₂ h)
  have hf_cont : Continuous f :=
    continuousOn_iff_continuous_domRestrict.mp (hcont.mono ball_subset_closedBall)
  rw [Topology.isEmbedding_iff, Topology.isInducing_iff]
  refine ⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_, hf_inj⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ?_, fun ⟨t, ht, hpre⟩ ↦ hpre ▸ ht.preimage hf_cont⟩
  let K : Set ℂ := closure (Subtype.val '' Uᶜ)
  have hK_sub : K ⊆ closedBall (0 : ℂ) 1 := by
    refine closure_minimal (fun w hw ↦ ?_) Metric.isClosed_closedBall
    rcases hw with ⟨⟨w, hw⟩, _, rfl⟩
    exact ball_subset_closedBall hw
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hK_sub
  have hFK_cl : IsClosed (F '' K) :=
    (hK_cpct.image_of_continuousOn (hcont.mono hK_sub)).isClosed
  have hpre : f ⁻¹' (F '' K) = Uᶜ := by
    ext ⟨z, hz⟩
    refine ⟨?_, fun hzU ↦ ⟨z, subset_closure ⟨⟨z, hz⟩, hzU, rfl⟩, rfl⟩⟩
    rintro ⟨w, hwK, hwF⟩
    have hwF' : F w = F z := hwF
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp (hK_sub hwK)) with hlt | heq
      · exact mem_ball_zero_iff.mpr hlt
      · have hFw := mem_sphere_zero_iff_norm.mp (hsph (mem_sphere_zero_iff_norm.mpr heq))
        have hFz := mem_ball_zero_iff.mp (hmaps hz)
        exact absurd (hwF' ▸ hFw) hFz.ne
    have hwz : w = z := hinj hw_ball hz hwF'
    have hUcl : IsClosed (Uᶜ : Set (ball (0 : ℂ) 1)) := isClosed_compl_iff.mpr hU
    obtain ⟨C, hC_cl, hC_pre⟩ := isClosed_induced_iff.mp hUcl
    have hKC : K ⊆ C := closure_minimal (fun x hx ↦ by
      rcases hx with ⟨⟨x, hx⟩, hxU, rfl⟩
      rw [← hC_pre] at hxU
      exact hxU) hC_cl
    have hzC : z ∈ C := hKC (hwz ▸ hwK)
    rw [← hC_pre]
    exact hzC
  exact ⟨(F '' K)ᶜ, hFK_cl.isOpen_compl, by rw [Set.preimage_compl, hpre, compl_compl]⟩

/-- **Corollary `cor:hemisphere-lipschitz` (`main.tex:919-964`)**: for a conformal minimal
embedding `F : 𝔻 → B³` whose unit normals lie in an open hemisphere `{n : ⟪n, ν₀⟫ > 0}`,
extending differentiably to `𝕋` with `F(𝕋) ⊂ 𝕊²` and with Weierstrass data extending continuously
to `closedBall 0 1`, `F⁻¹ : F(𝔻) → 𝔻` is Lipschitz continuous with respect to
`intrinsicSurfaceDist`: `‖z - w‖ ≤ 2 ((1 + ‖F 0‖) / (1 - ‖F 0‖)) * d_{F(𝔻)}(F z, F w)`. -/
theorem hemisphere_inverse_lipschitz {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    (hF_emb : Topology.IsEmbedding ((ball (0 : ℂ) 1).domRestrict F))
    (hdiff : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ∃ dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ)
    (hsph : MapsTo F (sphere (0 : ℂ) 1) (sphere 0 1))
    {ν₀ : EuclideanSpace ℝ (Fin 3)} (hν₀ : ‖ν₀‖ = 1)
    (hhem : ∀ z ∈ ball (0 : ℂ) 1, 0 < ⟪unitNormal3 F z, ν₀⟫_ℝ)
    (hp_ext : ∃ p_ext : ℂ → ℂ,
      ContinuousOn p_ext (closedBall (0 : ℂ) 1) ∧
      EqOn p_ext (weierstrassP (hemisphereAlign ν₀ ∘ F)) (ball 0 1))
    (hq_ext : ∃ q_ext : ℂ → ℂ,
      ContinuousOn q_ext (closedBall (0 : ℂ) 1) ∧
      EqOn q_ext (weierstrassQ (hemisphereAlign ν₀ ∘ F)) (ball 0 1)) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ‖z - w‖ ≤ 2 * ((1 + ‖F 0‖) / (1 - ‖F 0‖)) * intrinsicSurfaceDist F (F z) (F w)) ∧
    (∀ x ∈ F '' ball (0 : ℂ) 1, ∀ y ∈ F '' ball (0 : ℂ) 1,
      ‖Function.invFunOn F (ball (0 : ℂ) 1) x - Function.invFunOn F (ball (0 : ℂ) 1) y‖ ≤
        2 * ((1 + ‖F 0‖) / (1 - ‖F 0‖)) * intrinsicSurfaceDist F x y) := by
  have hF0 : ‖F 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (by simp))
  set c₀ : ℝ := (1 / 2 : ℝ) * ((1 - ‖F 0‖) / (1 + ‖F 0‖))
  have hc₀ : 0 < c₀ :=
    mul_pos (by norm_num) (div_pos (sub_pos.mpr hF0) (by linarith only [norm_nonneg (F 0)]))
  have hc₀_inv : c₀⁻¹ = 2 * ((1 + ‖F 0‖) / (1 - ‖F 0‖)) := by
    have h1 : (1 : ℝ) - ‖F 0‖ ≠ 0 := (sub_pos.mpr hF0).ne'
    have h2 : (1 : ℝ) + ‖F 0‖ ≠ 0 := by linarith only [norm_nonneg (F 0)]
    rw [show c₀ = (1 / 2 : ℝ) * ((1 - ‖F 0‖) / (1 + ‖F 0‖)) from rfl]
    field_simp
  have hbd : ∀ z ∈ ball (0 : ℂ) 1, c₀ ≤ ‖fderiv ℝ F z‖ := fun z hz ↦
    hemisphere_interior_norm_fderiv_ge hF hmaps hdiff hsph hν₀ hhem hp_ext hq_ext hz
  have hmain : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ‖z - w‖ ≤ 2 * ((1 + ‖F 0‖) / (1 - ‖F 0‖)) * intrinsicSurfaceDist F (F z) (F w) := by
    intro z hz w hw
    rw [← hc₀_inv]
    exact inverse_lipschitz_of_interior_norm_fderiv_ge hF hF_emb hc₀ hbd hz hw
  refine ⟨hmain, fun x hx y hy ↦ ?_⟩
  have hstep := hmain _ (Function.invFunOn_mem hx) _ (Function.invFunOn_mem hy)
  rwa [Function.invFunOn_eq hx, Function.invFunOn_eq hy] at hstep

/-- Explicit non-centered conformal minimal disk in `ℝ³` (`a = 1/2`, equatorial plane) jointly
satisfying all hypotheses of `hemisphere_interior_norm_fderiv_ge` and
`hemisphere_inverse_lipschitz`, with `‖F 0‖ = 1/2`, interior differential bound
`1 / 6 ≤ ‖dF(z)‖`, and inverse Lipschitz bound `‖z - w‖ ≤ 6 * d_{F(𝔻)}(F z, F w)`. -/
theorem witness_hemisphere_lipschitz :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun z ↦ z.re • b 0 + z.im • b 1
        map_add' := fun _ _ ↦ by simp [add_smul]; abel
        map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul]
        norm_map' := fun z ↦ by
          change ‖z.re • b 0 + z.im • b 1‖ = ‖z‖
          have hsq : ‖z.re • b 0 + z.im • b 1‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              real_inner_smul_left, real_inner_smul_right, b.orthonormal.1 0, b.orthonormal.1 1,
              b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
            simp only [mul_one, mul_zero, add_zero, sq_abs]
            have h := Complex.normSq_eq_norm_sq z
            rw [Complex.normSq_apply] at h; linarith only [h, sq z.re, sq z.im]
          nlinarith only [hsq, norm_nonneg (z.re • b 0 + z.im • b 1), norm_nonneg z] }
    let F := minimalExtremal ι 1 (1 / 2)
    IsConformalMinimalImmersion F ∧ MapsTo F (ball (0 : ℂ) 1) (ball 0 1) ∧
      Topology.IsEmbedding ((ball (0 : ℂ) 1).domRestrict F) ∧
      ‖F 0‖ = 1 / 2 ∧
      (∀ z ∈ ball (0 : ℂ) 1, (1 / 6 : ℝ) ≤ ‖fderiv ℝ F z‖) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        ‖z - w‖ ≤ 6 * intrinsicSurfaceDist F (F z) (F w)) := by
  intro b ι F
  obtain ⟨hF, hmaps, _, _, hbij, _, _⟩ :=
    minimal_boundary_schwarz_converse ι (mem_sphere_zero_iff_norm.mpr norm_one)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hinj : InjOn F (ball (0 : ℂ) 1) := hbij.injOn
  have hF0_norm : ‖F 0‖ = 1 / 2 := by
    simp [F, minimalExtremal_zero, norm_smul, ι.norm_map]
  let φ : ℂ → ℂ := fun z ↦ (z + (1 / 2 : ℂ)) / (1 + (1 / 2 : ℂ) * z)
  let φ' : ℂ → ℂ := fun z ↦ (3 / 4 : ℂ) / (1 + (1 / 2 : ℂ) * z) ^ 2
  have hF_eq : ∀ z, F z = ι (φ z) := fun z ↦ by
    simp [F, minimalExtremal_formula, φ]
  have hden_ne : ∀ z ∈ closedBall (0 : ℂ) 1, (1 : ℂ) + (1 / 2 : ℂ) * z ≠ 0 := by
    intro z hz h0
    have hlt : ‖(1 / 2 : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith only [mem_closedBall_zero_iff.mp hz]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hlt
    norm_num at hlt
  have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1) :=
    (continuousOn_id.add continuousOn_const).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hden_ne
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    rw [show F = fun z ↦ ι (φ z) from funext hF_eq]
    exact ι.continuous.comp_continuousOn hφ_cont
  have hsph : MapsTo F (sphere (0 : ℂ) 1) (sphere 0 1) := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    rw [mem_sphere_zero_iff_norm, hF_eq, ι.norm_map]
    dsimp only [φ]
    rw [norm_div]
    have hzz : conj ζ * ζ = 1 := by rw [mul_comm, Complex.mul_conj', hζ1]; norm_num
    have hden : (1 : ℂ) + (1 / 2 : ℂ) * ζ = ζ * conj (ζ + (1 / 2 : ℂ)) := by
      rw [map_add, show conj (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat],
        mul_add, mul_comm ζ (conj ζ), hzz, mul_comm ζ]
    have hne_d : ‖ζ + (1 / 2 : ℂ)‖ ≠ 0 := by
      have h1 := norm_ne_zero_iff.mpr (hden_ne ζ (sphere_subset_closedBall hζ))
      rwa [hden, norm_mul, hζ1, one_mul, Complex.norm_conj] at h1
    rw [hden, norm_mul, hζ1, one_mul, Complex.norm_conj, div_self hne_d]
  have hF_emb : Topology.IsEmbedding ((ball (0 : ℂ) 1).domRestrict F) :=
    isEmbedding_of_injOn_continuousOn_closedBall hinj hF_cont hmaps hsph
  have hφ_deriv : ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt φ (φ' z) z := fun z hz ↦ by
    have hnum : HasDerivAt (fun w : ℂ ↦ w + (1 / 2 : ℂ)) 1 z := (hasDerivAt_id z).add_const _
    have hden : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + (1 / 2 : ℂ) * w) (1 / 2 : ℂ) z := by
      simpa using (hasDerivAt_const z 1).fun_add ((hasDerivAt_id z).const_mul (1 / 2 : ℂ))
    convert hnum.fun_div hden (hden_ne z hz) using 1
    dsimp only [φ']; ring
  have hF_fd : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivAt F
        (ι.toContinuousLinearMap.comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (φ' z)).restrictScalars ℝ)) z :=
    fun z hz ↦ by
      rw [show F = fun w ↦ ι (φ w) from funext hF_eq]
      exact ι.toContinuousLinearMap.hasFDerivAt.comp z
        ((hφ_deriv z hz).hasFDerivAt.restrictScalars ℝ)
  have hdiff : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ∃ dFζ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivWithinAt F dFζ (ball (0 : ℂ) 1) ζ :=
    fun ζ hζ ↦ ⟨_, (hF_fd ζ (sphere_subset_closedBall hζ)).hasFDerivWithinAt⟩
  have hb2 : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hι_coord : ∀ w : ℂ, ι w 0 = w.re ∧ ι w 1 = w.im ∧ ι w 2 = 0 := fun w ↦
    ⟨by simp [ι, b, EuclideanSpace.basisFun_apply],
      by simp [ι, b, EuclideanSpace.basisFun_apply],
      by simp [ι, b, EuclideanSpace.basisFun_apply]⟩
  have hhem : ∀ z ∈ ball (0 : ℂ) 1, 0 < ⟪unitNormal3 F z, b 2⟫_ℝ := by
    intro z hz
    have hfdz := (hF_fd z (ball_subset_closedBall hz)).fderiv
    have hf1 : fderiv ℝ F z 1 = ι (φ' z) := by rw [hfdz]; simp
    have hfI : fderiv ℝ F z I = ι (I * φ' z) := by rw [hfdz]; simp
    have hnc2 : (normalCross3 F z) 2 = ‖φ' z‖ ^ 2 := by
      rw [normalCross3_def]
      simp only [Fin.isValue, hf1, hfI, cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.cons_val]
      rw [(hι_coord _).1, (hι_coord _).2.1, (hι_coord _).2.1, (hι_coord _).1]
      have hsq := (Complex.normSq_eq_norm_sq (φ' z)).symm
      rw [Complex.normSq_apply] at hsq
      simp only [Complex.I_mul_re, Complex.I_mul_im]
      linarith only [hsq]
    have hφ'_ne : φ' z ≠ 0 := by
      dsimp only [φ']
      exact div_ne_zero (by norm_num) (pow_ne_zero 2 (hden_ne z (ball_subset_closedBall hz)))
    have hnorm_pos : 0 < ‖normalCross3 F z‖ := norm_pos_iff.mpr (normalCross3_ne_zero hF hz)
    have he2 : ⟪unitNormal3 F z, b 2⟫_ℝ = ‖normalCross3 F z‖⁻¹ * ‖φ' z‖ ^ 2 := by
      rw [unitNormal3_def, real_inner_smul_left, real_inner_comm,
        EuclideanSpace.basisFun_inner (Fin 3) ℝ (normalCross3 F z) 2, hnc2]
    rw [he2]
    exact mul_pos (inv_pos.mpr hnorm_pos) (pow_pos (norm_pos_iff.mpr hφ'_ne) 2)
  have hAlign_base : ∀ (k : Fin 3), k ≠ 2 →
      hemisphereAlign (b 2) (b k) = (if k = 0 then -(b 0) else b k) := by
    intro k hk
    have hne : b 2 ≠ -(b 2) := fun h0 ↦ by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h0
      simp [b, EuclideanSpace.basisFun_apply] at h; norm_num at h
    have hsum : b 2 + b 2 = (2 : ℝ) • b 2 := (two_smul ℝ (b 2)).symm
    have hu2 : ‖b 2 + b 2‖⁻¹ • (b 2 + b 2) = b 2 := by
      rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num), hb2, mul_one, smul_smul]
      norm_num
    simp only [hemisphereAlign, show (EuclideanSpace.basisFun (Fin 3) ℝ 2 : _) = b 2 from rfl,
      hne, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
    have hHH : householderRefl (‖b 2 + b 2‖⁻¹ • (b 2 + b 2)) (by rw [hu2]; exact hb2) (b k) =
        b k := by
      dsimp only [householderRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [hu2, b.orthonormal.2 hk.symm]
      simp
    rw [hHH]
    ext i
    fin_cases i <;> fin_cases k <;> simp_all [reflCoord0, b, EuclideanSpace.basisFun_apply]
  have hA0 : hemisphereAlign (b 2) (b 0) = -(b 0) := by
    simpa using hAlign_base 0 (by decide)
  have hA1 : hemisphereAlign (b 2) (b 1) = b 1 := by
    simpa using hAlign_base 1 (by decide)
  let G := hemisphereAlign (b 2) ∘ F
  have hG_PQ : ∀ z ∈ ball (0 : ℂ) 1,
      weierstrassP G z = -(3 / 2 : ℂ) / (1 + (1 / 2 : ℂ) * z) ^ 2 ∧ weierstrassQ G z = 0 := by
    intro z hz
    have hfdz := (hF_fd z (ball_subset_closedBall hz)).fderiv
    have hA_ι : ∀ w : ℂ, hemisphereAlign (b 2) (ι w) = -(w.re • b 0) + w.im • b 1 := fun w ↦ by
      dsimp [ι]
      rw [map_add, map_smul, map_smul, hA0, hA1, smul_neg]
    have hG1 : fderiv ℝ G z 1 = -((φ' z).re • b 0) + (φ' z).im • b 1 := by
      dsimp only [G]
      rw [linearIsometry_fderiv_comp (hF.differentiableAt hz) 1, hfdz]
      simpa using hA_ι (φ' z)
    have hGI : fderiv ℝ G z I = -((I * φ' z).re • b 0) + (I * φ' z).im • b 1 := by
      dsimp only [G]
      rw [linearIsometry_fderiv_comp (hF.differentiableAt hz) I, hfdz]
      simpa using hA_ι (I * φ' z)
    have hΦ0 : weierstrassPhi G 0 z = -(φ' z) := by
      apply Complex.ext <;>
        simp [weierstrassPhi_def, hG1, hGI, b, EuclideanSpace.basisFun_apply]
    have hΦ1 : weierstrassPhi G 1 z = -I * φ' z := by
      apply Complex.ext <;>
        simp [weierstrassPhi_def, hG1, hGI, b, EuclideanSpace.basisFun_apply]
    have hΦ2 : weierstrassPhi G 2 z = 0 := by
      apply Complex.ext <;>
        simp [weierstrassPhi_def, hG1, hGI, b, EuclideanSpace.basisFun_apply]
    have hP : weierstrassP G z = -(3 / 2 : ℂ) / (1 + (1 / 2 : ℂ) * z) ^ 2 := by
      rw [weierstrassP_def, hΦ0, hΦ1]
      dsimp only [φ']
      calc -φ' z - I * (-I * φ' z)
          = -2 * ((3 / 4 : ℂ) / (1 + (1 / 2 : ℂ) * z) ^ 2) := by
              rw [show -φ' z - I * (-I * φ' z) = -2 * φ' z by
                linear_combination φ' z * I_sq]
        _ = -(3 / 2 : ℂ) / (1 + (1 / 2 : ℂ) * z) ^ 2 := by ring
    exact ⟨hP, by rw [weierstrassQ_def, hΦ2, zero_div]⟩
  have hp_ext : ∃ p_ext : ℂ → ℂ, ContinuousOn p_ext (closedBall (0 : ℂ) 1) ∧
      EqOn p_ext (weierstrassP G) (ball 0 1) :=
    ⟨fun z ↦ -(3 / 2 : ℂ) / (1 + (1 / 2 : ℂ) * z) ^ 2,
      continuousOn_const.div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
        fun z hz ↦ pow_ne_zero 2 (hden_ne z hz),
      fun z hz ↦ (hG_PQ z hz).1.symm⟩
  have hq_ext : ∃ q_ext : ℂ → ℂ, ContinuousOn q_ext (closedBall (0 : ℂ) 1) ∧
      EqOn q_ext (weierstrassQ G) (ball 0 1) :=
    ⟨fun _ ↦ 0, continuousOn_const, fun z hz ↦ (hG_PQ z hz).2.symm⟩
  have hint : ∀ z ∈ ball (0 : ℂ) 1, (1 / 6 : ℝ) ≤ ‖fderiv ℝ F z‖ := fun z hz ↦ by
    have h1 := hemisphere_interior_norm_fderiv_ge hF hmaps hdiff hsph hb2 hhem hp_ext hq_ext hz
    rwa [hF0_norm, show (1 / 2 : ℝ) * ((1 - (1 / 2 : ℝ)) / (1 + 1 / 2)) = 1 / 6 by norm_num] at h1
  have hlip := (hemisphere_inverse_lipschitz hF hmaps hF_emb hdiff hsph hb2 hhem hp_ext hq_ext).1
  refine ⟨hF, hmaps, hF_emb, hF0_norm, hint, fun z hz w hw ↦ ?_⟩
  have h2 := hlip z hz w hw
  rwa [hF0_norm, show (2 : ℝ) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) = 6 by norm_num] at h2

end Papers.arxiv_2509_09471
