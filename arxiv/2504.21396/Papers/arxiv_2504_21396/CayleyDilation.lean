module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2504_21396.ResolventSquares

import PaperLib.Analysis.OperatorDilation.HerglotzNaimark
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Papers.arxiv_2504_21396.SectorPositivity

/-!
# Cayley Contraction and Sz.-Nagy Dilation of Accretive Resolvents (`arxiv-2504.21396`)

Operator-theoretic dilation estimates for accretive unbounded operators on complex Hilbert spaces,
lifting the scalar cutoff positivity in `SectorPositivity` to unbounded resolvents via the Cayley
contraction `V = 2 (-T + 1)⁻¹ - 1` and Sz.-Nagy unitary dilation:

1. `cayleyContraction_norm_le_one`: `‖2 • (-T).resolvent 1 - 1‖ ≤ 1` for accretive `T`.
2. `resolvent_neg_eq_cayley`: representation of `(-T).resolvent s` (`s > 0`) in terms of `V`.
3. `inner_integral_cutoff_resolvent_mem_quarterSector`: every cutoff Balakrishnan integral
   `∫_{ε}^∞ s^{-1/2} (-T).resolvent s ds` has numerical range in `quarterSector`.

## Main declarations

- `Papers.arxiv_2504_21396.cayleyContraction_norm_le_one`: Cayley contraction bound.
- `Papers.arxiv_2504_21396.resolvent_neg_eq_cayley`: Cayley resolvent factorization.
- `Papers.arxiv_2504_21396.inner_integral_cutoff_resolvent_mem_quarterSector`: cutoff
  Balakrishnan quadratic-form sectoriality.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 3, Proposition 3.3 (citing Kato V.3.35 at line 319).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContinuousFunctionalCalculus InnerProductSpace LinearPMap

/-! ### Cayley contraction and Sz.-Nagy dilation of accretive resolvents -/

section CayleyDilation

private lemma complex_norm_add_sq_sub_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * (⟪u, v⟫_ℂ).re := by
  have h1 := @norm_add_sq ℂ H _ _ _ u v
  have h2 := @norm_sub_sq ℂ H _ _ _ u v
  simp only [RCLike.re_to_complex] at h1 h2
  linarith

/-- For an accretive operator `T` on a complex Hilbert space with `1 ∈ (-T).resolventSet`,
the Cayley transform `V := 2 • (-T).resolvent 1 - 1` is a contraction (`‖V‖ ≤ 1`). -/
theorem cayleyContraction_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} (hacc : T.IsAccretive)
    (h1 : (1 : ℂ) ∈ (-T).resolventSet) :
    ‖(2 : ℂ) • (-T).resolvent 1 - 1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let R₁ := (-T).resolvent 1
  have hu_mem : R₁ x ∈ T.domain := LinearPMap.resolvent_mem_domain h1 x
  let u : T.domain := ⟨R₁ x, hu_mem⟩
  have hnegT : (-T) ⟨R₁ x, hu_mem⟩ = R₁ x - x := by
    simpa only [one_smul] using LinearPMap.apply_resolvent h1 x
  have hTu : T u = x - (u : H) := by
    have hneg : (-T) ⟨R₁ x, hu_mem⟩ = -(T u) := rfl
    rw [hneg] at hnegT
    calc T u = -(-(T u)) := (neg_neg _).symm
      _ = -(R₁ x - x) := congrArg (-·) hnegT
      _ = x - (u : H) := by abel
  have hx_eq : x = (u : H) + T u := by rw [hTu]; abel
  have hVx_eq : ((2 : ℂ) • R₁ - 1) x = (u : H) - T u := by
    change (2 : ℂ) • (u : H) - x = (u : H) - T u
    rw [hx_eq, two_smul]; abel
  have hdiff := complex_norm_add_sq_sub_norm_sub_sq (u : H) (T u)
  have hre : 0 ≤ (⟪(u : H), T u⟫_ℂ).re := (LinearPMap.isAccretive_def T).mp hacc u
  rw [← hx_eq, ← hVx_eq] at hdiff
  have hsq : ‖((2 : ℂ) • R₁ - 1) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Cayley factorization of `(-T).resolvent (s : ℂ)` for `s > 0` in terms of
`V = 2 • (-T).resolvent 1 - 1`. -/
theorem resolvent_neg_eq_cayley {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hacc : T.IsAccretive) (h1 : (1 : ℂ) ∈ (-T).resolventSet)
    {s : ℝ} (hs : 0 < s) :
    let V : H →L[ℂ] H := (2 : ℂ) • (-T).resolvent 1 - 1
    let w : ℂ := (((1 - s) / (1 + s) : ℝ) : ℂ)
    IsUnit ((1 : H →L[ℂ] H) - w • V) ∧
      (-T).resolvent (s : ℂ) =
        ((s + 1 : ℝ) : ℂ)⁻¹ • ((1 + V) ∘L Ring.inverse ((1 : H →L[ℂ] H) - w • V)) := by
  intro V w
  have hV_norm : ‖V‖ ≤ 1 := cayleyContraction_norm_le_one hacc h1
  have hw_norm : ‖w‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_one_sub_div_one_add_lt_one hs
  have hwV_norm : ‖w • V‖ < 1 := by
    rw [norm_smul]
    calc ‖w‖ * ‖V‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hV_norm (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hw_norm
  have hunit : IsUnit ((1 : H →L[ℂ] H) - w • V) := by
    rw [← one_mul ((1 : H →L[ℂ] H) - w • V)]
    simpa [one_mul] using isUnit_one_sub_of_norm_lt_one (R := H →L[ℂ] H) hwV_norm
  refine ⟨hunit, ?_⟩
  let U : H →L[ℂ] H := Ring.inverse ((1 : H →L[ℂ] H) - w • V)
  let R₁ : H →L[ℂ] H := (-T).resolvent 1
  have h1V : (1 : H →L[ℂ] H) + V = (2 : ℂ) • R₁ := by
    ext z; simp [V, R₁, two_smul]
  have hs1 : ((s + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s + 1 ≠ 0)
  have hs1_c : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : s + 1 ≠ 0)
  have h1s_c : ((1 : ℂ) + (s : ℂ)) ≠ 0 := by rw [add_comm]; exact hs1_c
  have hQ : LinearPMap.IsResolventAt (-T) (s : ℂ)
      (((s + 1 : ℝ) : ℂ)⁻¹ • ((1 + V) ∘L U)) := by
    have hU_right : ∀ y : H, U y - w • V (U y) = y := fun y ↦ by
      have hmul := congrArg (fun A : H →L[ℂ] H ↦ A y)
        (Ring.mul_inverse_cancel ((1 : H →L[ℂ] H) - w • V) hunit)
      simpa [sub_apply, smul_apply] using hmul
    have hU_left : ∀ z : H, U (z - w • V z) = z := fun z ↦ by
      have hmul := congrArg (fun A : H →L[ℂ] H ↦ A z)
        (Ring.inverse_mul_cancel ((1 : H →L[ℂ] H) - w • V) hunit)
      simpa [sub_apply, smul_apply] using hmul
    have h1w : (1 : ℂ) + w = (2 : ℂ) * ((s + 1 : ℝ) : ℂ)⁻¹ := by
      dsimp only [w]
      push_cast
      rw [show (1 : ℂ) + (s : ℂ) = (s : ℂ) + 1 by ring]
      field_simp [hs1_c]
      ring
    have h2w : (2 : ℂ) * w = ((s + 1 : ℝ) : ℂ)⁻¹ * (2 : ℂ) * ((1 - s : ℝ) : ℂ) := by
      dsimp only [w]
      push_cast
      rw [show (1 : ℂ) + (s : ℂ) = (s : ℂ) + 1 by ring]
      field_simp [hs1_c]
    have hmem_fn : ∀ y : H, (((s + 1 : ℝ) : ℂ)⁻¹ • ((1 + V) ∘L U)) y ∈ (-T).domain := fun y ↦ by
      rw [smul_apply, ContinuousLinearMap.comp_apply, h1V, smul_apply, smul_smul]
      exact (-T).domain.smul_mem _ (LinearPMap.resolvent_mem_domain h1 (U y))
    refine ⟨hmem_fn, fun y ↦ ?_, fun x ↦ ?_⟩
    · set z := U y
      have hmem1 : R₁ z ∈ (-T).domain := LinearPMap.resolvent_mem_domain h1 z
      let q : (-T).domain := (((s + 1 : ℝ) : ℂ)⁻¹ * (2 : ℂ)) • ⟨R₁ z, hmem1⟩
      have hq_val : (((s + 1 : ℝ) : ℂ)⁻¹ • ((1 + V) ∘L U)) y = (q : H) := by
        rw [smul_apply, ContinuousLinearMap.comp_apply, h1V, smul_apply, smul_smul]
        rfl
      have hmap : (-T) ⟨(((s + 1 : ℝ) : ℂ)⁻¹ • ((1 + V) ∘L U)) y, hmem_fn y⟩ =
          (((s + 1 : ℝ) : ℂ)⁻¹ * (2 : ℂ)) • (R₁ z - z) := by
        have hdom_eq : (⟨(((s + 1 : ℝ) : ℂ)⁻¹ • ((1 + V) ∘L U)) y, hmem_fn y⟩ : (-T).domain) = q :=
          Subtype.ext hq_val
        rw [hdom_eq, LinearPMap.map_smul, show (-T) ⟨R₁ z, hmem1⟩ = R₁ z - z from by
          simpa using LinearPMap.apply_resolvent h1 z]
      rw [hmap, hq_val]
      have hVz : V z = (2 : ℂ) • R₁ z - z := by simp [V, R₁, two_smul]
      have hyz : y = (1 + w) • z - ((2 : ℂ) * w) • R₁ z := by
        have h := hU_right y
        rw [hVz, smul_sub] at h
        calc y = z - (w • ((2 : ℂ) • R₁ z) - w • z) := h.symm
          _ = (1 + w) • z - ((2 : ℂ) * w) • R₁ z := by
            rw [add_smul, one_smul, smul_smul, mul_comm w 2]; abel
      rw [hyz, h1w, h2w]
      let c := ((s + 1 : ℝ) : ℂ)⁻¹ * (2 : ℂ)
      change (s : ℂ) • (c • R₁ z) - c • (R₁ z - z) =
        ((2 : ℂ) * ((s + 1 : ℝ) : ℂ)⁻¹) • z - (c * ((1 - s : ℝ) : ℂ)) • R₁ z
      have hc1 : (s : ℂ) * c - c = -(c * ((1 - s : ℝ) : ℂ)) := by
        dsimp only [c]; push_cast; field_simp [hs1_c]; ring
      have hc2 : c = (2 : ℂ) * ((s + 1 : ℝ) : ℂ)⁻¹ := mul_comm _ _
      calc (s : ℂ) • (c • R₁ z) - c • (R₁ z - z)
          = ((s : ℂ) * c) • R₁ z - (c • R₁ z - c • z) := by rw [smul_smul, smul_sub]
        _ = ((s : ℂ) * c - c) • R₁ z + c • z := by rw [sub_smul]; abel
        _ = ((2 : ℂ) * ((s + 1 : ℝ) : ℂ)⁻¹) • z - (c * ((1 - s : ℝ) : ℂ)) • R₁ z := by
            rw [hc1, neg_smul, ← hc2]; abel
    · let y := (s : ℂ) • (x : H) - (-T) x
      let z := (((1 + s : ℝ) / 2 : ℝ) : ℂ) • ((x : H) - (-T) x)
      have hR1x : R₁ ((x : H) - (-T) x) = (x : H) := by
        simpa only [one_smul] using LinearPMap.resolvent_smul_sub_apply h1 x
      have hR1z : R₁ z = (((1 + s : ℝ) / 2 : ℝ) : ℂ) • (x : H) := by
        simp only [z, map_smul, hR1x]
      have hVz : V z = (2 : ℂ) • R₁ z - z := by simp [V, R₁, two_smul]
      have hzw : z - w • V z = y := by
        have hc1 : (((1 + s : ℝ) / 2 : ℝ) : ℂ) + w * (((1 + s : ℝ) / 2 : ℝ) : ℂ) = 1 := by
          dsimp only [w]; push_cast; field_simp [h1s_c]; ring
        have hc2 : w * ((2 : ℂ) * (((1 + s : ℝ) / 2 : ℝ) : ℂ)) = 1 - (s : ℂ) := by
          dsimp only [w]; push_cast; field_simp [h1s_c]
        calc z - w • V z
            = z - (w • ((2 : ℂ) • R₁ z) - w • z) := by rw [hVz, smul_sub]
          _ = z - ((w * ((2 : ℂ) * (((1 + s : ℝ) / 2 : ℝ) : ℂ))) • (x : H) -
                (w * (((1 + s : ℝ) / 2 : ℝ) : ℂ)) • ((x : H) - (-T) x)) := by
              rw [hR1z, smul_smul, smul_smul, mul_assoc]
              dsimp only [z]
              rw [smul_smul]
          _ = ((((1 + s : ℝ) / 2 : ℝ) : ℂ) + w * (((1 + s : ℝ) / 2 : ℝ) : ℂ)) •
                ((x : H) - (-T) x) - (1 - (s : ℂ)) • (x : H) := by
              dsimp only [z]; rw [hc2, add_smul]; abel
          _ = ((x : H) - (-T) x) - (1 - (s : ℂ)) • (x : H) := by rw [hc1, one_smul]
          _ = (s : ℂ) • (x : H) - (-T) x := by rw [sub_smul, one_smul]; abel
      have hUz : U y = z := by rw [← hzw, hU_left z]
      rw [smul_apply, ContinuousLinearMap.comp_apply, h1V, smul_apply, hUz, hR1z, smul_smul,
        smul_smul]
      have hc : ((s + 1 : ℝ) : ℂ)⁻¹ * (2 : ℂ) * (((1 + s : ℝ) / 2 : ℝ) : ℂ) = 1 := by
        push_cast; rw [show (1 : ℂ) + (s : ℂ) = (s : ℂ) + 1 by ring]; field_simp [hs1_c]
      rw [hc, one_smul]
  have hres := LinearPMap.resolvent_eq_of_isResolventAt hQ
  exact hres

private lemma unitary_clm_mem_unitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) :
    U.toLinearIsometry.toContinuousLinearMap ∈ unitary (K →L[ℂ] K) := by
  let u : K →L[ℂ] K := U.toLinearIsometry.toContinuousLinearMap
  let u_inv : K →L[ℂ] K := U.symm.toLinearIsometry.toContinuousLinearMap
  have hadj : u.adjoint = u_inv := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc ⟪u y, x⟫_ℂ = ⟪U y, U (U.symm x)⟫_ℂ := by simp [u]
      _ = ⟪y, U.symm x⟫_ℂ := U.inner_map_map y (U.symm x)
      _ = ⟪y, u_inv x⟫_ℂ := rfl
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]
  constructor
  · ext x; exact U.symm_apply_apply x
  · ext x; exact U.apply_symm_apply x

private lemma cfcHom_cayleyKernel {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {u : K →L[ℂ] K} (hu_unit : u ∈ unitary (K →L[ℂ] K))
    {s : ℝ} (hs : 0 < s) (f : C(spectrum ℂ u, ℂ))
    (hf : ∀ ζ : spectrum ℂ u, f ζ = cayleyKernel s (ζ : ℂ)) :
    cfcHom (isStarNormal_of_mem_unitary hu_unit) f =
      ((s + 1 : ℝ) : ℂ)⁻¹ •
        ((1 + u) ∘L Ring.inverse ((1 : K →L[ℂ] K) - ((((1 - s) / (1 + s) : ℝ) : ℂ)) • u)) := by
  have hnorm_u : IsStarNormal u := isStarNormal_of_mem_unitary hu_unit
  set w : ℂ := (((1 - s) / (1 + s) : ℝ) : ℂ)
  have hspec : spectrum ℂ u ⊆ Metric.sphere (0 : ℂ) 1 :=
    Unitary.spectrum_subset_circle ⟨u, hu_unit⟩
  have hne : ∀ ζ : spectrum ℂ u, 1 - w * (ζ : ℂ) ≠ 0 := fun ζ ↦ by
    have hζ1 : ‖(ζ : ℂ)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hspec ζ.2
    have hw_lt : ‖w * (ζ : ℂ)‖ < 1 := by
      rw [norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_one_sub_div_one_add_lt_one hs
    intro h0
    have h1 : (1 : ℂ) = w * (ζ : ℂ) := sub_eq_zero.mp h0
    linarith [show (1 : ℝ) = ‖(1 : ℂ)‖ by simp, h1 ▸ hw_lt]
  let denMap : C(spectrum ℂ u, ℂ) :=
    ⟨fun ζ ↦ 1 - w * (ζ : ℂ), continuous_const.sub (continuous_const.mul continuous_subtype_val)⟩
  let invMap : C(spectrum ℂ u, ℂ) :=
    ⟨fun ζ ↦ (1 - w * (ζ : ℂ))⁻¹,
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)).inv₀ hne⟩
  have hden_id : cfcHom hnorm_u denMap = (1 : K →L[ℂ] K) - w • u := by
    have hid : denMap = (1 : C(spectrum ℂ u, ℂ)) -
        w • ((ContinuousMap.id ℂ).restrict (spectrum ℂ u)) := by
      ext ζ; simp [denMap]
    rw [hid, map_sub, map_one, map_smul, cfcHom_id]
  have hmul1 : denMap * invMap = 1 := by
    ext ζ; simp [denMap, invMap, mul_inv_cancel₀ (hne ζ)]
  have hmul2 : invMap * denMap = 1 := by
    ext ζ; simp [denMap, invMap, inv_mul_cancel₀ (hne ζ)]
  have hcfc_mul1 : ((1 : K →L[ℂ] K) - w • u) * cfcHom hnorm_u invMap = 1 := by
    rw [← hden_id, ← map_mul, hmul1, map_one]
  have hcfc_mul2 : cfcHom hnorm_u invMap * ((1 : K →L[ℂ] K) - w • u) = 1 := by
    rw [← hden_id, ← map_mul, hmul2, map_one]
  have hunit_u : IsUnit ((1 : K →L[ℂ] K) - w • u) :=
    ⟨⟨(1 : K →L[ℂ] K) - w • u, cfcHom hnorm_u invMap, hcfc_mul1, hcfc_mul2⟩, rfl⟩
  have hinv_eq : Ring.inverse ((1 : K →L[ℂ] K) - w • u) = cfcHom hnorm_u invMap := by
    calc Ring.inverse ((1 : K →L[ℂ] K) - w • u)
        = Ring.inverse ((1 : K →L[ℂ] K) - w • u) * 1 := (mul_one _).symm
      _ = Ring.inverse ((1 : K →L[ℂ] K) - w • u) *
            (((1 : K →L[ℂ] K) - w • u) * cfcHom hnorm_u invMap) := by rw [hcfc_mul1]
      _ = (Ring.inverse ((1 : K →L[ℂ] K) - w • u) * ((1 : K →L[ℂ] K) - w • u)) *
            cfcHom hnorm_u invMap := (mul_assoc _ _ _).symm
      _ = 1 * cfcHom hnorm_u invMap := by rw [Ring.inverse_mul_cancel _ hunit_u]
      _ = cfcHom hnorm_u invMap := one_mul _
  have hf_eq : f = ((s + 1 : ℝ) : ℂ)⁻¹ •
      ((1 + ((ContinuousMap.id ℂ).restrict (spectrum ℂ u))) * invMap) := by
    ext ζ
    rw [hf ζ, cayleyKernel_def]
    simp [invMap, w, mul_assoc]
  rw [hf_eq, map_smul, map_mul, map_add, map_one, cfcHom_id, ← hinv_eq,
    ContinuousLinearMap.mul_def]

/-- For an accretive operator `T` with `{z | 0 < z.re} ⊆ (-T).resolventSet`, every cutoff
Balakrishnan integral `∫ s in Ioi ε, s^(-1/2) • (-T).resolvent s` (`ε > 0`) has quadratic form
valued in `quarterSector`. -/
theorem inner_integral_cutoff_resolvent_mem_quarterSector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hacc : T.IsAccretive) (hres : ∀ z : ℂ, 0 < z.re → z ∈ (-T).resolventSet)
    {ε : ℝ} (hε : 0 < ε) (x : H) :
    ⟪x, (∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ)) x⟫_ℂ ∈
      quarterSector := by
  have h1 : (1 : ℂ) ∈ (-T).resolventSet := hres 1 (by simp)
  let V : H →L[ℂ] H := (2 : ℂ) • (-T).resolvent 1 - 1
  have hV_norm : ‖V‖ ≤ 1 := cayleyContraction_norm_le_one hacc h1
  obtain ⟨K, _, _, _, ι, U, hpow, _, hinv⟩ := OperatorDilation.szNagy_unitary_dilation hV_norm
  let u_op : K →L[ℂ] K := U.toLinearIsometry.toContinuousLinearMap
  have hu_unit : u_op ∈ unitary (K →L[ℂ] K) := unitary_clm_mem_unitary U
  have hnorm_u : IsStarNormal u_op := isStarNormal_of_mem_unitary hu_unit
  have hspec : spectrum ℂ u_op ⊆ Metric.sphere (0 : ℂ) 1 :=
    Unitary.spectrum_subset_circle ⟨u_op, hu_unit⟩
  let sPos : ℝ → ℝ := fun s ↦ max s (ε / 2)
  have hsPos_pos : ∀ s : ℝ, 0 < sPos s := fun s ↦ lt_of_lt_of_le (half_pos hε) (le_max_right _ _)
  let gFun : ℝ → spectrum ℂ u_op → ℂ := fun s ζ ↦ cayleyKernel (sPos s) (ζ : ℂ)
  have hgFun_cont : ∀ s : ℝ, Continuous (gFun s) := fun s ↦ by
    have hs0 := hsPos_pos s
    have hne : ∀ ζ : spectrum ℂ u_op,
        1 - ((((1 - sPos s) / (1 + sPos s) : ℝ) : ℂ) * (ζ : ℂ)) ≠ 0 := fun ζ ↦ by
      have hζ1 : ‖(ζ : ℂ)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hspec ζ.2
      have hlt : ‖((((1 - sPos s) / (1 + sPos s) : ℝ) : ℂ) * (ζ : ℂ))‖ < 1 := by
        rw [norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_one_sub_div_one_add_lt_one hs0
      intro h0
      have h1' : (1 : ℂ) = (((1 - sPos s) / (1 + sPos s) : ℝ) : ℂ) * (ζ : ℂ) :=
        sub_eq_zero.mp h0
      linarith [show (1 : ℝ) = ‖(1 : ℂ)‖ by simp, h1' ▸ hlt]
    simp_rw [gFun, cayleyKernel_def]
    exact (continuous_const.mul (continuous_const.add continuous_subtype_val)).mul
      ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).inv₀ hne)
  let gMap : ℝ → C(spectrum ℂ u_op, ℂ) := fun s ↦ ⟨gFun s, hgFun_cont s⟩
  have hgMap_cont : ContinuousOn (fun s : ℝ ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • gMap s) (Ioi ε) := by
    refine ContinuousOn.smul (f := fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (g := gMap) ?_ ?_
    · exact fun s hs ↦ (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (lt_trans hε hs).ne')).continuousWithinAt
    · refine Metric.continuousOn_iff.mpr fun s hs δ hδ ↦ ?_
      have hs0 : 0 < s := lt_trans hε hs
      refine ⟨min (s / 2) (δ * s ^ 2 / 4), lt_min (half_pos hs0) (by positivity),
        fun s' hs' hdist ↦ ?_⟩
      have hs'0 : 0 < s' := lt_trans hε hs'
      have hs'_ge : s / 2 ≤ s' := by
        have hlt := lt_of_lt_of_le hdist (min_le_left _ _)
        rw [Real.dist_eq, abs_lt] at hlt
        linarith
      rw [dist_comm]
      have hpos_dist : 0 ≤ (s * s')⁻¹ * |s - s'| := by positivity
      refine ((ContinuousMap.dist_le hpos_dist).mpr fun ζ ↦ ?_).trans_lt ?_
      · have hζ1 : ‖(ζ : ℂ)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hspec ζ.2
        have hsp : sPos s = s := max_eq_left (by linarith [mem_Ioi.mp hs])
        have hsp' : sPos s' = s' := max_eq_left (by linarith [mem_Ioi.mp hs'])
        change dist (cayleyKernel (sPos s) (ζ : ℂ)) (cayleyKernel (sPos s') (ζ : ℂ)) ≤ _
        rw [hsp, hsp']
        exact dist_cayleyKernel_le hs0 hs'0 hζ1
      · have hdist2 : |s - s'| < δ * s ^ 2 / 4 := by
          rw [← Real.dist_eq, dist_comm]
          exact lt_of_lt_of_le hdist (min_le_right _ _)
        calc (s * s')⁻¹ * |s - s'|
            ≤ (s * (s / 2))⁻¹ * |s - s'| :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hs'_ge hs0.le))
                (abs_nonneg _)
          _ = (2 / s ^ 2) * |s - s'| := by ring
          _ < (2 / s ^ 2) * (δ * s ^ 2 / 4) := by gcongr
          _ = δ / 2 := by field_simp [hs0.ne']; ring
          _ < δ := half_lt_self hδ
  have hint_gMap : IntegrableOn (fun s : ℝ ↦ (s ^ (-(1 / 2 : ℝ)) : ℝ) • gMap s) (Ioi ε) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hε).mono'
      (hgMap_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans hε hs
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hnorm_g : ‖gMap s‖ ≤ 1 / s := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ζ ↦ ?_
      have hζ1 : ‖(ζ : ℂ)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hspec ζ.2
      have hsp : sPos s = s := max_eq_left (by linarith [mem_Ioi.mp hs])
      change ‖cayleyKernel (sPos s) (ζ : ℂ)‖ ≤ 1 / s
      rw [hsp]
      exact norm_cayleyKernel_le hs0 hζ1
    refine (mul_le_mul_of_nonneg_left hnorm_g (Real.rpow_nonneg hs0.le _)).trans_eq ?_
    calc s ^ (-(1 / 2 : ℝ)) * (1 / s)
        = s ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ) := by rw [one_div s, Real.rpow_neg_one s]
      _ = s ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hs0]; congr 1; norm_num
  let G_eps : C(spectrum ℂ u_op, ℂ) := ∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • gMap s
  have hG_sector : ∀ ζ : spectrum ℂ u_op, G_eps ζ ∈ quarterSector := fun ζ ↦ by
    let ev : C(spectrum ℂ u_op, ℂ) →L[ℝ] ℂ :=
      (ContinuousMap.evalCLM ℂ ζ).restrictScalars ℝ
    have hev : G_eps ζ = ∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • gMap s ζ := by
      have hcomm := (ev.integral_comp_comm hint_gMap).symm
      exact hcomm
    have hev' : G_eps ζ = ∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel s (ζ : ℂ) := by
      rw [hev]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hsp : sPos s = s := max_eq_left (by linarith [mem_Ioi.mp hs])
      change (s ^ (-(1 / 2 : ℝ)) : ℝ) • cayleyKernel (sPos s) (ζ : ℂ) = _
      rw [hsp]
    rw [hev']
    exact integral_cutoff_mem_quarterSector hε (hspec ζ.2)
  let cfcCLM : C(spectrum ℂ u_op, ℂ) →L[ℝ] (K →L[ℂ] K) :=
    ({ toLinearMap := (cfcHom hnorm_u).toLinearMap
       cont := cfcHom_continuous hnorm_u } :
      C(spectrum ℂ u_op, ℂ) →L[ℂ] (K →L[ℂ] K)).restrictScalars ℝ
  let ι_clm : H →L[ℂ] K := ι.toContinuousLinearMap
  let compCLM : (K →L[ℂ] K) →L[ℝ] (H →L[ℂ] H) :=
    ((ContinuousLinearMap.compL ℂ H K H ι_clm.adjoint).comp
      ((ContinuousLinearMap.compL ℂ H K K).flip ι_clm)).restrictScalars ℝ
  have hcomp_one : ι_clm.adjoint ∘L (1 : K →L[ℂ] K) ∘L ι_clm = (1 : H →L[ℂ] H) := by
    simpa [u_op, ι_clm] using hpow 0
  have hcomp_u : ι_clm.adjoint ∘L u_op ∘L ι_clm = V := by
    simpa [u_op, ι_clm] using hpow 1
  have hslice_eq : ∀ s ∈ Ioi ε,
      compCLM (cfcCLM (gMap s)) = (-T).resolvent (s : ℂ) := fun s hs ↦ by
    have hs0 : 0 < s := lt_trans hε hs
    have hsp : sPos s = s := max_eq_left (by linarith [mem_Ioi.mp hs])
    have hcfc := cfcHom_cayleyKernel hu_unit hs0 (gMap s) fun ζ ↦ by
      change cayleyKernel (sPos s) (ζ : ℂ) = cayleyKernel s (ζ : ℂ)
      rw [hsp]
    have hres_cay := resolvent_neg_eq_cayley hacc h1 hs0
    rw [hres_cay.2]
    change ι_clm.adjoint ∘L cfcHom hnorm_u (gMap s) ∘L ι_clm =
      ((s + 1 : ℝ) : ℂ)⁻¹ •
        ((1 + V) ∘L Ring.inverse ((1 : H →L[ℂ] H) - ((((1 - s) / (1 + s) : ℝ) : ℂ)) • V))
    rw [hcfc]
    set w : ℂ := (((1 - s) / (1 + s) : ℝ) : ℂ)
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_one_sub_div_one_add_lt_one hs0
    obtain ⟨hunitV, hunitU, hinv_comp⟩ := hinv w hw_ball
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    congr 1
    by_cases hs1 : s = 1
    · subst hs1
      have hw0 : ((((1 - (1 : ℝ)) / (1 + 1) : ℝ) : ℂ)) = 0 := by simp
      change ι_clm.adjoint ∘L
          ((1 + u_op) ∘L Ring.inverse ((1 : K →L[ℂ] K) -
            ((((1 - (1 : ℝ)) / (1 + 1) : ℝ) : ℂ)) • u_op)) ∘L ι_clm =
        (1 + V) ∘L Ring.inverse ((1 : H →L[ℂ] H) -
          ((((1 - (1 : ℝ)) / (1 + 1) : ℝ) : ℂ)) • V)
      rw [hw0, zero_smul, zero_smul, sub_zero, sub_zero, Ring.inverse_one, Ring.inverse_one,
        ← ContinuousLinearMap.mul_def (1 + u_op) 1, mul_one,
        ← ContinuousLinearMap.mul_def (1 + V) 1, mul_one,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hcomp_one, hcomp_u]
    · have hw_ne : w ≠ 0 := by
        dsimp only [w]
        rw [Complex.ofReal_ne_zero]
        exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hs1)) (by linarith)
      have hfactor_u : (1 + u_op) ∘L Ring.inverse ((1 : K →L[ℂ] K) - w • u_op) =
          w⁻¹ • ((1 + w) • Ring.inverse ((1 : K →L[ℂ] K) - w • u_op) - 1) := by
        let Rw := Ring.inverse ((1 : K →L[ℂ] K) - w • u_op)
        have hRw_right : ((1 : K →L[ℂ] K) - w • u_op) * Rw = 1 :=
          Ring.mul_inverse_cancel _ hunitU
        have hlin : w • (1 + u_op) = (1 + w) • (1 : K →L[ℂ] K) - ((1 : K →L[ℂ] K) - w • u_op) := by
          rw [add_smul, one_smul, smul_add]; abel
        have hmul_w : w • ((1 + u_op) * Rw) = (1 + w) • Rw - 1 := by
          calc w • ((1 + u_op) * Rw)
              = (w • (1 + u_op)) * Rw := (smul_mul_assoc w _ _).symm
            _ = ((1 + w) • (1 : K →L[ℂ] K) - ((1 : K →L[ℂ] K) - w • u_op)) * Rw := by rw [hlin]
            _ = (1 + w) • Rw - (((1 : K →L[ℂ] K) - w • u_op) * Rw) := by
                rw [sub_mul, smul_mul_assoc, one_mul]
            _ = (1 + w) • Rw - 1 := by rw [hRw_right]
        have hres' := congrArg (w⁻¹ • ·) hmul_w
        rwa [smul_smul, inv_mul_cancel₀ hw_ne, one_smul, ContinuousLinearMap.mul_def] at hres'
      have hfactor_V : (1 + V) ∘L Ring.inverse ((1 : H →L[ℂ] H) - w • V) =
          w⁻¹ • ((1 + w) • Ring.inverse ((1 : H →L[ℂ] H) - w • V) - 1) := by
        let Rw := Ring.inverse ((1 : H →L[ℂ] H) - w • V)
        have hRw_right : ((1 : H →L[ℂ] H) - w • V) * Rw = 1 :=
          Ring.mul_inverse_cancel _ hunitV
        have hlin : w • (1 + V) = (1 + w) • (1 : H →L[ℂ] H) - ((1 : H →L[ℂ] H) - w • V) := by
          rw [add_smul, one_smul, smul_add]; abel
        have hmul_w : w • ((1 + V) * Rw) = (1 + w) • Rw - 1 := by
          calc w • ((1 + V) * Rw)
              = (w • (1 + V)) * Rw := (smul_mul_assoc w _ _).symm
            _ = ((1 + w) • (1 : H →L[ℂ] H) - ((1 : H →L[ℂ] H) - w • V)) * Rw := by rw [hlin]
            _ = (1 + w) • Rw - (((1 : H →L[ℂ] H) - w • V) * Rw) := by
                rw [sub_mul, smul_mul_assoc, one_mul]
            _ = (1 + w) • Rw - 1 := by rw [hRw_right]
        have hres' := congrArg (w⁻¹ • ·) hmul_w
        rwa [smul_smul, inv_mul_cancel₀ hw_ne, one_smul, ContinuousLinearMap.mul_def] at hres'
      rw [hfactor_u, hfactor_V]
      simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      rw [hcomp_one]
      have hinv_u : ι_clm.adjoint ∘L Ring.inverse ((1 : K →L[ℂ] K) - w • u_op) ∘L ι_clm =
          Ring.inverse ((1 : H →L[ℂ] H) - w • V) := by
        simpa [u_op, ι_clm] using hinv_comp
      rw [hinv_u]
  have hint_res : compCLM (cfcCLM G_eps) =
      ∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ) := by
    have hcomm := ((compCLM.comp cfcCLM).integral_comp_comm hint_gMap).symm
    refine hcomm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    change compCLM (cfcCLM ((s ^ (-(1 / 2 : ℝ)) : ℝ) • gMap s)) = _
    rw [map_smul, map_smul, hslice_eq s hs]
  have hinner_eq : ⟪x, (∫ s in Ioi ε, (s ^ (-(1 / 2 : ℝ)) : ℝ) • (-T).resolvent (s : ℂ)) x⟫_ℂ =
      ⟪ι x, cfcHom hnorm_u G_eps (ι x)⟫_ℂ := by
    rw [← hint_res]
    change ⟪x, (ι_clm.adjoint ∘L cfcHom hnorm_u G_eps ∘L ι_clm) x⟫_ℂ = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hinner_eq]
  exact cfcHom_mem_quarterSector hnorm_u G_eps hG_sector (ι x)

end CayleyDilation

end Papers.arxiv_2504_21396
