/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03381.Defs

/-!
# Intrinsic Rescaling and Weak Formulation on $B_1$

This module formalizes Section 3.1 (`\label{eq3.4}`--`\label{eq3.6}`) of
Savchenko--Skrypnik--Yevgenieva (`arXiv:2505.03381`).

1. **Intrinsic coordinate rescaling**:
   `anisotropicBoxHalfSide`, `anisotropicRescaleMap` (`Φ`), `anisotropicRescaleInv` (`Ψ`),
   `anisotropicRescaleHomeomorph`, derivatives, determinants, and change-of-variables set integrals
   sending `openCube (0 : Fin N → ℝ) 1` (`B_1`) onto `anisotropicBox hN p ω x₀ ρ` (`V`).
2. **Rescaled functions `ũ⁻`, `ũ⁺`**:
   `anisotropicRescale`, `anisotropicRescaleMinus`, and `anisotropicRescalePlus`, together with
   their almost-everywhere values and partial derivatives on `B_1`, `MemAnisotropicW1p`
   membership, and `[0, 1]` bounds under `essOscOn ≤ ω`.
3. **Rescaled elliptic PDE on `B_1`**:
   `anisotropicRescaleCoeff` (`ã(s)`) and `anisotropicRescaleSource` (`f̃(s)`) with scaling
   factor `κ := ρ ^ pMax hN p / ω ^ (pMax hN p - 1)` and sign `s ∈ {1, -1}` (`s = 1` for `ũ⁻`,
   `s = -1` for `ũ⁺`), preserving `IsAnisotropicEllipticCoeff` with the identical constants
   `K₁, K₂`, satisfying `IsWeakSolution` / `IsBoundedWeakSolution` on `B_1`, and scaling
   `∫ |f̃(s)| = ω ^ (1 - N) * ∫ |f|`.

## Main declarations

* `anisotropicBoxHalfSide`, `anisotropicRescaleMap`, `anisotropicRescaleInv`,
  `anisotropicRescaleHomeomorph`.
* `setIntegral_image_anisotropicRescaleMap`, `setIntegral_anisotropicBox_eq`.
* `anisotropicRescale`, `anisotropicRescaleMinus`, `anisotropicRescalePlus`.
* `anisotropicRescaleCoeff`, `anisotropicRescaleSource`,
  `isAnisotropicEllipticCoeff_anisotropicRescaleCoeff`, `setIntegral_abs_anisotropicRescaleSource`,
  `isWeakSolution_anisotropicRescaleMinus`, `isWeakSolution_anisotropicRescalePlus`,
  `isBoundedWeakSolution_anisotropicRescaleMinus`, `isBoundedWeakSolution_anisotropicRescalePlus`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.1 (`\label{eq3.4}`--`\label{eq3.6}`): `anisotropicRescaleMap`,
    `anisotropicRescaleMinus`, `anisotropicRescalePlus`, `anisotropicRescaleCoeff`,
    `anisotropicRescaleSource`, `isAnisotropicEllipticCoeff_anisotropicRescaleCoeff`,
    `isWeakSolution_anisotropicRescaleMinus`, `isWeakSolution_anisotropicRescalePlus`.

## Formalization notes

* `main.tex` (Section 3.1, line 293): inside the proof of
  `\label{pr3.1}`, the source writes `\tilde{f}(x) := (\rho / \omega)^{p_N} (x_{1,0} + \dots)`
  (omitting the function `f` and writing `(\rho / \omega)^{p_N}` instead of
  `\rho^{p_N} / \omega^{p_N - 1}`). With the exact factor
  `\kappa = \rho^{p_{\max}} / \omega^{p_{\max} - 1}`, `\tilde{a}(s)` satisfies `\label{eq3.5}`
  (`IsAnisotropicEllipticCoeff`) with the identical constants `K₁, K₂` independent of `\omega` and
  `\rho`, the weak formulation `\label{eq3.6}` holds with `\tilde{f}(s)(x) = s \kappa f(\Phi(x))`,
  and `∫_S |\tilde{f}(s)| = \omega^{1 - N} ∫_{\Phi '' S} |f|` (an extra factor of `\omega`
  compared to `\omega^{-N}` at line 559, which strictly improves the bound in Section 3.6). The
  statements of `\label{th1.1}`, `\label{pr3.1}`, `\label{lem3.1}`, and `\label{lem3.2}` are
  unaffected.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Intrinsic Rescaling Coordinates -/

section RescalingCoordinates

/-- Coordinate half-sidelength `ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)` of
`anisotropicBox hN p ω x₀ ρ`. -/
@[expose] def anisotropicBoxHalfSide (hN : 1 ≤ N) (p : Fin N → ℝ) (ω ρ : ℝ) (i : Fin N) : ℝ :=
  ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)

/-- Definitional unfolding of `anisotropicBoxHalfSide`. -/
theorem anisotropicBoxHalfSide_def (hN : 1 ≤ N) (p : Fin N → ℝ) (ω ρ : ℝ) (i : Fin N) :
    anisotropicBoxHalfSide hN p ω ρ i =
      ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i) := rfl

/-- Positivity of `anisotropicBoxHalfSide` for `0 < ω` and `0 < ρ`. -/
theorem anisotropicBoxHalfSide_pos (hN : 1 ≤ N) (p : Fin N → ℝ) {ω ρ : ℝ} (hω : 0 < ω)
    (hρ : 0 < ρ) (i : Fin N) : 0 < anisotropicBoxHalfSide hN p ω ρ i :=
  div_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hω _)

/-- Nonvanishing of `anisotropicBoxHalfSide` for `0 < ω` and `0 < ρ`. -/
theorem anisotropicBoxHalfSide_ne_zero (hN : 1 ≤ N) (p : Fin N → ℝ) {ω ρ : ℝ} (hω : 0 < ω)
    (hρ : 0 < ρ) (i : Fin N) : anisotropicBoxHalfSide hN p ω ρ i ≠ 0 :=
  (anisotropicBoxHalfSide_pos hN p hω hρ i).ne'

/-- Positivity of `∏ i, anisotropicBoxHalfSide hN p ω ρ i` for `0 < ω` and `0 < ρ`. -/
theorem prod_anisotropicBoxHalfSide_pos (hN : 1 ≤ N) (p : Fin N → ℝ) {ω ρ : ℝ} (hω : 0 < ω)
    (hρ : 0 < ρ) : 0 < ∏ i : Fin N, anisotropicBoxHalfSide hN p ω ρ i :=
  Finset.prod_pos fun i _ ↦ anisotropicBoxHalfSide_pos hN p hω hρ i

/-- Identification of `anisotropicBox` as `openBox x₀.ofLp (anisotropicBoxHalfSide hN p ω ρ)`. -/
theorem anisotropicBox_eq_openBox_halfSide (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E)
    (ρ : ℝ) : anisotropicBox hN p ω x₀ ρ = openBox x₀.ofLp (anisotropicBoxHalfSide hN p ω ρ) := by
  rw [anisotropicBox_def]; rfl

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a)
    (g : ι → ℝ) : ∏ i ∈ s, a ^ g i = a ^ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.rpow_add ha]

/-- Product of all anisotropic half-sidelengths under `IsAnisotropicExponents p`:
`∏ i, d i = ρ ^ pMax hN p / ω ^ (pMax hN p - N)`. -/
theorem prod_anisotropicBoxHalfSide {hN : 1 ≤ N} {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {ω ρ : ℝ} (hω : 0 < ω) (hρ : 0 < ρ) :
    ∏ i : Fin N, anisotropicBoxHalfSide hN p ω ρ i =
      ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ)) := by
  have hnum : ∑ i : Fin N, pMax hN p / p i = pMax hN p := by
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum, hp.sum_inv_eq_one, mul_one]
  have hden : ∑ i : Fin N, (pMax hN p - p i) / p i = pMax hN p - (N : ℝ) := by
    have hpt : ∀ i : Fin N, (pMax hN p - p i) / p i = pMax hN p * (p i)⁻¹ - 1 := fun i ↦ by
      rw [sub_div, div_self (hp.pos i).ne', div_eq_mul_inv]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_inv_eq_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [anisotropicBoxHalfSide_def, Finset.prod_div_distrib,
    prod_rpow_eq_rpow_sum Finset.univ hρ, prod_rpow_eq_rpow_sum Finset.univ hω, hnum, hden]

/-- Determinant of `diagScale (anisotropicBoxHalfSide hN p ω ρ)`. -/
theorem det_diagScale_anisotropicBoxHalfSide {hN : 1 ≤ N} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω ρ : ℝ} (hω : 0 < ω) (hρ : 0 < ρ) :
    (diagScale (anisotropicBoxHalfSide hN p ω ρ)).det =
      ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ)) := by
  rw [det_diagScale, prod_anisotropicBoxHalfSide hp hω hρ]

/-- Determinant of `diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹)`. -/
theorem det_diagScale_anisotropicBoxHalfSide_inv {hN : 1 ≤ N} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω ρ : ℝ} (hω : 0 < ω) (hρ : 0 < ρ) :
    (diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹)).det =
      ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p := by
  rw [det_diagScale, Finset.prod_inv_distrib, prod_anisotropicBoxHalfSide hp hω hρ, inv_div]

/-- Intrinsic rescaling map `Φ x = x₀ + diagScale (anisotropicBoxHalfSide hN p ω ρ) x` sending
`openCube (0 : Fin N → ℝ) 1` onto `anisotropicBox hN p ω x₀ ρ`. -/
@[expose] def anisotropicRescaleMap (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (x : E) : E :=
  x₀ + diagScale (anisotropicBoxHalfSide hN p ω ρ) x

/-- Definitional unfolding of `anisotropicRescaleMap`. -/
theorem anisotropicRescaleMap_def (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (x : E) :
    anisotropicRescaleMap hN p ω x₀ ρ x =
      x₀ + diagScale (anisotropicBoxHalfSide hN p ω ρ) x := rfl

/-- Coordinatewise evaluation of `anisotropicRescaleMap`. -/
@[simp, grind =]
theorem anisotropicRescaleMap_apply (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (x : E) (i : Fin N) :
    anisotropicRescaleMap hN p ω x₀ ρ x i = x₀ i + anisotropicBoxHalfSide hN p ω ρ i * x i := by
  rw [anisotropicRescaleMap_def, PiLp.add_apply, diagScale_apply]

/-- Inverse intrinsic rescaling map `Ψ y = diagScale (fun i ↦ (d i)⁻¹) (y - x₀)` sending
`anisotropicBox hN p ω x₀ ρ` onto `openCube (0 : Fin N → ℝ) 1`. -/
@[expose] def anisotropicRescaleInv (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (y : E) : E :=
  diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹) (y - x₀)

/-- Definitional unfolding of `anisotropicRescaleInv`. -/
theorem anisotropicRescaleInv_def (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (y : E) :
    anisotropicRescaleInv hN p ω x₀ ρ y =
      diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹) (y - x₀) := rfl

/-- Coordinatewise evaluation of `anisotropicRescaleInv`. -/
@[simp, grind =]
theorem anisotropicRescaleInv_apply (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (y : E) (i : Fin N) :
    anisotropicRescaleInv hN p ω x₀ ρ y i =
      (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ * (y i - x₀ i) := by
  rw [anisotropicRescaleInv_def, diagScale_apply, PiLp.sub_apply]

/-- Affine form of `anisotropicRescaleInv` compatible with `MemAnisotropicW1p0.compL_diagonal`. -/
theorem anisotropicRescaleInv_eq_add_diagScale (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E)
    (ρ : ℝ) :
    anisotropicRescaleInv hN p ω x₀ ρ = fun y ↦
      -diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹) x₀ +
        diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹) y := by
  ext y i; simp only [anisotropicRescaleInv_apply, PiLp.add_apply, PiLp.neg_apply, diagScale_apply]
  ring

/-- `anisotropicRescaleInv` is a left inverse to `anisotropicRescaleMap` for `0 < ω`, `0 < ρ`. -/
@[simp]
theorem anisotropicRescaleInv_comp_map (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    anisotropicRescaleInv hN p ω x₀ ρ (anisotropicRescaleMap hN p ω x₀ ρ x) = x := by
  ext i; rw [anisotropicRescaleInv_apply, anisotropicRescaleMap_apply, add_sub_cancel_left,
    inv_mul_cancel_left₀ (anisotropicBoxHalfSide_ne_zero hN p hω hρ i)]

/-- `anisotropicRescaleInv` is a right inverse to `anisotropicRescaleMap` for `0 < ω`, `0 < ρ`. -/
@[simp]
theorem anisotropicRescaleMap_comp_inv (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) (y : E) :
    anisotropicRescaleMap hN p ω x₀ ρ (anisotropicRescaleInv hN p ω x₀ ρ y) = y := by
  ext i; rw [anisotropicRescaleMap_apply, anisotropicRescaleInv_apply,
    mul_inv_cancel_left₀ (anisotropicBoxHalfSide_ne_zero hN p hω hρ i), add_sub_cancel]

/-- Bundled homeomorphism `E ≃ₜ E` for `(Φ, Ψ)` when `0 < ω`, `0 < ρ`. -/
@[expose] def anisotropicRescaleHomeomorph (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) : E ≃ₜ E where
  toFun := anisotropicRescaleMap hN p ω x₀ ρ
  invFun := anisotropicRescaleInv hN p ω x₀ ρ
  left_inv := anisotropicRescaleInv_comp_map hN p hω x₀ hρ
  right_inv := anisotropicRescaleMap_comp_inv hN p hω x₀ hρ
  continuous_toFun := continuous_const.add (diagScale _).continuous
  continuous_invFun := (diagScale _).continuous.comp (continuous_id.sub continuous_const)

/-- Forward evaluation of `anisotropicRescaleHomeomorph`. -/
@[simp]
theorem anisotropicRescaleHomeomorph_apply (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    anisotropicRescaleHomeomorph hN p hω x₀ hρ x = anisotropicRescaleMap hN p ω x₀ ρ x := rfl

/-- Inverse evaluation of `anisotropicRescaleHomeomorph`. -/
@[simp]
theorem anisotropicRescaleHomeomorph_symm_apply (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (y : E) :
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm y =
      anisotropicRescaleInv hN p ω x₀ ρ y := rfl

/-- Global Fréchet differentiability of `anisotropicRescaleMap`. -/
theorem hasFDerivAt_anisotropicRescaleMap (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (x : E) :
    HasFDerivAt (anisotropicRescaleMap hN p ω x₀ ρ)
      (diagScale (anisotropicBoxHalfSide hN p ω ρ)) x :=
  (diagScale (anisotropicBoxHalfSide hN p ω ρ)).hasFDerivAt.const_add x₀

/-- Fréchet derivative formula for `anisotropicRescaleMap`. -/
@[simp]
theorem fderiv_anisotropicRescaleMap (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (x : E) :
    fderiv ℝ (anisotropicRescaleMap hN p ω x₀ ρ) x =
      diagScale (anisotropicBoxHalfSide hN p ω ρ) :=
  (hasFDerivAt_anisotropicRescaleMap hN p ω x₀ ρ x).fderiv

/-- Global Fréchet differentiability of `anisotropicRescaleInv`. -/
theorem hasFDerivAt_anisotropicRescaleInv (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (y : E) :
    HasFDerivAt (anisotropicRescaleInv hN p ω x₀ ρ)
      (diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹)) y := by
  have h := (diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).sub_const x₀)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- Fréchet derivative formula for `anisotropicRescaleInv`. -/
@[simp]
theorem fderiv_anisotropicRescaleInv (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ : ℝ)
    (y : E) :
    fderiv ℝ (anisotropicRescaleInv hN p ω x₀ ρ) y =
      diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹) :=
  (hasFDerivAt_anisotropicRescaleInv hN p ω x₀ ρ y).fderiv

/-- Membership equivalence `Φ x ∈ anisotropicBox hN p ω x₀ ρ ↔ x ∈ openCube 0 1`. -/
theorem mem_anisotropicBox_anisotropicRescaleMap_iff (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    anisotropicRescaleMap hN p ω x₀ ρ x ∈ anisotropicBox hN p ω x₀ ρ ↔
      x ∈ openCube (0 : Fin N → ℝ) 1 := by
  rw [anisotropicBox_eq_openBox_halfSide, mem_openBox_iff, ← SetLike.mem_coe,
    mem_openCube_iff_forall one_pos]
  refine forall_congr' fun i ↦ ?_
  have hd := anisotropicBoxHalfSide_pos hN p hω hρ i
  rw [anisotropicRescaleMap_apply, add_sub_cancel_left, abs_mul, abs_of_pos hd, Pi.zero_apply,
    sub_zero, mul_lt_iff_lt_one_right hd]

/-- Membership equivalence `Ψ y ∈ openCube 0 1 ↔ y ∈ anisotropicBox hN p ω x₀ ρ`. -/
theorem mem_openCube_zero_one_anisotropicRescaleInv_iff (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (y : E) :
    anisotropicRescaleInv hN p ω x₀ ρ y ∈ openCube (0 : Fin N → ℝ) 1 ↔
      y ∈ anisotropicBox hN p ω x₀ ρ := by
  rw [← mem_anisotropicBox_anisotropicRescaleMap_iff hN p hω x₀ hρ,
    anisotropicRescaleMap_comp_inv hN p hω x₀ hρ]

/-- `anisotropicRescaleMap` maps `openCube 0 1` into `anisotropicBox hN p ω x₀ ρ`. -/
theorem mapsTo_anisotropicRescaleMap (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    MapsTo (anisotropicRescaleMap hN p ω x₀ ρ) (openCube (0 : Fin N → ℝ) 1)
      (anisotropicBox hN p ω x₀ ρ) := fun x hx ↦
  (mem_anisotropicBox_anisotropicRescaleMap_iff hN p hω x₀ hρ x).2 hx

/-- `anisotropicRescaleInv` maps `anisotropicBox hN p ω x₀ ρ` into `openCube 0 1`. -/
theorem mapsTo_anisotropicRescaleInv (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    MapsTo (anisotropicRescaleInv hN p ω x₀ ρ) (anisotropicBox hN p ω x₀ ρ)
      (openCube (0 : Fin N → ℝ) 1) := fun y hy ↦
  (mem_openCube_zero_one_anisotropicRescaleInv_iff hN p hω x₀ hρ y).2 hy

/-- Preimage identity `(openCube 0 1 : Set E) = Φ ⁻¹' anisotropicBox hN p ω x₀ ρ`. -/
theorem preimage_anisotropicRescaleMap_anisotropicBox (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    (openCube (0 : Fin N → ℝ) 1 : Set E) =
      anisotropicRescaleMap hN p ω x₀ ρ ⁻¹' (anisotropicBox hN p ω x₀ ρ : Set E) := by
  ext x; exact (mem_anisotropicBox_anisotropicRescaleMap_iff hN p hω x₀ hρ x).symm

/-- Preimage identity `(anisotropicBox hN p ω x₀ ρ : Set E) = Ψ ⁻¹' openCube 0 1`. -/
theorem preimage_anisotropicRescaleInv_openCube (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    (anisotropicBox hN p ω x₀ ρ : Set E) =
      anisotropicRescaleInv hN p ω x₀ ρ ⁻¹' (openCube (0 : Fin N → ℝ) 1 : Set E) := by
  ext y; exact (mem_openCube_zero_one_anisotropicRescaleInv_iff hN p hω x₀ hρ y).symm

/-- Image identity `Φ '' (openCube 0 1 : Set E) = (anisotropicBox hN p ω x₀ ρ : Set E)`. -/
theorem image_openCube_zero_one_anisotropicRescaleMap (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    anisotropicRescaleMap hN p ω x₀ ρ '' (openCube (0 : Fin N → ℝ) 1 : Set E) =
      (anisotropicBox hN p ω x₀ ρ : Set E) := by
  rw [preimage_anisotropicRescaleMap_anisotropicBox hN p hω x₀ hρ]
  exact (anisotropicRescaleHomeomorph hN p hω x₀ hρ).surjective.image_preimage _

/-- Image identity `Ψ '' (anisotropicBox hN p ω x₀ ρ : Set E) = (openCube 0 1 : Set E)`. -/
theorem image_anisotropicBox_anisotropicRescaleInv (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    anisotropicRescaleInv hN p ω x₀ ρ '' (anisotropicBox hN p ω x₀ ρ : Set E) =
      (openCube (0 : Fin N → ℝ) 1 : Set E) := by
  rw [preimage_anisotropicRescaleInv_openCube hN p hω x₀ hρ]
  exact (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.surjective.image_preimage _

/-- Almost-everywhere transfer from `anisotropicBox` to `openCube 0 1` along `Φ`. -/
theorem ae_comp_anisotropicRescaleMap (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) {P : E → Prop}
    (hP : ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E), P y) :
    ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      P (anisotropicRescaleMap hN p ω x₀ ρ x) := by
  have hc := prod_anisotropicBoxHalfSide_pos hN p hω hρ
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E)
    (openCube (0 : Fin N → ℝ) 1).isOpen
    (fun x _ ↦
      (hasFDerivAt_anisotropicRescaleMap hN p ω x₀ ρ x).differentiableAt.differentiableWithinAt)
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).injective.injOn
    (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ) hc fun x _ ↦ by
      change ∏ i, anisotropicBoxHalfSide hN p ω ρ i ≤
        |(fderiv ℝ (anisotropicRescaleMap hN p ω x₀ ρ) x).det|
      rw [fderiv_anisotropicRescaleMap, det_diagScale, abs_of_pos hc]
  exact ae_comp_of_map_absolutelyContinuous
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).continuous.aemeasurable
    (Measure.absolutelyContinuous_of_le_smul hmap) hP

/-- Almost-everywhere transfer from `openCube 0 1` to `anisotropicBox` along `Ψ`. -/
theorem ae_comp_anisotropicRescaleInv (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) {Q : E → Prop}
    (hQ : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E), Q x) :
    ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      Q (anisotropicRescaleInv hN p ω x₀ ρ y) := by
  have hc : 0 < ∏ i : Fin N, (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_pos.2 (anisotropicBoxHalfSide_pos hN p hω hρ i)
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E)
    (anisotropicBox hN p ω x₀ ρ).isOpen
    (fun y _ ↦
      (hasFDerivAt_anisotropicRescaleInv hN p ω x₀ ρ y).differentiableAt.differentiableWithinAt)
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.injective.injOn
    (mapsTo_anisotropicRescaleInv hN p hω x₀ hρ) hc fun y _ ↦ by
      change ∏ i, (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ ≤
        |(fderiv ℝ (anisotropicRescaleInv hN p ω x₀ ρ) y).det|
      rw [fderiv_anisotropicRescaleInv, det_diagScale, abs_of_pos hc]
  exact ae_comp_of_map_absolutelyContinuous
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.continuous.aemeasurable
    (Measure.absolutelyContinuous_of_le_smul hmap) hQ

/-- Change-of-variables Bochner integral identity for `Φ` on any measurable set `S : Set E`. -/
theorem setIntegral_image_anisotropicRescaleMap (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {S : Set E} (hS : MeasurableSet S) (g : E → ℝ) :
    ∫ y in anisotropicRescaleMap hN p ω x₀ ρ '' S, g y ∂volume =
      (∏ i : Fin N, anisotropicBoxHalfSide hN p ω ρ i) *
        ∫ x in S, g (anisotropicRescaleMap hN p ω x₀ ρ x) ∂volume := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt (anisotropicRescaleMap hN p ω x₀ ρ)
      (diagScale (anisotropicBoxHalfSide hN p ω ρ)) S x := fun x _ ↦
    (hasFDerivAt_anisotropicRescaleMap hN p ω x₀ ρ x).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hf'
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).injective.injOn g]
  simp_rw [det_diagScale, abs_of_pos (prod_anisotropicBoxHalfSide_pos hN p hω hρ), smul_eq_mul,
    integral_const_mul]

/-- Change-of-variables Bochner integral identity between `anisotropicBox` and `openCube 0 1` under
`IsAnisotropicExponents p`. -/
theorem setIntegral_anisotropicBox_eq {hN : 1 ≤ N} {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (g : E → ℝ) :
    ∫ y in (anisotropicBox hN p ω x₀ ρ : Set E), g y ∂volume =
      (ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ))) *
        ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
          g (anisotropicRescaleMap hN p ω x₀ ρ x) ∂volume := by
  rw [← image_openCube_zero_one_anisotropicRescaleMap hN p hω x₀ hρ,
    setIntegral_image_anisotropicRescaleMap hN p hω x₀ hρ
      (openCube (0 : Fin N → ℝ) 1).isOpen.measurableSet g,
    prod_anisotropicBoxHalfSide hp hω hρ]

/-- Inverse change-of-variables Bochner integral identity between `openCube 0 1` and
`anisotropicBox` under `IsAnisotropicExponents p`. -/
theorem setIntegral_openCube_zero_one_eq {hN : 1 ≤ N} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (h : E → ℝ) :
    ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E), h x ∂volume =
      (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
        ∫ y in (anisotropicBox hN p ω x₀ ρ : Set E),
          h (anisotropicRescaleInv hN p ω x₀ ρ y) ∂volume := by
  have hS := (anisotropicBox hN p ω x₀ ρ).isOpen.measurableSet
  have hf' : ∀ y ∈ (anisotropicBox hN p ω x₀ ρ : Set E),
      HasFDerivWithinAt (anisotropicRescaleInv hN p ω x₀ ρ)
        (diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹))
        (anisotropicBox hN p ω x₀ ρ : Set E) y := fun y _ ↦
    (hasFDerivAt_anisotropicRescaleInv hN p ω x₀ ρ y).hasFDerivWithinAt
  have hc : 0 < ∏ i : Fin N, (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_pos.2 (anisotropicBoxHalfSide_pos hN p hω hρ i)
  rw [← image_anisotropicBox_anisotropicRescaleInv hN p hω x₀ hρ,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS hf'
      (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.injective.injOn h]
  simp_rw [det_diagScale, abs_of_pos hc, smul_eq_mul, integral_const_mul, Finset.prod_inv_distrib,
    prod_anisotropicBoxHalfSide hp hω hρ, inv_div]

/-- `IntegrableOn` equivalence under `anisotropicRescaleMap` on any measurable set `S`. -/
theorem integrableOn_comp_anisotropicRescaleMap_iff (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {S : Set E} (hS : MeasurableSet S) (g : E → ℝ) :
    IntegrableOn (fun x ↦ g (anisotropicRescaleMap hN p ω x₀ ρ x)) S volume ↔
      IntegrableOn g (anisotropicRescaleMap hN p ω x₀ ρ '' S) volume := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt (anisotropicRescaleMap hN p ω x₀ ρ)
      (diagScale (anisotropicBoxHalfSide hN p ω ρ)) S x := fun x _ ↦
    (hasFDerivAt_anisotropicRescaleMap hN p ω x₀ ρ x).hasFDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hf'
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).injective.injOn g]
  simp_rw [det_diagScale, abs_of_pos (prod_anisotropicBoxHalfSide_pos hN p hω hρ), smul_eq_mul]
  exact (integrable_smul_iff (prod_anisotropicBoxHalfSide_pos hN p hω hρ).ne'
    (f := fun x ↦ g (anisotropicRescaleMap hN p ω x₀ ρ x))).symm

end RescalingCoordinates

/-! ### Rescaled Functions `ũ⁻` and `ũ⁺` -/

section RescaledFunctions

private def rescaleCompL (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    W1p (volume : Measure E) (anisotropicBox hN p ω x₀ ρ) 1 →L[ℝ]
      W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1 :=
  W1p.compL (anisotropicRescaleMap hN p ω x₀ ρ) ENNReal.one_ne_top
    (fun x _ ↦
      (hasFDerivAt_anisotropicRescaleMap hN p ω x₀ ρ x).differentiableAt.differentiableWithinAt)
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).injective.injOn
    (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ)
    (fun x _ ↦ by rw [fderiv_anisotropicRescaleMap])
    (prod_anisotropicBoxHalfSide_pos hN p hω hρ)
    (fun x _ ↦ by
      change ∏ i, anisotropicBoxHalfSide hN p ω ρ i ≤
        |(fderiv ℝ (anisotropicRescaleMap hN p ω x₀ ρ) x).det|
      rw [fderiv_anisotropicRescaleMap, det_diagScale,
        abs_of_pos (prod_anisotropicBoxHalfSide_pos hN p hω hρ)])

/-- Signed rescaled function `ω⁻¹ • ((s • (u - μ)) ∘ Φ)` on `openCube (0 : Fin N → ℝ) 1`,
unifying `ũ⁻` (`s = 1`, `μ = essInfOn V u`) and `ũ⁺` (`s = -1`, `μ = essSupOn V u`). -/
def anisotropicRescale (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ) (hω : 0 < ω)
    (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) (s μ : ℝ)
    (u : W1p (volume : Measure E) Ω 1) :
    W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1 :=
  let _ : IsFiniteMeasure ((volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E)) :=
    isFiniteMeasure_restrict.2 (isBounded_anisotropicBox hN p ω x₀ ρ).measure_lt_top.ne
  ω⁻¹ • rescaleCompL hN p hω x₀ hρ (s • (W1p.restrictL hVΩ u - W1p.const μ))

/-- Rescaled lower-level function `ũ⁻ := ω⁻¹ • ((u - essInfOn V u) ∘ Φ)` on `openCube 0 1`. -/
@[expose] def anisotropicRescaleMinus (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (u : W1p (volume : Measure E) Ω 1) :
    W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1 :=
  anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ 1
    (essInfOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) u

/-- Rescaled upper-level function `ũ⁺ := ω⁻¹ • ((essSupOn V u - u) ∘ Φ)` on `openCube 0 1`. -/
@[expose] def anisotropicRescalePlus (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (u : W1p (volume : Measure E) Ω 1) :
    W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1 :=
  anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ (-1)
    (essSupOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) u

/-- Definitional unfolding of `anisotropicRescaleMinus`. -/
theorem anisotropicRescaleMinus_def (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (u : W1p (volume : Measure E) Ω 1) :
    anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u =
      anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ 1
        (essInfOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) u := rfl

/-- Definitional unfolding of `anisotropicRescalePlus`. -/
theorem anisotropicRescalePlus_def (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (u : W1p (volume : Measure E) Ω 1) :
    anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u =
      anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ (-1)
        (essSupOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) u := rfl

/-- Almost-everywhere value formula for `anisotropicRescale` on `openCube 0 1`. -/
theorem value_anisotropicRescale_ae (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (s μ : ℝ) (u : W1p (volume : Measure E) Ω 1) :
    (W1p.value (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ s * (W1p.value u (anisotropicRescaleMap hN p ω x₀ ρ x) - μ) / ω := by
  let _ : IsFiniteMeasure ((volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E)) :=
    isFiniteMeasure_restrict.2 (isBounded_anisotropicBox hN p ω x₀ ρ).measure_lt_top.ne
  let V := anisotropicBox hN p ω x₀ ρ
  let w : W1p (volume : Measure E) (anisotropicBox hN p ω x₀ ρ) 1 :=
    s • (W1p.restrictL hVΩ u - W1p.const μ)
  have hval_sub : (W1p.value w : E → ℝ) =ᵐ[(volume : Measure E).restrict (V : Set E)]
      fun y ↦ s * (W1p.value u y - μ) := by
    filter_upwards [W1p.value_smul_ae s (W1p.restrictL hVΩ u - W1p.const μ),
      W1p.value_sub_ae (W1p.restrictL hVΩ u) (W1p.const μ), W1p.value_restrictL_ae hVΩ u,
      Lp.coeFn_const 1 ((volume : Measure E).restrict (V : Set E)) μ] with y h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, W1p.value_const, h4,
      Function.const_apply]
  have hcomp : (W1p.value (rescaleCompL hN p hω x₀ hρ w) : E → ℝ) =ᵐ[
      (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ W1p.value w (anisotropicRescaleMap hN p ω x₀ ρ x) := by
    simpa [rescaleCompL] using W1p.value_compL_ae (anisotropicRescaleMap hN p ω x₀ ρ)
      ENNReal.one_ne_top _ _ _ _ _ _ w
  filter_upwards [W1p.value_smul_ae ω⁻¹ (rescaleCompL hN p hω x₀ hρ w), hcomp,
    ae_comp_anisotropicRescaleMap hN p hω x₀ hρ hval_sub] with x h1 h2 h3
  rw [anisotropicRescale, h1, Pi.smul_apply, smul_eq_mul, h2, h3, div_eq_inv_mul]

/-- Almost-everywhere value formula for `anisotropicRescaleMinus` on `openCube 0 1`. -/
theorem value_anisotropicRescaleMinus_ae (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (u : W1p (volume : Measure E) Ω 1) :
    (W1p.value (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ (W1p.value u (anisotropicRescaleMap hN p ω x₀ ρ x) -
        essInfOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) / ω := by
  rw [anisotropicRescaleMinus_def]
  simpa only [one_mul] using value_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ 1 _ u

/-- Almost-everywhere value formula for `anisotropicRescalePlus` on `openCube 0 1`. -/
theorem value_anisotropicRescalePlus_ae (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (u : W1p (volume : Measure E) Ω 1) :
    (W1p.value (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ (essSupOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) -
        W1p.value u (anisotropicRescaleMap hN p ω x₀ ρ x)) / ω := by
  rw [anisotropicRescalePlus_def]
  refine (value_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ (-1)
    (essSupOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) u).mono fun x hx ↦ ?_
  rw [hx]; ring

/-- Almost-everywhere weak gradient formula for `anisotropicRescale` on `openCube 0 1`. -/
theorem gradient_anisotropicRescale_ae (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (s μ : ℝ) (u : W1p (volume : Measure E) Ω 1) :
    (W1p.gradient (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) : E → E) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ s • diagScale (fun i ↦ anisotropicBoxHalfSide hN p ω ρ i / ω)
        (W1p.gradient u (anisotropicRescaleMap hN p ω x₀ ρ x)) := by
  let _ : IsFiniteMeasure ((volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E)) :=
    isFiniteMeasure_restrict.2 (isBounded_anisotropicBox hN p ω x₀ ρ).measure_lt_top.ne
  let V := anisotropicBox hN p ω x₀ ρ
  let w : W1p (volume : Measure E) (anisotropicBox hN p ω x₀ ρ) 1 :=
    s • (W1p.restrictL hVΩ u - W1p.const μ)
  have hgrad_sub : (W1p.gradient w : E → E) =ᵐ[(volume : Measure E).restrict (V : Set E)]
      fun y ↦ s • W1p.gradient u y := by
    have hlin : W1p.gradient w = s • W1p.gradient (W1p.restrictL hVΩ u) := by
      dsimp only [w]
      rw [← W1p.gradientL_apply, map_smul, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
        W1p.gradient_const, sub_zero]
    rw [hlin]
    filter_upwards [Lp.coeFn_smul s (W1p.gradient (W1p.restrictL hVΩ u)),
      W1p.gradient_restrictL_ae hVΩ u] with y h1 h2
    rw [h1, Pi.smul_apply, h2]
  have hsmul : W1p.gradient (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) =
      ω⁻¹ • W1p.gradient (rescaleCompL hN p hω x₀ hρ w) := by
    rw [anisotropicRescale, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  have hcoe : (W1p.gradient (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) : E → E) =ᵐ[
      (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      (ω⁻¹ • (W1p.gradient (rescaleCompL hN p hω x₀ hρ w) : E → E)) :=
    (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp E 1 _ ↦ (f : E → E)) hsmul)).trans
      (Lp.coeFn_smul ω⁻¹ (W1p.gradient (rescaleCompL hN p hω x₀ hρ w)))
  have hcomp : (W1p.gradient (rescaleCompL hN p hω x₀ hρ w) : E → E) =ᵐ[
      (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ (fderiv ℝ (anisotropicRescaleMap hN p ω x₀ ρ) x).adjoint
        (W1p.gradient w (anisotropicRescaleMap hN p ω x₀ ρ x)) := by
    simpa [rescaleCompL] using W1p.gradient_compL_ae (anisotropicRescaleMap hN p ω x₀ ρ)
      ENNReal.one_ne_top _ _ _ _ _ _ w
  filter_upwards [hcoe, hcomp, ae_comp_anisotropicRescaleMap hN p hω x₀ hρ hgrad_sub]
    with x h1 h2 h3
  rw [h1, Pi.smul_apply, h2, fderiv_anisotropicRescaleMap, h3, adjoint_diagScale]
  ext i; simp only [PiLp.smul_apply, smul_eq_mul, diagScale_apply, div_eq_mul_inv]; ring

/-- Almost-everywhere coordinate partial derivative formula for `anisotropicRescale`. -/
theorem partialDeriv_anisotropicRescale_ae (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ) (ω : ℝ)
    (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (s μ : ℝ) (i : Fin N) (u : W1p (volume : Measure E) Ω 1) :
    (partialDeriv i (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ s * (anisotropicBoxHalfSide hN p ω ρ i / ω) *
        partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x) := by
  have hpd_u := ae_comp_anisotropicRescaleMap hN p hω x₀ hρ
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) (partialDeriv_ae i u))
  filter_upwards [partialDeriv_ae i (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u),
    gradient_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ s μ u, hpd_u] with x h1 h2 h3
  rw [h1, h2, PiLp.smul_apply, smul_eq_mul, diagScale_apply, ← h3, mul_assoc]

/-- Almost-everywhere partial derivative formula for `anisotropicRescaleMinus` on `openCube 0 1`. -/
theorem partialDeriv_anisotropicRescaleMinus_ae (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ)
    (ω : ℝ) (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) (i : Fin N) (u : W1p (volume : Measure E) Ω 1) :
    (partialDeriv i (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ (anisotropicBoxHalfSide hN p ω ρ i / ω) *
        partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x) := by
  rw [anisotropicRescaleMinus_def]
  simpa only [one_mul] using partialDeriv_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ 1 _ i u

/-- Almost-everywhere partial derivative formula for `anisotropicRescalePlus` on `openCube 0 1`. -/
theorem partialDeriv_anisotropicRescalePlus_ae (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ)
    (ω : ℝ) (hω : 0 < ω) (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) (i : Fin N) (u : W1p (volume : Measure E) Ω 1) :
    (partialDeriv i (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)]
      fun x ↦ -(anisotropicBoxHalfSide hN p ω ρ i / ω) *
        partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x) := by
  rw [anisotropicRescalePlus_def]
  refine (partialDeriv_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ (-1)
    (essSupOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) i u).mono fun x hx ↦ ?_
  rw [hx]; ring

/-- Preservation of `MemAnisotropicW1p` under `anisotropicRescale`. -/
theorem memAnisotropicW1p_anisotropicRescale (hN : 1 ≤ N) {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) (ω : ℝ) (hω : 0 < ω)
    (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) (s μ : ℝ) :
    MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p
      (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) := by
  refine memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ ?_⟩
  let B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
  have hc := prod_anisotropicBoxHalfSide_pos hN p hω hρ
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E) B₁.isOpen
    (fun x _ ↦
      (hasFDerivAt_anisotropicRescaleMap hN p ω x₀ ρ x).differentiableAt.differentiableWithinAt)
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).injective.injOn
    (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ) hc fun x _ ↦ by
      change ∏ i, anisotropicBoxHalfSide hN p ω ρ i ≤
        |(fderiv ℝ (anisotropicRescaleMap hN p ω x₀ ρ) x).det|
      rw [fderiv_anisotropicRescaleMap, det_diagScale, abs_of_pos hc]
  have hmem_V := (hu.memLp_partialDeriv i).mono_measure
    (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.2 hVΩ))
  have hcomp : MemLp (fun x ↦ partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x))
      (ENNReal.ofReal (p i)) ((volume : Measure E).restrict (B₁ : Set E)) := by
    change eLpNorm _ (ENNReal.ofReal (p i)) ((volume : Measure E).restrict (B₁ : Set E)) < ⊤
    exact (eLpNorm_comp_le_of_map_le_smul
      (anisotropicRescaleHomeomorph hN p hω x₀ hρ).continuous.aemeasurable hmap _).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')) hmem_V.eLpNorm_lt_top)
  exact (hcomp.const_mul (s * (anisotropicBoxHalfSide hN p ω ρ i / ω))).ae_eq
    (partialDeriv_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ s μ i u).symm

/-- Preservation of `MemAnisotropicW1p` for `anisotropicRescaleMinus`. -/
theorem memAnisotropicW1p_anisotropicRescaleMinus (hN : 1 ≤ N) {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) (ω : ℝ) (hω : 0 < ω)
    (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) :
    MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p
      (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) :=
  memAnisotropicW1p_anisotropicRescale hN hu ω hω x₀ ρ hρ hVΩ 1 _

/-- Preservation of `MemAnisotropicW1p` for `anisotropicRescalePlus`. -/
theorem memAnisotropicW1p_anisotropicRescalePlus (hN : 1 ≤ N) {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) (ω : ℝ) (hω : 0 < ω)
    (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) :
    MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p
      (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) :=
  memAnisotropicW1p_anisotropicRescale hN hu ω hω x₀ ρ hρ hVΩ (-1) _

private lemma ae_mem_Icc_value_rescaled_of_essBounds (hN : 1 ≤ N) (p : Fin N → ℝ)
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    {Ω : Opens E} {u : W1p (volume : Measure E) Ω 1}
    (hup : ∃ b : ℝ, ∀ᵐ y ∂(volume : Measure E).restrict
      (anisotropicBox hN p ω x₀ ρ : Set E), W1p.value u y ≤ b)
    (hlo : ∃ a : ℝ, ∀ᵐ y ∂(volume : Measure E).restrict
      (anisotropicBox hN p ω x₀ ρ : Set E), a ≤ W1p.value u y) :
    ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value u (anisotropicRescaleMap hN p ω x₀ ρ x) ∈
        Set.Icc (essInfOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u))
          (essSupOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u)) :=
  ae_comp_anisotropicRescaleMap hN p hω x₀ hρ (ae_mem_Icc_essInf_essSup hup hlo)

/-- Range `0 ≤ ũ⁻ ≤ 1` a.e. on `B₁` from `|u| ≤ M` a.e. on `Ω` and `essOscOn V u ≤ ω`. -/
theorem ae_mem_Icc_value_anisotropicRescaleMinus_of_abs_le (hN : 1 ≤ N) {Ω : Opens E}
    (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {u : W1p (volume : Measure E) Ω 1} {M : ℝ}
    (hM : ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), |W1p.value u y| ≤ M)
    (hosc : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω) :
    ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) x ∈ Set.Icc 0 1 := by
  have hMV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hM
  have hup : ∃ b, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      W1p.value u y ≤ b := ⟨M, hMV.mono fun _ hy ↦ (abs_le.1 hy).2⟩
  have hlo : ∃ a, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      a ≤ W1p.value u y := ⟨-M, hMV.mono fun _ hy ↦ (abs_le.1 hy).1⟩
  rw [essOscOn_def] at hosc
  filter_upwards [value_anisotropicRescaleMinus_ae hN p ω hω x₀ ρ hρ hVΩ u,
    ae_mem_Icc_value_rescaled_of_essBounds hN p hω x₀ hρ hup hlo] with x hx hmem
  rw [hx]
  exact ⟨div_nonneg (sub_nonneg.2 hmem.1) hω.le, (div_le_one hω).2 (by linarith [hmem.2])⟩

/-- Range `0 ≤ ũ⁺ ≤ 1` a.e. on `B₁` from `|u| ≤ M` a.e. on `Ω` and `essOscOn V u ≤ ω`. -/
theorem ae_mem_Icc_value_anisotropicRescalePlus_of_abs_le (hN : 1 ≤ N) {Ω : Opens E}
    (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {u : W1p (volume : Measure E) Ω 1} {M : ℝ}
    (hM : ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), |W1p.value u y| ≤ M)
    (hosc : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω) :
    ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) x ∈ Set.Icc 0 1 := by
  have hMV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hM
  have hup : ∃ b, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      W1p.value u y ≤ b := ⟨M, hMV.mono fun _ hy ↦ (abs_le.1 hy).2⟩
  have hlo : ∃ a, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      a ≤ W1p.value u y := ⟨-M, hMV.mono fun _ hy ↦ (abs_le.1 hy).1⟩
  rw [essOscOn_def] at hosc
  filter_upwards [value_anisotropicRescalePlus_ae hN p ω hω x₀ ρ hρ hVΩ u,
    ae_mem_Icc_value_rescaled_of_essBounds hN p hω x₀ hρ hup hlo] with x hx hmem
  rw [hx]
  exact ⟨div_nonneg (sub_nonneg.2 hmem.2) hω.le, (div_le_one hω).2 (by linarith [hmem.1])⟩

end RescaledFunctions

/-! ### Rescaled Elliptic Coefficients, Source, and Weak Formulation -/

section RescaledPDE

/-- Rescaled elliptic coefficients `ã(s) i x ξ` on `openCube 0 1` (`s = 1` for `ũ⁻`, `s = -1`
for `ũ⁺`) with intrinsic scaling factor `κ = ρ ^ pMax hN p / ω ^ (pMax hN p - 1)`. -/
@[expose] def anisotropicRescaleCoeff (hN : 1 ≤ N) (a : Fin N → E → E → ℝ) (p : Fin N → ℝ)
    (ω : ℝ) (x₀ : E) (ρ s : ℝ) (i : Fin N) (x ξ : E) : ℝ :=
  s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) * (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ *
    a i (anisotropicRescaleMap hN p ω x₀ ρ x)
      (s • diagScale (fun j ↦ ω / anisotropicBoxHalfSide hN p ω ρ j) ξ)

/-- Definitional unfolding of `anisotropicRescaleCoeff`. -/
theorem anisotropicRescaleCoeff_def (hN : 1 ≤ N) (a : Fin N → E → E → ℝ) (p : Fin N → ℝ)
    (ω : ℝ) (x₀ : E) (ρ s : ℝ) (i : Fin N) (x ξ : E) :
    anisotropicRescaleCoeff hN a p ω x₀ ρ s i x ξ =
      s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) * (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ *
        a i (anisotropicRescaleMap hN p ω x₀ ρ x)
          (s • diagScale (fun j ↦ ω / anisotropicBoxHalfSide hN p ω ρ j) ξ) := rfl

/-- Rescaled source term `f̃(s) x := s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) * f (Φ x)` on
`openCube 0 1`. -/
@[expose] def anisotropicRescaleSource (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ s : ℝ)
    (f : E → ℝ) (x : E) : ℝ :=
  s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) * f (anisotropicRescaleMap hN p ω x₀ ρ x)

/-- Definitional unfolding of `anisotropicRescaleSource`. -/
theorem anisotropicRescaleSource_def (hN : 1 ≤ N) (p : Fin N → ℝ) (ω : ℝ) (x₀ : E) (ρ s : ℝ)
    (f : E → ℝ) (x : E) :
    anisotropicRescaleSource hN p ω x₀ ρ s f x =
      s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) *
        f (anisotropicRescaleMap hN p ω x₀ ρ x) := rfl

private lemma omega_div_halfSide_eq (hN : 1 ≤ N) (p : Fin N → ℝ) {ω ρ : ℝ} (hω : 0 < ω)
    (hρ : 0 < ρ) {i : Fin N} (hpi : p i ≠ 0) :
    ω / anisotropicBoxHalfSide hN p ω ρ i = (ω / ρ) ^ (pMax hN p / p i) := by
  rw [anisotropicBoxHalfSide_def, div_div_eq_mul_div,
    show ω * ω ^ ((pMax hN p - p i) / p i) = ω ^ (pMax hN p / p i) by
      conv_lhs => arg 1; rw [← Real.rpow_one ω]
      rw [← Real.rpow_add hω]; congr 1; field_simp; ring]
  exact (Real.div_rpow hω.le hρ.le _).symm

private lemma kappa_div_omega_eq (hN : 1 ≤ N) (p : Fin N → ℝ) {ω ρ : ℝ} (hω : 0 < ω)
    (hρ : 0 < ρ) :
    (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) / ω = (ρ / ω) ^ pMax hN p := by
  rw [div_div, show ω ^ (pMax hN p - 1) * ω = ω ^ pMax hN p by
    conv_lhs => arg 2; rw [← Real.rpow_one ω]
    rw [← Real.rpow_add hω]; simp]
  exact (Real.div_rpow hρ.le hω.le _).symm

private lemma kappa_div_halfSide_eq (hN : 1 ≤ N) (p : Fin N → ℝ) {ω ρ : ℝ} (hω : 0 < ω)
    (hρ : 0 < ρ) {i : Fin N} (hpi : p i ≠ 0) :
    (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) / anisotropicBoxHalfSide hN p ω ρ i =
      (ρ / ω) ^ (pMax hN p * (1 - (p i)⁻¹)) := by
  have hρ_eq : ρ ^ pMax hN p / ρ ^ (pMax hN p / p i) = ρ ^ (pMax hN p * (1 - (p i)⁻¹)) := by
    rw [← Real.rpow_sub hρ]; congr 1; field_simp
  have hω_eq : ω ^ ((pMax hN p - p i) / p i) / ω ^ (pMax hN p - 1) =
      (ω ^ (pMax hN p * (1 - (p i)⁻¹)))⁻¹ := by
    rw [← Real.rpow_sub hω, ← Real.rpow_neg hω.le]; congr 1; field_simp; ring
  rw [anisotropicBoxHalfSide_def, div_div_div_eq,
    show ρ ^ pMax hN p * ω ^ ((pMax hN p - p i) / p i) /
        (ω ^ (pMax hN p - 1) * ρ ^ (pMax hN p / p i)) =
      (ρ ^ pMax hN p / ρ ^ (pMax hN p / p i)) *
        (ω ^ ((pMax hN p - p i) / p i) / ω ^ (pMax hN p - 1)) by ring,
    hρ_eq, hω_eq, ← div_eq_mul_inv, Real.div_rpow hρ.le hω.le]

private lemma rescaledGrad_abs_rpow (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {ω ρ : ℝ} (hω : 0 < ω) (hρ : 0 < ρ) {s : ℝ} (hs : |s| = 1) (ξ : E) (j : Fin N) :
    |(s • diagScale (fun k ↦ ω / anisotropicBoxHalfSide hN p ω ρ k) ξ) j| ^ p j =
      (ω / ρ) ^ pMax hN p * |ξ j| ^ p j := by
  have hpj := hp.pos j
  simp only [PiLp.smul_apply, smul_eq_mul, diagScale_apply, abs_mul, hs, one_mul]
  rw [abs_of_pos (div_pos hω (anisotropicBoxHalfSide_pos hN p hω hρ j)),
    omega_div_halfSide_eq hN p hω hρ hpj.ne',
    Real.mul_rpow (Real.rpow_pos_of_pos (div_pos hω hρ) _).le (abs_nonneg _),
    ← Real.rpow_mul (div_pos hω hρ).le, div_mul_cancel₀ _ hpj.ne']

/-- Preservation of `IsAnisotropicEllipticCoeff` under intrinsic rescaling with the **exact same**
ellipticity and growth constants `K₁, K₂`. -/
theorem isAnisotropicEllipticCoeff_anisotropicRescaleCoeff (hN : 1 ≤ N) {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ}
    (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsAnisotropicEllipticCoeff (openCube (0 : Fin N → ℝ) 1)
      (anisotropicRescaleCoeff hN a p ω x₀ ρ s) p K₁ K₂ where
  measurable i := by
    set B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
    set Φ := anisotropicRescaleMap hN p ω x₀ ρ
    let T : E × E → E × E := fun q ↦
      (Φ q.1, s • diagScale (fun j ↦ ω / anisotropicBoxHalfSide hN p ω ρ j) q.2)
    have hT : Continuous T :=
      (anisotropicRescaleHomeomorph hN p hω x₀ hρ).continuous.comp continuous_fst |>.prodMk
        (((diagScale _).continuous.comp continuous_snd).const_smul s)
    have hmeas_g : Measurable fun q : E × E ↦
        s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) * (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ *
          (Ω : Set E).indicator (fun y ↦ a i y (T q).2) (T q).1 :=
      measurable_const.mul ((ha.measurable i).comp hT.measurable)
    have heq : (fun q : E × E ↦
          (B₁ : Set E).indicator (fun x ↦ anisotropicRescaleCoeff hN a p ω x₀ ρ s i x q.2) q.1) =
        ((B₁ : Set E) ×ˢ (Set.univ : Set E)).indicator fun q : E × E ↦
          s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) * (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ *
            (Ω : Set E).indicator (fun y ↦ a i y (T q).2) (T q).1 := by
      ext ⟨x, ξ⟩
      by_cases hx : x ∈ (B₁ : Set E)
      · have hxΩ := hVΩ (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ hx)
        simp only [indicator_of_mem hx, indicator_of_mem (mk_mem_prod hx (mem_univ ξ)),
          indicator_of_mem hxΩ, anisotropicRescaleCoeff_def, T, Φ]
      · simp only [indicator_of_notMem hx,
          indicator_of_notMem (fun (h : (x, ξ) ∈ (B₁ : Set E) ×ˢ Set.univ) ↦ hx h.1)]
    rw [heq]; exact hmeas_g.indicator (B₁.isOpen.measurableSet.prod MeasurableSet.univ)
  exponents := ha.exponents
  k1_pos := ha.k1_pos
  k2_pos := ha.k2_pos
  coercive x hx ξ := by
    have hxΩ := hVΩ (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ hx)
    set η : E := s • diagScale (fun j ↦ ω / anisotropicBoxHalfSide hN p ω ρ j) ξ
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hη_pow := rescaledGrad_abs_rpow hN ha.exponents hω hρ hsabs ξ
    have hterm : ∀ i : Fin N, anisotropicRescaleCoeff hN a p ω x₀ ρ s i x ξ * ξ i =
        (ρ / ω) ^ pMax hN p * (a i (anisotropicRescaleMap hN p ω x₀ ρ x) η * η i) := fun i ↦ by
      have hdi := anisotropicBoxHalfSide_ne_zero hN p hω hρ i
      rw [anisotropicRescaleCoeff_def]; dsimp only [η]
      rw [PiLp.smul_apply, smul_eq_mul, diagScale_apply, ← kappa_div_omega_eq hN p hω hρ]
      field_simp [hω.ne', hdi]
    have hpow_pos : 0 < (ρ / ω) ^ pMax hN p := Real.rpow_pos_of_pos (div_pos hρ hω) _
    calc K₁ * ∑ i : Fin N, |ξ i| ^ p i
        = (ρ / ω) ^ pMax hN p * ((ω / ρ) ^ pMax hN p * (K₁ * ∑ i : Fin N, |ξ i| ^ p i)) := by
          rw [← mul_assoc, ← Real.mul_rpow (div_pos hρ hω).le (div_pos hω hρ).le,
            div_mul_div_cancel₀ hω.ne', div_self hρ.ne', Real.one_rpow, one_mul]
      _ = (ρ / ω) ^ pMax hN p * (K₁ * ∑ i : Fin N, |η i| ^ p i) := by
          have hsum : ∑ i : Fin N, |η i| ^ p i = (ω / ρ) ^ pMax hN p * ∑ i : Fin N, |ξ i| ^ p i :=
            by dsimp only [η]; simp_rw [hη_pow]; rw [← Finset.mul_sum]
          rw [hsum]; ring
      _ ≤ (ρ / ω) ^ pMax hN p * ∑ i : Fin N, a i (anisotropicRescaleMap hN p ω x₀ ρ x) η * η i :=
          mul_le_mul_of_nonneg_left (ha.coercive _ hxΩ η) hpow_pos.le
      _ = ∑ i : Fin N, anisotropicRescaleCoeff hN a p ω x₀ ρ s i x ξ * ξ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
  growth x hx ξ i := by
    have hxΩ := hVΩ (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ hx)
    set η : E := s • diagScale (fun j ↦ ω / anisotropicBoxHalfSide hN p ω ρ j) ξ
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsum_η : ∑ j : Fin N, |η j| ^ p j = (ω / ρ) ^ pMax hN p * ∑ j : Fin N, |ξ j| ^ p j := by
      dsimp only [η]
      simp_rw [rescaledGrad_abs_rpow hN ha.exponents hω hρ hsabs ξ]; rw [← Finset.mul_sum]
    have hκ_pos : 0 < ρ ^ pMax hN p / ω ^ (pMax hN p - 1) :=
      div_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hω _)
    have hdi_pos := anisotropicBoxHalfSide_pos hN p hω hρ i
    calc |anisotropicRescaleCoeff hN a p ω x₀ ρ s i x ξ|
        = ((ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) / anisotropicBoxHalfSide hN p ω ρ i) *
            |a i (anisotropicRescaleMap hN p ω x₀ ρ x) η| := by
          rw [anisotropicRescaleCoeff_def, abs_mul, abs_mul, abs_mul, hsabs, one_mul,
            abs_of_pos hκ_pos, abs_of_pos (inv_pos.2 hdi_pos), div_eq_mul_inv]; rfl
      _ ≤ ((ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) / anisotropicBoxHalfSide hN p ω ρ i) *
            (K₂ * (∑ j : Fin N, |η j| ^ p j) ^ (1 - (p i)⁻¹)) :=
          mul_le_mul_of_nonneg_left (ha.growth _ hxΩ η i) (div_nonneg hκ_pos.le hdi_pos.le)
      _ = K₂ * (((ρ / ω) ^ (pMax hN p * (1 - (p i)⁻¹)) *
            ((ω / ρ) ^ pMax hN p) ^ (1 - (p i)⁻¹)) *
              (∑ j : Fin N, |ξ j| ^ p j) ^ (1 - (p i)⁻¹)) := by
          rw [kappa_div_halfSide_eq hN p hω hρ (ha.exponents.pos i).ne', hsum_η,
            Real.mul_rpow (Real.rpow_pos_of_pos (div_pos hω hρ) _).le
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          ring
      _ = K₂ * (((ρ / ω) * (ω / ρ)) ^ (pMax hN p * (1 - (p i)⁻¹)) *
            (∑ j : Fin N, |ξ j| ^ p j) ^ (1 - (p i)⁻¹)) := by
          rw [← Real.rpow_mul (div_pos hω hρ).le,
            Real.mul_rpow (div_pos hρ hω).le (div_pos hω hρ).le]
      _ = K₂ * (∑ j : Fin N, |ξ j| ^ p j) ^ (1 - (p i)⁻¹) := by
          rw [div_mul_div_cancel₀ hω.ne', div_self hρ.ne', Real.one_rpow, one_mul]

/-- Integrability of `anisotropicRescaleSource` on `openCube 0 1` from `IntegrableOn f Ω`. -/
theorem integrableOn_anisotropicRescaleSource (hN : 1 ≤ N) (p : Fin N → ℝ) {Ω : Opens E}
    {f : E → ℝ} (hf : IntegrableOn f (Ω : Set E) volume) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ}
    (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) (s : ℝ) :
    IntegrableOn (anisotropicRescaleSource hN p ω x₀ ρ s f)
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume := by
  have hf_V : IntegrableOn f (anisotropicRescaleMap hN p ω x₀ ρ ''
      (openCube (0 : Fin N → ℝ) 1 : Set E)) volume := by
    rw [image_openCube_zero_one_anisotropicRescaleMap hN p hω x₀ hρ]
    exact hf.mono_set (SetLike.coe_subset_coe.2 hVΩ)
  have hf_comp := (integrableOn_comp_anisotropicRescaleMap_iff hN p hω x₀ hρ
    (openCube (0 : Fin N → ℝ) 1).isOpen.measurableSet f).2 hf_V
  rw [show anisotropicRescaleSource hN p ω x₀ ρ s f = fun x ↦
      s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) * f (anisotropicRescaleMap hN p ω x₀ ρ x) from
    funext (anisotropicRescaleSource_def hN p ω x₀ ρ s f)]
  exact hf_comp.const_mul (s * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)))

/-- Exact `L¹` scaling of `anisotropicRescaleSource` on any measurable set `S : Set E`:
`∫ x in S, |f̃(s) x| = ω ^ (1 - N) * ∫ y in Φ '' S, |f y|`. -/
theorem setIntegral_abs_anisotropicRescaleSource {hN : 1 ≤ N} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (f : E → ℝ) {S : Set E} (hS : MeasurableSet S) :
    ∫ x in S, |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume =
      ω ^ (1 - (N : ℝ)) *
        ∫ y in anisotropicRescaleMap hN p ω x₀ ρ '' S, |f y| ∂volume := by
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hκ_pos : 0 < ρ ^ pMax hN p / ω ^ (pMax hN p - 1) :=
    div_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hω _)
  have hL : ∫ x in S, |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume =
      (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) *
        ∫ x in S, |f (anisotropicRescaleMap hN p ω x₀ ρ x)| ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [anisotropicRescaleSource_def, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hκ_pos]
  rw [hL, setIntegral_image_anisotropicRescaleMap hN p hω x₀ hρ hS (fun y ↦ |f y|), ← mul_assoc,
    prod_anisotropicBoxHalfSide hp hω hρ]
  congr 1
  have hω_exp : ω ^ (1 - (N : ℝ)) * ω ^ (pMax hN p - 1) = ω ^ (pMax hN p - (N : ℝ)) := by
    rw [← Real.rpow_add hω]; congr 1; ring
  have hρ0 : ρ ^ pMax hN p ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hω0 : ω ^ (pMax hN p - 1) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
  have hωN0 : ω ^ (pMax hN p - (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
  rw [mul_div_assoc', eq_comm, div_eq_iff hωN0]
  calc ω ^ (1 - (N : ℝ)) * ρ ^ pMax hN p
      = (ω ^ (1 - (N : ℝ)) * ω ^ (pMax hN p - 1)) * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) := by
          field_simp [hω0]
    _ = ω ^ (pMax hN p - (N : ℝ)) * (ρ ^ pMax hN p / ω ^ (pMax hN p - 1)) := by rw [hω_exp]
    _ = ρ ^ pMax hN p / ω ^ (pMax hN p - 1) * ω ^ (pMax hN p - (N : ℝ)) := mul_comm _ _

private def pullTestFunV (hN : 1 ≤ N) (p : Fin N → ℝ) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ}
    (hρ : 0 < ρ) (φ : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1) :
    W1p (volume : Measure E) (anisotropicBox hN p ω x₀ ρ) 1 :=
  let d' : Fin N → ℝ := fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹
  have hc' : 0 < ∏ i : Fin N, d' i := Finset.prod_pos fun i _ ↦ inv_pos.2
    (anisotropicBoxHalfSide_pos hN p hω hρ i)
  W1p.compL (anisotropicRescaleInv hN p ω x₀ ρ) ENNReal.one_ne_top
    (fun y _ ↦
      (hasFDerivAt_anisotropicRescaleInv hN p ω x₀ ρ y).differentiableAt.differentiableWithinAt)
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.injective.injOn
    (mapsTo_anisotropicRescaleInv hN p hω x₀ hρ)
    (fun y _ ↦ by rw [fderiv_anisotropicRescaleInv]) hc'
    (fun y _ ↦ by
      change ∏ i, d' i ≤ |(fderiv ℝ (anisotropicRescaleInv hN p ω x₀ ρ) y).det|
      rw [fderiv_anisotropicRescaleInv, det_diagScale, abs_of_pos hc']) φ

private lemma memAnisotropicW1p0_pullTestFunV (hN : 1 ≤ N) {p : Fin N → ℝ} {ω : ℝ} (hω : 0 < ω)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hφ : MemAnisotropicW1p0 (openCube (0 : Fin N → ℝ) 1) p φ) :
    MemAnisotropicW1p0 (anisotropicBox hN p ω x₀ ρ) p
      (pullTestFunV hN p hω x₀ hρ φ) :=
  MemAnisotropicW1p0.compL_diagonal (anisotropicRescaleInv hN p ω x₀ ρ)
    (-diagScale (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹) x₀)
    (fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹)
    (anisotropicRescaleInv_eq_add_diagScale hN p ω x₀ ρ) _ _ _ _ _ _
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.isProperMap
    (preimage_anisotropicRescaleInv_openCube hN p hω x₀ hρ) hφ

/-- Rescaled weak solution theorem `\label{eq3.6}` for `anisotropicRescale`. -/
theorem isWeakSolution_anisotropicRescale (hN : 1 ≤ N) {Ω : Opens E} {a : Fin N → E → E → ℝ}
    {p : Fin N → ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsWeakSolution Ω a p f u) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {s : ℝ} (hs : s = 1 ∨ s = -1) (μ : ℝ) :
    IsWeakSolution (openCube (0 : Fin N → ℝ) 1) (anisotropicRescaleCoeff hN a p ω x₀ ρ s) p
      (anisotropicRescaleSource hN p ω x₀ ρ s f)
      (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) := by
  refine ⟨memAnisotropicW1p_anisotropicRescale hN hu.memAnisotropicW1p ω hω x₀ ρ hρ hVΩ s μ,
    fun φ hφ hφ_nonneg hφ_bdd ↦ ?_⟩
  let V : Opens E := anisotropicBox hN p ω x₀ ρ
  let B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
  let d' : Fin N → ℝ := fun i ↦ (anisotropicBoxHalfSide hN p ω ρ i)⁻¹
  let J : ℝ := ∏ i : Fin N, anisotropicBoxHalfSide hN p ω ρ i
  have hJ_pos := prod_anisotropicBoxHalfSide_pos hN p hω hρ
  let ψ₀ : W1p (volume : Measure E) (anisotropicBox hN p ω x₀ ρ) 1 :=
    pullTestFunV hN p hω x₀ hρ φ
  have hψ₀ : MemAnisotropicW1p0 (anisotropicBox hN p ω x₀ ρ) p ψ₀ :=
    memAnisotropicW1p0_pullTestFunV hN hω x₀ hρ hφ
  let ψ : W1p (volume : Measure E) Ω 1 :=
    (W1p0.extendByZeroL hVΩ ⟨ψ₀, hψ₀.mem_w1p0Submodule⟩ : W1p (volume : Measure E) Ω 1)
  have hψ_val : (W1p.value ψ : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω : Set E)]
      (V : Set E).indicator (W1p.value ψ₀ : E → ℝ) := by
    dsimp only [ψ, V]
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ
      (anisotropicBox hN p ω x₀ ρ).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.2 hVΩ) _
  have hψ₀_val : (W1p.value ψ₀ : E → ℝ) =ᵐ[(volume : Measure E).restrict (V : Set E)]
      fun y ↦ W1p.value φ (anisotropicRescaleInv hN p ω x₀ ρ y) := by
    simpa [ψ₀, pullTestFunV] using W1p.value_compL_ae (anisotropicRescaleInv hN p ω x₀ ρ)
      ENNReal.one_ne_top _ _ _ _ _ _ φ
  have hψ_nonneg : ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), 0 ≤ W1p.value ψ y := by
    have h1 : ∀ᵐ y ∂(volume : Measure E).restrict (V : Set E), 0 ≤ W1p.value ψ₀ y := by
      filter_upwards [hψ₀_val, ae_comp_anisotropicRescaleInv hN p hω x₀ hρ hφ_nonneg]
        with y hy1 hy2; rwa [hy1]
    filter_upwards [hψ_val, ae_restrict_of_ae ((ae_restrict_iff' V.isOpen.measurableSet).1 h1)]
      with y hy1 hy2; rw [hy1]; by_cases hyV : y ∈ (V : Set E) <;> simp [hyV, hy2]
  have hψ_bdd : ∃ C : ℝ, ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), |W1p.value ψ y| ≤ C := by
    obtain ⟨C, hC⟩ := hφ_bdd
    refine ⟨max C 0, ?_⟩
    have h1 : ∀ᵐ y ∂(volume : Measure E).restrict (V : Set E), |W1p.value ψ₀ y| ≤ max C 0 := by
      filter_upwards [hψ₀_val, ae_comp_anisotropicRescaleInv hN p hω x₀ hρ hC] with y hy1 hy2
      rw [hy1]; exact hy2.trans (le_max_left C 0)
    filter_upwards [hψ_val, ae_restrict_of_ae ((ae_restrict_iff' V.isOpen.measurableSet).1 h1)]
      with y hy1 hy2
    rw [hy1]; by_cases hyV : y ∈ (V : Set E)
    · rw [indicator_of_mem hyV]; exact hy2 hyV
    · rw [indicator_of_notMem hyV, abs_zero]; exact le_max_right C 0
  have hid : ∫ y in (Ω : Set E), ∑ i : Fin N,
      a i y (W1p.gradient u y) * partialDeriv i ψ y ∂volume =
      ∫ y in (Ω : Set E), f y * W1p.value ψ y ∂volume :=
    hu.test_eq (MemAnisotropicW1p0.extendByZeroL hVΩ hψ₀) hψ_nonneg hψ_bdd
  have hid_lhs_V : ∫ y in (Ω : Set E), ∑ i : Fin N,
      a i y (W1p.gradient u y) * partialDeriv i ψ y ∂volume =
      ∫ y in (V : Set E), ∑ i : Fin N,
        a i y (W1p.gradient u y) * partialDeriv i ψ₀ y ∂volume := by
    have hae : (fun y ↦ ∑ i : Fin N, a i y (W1p.gradient u y) * partialDeriv i ψ y) =ᵐ[
        (volume : Measure E).restrict (Ω : Set E)]
        (V : Set E).indicator (fun y ↦ ∑ i : Fin N,
          a i y (W1p.gradient u y) * partialDeriv i ψ₀ y) := by
      filter_upwards [ae_all_iff.2 fun i ↦
        partialDeriv_extendByZeroL_ae hVΩ i ⟨ψ₀, hψ₀.mem_w1p0Submodule⟩] with y hy
      by_cases hyV : y ∈ (V : Set E)
      · rw [indicator_of_mem hyV]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hy i, indicator_of_mem hyV]
      · rw [indicator_of_notMem hyV]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hy i, indicator_of_notMem hyV, mul_zero]
    rw [integral_congr_ae hae, setIntegral_indicator V.isOpen.measurableSet,
      inter_eq_self_of_subset_right (SetLike.coe_subset_coe.2 hVΩ)]
  have hid_rhs_V : ∫ y in (Ω : Set E), f y * W1p.value ψ y ∂volume =
      ∫ y in (V : Set E), f y * W1p.value ψ₀ y ∂volume := by
    have hae : (fun y ↦ f y * W1p.value ψ y) =ᵐ[(volume : Measure E).restrict (Ω : Set E)]
        (V : Set E).indicator (fun y ↦ f y * W1p.value ψ₀ y) := by
      filter_upwards [hψ_val] with y hy
      rw [hy]; by_cases hyV : y ∈ (V : Set E) <;> simp [hyV]
    rw [integral_congr_ae hae, setIntegral_indicator V.isOpen.measurableSet,
      inter_eq_self_of_subset_right (SetLike.coe_subset_coe.2 hVΩ)]
  have hψ₀_pd : ∀ i : Fin N, (partialDeriv i ψ₀ : E → ℝ) =ᵐ[
      (volume : Measure E).restrict (V : Set E)]
      fun y ↦ d' i * partialDeriv i φ (anisotropicRescaleInv hN p ω x₀ ρ y) := fun i ↦ by
    simpa [ψ₀, pullTestFunV] using partialDeriv_compL_diagonal_ae
      (anisotropicRescaleInv hN p ω x₀ ρ) (-diagScale d' x₀) d'
      (anisotropicRescaleInv_eq_add_diagScale hN p ω x₀ ρ) ENNReal.one_ne_top _ _ _ _ _ _ i φ
  have hid_lhs_pull : ∫ y in (V : Set E), ∑ i : Fin N,
      a i y (W1p.gradient u y) * partialDeriv i ψ₀ y ∂volume =
      J * ∫ x in (B₁ : Set E), ∑ i : Fin N,
        a i (anisotropicRescaleMap hN p ω x₀ ρ x)
          (W1p.gradient u (anisotropicRescaleMap hN p ω x₀ ρ x)) *
          (d' i * partialDeriv i φ x) ∂volume := by
    have hae : (fun y ↦ ∑ i : Fin N, a i y (W1p.gradient u y) * partialDeriv i ψ₀ y) =ᵐ[
        (volume : Measure E).restrict (V : Set E)]
        fun y ↦ ∑ i : Fin N, a i y (W1p.gradient u y) *
          (d' i * partialDeriv i φ (anisotropicRescaleInv hN p ω x₀ ρ y)) := by
      filter_upwards [ae_all_iff.2 hψ₀_pd] with y hy
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hy i]
    rw [integral_congr_ae hae, show (V : Set E) = anisotropicRescaleMap hN p ω x₀ ρ '' (B₁ : Set E)
        from (image_openCube_zero_one_anisotropicRescaleMap hN p hω x₀ hρ).symm,
      setIntegral_image_anisotropicRescaleMap hN p hω x₀ hρ B₁.isOpen.measurableSet _]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by rw [anisotropicRescaleInv_comp_map hN p hω x₀ hρ x]
  have hid_rhs_pull : ∫ y in (V : Set E), f y * W1p.value ψ₀ y ∂volume =
      J * ∫ x in (B₁ : Set E),
        f (anisotropicRescaleMap hN p ω x₀ ρ x) * W1p.value φ x ∂volume := by
    have hae : (fun y ↦ f y * W1p.value ψ₀ y) =ᵐ[(volume : Measure E).restrict (V : Set E)]
        fun y ↦ f y * W1p.value φ (anisotropicRescaleInv hN p ω x₀ ρ y) := by
      filter_upwards [hψ₀_val] with y hy; rw [hy]
    rw [integral_congr_ae hae, show (V : Set E) = anisotropicRescaleMap hN p ω x₀ ρ '' (B₁ : Set E)
        from (image_openCube_zero_one_anisotropicRescaleMap hN p hω x₀ hρ).symm,
      setIntegral_image_anisotropicRescaleMap hN p hω x₀ hρ B₁.isOpen.measurableSet _]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [anisotropicRescaleInv_comp_map hN p hω x₀ hρ x]
  have hid_B₁ : ∫ x in (B₁ : Set E), ∑ i : Fin N,
      a i (anisotropicRescaleMap hN p ω x₀ ρ x)
        (W1p.gradient u (anisotropicRescaleMap hN p ω x₀ ρ x)) *
        (d' i * partialDeriv i φ x) ∂volume =
      ∫ x in (B₁ : Set E),
        f (anisotropicRescaleMap hN p ω x₀ ρ x) * W1p.value φ x ∂volume :=
    mul_left_cancel₀ hJ_pos.ne'
      ((hid_lhs_pull.symm.trans (hid_lhs_V.symm.trans (hid.trans hid_rhs_V))).trans hid_rhs_pull)
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hgrad_rec : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      s • diagScale (fun j ↦ ω / anisotropicBoxHalfSide hN p ω ρ j)
        (W1p.gradient (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) x) =
        W1p.gradient u (anisotropicRescaleMap hN p ω x₀ ρ x) := by
    filter_upwards [gradient_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ s μ u] with x hx
    rw [hx]; ext j; simp only [PiLp.smul_apply, smul_eq_mul, diagScale_apply]
    calc s * (ω / anisotropicBoxHalfSide hN p ω ρ j *
          (s * (anisotropicBoxHalfSide hN p ω ρ j / ω *
            W1p.gradient u (anisotropicRescaleMap hN p ω x₀ ρ x) j)))
        = (s * s) * ((ω / anisotropicBoxHalfSide hN p ω ρ j) *
            (anisotropicBoxHalfSide hN p ω ρ j / ω)) *
            W1p.gradient u (anisotropicRescaleMap hN p ω x₀ ρ x) j := by ring
      _ = W1p.gradient u (anisotropicRescaleMap hN p ω x₀ ρ x) j := by
          rw [hs2, one_mul, div_mul_div_cancel₀ (anisotropicBoxHalfSide_ne_zero hN p hω hρ j),
            div_self hω.ne', one_mul]
  let κ : ℝ := ρ ^ pMax hN p / ω ^ (pMax hN p - 1)
  have hscaled := congrArg (fun t : ℝ ↦ (s * κ) * t) hid_B₁
  rw [← integral_const_mul, ← integral_const_mul] at hscaled
  refine (integral_congr_ae ?_).trans (hscaled.trans (integral_congr_ae ?_))
  · filter_upwards [hgrad_rec] with x hx
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [anisotropicRescaleCoeff_def, hx]
    dsimp only [κ, d']; ring
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only; rw [anisotropicRescaleSource_def]; ring

/-- Rescaled weak solution theorem `\label{eq3.6}` for `anisotropicRescaleMinus` (`ũ⁻`, `s = 1`).
-/
theorem isWeakSolution_anisotropicRescaleMinus (hN : 1 ≤ N) {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsWeakSolution Ω a p f u) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) :
    IsWeakSolution (openCube (0 : Fin N → ℝ) 1) (anisotropicRescaleCoeff hN a p ω x₀ ρ 1) p
      (anisotropicRescaleSource hN p ω x₀ ρ 1 f)
      (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) :=
  isWeakSolution_anisotropicRescale hN hu hω x₀ hρ hVΩ (Or.inl rfl) _

/-- Rescaled weak solution theorem `\label{eq3.6}` for `anisotropicRescalePlus` (`ũ⁺`, `s = -1`).
-/
theorem isWeakSolution_anisotropicRescalePlus (hN : 1 ≤ N) {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {f : E → ℝ} {u : W1p (volume : Measure E) Ω 1}
    (hu : IsWeakSolution Ω a p f u) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) :
    IsWeakSolution (openCube (0 : Fin N → ℝ) 1) (anisotropicRescaleCoeff hN a p ω x₀ ρ (-1)) p
      (anisotropicRescaleSource hN p ω x₀ ρ (-1) f)
      (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) :=
  isWeakSolution_anisotropicRescale hN hu hω x₀ hρ hVΩ (Or.inr rfl) _

/-- Bounded weak solution theorem for `anisotropicRescaleMinus` (`ũ⁻`) with bound `M̃ = 1` when
`essOscOn (anisotropicBox hN p ω x₀ ρ) (W1p.value u) ≤ ω`. -/
theorem isBoundedWeakSolution_anisotropicRescaleMinus (hN : 1 ≤ N) {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {M : ℝ} {f : E → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : IsBoundedWeakSolution Ω a p M f u) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (hosc : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω) :
    IsBoundedWeakSolution (openCube (0 : Fin N → ℝ) 1)
      (anisotropicRescaleCoeff hN a p ω x₀ ρ 1) p 1
      (anisotropicRescaleSource hN p ω x₀ ρ 1 f)
      (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) := by
  refine ⟨zero_le_one, ?_,
    isWeakSolution_anisotropicRescaleMinus hN hu.isWeakSolution hω x₀ hρ hVΩ⟩
  filter_upwards [ae_mem_Icc_value_anisotropicRescaleMinus_of_abs_le hN p hω x₀ hρ hVΩ
    hu.ae_abs_le hosc] with x hx
  exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩

/-- Bounded weak solution theorem for `anisotropicRescalePlus` (`ũ⁺`) with bound `M̃ = 1` when
`essOscOn (anisotropicBox hN p ω x₀ ρ) (W1p.value u) ≤ ω`. -/
theorem isBoundedWeakSolution_anisotropicRescalePlus (hN : 1 ≤ N) {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {M : ℝ} {f : E → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : IsBoundedWeakSolution Ω a p M f u) {ω : ℝ}
    (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (hosc : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω) :
    IsBoundedWeakSolution (openCube (0 : Fin N → ℝ) 1)
      (anisotropicRescaleCoeff hN a p ω x₀ ρ (-1)) p 1
      (anisotropicRescaleSource hN p ω x₀ ρ (-1) f)
      (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) := by
  refine ⟨zero_le_one, ?_,
    isWeakSolution_anisotropicRescalePlus hN hu.isWeakSolution hω x₀ hρ hVΩ⟩
  filter_upwards [ae_mem_Icc_value_anisotropicRescalePlus_of_abs_le hN p hω x₀ hρ hVΩ
    hu.ae_abs_le hosc] with x hx
  exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩

end RescaledPDE

end Papers.arxiv_2505_03381
