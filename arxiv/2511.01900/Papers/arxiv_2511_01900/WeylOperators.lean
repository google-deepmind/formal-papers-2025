module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01900.Operators

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral

/-!
# Weyl Operators and Discrete Fourier Duality (`arXiv:2511.01900`)

Formalizes continuous and discrete Weyl operators (`contWeylUFun`, `contWeylVFun`, `contWeylUOp`,
`contWeylVOp`, `discWeylU`, `discCoordWeylU`, `discWeylV`), their Weyl commutation relations
(exact continuous, exact cyclic modular discrete, interior commutation and wraparound
non-commutation for `discCoordWeylU`), actions on position functionals and momentum eigenfunctions,
coprime discrete Fourier duality, and source discrepancy disproofs under standard Lean axioms,
following Sections 3–4 (lines 311–315, 631–686) of Boris Zilber, *Dirac - von Neumann axioms in
the setting of Continuous Model Theory* (`arXiv:2511.01900`,
`afterDaxioms.tex`).

## Source correspondence (`afterDaxioms.tex`)

* Lines 311–315, 631–663: `contWeylUFun`, `contWeylVFun`, `contWeylUOp`,
  `contWeylVOp`, `positionFunctional_comp_contWeylUOp`, `positionFunctional_comp_contWeylVOp`,
  `contWeylVFun_sec3MomentumPred`, `genPredToDual_sec3MomentumPred_contWeylVOp`,
  `tendsto_cont_fourier_shift_one`, `contWeyl_comm`, `contWeylVFun_momentumPred`,
  `contWeylUFun_momentumPred`, `discWeylU`, `discWeylV`, `discWeyl_comm`, `discCoordWeylU`,
  `discCoordWeylU_discWeylV_comm_of_support`, `discCoordWeylU_discWeylV_ne_global_comm`,
  `discWeylU_discPositionKet`, `discWeylV_discPositionKet`.
* Lines 661–674: `discMomentumVec`, `disc_fourier_inversion`,
  `not_disc_fourier_inversion_four_two`, `discWeylV_discMomentumVec`, `discWeylU_discMomentumVec`,
  `discWeylU_discMomentumVec_coprime`, `exists_discWeylU_discMomentumVec_ne_shift_one`,
  `exists_discWeylV_discMomentumVec_ne_line662`, `exists_contWeylVFun_momentumPred_ne`,
  `exists_contWeylUFun_momentumPred_ne`.

## Formalization Notes

* Line 662 writes `V : v[p] ↦ exp(-i ν p h) v[p]` and `U : v[p] ↦ v[p - 1]` on both `U(∞)` and
  `U(n)` (for `U(∞)`, `contWeylVFun_momentumPred`, `contWeylUFun_momentumPred`,
  `exists_contWeylVFun_momentumPred_ne`, `exists_contWeylUFun_momentumPred_ne`; for `U(n)` with
  `m = 1`, `discWeylU_discMomentumVec_ne_sub_one`; and with `m = h_n` of `\label{FourierF}`,
  `discWeylU_discMomentumVec_coprime`, `exists_discWeylU_discMomentumVec_ne_shift_one`,
  `exists_discWeylV_discMomentumVec_ne_line662`).
* Line 671 omits `gcd(|h_n|, n) = 1` in discrete Fourier inversion
  (`disc_fourier_inversion`, `not_disc_fourier_inversion_four_two`).
* `discCoordWeylU` (repaired ultraproduct modulation replacing line 641's `ν = 2π/n` for Theorem 1)
  satisfies interior commutation (`discCoordWeylU_discWeylV_comm_of_support`) but fails global
  commutation due to lattice wraparound (`discCoordWeylU_discWeylV_ne_global_comm`).
-/

public section

namespace Papers.arxiv_2511_01900

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

private lemma bounded_of_mem_contTestSubmodule' {r : ℕ} {φ : (Fin r → ℝ) → ℂ}
    (hφ : φ ∈ contTestSubmodule r) : ∃ M : ℝ≥0, ∀ x, ‖φ x‖ ≤ (M : ℝ) := by
  rcases hφ with ⟨hsupp, _, hK⟩
  obtain ⟨C, hC⟩ := hsupp.bddAbove_image hK.continuous.norm.continuousOn
  refine ⟨Real.toNNReal C, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (mem_upperBounds.1 hC _ (Set.mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma lipschitzWith_mul_bdd' {X : Type*} [PseudoMetricSpace X] {f g : X → ℂ}
    {Kf Kg Mf Mg : ℝ≥0} (hfL : LipschitzWith Kf f) (hgL : LipschitzWith Kg g)
    (hfM : ∀ x, ‖f x‖ ≤ (Mf : ℝ)) (hgM : ∀ x, ‖g x‖ ≤ (Mg : ℝ)) :
    LipschitzWith (Mf * Kg + Kf * Mg) (fun x ↦ f x * g x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hf := Complex.dist_eq (f x) (f y) ▸ hfL.dist_le_mul x y
    have hg := Complex.dist_eq (g x) (g y) ▸ hgL.dist_le_mul x y
    rw [Complex.dist_eq, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by
      ring]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul (hfM x) hg (norm_nonneg _) Mf.coe_nonneg)) ((norm_mul_le _ _).trans
      (mul_le_mul hf (hgM y) (norm_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg)))).trans ?_)
    push_cast; linarith

/-! ### 1. Continuous Weyl Operators `U` and `V` -/

private lemma lipschitzWith_exp_I_coord0 :
    LipschitzWith 1 (fun x : Fin 1 → ℝ ↦ Complex.exp (Complex.I * (x 0 : ℂ))) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Complex.dist_eq, show Complex.exp (Complex.I * (x 0 : ℂ)) -
      Complex.exp (Complex.I * (y 0 : ℂ)) = Complex.exp (Complex.I * (y 0 : ℂ)) *
        (Complex.exp (Complex.I * ((x 0 - y 0 : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub]; congr 2; ring,
      norm_mul, mul_comm Complex.I (y 0 : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
      ((dist_eq_norm (x 0) (y 0)).symm ▸ dist_le_pi_dist x y 0)

/-- Continuous Weyl modulation operator multiplying `ψ(x)` by `exp (I * x₀)`. -/
noncomputable def contWeylUFun (ψ : (Fin 1 → ℝ) → ℂ) : (Fin 1 → ℝ) → ℂ :=
  fun x ↦ Complex.exp (Complex.I * (x 0 : ℂ)) * ψ x

/-- Defining formula for `contWeylUFun`. -/
theorem contWeylUFun_def (ψ : (Fin 1 → ℝ) → ℂ) :
    contWeylUFun ψ = fun x ↦ Complex.exp (Complex.I * (x 0 : ℂ)) * ψ x := by rfl

/-- Pointwise evaluation of `contWeylUFun`. -/
@[simp] theorem contWeylUFun_apply (ψ : (Fin 1 → ℝ) → ℂ) (x : Fin 1 → ℝ) :
    contWeylUFun ψ x = Complex.exp (Complex.I * (x 0 : ℂ)) * ψ x := by rfl

/-- Continuous Weyl translation operator shifting `ψ(x)` to `ψ(x - ħ)`. -/
noncomputable def contWeylVFun (ħ : ℝ) (ψ : (Fin 1 → ℝ) → ℂ) : (Fin 1 → ℝ) → ℂ :=
  fun x ↦ ψ (fun _ ↦ x 0 - ħ)

/-- Defining formula for `contWeylVFun`. -/
theorem contWeylVFun_def (ħ : ℝ) (ψ : (Fin 1 → ℝ) → ℂ) :
    contWeylVFun ħ ψ = fun x ↦ ψ (fun _ ↦ x 0 - ħ) := by rfl

/-- Pointwise evaluation of `contWeylVFun`. -/
@[simp] theorem contWeylVFun_apply (ħ : ℝ) (ψ : (Fin 1 → ℝ) → ℂ) (x : Fin 1 → ℝ) :
    contWeylVFun ħ ψ x = ψ (fun _ ↦ x 0 - ħ) := by rfl

/-- `contWeylUFun` maps `contTestSubmodule 1` into itself. -/
theorem contWeylU_mem_contTestSubmodule {ψ : (Fin 1 → ℝ) → ℂ} (hψ : ψ ∈ contTestSubmodule 1) :
    contWeylUFun ψ ∈ contTestSubmodule 1 := by
  obtain ⟨Mψ, hMψ⟩ := bounded_of_mem_contTestSubmodule' hψ; rcases hψ with ⟨hsupp, Kψ, hKψ⟩
  have hbd : ∀ x : Fin 1 → ℝ, ‖Complex.exp (Complex.I * (x 0 : ℂ))‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    fun x ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num
  exact ⟨hsupp.mul_left, _, lipschitzWith_mul_bdd' lipschitzWith_exp_I_coord0 hKψ hbd hMψ⟩

/-- `contWeylVFun ħ` maps `contTestSubmodule 1` into itself. -/
theorem contWeylV_mem_contTestSubmodule (ħ : ℝ) {ψ : (Fin 1 → ℝ) → ℂ}
    (hψ : ψ ∈ contTestSubmodule 1) : contWeylVFun ħ ψ ∈ contTestSubmodule 1 := by
  rcases hψ with ⟨hsupp, Kψ, hKψ⟩
  have hshift_eq : contWeylVFun ħ ψ = ψ ∘ (Homeomorph.subRight (fun _ : Fin 1 ↦ ħ)) :=
    funext fun x ↦ congrArg ψ (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)
  have hlip : LipschitzWith 1 (fun x : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ x 0 - ħ)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]; exact (dist_pi_le_iff dist_nonneg).2 fun _ ↦ by
        simpa [Real.dist_eq] using dist_le_pi_dist x y 0
  exact ⟨hshift_eq ▸ hsupp.comp_homeomorph (Homeomorph.subRight (fun _ : Fin 1 ↦ ħ)),
    Kψ * 1, hKψ.comp hlip⟩

/-- Linear Weyl modulation operator on `contTestSubmodule 1`. -/
noncomputable def contWeylUOp : contTestSubmodule 1 →ₗ[ℂ] contTestSubmodule 1 where
  toFun ψ := ⟨contWeylUFun ψ.1, contWeylU_mem_contTestSubmodule ψ.2⟩
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' c ψ := by
    ext x
    change Complex.exp (Complex.I * (x 0 : ℂ)) * (c * ψ.1 x) =
      c * (Complex.exp (Complex.I * (x 0 : ℂ)) * ψ.1 x)
    ring

/-- Pointwise evaluation of `contWeylUOp`. -/
@[simp] theorem contWeylUOp_coe_apply (ψ : contTestSubmodule 1) (x : Fin 1 → ℝ) :
    (contWeylUOp ψ : (Fin 1 → ℝ) → ℂ) x = contWeylUFun ψ.1 x := by rfl

/-- Linear Weyl translation operator on `contTestSubmodule 1`. -/
noncomputable def contWeylVOp (ħ : ℝ) : contTestSubmodule 1 →ₗ[ℂ] contTestSubmodule 1 where
  toFun ψ := ⟨contWeylVFun ħ ψ.1, contWeylV_mem_contTestSubmodule ħ ψ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `contWeylVOp`. -/
@[simp] theorem contWeylVOp_coe_apply (ħ : ℝ) (ψ : contTestSubmodule 1) (x : Fin 1 → ℝ) :
    (contWeylVOp ħ ψ : (Fin 1 → ℝ) → ℂ) x = contWeylVFun ħ ψ.1 x := by rfl

/-- Action of `contWeylUOp` on `positionFunctional` (Section 3, line 313). -/
theorem positionFunctional_comp_contWeylUOp (x : Fin 1 → ℝ) (ψ : contTestSubmodule 1) :
    positionFunctional x (contWeylUOp ψ) =
      Complex.exp (Complex.I * (x 0 : ℂ)) * positionFunctional x ψ := by
  simp [positionFunctional_apply]

/-- Action of `contWeylVOp` on `positionFunctional` (Section 3, lines 313–315). -/
theorem positionFunctional_comp_contWeylVOp (ħ x : ℝ) (ψ : contTestSubmodule 1) :
    positionFunctional (fun _ ↦ x) (contWeylVOp ħ ψ) =
      positionFunctional (fun _ ↦ x - ħ) ψ := by
  simp [positionFunctional_apply]

/-- Action of `contWeylVFun 1` on `sec3MomentumPred p` (Section 3, line 312). -/
theorem contWeylVFun_sec3MomentumPred (p : ℝ) :
    contWeylVFun 1 (sec3MomentumPred p) =
      (Complex.exp (Complex.I * (p : ℂ)) • sec3MomentumPred p : C(Fin 1 → ℝ, ℂ)) := by
  ext x; simp only [contWeylVFun_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    sec3MomentumPred_apply, Complex.ofReal_sub, Complex.ofReal_one]
  rw [mul_left_comm (Complex.exp (Complex.I * (p : ℂ))), ← Complex.exp_add]
  congr 1; congr 1; ring

/-- Fourier transform shift for `contWeylVOp ħ` paired against `sec3MomentumPred p`. -/
theorem genPredToDual_sec3MomentumPred_contWeylVOp (ħ p : ℝ) (ψ : contTestSubmodule 1) :
    genPredToDual 1 (sec3MomentumPred p) (contWeylVOp ħ ψ) =
      Complex.exp (-Complex.I * (ħ : ℂ) * (p : ℂ)) *
        genPredToDual 1 (sec3MomentumPred p) ψ := by
  rw [genPredToDual_apply, genPredToDual_apply]
  have hint_fn (f : (Fin 1 → ℝ) → ℂ) : ∫ z : Fin 1 → ℝ, f z = ∫ y : ℝ, f (fun _ ↦ y) :=
    ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' f).symm.trans
      (congrArg (fun g : ℝ → ℂ ↦ ∫ y : ℝ, g y) (funext fun y ↦ congrArg f
        (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)))
  rw [hint_fn, hint_fn]
  have hsub := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ ψ.1 (fun _ ↦ y) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ((y + ħ : ℝ) : ℂ) * (p : ℂ)))) ħ
  rw [← integral_const_mul]
  refine (congrArg (fun f : ℝ → ℂ ↦ ∫ y : ℝ, f y) (funext fun y ↦ ?_)).trans
    (hsub.trans (congrArg (fun f : ℝ → ℂ ↦ ∫ y : ℝ, f y) (funext fun y ↦ ?_)))
  · rw [contWeylVOp_coe_apply, contWeylVFun_apply, sec3MomentumPred_apply]
    simp only [sub_add_cancel]
  · rw [sec3MomentumPred_apply]
    have hexp : Complex.exp (-Complex.I * ((y + ħ : ℝ) : ℂ) * (p : ℂ)) =
        Complex.exp (-Complex.I * (ħ : ℂ) * (p : ℂ)) *
          Complex.exp (-Complex.I * (y : ℂ) * (p : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring

/-- Gaussian-regularized Fourier shift identity (Section 3, line 315): shifting `x ↦ x + 1`
in the Fourier representation reproduces `ψ (x + 1)`. -/
theorem tendsto_cont_fourier_shift_one (ψ : contTestSubmodule 1) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ p : ℝ,
      Complex.exp (-(ε : ℂ) * (p : ℂ) ^ 2) *
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (p : ℂ) * ((x + 1 : ℝ) : ℂ)) *
          genPredToDual 1 (sec3MomentumPred p) ψ))
      (𝓝[>] 0) (𝓝 (positionFunctional (fun _ ↦ x) (contWeylVOp (-1) ψ))) := by
  have hlim := tendsto_cont_fourier_inversion_gauss ψ (x + 1)
  have heq : positionFunctional (fun _ ↦ x) (contWeylVOp (-1) ψ) = ψ.1 (fun _ ↦ x + 1) := by
    simp [positionFunctional_apply, contWeylVOp_coe_apply, contWeylVFun_apply]
  rw [heq]; refine hlim.congr fun ε ↦ congrArg (fun f : ℝ → ℂ ↦ ∫ p : ℝ, f p) (funext fun p ↦ ?_)
  rw [show Complex.I * ((x + 1 : ℝ) : ℂ) * (p : ℂ) =
    Complex.I * (p : ℂ) * ((x + 1 : ℝ) : ℂ) by ring]

/-- `contWeylUFun` preserves the `L²` inner product on `contTestSubmodule 1`. -/
theorem inner_contWeylU (φ ψ : contTestSubmodule 1) :
    inner ℂ (testToLp 1 ⟨contWeylUFun φ.1,
        contTestSubmodule_le_testSubmodule 1 (contWeylU_mem_contTestSubmodule φ.2)⟩)
      (testToLp 1 ⟨contWeylUFun ψ.1,
        contTestSubmodule_le_testSubmodule 1 (contWeylU_mem_contTestSubmodule ψ.2)⟩) =
      inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) := by
  rw [testToLp_inner, testToLp_inner]
  refine congrArg (fun f : (Fin 1 → ℝ) → ℂ ↦ ∫ x, f x) (funext fun x ↦ ?_)
  simp only [contWeylUFun_apply, map_mul]
  have hunit : Complex.exp (Complex.I * (x 0 : ℂ)) *
      conj (Complex.exp (Complex.I * (x 0 : ℂ))) = 1 := by
    rw [Complex.mul_conj', mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num
  linear_combination (ψ.1 x * conj (φ.1 x)) * hunit

/-- `contWeylVFun ħ` preserves the `L²` inner product on `contTestSubmodule 1`. -/
theorem inner_contWeylV (ħ : ℝ) (φ ψ : contTestSubmodule 1) :
    inner ℂ (testToLp 1 ⟨contWeylVFun ħ φ.1,
        contTestSubmodule_le_testSubmodule 1 (contWeylV_mem_contTestSubmodule ħ φ.2)⟩)
      (testToLp 1 ⟨contWeylVFun ħ ψ.1,
        contTestSubmodule_le_testSubmodule 1 (contWeylV_mem_contTestSubmodule ħ ψ.2)⟩) =
      inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) := by
  rw [testToLp_inner, testToLp_inner]
  have hfun : ∀ x : Fin 1 → ℝ, (fun _ : Fin 1 ↦ x 0 - ħ) = x - (fun _ : Fin 1 ↦ ħ) :=
    fun x ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  simpa [contWeylVFun_apply, hfun] using MeasureTheory.integral_sub_right_eq_self
    (fun x : Fin 1 → ℝ ↦ ψ.1 x * conj (φ.1 x)) (fun _ : Fin 1 ↦ ħ)

/-- Continuous Weyl commutation relation `U (V_ħ ψ) = exp (I * ħ) • V_ħ (U ψ)`. -/
theorem contWeyl_comm (ħ : ℝ) (ψ : (Fin 1 → ℝ) → ℂ) :
    contWeylUFun (contWeylVFun ħ ψ) =
      Complex.exp (Complex.I * (ħ : ℂ)) • contWeylVFun ħ (contWeylUFun ψ) := by
  ext x; simp only [contWeylUFun_apply, contWeylVFun_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sub]; rw [← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; ring

/-- Action of `contWeylVFun ħ` on `momentumPred ħ p` (`ħ ≠ 0`). -/
theorem contWeylVFun_momentumPred {ħ : ℝ} (hħ : ħ ≠ 0) (p : ℝ) :
    contWeylVFun ħ (momentumPred ħ p) =
      (Complex.exp (-Complex.I * (p : ℂ)) • momentumPred ħ p : C(Fin 1 → ℝ, ℂ)) := by
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  ext x; simp only [contWeylVFun_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    momentumPred_apply, Complex.ofReal_sub]
  rw [mul_left_comm (Complex.exp (-Complex.I * (p : ℂ))), ← Complex.exp_add]
  congr 1; congr 1; field_simp; ring

/-- Action of `contWeylUFun` on `momentumPred ħ p` (`ħ ≠ 0`). -/
theorem contWeylUFun_momentumPred {ħ : ℝ} (hħ : ħ ≠ 0) (p : ℝ) :
    contWeylUFun (momentumPred ħ p) = momentumPred ħ (p + ħ) := by
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  ext x; simp only [contWeylUFun_apply, momentumPred_apply, Complex.ofReal_add]
  rw [mul_left_comm (Complex.exp (Complex.I * (x 0 : ℂ))), ← Complex.exp_add]
  congr 1; congr 1; field_simp; ring

/-- Counterexample refuting line 662 on `U(∞)`: `contWeylVFun 2 (momentumPred 2 (π / 2))`
carries phase `exp(-i π / 2)` rather than `exp(-i (π / 2) * 2)`. -/
theorem exists_contWeylVFun_momentumPred_ne :
    ∃ ħ p : ℝ, ħ ≠ 0 ∧
      contWeylVFun ħ (momentumPred ħ p) ≠
        (Complex.exp (-Complex.I * (p : ℂ) * (ħ : ℂ)) • momentumPred ħ p : C(Fin 1 → ℝ, ℂ)) := by
  refine ⟨2, Real.pi / 2, by norm_num, fun heq ↦ ?_⟩
  rw [contWeylVFun_momentumPred (by norm_num)] at heq
  have h0 := congrFun heq (0 : Fin 1 → ℝ)
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, momentumPred_apply, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one] at h0
  have hpre : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne')
  have hexp := mul_right_cancel₀ hpre h0
  rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I * ((2 : ℝ) : ℂ) =
      ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring] at hexp
  have hre := congrArg Complex.re hexp
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, neg_div, Real.cos_neg,
    Real.cos_neg, Real.cos_pi_div_two, Real.cos_pi] at hre
  norm_num at hre

/-- Counterexample refuting line 662 on `U(∞)`: `contWeylUFun (momentumPred 1 0)` shifts to
`momentumPred 1 1` rather than `momentumPred 1 (-1)`. -/
theorem exists_contWeylUFun_momentumPred_ne :
    ∃ ħ p : ℝ, ħ ≠ 0 ∧
      contWeylUFun (momentumPred ħ p) ≠ (momentumPred ħ (p - 1) : (Fin 1 → ℝ) → ℂ) := by
  refine ⟨1, 0, one_ne_zero, fun heq ↦ ?_⟩
  rw [contWeylUFun_momentumPred one_ne_zero] at heq
  have hval := congrFun heq (fun _ : Fin 1 ↦ Real.pi / 2)
  simp only [momentumPred_apply, zero_add, zero_sub, Complex.ofReal_one, div_one,
    Complex.ofReal_neg, mul_one] at hval
  have hpre : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne')
  have hexp := mul_left_cancel₀ hpre hval
  rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring] at hexp
  have him := congrArg Complex.im hexp
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    Real.sin_pi_div_two] at him
  norm_num at him

/-! ### 2. Discrete Weyl Operators `discWeylU`, `discCoordWeylU`, and `discWeylV` -/

private noncomputable def mkPhaseIsometryEquiv (n : ℕ) (θ : FiniteLattice n → ℝ) :
    DiscTestSpace n ≃ₗᵢ[ℂ] DiscTestSpace n where
  toFun ψ := ⟨fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) * ψ k⟩
  invFun ψ := ⟨fun k ↦ Complex.exp (-Complex.I * (θ k : ℂ)) * ψ k⟩
  left_inv ψ := by ext k; dsimp; rw [← mul_assoc, ← Complex.exp_add,
    show -Complex.I * (θ k : ℂ) + Complex.I * (θ k : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  right_inv ψ := by ext k; dsimp; rw [← mul_assoc, ← Complex.exp_add,
    show Complex.I * (θ k : ℂ) + -Complex.I * (θ k : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  map_add' _ _ := by ext k; simp [mul_add]
  map_smul' _ _ := by ext k; dsimp; ring
  norm_map' ψ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      discTestSpace_inner_def, discTestSpace_inner_def]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp; simp only [Complex.mul_conj', norm_mul]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma exp_two_pi_I_div_eq_of_zmod_eq {n : ℕ} [NeZero n] {a b : ℤ}
    (hab : (a : ZMod n) = (b : ZMod n)) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hab, sub_self]
  have ha : (a : ℂ) = (b : ℂ) + (n : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith [sub_eq_iff_eq_add.1 hq] : a = b + (n : ℤ) * q)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [show 2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ) =
    2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) by
      rw [ha]; field_simp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Cyclic modular discrete Weyl modulation operator on `DiscTestSpace n`. -/
noncomputable def discWeylU (n : ℕ) : DiscTestSpace n ≃ₗᵢ[ℂ] DiscTestSpace n :=
  mkPhaseIsometryEquiv n fun k ↦ (2 * Real.pi / n) * (k.val : ℝ)

/-- Pointwise evaluation of `discWeylU`. -/
@[simp] theorem discWeylU_apply (n : ℕ) (ψ : DiscTestSpace n) (k : FiniteLattice n) :
    discWeylU n ψ k =
      Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ) * (k.val : ℂ)) * ψ k := by
  dsimp [discWeylU, mkPhaseIsometryEquiv]; congr 1; congr 1; push_cast; ring

/-- Cyclic discrete Weyl shift operator on `DiscTestSpace n` translating modulo `n` by `h`. -/
noncomputable def discWeylV (n : ℕ) [NeZero n] (h : ℤ) : DiscTestSpace n ≃ₗᵢ[ℂ] DiscTestSpace n :=
  let σ := (finiteLatticeEquivZMod n).trans ((Equiv.subRight (h : ZMod n)).trans
    (finiteLatticeEquivZMod n).symm)
  { toFun := fun ψ ↦ ⟨fun k ↦ ψ (σ k)⟩, invFun := fun ψ ↦ ⟨fun k ↦ ψ (σ.symm k)⟩,
    left_inv := fun ψ ↦ by ext k; simp [σ], right_inv := fun ψ ↦ by ext k; simp [σ],
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    norm_map' := fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        discTestSpace_inner_def, discTestSpace_inner_def]
      congr 2; exact Equiv.sum_comp σ fun k ↦ ψ k * conj (ψ k) }

/-- Pointwise evaluation of `discWeylV`. -/
@[simp] theorem discWeylV_apply (n : ℕ) [NeZero n] (h : ℤ) (ψ : DiscTestSpace n)
    (k : FiniteLattice n) : discWeylV n h ψ k =
      ψ ((finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n))) := by rfl

/-- Exact cyclic discrete Weyl commutation relation for `discWeylU` and `discWeylV`. -/
theorem discWeyl_comm (n : ℕ) [NeZero n] (h : ℤ) (ψ : DiscTestSpace n) :
    discWeylU n (discWeylV n h ψ) =
      Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ) * (h : ℂ)) •
        discWeylV n h (discWeylU n ψ) := by
  ext k; simp only [discWeylU_apply, discWeylV_apply, discTestSpace_smul_apply]
  set k' := (finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n))
  rw [← mul_assoc, ← Complex.exp_add]; congr 1
  have hk' : (k'.val : ZMod n) = (k.val : ZMod n) - (h : ZMod n) :=
    (finiteLatticeEquivZMod n).apply_symm_apply _
  have hz : (k.val : ZMod n) = ((k'.val + h : ℤ) : ZMod n) := by
    rw [Int.cast_add, hk', sub_add_cancel]
  exact (by congr 1; push_cast; ring : _ =
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).trans
    ((exp_two_pi_I_div_eq_of_zmod_eq hz).trans (by congr 1; push_cast; ring))

/-- Action of `discWeylU n` on `discPositionKet n r`. -/
theorem discWeylU_discPositionKet (n : ℕ) (r : FiniteLattice n) :
    discWeylU n (discPositionKet n r) =
      Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ) * (r.val : ℂ)) •
        discPositionKet n r := by ext k; by_cases hkr : k = r <;> simp [hkr]

/-- Action of `discWeylV n h` on `discPositionKet n r`. -/
theorem discWeylV_discPositionKet (n : ℕ) [NeZero n] (h : ℤ) (r : FiniteLattice n) :
    discWeylV n h (discPositionKet n r) =
      discPositionKet n ((finiteLatticeEquivZMod n).symm ((r.val : ZMod n) + (h : ZMod n))) := by
  ext k; simp only [discWeylV_apply, discPositionKet_apply]
  have heq : (finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n)) = r ↔
      k = (finiteLatticeEquivZMod n).symm ((r.val : ZMod n) + (h : ZMod n)) := by
    rw [Equiv.symm_apply_eq, Equiv.eq_symm_apply]; exact sub_eq_iff_eq_add
  simp [heq]

/-- Coordinate-scaled discrete Weyl modulation multiplying at site `k` by
`exp (I * latticeCoord n k)` (the ultraproduct-compatible repair of `discWeylU`). -/
noncomputable def discCoordWeylU (n : ℕ) : DiscTestSpace n ≃ₗᵢ[ℂ] DiscTestSpace n :=
  mkPhaseIsometryEquiv n (latticeCoord n)

/-- Pointwise evaluation of `discCoordWeylU`. -/
@[simp] theorem discCoordWeylU_apply (n : ℕ) (ψ : DiscTestSpace n) (k : FiniteLattice n) :
    discCoordWeylU n ψ k = Complex.exp (Complex.I * (latticeCoord n k : ℂ)) * ψ k := by rfl

/-- Exact pointwise interior commutation of `discCoordWeylU` and `discWeylV` when `k - h` stays
within `[-n/2, (n+1)/2)` without cyclic wraparound. -/
theorem discCoordWeylU_discWeylV_comm_at (n : ℕ) [NeZero n] (h : ℤ) (ψ : DiscTestSpace n)
    (k : FiniteLattice n) (hlo : -((n : ℤ) / 2) ≤ k.val - h) (hhi : k.val - h < ((n : ℤ) + 1) / 2) :
    discCoordWeylU n (discWeylV n h ψ) k =
      (Complex.exp (Complex.I * (latticeStep n : ℂ) * (h : ℂ)) •
        discWeylV n h (discCoordWeylU n ψ)) k := by
  simp only [discCoordWeylU_apply, discWeylV_apply, discTestSpace_smul_apply]
  let k₀ : FiniteLattice n := ⟨k.val - h, hlo, hhi⟩
  have hk₀ : (finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n)) = k₀ :=
    (finiteLatticeEquivZMod n).injective (by
      rw [(finiteLatticeEquivZMod n).apply_symm_apply]
      change _ = ((k.val - h : ℤ) : ZMod n); push_cast; rfl)
  rw [hk₀, ← mul_assoc, ← Complex.exp_add]; congr 1
  simp only [latticeCoord_def]; dsimp [k₀]; congr 1; push_cast; ring

/-- Interior commutation relation `discCoordWeylU n (discWeylV n h ψ) = exp(I dx h) • discWeylV n h
(discCoordWeylU n ψ)` whenever the shifted support of `ψ` avoids wraparound. -/
theorem discCoordWeylU_discWeylV_comm_of_support (n : ℕ) [NeZero n] (h : ℤ) (ψ : DiscTestSpace n)
    (hsupp : ∀ k : FiniteLattice n,
      (k.val - h < -((n : ℤ) / 2) ∨ ((n : ℤ) + 1) / 2 ≤ k.val - h) →
        ψ ((finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n))) = 0) :
    discCoordWeylU n (discWeylV n h ψ) =
      Complex.exp (Complex.I * (latticeStep n : ℂ) * (h : ℂ)) •
        discWeylV n h (discCoordWeylU n ψ) := by
  ext k
  by_cases hk : -((n : ℤ) / 2) ≤ k.val - h ∧ k.val - h < ((n : ℤ) + 1) / 2
  · exact discCoordWeylU_discWeylV_comm_at n h ψ k hk.1 hk.2
  · have hwrap : k.val - h < -((n : ℤ) / 2) ∨ ((n : ℤ) + 1) / 2 ≤ k.val - h := by omega
    simp [discCoordWeylU_apply, discWeylV_apply, discTestSpace_smul_apply, hsupp k hwrap]

/-- Counterexample showing `discCoordWeylU` fails exact global Weyl commutation on `DiscTestSpace 4`
for every scalar phase factor `c : ℂ` due to cyclic wraparound at the lattice boundary. -/
theorem discCoordWeylU_discWeylV_ne_global_comm :
    ∃ ψ : DiscTestSpace 4, ∀ c : ℂ,
      discCoordWeylU 4 (discWeylV 4 1 ψ) ≠ c • discWeylV 4 1 (discCoordWeylU 4 ψ) := by
  let r₀ : FiniteLattice 4 := ⟨0, by decide, by decide⟩
  let r₁ : FiniteLattice 4 := ⟨1, by decide, by decide⟩
  let k₁ : FiniteLattice 4 := ⟨1, by decide, by decide⟩
  let kwrap : FiniteLattice 4 := ⟨-2, by decide, by decide⟩
  let ψ : DiscTestSpace 4 := discPositionKet 4 r₀ + discPositionKet 4 r₁
  refine ⟨ψ, fun c heq ↦ ?_⟩
  have hs1 : (finiteLatticeEquivZMod 4).symm ((k₁.val : ZMod 4) - ((1 : ℤ) : ZMod 4)) = r₀ := by
    decide
  have hs2 : (finiteLatticeEquivZMod 4).symm ((kwrap.val : ZMod 4) - ((1 : ℤ) : ZMod 4)) = r₁ := by
    decide
  have hne : (r₀ : FiniteLattice 4) ≠ r₁ := by decide
  have hψr₀ : ψ r₀ = (latticeStep 4 : ℂ)⁻¹ := by
    simp [ψ, discPositionKet_apply, hne]
  have hψr₁ : ψ r₁ = (latticeStep 4 : ℂ)⁻¹ := by
    simp [ψ, discPositionKet_apply, hne.symm]
  have hstep : (latticeStep 4 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (latticeStep_pos (by decide)).ne')
  have hc1 : c = Complex.exp (Complex.I * (latticeStep 4 : ℂ)) := by
    have h1 := congrArg (fun v : DiscTestSpace 4 ↦ v k₁) heq
    change discCoordWeylU 4 (discWeylV 4 1 ψ) k₁ =
      (c • discWeylV 4 1 (discCoordWeylU 4 ψ)) k₁ at h1
    rw [discCoordWeylU_apply, discWeylV_apply, discTestSpace_smul_apply, discWeylV_apply,
      discCoordWeylU_apply, hs1, hψr₀] at h1
    have hc1' : Complex.exp (Complex.I * (latticeCoord 4 k₁ : ℂ)) =
        c * Complex.exp (Complex.I * (latticeCoord 4 r₀ : ℂ)) :=
      mul_right_cancel₀ hstep (h1.trans (mul_assoc _ _ _).symm)
    have hk₁_coord : latticeCoord 4 k₁ = latticeStep 4 := by simp [latticeCoord_def, k₁]
    have hr₀_coord : latticeCoord 4 r₀ = 0 := by simp [latticeCoord_def, r₀]
    rw [hk₁_coord, hr₀_coord, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hc1'
    exact hc1'.symm
  have hc2 : Complex.exp (Complex.I * (latticeCoord 4 kwrap : ℂ)) =
      c * Complex.exp (Complex.I * (latticeCoord 4 r₁ : ℂ)) := by
    have h2 := congrArg (fun v : DiscTestSpace 4 ↦ v kwrap) heq
    change discCoordWeylU 4 (discWeylV 4 1 ψ) kwrap =
      (c • discWeylV 4 1 (discCoordWeylU 4 ψ)) kwrap at h2
    rw [discCoordWeylU_apply, discWeylV_apply, discTestSpace_smul_apply, discWeylV_apply,
      discCoordWeylU_apply, hs2, hψr₁] at h2
    exact mul_right_cancel₀ hstep (h2.trans (mul_assoc _ _ _).symm)
  rw [hc1] at hc2
  have hkwrap_coord : latticeCoord 4 kwrap = -2 * latticeStep 4 := by
    simp [latticeCoord_def, kwrap]; ring
  have hr₁_coord : latticeCoord 4 r₁ = latticeStep 4 := by simp [latticeCoord_def, r₁]
  rw [hkwrap_coord, hr₁_coord, ← Complex.exp_add] at hc2
  have hs4 : 4 * latticeStep 4 = 2 * Real.sqrt (2 * Real.pi) := by
    rw [latticeStep_def, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_div (mul_nonneg two_pos.le Real.pi_pos.le), Real.sqrt_sq (by norm_num)]
    ring
  have hdiv : Complex.exp (Complex.I * ((2 * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((2 * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        (Complex.I * (latticeStep 4 : ℂ) + Complex.I * (latticeStep 4 : ℂ)) -
          Complex.I * ((-2 * latticeStep 4 : ℝ) : ℂ) := by
      rw [← hs4]; push_cast; ring
    rw [harg, Complex.exp_sub, hc2, div_self (Complex.exp_ne_zero _)]
  have hpi_lt : Real.pi < 2 * Real.sqrt (2 * Real.pi) := by
    have hsq : Real.pi ^ 2 < (2 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.two_pi_pos.le]
      nlinarith [Real.pi_pos, Real.pi_lt_four]
    exact (sq_lt_sq₀ Real.pi_pos.le (by positivity)).1 hsq
  have hlt_two_pi : 2 * Real.sqrt (2 * Real.pi) < 2 * Real.pi := by
    have hsq : (2 * Real.sqrt (2 * Real.pi)) ^ 2 < (2 * Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.two_pi_pos.le]
      nlinarith [Real.pi_gt_three]
    exact (sq_lt_sq₀ (by positivity) Real.two_pi_pos.le).1 hsq
  have hsin_pos : 0 < Real.sin (2 * Real.sqrt (2 * Real.pi) - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_neg : Real.sin (2 * Real.sqrt (2 * Real.pi)) < 0 := by
    have hper := Real.sin_add_pi (2 * Real.sqrt (2 * Real.pi) - Real.pi)
    rw [sub_add_cancel] at hper
    linarith
  have him := congrArg Complex.im hdiv
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  linarith

/-! ### 3. Discrete Fourier Basis `discMomentumVec` and Dual Weyl Actions -/

/-- Discrete momentum vector on `DiscTestSpace n` with integer scaling `h` and index `p`. -/
noncomputable def discMomentumVec (n : ℕ) (h : ℤ) (p : FiniteLattice n) : DiscTestSpace n :=
  ⟨fun r ↦ (Real.sqrt n : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r.val : ℂ) * (p.val : ℂ) / (n : ℂ))⟩

/-- Pointwise evaluation of `discMomentumVec`. -/
@[simp] theorem discMomentumVec_apply (n : ℕ) (h : ℤ) (p r : FiniteLattice n) :
    discMomentumVec n h p r = (Real.sqrt n : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r.val : ℂ) * (p.val : ℂ) / (n : ℂ)) := by
  rfl

/-- Discrete Fourier inversion on `FiniteLattice n` when `|h|` is coprime to `n`. -/
theorem disc_fourier_inversion {n : ℕ} [NeZero n] {h : ℤ} (hcop : Nat.Coprime h.natAbs n)
    (r s : FiniteLattice n) :
    (Real.sqrt n : ℂ)⁻¹ * ∑ p : FiniteLattice n,
      Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (p.val : ℂ) * (r.val : ℂ) / (n : ℂ)) *
        discMomentumVec n h p s = if s = r then 1 else 0 := by
  let m : ℤ := h * (s.val - r.val)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
  have hterm : ∀ p : FiniteLattice n,
      Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (p.val : ℂ) * (r.val : ℂ) / (n : ℂ)) *
        discMomentumVec n h p s = (Real.sqrt n : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((m * p.val : ℤ) : ℂ) / (n : ℂ)) := fun p ↦ by
    rw [discMomentumVec_apply, mul_left_comm _ (Real.sqrt n : ℂ)⁻¹, ← Complex.exp_add]
    congr 1; congr 1; dsimp [m]; push_cast; ring
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.mul_sum, ← mul_assoc,
    show (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ = (n : ℂ)⁻¹ by
      rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Nat.cast_nonneg n),
        Complex.ofReal_natCast]]
  let e : Fin n ≃ FiniteLattice n :=
    ({ toFun := fun j ↦ (j.1 : ZMod n), invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩,
       left_inv := fun j ↦ by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.2],
       right_inv := ZMod.natCast_zmod_val } : Fin n ≃ ZMod n).trans
      (finiteLatticeEquivZMod n).symm
  have hsum_fin : (∑ p : FiniteLattice n,
      Complex.exp (2 * Real.pi * Complex.I * ((m * p.val : ℤ) : ℂ) / (n : ℂ))) =
      ∑ j ∈ Finset.range n, ζ ^ j := by
    rw [← Equiv.sum_comp e, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hej : (((e j).val : ℤ) : ZMod n) = ((j.1 : ℤ) : ZMod n) := by
      rw [Int.cast_natCast]; exact (finiteLatticeEquivZMod n).apply_symm_apply (j.1 : ZMod n)
    rw [exp_two_pi_I_div_eq_of_zmod_eq (by simp [Int.cast_mul, hej] :
      ((m * (e j).val : ℤ) : ZMod n) = ((m * (j.1 : ℤ) : ℤ) : ZMod n))]
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsum_fin]; have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  by_cases hsr : s = r
  · subst hsr; simp [ζ, m, hnC]
  · simp only [hsr, ↓reduceIte]
    have hζ_ne : ζ - 1 ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h0)
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmn : (m : ℂ) = ((q * (n : ℤ) : ℤ) : ℂ) := mul_right_cancel₀ h2pi <| by
        have hq' := congrArg (· * (n : ℂ)) hq; push_cast
        linear_combination hq' - 2 * Real.pi * Complex.I * (m : ℂ) * div_mul_cancel₀ 1 hnC
      have hm_int : h * (s.val - r.val) = q * (n : ℤ) := Int.cast_injective hmn
      have hdvdZ : (n : ℤ) ∣ h * (s.val - r.val) := ⟨q, by rw [hm_int]; ring⟩
      have hdvd_diff : n ∣ (s.val - r.val).natAbs := hcop.symm.dvd_of_dvd_mul_left
        (Int.natAbs_mul h (s.val - r.val) ▸ Int.natAbs_dvd_natAbs.2 hdvdZ)
      have hlt_diff : (s.val - r.val).natAbs < n := by zify; simpa using s.abs_sub_lt r
      exact hsr (FiniteLattice.ext (sub_eq_zero.1 (Int.natAbs_eq_zero.1
        (Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff))))
    have hζ_pow : ζ ^ n = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul, show (n : ℂ) *
        (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp]; exact Complex.exp_int_mul_two_pi_mul_I m
    have hgeom := geom_sum_mul ζ n; rw [hζ_pow, sub_self] at hgeom
    simp [(mul_eq_zero.1 hgeom).resolve_right hζ_ne]

/-- Counterexample showing discrete Fourier inversion fails at `n = 4, h = 2` where
`gcd(2, 4) = 2 ≠ 1`. -/
theorem not_disc_fourier_inversion_four_two :
    ∃ r s : FiniteLattice 4,
      (Real.sqrt (4 : ℕ) : ℂ)⁻¹ * ∑ p : FiniteLattice 4,
        Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (p.val : ℂ) * (r.val : ℂ) /
            (4 : ℂ)) * discMomentumVec 4 2 p s ≠ if s = r then 1 else 0 := by
  let r : FiniteLattice 4 := ⟨0, by decide, by decide⟩
  let s : FiniteLattice 4 := ⟨-2, by decide, by decide⟩
  refine ⟨r, s, ?_⟩; have hsr : s ≠ r := by decide
  have hsqrt4 : (Real.sqrt (4 : ℕ) : ℂ) = 2 := by
    norm_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hterm : ∀ p : FiniteLattice 4,
      Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (p.val : ℂ) * (r.val : ℂ) /
          (4 : ℂ)) * discMomentumVec 4 2 p s = (2 : ℂ)⁻¹ := fun p ↦ by
    rw [discMomentumVec_apply, hsqrt4, (by norm_cast : (r.val : ℂ) = 0), mul_zero, zero_div,
      Complex.exp_zero, one_mul, (by norm_cast : (s.val : ℂ) = -2),
      show 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (-2 : ℂ) * (p.val : ℂ) / ((4 : ℕ) : ℂ) =
        ((-p.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [hsr, ↓reduceIte, hsqrt4, Finset.sum_congr rfl fun p _ ↦ hterm p,
    Finset.sum_const, Finset.card_univ, card_finiteLattice]; norm_num

/-- Action of `discWeylV n h` on `discMomentumVec n m p`. -/
theorem discWeylV_discMomentumVec (n : ℕ) [NeZero n] (h m : ℤ) (p : FiniteLattice n) :
    discWeylV n h (discMomentumVec n m p) =
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (h : ℂ) * (p.val : ℂ) / (n : ℂ)) •
        discMomentumVec n m p := by
  ext r; simp only [discWeylV_apply, discMomentumVec_apply, discTestSpace_smul_apply]
  set r' := (finiteLatticeEquivZMod n).symm ((r.val : ZMod n) - (h : ZMod n))
  rw [mul_left_comm _ (Real.sqrt n : ℂ)⁻¹, ← Complex.exp_add]; congr 1
  have hr' : (r'.val : ZMod n) = (r.val : ZMod n) - (h : ZMod n) :=
    (finiteLatticeEquivZMod n).apply_symm_apply _
  have hz : ((m * r'.val * p.val : ℤ) : ZMod n) = ((m * (r.val - h) * p.val : ℤ) : ZMod n) := by
    simp [Int.cast_mul, Int.cast_sub, hr']
  exact (by congr 1; push_cast; ring : _ =
    Complex.exp (2 * Real.pi * Complex.I * ((m * r'.val * p.val : ℤ) : ℂ) / (n : ℂ))).trans
    ((exp_two_pi_I_div_eq_of_zmod_eq hz).trans (by congr 1; push_cast; ring))

/-- Counterexample refuting line 662 on `U(n)` with `m = h_n` of `\label{FourierF}` (`n = 5`,
`h_n = 2`, `p = 1`): `discWeylV` carries phase `exp(-2π i * 4 / 5)` rather than
`exp(-2π i * 2 / 5)`. -/
theorem exists_discWeylV_discMomentumVec_ne_line662 :
    ∃ (p : FiniteLattice 5),
      discWeylV 5 2 (discMomentumVec 5 2 p) ≠
        Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (p.val : ℂ) / (5 : ℂ)) •
          discMomentumVec 5 2 p := by
  let p : FiniteLattice 5 := ⟨1, by decide, by decide⟩
  let r₀ : FiniteLattice 5 := ⟨0, by decide, by decide⟩
  refine ⟨p, fun heq ↦ ?_⟩
  rw [discWeylV_discMomentumVec] at heq
  have h0 := congrArg (fun v : DiscTestSpace 5 ↦ v r₀) heq
  change (Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((2 : ℤ) : ℂ) *
      (p.val : ℂ) / ((5 : ℕ) : ℂ)) • discMomentumVec 5 2 p) r₀ =
    (Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (p.val : ℂ) / (5 : ℂ)) •
      discMomentumVec 5 2 p) r₀ at h0
  rw [discTestSpace_smul_apply, discTestSpace_smul_apply, discMomentumVec_apply,
    show r₀.val = 0 from rfl, show p.val = 1 from rfl] at h0
  have hpre : (Real.sqrt (5 : ℕ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne')
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one] at h0
  have hexp := mul_right_cancel₀ hpre h0
  rw [show -2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) /
      ((5 : ℕ) : ℂ) = ((-(8 * Real.pi / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) / (5 : ℂ) =
      ((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hexp
  have hre := congrArg Complex.re hexp
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_neg] at hre
  have hcos_eq : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  rw [hcos_eq] at hre
  have hmono : Real.cos (4 * Real.pi / 5) < Real.cos (2 * Real.pi / 5) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  linarith

/-- Coprime action of `discWeylU n` on `discMomentumVec n m p`, shifting `p` by `m⁻¹ mod n`. -/
theorem discWeylU_discMomentumVec_coprime {n : ℕ} [NeZero n] {m : ℤ}
    (hcop : Nat.Coprime m.natAbs n) (p : FiniteLattice n) :
    discWeylU n (discMomentumVec n m p) =
      discMomentumVec n m
        ((finiteLatticeEquivZMod n).symm ((p.val : ZMod n) + (m : ZMod n)⁻¹)) := by
  ext r; simp only [discWeylU_apply, discMomentumVec_apply]
  set p' := (finiteLatticeEquivZMod n).symm ((p.val : ZMod n) + (m : ZMod n)⁻¹)
  rw [mul_left_comm _ (Real.sqrt n : ℂ)⁻¹, ← Complex.exp_add]; congr 1
  have hp' : (p'.val : ZMod n) = (p.val : ZMod n) + (m : ZMod n)⁻¹ :=
    (finiteLatticeEquivZMod n).apply_symm_apply _
  have hm_unit : (m : ZMod n) * (m : ZMod n)⁻¹ = 1 := by
    refine ZMod.mul_inv_of_unit (m : ZMod n) ?_
    have hbase : IsUnit ((m.natAbs : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime m.natAbs n).2 hcop
    rcases Int.natAbs_eq m with hmpos | hmneg
    · have hcast : (m : ZMod n) = ((m.natAbs : ℕ) : ZMod n) := by
        conv_lhs => rw [hmpos]
        exact Int.cast_natCast m.natAbs
      rwa [hcast]
    · have hcast : (m : ZMod n) = -((m.natAbs : ℕ) : ZMod n) := by
        have hneg : m = -(m.natAbs : ℤ) := by omega
        conv_lhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hcast]
      exact hbase.neg
  have hz : ((r.val * (m * p.val + 1) : ℤ) : ZMod n) = ((m * r.val * p'.val : ℤ) : ZMod n) := by
    calc
      ((r.val * (m * p.val + 1) : ℤ) : ZMod n)
          = (r.val : ZMod n) * ((m : ZMod n) * (p.val : ZMod n) + 1) := by push_cast; rfl
      _ = (m : ZMod n) * (r.val : ZMod n) * (p.val : ZMod n) +
            (r.val : ZMod n) * ((m : ZMod n) * (m : ZMod n)⁻¹) := by rw [hm_unit]; ring
      _ = ((m * r.val * p'.val : ℤ) : ZMod n) := by push_cast; rw [hp']; ring
  exact (by congr 1; push_cast; ring : _ =
    Complex.exp (2 * Real.pi * Complex.I * ((r.val * (m * p.val + 1) : ℤ) : ℂ) / (n : ℂ))).trans
    ((exp_two_pi_I_div_eq_of_zmod_eq hz).trans (by congr 1; push_cast; ring))

/-- Action of `discWeylU n` on `discMomentumVec n 1 p`, shifting `p` by `+1` modulo `n`. -/
theorem discWeylU_discMomentumVec (n : ℕ) [NeZero n] (p : FiniteLattice n) :
    discWeylU n (discMomentumVec n 1 p) =
      discMomentumVec n 1 ((finiteLatticeEquivZMod n).symm ((p.val : ZMod n) + 1)) := by
  simpa using discWeylU_discMomentumVec_coprime (n := n) (m := 1) (Nat.coprime_one_left n) p

/-- Counterexample at `n = 4` showing `discWeylU` does not shift `discMomentumVec 4 1 p` to
`p - 1` modulo `4`. -/
theorem discWeylU_discMomentumVec_ne_sub_one :
    ∃ p : FiniteLattice 4,
      discWeylU 4 (discMomentumVec 4 1 p) ≠
        discMomentumVec 4 1 ((finiteLatticeEquivZMod 4).symm ((p.val : ZMod 4) - 1)) := by
  let p : FiniteLattice 4 := ⟨0, by decide, by decide⟩; refine ⟨p, fun heq ↦ ?_⟩
  let r : FiniteLattice 4 := ⟨1, by decide, by decide⟩
  have hr := congrArg (fun v : DiscTestSpace 4 ↦ v r) heq
  rw [discWeylU_discMomentumVec, discMomentumVec_apply, discMomentumVec_apply,
    (by decide : ((finiteLatticeEquivZMod 4).symm ((p.val : ZMod 4) + 1)).val = 1),
    (by decide : ((finiteLatticeEquivZMod 4).symm ((p.val : ZMod 4) - 1)).val = -1),
    (rfl : r.val = 1)] at hr
  have hexp := mul_left_cancel₀
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity) : (Real.sqrt (4 : ℕ) : ℂ) ≠ 0)) hr
  rw [show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) /
      ((4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) * ((-1 : ℤ) : ℂ) /
      ((4 : ℕ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hexp
  have him := congrArg Complex.im hexp
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at him
  norm_num [Real.sin_neg, Real.sin_pi_div_two] at him

/-- Counterexample with `\label{FourierF}` scaling `m = h_n = 2` on `n = 5` showing `discWeylU`
shifts `p = 0` by `2⁻¹ = -2 (mod 5)`, neither `p - 1` nor `p + 1`. -/
theorem exists_discWeylU_discMomentumVec_ne_shift_one :
    ∃ p : FiniteLattice 5,
      discWeylU 5 (discMomentumVec 5 2 p) ≠
        discMomentumVec 5 2 ((finiteLatticeEquivZMod 5).symm ((p.val : ZMod 5) - 1)) ∧
      discWeylU 5 (discMomentumVec 5 2 p) ≠
        discMomentumVec 5 2 ((finiteLatticeEquivZMod 5).symm ((p.val : ZMod 5) + 1)) := by
  let p : FiniteLattice 5 := ⟨0, by decide, by decide⟩
  let r : FiniteLattice 5 := ⟨1, by decide, by decide⟩
  have hinv2 : ((2 : ℤ) : ZMod 5)⁻¹ = (-2 : ZMod 5) := by
    have hm : ((2 : ℤ) : ZMod 5) * ((2 : ℤ) : ZMod 5)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (by decide)
    have hmul : (-2 : ZMod 5) * ((2 : ℤ) : ZMod 5) = 1 := by decide
    calc
      ((2 : ℤ) : ZMod 5)⁻¹ = 1 * ((2 : ℤ) : ZMod 5)⁻¹ := (one_mul _).symm
      _ = (-2 : ZMod 5) * ((2 : ℤ) : ZMod 5) * ((2 : ℤ) : ZMod 5)⁻¹ := by rw [hmul]
      _ = (-2 : ZMod 5) := by rw [mul_assoc, hm, mul_one]
  have hp_inv : ((finiteLatticeEquivZMod 5).symm
      ((p.val : ZMod 5) + ((2 : ℤ) : ZMod 5)⁻¹)).val = -2 := by
    rw [hinv2]; decide
  refine ⟨p, ?_, ?_⟩
  · intro heq
    have hr := congrArg (fun v : DiscTestSpace 5 ↦ v r) heq
    rw [discWeylU_discMomentumVec_coprime (by decide), discMomentumVec_apply,
      discMomentumVec_apply, hp_inv,
      (by decide : ((finiteLatticeEquivZMod 5).symm ((p.val : ZMod 5) - 1)).val = -1),
      (rfl : r.val = 1)] at hr
    have hexp := mul_left_cancel₀ (inv_ne_zero
      (Complex.ofReal_ne_zero.2 (by positivity) : (Real.sqrt (5 : ℕ) : ℂ) ≠ 0)) hr
    rw [show 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) * ((-2 : ℤ) : ℂ) /
        ((5 : ℕ) : ℂ) = ((-(8 * Real.pi / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) * ((-1 : ℤ) : ℂ) /
        ((5 : ℕ) : ℂ) = ((-(4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hexp
    have hre := congrArg Complex.re hexp
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_neg] at hre
    have hcos_eq : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    rw [hcos_eq] at hre
    have hmono : Real.cos (4 * Real.pi / 5) < Real.cos (2 * Real.pi / 5) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    linarith
  · intro heq
    have hr := congrArg (fun v : DiscTestSpace 5 ↦ v r) heq
    rw [discWeylU_discMomentumVec_coprime (by decide), discMomentumVec_apply,
      discMomentumVec_apply, hp_inv,
      (by decide : ((finiteLatticeEquivZMod 5).symm ((p.val : ZMod 5) + 1)).val = 1),
      (rfl : r.val = 1)] at hr
    have hexp := mul_left_cancel₀ (inv_ne_zero
      (Complex.ofReal_ne_zero.2 (by positivity) : (Real.sqrt (5 : ℕ) : ℂ) ≠ 0)) hr
    rw [show 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) * ((-2 : ℤ) : ℂ) /
        ((5 : ℕ) : ℂ) = ((-(8 * Real.pi / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) /
        ((5 : ℕ) : ℂ) = ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring] at hexp
    have hre := congrArg Complex.re hexp
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hre
    have hcos_eq : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    rw [hcos_eq] at hre
    have hmono : Real.cos (4 * Real.pi / 5) < Real.cos (2 * Real.pi / 5) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    linarith

end Papers.arxiv_2511_01900
