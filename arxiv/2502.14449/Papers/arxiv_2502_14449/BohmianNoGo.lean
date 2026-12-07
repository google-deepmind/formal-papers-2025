module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Helling, "Bohmian Mechanics fails
   to compute multi-time correlations", arXiv:2502.14449 (v2), https://arxiv.org/abs/2502.14449v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2502_14449.BohmianGHZ

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Box GHZ Bohmian Flow Equivariance, Multi-Time Mermin No-Go, and Erratum #4

Section 3 (`GHZbohm.tex`, L452–515, `arXiv:2502.14449v2`) constructive Bohmian trajectory flow on
`openBoxCube` for non-nodal equal-time intervals `[a, b] ⊂ (0, π / 9)`, equal-time equivariance
from Schrödinger current conservation (`bohm_equivariance_boxGHZWavefunTime_equal_time`), the
multi-time Mermin trajectory no-go theorem (`no_classical_trajectory_model_boxGHZ`), and the sharp
classical lower bound `3c - 2 < 0` (`erratum_4_three_xyy_correlations_do_not_force_pos_xxx`), proved
under standard Lean axioms.

## Main declarations

* `boxGHZDenom`, `boxGHZGuideField`, `boxGHZFlow`, `bohmVelocity_boxGHZWavefunTime_eq`,
  `boxGHZFlow_mem_openBoxCube`, `isCharFlowOn_boxGHZFlow`, `boxGHZFlow_cocycle`,
  `bohm_equivariance_boxGHZWavefunTime_equal_time`,
  `bohm_equivariance_boxGHZWavefunTime_sign_equal_time`,
  `bohm_equivariance_boxGHZWavefunTime_witness`: constructive `C¹` Bohmian guiding flow on
  `openBoxCube` for `0 < a ≤ b < π / 9` and equal-time equivariance reproducing Fig. 4.
* `mermin_pointwise_abs_le_two`, `mermin_pointwise_le_two`, `mermin_integral_le_two`,
  `four_mul_boxGHZ_coeff_gt_two`, `no_classical_trajectory_model_boxGHZ`,
  `no_classical_trajectory_model_boxGHZ_half`: Mermin inequality and multi-time trajectory no-go.
* `erratum_4_sharp_classical_lower_bound`, `erratum_4_three_xyy_correlations_do_not_force_pos_xxx`:
  sharp lower bound `3c - 2 ≤ 𝔼[XXX]` and 32-point classical counterexample (`L458–463`).

## Source correspondence

* `GHZbohm.tex` (`arXiv:2502.14449v2`, Section 3, L452–515, Fig. 4–5): equal-time Bohmian
  equivariance on non-nodal box intervals, multi-time Mermin inequality, and `L458–463`.

## Formalization notes

* Erratum #4 (`L458–463`): `𝔼[XYY] = 𝔼[YXY] = 𝔼[YYX] = c = (8/(3π))³` forces `𝔼[XXX] ≥ 3c - 2 ≈
  -0.165`, not `𝔼[XXX] > 0`, as witnessed explicitly by
  `erratum_4_three_xyy_correlations_do_not_force_pos_xxx`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_14449

open MeasureTheory Set PaperLib.Analysis.PDE TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### 1. Constructive Bohmian guiding flow and equal-time equivariance on `openBoxCube` -/

/-- Positive squared norm factor `|1 - 8 exp(-9 i t) sin x₀ sin x₁ sin x₂|²` in the box GHZ
wavefunction and guiding velocity for `m = 1/2`. -/
def boxGHZDenom (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - 16 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
    64 * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2

/-- Definitional expansion of `boxGHZDenom`. -/
theorem boxGHZDenom_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZDenom t x =
      1 - 16 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
        64 * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 := by rfl

/-- Pointwise evaluation of `boxGHZDenom`. -/
@[simp] theorem boxGHZDenom_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZDenom t x =
      1 - 16 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
        64 * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 := by rfl

/-- Sum-of-squares identity `boxGHZDenom t x = (8 S(x) - cos(9t))² + sin(9t)²`. -/
theorem boxGHZDenom_eq_sum_sq (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZDenom t x =
      (8 * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) - Real.cos (9 * t)) ^ 2 +
        Real.sin (9 * t) ^ 2 := by
  rw [boxGHZDenom_def]
  calc 1 - 16 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
        64 * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2
      = (8 * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) - Real.cos (9 * t)) ^ 2 +
          (1 - Real.cos (9 * t) ^ 2) := by ring
    _ = _ := by rw [← Real.sin_sq_add_cos_sq (9 * t)]; ring

/-- For `t ∈ (0, π / 9)`, `boxGHZDenom t x` is strictly positive everywhere on `ℝ³`. -/
theorem boxGHZDenom_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 9))
    (x : EuclideanSpace ℝ (Fin 3)) : 0 < boxGHZDenom t x := by
  rw [boxGHZDenom_eq_sum_sq]
  have hsin : 0 < Real.sin (9 * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsin)

private def boxGHZOtherSin (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match i with
  | 0 => Real.sin (x 1) * Real.sin (x 2)
  | 1 => Real.sin (x 0) * Real.sin (x 2)
  | 2 => Real.sin (x 0) * Real.sin (x 1)

/-- Smooth global extension of the Bohmian guiding velocity of `boxGHZWavefunTime` (`m = 1/2`):
`v_i(t, x) = 16 sin(9t) cos(x_i) (∏_{j≠i} sin x_j) / boxGHZDenom t x`. -/
def boxGHZGuideField (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦
    16 * Real.sin (9 * t) * Real.cos (x i) *
      (match i with
        | 0 => Real.sin (x 1) * Real.sin (x 2)
        | 1 => Real.sin (x 0) * Real.sin (x 2)
        | 2 => Real.sin (x 0) * Real.sin (x 1)) / boxGHZDenom t x

/-- Definitional expansion of `boxGHZGuideField`. -/
theorem boxGHZGuideField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZGuideField t x = (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦
      16 * Real.sin (9 * t) * Real.cos (x i) *
        (match i with
          | 0 => Real.sin (x 1) * Real.sin (x 2)
          | 1 => Real.sin (x 0) * Real.sin (x 2)
          | 2 => Real.sin (x 0) * Real.sin (x 1)) / boxGHZDenom t x := by rfl

/-- Coordinate evaluation of `boxGHZGuideField`. -/
@[simp] theorem boxGHZGuideField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    boxGHZGuideField t x i =
      16 * Real.sin (9 * t) * Real.cos (x i) *
        (match i with
          | 0 => Real.sin (x 1) * Real.sin (x 2)
          | 1 => Real.sin (x 0) * Real.sin (x 2)
          | 2 => Real.sin (x 0) * Real.sin (x 1)) / boxGHZDenom t x := by rfl

/-- Constructive Bohmian characteristic flow `ODE.nonautFlow boxGHZGuideField a b` on `[a, b]`. -/
def boxGHZFlow (a b t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ODE.nonautFlow boxGHZGuideField a b t x τ

/-- Definitional expansion of `boxGHZFlow`. -/
theorem boxGHZFlow_def (a b t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    boxGHZFlow a b t x τ = ODE.nonautFlow boxGHZGuideField a b t x τ := by rfl

/-- Initial condition `boxGHZFlow a b t x t = x` for `t ∈ [a, b]`. -/
@[simp] theorem boxGHZFlow_init (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (x : EuclideanSpace ℝ (Fin 3)) : boxGHZFlow a b t x t = x :=
  ODE.nonautFlow_init boxGHZGuideField ht x

private def boxGHZZ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  1 - 8 * Complex.exp (-Complex.I * ((9 * t : ℝ) : ℂ)) *
    ((Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2) : ℝ) : ℂ)

private lemma boxGHZZ_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZZ t x =
      ((1 - 8 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) : ℝ) : ℂ) +
        Complex.I *
          ((8 * Real.sin (9 * t) *
            (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) : ℝ) : ℂ) := by
  rw [boxGHZZ]
  have hexp : Complex.exp (-Complex.I * ((9 * t : ℝ) : ℂ)) =
      (Real.cos (9 * t) : ℂ) - Complex.I * (Real.sin (9 * t) : ℂ) := by
    rw [show -Complex.I * ((9 * t : ℝ) : ℂ) = ((-(9 * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp]; push_cast; ring

private lemma norm_sq_boxGHZZ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖boxGHZZ t x‖ ^ 2 = boxGHZDenom t x := by
  have hz := boxGHZZ_eq t x
  let a : ℝ := 1 - 8 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2))
  let b : ℝ := 8 * Real.sin (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2))
  have hsq : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, show (a : ℂ) + Complex.I * (b : ℂ) = ⟨a, b⟩ by
      apply Complex.ext <;> simp, Complex.normSq_mk]; ring
  rw [hz, show ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 from hsq, boxGHZDenom_def]
  have hsc := Real.sin_sq_add_cos_sq (9 * t)
  calc a ^ 2 + b ^ 2
      = 1 - 16 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) +
          64 * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 *
            (Real.sin (9 * t) ^ 2 + Real.cos (9 * t) ^ 2) := by
          dsimp only [a, b]; ring
    _ = _ := by rw [hsc]; ring

private lemma boxGHZWavefunTime_factor (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZWavefunTime t x =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) ^ 3 *
          Complex.exp (-Complex.I * ((3 * t : ℝ) : ℂ))) *
        ((Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2) : ℝ) : ℂ) * boxGHZZ t x := by
  rw [boxGHZWavefunTime_apply, boxGHZWavefunTimeWith_apply, dirichletEnergy_half_one,
    dirichletEnergy_half_two, groundWavefun_apply, groundWavefun_apply, groundWavefun_apply,
    excitedWavefun_apply, excitedWavefun_apply, excitedWavefun_apply, Real.sin_two_mul,
    Real.sin_two_mul, Real.sin_two_mul, boxGHZZ]
  have hexp : Complex.exp (-Complex.I * ((3 * 4 * t : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((3 * t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((9 * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; push_cast; ring

/-- On `(0, π / 9) × openBoxCube`, the 3D box GHZ wavefunction `boxGHZWavefunTime` is everywhere
nonvanishing. -/
theorem boxGHZWavefunTime_ne_zero_of_mem {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 9))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openBoxCube) : boxGHZWavefunTime t x ≠ 0 := by
  rw [boxGHZWavefunTime_factor]
  have hh : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
  have hs : ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne'
  have hc : ∀ i : Fin 3, 0 < Real.cos (x i) := fun i ↦ by
    have hi := (mem_openBoxCube_iff.mp hx i)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hcos_ne : ((Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hc 0).ne' (hc 1).ne') (hc 2).ne')
  have hz_ne : boxGHZZ t x ≠ 0 := by
    intro h0
    have hn : ‖boxGHZZ t x‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    rw [norm_sq_boxGHZZ] at hn
    exact (boxGHZDenom_pos ht x).ne' hn
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hh (pow_ne_zero 3 hs))
    (Complex.exp_ne_zero _)) hcos_ne) hz_ne

/-- On `(0, π / 9) × openBoxCube`, `bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime` coincides
exactly with `boxGHZGuideField`. -/
theorem bohmVelocity_boxGHZWavefunTime_eq {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 9))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openBoxCube) :
    bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime t x = boxGHZGuideField t x := by
  ext i
  rw [bohmVelocity_apply, boxGHZGuideField_apply]
  have h12 : (1 : ℝ) / ((fun _ : Fin 3 ↦ (1 / 2 : ℝ)) i) = 2 := by norm_num
  rw [h12]
  let c₀ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) ^ 3 *
    Complex.exp (-Complex.I * ((3 * t : ℝ) : ℂ))
  let g₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ Real.cos (y 0) * Real.cos (y 1) * Real.cos (y 2)
  let g₂ : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ boxGHZZ t y
  have hg₁_diff : DifferentiableAt ℝ g₁ x := by
    have hp : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y j))
        x := fun j ↦
      Real.differentiableAt_cos.comp x (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    exact ((hp 0).mul (hp 1)).mul (hp 2)
  have hsin_fd : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (y j))
      ((Real.cos (x j)) • (EuclideanSpace.proj (𝕜 := ℝ) j)) x := fun j ↦ by
    have hpr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x j)).comp_hasFDerivAt x hpr
  let dS : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    Real.sin (x 2) • (Real.sin (x 1) • ((Real.cos (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
        Real.sin (x 0) • ((Real.cos (x 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 1))) +
      (Real.sin (x 0) * Real.sin (x 1)) • ((Real.cos (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) 2))
  have hS_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.sin (y 0) * Real.sin (y 1) * Real.sin (y 2)) dS x := by
    convert (((hsin_fd 0).mul (hsin_fd 1)).mul (hsin_fd 2)) using 1
    ext v; simp [dS, smul_eq_mul]; ring
  let α : ℂ := -(8 * Complex.exp (-Complex.I * ((9 * t : ℝ) : ℂ)))
  have hg₂_fd : HasFDerivAt g₂ (α • Complex.ofRealCLM.comp dS) x := by
    have hfun : g₂ = fun y ↦
        1 + α * ((Real.sin (y 0) * Real.sin (y 1) * Real.sin (y 2) : ℝ) : ℂ) :=
      funext fun y ↦ by dsimp only [g₂, boxGHZZ, α]; ring
    rw [hfun]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp x hS_fd).const_mul α).const_add 1
  have hf_eq : boxGHZWavefunTime t = fun y ↦ c₀ * (g₁ y : ℂ) * g₂ y :=
    funext fun y ↦ boxGHZWavefunTime_factor t y
  have hf_fd : HasFDerivAt (boxGHZWavefunTime t)
      (c₀ • ((g₂ x • Complex.ofRealCLM.comp (fderiv ℝ g₁ x)) +
        ((g₁ x : ℂ) • (α • Complex.ofRealCLM.comp dS)))) x := by
    rw [hf_eq]
    have hmul : HasFDerivAt (fun y ↦ (g₁ y : ℂ) * g₂ y)
        (g₂ x • Complex.ofRealCLM.comp (fderiv ℝ g₁ x) +
          (g₁ x : ℂ) • (α • Complex.ofRealCLM.comp dS)) x := by
      rw [add_comm]
      exact (Complex.ofRealCLM.hasFDerivAt.comp x hg₁_diff.hasFDerivAt).mul hg₂_fd
    simpa only [mul_assoc] using hmul.const_mul c₀
  have hpd : partialDeriv i (boxGHZWavefunTime t) x =
      c₀ * ((((fderiv ℝ g₁ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * g₂ x) +
        ((g₁ x : ℂ) * (α * ((Real.cos (x i) * boxGHZOtherSin i x : ℝ) : ℂ)))) := by
    rw [partialDeriv_apply, hf_fd.fderiv]
    have hs_eval : dS (EuclideanSpace.single i 1) =
        Real.cos (x i) * boxGHZOtherSin i x := by
      dsimp only [dS]
      fin_cases i <;>
        simp [boxGHZOtherSin, smul_eq_mul] <;> ring
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, hs_eval]
    ring
  have hc₀_ne : c₀ ≠ 0 := by
    have hh : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
    have hs : ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne'
    exact mul_ne_zero (mul_ne_zero hh (pow_ne_zero 3 hs)) (Complex.exp_ne_zero _)
  have hc_pos : ∀ j : Fin 3, 0 < Real.cos (x j) := fun j ↦ by
    have hj := mem_openBoxCube_iff.mp hx j
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hg₁_ne : (g₁ x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hc_pos 0).ne' (hc_pos 1).ne')
      (hc_pos 2).ne')
  have hg₂_ne : g₂ x ≠ 0 := by
    intro h0
    have hn : ‖boxGHZZ t x‖ ^ 2 = 0 := by
      change ‖g₂ x‖ ^ 2 = 0; rw [h0, norm_zero, sq, mul_zero]
    rw [norm_sq_boxGHZZ] at hn
    exact (boxGHZDenom_pos ht x).ne' hn
  have hdiv : partialDeriv i (boxGHZWavefunTime t) x / boxGHZWavefunTime t x =
      (((fderiv ℝ g₁ x (EuclideanSpace.single i 1) / g₁ x : ℝ) : ℂ)) +
        (α * ((Real.cos (x i) * boxGHZOtherSin i x : ℝ) : ℂ)) / g₂ x := by
    rw [hpd, boxGHZWavefunTime_factor t x,
      Complex.ofReal_div (fderiv ℝ g₁ x (EuclideanSpace.single i 1)) (g₁ x)]
    change (c₀ * (((fderiv ℝ g₁ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * g₂ x +
          (g₁ x : ℂ) * (α * ((Real.cos (x i) * boxGHZOtherSin i x : ℝ) : ℂ)))) /
        (c₀ * (g₁ x : ℂ) * g₂ x) = _
    field_simp [hc₀_ne, hg₁_ne, hg₂_ne]
  have him_div : (partialDeriv i (boxGHZWavefunTime t) x / boxGHZWavefunTime t x).im =
      (α * ((Real.cos (x i) * boxGHZOtherSin i x : ℝ) : ℂ) * starRingEnd ℂ (g₂ x)).im /
        boxGHZDenom t x := by
    rw [hdiv, Complex.add_im, Complex.ofReal_im, zero_add]
    have hmul_conj : (α * ((Real.cos (x i) * boxGHZOtherSin i x : ℝ) : ℂ)) / g₂ x =
        (α * ((Real.cos (x i) * boxGHZOtherSin i x : ℝ) : ℂ) * starRingEnd ℂ (g₂ x)) /
          ((boxGHZDenom t x : ℝ) : ℂ) := by
      have hden : g₂ x * starRingEnd ℂ (g₂ x) = ((boxGHZDenom t x : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_sq_boxGHZZ t x]
      have hst : starRingEnd ℂ (g₂ x) ≠ 0 := by
        simpa only [← Complex.star_def] using star_ne_zero.mpr hg₂_ne
      rw [← hden, ← mul_div_mul_right _ _ hst]
    rw [hmul_conj, Complex.div_ofReal_im]
  have hnum : (α * ((Real.cos (x i) * boxGHZOtherSin i x : ℝ) : ℂ) * starRingEnd ℂ (g₂ x)).im =
      8 * Real.sin (9 * t) * Real.cos (x i) * boxGHZOtherSin i x := by
    have hg₂_conj : starRingEnd ℂ (g₂ x) =
        ((1 - 8 * Real.cos (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) : ℝ) : ℂ) -
          Complex.I *
            ((8 * Real.sin (9 * t) * (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) : ℝ) : ℂ)
        := by
      change starRingEnd ℂ (boxGHZZ t x) = _
      rw [boxGHZZ_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hα_eq : α = (-8 * Real.cos (9 * t) : ℝ) + Complex.I * (8 * Real.sin (9 * t) : ℝ) := by
      dsimp only [α]
      rw [show -Complex.I * ((9 * t : ℝ) : ℂ) = ((-(9 * t) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hα_eq, hg₂_conj]
    simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.add_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
    ring
  rw [him_div, hnum]
  fin_cases i <;> dsimp only [boxGHZOtherSin] <;> ring

private lemma contDiffOn_boxGHZGuideField :
    ContDiffOn ℝ 2 (Function.uncurry boxGHZGuideField) (Set.Ioo 0 (Real.pi / 9) ×ˢ Set.univ) := by
  let W : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := Set.Ioo 0 (Real.pi / 9) ×ˢ Set.univ
  have h1 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.1) := contDiff_fst
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  have hs : ∀ j : Fin 3,
      ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.sin (p.2 j)) :=
    fun j ↦ Real.contDiff_sin.comp (hc j)
  have hcos : ∀ j : Fin 3,
      ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.cos (p.2 j)) :=
    fun j ↦ Real.contDiff_cos.comp (hc j)
  have hsin9 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.sin (9 * p.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul h1)
  have hcos9 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.cos (9 * p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul h1)
  have hS : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2)) :=
    ((hs 0).mul (hs 1)).mul (hs 2)
  have hden : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZDenom p.1 p.2) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZDenom p.1 p.2) =
        fun p ↦ 1 - 16 * Real.cos (9 * p.1) *
          (Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2)) +
          64 * (Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2)) ^ 2 := by
      ext p; exact boxGHZDenom_apply p.1 p.2
    rw [hfun]
    exact (contDiff_const.sub ((contDiff_const.mul hcos9).mul hS)).add
      (contDiff_const.mul (hS.pow 2))
  have hcomp : ∀ i : Fin 3, ContDiffOn ℝ 2
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZGuideField p.1 p.2 i) W := fun i ↦ by
    have hother : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZOtherSin i p.2) := by
      fin_cases i
      · exact (hs 1).mul (hs 2)
      · exact (hs 0).mul (hs 2)
      · exact (hs 0).mul (hs 1)
    have hnum : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        16 * Real.sin (9 * p.1) * Real.cos (p.2 i) * boxGHZOtherSin i p.2) :=
      (((contDiff_const.mul hsin9).mul (hcos i)).mul hother)
    have hdiv : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        (16 * Real.sin (9 * p.1) * Real.cos (p.2 i) * boxGHZOtherSin i p.2) /
          boxGHZDenom p.1 p.2) W :=
      hnum.contDiffOn.div hden.contDiffOn fun p hp ↦ (boxGHZDenom_pos hp.1 p.2).ne'
    have heq_f : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZGuideField p.1 p.2 i) =
        fun p ↦ (16 * Real.sin (9 * p.1) * Real.cos (p.2 i) * boxGHZOtherSin i p.2) /
          boxGHZDenom p.1 p.2 := by
      ext p; fin_cases i <;> rfl
    rw [heq_f]; exact hdiv
  have hpi : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      fun i : Fin 3 ↦ boxGHZGuideField p.1 p.2 i) W := contDiffOn_pi.mpr hcomp
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi

private lemma boxGHZGuideField_continuous_fderiv :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (boxGHZGuideField p.1) p.2)
      (Set.Ioo 0 (Real.pi / 9) ×ˢ Set.univ) := by
  let W : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := Set.Ioo 0 (Real.pi / 9) ×ˢ Set.univ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hf_cont : ContinuousOn (fderiv ℝ (Function.uncurry boxGHZGuideField)) W :=
    fun p hp ↦ ((contDiffOn_boxGHZGuideField.contDiffAt (hW.mem_nhds hp)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have heq : EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (boxGHZGuideField p.1) p.2)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        (fderiv ℝ (Function.uncurry boxGHZGuideField) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) W := by
    intro p hp
    have hd : DifferentiableAt ℝ (Function.uncurry boxGHZGuideField) p :=
      (contDiffOn_boxGHZGuideField.contDiffAt (hW.mem_nhds hp)).differentiableAt (by norm_num)
    have hslice : HasFDerivAt (boxGHZGuideField p.1)
        ((fderiv ℝ (Function.uncurry boxGHZGuideField) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) p.2 := by
      have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (p.1, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) p.2 := by
        convert ((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
          (x := p.2)).const_add (p.1, (0 : EuclideanSpace ℝ (Fin 3))) using 1
        ext y <;> simp [Prod.add_def]
      exact hd.hasFDerivAt.comp p.2 hinr
    exact hslice.fderiv
  exact (hf_cont.clm_comp continuousOn_const).congr heq

private lemma boxGHZGuideField_period {τ : ℝ} (x : EuclideanSpace ℝ (Fin 3)) (n : Fin 3 → ℤ) :
    let shift : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ (n i : ℝ) * (2 * Real.pi)
    boxGHZGuideField τ (x + shift) = boxGHZGuideField τ x := by
  intro shift
  have hs : ∀ i : Fin 3, Real.sin ((x + shift) i) = Real.sin (x i) := fun i ↦ by
    change Real.sin (x i + (n i : ℝ) * (2 * Real.pi)) = Real.sin (x i)
    exact Real.sin_add_int_mul_two_pi (x i) (n i)
  have hc : ∀ i : Fin 3, Real.cos ((x + shift) i) = Real.cos (x i) := fun i ↦ by
    change Real.cos (x i + (n i : ℝ) * (2 * Real.pi)) = Real.cos (x i)
    exact Real.cos_add_int_mul_two_pi (x i) (n i)
  ext i
  rw [boxGHZGuideField_apply, boxGHZGuideField_apply, hc i, boxGHZDenom_def, boxGHZDenom_def,
    hs 0, hs 1, hs 2]

private lemma boxGHZGuideField_lipschitzOn {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hb : b < Real.pi / 9) :
    ∃ K : ℝ, ∀ τ ∈ Set.Icc a b, ∀ x y : EuclideanSpace ℝ (Fin 3),
      ‖boxGHZGuideField τ x - boxGHZGuideField τ y‖ ≤ K * ‖x - y‖ := by
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 (Real.pi / 9) :=
    fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩
  let Q : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 (2 * Real.pi)
  let C_box : Set (EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm '' Q
  have hC_comp : IsCompact C_box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous
  have hnorm_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ‖fderiv ℝ (boxGHZGuideField p.1) p.2‖)
      (Set.Icc a b ×ˢ C_box) :=
    (boxGHZGuideField_continuous_fderiv.mono (prod_mono hsub (subset_univ _))).norm
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod hC_comp).bddAbove_image hnorm_cont
  have hK_bound : ∀ τ ∈ Set.Icc a b, ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖fderiv ℝ (boxGHZGuideField τ) x‖ ≤ K := fun τ hτ x ↦ by
    let n : Fin 3 → ℤ := fun i ↦ ⌊x i / (2 * Real.pi)⌋
    let shift : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ (n i : ℝ) * (2 * Real.pi)
    let y : EuclideanSpace ℝ (Fin 3) := x - shift
    have hy_mem : y ∈ C_box := by
      refine ⟨fun i ↦ y i, fun i _ ↦ ?_, by ext i; rfl⟩
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hlo : (n i : ℝ) ≤ x i / (2 * Real.pi) := Int.floor_le _
      have hhi : x i / (2 * Real.pi) < (n i : ℝ) + 1 := Int.lt_floor_add_one _
      change x i - (n i : ℝ) * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi)
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hlo h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
      · have := mul_lt_mul_of_pos_right hhi h2pi
        rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
    have hfd_eq : fderiv ℝ (boxGHZGuideField τ) x = fderiv ℝ (boxGHZGuideField τ) y := by
      have hper : (fun z ↦ boxGHZGuideField τ (z + shift)) = boxGHZGuideField τ :=
        funext fun z ↦ boxGHZGuideField_period z n
      have hcomp := congrArg (fun f ↦ fderiv ℝ f y) hper
      rw [fderiv_comp_add_right, sub_add_cancel] at hcomp
      exact hcomp
    rw [hfd_eq]
    exact hK ⟨(τ, y), ⟨hτ, hy_mem⟩, rfl⟩
  have hsmooth : ∀ τ ∈ Set.Icc a b, Differentiable ℝ (boxGHZGuideField τ) := fun τ hτ x ↦ by
    have hW : IsOpen (Set.Ioo 0 (Real.pi / 9) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
      isOpen_Ioo.prod isOpen_univ
    have hd : DifferentiableAt ℝ (Function.uncurry boxGHZGuideField) (τ, x) :=
      (contDiffOn_boxGHZGuideField.contDiffAt (hW.mem_nhds ⟨hsub hτ, mem_univ x⟩)).differentiableAt
        (by norm_num)
    exact hd.comp x ((differentiableAt_const τ).prodMk differentiableAt_id)
  refine ⟨K, fun τ hτ x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hsmooth τ hτ z) (fun z _ ↦ hK_bound τ hτ z) (mem_univ y) (mem_univ x)⟩

private lemma continuous_boxGHZDenom :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZDenom p.1 p.2) := by
  have hp1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.1 := continuous_fst
  have hpc : ∀ j : Fin 3, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  have hS_c : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2) :=
    ((Real.continuous_sin.comp (hpc 0)).mul (Real.continuous_sin.comp (hpc 1))).mul
      (Real.continuous_sin.comp (hpc 2))
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZDenom p.1 p.2) =
      fun p ↦ 1 - 16 * Real.cos (9 * p.1) *
        (Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2)) +
        64 * (Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2)) ^ 2 := by
    ext p; exact boxGHZDenom_apply p.1 p.2
  rw [hfun]
  exact (continuous_const.sub ((continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul hp1))).mul hS_c)).add
    (continuous_const.mul (hS_c.pow 2))

private lemma continuousOn_boxGHZ_integrand_prod (i : Fin 3) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        -Real.sin (p.2 i) *
          (16 * Real.sin (9 * p.1) * boxGHZOtherSin i p.2 / boxGHZDenom p.1 p.2))
      (Set.Ioo 0 (Real.pi / 9) ×ˢ Set.univ) := by
  have hpc : ∀ j : Fin 3, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  have hoth : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ boxGHZOtherSin i p.2 := by
    fin_cases i
    · exact (Real.continuous_sin.comp (hpc 1)).mul (Real.continuous_sin.comp (hpc 2))
    · exact (Real.continuous_sin.comp (hpc 0)).mul (Real.continuous_sin.comp (hpc 2))
    · exact (Real.continuous_sin.comp (hpc 0)).mul (Real.continuous_sin.comp (hpc 1))
  have hnum : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      -Real.sin (p.2 i) * (16 * Real.sin (9 * p.1) * boxGHZOtherSin i p.2) :=
    (Real.continuous_sin.comp (hpc i)).neg.mul
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_fst))).mul hoth)
  have hdiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      (-Real.sin (p.2 i) * (16 * Real.sin (9 * p.1) * boxGHZOtherSin i p.2)) /
        boxGHZDenom p.1 p.2) (Set.Ioo 0 (Real.pi / 9) ×ˢ Set.univ) :=
    hnum.continuousOn.div continuous_boxGHZDenom.continuousOn
      fun p hp ↦ (boxGHZDenom_pos hp.1 p.2).ne'
  refine hdiv.congr fun p _ ↦ ?_
  ring

private lemma continuousOn_boxGHZ_integrand {I : Set ℝ} (hI : I ⊆ Set.Ioo 0 (Real.pi / 9))
    (i : Fin 3) {fl : ℝ → EuclideanSpace ℝ (Fin 3)} (hfl : ContinuousOn fl I) :
    ContinuousOn (fun s ↦ -Real.sin (fl s i) *
      (16 * Real.sin (9 * s) * boxGHZOtherSin i (fl s) / boxGHZDenom s (fl s))) I := by
  have hcomp := (continuousOn_boxGHZ_integrand_prod i).comp (continuousOn_id.prodMk hfl)
    fun s hs ↦ ⟨hI hs, mem_univ _⟩
  simpa only [Function.comp_def, id_eq] using hcomp

private lemma continuousOn_boxGHZGuideField_Icc {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi / 9) :
    ContinuousOn (Function.uncurry boxGHZGuideField) (Set.Icc a b ×ˢ Set.univ) :=
  contDiffOn_boxGHZGuideField.continuousOn.mono
    (prod_mono (fun _ hs ↦ ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩) (subset_univ _))

/-- On `[a, b] ⊂ (0, π / 9)`, `boxGHZFlow a b` leaves `openBoxCube` invariant. -/
theorem boxGHZFlow_mem_openBoxCube {a b t τ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < Real.pi / 9) (ht : t ∈ Set.Icc a b) (hτ : τ ∈ Set.Icc a b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openBoxCube) :
    boxGHZFlow a b t x τ ∈ openBoxCube := by
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 (Real.pi / 9) :=
    fun s hs ↦ ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
  have hF_cont := continuousOn_boxGHZGuideField_Icc ha hb
  obtain ⟨K, hF_lip⟩ := boxGHZGuideField_lipschitzOn ha hab hb
  rw [mem_openBoxCube_iff]
  intro i
  let fl : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ boxGHZFlow a b t x s
  have hfl : ContinuousOn fl (Set.Icc a b) := ODE.continuousOn_nonautFlow ht hF_cont hF_lip x
  let γ : ℝ → ℝ := fun s ↦ fl s i
  have hγ_cont : ContinuousOn γ (Set.Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hfl
  let P : ℝ → ℝ := fun s ↦ Real.cos (γ s)
  let num : ℝ → ℝ := fun s ↦ 16 * Real.sin (9 * s) * boxGHZOtherSin i (fl s)
  let den : ℝ → ℝ := fun s ↦ boxGHZDenom s (fl s)
  let g : ℝ → ℝ := fun s ↦ -Real.sin (γ s) * (num s / den s)
  have hg_cont : ContinuousOn g (Set.Icc a b) := continuousOn_boxGHZ_integrand hsub i hfl
  have hP_deriv : ∀ u ∈ Set.Icc a b, HasDerivWithinAt P (g u • P u) (Set.Icc a b) u := fun u hu ↦ by
    have hγ_d : HasDerivWithinAt γ (boxGHZGuideField u (fl u) i) (Set.Icc a b) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt u
        (ODE.hasDerivWithinAt_nonautFlow ht hF_cont hF_lip x hu)
    have hcos_d := (Real.hasDerivAt_cos (γ u)).comp_hasDerivWithinAt u hγ_d
    refine hcos_d.congr_deriv ?_
    rw [boxGHZGuideField_apply]
    change -Real.sin (γ u) *
        (16 * Real.sin (9 * u) * Real.cos (γ u) * boxGHZOtherSin i (fl u) /
          boxGHZDenom u (fl u)) = g u • P u
    dsimp only [g, num, den, P, smul_eq_mul]; ring
  have hP_eq : ∀ s ∈ Set.Icc a b, P s = Real.exp (∫ u in t..s, g u) • P t := fun s hs ↦
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg_cont
      hP_deriv ht hs
  have hcos_pos : ∀ s ∈ Set.Icc a b, 0 < Real.cos (γ s) := fun s hs ↦ by
    rw [show Real.cos (γ s) = P s from rfl, hP_eq s hs, smul_eq_mul]
    have hpt : 0 < P t := by
      have hi := mem_openBoxCube_iff.mp hx i
      dsimp only [P, γ, fl]
      rw [boxGHZFlow_init a b ht x]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1], by linarith [hi.2]⟩
    exact mul_pos (Real.exp_pos _) hpt
  have hγt : γ t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
    dsimp only [γ, fl]; rw [boxGHZFlow_init a b ht x]; exact mem_openBoxCube_iff.mp hx i
  have hsub_uIcc : Set.uIcc t τ ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht hτ
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hivt : -Real.pi / 2 ∈ Set.Icc (γ τ) (γ t) := ⟨hle, hγt.1.le⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_uIcc (hγ_cont.mono hsub_uIcc) (Set.Icc_subset_uIcc' hivt)
    have hpos := hcos_pos c (hsub_uIcc hc_mem)
    rw [hc_eq, neg_div, Real.cos_neg, Real.cos_pi_div_two] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hle
    push Not at hle
    have hivt : Real.pi / 2 ∈ Set.Icc (γ t) (γ τ) := ⟨hγt.2.le, hle⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_uIcc (hγ_cont.mono hsub_uIcc) (Set.Icc_subset_uIcc hivt)
    have hpos := hcos_pos c (hsub_uIcc hc_mem)
    rw [hc_eq, Real.cos_pi_div_two] at hpos
    exact lt_irrefl 0 hpos

private lemma continuous_evalCLM_comp {a b : ℝ} (_hab : a ≤ b) :
    Continuous (fun p : (EuclideanSpace ℝ (Fin 3) →L[ℝ]
        C(Set.Icc a b, EuclideanSpace ℝ (Fin 3))) × Set.Icc a b ↦
      (ContinuousMap.evalCLM (R := ℝ) p.2).comp p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨L₀, τ₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hτ_near : ∀ i : Fin 3, ∀ᶠ τ in 𝓝 τ₀, ‖L₀ (e i) τ - L₀ (e i) τ₀‖ < ε / 8 := fun i ↦ by
    have hc : ContinuousAt (fun τ : Set.Icc a b ↦ L₀ (e i) τ) τ₀ :=
      (L₀ (e i)).continuous.continuousAt
    simpa only [dist_eq_norm] using (Metric.continuousAt_iff'.mp hc) (ε / 8) (by positivity)
  have hτ_all : ∀ᶠ τ in 𝓝 τ₀, ∀ i : Fin 3, ‖L₀ (e i) τ - L₀ (e i) τ₀‖ < ε / 8 :=
    Filter.eventually_all.mpr hτ_near
  have hL_all : ∀ᶠ L in 𝓝 L₀, dist L L₀ < ε / 2 := Metric.ball_mem_nhds L₀ (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [Filter.Eventually.prod_mk hL_all hτ_all] with ⟨L, τ⟩ ⟨hL, hτ⟩
  rw [dist_eq_norm] at hL ⊢
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    (by linarith : (7 / 8 : ℝ) * ε < ε)
  have hv_sum : v = ∑ i : Fin 3, (v i) • e i := by
    ext j
    simp [e, Pi.single_apply, Finset.sum_apply]
  have hv_coord : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h1 : ‖(L - L₀) v τ‖ ≤ ‖L - L₀‖ * ‖v‖ := by
    have hpt : ‖((L - L₀) v) τ‖ ≤ ‖(L - L₀) v‖ := ContinuousMap.norm_coe_le_norm _ _
    exact hpt.trans ((L - L₀).le_opNorm v)
  have h2 : ‖L₀ v τ - L₀ v τ₀‖ ≤ (3 * (ε / 8)) * ‖v‖ := by
    have hexp : L₀ v τ - L₀ v τ₀ = ∑ i : Fin 3, (v i) • (L₀ (e i) τ - L₀ (e i) τ₀) := by
      conv_lhs => rw [hv_sum, map_sum]
      simp only [map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [hexp]
    calc ‖∑ i : Fin 3, (v i) • (L₀ (e i) τ - L₀ (e i) τ₀)‖
        ≤ ∑ i : Fin 3, ‖(v i) • (L₀ (e i) τ - L₀ (e i) τ₀)‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, |v i| * ‖L₀ (e i) τ - L₀ (e i) τ₀‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin 3, ‖v‖ * (ε / 8) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul (hv_coord i) (hτ i).le (norm_nonneg _) (norm_nonneg _)
      _ = (3 * (ε / 8)) * ‖v‖ := by simp [Finset.sum_const]; ring
  calc ‖((ContinuousMap.evalCLM (R := ℝ) τ).comp L -
          (ContinuousMap.evalCLM (R := ℝ) τ₀).comp L₀) v‖
      = ‖((L v τ - L₀ v τ) + (L₀ v τ - L₀ v τ₀))‖ := by
          congr 1; simp [ContinuousMap.evalCLM_apply]
    _ ≤ ‖(L - L₀) v τ‖ + ‖L₀ v τ - L₀ v τ₀‖ := norm_add_le _ _
    _ ≤ ‖L - L₀‖ * ‖v‖ + (3 * (ε / 8)) * ‖v‖ := add_le_add h1 h2
    _ ≤ (ε / 2) * ‖v‖ + (3 * (ε / 8)) * ‖v‖ := by
          gcongr
    _ = (7 / 8 : ℝ) * ε * ‖v‖ := by ring

/-- On `[a, b] ⊂ (0, π / 9)`, `boxGHZFlow a b` is a characteristic flow on `openBoxCube` for
the Bohmian velocity field of `boxGHZWavefunTime` (`m = 1/2`). -/
theorem isCharFlowOn_boxGHZFlow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 9) :
    IsCharFlowOn (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime)
      (Set.Icc a b) openBoxCube (boxGHZFlow a b) := by
  obtain ⟨K, hF_lip⟩ := boxGHZGuideField_lipschitzOn ha hab hb
  refine ⟨fun t ht _ _ ↦ boxGHZFlow_init a b ht _,
    fun _ ht _ hx _ hτ ↦ boxGHZFlow_mem_openBoxCube ha hab hb ht hτ hx,
    fun t ht x hx τ hτ ↦ ?_⟩
  rw [bohmVelocity_boxGHZWavefunTime_eq ⟨lt_of_lt_of_le ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩
    (boxGHZFlow_mem_openBoxCube ha hab hb ht hτ hx)]
  exact ODE.hasDerivWithinAt_nonautFlow ht (continuousOn_boxGHZGuideField_Icc ha hb) hF_lip x hτ

/-- Cocycle property of `boxGHZFlow a b` on `[a, b] ⊂ (0, π / 9)`. -/
theorem boxGHZFlow_cocycle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 9)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Set.Icc a b) (hs₂ : s₂ ∈ Set.Icc a b) (hs₃ : s₃ ∈ Set.Icc a b)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxGHZFlow a b s₂ (boxGHZFlow a b s₁ x s₂) s₃ = boxGHZFlow a b s₁ x s₃ := by
  obtain ⟨K, hF_lip⟩ := boxGHZGuideField_lipschitzOn ha hab hb
  exact ODE.nonautFlow_comp hs₁ hs₂ hs₃ (continuousOn_boxGHZGuideField_Icc ha hb) hF_lip x

/-- **Equal-time Bohmian equivariance on `openBoxCube` (`L474–490`, Fig. 4)** without smuggled
density-transport hypotheses: on any compact non-nodal interval `[a, b] ⊂ (0, π / 9)`,
expectations of observables `F` supported in `openBoxCube` against `bohmDensity boxGHZWavefunTime`
transport along the constructive Bohmian flow `boxGHZFlow a b`. -/
theorem bohm_equivariance_boxGHZWavefunTime_equal_time
    {a b t₁ t₂ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 9)
    (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ∀ x ∉ openBoxCube, F x = 0) :
    ∫ x in openBoxCube, F x * bohmDensity boxGHZWavefunTime t₂ x =
      ∫ y in openBoxCube, F (boxGHZFlow a b t₁ y t₂) * bohmDensity boxGHZWavefunTime t₁ y := by
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 (Real.pi / 9) :=
    fun s hs ↦ ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
  have hF_cont := continuousOn_boxGHZGuideField_Icc ha hb
  obtain ⟨K, hF_lip⟩ := boxGHZGuideField_lipschitzOn ha hab hb
  have hW : IsOpen (Set.Ioo 0 (Real.pi / 9) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isOpen_Ioo.prod isOpen_univ
  have hF_smooth : ∀ τ ∈ Set.Icc a b, ContDiff ℝ 1 (boxGHZGuideField τ) := fun τ hτ ↦ by
    have hmap : MapsTo (fun x : EuclideanSpace ℝ (Fin 3) ↦ (τ, x)) Set.univ
        (Set.Ioo 0 (Real.pi / 9) ×ˢ Set.univ) := fun x _ ↦ ⟨hsub hτ, mem_univ x⟩
    have hslice :=
      (contDiffOn_boxGHZGuideField.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
        ((contDiff_const (c := τ)).prodMk contDiff_id).contDiffOn hmap
    exact contDiffOn_univ.mp hslice
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        iteratedFDeriv ℝ k (boxGHZGuideField p.1) p.2) (Set.Icc a b ×ˢ Set.univ) := fun k hk ↦ by
    have hk01 : k = 0 ∨ k = 1 := by
      have hk' : k ≤ 1 := by exact_mod_cast hk
      omega
    rcases hk01 with rfl | rfl
    · have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          iteratedFDeriv ℝ 0 (boxGHZGuideField p.1) p.2) =
          (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3))).symm ∘ Function.uncurry boxGHZGuideField := by
        ext p v
        simp only [Function.comp_apply, continuousMultilinearCurryFin0_symm_apply,
          iteratedFDeriv_zero_apply]
        rfl
      rw [hfun]
      exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp_continuousOn hF_cont
    · have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          iteratedFDeriv ℝ 1 (boxGHZGuideField p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3))).symm ∘
            fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (boxGHZGuideField p.1) p.2 := by
        ext p v; simp [continuousMultilinearCurryFin1_symm_apply]
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp_continuousOn
          (boxGHZGuideField_continuous_fderiv.mono (prod_mono hsub (subset_univ _)))
  have hpath : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (⟨fun τ : Set.Icc a b ↦ boxGHZFlow a b t₂ x τ,
        (ODE.continuousOn_nonautFlow ht₂ hF_cont hF_lip x).comp_continuous
          continuous_subtype_val fun τ ↦ τ.2⟩ : C(Set.Icc a b, EuclideanSpace ℝ (Fin 3)))) := by
    have hcd := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht₂ hF_cont
      (by simpa using hF_smooth) (by simpa using hF_iter) hF_lip
    simpa [boxGHZFlow_def] using hcd
  have hsol : IsClassicalSchrodingerSolution (fun _ ↦ 1 / 2) (fun _ ↦ 0)
      (Set.Icc a b) openBoxCube boxGHZWavefunTime := by
    rw [isClassicalSchrodingerSolution_iff]
    intro t _ x _
    have hs := (isClassicalSchrodingerSolution_iff _ _ _ _ _).mp
      isClassicalSchrodingerSolution_boxGHZWavefunTime t (mem_univ t) x (mem_univ x)
    exact ⟨hs.1.mono (subset_univ _), hs.2⟩
  have hψ_ne : ∀ s ∈ Set.Icc a b, ∀ y ∈ openBoxCube, boxGHZWavefunTime s y ≠ 0 :=
    fun s hs y hy ↦ boxGHZWavefunTime_ne_zero_of_mem (hsub hs) hy
  have hψ_diff : DifferentiableOn ℝ (Function.uncurry boxGHZWavefunTime)
      (Set.Icc a b ×ˢ openBoxCube) := by
    have hcd : Differentiable ℝ (Function.uncurry boxGHZWavefunTime) := by
      have hfun : Function.uncurry boxGHZWavefunTime = fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) ^ 3 *
            Complex.exp (-Complex.I * ((3 * p.1 : ℝ) : ℂ)) *
            ((Real.cos (p.2 0) * Real.cos (p.2 1) * Real.cos (p.2 2) : ℝ) : ℂ) *
            (1 - 8 * Complex.exp (-Complex.I * ((9 * p.1 : ℝ) : ℂ)) *
              ((Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2) : ℝ) : ℂ)) := by
        ext p; exact (boxGHZWavefunTime_factor p.1 p.2).trans (by simp [boxGHZZ])
      rw [hfun]
      have h1 : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.1) := differentiable_fst
      have hc : ∀ j : Fin 3, Differentiable ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
        fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp differentiable_snd
      have hcexp3 : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (-Complex.I * ((3 * p.1 : ℝ) : ℂ))) :=
        ((Complex.ofRealCLM.differentiable.comp
          ((differentiable_const (3 : ℝ)).mul h1)).const_mul (-Complex.I)).cexp
      have hcexp9 : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (-Complex.I * ((9 * p.1 : ℝ) : ℂ))) :=
        ((Complex.ofRealCLM.differentiable.comp
          ((differentiable_const (9 : ℝ)).mul h1)).const_mul (-Complex.I)).cexp
      have hcos : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          ((Real.cos (p.2 0) * Real.cos (p.2 1) * Real.cos (p.2 2) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.differentiable.comp
          (((Real.differentiable_cos.comp (hc 0)).mul (Real.differentiable_cos.comp (hc 1))).mul
            (Real.differentiable_cos.comp (hc 2)))
      have hsin : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          ((Real.sin (p.2 0) * Real.sin (p.2 1) * Real.sin (p.2 2) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.differentiable.comp
          (((Real.differentiable_sin.comp (hc 0)).mul (Real.differentiable_sin.comp (hc 1))).mul
            (Real.differentiable_sin.comp (hc 2)))
      exact ((((differentiable_const _).mul hcexp3).mul hcos).mul
        ((differentiable_const 1).sub (((differentiable_const 8).mul hcexp9).mul hsin)))
    exact hcd.differentiableOn
  have hξ := isCharFlowOn_boxGHZFlow ha hab hb
  have hcocycle : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, ∀ s₃ ∈ Set.Icc a b,
      ∀ x ∈ openBoxCube,
        boxGHZFlow a b s₂ (boxGHZFlow a b s₁ x s₂) s₃ = boxGHZFlow a b s₁ x s₃ :=
    fun _ hs₁ _ hs₂ _ hs₃ x _ ↦ boxGHZFlow_cocycle ha hab hb hs₁ hs₂ hs₃ x
  have hξ_diff : ∀ y ∈ openBoxCube, ∀ τ ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun z ↦ boxGHZFlow a b t₂ z τ) y := fun y _ τ hτ ↦ by
    have hcomp := (ContinuousMap.evalCLM (R := ℝ) (⟨τ, hτ⟩ : Set.Icc a b)).differentiableAt.comp y
      (hpath.differentiable (by norm_num) y)
    convert hcomp using 1; rfl
  have hξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ boxGHZFlow a b t₂ p.1 p.2)
      (openBoxCube ×ˢ Set.Icc a b) := by
    intro p hp
    let g : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦
      (ContinuousMap.evalCLM (R := ℝ) (projIcc a b hab q.2))
        (⟨fun τ : Set.Icc a b ↦ boxGHZFlow a b t₂ q.1 τ,
          (ODE.continuousOn_nonautFlow ht₂ hF_cont hF_lip q.1).comp_continuous
            continuous_subtype_val fun τ ↦ τ.2⟩ : C(Set.Icc a b, EuclideanSpace ℝ (Fin 3)))
    have hg_cont : Continuous g := continuous_eval.comp
      ((hpath.continuous.comp continuous_fst).prodMk
        ((continuous_projIcc (h := hab)).comp continuous_snd))
    have heq : EqOn (fun q ↦ boxGHZFlow a b t₂ q.1 q.2) g (openBoxCube ×ˢ Set.Icc a b) :=
      fun q hq ↦ by dsimp only [g]; rw [projIcc_of_mem hab hq.2]; rfl
    exact (hg_cont.continuousOn.congr heq) p hp
  have hDξ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun z ↦ boxGHZFlow a b t₂ z p.2) p.1)
      (openBoxCube ×ˢ Set.Icc a b) := by
    let G : EuclideanSpace ℝ (Fin 3) × ℝ →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun q ↦
      (ContinuousMap.evalCLM (R := ℝ) (projIcc a b hab q.2)).comp
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (⟨fun τ : Set.Icc a b ↦ boxGHZFlow a b t₂ x τ,
            (ODE.continuousOn_nonautFlow ht₂ hF_cont hF_lip x).comp_continuous
              continuous_subtype_val fun τ ↦ τ.2⟩ :
            C(Set.Icc a b, EuclideanSpace ℝ (Fin 3)))) q.1)
    have hG_cont : Continuous G := by
      have hfd_c : Continuous (fderiv ℝ fun x : EuclideanSpace ℝ (Fin 3) ↦
          (⟨fun τ : Set.Icc a b ↦ boxGHZFlow a b t₂ x τ,
            (ODE.continuousOn_nonautFlow ht₂ hF_cont hF_lip x).comp_continuous
              continuous_subtype_val fun τ ↦ τ.2⟩ :
            C(Set.Icc a b, EuclideanSpace ℝ (Fin 3)))) :=
        hpath.continuous_fderiv (by norm_num)
      exact (continuous_evalCLM_comp hab).comp
        ((hfd_c.comp continuous_fst).prodMk ((continuous_projIcc (h := hab)).comp continuous_snd))
    have heq : EqOn
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun z ↦ boxGHZFlow a b t₂ z q.2) q.1)
        G (openBoxCube ×ˢ Set.Icc a b) := fun q hq ↦ by
      have hfd := ((ContinuousMap.evalCLM (R := ℝ) (⟨q.2, hq.2⟩ : Set.Icc a b)).hasFDerivAt.comp
        q.1 (hpath.differentiable (by norm_num) q.1).hasFDerivAt).fderiv
      have hsub_eq : (ContinuousMap.evalCLM (R := ℝ) (⟨q.2, hq.2⟩ : Set.Icc a b) ∘
          fun x : EuclideanSpace ℝ (Fin 3) ↦
            (⟨fun τ : Set.Icc a b ↦ boxGHZFlow a b t₂ x τ,
              (ODE.continuousOn_nonautFlow ht₂ hF_cont hF_lip x).comp_continuous
                continuous_subtype_val fun τ ↦ τ.2⟩ :
              C(Set.Icc a b, EuclideanSpace ℝ (Fin 3)))) =
          fun z ↦ boxGHZFlow a b t₂ z q.2 := rfl
      rw [hsub_eq] at hfd
      have hproj : projIcc a b hab q.2 = ⟨q.2, hq.2⟩ := projIcc_of_mem hab hq.2
      dsimp only [G]
      rw [hproj, ← hfd]
    exact hG_cont.continuousOn.congr heq
  have hDv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime p.1) p.2)
      (Set.Icc a b ×ˢ openBoxCube) := by
    have heq : EqOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          fderiv ℝ (bohmVelocity (fun _ ↦ 1 / 2) boxGHZWavefunTime p.1) p.2)
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (boxGHZGuideField p.1) p.2)
        (Set.Icc a b ×ˢ openBoxCube) := fun p hp ↦ by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_openBoxCube.mem_nhds hp.2] with y hy
      exact bohmVelocity_boxGHZWavefunTime_eq (hsub hp.1) hy
    exact (boxGHZGuideField_continuous_fderiv.mono
      (prod_mono hsub (subset_univ _))).congr heq
  exact bohm_equivariance_integral_on_open_between (convex_Icc a b) ht₁ ht₂ isOpen_openBoxCube
    (fun _ ↦ by norm_num) hsol hψ_ne hψ_diff hξ hcocycle hξ_diff hξ_cont hDξ_cont hDv_cont hF

/-- **Equal-time Bohmian reproduction of Fig. 4** on `[a, b] ⊂ (0, π / 9)`: the ensemble average
of `sgn(ξ₀(t₂)) sgn(ξ₁(t₂)) sgn(ξ₂(t₂))` along the constructive Bohmian flow `boxGHZFlow a b`
reproduces `-cos(9 t₂) (8 / (3π))³`. -/
theorem bohm_equivariance_boxGHZWavefunTime_sign_equal_time
    {a b t₁ t₂ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 9)
    (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    ∫ y in openBoxCube,
        (Real.sign (boxGHZFlow a b t₁ y t₂ 0) * Real.sign (boxGHZFlow a b t₁ y t₂ 1) *
          Real.sign (boxGHZFlow a b t₁ y t₂ 2)) * bohmDensity boxGHZWavefunTime t₁ y =
      -Real.cos (9 * t₂) * (8 / (3 * Real.pi)) ^ 3 := by
  classical
  let F : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ if x ∈ openBoxCube then Real.sign (x 0) * Real.sign (x 1) * Real.sign (x 2) else 0
  have heq := bohm_equivariance_boxGHZWavefunTime_equal_time ha hab hb ht₁ ht₂ (F := F)
    (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
  have hRHS : ∫ y in openBoxCube, F (boxGHZFlow a b t₁ y t₂) * bohmDensity boxGHZWavefunTime t₁ y =
      ∫ y in openBoxCube,
        (Real.sign (boxGHZFlow a b t₁ y t₂ 0) * Real.sign (boxGHZFlow a b t₁ y t₂ 1) *
          Real.sign (boxGHZFlow a b t₁ y t₂ 2)) * bohmDensity boxGHZWavefunTime t₁ y :=
    setIntegral_congr_fun isOpen_openBoxCube.measurableSet fun y hy ↦ by
      simp only [F, ite_eq_left_iff.mpr fun h ↦
        absurd (boxGHZFlow_mem_openBoxCube ha hab hb ht₁ ht₂ hy) h]
  have hLHS : ∫ x in openBoxCube, F x * bohmDensity boxGHZWavefunTime t₂ x =
      ∫ x in boxCube, (Real.sign (x 0) * Real.sign (x 1) * Real.sign (x 2)) *
        bohmDensity boxGHZWavefunTime t₂ x := by
    have hU : ∫ x in openBoxCube, F x * bohmDensity boxGHZWavefunTime t₂ x =
        ∫ x in openBoxCube, (Real.sign (x 0) * Real.sign (x 1) * Real.sign (x 2)) *
          bohmDensity boxGHZWavefunTime t₂ x :=
      setIntegral_congr_fun isOpen_openBoxCube.measurableSet fun x hx ↦ by
        simp only [F, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    have hae : openBoxCube =ᵐ[volume] boxCube := ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr openBoxCube_subset_boxCube, measure_empty],
        boxCube_diff_openBoxCube_volume_zero⟩
    rw [hU, setIntegral_congr_set hae]
  rw [← hRHS, ← heq, hLHS, integral_boxCube_sign_bohmDensity]

/-- Explicit non-vacuous equal-time Bohmian flow witness on `[π / 36, π / 18] ⊂ (0, π / 9)`:
evaluating at `t₁ = π / 36` and `t₂ = π / 27` yields `-(1 / 2) * (8 / (3π))³ ≠ 0`. -/
theorem bohm_equivariance_boxGHZWavefunTime_witness :
    ∫ y in openBoxCube,
        (Real.sign (boxGHZFlow (Real.pi / 36) (Real.pi / 18) (Real.pi / 36) y
            (Real.pi / 27) 0) *
          Real.sign (boxGHZFlow (Real.pi / 36) (Real.pi / 18) (Real.pi / 36) y
            (Real.pi / 27) 1) *
          Real.sign (boxGHZFlow (Real.pi / 36) (Real.pi / 18) (Real.pi / 36) y
            (Real.pi / 27) 2)) *
          bohmDensity boxGHZWavefunTime (Real.pi / 36) y =
      -(1 / 2 : ℝ) * (8 / (3 * Real.pi)) ^ 3 := by
  have hpi := Real.pi_pos
  have heq := bohm_equivariance_boxGHZWavefunTime_sign_equal_time
    (a := Real.pi / 36) (b := Real.pi / 18) (t₁ := Real.pi / 36) (t₂ := Real.pi / 27)
    (by linarith) (by linarith) (by linarith) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [heq, show 9 * (Real.pi / 27) = Real.pi / 3 by ring, Real.cos_pi_div_three]

/-! ### 2. Multi-time Mermin no-go theorem (`L452–515`, Fig. 5) -/

/-- Pointwise Mermin / Bell-GHZ absolute bound on `[-1, 1]⁶`:
`|x_a y_b y_c + y_a x_b y_c + y_a y_b x_c - x_a x_b x_c| ≤ 2`. -/
theorem mermin_pointwise_abs_le_two {xa xb xc ya yb yc : ℝ}
    (hxa : |xa| ≤ 1) (hxb : |xb| ≤ 1) (hxc : |xc| ≤ 1)
    (hya : |ya| ≤ 1) (hyb : |yb| ≤ 1) (hyc : |yc| ≤ 1) :
    |xa * yb * yc + ya * xb * yc + ya * yb * xc - xa * xb * xc| ≤ 2 := by
  have hpair : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |u + v| + |u - v| ≤ 2 := fun u v hu hv ↦ by
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu; obtain ⟨hv1, hv2⟩ := abs_le.mp hv
    rcases le_total 0 (u + v) with h1 | h1 <;> rcases le_total 0 (u - v) with h2 | h2 <;>
      simp only [abs_of_nonneg, h1, h2, abs_of_nonpos] <;> linarith
  have hbc : |yb * yc - xb * xc| + |xb * yc + yb * xc| ≤ 2 := by
    have h1 := hpair yb xb hyb hxb
    have hp : |yb * yc - xb * xc + (xb * yc + yb * xc)| ≤ 2 := by
      rw [show yb * yc - xb * xc + (xb * yc + yb * xc) = (yb + xb) * yc + (yb - xb) * xc by ring]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hyc)
        (mul_le_of_le_one_right (abs_nonneg _) hxc)).trans h1
    have hm : |yb * yc - xb * xc - (xb * yc + yb * xc)| ≤ 2 := by
      rw [show yb * yc - xb * xc - (xb * yc + yb * xc) = (yb - xb) * yc - (yb + xb) * xc by ring]
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul]
      exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hyc)
        (mul_le_of_le_one_right (abs_nonneg _) hxc)).trans
          (by linarith [h1] : |yb - xb| + |yb + xb| ≤ 2)
    obtain ⟨hp1, hp2⟩ := abs_le.mp hp; obtain ⟨hm1, hm2⟩ := abs_le.mp hm
    rcases le_total 0 (yb * yc - xb * xc) with h1 | h1 <;>
      rcases le_total 0 (xb * yc + yb * xc) with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] <;> linarith
  calc |xa * yb * yc + ya * xb * yc + ya * yb * xc - xa * xb * xc|
      = |xa * (yb * yc - xb * xc) + ya * (xb * yc + yb * xc)| := by ring_nf
    _ ≤ |xa * (yb * yc - xb * xc)| + |ya * (xb * yc + yb * xc)| := abs_add_le _ _
    _ = |xa| * |yb * yc - xb * xc| + |ya| * |xb * yc + yb * xc| := by simp only [abs_mul]
    _ ≤ 1 * |yb * yc - xb * xc| + 1 * |xb * yc + yb * xc| := by gcongr
    _ ≤ 2 := by linarith

/-- Pointwise Mermin / Bell-GHZ upper bound on `[-1, 1]⁶`:
`x_a y_b y_c + y_a x_b y_c + y_a y_b x_c - x_a x_b x_c ≤ 2`. -/
theorem mermin_pointwise_le_two {xa xb xc ya yb yc : ℝ}
    (hxa : |xa| ≤ 1) (hxb : |xb| ≤ 1) (hxc : |xc| ≤ 1)
    (hya : |ya| ≤ 1) (hyb : |yb| ≤ 1) (hyc : |yc| ≤ 1) :
    xa * yb * yc + ya * xb * yc + ya * yb * xc - xa * xb * xc ≤ 2 :=
  (abs_le.mp (mermin_pointwise_abs_le_two hxa hxb hxc hya hyb hyc)).2

private lemma integrable_triple_of_ae_abs_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hh_m : AEStronglyMeasurable h μ)
    (hf : ∀ᵐ ω ∂μ, |f ω| ≤ 1) (hg : ∀ᵐ ω ∂μ, |g ω| ≤ 1) (hh : ∀ᵐ ω ∂μ, |h ω| ≤ 1) :
    Integrable (fun ω ↦ f ω * g ω * h ω) μ := by
  refine Integrable.of_bound ((hf_m.mul hg_m).mul hh_m) 1 ?_
  filter_upwards [hf, hg, hh] with ω h1 h2 h3
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h12 : |f ω| * |g ω| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  have h123 : |f ω| * |g ω| * |h ω| ≤ 1 * 1 * 1 :=
    mul_le_mul h12 h3 (abs_nonneg _) (by norm_num)
  linarith

/-- Mermin / Bell-GHZ expectation inequality on any probability space `(Ω, μ)` for `[-1, 1]`-valued
observables: `𝔼[X_a Y_b Y_c] + 𝔼[Y_a X_b Y_c] + 𝔼[Y_a Y_b X_c] - 𝔼[X_a X_b X_c] ≤ 2`. -/
theorem mermin_integral_le_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Xa Xb Xc Ya Yb Yc : Ω → ℝ)
    (hXa_m : AEStronglyMeasurable Xa μ) (hXb_m : AEStronglyMeasurable Xb μ)
    (hXc_m : AEStronglyMeasurable Xc μ) (hYa_m : AEStronglyMeasurable Ya μ)
    (hYb_m : AEStronglyMeasurable Yb μ) (hYc_m : AEStronglyMeasurable Yc μ)
    (hXa : ∀ᵐ ω ∂μ, |Xa ω| ≤ 1) (hXb : ∀ᵐ ω ∂μ, |Xb ω| ≤ 1) (hXc : ∀ᵐ ω ∂μ, |Xc ω| ≤ 1)
    (hYa : ∀ᵐ ω ∂μ, |Ya ω| ≤ 1) (hYb : ∀ᵐ ω ∂μ, |Yb ω| ≤ 1) (hYc : ∀ᵐ ω ∂μ, |Yc ω| ≤ 1) :
    (∫ ω, Xa ω * Yb ω * Yc ω ∂μ) + (∫ ω, Ya ω * Xb ω * Yc ω ∂μ) +
      (∫ ω, Ya ω * Yb ω * Xc ω ∂μ) - (∫ ω, Xa ω * Xb ω * Xc ω ∂μ) ≤ 2 := by
  have i1 := integrable_triple_of_ae_abs_le_one μ hXa_m hYb_m hYc_m hXa hYb hYc
  have i2 := integrable_triple_of_ae_abs_le_one μ hYa_m hXb_m hYc_m hYa hXb hYc
  have i3 := integrable_triple_of_ae_abs_le_one μ hYa_m hYb_m hXc_m hYa hYb hXc
  have i4 := integrable_triple_of_ae_abs_le_one μ hXa_m hXb_m hXc_m hXa hXb hXc
  have i12 : Integrable (fun ω ↦ Xa ω * Yb ω * Yc ω + Ya ω * Xb ω * Yc ω) μ := i1.add i2
  have i123 : Integrable
      (fun ω ↦ Xa ω * Yb ω * Yc ω + Ya ω * Xb ω * Yc ω + Ya ω * Yb ω * Xc ω) μ := i12.add i3
  rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_sub i123 i4]
  have hle : ∫ ω, (Xa ω * Yb ω * Yc ω + Ya ω * Xb ω * Yc ω + Ya ω * Yb ω * Xc ω -
        Xa ω * Xb ω * Xc ω) ∂μ ≤ ∫ _, (2 : ℝ) ∂μ := by
    refine integral_mono_ae (i123.sub i4) (integrable_const 2) ?_
    filter_upwards [hXa, hXb, hXc, hYa, hYb, hYc] with ω h1 h2 h3 h4 h5 h6
    exact mermin_pointwise_le_two h1 h2 h3 h4 h5 h6
  simpa using hle

/-- The quantum GHZ correlation factor `c = (8 / (3π))³` exceeds `1/2`: `4 * c > 2`. -/
theorem four_mul_boxGHZ_coeff_gt_two : 2 < 4 * (8 / (3 * Real.pi)) ^ 3 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  calc 2 * (3 * Real.pi) ^ 3 < 2 * (3 * 3.15) ^ 3 := by gcongr
    _ < 4 * 8 ^ 3 := by norm_num

private lemma measurable_real_sign : Measurable Real.sign := by
  rw [show Real.sign = fun x : ℝ ↦ if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 from
    funext fun x ↦ by simp [Real.sign]]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- **Multi-time Mermin no-go theorem for classical trajectory models (`L452–515`)**: no
probability space `(Ω, μ)` with measurable trajectory position observables `q_i(t)` can reproduce
all four multi-time box GHZ quantum correlations (`XXX` at `0` and `XYY`/`YXY`/`YYX` at `0` and
`π m / 3`, for any `m ≠ 0`). -/
theorem no_classical_trajectory_model_boxGHZ {m : ℝ} (hm : m ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : Fin 3 → ℝ → Ω → ℝ)
    (hq0 : ∀ i : Fin 3, Measurable (q i 0))
    (hqt : ∀ i : Fin 3, Measurable (q i (Real.pi * m / 3)))
    (hXXX : ∫ ω, Real.sign (q 0 0 ω) * Real.sign (q 1 0 ω) * Real.sign (q 2 0 ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m 0) (sigmaAtWith m 0)
        boxGHZState⟫_ℂ).re)
    (hXYY : ∫ ω, Real.sign (q 0 0 ω) * Real.sign (q 1 (Real.pi * m / 3) ω) *
        Real.sign (q 2 (Real.pi * m / 3) ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m (Real.pi * m / 3))
        (sigmaAtWith m (Real.pi * m / 3)) boxGHZState⟫_ℂ).re)
    (hYXY : ∫ ω, Real.sign (q 0 (Real.pi * m / 3) ω) * Real.sign (q 1 0 ω) *
        Real.sign (q 2 (Real.pi * m / 3) ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAtWith m (Real.pi * m / 3)) (sigmaAtWith m 0)
        (sigmaAtWith m (Real.pi * m / 3)) boxGHZState⟫_ℂ).re)
    (hYYX : ∫ ω, Real.sign (q 0 (Real.pi * m / 3) ω) *
        Real.sign (q 1 (Real.pi * m / 3) ω) * Real.sign (q 2 0 ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAtWith m (Real.pi * m / 3))
        (sigmaAtWith m (Real.pi * m / 3)) (sigmaAtWith m 0) boxGHZState⟫_ℂ).re) :
    False := by
  have hm_s : ∀ f : Ω → ℝ, Measurable f →
      AEStronglyMeasurable (fun ω ↦ Real.sign (f ω)) μ :=
    fun _ hf ↦ (measurable_real_sign.comp hf).aestronglyMeasurable
  have hb_s : ∀ f : Ω → ℝ, ∀ᵐ ω ∂μ, |Real.sign (f ω)| ≤ 1 :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ abs_real_sign_le_one _
  have hle := mermin_integral_le_two μ
    (fun ω ↦ Real.sign (q 0 0 ω)) (fun ω ↦ Real.sign (q 1 0 ω)) (fun ω ↦ Real.sign (q 2 0 ω))
    (fun ω ↦ Real.sign (q 0 (Real.pi * m / 3) ω))
    (fun ω ↦ Real.sign (q 1 (Real.pi * m / 3) ω))
    (fun ω ↦ Real.sign (q 2 (Real.pi * m / 3) ω))
    (hm_s _ (hq0 0)) (hm_s _ (hq0 1)) (hm_s _ (hq0 2))
    (hm_s _ (hqt 0)) (hm_s _ (hqt 1)) (hm_s _ (hqt 2))
    (hb_s _) (hb_s _) (hb_s _) (hb_s _) (hb_s _) (hb_s _)
  obtain ⟨qXYY, qYXY, qYYX⟩ := inner_boxGHZState_sigmaAtWith_xyy hm
  have qXXX : ⟪boxGHZState, threeBoxOp (sigmaAtWith m 0) (sigmaAtWith m 0) (sigmaAtWith m 0)
      boxGHZState⟫_ℂ = -(((8 / (3 * Real.pi)) ^ 3 : ℝ) : ℂ) := by
    rw [sigmaAtWith_zero]; exact inner_boxGHZState_sigmaOp_triple
  rw [hXXX, hXYY, hYXY, hYYX, qXXX, qXYY, qYXY, qYYX, Complex.neg_re, Complex.ofReal_re] at hle
  linarith [four_mul_boxGHZ_coeff_gt_two]

/-- Mass `1/2` specialization of `no_classical_trajectory_model_boxGHZ`. -/
theorem no_classical_trajectory_model_boxGHZ_half
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : Fin 3 → ℝ → Ω → ℝ)
    (hq0 : ∀ i : Fin 3, Measurable (q i 0))
    (hqt : ∀ i : Fin 3, Measurable (q i (Real.pi / 6)))
    (hXXX : ∫ ω, Real.sign (q 0 0 ω) * Real.sign (q 1 0 ω) * Real.sign (q 2 0 ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAt 0) (sigmaAt 0) (sigmaAt 0) boxGHZState⟫_ℂ).re)
    (hXYY : ∫ ω, Real.sign (q 0 0 ω) * Real.sign (q 1 (Real.pi / 6) ω) *
        Real.sign (q 2 (Real.pi / 6) ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAt 0) (sigmaAt (Real.pi / 6))
        (sigmaAt (Real.pi / 6)) boxGHZState⟫_ℂ).re)
    (hYXY : ∫ ω, Real.sign (q 0 (Real.pi / 6) ω) * Real.sign (q 1 0 ω) *
        Real.sign (q 2 (Real.pi / 6) ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAt (Real.pi / 6)) (sigmaAt 0)
        (sigmaAt (Real.pi / 6)) boxGHZState⟫_ℂ).re)
    (hYYX : ∫ ω, Real.sign (q 0 (Real.pi / 6) ω) * Real.sign (q 1 (Real.pi / 6) ω) *
        Real.sign (q 2 0 ω) ∂μ =
      (⟪boxGHZState, threeBoxOp (sigmaAt (Real.pi / 6)) (sigmaAt (Real.pi / 6))
        (sigmaAt 0) boxGHZState⟫_ℂ).re) :
    False := by
  have hpi : Real.pi / 6 = Real.pi * (1 / 2 : ℝ) / 3 := by ring
  rw [hpi] at hqt hXYY hYXY hYYX
  simp only [sigmaAt_def] at hXXX hXYY hYXY hYYX
  exact no_classical_trajectory_model_boxGHZ (m := 1 / 2) (by norm_num) μ q hq0 hqt
    hXXX hXYY hYXY hYYX

/-! ### 3. Erratum #4: Three `+c` correlations do not force `𝔼[X_a X_b X_c] > 0` (`L458–463`) -/

private lemma three_mul_boxGHZ_coeff_lt_two : 3 * (8 / (3 * Real.pi)) ^ 3 < 2 := by
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  calc 3 * 8 ^ 3 < 2 * (3 * 3.14) ^ 3 := by norm_num
    _ < 2 * (3 * Real.pi) ^ 3 := by gcongr

/-- **Erratum #4 sharp classical lower bound**: in any probability space with `[-1, 1]`-valued
observables having equal `XYY`/`YXY`/`YYX` expectations `c`, the sharp lower bound is
`3 * c - 2 ≤ 𝔼[X_a X_b X_c]`. At `c = (8 / (3π))³`, we have `-c < 3 * c - 2 < 0`, so `-c` is
still excluded even though `3 * c - 2 < 0`. -/
theorem erratum_4_sharp_classical_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Xa Xb Xc Ya Yb Yc : Ω → ℝ)
    (hXa_m : AEStronglyMeasurable Xa μ) (hXb_m : AEStronglyMeasurable Xb μ)
    (hXc_m : AEStronglyMeasurable Xc μ) (hYa_m : AEStronglyMeasurable Ya μ)
    (hYb_m : AEStronglyMeasurable Yb μ) (hYc_m : AEStronglyMeasurable Yc μ)
    (hXa : ∀ᵐ ω ∂μ, |Xa ω| ≤ 1) (hXb : ∀ᵐ ω ∂μ, |Xb ω| ≤ 1) (hXc : ∀ᵐ ω ∂μ, |Xc ω| ≤ 1)
    (hYa : ∀ᵐ ω ∂μ, |Ya ω| ≤ 1) (hYb : ∀ᵐ ω ∂μ, |Yb ω| ≤ 1) (hYc : ∀ᵐ ω ∂μ, |Yc ω| ≤ 1)
    (c : ℝ) (hXYY : ∫ ω, Xa ω * Yb ω * Yc ω ∂μ = c)
    (hYXY : ∫ ω, Ya ω * Xb ω * Yc ω ∂μ = c) (hYYX : ∫ ω, Ya ω * Yb ω * Xc ω ∂μ = c) :
    3 * c - 2 ≤ ∫ ω, Xa ω * Xb ω * Xc ω ∂μ ∧
      -(8 / (3 * Real.pi)) ^ 3 < 3 * (8 / (3 * Real.pi)) ^ 3 - 2 ∧
      3 * (8 / (3 * Real.pi)) ^ 3 - 2 < 0 := by
  have hle := mermin_integral_le_two μ Xa Xb Xc Ya Yb Yc hXa_m hXb_m hXc_m hYa_m hYb_m hYc_m
    hXa hXb hXc hYa hYb hYc
  rw [hXYY, hYXY, hYYX] at hle
  exact ⟨by linarith, by linarith [four_mul_boxGHZ_coeff_gt_two],
    by linarith [three_mul_boxGHZ_coeff_lt_two]⟩

private def pmSign (b : Bool) : ℝ := if b then 1 else -1

private lemma pmSign_mem (b : Bool) : pmSign b ∈ ({-1, 1} : Set ℝ) := by
  cases b <;> simp [pmSign]

private lemma erratum4_coeff_bounds :
    let c : ℝ := (8 / (3 * Real.pi)) ^ 3
    0 < (3 * c - 1) / 2 ∧ 0 < (1 - c) / 2 :=
  ⟨by linarith [four_mul_boxGHZ_coeff_gt_two], by linarith [three_mul_boxGHZ_coeff_lt_two]⟩

private lemma erratum4_pmf_sum :
    let c : ℝ := (8 / (3 * Real.pi)) ^ 3
    let w : Fin 4 → ℝ := fun j ↦ if j = 0 then (3 * c - 1) / 2 else (1 - c) / 2
    ∑ p : Bool × Bool × Bool × Fin 4, ENNReal.ofReal ((1 / 8 : ℝ) * w p.2.2.2) = 1 := by
  intro c w
  have hw := erratum4_coeff_bounds
  have hw_nn : ∀ j : Fin 4, 0 ≤ w j := fun j ↦ by
    fin_cases j <;> simp [w, c, hw.1.le, hw.2.le]
  have hsum_real : ∑ p : Bool × Bool × Bool × Fin 4, (1 / 8 : ℝ) * w p.2.2.2 = 1 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, w]; ring
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ mul_nonneg (by norm_num) (hw_nn p.2.2.2)),
    hsum_real, ENNReal.ofReal_one]

/-- **Erratum #4 explicit counterexample (`L458–463`)**: a 32-point probability space on
`Bool × Bool × Bool × Fin 4` with `±1`-valued observables `X_i, Y_i` whose 1-body and 2-body
expectations all vanish, whose three `XYY` expectations all equal `c = (8 / (3π))³`, and yet
`𝔼[X₀ X₁ X₂] = 3c - 2 < 0`. -/
theorem erratum_4_three_xyy_correlations_do_not_force_pos_xxx :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : Fin 3 → Ω → ℝ),
      (∀ i ω, X i ω ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ i ω, Y i ω ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ i, Measurable (X i) ∧ Measurable (Y i)) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0 ∧ ∫ ω, Y i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, X i ω * Y i ω ∂μ = 0) ∧
      (∀ {i j}, i ≠ j →
        ∫ ω, X i ω * X j ω ∂μ = 0 ∧
        ∫ ω, X i ω * Y j ω ∂μ = 0 ∧
        ∫ ω, Y i ω * Y j ω ∂μ = 0) ∧
      ∫ ω, X 0 ω * Y 1 ω * Y 2 ω ∂μ = (8 / (3 * Real.pi)) ^ 3 ∧
      ∫ ω, Y 0 ω * X 1 ω * Y 2 ω ∂μ = (8 / (3 * Real.pi)) ^ 3 ∧
      ∫ ω, Y 0 ω * Y 1 ω * X 2 ω ∂μ = (8 / (3 * Real.pi)) ^ 3 ∧
      ∫ ω, X 0 ω * X 1 ω * X 2 ω ∂μ = 3 * (8 / (3 * Real.pi)) ^ 3 - 2 ∧
      ∫ ω, X 0 ω * X 1 ω * X 2 ω ∂μ < 0 := by
  let Ω := Bool × Bool × Bool × Fin 4
  let _ : MeasurableSpace Ω := ⊤
  let c : ℝ := (8 / (3 * Real.pi)) ^ 3
  let w : Fin 4 → ℝ := fun j ↦ if j = 0 then (3 * c - 1) / 2 else (1 - c) / 2
  let p : PMF Ω :=
    PMF.ofFintype (fun ω ↦ ENNReal.ofReal ((1 / 8 : ℝ) * w ω.2.2.2)) erratum4_pmf_sum
  let μ : Measure Ω := p.toMeasure
  let ε : Fin 3 → Fin 4 → ℝ
    | 0, 1 => -1 | 1, 2 => -1 | 2, 3 => -1 | _, _ => 1
  let Y : Fin 3 → Ω → ℝ
    | 0, ω => pmSign ω.1 | 1, ω => pmSign ω.2.1 | 2, ω => pmSign ω.2.2.1
  let X : Fin 3 → Ω → ℝ
    | 0, ω => ε 0 ω.2.2.2 * pmSign ω.2.1 * pmSign ω.2.2.1
    | 1, ω => ε 1 ω.2.2.2 * pmSign ω.1 * pmSign ω.2.2.1
    | 2, ω => ε 2 ω.2.2.2 * pmSign ω.1 * pmSign ω.2.1
  have hw := erratum4_coeff_bounds
  have hw_nn : ∀ j : Fin 4, 0 ≤ w j := fun j ↦ by
    fin_cases j <;> simp [w, c, hw.1.le, hw.2.le]
  have hint_factor : ∀ (g : Fin 4 → ℝ) (f₀ f₁ f₂ : Bool → ℝ),
      ∫ ω, g ω.2.2.2 * (f₀ ω.1 * f₁ ω.2.1 * f₂ ω.2.2.1) ∂μ =
        (1 / 8 : ℝ) * (∑ j : Fin 4, w j * g j) * (∑ b₀ : Bool, f₀ b₀) *
          (∑ b₁ : Bool, f₁ b₁) * (∑ b₂ : Bool, f₂ b₂) := fun g f₀ f₁ f₂ ↦ by
    rw [PMF.integral_eq_sum]
    have hsum : ∑ ω : Ω, (p ω).toReal • (g ω.2.2.2 * (f₀ ω.1 * f₁ ω.2.1 * f₂ ω.2.2.1)) =
        ∑ ω : Ω, ((1 / 8 : ℝ) * w ω.2.2.2) *
          (g ω.2.2.2 * (f₀ ω.1 * f₁ ω.2.1 * f₂ ω.2.2.1)) :=
      Finset.sum_congr rfl fun ω _ ↦ by
        have h0 : 0 ≤ (1 / 8 : ℝ) * w ω.2.2.2 := mul_nonneg (by norm_num) (hw_nn ω.2.2.2)
        simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal h0, smul_eq_mul]
    rw [hsum]
    have hfactor : ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ j : Fin 4,
          ((1 / 8 : ℝ) * w j) * (g j * (f₀ b₀ * f₁ b₁ * f₂ b₂)) =
        (1 / 8 : ℝ) * (∑ j : Fin 4, w j * g j) * (∑ b₀ : Bool, f₀ b₀) *
          (∑ b₁ : Bool, f₁ b₁) * (∑ b₂ : Bool, f₂ b₂) := by
      simp_rw [show ∀ b₀ b₁ b₂ j,
          ((1 / 8 : ℝ) * w j) * (g j * (f₀ b₀ * f₁ b₁ * f₂ b₂)) =
          f₀ b₀ * (f₁ b₁ * (f₂ b₂ * ((1 / 8 : ℝ) * (w j * g j)))) by intros; ring,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [← hfactor]
    dsimp only [Ω]
    simp only [Fintype.sum_prod_type]
  have hzero : ∀ {F : Ω → ℝ} (g : Fin 4 → ℝ) (f₀ f₁ f₂ : Bool → ℝ),
      (∀ ω, F ω = g ω.2.2.2 * (f₀ ω.1 * f₁ ω.2.1 * f₂ ω.2.2.1)) →
      (∑ b : Bool, f₀ b = 0 ∨ ∑ b : Bool, f₁ b = 0 ∨ ∑ b : Bool, f₂ b = 0) →
      ∫ ω, F ω ∂μ = 0 := by
    intro F g f₀ f₁ f₂ hF h
    rw [show F = fun ω ↦ g ω.2.2.2 * (f₀ ω.1 * f₁ ω.2.1 * f₂ ω.2.2.1) from funext hF,
      hint_factor g f₀ f₁ f₂]
    rcases h with h | h | h <;> rw [h] <;> ring
  have hS1 : ∑ b : Bool, pmSign b = 0 := by simp [pmSign]
  have hS2 : ∑ b : Bool, pmSign b * pmSign b = 2 := by simp [pmSign]; norm_num
  have hS0 : ∑ _ : Bool, (1 : ℝ) = 2 := by simp
  have hpm_mul : ∀ {a b : ℝ}, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
      (a * b = -1 ∨ a * b = 1) := by rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  have hε_mem : ∀ i j, ε i j = -1 ∨ ε i j = 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ε]
  have hpm_mem : ∀ b, pmSign b = -1 ∨ pmSign b = 1 := fun b ↦ by cases b <;> simp [pmSign]
  have hw0 : ∑ j : Fin 4, w j * ε 0 j = c := by simp [Fin.sum_univ_four, w, ε]; ring
  have hw1 : ∑ j : Fin 4, w j * ε 1 j = c := by simp [Fin.sum_univ_four, w, ε]; ring
  have hw2 : ∑ j : Fin 4, w j * ε 2 j = c := by simp [Fin.sum_univ_four, w, ε]; ring
  have hw_all : ∑ j : Fin 4, w j * (ε 0 j * ε 1 j * ε 2 j) = 3 * c - 2 := by
    simp [Fin.sum_univ_four, w, ε]; ring
  have hxxx_val : ∫ ω, X 0 ω * X 1 ω * X 2 ω ∂μ = 3 * c - 2 := by
    rw [show (fun ω ↦ X 0 ω * X 1 ω * X 2 ω) = fun ω ↦
        (ε 0 ω.2.2.2 * ε 1 ω.2.2.2 * ε 2 ω.2.2.2) *
          ((pmSign ω.1 * pmSign ω.1) * (pmSign ω.2.1 * pmSign ω.2.1) *
            (pmSign ω.2.2.1 * pmSign ω.2.2.1)) by ext ω; simp [X]; ring,
      hint_factor (fun j ↦ ε 0 j * ε 1 j * ε 2 j) (fun b ↦ pmSign b * pmSign b)
        (fun b ↦ pmSign b * pmSign b) (fun b ↦ pmSign b * pmSign b),
      hw_all, hS2]
    ring
  refine ⟨Ω, ⊤, μ, inferInstance, X, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxxx_val, ?_⟩
  · intro i ω; fin_cases i <;> exact hpm_mul (hpm_mul (hε_mem _ _) (hpm_mem _)) (hpm_mem _)
  · intro i ω; fin_cases i <;> exact pmSign_mem _
  · intro i; exact ⟨measurable_from_top, measurable_from_top⟩
  · intro i; fin_cases i <;> dsimp only <;> constructor
    · exact hzero (ε 0) (fun _ ↦ 1) pmSign pmSign (fun _ ↦ by simp [X]; ring)
        (Or.inr (Or.inl hS1))
    · exact hzero (fun _ ↦ 1) pmSign (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ by simp [Y]) (Or.inl hS1)
    · exact hzero (ε 1) pmSign (fun _ ↦ 1) pmSign (fun _ ↦ by simp [X]; ring) (Or.inl hS1)
    · exact hzero (fun _ ↦ 1) (fun _ ↦ 1) pmSign (fun _ ↦ 1)
        (fun _ ↦ by simp [Y]) (Or.inr (Or.inl hS1))
    · exact hzero (ε 2) pmSign pmSign (fun _ ↦ 1) (fun _ ↦ by simp [X]; ring) (Or.inl hS1)
    · exact hzero (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) pmSign
        (fun _ ↦ by simp [Y]) (Or.inr (Or.inr hS1))
  · intro i; fin_cases i <;> dsimp only
    · exact hzero (ε 0) pmSign pmSign pmSign (fun _ ↦ by simp [X, Y]; ring) (Or.inl hS1)
    · exact hzero (ε 1) pmSign pmSign pmSign (fun _ ↦ by simp [X, Y]; ring) (Or.inl hS1)
    · exact hzero (ε 2) pmSign pmSign pmSign (fun _ ↦ by simp [X, Y]; ring) (Or.inl hS1)
  · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
      try exact absurd rfl hij
    · refine ⟨hzero (fun j ↦ ε 0 j * ε 1 j) pmSign pmSign (fun b ↦ pmSign b * pmSign b)
          (fun _ ↦ by simp [X]; ring) (Or.inl hS1),
        hzero (ε 0) (fun _ ↦ 1) (fun b ↦ pmSign b * pmSign b) pmSign
          (fun _ ↦ by simp [X, Y]; ring) (Or.inr (Or.inr hS1)),
        hzero (fun _ ↦ 1) pmSign pmSign (fun _ ↦ 1) (fun _ ↦ by simp [Y]) (Or.inl hS1)⟩
    · refine ⟨hzero (fun j ↦ ε 0 j * ε 2 j) pmSign (fun b ↦ pmSign b * pmSign b) pmSign
          (fun _ ↦ by simp [X]; ring) (Or.inl hS1),
        hzero (ε 0) (fun _ ↦ 1) pmSign (fun b ↦ pmSign b * pmSign b)
          (fun _ ↦ by simp [X, Y]; ring) (Or.inr (Or.inl hS1)),
        hzero (fun _ ↦ 1) pmSign (fun _ ↦ 1) pmSign (fun _ ↦ by simp [Y]) (Or.inl hS1)⟩
    · refine ⟨hzero (fun j ↦ ε 1 j * ε 0 j) pmSign pmSign (fun b ↦ pmSign b * pmSign b)
          (fun _ ↦ by simp [X]; ring) (Or.inl hS1),
        hzero (ε 1) (fun b ↦ pmSign b * pmSign b) (fun _ ↦ 1) pmSign
          (fun _ ↦ by simp [X, Y]; ring) (Or.inr (Or.inr hS1)),
        hzero (fun _ ↦ 1) pmSign pmSign (fun _ ↦ 1) (fun _ ↦ by simp [Y]; ring) (Or.inl hS1)⟩
    · refine ⟨hzero (fun j ↦ ε 1 j * ε 2 j) (fun b ↦ pmSign b * pmSign b) pmSign pmSign
          (fun _ ↦ by simp [X]; ring) (Or.inr (Or.inl hS1)),
        hzero (ε 1) pmSign (fun _ ↦ 1) (fun b ↦ pmSign b * pmSign b)
          (fun _ ↦ by simp [X, Y]; ring) (Or.inl hS1),
        hzero (fun _ ↦ 1) (fun _ ↦ 1) pmSign pmSign (fun _ ↦ by simp [Y]) (Or.inr (Or.inl hS1))⟩
    · refine ⟨hzero (fun j ↦ ε 2 j * ε 0 j) pmSign (fun b ↦ pmSign b * pmSign b) pmSign
          (fun _ ↦ by simp [X]; ring) (Or.inl hS1),
        hzero (ε 2) (fun b ↦ pmSign b * pmSign b) pmSign (fun _ ↦ 1)
          (fun _ ↦ by simp [X, Y]; ring) (Or.inr (Or.inl hS1)),
        hzero (fun _ ↦ 1) pmSign (fun _ ↦ 1) pmSign (fun _ ↦ by simp [Y]; ring) (Or.inl hS1)⟩
    · refine ⟨hzero (fun j ↦ ε 2 j * ε 1 j) (fun b ↦ pmSign b * pmSign b) pmSign pmSign
          (fun _ ↦ by simp [X]; ring) (Or.inr (Or.inl hS1)),
        hzero (ε 2) pmSign (fun b ↦ pmSign b * pmSign b) (fun _ ↦ 1)
          (fun _ ↦ by simp [X, Y]; ring) (Or.inl hS1),
        hzero (fun _ ↦ 1) (fun _ ↦ 1) pmSign pmSign
          (fun _ ↦ by simp [Y]; ring) (Or.inr (Or.inl hS1))⟩
  · rw [show (fun ω ↦ X 0 ω * Y 1 ω * Y 2 ω) = fun ω ↦ ε 0 ω.2.2.2 *
        (1 * (pmSign ω.2.1 * pmSign ω.2.1) * (pmSign ω.2.2.1 * pmSign ω.2.2.1)) by
      ext ω; simp [X, Y]; ring,
      hint_factor (ε 0) (fun _ ↦ 1) (fun b ↦ pmSign b * pmSign b) (fun b ↦ pmSign b * pmSign b),
      hw0, hS0, hS2]; ring
  · rw [show (fun ω ↦ Y 0 ω * X 1 ω * Y 2 ω) = fun ω ↦ ε 1 ω.2.2.2 *
        ((pmSign ω.1 * pmSign ω.1) * 1 * (pmSign ω.2.2.1 * pmSign ω.2.2.1)) by
      ext ω; simp [X, Y]; ring,
      hint_factor (ε 1) (fun b ↦ pmSign b * pmSign b) (fun _ ↦ 1) (fun b ↦ pmSign b * pmSign b),
      hw1, hS0, hS2]; ring
  · rw [show (fun ω ↦ Y 0 ω * Y 1 ω * X 2 ω) = fun ω ↦ ε 2 ω.2.2.2 *
        ((pmSign ω.1 * pmSign ω.1) * (pmSign ω.2.1 * pmSign ω.2.1) * 1) by
      ext ω; simp [X, Y]; ring,
      hint_factor (ε 2) (fun b ↦ pmSign b * pmSign b) (fun b ↦ pmSign b * pmSign b) (fun _ ↦ 1),
      hw2, hS0, hS2]; ring
  · linarith [hxxx_val, three_mul_boxGHZ_coeff_lt_two]

end Papers.arxiv_2502_14449
end
end
