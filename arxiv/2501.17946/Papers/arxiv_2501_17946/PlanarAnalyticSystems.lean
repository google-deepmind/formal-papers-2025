module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. García-Saldaña, A. Gasull,
   S. Rebollo-Perdomo, "A new family of integrable differential systems in arbitrary dimension",
   arXiv:2501.17946 (v1), https://arxiv.org/abs/2501.17946v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs
public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Pullback

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2501_17946.PowerHelpers

/-!
# Planar Analytic, Polynomial, and Liénard Integrable Systems

This module formalizes Examples 1, 2, 4, and 5 from Section 3 of `arXiv:2501.17946v1` on
planar autonomous systems constructed via adjugate pullbacks:

1. **Planar Kolmogorov system** (Example 1): pullback of `G(u, v) = (u, 1 - u)` along
   `Φ(x, y) = (x y, x + y^2 / 2)`, yielding local and global `C^ω` complete integrability with
   Darboux first integral `H(x, y) = x y exp(-x - x y - y^2 / 2)`, no finite singularities for `G`,
   a saddle at `0`, and a unique nonzero singularity in the open first quadrant with trace zero and
   positive Jacobian determinant.
2. **Planar nilpotent Hamiltonian system** (Example 2): pullback of `G(u, v) = (1, -2 u)` along
   `Φ(x, y) = (x^2 / 2 + b y^2 / 2, y^2 / 2)`, yielding local `C^ω` and global polynomial complete
   integrability with Hamiltonian `H(x, y) = y^2 / 2 + (x^2 / 2 + b y^2 / 2)^2` attaining a strict
   global minimum at `0`, and a nonzero nilpotent linearization at `0`.
3. **Loud quadratic systems** (Example 4): local `C^ω` complete integrability at `0` for all
   `(α, β, γ)` via `Φ₁(x, y) = (x, y^2 / 2)`, and via a linear reduced system `G₂` along `Φ₂`
   when `β ≠ 0` and `γ - α ≠ 0`.
4. **Analytic Liénard systems** (Example 5): pullback of `G(u, v) = (v, -(g(u) + v f(u)) / 2)`
   along `Φ(x, y) = (x^2, y)` on `Ω = {x | x₀^2 ∈ Ω₀}`, yielding local `C^ω` complete
   integrability at `0` whenever `g, f` are real-analytic near `0` and `g(0) ≠ 0`.

## Main declarations

- **Example 1**: `kolmogorov2DPhi`, `kolmogorov2DG`, `kolmogorov2DField`, `kolmogorov2DI`,
  `kolmogorov2DH`, `adjugate_kolmogorov2DPhi_mulVec`, `det_coordJacobianMatrix_kolmogorov2DPhi`,
  `preservesDimensionOn_kolmogorov2DPhi`, `kolmogorov2DField_locallyCompletelyIntegrableAt_zero`,
  `kolmogorov2DField_firstIntegralOn_univ`, `kolmogorov2DField_completelyIntegrableOn_univ`,
  `kolmogorov2DG_ne_zero`, `kolmogorov2DField_zero_eq_zero`,
  `det_coordJacobianMatrix_kolmogorov2DField_zero`, `kolmogorov2DField_exists_unique_nonzero_eq`,
  `kolmogorov2DField_nonzero_singularity_props`.
- **Example 2**: `ex2Phi`, `ex2G`, `ex2Field`, `ex2I`, `ex2H`, `adjugate_ex2Phi_mulVec`,
  `det_coordJacobianMatrix_ex2Phi`, `ex2Field_locallyCompletelyIntegrableAt_zero`,
  `ex2Field_polynomiallyFirstIntegralOn_univ`, `ex2Field_polynomiallyCompletelyIntegrableOn_univ`,
  `ex2Field_hamiltonian`, `ex2H_eval_zero`, `ex2H_eval_pos_of_ne_zero`,
  `sq_coordJacobianMatrix_ex2Field_zero`, `coordJacobianMatrix_ex2Field_zero_ne_zero`.
- **Example 4**: `loudField`, `loudPhi1`, `loudG1`, `loudPhi2`, `loudG2`,
  `adjugate_loudPhi1_mulVec`, `det_coordJacobianMatrix_loudPhi1`,
  `loudField_locallyCompletelyIntegrableAt_zero`, `adjugate_loudPhi2_mulVec`,
  `det_coordJacobianMatrix_loudPhi2`, `loudField_locallyCompletelyIntegrableAt_zero_linear`.
- **Example 5**: `lienardField`, `lienardPhi`, `lienardG`, `adjugate_lienardPhi_mulVec`,
  `det_coordJacobianMatrix_lienardPhi`, `lienardField_locallyCompletelyIntegrableAt_zero`.

## Source correspondence

From `main.tex`
(Section 3, , `arXiv:2501.17946v1`):
- Example 1 (, lines 510–540): planar Kolmogorov system.
- Example 2 (lines 543–572): planar polynomial Hamiltonian system with nilpotent origin.
- Example 4 (lines 648–686): reversible quadratic Loud systems (quadratic and linear reductions).
- Example 5 (lines 688–710): analytic Liénard systems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17946

open PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Matrix

section Helpers

private lemma analyticAt_coord2 (i : Fin 2) (x : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).analyticAt x

private lemma contDiff_coord2 (i : Fin 2) : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ y i) :=
  contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i

private lemma partialDeriv_coord2 (i j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp only [partialDeriv_coord_self, ↓reduceIte]
  · simp only [partialDeriv_coord_of_ne h, h, ↓reduceIte]

private lemma partialDeriv_pow_two2 {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  have hsq : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := funext fun y ↦ sq (f y)
  rw [hsq, partialDeriv_mul i hf hf]; ring

private lemma partialDeriv_pow_three2 {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 3) x = 3 * f x ^ 2 * partialDeriv i f x := by
  have h : (fun y ↦ f y ^ 3) = fun y ↦ f y * (f y * f y) := funext fun y ↦ by ring
  rw [h, partialDeriv_mul i hf (hf.fun_mul hf), partialDeriv_mul i hf hf]; ring

private lemma partialDeriv_div_const2 (f : (Fin 2 → ℝ) → ℝ) (c : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i (fun y ↦ f y / c) x = partialDeriv i f x / c := by
  have hdiv : (fun y ↦ f y / c) = fun y ↦ c⁻¹ * f y := funext fun y ↦ by ring
  rw [hdiv, partialDeriv_const_mul]; ring

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma analyticOnNhd_fin2 {f0 f1 : (Fin 2 → ℝ) → ℝ}
    (h0 : ∀ x, AnalyticAt ℝ f0 x) (h1 : ∀ x, AnalyticAt ℝ f1 x) :
    AnalyticOnNhd ℝ (fun x ↦ ![f0 x, f1 x]) Set.univ := fun x _ ↦
  AnalyticAt.pi fun i ↦ by fin_cases i <;> [exact h0 x; exact h1 x]

private lemma contDiffOn_fin2 {f0 f1 : (Fin 2 → ℝ) → ℝ}
    (h0 : ContDiff ℝ ⊤ f0) (h1 : ContDiff ℝ ⊤ f1) :
    ContDiffOn ℝ ⊤ (fun x ↦ ![f0 x, f1 x]) Set.univ :=
  contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> [exact h0.contDiffOn; exact h1.contDiffOn]

private lemma grad_eq_of_partialDeriv2 {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {a b : ℝ}
    (h0 : partialDeriv 0 f x = a) (h1 : partialDeriv 1 f x = b) : grad f x = ![a, b] := by
  ext k; rw [grad_apply]; revert k; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩

private lemma isFullMeasureOpenOn_ne_zero_fin2 {f : (Fin 2 → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x, f x ≠ 0) :
    IsFullMeasureOpenOn {x : Fin 2 → ℝ | f x ≠ 0} Set.univ := by
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf x (mem_univ x)).continuousAt
  refine ⟨isOpen_ne.preimage hcont, subset_univ _, ?_⟩
  have hdiff : Set.univ \ {x : Fin 2 → ℝ | f x ≠ 0} = {x ∈ Set.univ | f x = 0} := by ext x; simp
  rw [hdiff]; obtain ⟨x₀, hx₀⟩ := hne
  exact hf.volume_setOf_eq_zero_pi isPreconnected_univ ⟨x₀, mem_univ x₀, hx₀⟩

private lemma preservesDimensionOn_of_det_fin2 {Φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {d : (Fin 2 → ℝ) → ℝ} (hΦ : AnalyticOnNhd ℝ Φ Set.univ)
    (hd_an : AnalyticOnNhd ℝ d Set.univ) (hd_ne : ∃ x, d x ≠ 0)
    (hdet : ∀ x, (coordJacobianMatrix Φ x).det = d x) : PreservesDimensionOn Φ Set.univ :=
  preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_top
    (hΦ.contDiffOn isOpen_univ.uniqueDiffOn) (isFullMeasureOpenOn_ne_zero_fin2 hd_an hd_ne)
    fun x hx ↦ by rw [hdet x]; exact hx

private lemma locallyCompletelyIntegrableAt_zero_univ_fin2
    {F Φ G : (Fin 2 → ℝ) → Fin 2 → ℝ} {d : (Fin 2 → ℝ) → ℝ}
    (hΦ0 : Φ 0 = 0) (hG0 : G 0 ≠ 0)
    (hΦ : AnalyticOnNhd ℝ Φ Set.univ) (hG : ContDiffOn ℝ ⊤ G Set.univ)
    (hd_an : AnalyticOnNhd ℝ d Set.univ) (hd_ne : ∃ x, d x ≠ 0)
    (hdet : ∀ x, (coordJacobianMatrix Φ x).det = d x)
    (hadj : ∀ x, (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x) = F x) :
    IsLocallyCompletelyIntegrableAt ⊤ F 0 :=
  isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero (R := fun _ ↦ (1 : ℝ)) le_top
    isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0) hΦ0 hG0 hG
    (hΦ.contDiffOn isOpen_univ.uniqueDiffOn) (isFullMeasureOpenOn_ne_zero_fin2 hd_an hd_ne)
    (fun x hx ↦ by rw [hdet x]; exact hx)
    (fun x _ ↦ by simpa only [one_smul] using (hadj x).symm)

private lemma adjugate_two_mulVec_of_ite
    {Φ G F : (Fin 2 → ℝ) → Fin 2 → ℝ} {d00 d01 d10 d11 : (Fin 2 → ℝ) → ℝ}
    (h0 : ∀ j x, partialDeriv j (fun y ↦ Φ y 0) x = if j = 0 then d00 x else d01 x)
    (h1 : ∀ j x, partialDeriv j (fun y ↦ Φ y 1) x = if j = 0 then d10 x else d11 x)
    (hc : ∀ x, d11 x * G (Φ x) 0 - d01 x * G (Φ x) 1 = F x 0 ∧
      -(d10 x * G (Φ x) 0) + d00 x * G (Φ x) 1 = F x 1) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x) = F x := by
  rw [adjugate_coordJacobianMatrix_two_mulVec, h0 0 x, h0 1 x, h1 0 x, h1 1 x]
  simp only [↓reduceIte, fin2_one_ne_zero]; ext i; revert i; rw [Fin.forall_fin_two]; exact hc x

private lemma det_two_of_ite
    {Φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {d00 d01 d10 d11 : (Fin 2 → ℝ) → ℝ}
    (h0 : ∀ j x, partialDeriv j (fun y ↦ Φ y 0) x = if j = 0 then d00 x else d01 x)
    (h1 : ∀ j x, partialDeriv j (fun y ↦ Φ y 1) x = if j = 0 then d10 x else d11 x)
    (x : Fin 2 → ℝ) : (coordJacobianMatrix Φ x).det = d00 x * d11 x - d01 x * d10 x := by
  rw [Matrix.det_fin_two, coordJacobianMatrix_apply, coordJacobianMatrix_apply,
    coordJacobianMatrix_apply, coordJacobianMatrix_apply, h0 0 x, h0 1 x, h1 0 x, h1 1 x]
  simp only [↓reduceIte, fin2_one_ne_zero]

end Helpers

/-! ### Example 1: Planar Kolmogorov system -/

section Example1

/-- Polynomial pullback map `Φ(x, y) = (x y, x + y^2 / 2)` for Example 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kolmogorov2DPhi (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * x 1, x 0 + x 1 ^ 2 / 2]
theorem kolmogorov2DPhi_def (x : Fin 2 → ℝ) :
    kolmogorov2DPhi x = ![x 0 * x 1, x 0 + x 1 ^ 2 / 2] := rfl
@[simp, grind =] theorem kolmogorov2DPhi_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    kolmogorov2DPhi x i = ![x 0 * x 1, x 0 + x 1 ^ 2 / 2] i := rfl

/-- Reduced vector field `G(u, v) = (u, 1 - u)` for Example 1. -/
@[expose, nolint defsWithUnderscore]
def kolmogorov2DG (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 0, 1 - u 0]
theorem kolmogorov2DG_def (u : Fin 2 → ℝ) : kolmogorov2DG u = ![u 0, 1 - u 0] := rfl
@[simp, grind =] theorem kolmogorov2DG_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    kolmogorov2DG u i = ![u 0, 1 - u 0] i := rfl

/-- Planar Kolmogorov vector field `(x(-1 + x y + y^2), y(1 - x - x y))` for Example 1. -/
@[expose, nolint defsWithUnderscore] def kolmogorov2DField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (-1 + x 0 * x 1 + x 1 ^ 2), x 1 * (1 - x 0 - x 0 * x 1)]
theorem kolmogorov2DField_def (x : Fin 2 → ℝ) :
    kolmogorov2DField x = ![x 0 * (-1 + x 0 * x 1 + x 1 ^ 2), x 1 * (1 - x 0 - x 0 * x 1)] := rfl
@[simp, grind =] theorem kolmogorov2DField_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    kolmogorov2DField x i =
      ![x 0 * (-1 + x 0 * x 1 + x 1 ^ 2), x 1 * (1 - x 0 - x 0 * x 1)] i := rfl

/-- Analytic Darboux first integral `I(u, v) = u exp(-u - v)` of `kolmogorov2DG`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kolmogorov2DI (u : Fin 2 → ℝ) : ℝ := u 0 * Real.exp (-u 0 - u 1)
theorem kolmogorov2DI_def (u : Fin 2 → ℝ) :
    kolmogorov2DI u = u 0 * Real.exp (-u 0 - u 1) := rfl
@[simp, grind =] theorem kolmogorov2DI_apply (u : Fin 2 → ℝ) :
    kolmogorov2DI u = u 0 * Real.exp (-u 0 - u 1) := rfl

/-- Analytic Darboux first integral `H(x, y) = x y exp(-x - x y - y^2 / 2)` of
`kolmogorov2DField`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kolmogorov2DH (x : Fin 2 → ℝ) : ℝ :=
  x 0 * x 1 * Real.exp (-x 0 - x 0 * x 1 - x 1 ^ 2 / 2)
theorem kolmogorov2DH_def (x : Fin 2 → ℝ) :
    kolmogorov2DH x = x 0 * x 1 * Real.exp (-x 0 - x 0 * x 1 - x 1 ^ 2 / 2) := rfl
@[simp, grind =] theorem kolmogorov2DH_apply (x : Fin 2 → ℝ) :
    kolmogorov2DH x = x 0 * x 1 * Real.exp (-x 0 - x 0 * x 1 - x 1 ^ 2 / 2) := rfl

private lemma partialDeriv_kolmogorov2DPhi_0 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov2DPhi y 0) x = if j = 0 then x 1 else x 0 := by
  have hfun : (fun y ↦ kolmogorov2DPhi y 0) = fun y ↦ y 0 * y 1 := rfl
  rw [hfun, partialDeriv_mul j (by fun_prop) (by fun_prop)]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

private lemma partialDeriv_kolmogorov2DPhi_1 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov2DPhi y 1) x = if j = 0 then 1 else x 1 := by
  have hfun : (fun y ↦ kolmogorov2DPhi y 1) = fun y ↦ y 0 + y 1 ^ 2 / 2 := rfl
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_div_const2,
    partialDeriv_pow_two2 j (by fun_prop)]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

/-- Exact adjugate pullback identity for Example 1. -/
theorem adjugate_kolmogorov2DPhi_mulVec (x : Fin 2 → ℝ) :
    (coordJacobianMatrix kolmogorov2DPhi x).adjugate *ᵥ kolmogorov2DG (kolmogorov2DPhi x) =
      kolmogorov2DField x :=
  adjugate_two_mulVec_of_ite partialDeriv_kolmogorov2DPhi_0 partialDeriv_kolmogorov2DPhi_1
    (fun y ↦ by simp; constructor <;> ring) x

/-- Explicit Jacobian determinant `det(D(kolmogorov2DPhi)(x)) = x 1 ^ 2 - x 0` for Example 1. -/
theorem det_coordJacobianMatrix_kolmogorov2DPhi (x : Fin 2 → ℝ) :
    (coordJacobianMatrix kolmogorov2DPhi x).det = x 1 ^ 2 - x 0 := by
  rw [det_two_of_ite partialDeriv_kolmogorov2DPhi_0 partialDeriv_kolmogorov2DPhi_1]; ring

private lemma analyticOnNhd_kolmogorov2DPhi : AnalyticOnNhd ℝ kolmogorov2DPhi Set.univ :=
  analyticOnNhd_fin2 (fun x ↦ (analyticAt_coord2 0 x).mul (analyticAt_coord2 1 x))
    fun x ↦ (analyticAt_coord2 0 x).add
      (((analyticAt_coord2 1 x).pow 2).div analyticAt_const (by norm_num))

private lemma analyticOnNhd_det_kolmogorov2DPhi :
    AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ ↦ x 1 ^ 2 - x 0) Set.univ :=
  fun x _ ↦ ((analyticAt_coord2 1 x).pow 2).sub (analyticAt_coord2 0 x)

/-- The map `kolmogorov2DPhi` preserves dimension on `Set.univ`. -/
theorem preservesDimensionOn_kolmogorov2DPhi : PreservesDimensionOn kolmogorov2DPhi Set.univ :=
  preservesDimensionOn_of_det_fin2 analyticOnNhd_kolmogorov2DPhi
    analyticOnNhd_det_kolmogorov2DPhi ⟨![1, 0], by norm_num⟩
    det_coordJacobianMatrix_kolmogorov2DPhi

/-- Local `C^ω` complete integrability at `0` of `kolmogorov2DField`. -/
theorem kolmogorov2DField_locallyCompletelyIntegrableAt_zero :
    IsLocallyCompletelyIntegrableAt ⊤ kolmogorov2DField 0 :=
  locallyCompletelyIntegrableAt_zero_univ_fin2 (by ext i; fin_cases i <;> simp)
    (fun h ↦ by have h1 := congrFun h 1; simp at h1) analyticOnNhd_kolmogorov2DPhi
    (contDiffOn_fin2 (contDiff_coord2 0) (contDiff_const.sub (contDiff_coord2 0)))
    analyticOnNhd_det_kolmogorov2DPhi ⟨![1, 0], by norm_num⟩
    det_coordJacobianMatrix_kolmogorov2DPhi adjugate_kolmogorov2DPhi_mulVec

private lemma grad_kolmogorov2DI (u : Fin 2 → ℝ) :
    grad kolmogorov2DI u =
      ![(1 - u 0) * Real.exp (-u 0 - u 1), -u 0 * Real.exp (-u 0 - u 1)] := by
  have hfun : kolmogorov2DI = fun v : Fin 2 → ℝ ↦ v 0 * Real.exp (-v 0 - v 1) := rfl
  rw [hfun]; refine grad_eq_of_partialDeriv2 ?_ ?_
  · rw [partialDeriv_mul 0 (by fun_prop) (by fun_prop), partialDeriv_exp_comp 0 (by fun_prop),
      partialDeriv_sub 0 (by fun_prop) (by fun_prop), partialDeriv_neg,
      partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero.symm]; ring
  · rw [partialDeriv_mul 1 (by fun_prop) (by fun_prop), partialDeriv_exp_comp 1 (by fun_prop),
      partialDeriv_sub 1 (by fun_prop) (by fun_prop), partialDeriv_neg,
      partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero]; ring

private lemma grad_kolmogorov2DI_ne_zero (u : Fin 2 → ℝ) : grad kolmogorov2DI u ≠ 0 := by
  intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
  rw [grad_kolmogorov2DI] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_eq_zero,
    Real.exp_ne_zero, or_false] at h0 h1
  linarith

private lemma kolmogorov2D_reduced_firstIntegralOn_univ :
    IsFirstIntegralOn ⊤ kolmogorov2DG kolmogorov2DI Set.univ := by
  rw [isFirstIntegralOn_pi_iff]
  have hcont : ContDiffOn ℝ ⊤ kolmogorov2DI Set.univ :=
    ((contDiff_coord2 0).mul
      (Real.contDiff_exp.comp ((contDiff_coord2 0).neg.sub (contDiff_coord2 1)))).contDiffOn
  refine ⟨le_top, hcont, isLocallyNonconstantOn_of_grad_ne_zero_dense subset_closure
    fun u _ ↦ grad_kolmogorov2DI_ne_zero u, fun u _ ↦ ?_⟩
  simp only [grad_kolmogorov2DI, kolmogorov2DG_def, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Global `C^ω` first integral `kolmogorov2DH` of `kolmogorov2DField` on `Set.univ`. -/
theorem kolmogorov2DField_firstIntegralOn_univ :
    IsFirstIntegralOn ⊤ kolmogorov2DField kolmogorov2DH Set.univ := by
  have heq : kolmogorov2DI ∘ kolmogorov2DPhi = kolmogorov2DH := by
    ext x
    simp only [Function.comp_apply, kolmogorov2DI_apply, kolmogorov2DPhi_def, kolmogorov2DH_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(x 0 * x 1) - (x 0 + x 1 ^ 2 / 2) = -x 0 - x 0 * x 1 - x 1 ^ 2 / 2 by ring]
  rw [← heq]
  exact isFirstIntegralOn_comp_adjugate (R := fun _ ↦ (1 : ℝ)) isOpen_univ isOpen_univ
    kolmogorov2D_reduced_firstIntegralOn_univ
    (analyticOnNhd_kolmogorov2DPhi.contDiffOn isOpen_univ.uniqueDiffOn)
    preservesDimensionOn_kolmogorov2DPhi (mapsTo_univ _ _)
    fun x _ ↦ by simpa only [one_smul] using (adjugate_kolmogorov2DPhi_mulVec x).symm

/-- Global `C^ω` complete integrability of `kolmogorov2DField` on `Set.univ`. -/
theorem kolmogorov2DField_completelyIntegrableOn_univ :
    IsCompletelyIntegrableOn ⊤ kolmogorov2DField Set.univ := by
  have hG : IsCompletelyIntegrableOn ⊤ kolmogorov2DG Set.univ :=
    isCompletelyIntegrableOn_fin_two_iff.mpr ⟨kolmogorov2DI,
      kolmogorov2D_reduced_firstIntegralOn_univ, Set.univ, isFullMeasureOpenOn_self isOpen_univ,
      fun u _ ↦ grad_kolmogorov2DI_ne_zero u⟩
  exact isCompletelyIntegrableOn_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) le_top isOpen_univ
    isOpen_univ hG analyticOnNhd_kolmogorov2DPhi preservesDimensionOn_kolmogorov2DPhi
    (mapsTo_univ _ _)
    fun x _ ↦ by simpa only [one_smul] using (adjugate_kolmogorov2DPhi_mulVec x).symm

/-- The reduced vector field `kolmogorov2DG` has no finite singularities. -/
theorem kolmogorov2DG_ne_zero : ∀ u, kolmogorov2DG u ≠ 0 := by
  intro u h; have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [kolmogorov2DG_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  linarith

/-- The origin `0` is a singular point of `kolmogorov2DField`. -/
theorem kolmogorov2DField_zero_eq_zero : kolmogorov2DField 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma partialDeriv_kolmogorov2DField_0 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov2DField y 0) x =
      if j = 0 then -1 + 2 * x 0 * x 1 + x 1 ^ 2 else x 0 ^ 2 + 2 * x 0 * x 1 := by
  have hfun : (fun y ↦ kolmogorov2DField y 0) = fun y ↦ y 0 * (-1 + y 0 * y 1 + y 1 ^ 2) := rfl
  rw [hfun, partialDeriv_mul j (by fun_prop) (by fun_prop),
    partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_const,
    partialDeriv_mul j (by fun_prop) (by fun_prop), partialDeriv_pow_two2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

private lemma partialDeriv_kolmogorov2DField_1 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov2DField y 1) x =
      if j = 0 then -x 1 - x 1 ^ 2 else 1 - x 0 - 2 * x 0 * x 1 := by
  have hfun : (fun y ↦ kolmogorov2DField y 1) = fun y ↦ y 1 * (1 - y 0 - y 0 * y 1) := rfl
  rw [hfun, partialDeriv_mul j (by fun_prop) (by fun_prop),
    partialDeriv_sub j (by fun_prop) (by fun_prop),
    partialDeriv_sub j (by fun_prop) (by fun_prop), partialDeriv_const,
    partialDeriv_mul j (by fun_prop) (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

/-- The linearization of `kolmogorov2DField` at `0` has determinant `-1` (saddle). -/
theorem det_coordJacobianMatrix_kolmogorov2DField_zero :
    (coordJacobianMatrix kolmogorov2DField 0).det = -1 := by
  rw [det_two_of_ite partialDeriv_kolmogorov2DField_0 partialDeriv_kolmogorov2DField_1]; norm_num

private lemma kolmogorov2DField_nonzero_eq_chars {p : Fin 2 → ℝ}
    (hp : p ≠ 0) (hFp : kolmogorov2DField p = 0) :
    p 0 = p 1 ^ 2 ∧ p 1 ^ 3 + p 1 ^ 2 - 1 = 0 ∧ 0 < p 1 := by
  have h0 := congrFun hFp 0; have h1 := congrFun hFp 1
  simp only [kolmogorov2DField_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
    mul_eq_zero] at h0 h1
  have hp0 : p 0 ≠ 0 := fun hz ↦ h1.elim
    (fun _ ↦ hp (by ext i; fin_cases i <;> assumption))
    (fun h1f ↦ by rw [hz] at h1f; norm_num at h1f)
  have hp1 : p 1 ≠ 0 := fun hz ↦ h0.elim hp0 (fun h0f ↦ by rw [hz] at h0f; norm_num at h0f)
  have hx : p 0 = p 1 ^ 2 := by linarith [h0.resolve_left hp0, h1.resolve_left hp1]
  have hpoly : p 1 ^ 3 + p 1 ^ 2 - 1 = 0 := by rw [hx] at h1; linarith [h1.resolve_left hp1]
  have hpos : 0 < p 1 := by
    by_contra hle; push Not at hle
    by_cases hle1 : p 1 ≤ -1
    · have hmul : p 1 ^ 2 * (p 1 + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    · have hgt1 : -1 < p 1 := lt_of_not_ge hle1
      have hsq : p 1 ^ 2 < 1 := by nlinarith
      have hmul : p 1 ^ 2 * (p 1 + 1) < 1 := by nlinarith
      linarith
  exact ⟨hx, hpoly, hpos⟩

/-- Every nonzero singularity `p` of `kolmogorov2DField` lies in the open first quadrant, has
trace-free linearization, and has strictly positive Jacobian determinant. -/
theorem kolmogorov2DField_nonzero_singularity_props {p : Fin 2 → ℝ}
    (hp : p ≠ 0) (hFp : kolmogorov2DField p = 0) :
    0 < p 0 ∧ 0 < p 1 ∧ Matrix.trace (coordJacobianMatrix kolmogorov2DField p) = 0 ∧
      0 < (coordJacobianMatrix kolmogorov2DField p).det := by
  obtain ⟨hx, hpoly, hy_pos⟩ := kolmogorov2DField_nonzero_eq_chars hp hFp
  have hx_pos : 0 < p 0 := by rw [hx]; exact sq_pos_of_pos hy_pos
  have h00 : partialDeriv 0 (fun y ↦ kolmogorov2DField y 0) p = p 0 * p 1 := by
    rw [partialDeriv_kolmogorov2DField_0, ite_eq_left rfl, hx]; linarith
  have h11 : partialDeriv 1 (fun y ↦ kolmogorov2DField y 1) p = -(p 0 * p 1) := by
    rw [partialDeriv_kolmogorov2DField_1, ite_eq_right fin2_one_ne_zero, hx]; linarith
  have htrace : Matrix.trace (coordJacobianMatrix kolmogorov2DField p) = 0 := by
    rw [Matrix.trace_fin_two, coordJacobianMatrix_apply, coordJacobianMatrix_apply, h00, h11]; ring
  have hdet_eq : (coordJacobianMatrix kolmogorov2DField p).det =
      p 0 * p 1 * (2 * p 1 + 3 * p 1 ^ 2) := by
    rw [Matrix.det_fin_two, coordJacobianMatrix_apply, coordJacobianMatrix_apply,
      coordJacobianMatrix_apply, coordJacobianMatrix_apply, h00, h11]
    simp only [partialDeriv_kolmogorov2DField_0, partialDeriv_kolmogorov2DField_1, ↓reduceIte,
      fin2_one_ne_zero]
    rw [hx]; ring
  have hdet_pos : 0 < (coordJacobianMatrix kolmogorov2DField p).det := by
    rw [hdet_eq]; exact mul_pos (mul_pos hx_pos hy_pos) (by nlinarith)
  exact ⟨hx_pos, hy_pos, htrace, hdet_pos⟩

/-- `kolmogorov2DField` has a unique nonzero singularity in `ℝ²`. -/
theorem kolmogorov2DField_exists_unique_nonzero_eq :
    ∃! p : Fin 2 → ℝ, p ≠ 0 ∧ kolmogorov2DField p = 0 := by
  have hivt : (0 : ℝ) ∈ (fun y : ℝ ↦ y ^ 3 + y ^ 2 - 1) '' Icc 0 1 :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (by fun_prop : Continuous fun y : ℝ ↦ y ^ 3 + y ^ 2 - 1).continuousOn (by norm_num)
  obtain ⟨y, _, hy⟩ := hivt
  have hy_ne : y ≠ 0 := fun hz ↦ by rw [hz] at hy; norm_num at hy
  let p : Fin 2 → ℝ := ![y ^ 2, y]
  have hp_ne : p ≠ 0 := fun h ↦ hy_ne (by simpa [p] using congrFun h 1)
  have hp_eq : kolmogorov2DField p = 0 := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [kolmogorov2DField_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    exact ⟨by linear_combination (y ^ 2) * hy, by linear_combination (-y) * hy⟩
  refine ⟨p, ⟨hp_ne, hp_eq⟩, ?_⟩
  rintro q ⟨hq_ne, hq_eq⟩
  obtain ⟨hqx, hqpoly, hqpos⟩ := kolmogorov2DField_nonzero_eq_chars hq_ne hq_eq
  obtain ⟨_, hppoly, hppos⟩ := kolmogorov2DField_nonzero_eq_chars hp_ne hp_eq
  have hdiff : (q 1 - p 1) * (q 1 ^ 2 + q 1 * p 1 + p 1 ^ 2 + q 1 + p 1) = 0 := by
    linear_combination hqpoly - hppoly
  have hpos_sum : 0 < q 1 ^ 2 + q 1 * p 1 + p 1 ^ 2 + q 1 + p 1 := by nlinarith
  have hy_eq : q 1 = p 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos_sum.ne')
  ext i; revert i; rw [Fin.forall_fin_two]
  exact ⟨by rw [hqx, hy_eq]; rfl, hy_eq⟩

end Example1

/-! ### Example 2: Planar nilpotent Hamiltonian system -/

section Example2

/-- Polynomial pullback map `Φ(x, y) = (x^2 / 2 + b y^2 / 2, y^2 / 2)` for Example 2. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex2Phi (b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 / 2 + b * x 1 ^ 2 / 2, x 1 ^ 2 / 2]
theorem ex2Phi_def (b : ℝ) (x : Fin 2 → ℝ) :
    ex2Phi b x = ![x 0 ^ 2 / 2 + b * x 1 ^ 2 / 2, x 1 ^ 2 / 2] := rfl
@[simp, grind =] theorem ex2Phi_apply (b : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex2Phi b x i = ![x 0 ^ 2 / 2 + b * x 1 ^ 2 / 2, x 1 ^ 2 / 2] i := rfl

/-- Reduced vector field `G(u, v) = (1, -2 u)` for Example 2. -/
@[expose, nolint defsWithUnderscore] def ex2G (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, -2 * u 0]
theorem ex2G_def (u : Fin 2 → ℝ) : ex2G u = ![1, -2 * u 0] := rfl
@[simp, grind =] theorem ex2G_apply (u : Fin 2 → ℝ) (i : Fin 2) : ex2G u i = ![1, -2 * u 0] i := rfl

/-- Planar polynomial vector field `(y + b x^2 y + b^2 y^3, -x^3 - b x y^2)` for Example 2. -/
@[expose, nolint defsWithUnderscore] def ex2Field (b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1 + b * x 0 ^ 2 * x 1 + b ^ 2 * x 1 ^ 3, -(x 0 ^ 3) - b * x 0 * x 1 ^ 2]
theorem ex2Field_def (b : ℝ) (x : Fin 2 → ℝ) :
    ex2Field b x =
      ![x 1 + b * x 0 ^ 2 * x 1 + b ^ 2 * x 1 ^ 3, -(x 0 ^ 3) - b * x 0 * x 1 ^ 2] := rfl
@[simp, grind =] theorem ex2Field_apply (b : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex2Field b x i =
      ![x 1 + b * x 0 ^ 2 * x 1 + b ^ 2 * x 1 ^ 3, -(x 0 ^ 3) - b * x 0 * x 1 ^ 2] i := rfl

/-- Polynomial first integral `I(u, v) = v + u^2` of the reduced system in Example 2. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex2I : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2
theorem ex2I_def : ex2I = MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 := rfl
@[simp, grind =] theorem eval_ex2I (u : Fin 2 → ℝ) :
    MvPolynomial.eval u ex2I = u 1 + u 0 ^ 2 := by simp [ex2I_def]

/-- Polynomial Hamiltonian `H(x, y) = y^2 / 2 + (x^2 / 2 + b y^2 / 2)^2` for Example 2. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex2H (b : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1 ^ 2 +
    (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (b / 2) * MvPolynomial.X 1 ^ 2) ^ 2
theorem ex2H_def (b : ℝ) :
    ex2H b = MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1 ^ 2 +
      (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (b / 2) * MvPolynomial.X 1 ^ 2) ^ 2 := rfl
@[simp, grind =] theorem eval_ex2H (b : ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (ex2H b) = x 1 ^ 2 / 2 + (x 0 ^ 2 / 2 + b * x 1 ^ 2 / 2) ^ 2 := by
  simp [ex2H_def]; ring

private lemma partialDeriv_ex2Phi_0 (b : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex2Phi b y 0) x = if j = 0 then x 0 else b * x 1 := by
  have hfun : (fun y ↦ ex2Phi b y 0) = fun y ↦ y 0 ^ 2 / 2 + b * (y 1 ^ 2 / 2) :=
    funext fun y ↦ by simp only [ex2Phi_apply, Matrix.cons_val_zero]; ring
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_const_mul,
    partialDeriv_div_const2, partialDeriv_div_const2, partialDeriv_pow_two2 j (by fun_prop),
    partialDeriv_pow_two2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

private lemma partialDeriv_ex2Phi_1 (b : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex2Phi b y 1) x = if j = 0 then 0 else x 1 := by
  have hfun : (fun y ↦ ex2Phi b y 1) = fun y ↦ y 1 ^ 2 / 2 := rfl
  rw [hfun, partialDeriv_div_const2, partialDeriv_pow_two2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

/-- Exact adjugate pullback identity for Example 2. -/
theorem adjugate_ex2Phi_mulVec (b : ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex2Phi b) x).adjugate *ᵥ ex2G (ex2Phi b x) = ex2Field b x :=
  adjugate_two_mulVec_of_ite (partialDeriv_ex2Phi_0 b) (partialDeriv_ex2Phi_1 b)
    (fun y ↦ by simp; constructor <;> ring) x

/-- Explicit Jacobian determinant `det(D(ex2Phi b)(x)) = x 0 * x 1` for Example 2. -/
theorem det_coordJacobianMatrix_ex2Phi (b : ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex2Phi b) x).det = x 0 * x 1 := by
  rw [det_two_of_ite (partialDeriv_ex2Phi_0 b) (partialDeriv_ex2Phi_1 b)]; ring

/-- Local `C^ω` complete integrability at `0` of `ex2Field b`. -/
theorem ex2Field_locallyCompletelyIntegrableAt_zero (b : ℝ) :
    IsLocallyCompletelyIntegrableAt ⊤ (ex2Field b) 0 :=
  locallyCompletelyIntegrableAt_zero_univ_fin2 (by ext i; fin_cases i <;> simp)
    (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    (analyticOnNhd_fin2
      (fun x ↦ (((analyticAt_coord2 0 x).pow 2).div analyticAt_const (by norm_num)).add
        ((analyticAt_const.mul ((analyticAt_coord2 1 x).pow 2)).div analyticAt_const
          (by norm_num)))
      fun x ↦ ((analyticAt_coord2 1 x).pow 2).div analyticAt_const (by norm_num))
    (contDiffOn_fin2 contDiff_const (contDiff_const.mul (contDiff_coord2 0)))
    (fun x _ ↦ (analyticAt_coord2 0 x).mul (analyticAt_coord2 1 x)) ⟨![1, 1], by norm_num⟩
    (det_coordJacobianMatrix_ex2Phi b) (adjugate_ex2Phi_mulVec b)

private lemma partialDeriv_ex2H (b : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ MvPolynomial.eval y (ex2H b)) x =
      if j = 0 then x 0 ^ 3 + b * x 0 * x 1 ^ 2
      else x 1 + b * x 0 ^ 2 * x 1 + b ^ 2 * x 1 ^ 3 := by
  have hfun : (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (ex2H b)) =
      fun y ↦ y 1 ^ 2 / 2 + (y 0 ^ 2 / 2 + b * (y 1 ^ 2 / 2)) ^ 2 :=
    funext fun y ↦ by rw [eval_ex2H]; ring
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_div_const2,
    partialDeriv_pow_two2 j (by fun_prop), partialDeriv_pow_two2 j (by fun_prop),
    partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_const_mul,
    partialDeriv_div_const2, partialDeriv_div_const2, partialDeriv_pow_two2 j (by fun_prop),
    partialDeriv_pow_two2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

private lemma grad_ex2H (b : ℝ) (x : Fin 2 → ℝ) :
    grad (fun y ↦ MvPolynomial.eval y (ex2H b)) x =
      ![x 0 ^ 3 + b * x 0 * x 1 ^ 2, x 1 + b * x 0 ^ 2 * x 1 + b ^ 2 * x 1 ^ 3] :=
  grad_eq_of_partialDeriv2 (by rw [partialDeriv_ex2H, ite_eq_left rfl])
    (by rw [partialDeriv_ex2H, ite_eq_right fin2_one_ne_zero])

private lemma grad_ex2H_ne_zero_of_coord_zero_ne_zero (b : ℝ) {x : Fin 2 → ℝ} (hx : x 0 ≠ 0) :
    grad (fun y ↦ MvPolynomial.eval y (ex2H b)) x ≠ 0 := by
  intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
  rw [grad_ex2H] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hq : x 0 ^ 2 + b * x 1 ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : x 0 * (x 0 ^ 2 + b * x 1 ^ 2) = 0)).resolve_left hx
  have hy : x 1 = 0 := by
    have hfac1 : x 1 + b * x 1 * (x 0 ^ 2 + b * x 1 ^ 2) = 0 := by linarith
    rwa [hq, mul_zero, add_zero] at hfac1
  rw [hy] at hq; norm_num at hq; exact hx hq

private lemma isFullMeasureOpenOn_coord_zero_ne_zero_fin2 :
    IsFullMeasureOpenOn {x : Fin 2 → ℝ | x 0 ≠ 0} Set.univ :=
  isFullMeasureOpenOn_ne_zero_fin2 (fun x _ ↦ analyticAt_coord2 0 x) ⟨![1, 0], by norm_num⟩

/-- `ex2H b` is a global polynomial first integral of `ex2Field b` on `Set.univ`. -/
theorem ex2Field_polynomiallyFirstIntegralOn_univ (b : ℝ) :
    IsPolynomiallyFirstIntegralOn (ex2Field b) (ex2H b) Set.univ := by
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ
    isFullMeasureOpenOn_coord_zero_ne_zero_fin2
    (fun _ hx ↦ grad_ex2H_ne_zero_of_coord_zero_ne_zero b hx) fun x _ ↦ ?_
  simp only [grad_ex2H, ex2Field_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Global polynomial complete integrability of `ex2Field b` on `Set.univ`. -/
theorem ex2Field_polynomiallyCompletelyIntegrableOn_univ (b : ℝ) :
    IsPolynomiallyCompletelyIntegrableOn (ex2Field b) Set.univ := by
  refine ⟨fun _ ↦ ex2H b, fun _ ↦ ex2Field_polynomiallyFirstIntegralOn_univ b, ?_⟩
  rw [isFunctionallyIndependentOn_pi_fin_one_iff]
  exact ⟨{x : Fin 2 → ℝ | x 0 ≠ 0}, isFullMeasureOpenOn_coord_zero_ne_zero_fin2,
    fun x hx ↦ grad_ex2H_ne_zero_of_coord_zero_ne_zero b hx⟩

/-- `ex2Field b` is the canonical planar Hamiltonian vector field associated to `ex2H b`. -/
theorem ex2Field_hamiltonian (b : ℝ) (x : Fin 2 → ℝ) :
    ex2Field b x =
      ![partialDeriv 1 (fun y ↦ MvPolynomial.eval y (ex2H b)) x,
        -partialDeriv 0 (fun y ↦ MvPolynomial.eval y (ex2H b)) x] := by
  rw [partialDeriv_ex2H b 1 x, partialDeriv_ex2H b 0 x, ite_eq_left rfl,
    ite_eq_right fin2_one_ne_zero]
  ext i; revert i; rw [Fin.forall_fin_two]
  simp only [ex2Field_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨trivial, by ring⟩

/-- The Hamiltonian `ex2H b` vanishes at `0`. -/
theorem ex2H_eval_zero (b : ℝ) : MvPolynomial.eval 0 (ex2H b) = 0 := by rw [eval_ex2H]; norm_num

/-- The Hamiltonian `ex2H b` attains a strict global minimum at `0`. -/
theorem ex2H_eval_pos_of_ne_zero (b : ℝ) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < MvPolynomial.eval x (ex2H b) := by
  rw [eval_ex2H]
  have h1 : 0 ≤ x 1 ^ 2 / 2 := by positivity
  have h2 : 0 ≤ (x 0 ^ 2 / 2 + b * x 1 ^ 2 / 2) ^ 2 := sq_nonneg _
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with heq | hpos
  · exfalso
    have hz1 : x 1 ^ 2 / 2 = 0 := by linarith
    have hz2 : (x 0 ^ 2 / 2 + b * x 1 ^ 2 / 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hx1] at hz2; norm_num at hz2
    exact hx (by ext i; fin_cases i <;> assumption)
  · exact hpos

private lemma partialDeriv_ex2Field_0_zero (b : ℝ) (j : Fin 2) :
    partialDeriv j (fun y ↦ ex2Field b y 0) 0 = if j = 0 then 0 else 1 := by
  have hfun : (fun y ↦ ex2Field b y 0) =
      fun y ↦ y 1 + b * (y 0 ^ 2 * y 1) + b ^ 2 * y 1 ^ 3 := by
    ext y; simp only [ex2Field_apply, Matrix.cons_val_zero]; ring
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_const_mul,
    partialDeriv_const_mul, partialDeriv_mul j (by fun_prop) (by fun_prop),
    partialDeriv_pow_two2 j (by fun_prop), partialDeriv_pow_three2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> norm_num

private lemma partialDeriv_ex2Field_1_zero (b : ℝ) (j : Fin 2) :
    partialDeriv j (fun y ↦ ex2Field b y 1) 0 = 0 := by
  have hfun : (fun y ↦ ex2Field b y 1) = fun y ↦ -(y 0 ^ 3) - b * (y 0 * y 1 ^ 2) := by
    ext y; simp only [ex2Field_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  rw [hfun, partialDeriv_sub j (by fun_prop) (by fun_prop), partialDeriv_neg,
    partialDeriv_const_mul, partialDeriv_pow_three2 j (by fun_prop),
    partialDeriv_mul j (by fun_prop) (by fun_prop), partialDeriv_pow_two2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> norm_num

/-- The linearization of `ex2Field b` at `0` has square zero (nilpotent singularity). -/
theorem sq_coordJacobianMatrix_ex2Field_zero (b : ℝ) :
    (coordJacobianMatrix (ex2Field b) 0) ^ 2 = 0 := by
  rw [sq]; ext i j; revert i j
  rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, coordJacobianMatrix_apply,
      partialDeriv_ex2Field_0_zero, partialDeriv_ex2Field_1_zero, ↓reduceIte,
      fin2_one_ne_zero, Matrix.zero_apply]; norm_num)

/-- The linearization of `ex2Field b` at `0` is nonzero. -/
theorem coordJacobianMatrix_ex2Field_zero_ne_zero (b : ℝ) :
    coordJacobianMatrix (ex2Field b) 0 ≠ 0 := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  simp only [coordJacobianMatrix_apply, partialDeriv_ex2Field_0_zero, Matrix.zero_apply] at h01
  norm_num at h01

end Example2

/-! ### Example 4: Loud quadratic systems -/

section Example4

/-- Reversible quadratic Loud vector field `(y + α x y, -x + β x^2 + γ y^2)` for Example 4. -/
@[expose, nolint defsWithUnderscore] def loudField (α β γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1 + α * x 0 * x 1, -x 0 + β * x 0 ^ 2 + γ * x 1 ^ 2]
theorem loudField_def (α β γ : ℝ) (x : Fin 2 → ℝ) :
    loudField α β γ x = ![x 1 + α * x 0 * x 1, -x 0 + β * x 0 ^ 2 + γ * x 1 ^ 2] := rfl
@[simp, grind =] theorem loudField_apply (α β γ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    loudField α β γ x i = ![x 1 + α * x 0 * x 1, -x 0 + β * x 0 ^ 2 + γ * x 1 ^ 2] i := rfl

/-- First pullback map `Φ₁(x, y) = (x, y^2 / 2)` for Example 4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def loudPhi1 (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, x 1 ^ 2 / 2]
theorem loudPhi1_def (x : Fin 2 → ℝ) : loudPhi1 x = ![x 0, x 1 ^ 2 / 2] := rfl
@[simp, grind =] theorem loudPhi1_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    loudPhi1 x i = ![x 0, x 1 ^ 2 / 2] i := rfl

/-- Quadratic reduced vector field `G₁(u, v) = (1 + α u, -u + β u^2 + 2 γ v)` for Example 4. -/
@[expose, nolint defsWithUnderscore] def loudG1 (α β γ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 + α * u 0, -u 0 + β * u 0 ^ 2 + 2 * γ * u 1]
theorem loudG1_def (α β γ : ℝ) (u : Fin 2 → ℝ) :
    loudG1 α β γ u = ![1 + α * u 0, -u 0 + β * u 0 ^ 2 + 2 * γ * u 1] := rfl
@[simp, grind =] theorem loudG1_apply (α β γ : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    loudG1 α β γ u i = ![1 + α * u 0, -u 0 + β * u 0 ^ 2 + 2 * γ * u 1] i := rfl

/-- Second pullback map `Φ₂(x, y) = (x^2 + (γ - α) y^2 / β, (γ - α) x)` for Example 4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def loudPhi2 (α β γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 + (γ - α) * x 1 ^ 2 / β, (γ - α) * x 0]
theorem loudPhi2_def (α β γ : ℝ) (x : Fin 2 → ℝ) :
    loudPhi2 α β γ x = ![x 0 ^ 2 + (γ - α) * x 1 ^ 2 / β, (γ - α) * x 0] := rfl
@[simp, grind =] theorem loudPhi2_apply (α β γ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    loudPhi2 α β γ x i = ![x 0 ^ 2 + (γ - α) * x 1 ^ 2 / β, (γ - α) * x 0] i := rfl

/-- Linear reduced vector field `G₂` for the Loud system when `β ≠ 0` and `γ - α ≠ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def loudG2 (α β γ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(β * γ * u 0 / (γ - α) ^ 2) + (γ - α - β) * u 1 / (γ - α) ^ 3,
    -(β * α * u 1 / (2 * (γ - α) ^ 2)) - β / (2 * (γ - α))]
theorem loudG2_def (α β γ : ℝ) (u : Fin 2 → ℝ) :
    loudG2 α β γ u =
      ![-(β * γ * u 0 / (γ - α) ^ 2) + (γ - α - β) * u 1 / (γ - α) ^ 3,
        -(β * α * u 1 / (2 * (γ - α) ^ 2)) - β / (2 * (γ - α))] := rfl
@[simp, grind =] theorem loudG2_apply (α β γ : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    loudG2 α β γ u i =
      ![-(β * γ * u 0 / (γ - α) ^ 2) + (γ - α - β) * u 1 / (γ - α) ^ 3,
        -(β * α * u 1 / (2 * (γ - α) ^ 2)) - β / (2 * (γ - α))] i := rfl

private lemma partialDeriv_loudPhi1_0 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ loudPhi1 y 0) x = if j = 0 then 1 else 0 := by
  have hfun : (fun y ↦ loudPhi1 y 0) = fun y ↦ y 0 := rfl
  rw [hfun, partialDeriv_coord2]

private lemma partialDeriv_loudPhi1_1 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ loudPhi1 y 1) x = if j = 0 then 0 else x 1 := by
  have hfun : (fun y ↦ loudPhi1 y 1) = fun y ↦ y 1 ^ 2 / 2 := rfl
  rw [hfun, partialDeriv_div_const2, partialDeriv_pow_two2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

/-- Exact adjugate pullback identity for `loudPhi1` and `loudG1` in Example 4. -/
theorem adjugate_loudPhi1_mulVec (α β γ : ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix loudPhi1 x).adjugate *ᵥ loudG1 α β γ (loudPhi1 x) =
      loudField α β γ x :=
  adjugate_two_mulVec_of_ite partialDeriv_loudPhi1_0 partialDeriv_loudPhi1_1
    (fun y ↦ by simp; constructor <;> ring) x

/-- Explicit Jacobian determinant `det(D(loudPhi1)(x)) = x 1` for Example 4. -/
theorem det_coordJacobianMatrix_loudPhi1 (x : Fin 2 → ℝ) :
    (coordJacobianMatrix loudPhi1 x).det = x 1 := by
  rw [det_two_of_ite partialDeriv_loudPhi1_0 partialDeriv_loudPhi1_1]; ring

/-- Local `C^ω` complete integrability at `0` of `loudField α β γ` for all `α, β, γ : ℝ`. -/
theorem loudField_locallyCompletelyIntegrableAt_zero (α β γ : ℝ) :
    IsLocallyCompletelyIntegrableAt ⊤ (loudField α β γ) 0 :=
  locallyCompletelyIntegrableAt_zero_univ_fin2 (by ext i; fin_cases i <;> simp)
    (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    (analyticOnNhd_fin2 (analyticAt_coord2 0)
      fun x ↦ ((analyticAt_coord2 1 x).pow 2).div analyticAt_const (by norm_num))
    (contDiffOn_fin2 (contDiff_const.add (contDiff_const.mul (contDiff_coord2 0)))
      (((contDiff_coord2 0).neg.add (contDiff_const.mul ((contDiff_coord2 0).pow 2))).add
        (contDiff_const.mul (contDiff_coord2 1))))
    (fun x _ ↦ analyticAt_coord2 1 x) ⟨![0, 1], by norm_num⟩
    det_coordJacobianMatrix_loudPhi1 (adjugate_loudPhi1_mulVec α β γ)

private lemma partialDeriv_loudPhi2_0 (α β γ : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ loudPhi2 α β γ y 0) x =
      if j = 0 then 2 * x 0 else 2 * (γ - α) * x 1 / β := by
  have hfun : (fun y ↦ loudPhi2 α β γ y 0) = fun y ↦ y 0 ^ 2 + (γ - α) * y 1 ^ 2 / β := rfl
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_div_const2,
    partialDeriv_const_mul, partialDeriv_pow_two2 j (by fun_prop),
    partialDeriv_pow_two2 j (by fun_prop)]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

private lemma partialDeriv_loudPhi2_1 (α β γ : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ loudPhi2 α β γ y 1) x = if j = 0 then γ - α else 0 := by
  have hfun : (fun y ↦ loudPhi2 α β γ y 1) = fun y ↦ (γ - α) * y 0 := rfl
  rw [hfun, partialDeriv_const_mul]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero]; constructor <;> ring

/-- Exact adjugate pullback identity for `loudPhi2` and `loudG2` when `β ≠ 0` and
`γ - α ≠ 0`. -/
theorem adjugate_loudPhi2_mulVec {α β γ : ℝ} (hβ : β ≠ 0) (hγα : γ - α ≠ 0) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (loudPhi2 α β γ) x).adjugate *ᵥ
      loudG2 α β γ (loudPhi2 α β γ x) = loudField α β γ x :=
  adjugate_two_mulVec_of_ite (partialDeriv_loudPhi2_0 α β γ) (partialDeriv_loudPhi2_1 α β γ)
    (fun y ↦ by
      simp only [Fin.isValue, loudG2_apply, Nat.succ_eq_add_one, Nat.reduceAdd, loudPhi2_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, loudField_apply]
      constructor <;> (field_simp [hβ, hγα]; ring)) x

/-- Explicit Jacobian determinant `det(D(loudPhi2 α β γ)(x))` for Example 4. -/
theorem det_coordJacobianMatrix_loudPhi2 (α β γ : ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (loudPhi2 α β γ) x).det = -2 * (γ - α) ^ 2 * x 1 / β := by
  rw [det_two_of_ite (partialDeriv_loudPhi2_0 α β γ) (partialDeriv_loudPhi2_1 α β γ)]; ring

/-- Local `C^ω` complete integrability at `0` of `loudField α β γ` via the linear reduced
system `loudG2` when `β ≠ 0` and `γ - α ≠ 0`. -/
theorem loudField_locallyCompletelyIntegrableAt_zero_linear
    {α β γ : ℝ} (hβ : β ≠ 0) (hγα : γ - α ≠ 0) :
    IsLocallyCompletelyIntegrableAt ⊤ (loudField α β γ) 0 := by
  have hG0 : loudG2 α β γ 0 ≠ 0 := by
    intro h; have h1 := congrFun h 1
    simp only [loudG2_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
      mul_zero, zero_div, neg_zero, zero_sub] at h1
    rw [neg_eq_zero, div_eq_zero_iff] at h1
    exact h1.elim hβ fun h2 ↦ hγα (by linarith)
  exact locallyCompletelyIntegrableAt_zero_univ_fin2 (by ext i; fin_cases i <;> simp) hG0
    (analyticOnNhd_fin2
      (fun x ↦ ((analyticAt_coord2 0 x).pow 2).add
        ((analyticAt_const.mul ((analyticAt_coord2 1 x).pow 2)).div analyticAt_const hβ))
      fun x ↦ analyticAt_const.mul (analyticAt_coord2 0 x))
    (contDiffOn_fin2
      (((contDiff_const.mul (contDiff_coord2 0)).div_const _).neg.add
        ((contDiff_const.mul (contDiff_coord2 1)).div_const _))
      (((contDiff_const.mul (contDiff_coord2 1)).div_const _).neg.sub contDiff_const))
    (fun x _ ↦ (analyticAt_const.mul (analyticAt_coord2 1 x)).div analyticAt_const hβ)
    ⟨![0, 1], by simp [hβ, hγα]⟩
    (det_coordJacobianMatrix_loudPhi2 α β γ) (adjugate_loudPhi2_mulVec hβ hγα)

end Example4

/-! ### Example 5: Analytic Liénard systems -/

section Example5

/-- Analytic planar Liénard vector field `(y, -x g(x^2) - x y f(x^2))` for Example 5. -/
@[expose, nolint defsWithUnderscore] def lienardField (g f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -x 0 * g (x 0 ^ 2) - x 0 * x 1 * f (x 0 ^ 2)]
theorem lienardField_def (g f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    lienardField g f x = ![x 1, -x 0 * g (x 0 ^ 2) - x 0 * x 1 * f (x 0 ^ 2)] := rfl
@[simp, grind =] theorem lienardField_apply (g f : ℝ → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    lienardField g f x i = ![x 1, -x 0 * g (x 0 ^ 2) - x 0 * x 1 * f (x 0 ^ 2)] i := rfl

/-- Two-fold pullback map `Φ(x, y) = (x^2, y)` for Example 5. -/
@[expose, nolint defsWithUnderscore] def lienardPhi (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 ^ 2, x 1]
theorem lienardPhi_def (x : Fin 2 → ℝ) : lienardPhi x = ![x 0 ^ 2, x 1] := rfl
@[simp, grind =] theorem lienardPhi_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    lienardPhi x i = ![x 0 ^ 2, x 1] i := rfl

/-- Reduced vector field `G(u, v) = (v, -(g(u) + v f(u)) / 2)` for Example 5. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lienardG (g f : ℝ → ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, -(g (u 0) + u 1 * f (u 0)) / 2]
theorem lienardG_def (g f : ℝ → ℝ) (u : Fin 2 → ℝ) :
    lienardG g f u = ![u 1, -(g (u 0) + u 1 * f (u 0)) / 2] := rfl
@[simp, grind =] theorem lienardG_apply (g f : ℝ → ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    lienardG g f u i = ![u 1, -(g (u 0) + u 1 * f (u 0)) / 2] i := rfl

private lemma partialDeriv_lienardPhi_0 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ lienardPhi y 0) x = if j = 0 then 2 * x 0 else 0 := by
  have hfun : (fun y ↦ lienardPhi y 0) = fun y ↦ y 0 ^ 2 := rfl
  rw [hfun, partialDeriv_pow_two2 j (by fun_prop)]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero]; constructor <;> ring

private lemma partialDeriv_lienardPhi_1 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ lienardPhi y 1) x = if j = 0 then 0 else 1 := by
  have hfun : (fun y ↦ lienardPhi y 1) = fun y ↦ y 1 := rfl
  rw [hfun, partialDeriv_coord2]; revert j; rw [Fin.forall_fin_two]
  simp only [↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]; exact ⟨trivial, trivial⟩

/-- Exact adjugate pullback identity for Example 5. -/
theorem adjugate_lienardPhi_mulVec (g f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix lienardPhi x).adjugate *ᵥ lienardG g f (lienardPhi x) =
      lienardField g f x :=
  adjugate_two_mulVec_of_ite partialDeriv_lienardPhi_0 partialDeriv_lienardPhi_1
    (fun y ↦ by simp; ring) x

/-- Explicit Jacobian determinant `det(D(lienardPhi)(x)) = 2 * x 0` for Example 5. -/
theorem det_coordJacobianMatrix_lienardPhi (x : Fin 2 → ℝ) :
    (coordJacobianMatrix lienardPhi x).det = 2 * x 0 := by
  rw [det_two_of_ite partialDeriv_lienardPhi_0 partialDeriv_lienardPhi_1]; ring

/-- Local `C^ω` complete integrability at `0` of `lienardField g f` when `g, f` are
real-analytic on an open neighborhood `Ω₀` of `0` and `g 0 ≠ 0`. -/
theorem lienardField_locallyCompletelyIntegrableAt_zero
    {g f : ℝ → ℝ} {Ω₀ : Set ℝ} (hΩ₀ : IsOpen Ω₀) (h0 : (0 : ℝ) ∈ Ω₀)
    (hg : AnalyticOnNhd ℝ g Ω₀) (hf : AnalyticOnNhd ℝ f Ω₀) (hg0 : g 0 ≠ 0) :
    IsLocallyCompletelyIntegrableAt ⊤ (lienardField g f) 0 := by
  let Ω : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 ∈ Ω₀}
  let Ω' : Set (Fin 2 → ℝ) := {u | u 0 ∈ Ω₀}
  have hΩ : IsOpen Ω := hΩ₀.preimage ((continuous_apply 0).pow 2)
  have hΩ' : IsOpen Ω' := hΩ₀.preimage (continuous_apply 0)
  have hG0 : lienardG g f 0 ≠ 0 := by
    intro h; have h1 := congrFun h 1
    simp only [lienardG_apply, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      zero_mul, add_zero] at h1
    rw [neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    exact h1.elim hg0 fun h2 ↦ by norm_num at h2
  have hG_an : AnalyticOnNhd ℝ (lienardG g f) Ω' := by
    intro u hu; refine AnalyticAt.pi fun i ↦ ?_; fin_cases i
    · exact analyticAt_coord2 1 u
    · have hg_comp : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ g (v 0)) u :=
        AnalyticAt.comp (f := fun v : Fin 2 → ℝ ↦ v 0) (hg (u 0) hu) (analyticAt_coord2 0 u)
      have hf_comp : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ f (v 0)) u :=
        AnalyticAt.comp (f := fun v : Fin 2 → ℝ ↦ v 0) (hf (u 0) hu) (analyticAt_coord2 0 u)
      exact (hg_comp.add ((analyticAt_coord2 1 u).mul hf_comp)).neg.div analyticAt_const
        (by norm_num)
  have hΦ : ContDiffOn ℝ ⊤ lienardPhi Ω :=
    (contDiffOn_fin2 ((contDiff_coord2 0).pow 2) (contDiff_coord2 1)).mono (subset_univ _)
  exact isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero (R := fun _ ↦ (1 : ℝ)) le_top
    hΩ hΩ' (by simpa [Ω] using h0) (by simpa [Ω'] using h0) (by ext i; fin_cases i <;> simp) hG0
    (hG_an.contDiffOn hΩ'.uniqueDiffOn) hΦ
    (isFullMeasureOpenOn_coord_zero_ne_zero_fin2.inter_open hΩ (subset_univ Ω))
    (fun x hx ↦ by rw [det_coordJacobianMatrix_lienardPhi]; exact mul_ne_zero two_ne_zero hx.1)
    (fun x _ ↦ by simpa only [one_smul] using (adjugate_lienardPhi_mulVec g f x).symm)

end Example5

end Papers.arxiv_2501_17946
