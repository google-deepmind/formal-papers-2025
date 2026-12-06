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
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Three-Dimensional Integrable Systems via Adjugate Pullback

This module formalizes the non-Lotka–Volterra three-dimensional examples from Section 4 of
`arXiv:2501.17946v1` (Examples 9, 10, 11, 12, and 14; Example 13 on the 3D Lotka–Volterra family
is treated separately):

1. **First 3D Kolmogorov system** (Example 9): general parametric map
   `(x, y, z) ↦ (x y z, ψ(x, y, z), z)` pulled back from `(0, 0, 1)`, covering the exact adjugate
   and determinant identities, local `C^r` (`1 ≤ r`) and real-analytic (`C^ω`) complete
   integrability at `0`, polynomial complete integrability with `H₁ = X 0 * X 1 * X 2` and `H₂ = P`,
   and the concrete polynomial witness `P = X 1`.
2. **Second 3D Kolmogorov system** (Example 10): pullback of `(u, -v, -w)` along
   `(y z, x z + x^2, x z - y)`, yielding global polynomial complete integrability with explicit
   first integrals `H₁ = (X 1 * X 2) * (X 0 * X 2 + X 0 ^ 2)` and
   `H₂ = (X 1 * X 2) * (X 0 * X 2 - X 1)`, together with local `C^ω` complete integrability at `0`.
3. **Rössler system** (Example 11): pullback of `(0, 1, w)` along
   `((x^2 + y^2) / 2 + z, y, z)`, yielding local `C^ω` complete integrability at `0` and global
   `C^ω` complete integrability on `Set.univ` with explicit first integrals
   `H₁(x) = (x 0 ^ 2 + x 1 ^ 2) / 2 + x 2` and `H₂(x) = x 2 * Real.exp (-x 1)`.
4. **Rikitake system** (Example 12): pullback of `(u / 2, -v / 2, 1)` along
   `((x + y) / 2, y - x, x^2 + z^2)`, yielding local `C^ω` complete integrability at the singular
   point `![1, 1, 0]` and global `C^ω` complete integrability on `Set.univ` with explicit first
   integrals `H₁(x) = (x 1 ^ 2 - x 0 ^ 2) / 2` and
   `H₂(x) = (x 1 - x 0) ^ 2 * Real.exp (x 0 ^ 2 + x 2 ^ 2)`.
5. **Degenerate-differential 3D system** (Example 14): pullback of `(0, 0, 1)` along
   `(x z - y^2, y z - y^2, x z - y z)`, where `det(DΦ) ≡ 0` and `Φ` fails to preserve dimension on
   `Set.univ`, yet direct verification establishes global polynomial complete integrability with
   `H₁ = X 0 * X 2 - X 1 ^ 2` and `H₂ = X 1 * X 2 - X 1 ^ 2`.

## Main declarations

- **Example 9**: `Papers.arxiv_2501_17946.kolmogorov3DPhi`,
  `Papers.arxiv_2501_17946.kolmogorov3DField`,
  `Papers.arxiv_2501_17946.adjugate_kolmogorov3DPhi_mulVec`,
  `Papers.arxiv_2501_17946.det_coordJacobianMatrix_kolmogorov3DPhi`,
  `Papers.arxiv_2501_17946.kolmogorov3DField_locallyCompletelyIntegrable_of_det_ne_zero`,
  `Papers.arxiv_2501_17946.kolmogorov3DField_locallyCompletelyIntegrable_of_analytic`,
  `Papers.arxiv_2501_17946.kolmogorov3DField_polynomiallyFirstIntegrals`,
  `Papers.arxiv_2501_17946.kolmogorov3DField_polynomiallyCompletelyIntegrable`,
  `Papers.arxiv_2501_17946.kolmogorov3DField_witness_X1`.
- **Example 10**: `Papers.arxiv_2501_17946.kolmogorov3D2Phi`,
  `Papers.arxiv_2501_17946.kolmogorov3D2G`, `Papers.arxiv_2501_17946.kolmogorov3D2Field`,
  `Papers.arxiv_2501_17946.kolmogorov3D2H1`, `Papers.arxiv_2501_17946.kolmogorov3D2H2`,
  `Papers.arxiv_2501_17946.adjugate_kolmogorov3D2Phi_mulVec`,
  `Papers.arxiv_2501_17946.det_coordJacobianMatrix_kolmogorov3D2Phi`,
  `Papers.arxiv_2501_17946.kolmogorov3D2Field_polynomiallyFirstIntegrals`,
  `Papers.arxiv_2501_17946.kolmogorov3D2Field_polynomiallyCompletelyIntegrable`,
  `Papers.arxiv_2501_17946.kolmogorov3D2Field_locallyCompletelyIntegrableAt_zero`.
- **Example 11**: `Papers.arxiv_2501_17946.rosslerPhi`, `Papers.arxiv_2501_17946.rosslerG`,
  `Papers.arxiv_2501_17946.rosslerField`, `Papers.arxiv_2501_17946.rosslerH1`,
  `Papers.arxiv_2501_17946.rosslerH2`, `Papers.arxiv_2501_17946.adjugate_rosslerPhi_mulVec`,
  `Papers.arxiv_2501_17946.det_coordJacobianMatrix_rosslerPhi`,
  `Papers.arxiv_2501_17946.rosslerField_locallyCompletelyIntegrableAt_zero`,
  `Papers.arxiv_2501_17946.rosslerField_firstIntegrals`,
  `Papers.arxiv_2501_17946.rosslerField_completelyIntegrableOn_univ`.
- **Example 12**: `Papers.arxiv_2501_17946.rikitakePhi`, `Papers.arxiv_2501_17946.rikitakeG`,
  `Papers.arxiv_2501_17946.rikitakeField`, `Papers.arxiv_2501_17946.rikitakeH1`,
  `Papers.arxiv_2501_17946.rikitakeH2`, `Papers.arxiv_2501_17946.adjugate_rikitakePhi_mulVec`,
  `Papers.arxiv_2501_17946.det_coordJacobianMatrix_rikitakePhi`,
  `Papers.arxiv_2501_17946.rikitakeField_singular_point`,
  `Papers.arxiv_2501_17946.rikitakeField_locallyCompletelyIntegrableAt_singular`,
  `Papers.arxiv_2501_17946.rikitakeField_firstIntegrals`,
  `Papers.arxiv_2501_17946.rikitakeField_completelyIntegrableOn_univ`.
- **Example 14**: `Papers.arxiv_2501_17946.degenerate3DPhi`,
  `Papers.arxiv_2501_17946.degenerate3DG`, `Papers.arxiv_2501_17946.degenerate3DField`,
  `Papers.arxiv_2501_17946.degenerate3DH1`, `Papers.arxiv_2501_17946.degenerate3DH2`,
  `Papers.arxiv_2501_17946.adjugate_degenerate3DPhi_mulVec`,
  `Papers.arxiv_2501_17946.det_coordJacobianMatrix_degenerate3DPhi`,
  `Papers.arxiv_2501_17946.not_preservesDimensionOn_degenerate3DPhi`,
  `Papers.arxiv_2501_17946.degenerate3DField_polynomiallyFirstIntegrals`,
  `Papers.arxiv_2501_17946.degenerate3DField_polynomiallyCompletelyIntegrable`.

## Source correspondence

From `main.tex` (Section 4, , `arXiv:2501.17946v1`):
- Example 9 (lines 878–905): first 3D Kolmogorov system.
- Example 10 (lines 911–951, , ):
  second 3D Kolmogorov system.
- Example 11 (lines 955–995, ): Rössler system.
- Example 12 (lines 997–1037, ): Rikitake system.
- Example 14 (lines 1158–1189, ):
  degenerate-differential 3D polynomial example.

## Formalization Notes

In Example 9 (`main.tex` lines 890–902, `arXiv:2501.17946v1`):
- Line 902 writes "$(\mathbb{R}^2, \mathbf{0})$" as a typographical slip for
  "$(\mathbb{R}^3, \mathbf{0})$".
- For the general $C^r$ local integrability statement (`1 ≤ r`),
  `kolmogorov3DField_locallyCompletelyIntegrable_of_det_ne_zero` assumes
  `(coordJacobianMatrix (kolmogorov3DPhi ψ) x).det ≠ 0` on a full-measure open subset `W ⊆ Ω`
  (while the real-analytic version `kolmogorov3DField_locallyCompletelyIntegrable_of_analytic`
  assumes `PreservesDimensionOn (kolmogorov3DPhi ψ) Ω`).
-/

public section

namespace Papers.arxiv_2501_17946

open PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Matrix

section Helpers

private lemma analyticAt_coord (i : Fin 3) (x : Fin 3 → ℝ) :
    AnalyticAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt x

private lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ⊤ (fun y : Fin 3 → ℝ ↦ y i) :=
  contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i

private lemma partialDeriv_coord (i j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp only [partialDeriv_coord_self, ↓reduceIte]
  · simp only [partialDeriv_coord_of_ne h, h, ↓reduceIte]

private lemma partialDeriv_pow_two {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  have hsq : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := funext fun y ↦ sq (f y)
  rw [hsq, partialDeriv_mul i hf hf]
  ring

private lemma partialDeriv_div_const (f : (Fin 3 → ℝ) → ℝ) (c : ℝ) (i : Fin 3)
    (x : Fin 3 → ℝ) :
    partialDeriv i (fun y ↦ f y / c) x = partialDeriv i f x / c := by
  have hdiv : (fun y ↦ f y / c) = fun y ↦ c⁻¹ * f y := funext fun y ↦ by ring
  rw [hdiv, partialDeriv_const_mul]
  ring

private lemma partialDeriv_exp_comp {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ Real.exp (f y)) x = Real.exp (f x) * partialDeriv i f x := by
  have h := partialDeriv_comp_real i (Real.differentiableAt_exp (x := f x)) hf
  simpa [Function.comp_def, Real.deriv_exp] using h

private lemma fin3_forall {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases hj with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

private lemma grad_eq_of_partialDeriv {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {a b c : ℝ}
    (h0 : partialDeriv 0 f x = a) (h1 : partialDeriv 1 f x = b)
    (h2 : partialDeriv 2 f x = c) :
    grad f x = ![a, b, c] := by
  ext k
  rw [grad_apply]
  revert k
  rw [fin3_forall]
  exact ⟨h0, h1, h2⟩

private lemma isFullMeasureOpenOn_ne_zero_of_analyticOnNhd {f : (Fin 3 → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x, f x ≠ 0) :
    IsFullMeasureOpenOn {x : Fin 3 → ℝ | f x ≠ 0} Set.univ := by
  refine ⟨?_, subset_univ _, ?_⟩
  · have hcont : Continuous f :=
      continuous_iff_continuousAt.mpr fun x ↦ (hf x (mem_univ x)).continuousAt
    exact isOpen_ne.preimage hcont
  · have hdiff : Set.univ \ {x : Fin 3 → ℝ | f x ≠ 0} = {x ∈ Set.univ | f x = 0} := by
      ext x
      simp
    rw [hdiff]
    obtain ⟨x₀, hx₀⟩ := hne
    exact hf.volume_setOf_eq_zero_pi isPreconnected_univ ⟨x₀, mem_univ x₀, hx₀⟩

private lemma isFullMeasureOpenOn_coord_ne_zero (i : Fin 3) :
    IsFullMeasureOpenOn {x : Fin 3 → ℝ | x i ≠ 0} Set.univ :=
  isFullMeasureOpenOn_ne_zero_of_analyticOnNhd (fun x _ ↦ analyticAt_coord i x)
    ⟨fun _ ↦ 1, one_ne_zero⟩

private lemma pullback_completelyIntegrable_univ
    {F Φ G : (Fin 3 → ℝ) → Fin 3 → ℝ} {I : Fin 2 → (Fin 3 → ℝ) → ℝ}
    (hΦ : AnalyticOnNhd ℝ Φ Set.univ)
    (hdet : ∃ x : Fin 3 → ℝ, (coordJacobianMatrix Φ x).det ≠ 0)
    (hI_cont : ∀ j, ContDiffOn ℝ ⊤ (I j) Set.univ)
    (hI_orth : ∀ j u, dotProduct (grad (I j) u) (G u) = 0)
    (hI_ind : IsFunctionallyIndependentOn I Set.univ)
    (hF : ∀ x, F x = (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)) :
    (∀ j, IsFirstIntegralOn ⊤ F (I j ∘ Φ) Set.univ) ∧
      IsFunctionallyIndependentOn (fun j ↦ I j ∘ Φ) Set.univ := by
  have hI_fi : ∀ j, IsFirstIntegralOn ⊤ G (I j) Set.univ := fun j ↦
    isFirstIntegralOn_pi_iff.mpr ⟨le_top, hI_cont j,
      hI_ind.isLocallyNonconstantOn isOpen_univ j, fun u _ ↦ hI_orth j u⟩
  have hW : IsFullMeasureOpenOn {x : Fin 3 → ℝ | (coordJacobianMatrix Φ x).det ≠ 0} Set.univ :=
    isFullMeasureOpenOn_ne_zero_of_analyticOnNhd (analyticOnNhd_det_coordJacobianMatrix hΦ) hdet
  exact isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate
    (R := fun _ ↦ (1 : ℝ)) isOpen_univ isOpen_univ le_top hI_fi hI_ind
    (hΦ.contDiffOn isOpen_univ.uniqueDiffOn) hW (fun _ hx ↦ hx) (mapsTo_univ _ _)
    (fun x _ ↦ by simpa only [one_smul] using hF x)

private lemma pullback_polynomiallyFirstIntegrals_univ
    {F Φ G : (Fin 3 → ℝ) → Fin 3 → ℝ} {I : Fin 2 → (Fin 3 → ℝ) → ℝ}
    {P : Fin 2 → MvPolynomial (Fin 3) ℝ}
    (hΦ : AnalyticOnNhd ℝ Φ Set.univ)
    (hdet : ∃ x : Fin 3 → ℝ, (coordJacobianMatrix Φ x).det ≠ 0)
    (hI_cont : ∀ j, ContDiffOn ℝ ⊤ (I j) Set.univ)
    (hI_orth : ∀ j u, dotProduct (grad (I j) u) (G u) = 0)
    (hI_ind : IsFunctionallyIndependentOn I Set.univ)
    (hF : ∀ x, F x = (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))
    (hPI : ∀ j x, MvPolynomial.eval x (P j) = I j (Φ x)) :
    (∀ j, IsPolynomiallyFirstIntegralOn F (P j) Set.univ) ∧
      IsFunctionallyIndependentOn (fun j x ↦ MvPolynomial.eval x (P j)) Set.univ := by
  obtain ⟨hfi, hind⟩ := pullback_completelyIntegrable_univ hΦ hdet hI_cont hI_orth hI_ind hF
  have heq : ∀ j, (fun x ↦ MvPolynomial.eval x (P j)) = I j ∘ Φ :=
    fun j ↦ funext (hPI j)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [isPolynomiallyFirstIntegralOn_iff, heq j]
    exact hfi j
  · have heq2 : (fun j x ↦ MvPolynomial.eval x (P j)) = fun j ↦ I j ∘ Φ := funext heq
    rw [heq2]
    exact hind

end Helpers

/-! ### Example 9: First 3D Kolmogorov system -/

section Example9

/-- Coordinate pullback map `Φ(x, y, z) = (x y z, ψ(x, y, z), z)` for Example 9. -/
@[expose, nolint defsWithUnderscore]
def kolmogorov3DPhi (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * x 1 * x 2, ψ x, x 2]

/-- Definitional equality for `kolmogorov3DPhi`. -/
theorem kolmogorov3DPhi_def (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    kolmogorov3DPhi ψ x = ![x 0 * x 1 * x 2, ψ x, x 2] :=
  rfl

/-- Evaluation of `kolmogorov3DPhi`. -/
@[simp, grind =]
theorem kolmogorov3DPhi_apply (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    kolmogorov3DPhi ψ x i = ![x 0 * x 1 * x 2, ψ x, x 2] i :=
  rfl

/-- First 3D Kolmogorov vector field generated from `ψ` via `adj(DΦ) *ᵥ (0, 0, 1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kolmogorov3DField (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![x 0 * (x 2 * partialDeriv 2 ψ x - x 1 * partialDeriv 1 ψ x),
    x 1 * (x 0 * partialDeriv 0 ψ x - x 2 * partialDeriv 2 ψ x),
    x 2 * (x 1 * partialDeriv 1 ψ x - x 0 * partialDeriv 0 ψ x)]

/-- Definitional equality for `kolmogorov3DField`. -/
theorem kolmogorov3DField_def (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    kolmogorov3DField ψ x =
      ![x 0 * (x 2 * partialDeriv 2 ψ x - x 1 * partialDeriv 1 ψ x),
        x 1 * (x 0 * partialDeriv 0 ψ x - x 2 * partialDeriv 2 ψ x),
        x 2 * (x 1 * partialDeriv 1 ψ x - x 0 * partialDeriv 0 ψ x)] :=
  rfl

/-- Evaluation of `kolmogorov3DField`. -/
@[simp, grind =]
theorem kolmogorov3DField_apply (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    kolmogorov3DField ψ x i =
      ![x 0 * (x 2 * partialDeriv 2 ψ x - x 1 * partialDeriv 1 ψ x),
        x 1 * (x 0 * partialDeriv 0 ψ x - x 2 * partialDeriv 2 ψ x),
        x 2 * (x 1 * partialDeriv 1 ψ x - x 0 * partialDeriv 0 ψ x)] i :=
  rfl

private lemma partialDeriv_kolmogorov3DPhi_0 (ψ : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov3DPhi ψ y 0) x =
      if j = 0 then x 1 * x 2 else if j = 1 then x 0 * x 2 else x 0 * x 1 := by
  have hfun : (fun y ↦ kolmogorov3DPhi ψ y 0) = fun y ↦ y 0 * (y 1 * y 2) :=
    funext fun y ↦ by simp [mul_assoc]
  rw [hfun]
  revert j
  rw [fin3_forall]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [partialDeriv_mul _ (by fun_prop) (by fun_prop),
      partialDeriv_mul _ (by fun_prop) (by fun_prop), partialDeriv_coord, partialDeriv_coord,
      partialDeriv_coord]; split_ifs <;> first | omega | ring)

private lemma partialDeriv_kolmogorov3DPhi_1 (ψ : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov3DPhi ψ y 1) x = partialDeriv j ψ x :=
  rfl

private lemma partialDeriv_kolmogorov3DPhi_2 (ψ : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov3DPhi ψ y 2) x = if j = 2 then 1 else 0 := by
  have hfun : (fun y ↦ kolmogorov3DPhi ψ y 2) = fun y ↦ y 2 := funext fun y ↦ by simp
  rw [hfun, partialDeriv_coord]

/-- Exact adjugate pullback identity for Example 9 (`G(u) = (0, 0, 1)`), holding unconditionally
for every `ψ : (Fin 3 → ℝ) → ℝ` (in particular whenever `ψ` is differentiable at `x`). -/
theorem adjugate_kolmogorov3DPhi_mulVec (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    (coordJacobianMatrix (kolmogorov3DPhi ψ) x).adjugate *ᵥ ![0, 0, 1] =
      kolmogorov3DField ψ x := by
  have hadj := adjugate_coordJacobianMatrix_three_mulVec (kolmogorov3DPhi ψ) (fun _ ↦ ![0, 0, 1]) x
  rw [hadj]
  simp only [partialDeriv_kolmogorov3DPhi_0, partialDeriv_kolmogorov3DPhi_1,
    partialDeriv_kolmogorov3DPhi_2]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [kolmogorov3DField_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    split_ifs <;> first | omega | ring

/-- Explicit Jacobian determinant of `kolmogorov3DPhi ψ` at `x`, holding unconditionally for every
`ψ : (Fin 3 → ℝ) → ℝ` (in particular whenever `ψ` is differentiable at `x`). -/
theorem det_coordJacobianMatrix_kolmogorov3DPhi (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    (coordJacobianMatrix (kolmogorov3DPhi ψ) x).det =
      x 2 * (x 1 * partialDeriv 1 ψ x - x 0 * partialDeriv 0 ψ x) := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_kolmogorov3DPhi_0,
    partialDeriv_kolmogorov3DPhi_1, partialDeriv_kolmogorov3DPhi_2]
  split_ifs <;> first | omega | ring

private lemma contDiffOn_kolmogorov3DPhi {r : ℕ∞ω} {ψ : (Fin 3 → ℝ) → ℝ}
    {Ω : Set (Fin 3 → ℝ)} (hψ : ContDiffOn ℝ r ψ Ω) :
    ContDiffOn ℝ r (kolmogorov3DPhi ψ) Ω := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact ((((contDiff_coord 0).mul (contDiff_coord 1)).mul (contDiff_coord 2)).contDiffOn).of_le
      le_top
  · exact hψ
  · exact (contDiff_coord 2).contDiffOn.of_le le_top

private lemma analyticOnNhd_kolmogorov3DPhi {ψ : (Fin 3 → ℝ) → ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hψ : AnalyticOnNhd ℝ ψ Ω) : AnalyticOnNhd ℝ (kolmogorov3DPhi ψ) Ω := by
  intro x hx
  refine AnalyticAt.pi fun i ↦ ?_
  fin_cases i
  · exact (((analyticAt_coord 0 x).mul (analyticAt_coord 1 x)).mul (analyticAt_coord 2 x))
  · exact hψ x hx
  · exact analyticAt_coord 2 x

/-- Local `C^r` (`1 ≤ r`) complete integrability at `0` of the first 3D Kolmogorov system under
nonvanishing Jacobian determinant on a full-measure open subset `W ⊆ Ω`. -/
theorem kolmogorov3DField_locallyCompletelyIntegrable_of_det_ne_zero
    {r : ℕ∞ω} (hr : 1 ≤ r) {ψ : (Fin 3 → ℝ) → ℝ} {Ω W : Set (Fin 3 → ℝ)}
    (hΩ : IsOpen Ω) (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (hψ0 : ψ 0 = 0)
    (hψ : ContDiffOn ℝ r ψ Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix (kolmogorov3DPhi ψ) x).det ≠ 0) :
    IsLocallyCompletelyIntegrableAt r (kolmogorov3DField ψ) 0 := by
  let G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
  have hΦ0 : kolmogorov3DPhi ψ 0 = 0 := by
    ext i
    fin_cases i <;> simp [hψ0]
  have hG0 : G 0 ≠ 0 := fun h ↦ by
    have h2 := congrFun h 2
    simp [G] at h2
  have hG : ContDiffOn ℝ r G Set.univ := contDiffOn_const
  exact isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero (R := fun _ ↦ (1 : ℝ)) hr
    hΩ isOpen_univ h0 (mem_univ 0) hΦ0 hG0 hG (contDiffOn_kolmogorov3DPhi hψ) hW hdet
    fun x _ ↦ by simpa only [one_smul, G] using (adjugate_kolmogorov3DPhi_mulVec ψ x).symm

/-- Real-analytic (`C^ω`) local complete integrability at `0` of the first 3D Kolmogorov system
assuming `AnalyticOnNhd ℝ ψ Ω` and `PreservesDimensionOn (kolmogorov3DPhi ψ) Ω`. -/
theorem kolmogorov3DField_locallyCompletelyIntegrable_of_analytic
    {ψ : (Fin 3 → ℝ) → ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hΩ : IsOpen Ω) (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (hψ0 : ψ 0 = 0)
    (hψ : AnalyticOnNhd ℝ ψ Ω) (hpres : PreservesDimensionOn (kolmogorov3DPhi ψ) Ω) :
    IsLocallyCompletelyIntegrableAt ⊤ (kolmogorov3DField ψ) 0 := by
  let G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
  have hΦ0 : kolmogorov3DPhi ψ 0 = 0 := by
    ext i
    fin_cases i <;> simp [hψ0]
  have hG0 : G 0 ≠ 0 := fun h ↦ by
    have h2 := congrFun h 2
    simp [G] at h2
  have hG : ContDiffOn ℝ ⊤ G Set.univ := contDiffOn_const
  exact isLocallyCompletelyIntegrableAt_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) le_top
    hΩ isOpen_univ h0 (mem_univ 0) hΦ0 hG0 hG (analyticOnNhd_kolmogorov3DPhi hψ) hpres
    fun x _ ↦ by simpa only [one_smul, G] using (adjugate_kolmogorov3DPhi_mulVec ψ x).symm

private lemma kolmogorov3D_reduced_independent :
    IsFunctionallyIndependentOn (fun (j : Fin 2) (u : Fin 3 → ℝ) ↦ u j.castSucc) Set.univ := by
  rw [isFunctionallyIndependentOn_pi_iff]
  refine ⟨Set.univ, isFullMeasureOpenOn_self isOpen_univ, fun u _ ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have hg : ∀ k : Fin 2, grad (fun v : Fin 3 → ℝ ↦ v k.castSucc) u = Pi.single k.castSucc 1 :=
    fun k ↦ grad_coord k.castSucc u
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    hg] at h0 h1
  fin_cases j
  · simpa using h0
  · simpa using h1

/-- Explicit polynomial first integrals `H₁ = X 0 * X 1 * X 2` and `H₂ = P` and their functional
independence on `Set.univ` for Example 9 when `det(DΦ(x)) ≠ 0` at some point. -/
theorem kolmogorov3DField_polynomiallyFirstIntegrals
    (P : MvPolynomial (Fin 3) ℝ)
    (hdet : ∃ x : Fin 3 → ℝ,
      (coordJacobianMatrix (kolmogorov3DPhi (fun y ↦ MvPolynomial.eval y P)) x).det ≠ 0) :
    (∀ j : Fin 2,
      IsPolynomiallyFirstIntegralOn (kolmogorov3DField (fun y ↦ MvPolynomial.eval y P))
        (![MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2, P] j) Set.univ) ∧
      IsFunctionallyIndependentOn
        (fun j x ↦ MvPolynomial.eval x
          (![MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2, P] j)) Set.univ := by
  let ψ : (Fin 3 → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y P
  let I : Fin 2 → (Fin 3 → ℝ) → ℝ := fun j u ↦ u j.castSucc
  refine pullback_polynomiallyFirstIntegrals_univ
    (Φ := kolmogorov3DPhi ψ) (G := fun _ ↦ ![0, 0, 1]) (I := I)
    (P := ![MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2, P])
    (analyticOnNhd_kolmogorov3DPhi (fun y _ ↦ (AnalyticOnNhd.eval_mvPolynomial P y (mem_univ y))))
    hdet ?_ ?_ kolmogorov3D_reduced_independent
    (fun x ↦ (adjugate_kolmogorov3DPhi_mulVec ψ x).symm) ?_
  · intro j
    fin_cases j <;> exact (contDiff_coord _).contDiffOn
  · intro j u
    have hg : grad (I j) u = Pi.single j.castSucc 1 := grad_coord j.castSucc u
    rw [hg]
    fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  · intro j x
    fin_cases j
    · simp [I, mul_assoc]
    · simp [I, ψ]

/-- Global polynomial complete integrability of the first 3D Kolmogorov system when
`det(DΦ(x)) ≠ 0` at some point. -/
theorem kolmogorov3DField_polynomiallyCompletelyIntegrable
    (P : MvPolynomial (Fin 3) ℝ)
    (hdet : ∃ x : Fin 3 → ℝ,
      (coordJacobianMatrix (kolmogorov3DPhi (fun y ↦ MvPolynomial.eval y P)) x).det ≠ 0) :
    IsPolynomiallyCompletelyIntegrableOn
      (kolmogorov3DField (fun y ↦ MvPolynomial.eval y P)) Set.univ := by
  obtain ⟨hfi, hind⟩ := kolmogorov3DField_polynomiallyFirstIntegrals P hdet
  exact ⟨![MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2, P], hfi, hind⟩

/-- Concrete non-vacuity witness for Example 9 with `P = MvPolynomial.X 1`. -/
theorem kolmogorov3DField_witness_X1 :
    IsPolynomiallyCompletelyIntegrableOn
      (kolmogorov3DField (fun y ↦ MvPolynomial.eval y (MvPolynomial.X 1))) Set.univ ∧
      IsLocallyCompletelyIntegrableAt ⊤
        (kolmogorov3DField (fun y ↦ MvPolynomial.eval y (MvPolynomial.X 1))) 0 := by
  have hdet : ∃ x : Fin 3 → ℝ,
      (coordJacobianMatrix
        (kolmogorov3DPhi (fun y ↦ MvPolynomial.eval y (MvPolynomial.X 1))) x).det ≠ 0 := by
    refine ⟨![1, 1, 1], ?_⟩
    have hev : (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y (MvPolynomial.X 1)) = fun y ↦ y 1 := by
      ext y; simp
    rw [det_coordJacobianMatrix_kolmogorov3DPhi, hev, partialDeriv_coord, partialDeriv_coord]
    norm_num
  have hpci := kolmogorov3DField_polynomiallyCompletelyIntegrable (MvPolynomial.X 1) hdet
  exact ⟨hpci,
    (hpci.isCompletelyIntegrableOn le_top).isLocallyCompletelyIntegrableAt isOpen_univ (mem_univ 0)⟩

end Example9

/-! ### Example 10: Second 3D Kolmogorov system -/

section Example10

/-- Polynomial map `Φ(x, y, z) = (y z, x z + x^2, x z - y)` for Example 10. -/
@[expose, nolint defsWithUnderscore] def kolmogorov3D2Phi (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * x 2, x 0 * x 2 + x 0 ^ 2, x 0 * x 2 - x 1]

/-- Definitional equality for `kolmogorov3D2Phi`. -/
theorem kolmogorov3D2Phi_def (x : Fin 3 → ℝ) :
    kolmogorov3D2Phi x = ![x 1 * x 2, x 0 * x 2 + x 0 ^ 2, x 0 * x 2 - x 1] :=
  rfl

/-- Evaluation of `kolmogorov3D2Phi`. -/
@[simp, grind =]
theorem kolmogorov3D2Phi_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    kolmogorov3D2Phi x i = ![x 1 * x 2, x 0 * x 2 + x 0 ^ 2, x 0 * x 2 - x 1] i :=
  rfl

/-- Reduced linear vector field `G(u, v, w) = (u, -v, -w)` for Example 10. -/
@[expose, nolint defsWithUnderscore] def kolmogorov3D2G (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0, -u 1, -u 2]

/-- Definitional equality for `kolmogorov3D2G`. -/
theorem kolmogorov3D2G_def (u : Fin 3 → ℝ) : kolmogorov3D2G u = ![u 0, -u 1, -u 2] :=
  rfl

/-- Evaluation of `kolmogorov3D2G`. -/
@[simp, grind =]
theorem kolmogorov3D2G_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    kolmogorov3D2G u i = ![u 0, -u 1, -u 2] i :=
  rfl

/-- Second 3D Kolmogorov vector field from Example 10. -/
@[expose, nolint defsWithUnderscore] def kolmogorov3D2Field (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (x 0 * x 1 + 3 * x 1 * x 2 + x 0 ^ 2 * x 2),
    x 1 * (2 * x 0 * x 1 + x 1 * x 2 - 3 * x 0 ^ 2 * x 2),
    x 2 * (-4 * x 0 * x 1 - 2 * x 1 * x 2 + x 0 ^ 2 * x 2)]

/-- Definitional equality for `kolmogorov3D2Field`. -/
theorem kolmogorov3D2Field_def (x : Fin 3 → ℝ) :
    kolmogorov3D2Field x =
      ![x 0 * (x 0 * x 1 + 3 * x 1 * x 2 + x 0 ^ 2 * x 2),
        x 1 * (2 * x 0 * x 1 + x 1 * x 2 - 3 * x 0 ^ 2 * x 2),
        x 2 * (-4 * x 0 * x 1 - 2 * x 1 * x 2 + x 0 ^ 2 * x 2)] :=
  rfl

/-- Evaluation of `kolmogorov3D2Field`. -/
@[simp, grind =]
theorem kolmogorov3D2Field_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    kolmogorov3D2Field x i =
      ![x 0 * (x 0 * x 1 + 3 * x 1 * x 2 + x 0 ^ 2 * x 2),
        x 1 * (2 * x 0 * x 1 + x 1 * x 2 - 3 * x 0 ^ 2 * x 2),
        x 2 * (-4 * x 0 * x 1 - 2 * x 1 * x 2 + x 0 ^ 2 * x 2)] i :=
  rfl

/-- First explicit polynomial first integral `H₁(x) = y z (x z + x^2)` for Example 10. -/
@[expose, nolint defsWithUnderscore] noncomputable def kolmogorov3D2H1 : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 1 * MvPolynomial.X 2) *
    (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 ^ 2)

/-- Definitional equality for `kolmogorov3D2H1`. -/
theorem kolmogorov3D2H1_def :
    kolmogorov3D2H1 =
      (MvPolynomial.X 1 * MvPolynomial.X 2) *
        (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 ^ 2) :=
  rfl

/-- Evaluation of `kolmogorov3D2H1`. -/
@[simp, grind =]
theorem eval_kolmogorov3D2H1 (x : Fin 3 → ℝ) :
    MvPolynomial.eval x kolmogorov3D2H1 = (x 1 * x 2) * (x 0 * x 2 + x 0 ^ 2) := by
  simp [kolmogorov3D2H1_def]

/-- Second explicit polynomial first integral `H₂(x) = y z (x z - y)` for Example 10. -/
@[expose, nolint defsWithUnderscore] noncomputable def kolmogorov3D2H2 : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 1 * MvPolynomial.X 2) *
    (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1)

/-- Definitional equality for `kolmogorov3D2H2`. -/
theorem kolmogorov3D2H2_def :
    kolmogorov3D2H2 =
      (MvPolynomial.X 1 * MvPolynomial.X 2) *
        (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1) :=
  rfl

/-- Evaluation of `kolmogorov3D2H2`. -/
@[simp, grind =]
theorem eval_kolmogorov3D2H2 (x : Fin 3 → ℝ) :
    MvPolynomial.eval x kolmogorov3D2H2 = (x 1 * x 2) * (x 0 * x 2 - x 1) := by
  simp [kolmogorov3D2H2_def]

private lemma partialDeriv_kolmogorov3D2Phi_0 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov3D2Phi y 0) x =
      if j = 0 then 0 else if j = 1 then x 2 else x 1 := by
  have hfun : (fun y ↦ kolmogorov3D2Phi y 0) = fun y ↦ y 1 * y 2 := rfl
  rw [hfun, partialDeriv_mul j (by fun_prop) (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma partialDeriv_kolmogorov3D2Phi_1 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov3D2Phi y 1) x =
      if j = 0 then x 2 + 2 * x 0 else if j = 1 then 0 else x 0 := by
  have hfun : (fun y ↦ kolmogorov3D2Phi y 1) = fun y ↦ y 0 * y 2 + y 0 ^ 2 := rfl
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_mul j (by fun_prop) (by fun_prop),
    partialDeriv_pow_two j (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma partialDeriv_kolmogorov3D2Phi_2 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ kolmogorov3D2Phi y 2) x =
      if j = 0 then x 2 else if j = 1 then -1 else x 0 := by
  have hfun : (fun y ↦ kolmogorov3D2Phi y 2) = fun y ↦ y 0 * y 2 - y 1 := rfl
  rw [hfun]
  revert j
  rw [fin3_forall]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [partialDeriv_sub _ (by fun_prop) (by fun_prop),
      partialDeriv_mul _ (by fun_prop) (by fun_prop), partialDeriv_coord, partialDeriv_coord,
      partialDeriv_coord]; split_ifs <;> first | omega | ring)

/-- Exact adjugate pullback identity for Example 10. -/
theorem adjugate_kolmogorov3D2Phi_mulVec (x : Fin 3 → ℝ) :
    (coordJacobianMatrix kolmogorov3D2Phi x).adjugate *ᵥ kolmogorov3D2G (kolmogorov3D2Phi x) =
      kolmogorov3D2Field x := by
  rw [adjugate_coordJacobianMatrix_three_mulVec]
  simp only [partialDeriv_kolmogorov3D2Phi_0, partialDeriv_kolmogorov3D2Phi_1,
    partialDeriv_kolmogorov3D2Phi_2]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [kolmogorov3D2G_def, kolmogorov3D2Phi_def, kolmogorov3D2Field_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    split_ifs <;> first | omega | ring

/-- Explicit Jacobian determinant of `kolmogorov3D2Phi`. -/
theorem det_coordJacobianMatrix_kolmogorov3D2Phi (x : Fin 3 → ℝ) :
    (coordJacobianMatrix kolmogorov3D2Phi x).det =
      -2 * x 0 ^ 2 * x 2 - x 1 * x 2 - 2 * x 0 * x 1 := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_kolmogorov3D2Phi_0,
    partialDeriv_kolmogorov3D2Phi_1, partialDeriv_kolmogorov3D2Phi_2]
  split_ifs <;> first | omega | ring

private lemma analyticOnNhd_kolmogorov3D2Phi : AnalyticOnNhd ℝ kolmogorov3D2Phi Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i ↦ ?_
  fin_cases i
  · exact (analyticAt_coord 1 x).mul (analyticAt_coord 2 x)
  · exact ((analyticAt_coord 0 x).mul (analyticAt_coord 2 x)).add ((analyticAt_coord 0 x).pow 2)
  · exact ((analyticAt_coord 0 x).mul (analyticAt_coord 2 x)).sub (analyticAt_coord 1 x)

private lemma grad_mul_01 (u : Fin 3 → ℝ) :
    grad (fun v : Fin 3 → ℝ ↦ v 0 * v 1) u = ![u 1, u 0, 0] := by
  refine grad_eq_of_partialDeriv ?_ ?_ ?_ <;>
    rw [partialDeriv_mul _ (by fun_prop) (by fun_prop), partialDeriv_coord,
      partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma grad_mul_02 (u : Fin 3 → ℝ) :
    grad (fun v : Fin 3 → ℝ ↦ v 0 * v 2) u = ![u 2, 0, u 0] := by
  refine grad_eq_of_partialDeriv ?_ ?_ ?_ <;>
    rw [partialDeriv_mul _ (by fun_prop) (by fun_prop), partialDeriv_coord,
      partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma kolmogorov3D2_reduced_independent :
    IsFunctionallyIndependentOn
      ![fun u : Fin 3 → ℝ ↦ u 0 * u 1, fun u : Fin 3 → ℝ ↦ u 0 * u 2] Set.univ := by
  rw [isFunctionallyIndependentOn_pi_iff]
  refine ⟨{u : Fin 3 → ℝ | u 0 ≠ 0}, isFullMeasureOpenOn_coord_ne_zero 0, fun u hu ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, grad_mul_01, grad_mul_02,
    Matrix.cons_val_two, Matrix.tail_cons, mul_zero, add_zero, zero_add] at h1 h2
  have hu0 : u 0 ≠ 0 := hu
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  rcases hj with rfl | rfl
  · exact (mul_eq_zero.mp h1).resolve_right hu0
  · exact (mul_eq_zero.mp h2).resolve_right hu0

/-- Explicit polynomial first integrals `kolmogorov3D2H1`, `kolmogorov3D2H2` and their functional
independence on `Set.univ` for Example 10. -/
theorem kolmogorov3D2Field_polynomiallyFirstIntegrals :
    (∀ j : Fin 2,
      IsPolynomiallyFirstIntegralOn kolmogorov3D2Field
        (![kolmogorov3D2H1, kolmogorov3D2H2] j) Set.univ) ∧
      IsFunctionallyIndependentOn
        (fun j x ↦ MvPolynomial.eval x (![kolmogorov3D2H1, kolmogorov3D2H2] j)) Set.univ := by
  let I : Fin 2 → (Fin 3 → ℝ) → ℝ := ![fun u ↦ u 0 * u 1, fun u ↦ u 0 * u 2]
  have hdet : ∃ x : Fin 3 → ℝ, (coordJacobianMatrix kolmogorov3D2Phi x).det ≠ 0 := by
    refine ⟨![1, 1, 1], ?_⟩
    rw [det_coordJacobianMatrix_kolmogorov3D2Phi]
    norm_num
  have hI_cont : ∀ j : Fin 2, ContDiffOn ℝ ⊤ (I j) Set.univ :=
    Fin.forall_fin_two.mpr
      ⟨((contDiff_coord 0).mul (contDiff_coord 1)).contDiffOn,
        ((contDiff_coord 0).mul (contDiff_coord 2)).contDiffOn⟩
  have hI_orth : ∀ (j : Fin 2) (u : Fin 3 → ℝ),
      dotProduct (grad (I j) u) (kolmogorov3D2G u) = 0 :=
    Fin.forall_fin_two.mpr ⟨fun u ↦ by
      simp only [I, Matrix.cons_val_zero, grad_mul_01, kolmogorov3D2G_def, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring, fun u ↦ by
      simp only [I, Matrix.cons_val_one, Matrix.head_cons, grad_mul_02, kolmogorov3D2G_def,
        dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons]
      ring⟩
  refine pullback_polynomiallyFirstIntegrals_univ
    (Φ := kolmogorov3D2Phi) (G := kolmogorov3D2G) (I := I)
    (P := ![kolmogorov3D2H1, kolmogorov3D2H2])
    analyticOnNhd_kolmogorov3D2Phi hdet hI_cont hI_orth kolmogorov3D2_reduced_independent
    (fun x ↦ (adjugate_kolmogorov3D2Phi_mulVec x).symm) ?_
  intro j x
  fin_cases j <;> simp [I]

/-- Global polynomial complete integrability of the second 3D Kolmogorov system on `Set.univ`. -/
theorem kolmogorov3D2Field_polynomiallyCompletelyIntegrable :
    IsPolynomiallyCompletelyIntegrableOn kolmogorov3D2Field Set.univ := by
  obtain ⟨hfi, hind⟩ := kolmogorov3D2Field_polynomiallyFirstIntegrals
  exact ⟨![kolmogorov3D2H1, kolmogorov3D2H2], hfi, hind⟩

/-- Local `C^ω` complete integrability of `kolmogorov3D2Field` at `0`. -/
theorem kolmogorov3D2Field_locallyCompletelyIntegrableAt_zero :
    IsLocallyCompletelyIntegrableAt ⊤ kolmogorov3D2Field 0 :=
  (kolmogorov3D2Field_polynomiallyCompletelyIntegrable.isCompletelyIntegrableOn
    le_top).isLocallyCompletelyIntegrableAt isOpen_univ (mem_univ 0)

end Example10

/-! ### Example 11: Rössler system -/

section Example11

/-- Analytic map `Φ(x, y, z) = ((x^2 + y^2) / 2 + z, y, z)` for Example 11. -/
@[expose, nolint defsWithUnderscore] noncomputable def rosslerPhi (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 ^ 2 + x 1 ^ 2) / 2 + x 2, x 1, x 2]

/-- Definitional equality for `rosslerPhi`. -/
theorem rosslerPhi_def (x : Fin 3 → ℝ) :
    rosslerPhi x = ![(x 0 ^ 2 + x 1 ^ 2) / 2 + x 2, x 1, x 2] :=
  rfl

/-- Evaluation of `rosslerPhi`. -/
@[simp, grind =]
theorem rosslerPhi_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    rosslerPhi x i = ![(x 0 ^ 2 + x 1 ^ 2) / 2 + x 2, x 1, x 2] i :=
  rfl

/-- Reduced vector field `G(u, v, w) = (0, 1, w)` for Example 11. -/
@[expose, nolint defsWithUnderscore] def rosslerG (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 1, u 2]

/-- Definitional equality for `rosslerG`. -/
theorem rosslerG_def (u : Fin 3 → ℝ) : rosslerG u = ![0, 1, u 2] :=
  rfl

/-- Evaluation of `rosslerG`. -/
@[simp, grind =]
theorem rosslerG_apply (u : Fin 3 → ℝ) (i : Fin 3) : rosslerG u i = ![0, 1, u 2] i :=
  rfl

/-- Completely integrable Rössler vector field `(-y - z, x, x z)`. -/
@[expose, nolint defsWithUnderscore] def rosslerField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0, x 0 * x 2]

/-- Definitional equality for `rosslerField`. -/
theorem rosslerField_def (x : Fin 3 → ℝ) : rosslerField x = ![-x 1 - x 2, x 0, x 0 * x 2] :=
  rfl

/-- Evaluation of `rosslerField`. -/
@[simp, grind =]
theorem rosslerField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    rosslerField x i = ![-x 1 - x 2, x 0, x 0 * x 2] i :=
  rfl

/-- First explicit first integral `H₁(x, y, z) = (x^2 + y^2) / 2 + z` of the Rössler system. -/
@[expose, nolint defsWithUnderscore] noncomputable def rosslerH1 (x : Fin 3 → ℝ) : ℝ :=
  (x 0 ^ 2 + x 1 ^ 2) / 2 + x 2

/-- Definitional equality for `rosslerH1`. -/
theorem rosslerH1_def (x : Fin 3 → ℝ) : rosslerH1 x = (x 0 ^ 2 + x 1 ^ 2) / 2 + x 2 :=
  rfl

/-- Evaluation of `rosslerH1`. -/
@[simp, grind =]
theorem rosslerH1_apply (x : Fin 3 → ℝ) : rosslerH1 x = (x 0 ^ 2 + x 1 ^ 2) / 2 + x 2 :=
  rfl

/-- Second explicit Darboux first integral `H₂(x, y, z) = z * exp(-y)` of the Rössler system. -/
@[expose, nolint defsWithUnderscore] noncomputable def rosslerH2 (x : Fin 3 → ℝ) : ℝ :=
  x 2 * Real.exp (-x 1)

/-- Definitional equality for `rosslerH2`. -/
theorem rosslerH2_def (x : Fin 3 → ℝ) : rosslerH2 x = x 2 * Real.exp (-x 1) :=
  rfl

/-- Evaluation of `rosslerH2`. -/
@[simp, grind =]
theorem rosslerH2_apply (x : Fin 3 → ℝ) : rosslerH2 x = x 2 * Real.exp (-x 1) :=
  rfl

private lemma partialDeriv_rosslerPhi_0 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ rosslerPhi y 0) x =
      if j = 0 then x 0 else if j = 1 then x 1 else 1 := by
  have hfun : (fun y ↦ rosslerPhi y 0) = fun y ↦ (y 0 ^ 2 + y 1 ^ 2) / 2 + y 2 := rfl
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_div_const,
    partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_pow_two j (by fun_prop), partialDeriv_pow_two j (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma partialDeriv_rosslerPhi_1 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ rosslerPhi y 1) x = if j = 1 then 1 else 0 := by
  have hfun : (fun y ↦ rosslerPhi y 1) = fun y ↦ y 1 := rfl
  rw [hfun, partialDeriv_coord]

private lemma partialDeriv_rosslerPhi_2 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ rosslerPhi y 2) x = if j = 2 then 1 else 0 := by
  have hfun : (fun y ↦ rosslerPhi y 2) = fun y ↦ y 2 := rfl
  rw [hfun, partialDeriv_coord]

/-- Exact adjugate pullback identity for Example 11 (Rössler system). -/
theorem adjugate_rosslerPhi_mulVec (x : Fin 3 → ℝ) :
    (coordJacobianMatrix rosslerPhi x).adjugate *ᵥ rosslerG (rosslerPhi x) = rosslerField x := by
  rw [adjugate_coordJacobianMatrix_three_mulVec]
  simp only [partialDeriv_rosslerPhi_0, partialDeriv_rosslerPhi_1, partialDeriv_rosslerPhi_2]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [rosslerG_def, rosslerPhi_def, rosslerField_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    split_ifs <;> first | omega | ring

/-- Explicit Jacobian determinant `det(D(rosslerPhi)(x)) = x 0` for Example 11. -/
theorem det_coordJacobianMatrix_rosslerPhi (x : Fin 3 → ℝ) :
    (coordJacobianMatrix rosslerPhi x).det = x 0 := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_rosslerPhi_0, partialDeriv_rosslerPhi_1,
    partialDeriv_rosslerPhi_2]
  split_ifs <;> first | omega | ring

private lemma analyticOnNhd_rosslerPhi : AnalyticOnNhd ℝ rosslerPhi Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i ↦ ?_
  fin_cases i
  · exact ((((analyticAt_coord 0 x).pow 2).add ((analyticAt_coord 1 x).pow 2)).div
      analyticAt_const (by norm_num)).add (analyticAt_coord 2 x)
  · exact analyticAt_coord 1 x
  · exact analyticAt_coord 2 x

/-- Local `C^ω` complete integrability at `0` of the Rössler system. -/
theorem rosslerField_locallyCompletelyIntegrableAt_zero :
    IsLocallyCompletelyIntegrableAt ⊤ rosslerField 0 := by
  have hΦ0 : rosslerPhi 0 = 0 := by
    ext i
    fin_cases i <;> simp
  have hG0 : rosslerG 0 ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp at h1
  have hG : ContDiffOn ℝ ⊤ rosslerG Set.univ := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (contDiff_coord 2).contDiffOn
  have hW : IsFullMeasureOpenOn {x : Fin 3 → ℝ | x 0 ≠ 0} Set.univ :=
    isFullMeasureOpenOn_coord_ne_zero 0
  exact isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero (R := fun _ ↦ (1 : ℝ)) le_top
    isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0) hΦ0 hG0 hG
    (analyticOnNhd_rosslerPhi.contDiffOn isOpen_univ.uniqueDiffOn) hW
    (fun x hx ↦ by simpa [det_coordJacobianMatrix_rosslerPhi] using hx)
    (fun x _ ↦ by simpa only [one_smul] using (adjugate_rosslerPhi_mulVec x).symm)

private lemma grad_rosslerI0 (u : Fin 3 → ℝ) :
    grad (fun v : Fin 3 → ℝ ↦ v 0) u = ![1, 0, 0] := by
  refine grad_eq_of_partialDeriv ?_ ?_ ?_ <;>
    rw [partialDeriv_coord] <;>
    split_ifs <;> first | omega | rfl

private lemma grad_rosslerI1 (u : Fin 3 → ℝ) :
    grad (fun v : Fin 3 → ℝ ↦ v 2 * Real.exp (-v 1)) u =
      ![0, -(u 2 * Real.exp (-u 1)), Real.exp (-u 1)] := by
  refine grad_eq_of_partialDeriv ?_ ?_ ?_ <;>
    rw [partialDeriv_mul _ (by fun_prop) (by fun_prop),
      partialDeriv_exp_comp _ (by fun_prop), partialDeriv_neg, partialDeriv_coord,
      partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma rossler_reduced_independent :
    IsFunctionallyIndependentOn
      ![fun u : Fin 3 → ℝ ↦ u 0, fun u : Fin 3 → ℝ ↦ u 2 * Real.exp (-u 1)] Set.univ := by
  rw [isFunctionallyIndependentOn_pi_iff]
  refine ⟨Set.univ, isFullMeasureOpenOn_self isOpen_univ, fun u _ ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 := congrFun hc 0
  have h2 := congrFun hc 2
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, grad_rosslerI0, grad_rosslerI1,
    Matrix.cons_val_two, Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add] at h0 h2
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  rcases hj with rfl | rfl
  · exact h0
  · exact (mul_eq_zero.mp h2).resolve_right (Real.exp_ne_zero _)

/-- Explicit global `C^ω` first integrals `rosslerH1`, `rosslerH2` and their functional
independence on `Set.univ` for Example 11 (Rössler system). -/
theorem rosslerField_firstIntegrals :
    (∀ j : Fin 2, IsFirstIntegralOn ⊤ rosslerField (![rosslerH1, rosslerH2] j) Set.univ) ∧
      IsFunctionallyIndependentOn ![rosslerH1, rosslerH2] Set.univ := by
  let I : Fin 2 → (Fin 3 → ℝ) → ℝ :=
    ![fun u ↦ u 0, fun u ↦ u 2 * Real.exp (-u 1)]
  have hdet : ∃ x : Fin 3 → ℝ, (coordJacobianMatrix rosslerPhi x).det ≠ 0 := by
    refine ⟨![1, 0, 0], ?_⟩
    rw [det_coordJacobianMatrix_rosslerPhi]
    norm_num
  have hI_cont : ∀ j : Fin 2, ContDiffOn ℝ ⊤ (I j) Set.univ :=
    Fin.forall_fin_two.mpr
      ⟨(contDiff_coord 0).contDiffOn,
        ((contDiff_coord 2).mul (Real.contDiff_exp.comp (contDiff_coord 1).neg)).contDiffOn⟩
  have hI_orth : ∀ (j : Fin 2) (u : Fin 3 → ℝ), dotProduct (grad (I j) u) (rosslerG u) = 0 :=
    Fin.forall_fin_two.mpr ⟨fun u ↦ by
      simp only [I, Matrix.cons_val_zero, grad_rosslerI0, rosslerG_def, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring, fun u ↦ by
      simp only [I, Matrix.cons_val_one, Matrix.head_cons, grad_rosslerI1, rosslerG_def,
        dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons]
      ring⟩
  obtain ⟨hfi, hind⟩ := pullback_completelyIntegrable_univ
    analyticOnNhd_rosslerPhi hdet hI_cont hI_orth rossler_reduced_independent
    (fun x ↦ (adjugate_rosslerPhi_mulVec x).symm)
  have heq : (fun j : Fin 2 ↦ I j ∘ rosslerPhi) = ![rosslerH1, rosslerH2] := by
    ext j x
    fin_cases j <;> simp [I]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hfj := hfi j
    have heqj : I j ∘ rosslerPhi = ![rosslerH1, rosslerH2] j := congrFun heq j
    rwa [heqj] at hfj
  · rwa [heq] at hind

/-- Global `C^ω` complete integrability of the Rössler system on `Set.univ`. -/
theorem rosslerField_completelyIntegrableOn_univ :
    IsCompletelyIntegrableOn ⊤ rosslerField Set.univ := by
  rw [isCompletelyIntegrableOn_pi_iff]
  exact ⟨![rosslerH1, rosslerH2], rosslerField_firstIntegrals⟩

end Example11

/-! ### Example 12: Rikitake system -/

section Example12

/-- Polynomial map `Φ(x, y, z) = ((x + y) / 2, y - x, x^2 + z^2)` for Example 12. -/
@[expose, nolint defsWithUnderscore] noncomputable def rikitakePhi (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 + x 1) / 2, x 1 - x 0, x 0 ^ 2 + x 2 ^ 2]

/-- Definitional equality for `rikitakePhi`. -/
theorem rikitakePhi_def (x : Fin 3 → ℝ) :
    rikitakePhi x = ![(x 0 + x 1) / 2, x 1 - x 0, x 0 ^ 2 + x 2 ^ 2] :=
  rfl

/-- Evaluation of `rikitakePhi`. -/
@[simp, grind =]
theorem rikitakePhi_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    rikitakePhi x i = ![(x 0 + x 1) / 2, x 1 - x 0, x 0 ^ 2 + x 2 ^ 2] i :=
  rfl

/-- Reduced vector field `G(u, v, w) = (u / 2, -v / 2, 1)` for Example 12. -/
@[expose, nolint defsWithUnderscore] noncomputable def rikitakeG (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 / 2, -u 1 / 2, 1]

/-- Definitional equality for `rikitakeG`. -/
theorem rikitakeG_def (u : Fin 3 → ℝ) : rikitakeG u = ![u 0 / 2, -u 1 / 2, 1] :=
  rfl

/-- Evaluation of `rikitakeG`. -/
@[simp, grind =]
theorem rikitakeG_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    rikitakeG u i = ![u 0 / 2, -u 1 / 2, 1] i :=
  rfl

/-- Completely integrable Rikitake vector field `(y z, x z, 1 - x y)`. -/
@[expose, nolint defsWithUnderscore] def rikitakeField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * x 2, x 0 * x 2, 1 - x 0 * x 1]

/-- Definitional equality for `rikitakeField`. -/
theorem rikitakeField_def (x : Fin 3 → ℝ) :
    rikitakeField x = ![x 1 * x 2, x 0 * x 2, 1 - x 0 * x 1] :=
  rfl

/-- Evaluation of `rikitakeField`. -/
@[simp, grind =]
theorem rikitakeField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    rikitakeField x i = ![x 1 * x 2, x 0 * x 2, 1 - x 0 * x 1] i :=
  rfl

/-- First explicit first integral `H₁(x, y, z) = (y^2 - x^2) / 2` of the Rikitake system. -/
@[expose, nolint defsWithUnderscore] noncomputable def rikitakeH1 (x : Fin 3 → ℝ) : ℝ :=
  (x 1 ^ 2 - x 0 ^ 2) / 2

/-- Definitional equality for `rikitakeH1`. -/
theorem rikitakeH1_def (x : Fin 3 → ℝ) : rikitakeH1 x = (x 1 ^ 2 - x 0 ^ 2) / 2 :=
  rfl

/-- Evaluation of `rikitakeH1`. -/
@[simp, grind =]
theorem rikitakeH1_apply (x : Fin 3 → ℝ) : rikitakeH1 x = (x 1 ^ 2 - x 0 ^ 2) / 2 :=
  rfl

/-- Second explicit Darboux first integral `H₂(x, y, z) = (y - x)^2 * exp(x^2 + z^2)` of the
Rikitake system. -/
@[expose, nolint defsWithUnderscore] noncomputable def rikitakeH2 (x : Fin 3 → ℝ) : ℝ :=
  (x 1 - x 0) ^ 2 * Real.exp (x 0 ^ 2 + x 2 ^ 2)

/-- Definitional equality for `rikitakeH2`. -/
theorem rikitakeH2_def (x : Fin 3 → ℝ) :
    rikitakeH2 x = (x 1 - x 0) ^ 2 * Real.exp (x 0 ^ 2 + x 2 ^ 2) :=
  rfl

/-- Evaluation of `rikitakeH2`. -/
@[simp, grind =]
theorem rikitakeH2_apply (x : Fin 3 → ℝ) :
    rikitakeH2 x = (x 1 - x 0) ^ 2 * Real.exp (x 0 ^ 2 + x 2 ^ 2) :=
  rfl

private lemma partialDeriv_rikitakePhi_0 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ rikitakePhi y 0) x =
      if j = 0 then 1 / 2 else if j = 1 then 1 / 2 else 0 := by
  have hfun : (fun y ↦ rikitakePhi y 0) = fun y ↦ (y 0 + y 1) / 2 := rfl
  rw [hfun, partialDeriv_div_const, partialDeriv_add j (by fun_prop) (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | norm_num

private lemma partialDeriv_rikitakePhi_1 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ rikitakePhi y 1) x =
      if j = 0 then -1 else if j = 1 then 1 else 0 := by
  have hfun : (fun y ↦ rikitakePhi y 1) = fun y ↦ y 1 - y 0 := rfl
  rw [hfun, partialDeriv_sub j (by fun_prop) (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | norm_num

private lemma partialDeriv_rikitakePhi_2 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ rikitakePhi y 2) x =
      if j = 0 then 2 * x 0 else if j = 1 then 0 else 2 * x 2 := by
  have hfun : (fun y ↦ rikitakePhi y 2) = fun y ↦ y 0 ^ 2 + y 2 ^ 2 := rfl
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_pow_two j (by fun_prop), partialDeriv_pow_two j (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

/-- Exact adjugate pullback identity for Example 12 (Rikitake system). -/
theorem adjugate_rikitakePhi_mulVec (x : Fin 3 → ℝ) :
    (coordJacobianMatrix rikitakePhi x).adjugate *ᵥ rikitakeG (rikitakePhi x) =
      rikitakeField x := by
  rw [adjugate_coordJacobianMatrix_three_mulVec]
  simp only [partialDeriv_rikitakePhi_0, partialDeriv_rikitakePhi_1, partialDeriv_rikitakePhi_2]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [rikitakeG_def, rikitakePhi_def, rikitakeField_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    split_ifs <;> first | omega | ring

/-- Explicit Jacobian determinant `det(D(rikitakePhi)(x)) = 2 * x 2` for Example 12. -/
theorem det_coordJacobianMatrix_rikitakePhi (x : Fin 3 → ℝ) :
    (coordJacobianMatrix rikitakePhi x).det = 2 * x 2 := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_rikitakePhi_0, partialDeriv_rikitakePhi_1,
    partialDeriv_rikitakePhi_2]
  split_ifs <;> first | omega | ring

/-- The point `![1, 1, 0]` is a singular point of the Rikitake vector field. -/
theorem rikitakeField_singular_point : rikitakeField ![1, 1, 0] = 0 := by
  ext i
  fin_cases i <;> simp

private lemma analyticOnNhd_rikitakePhi : AnalyticOnNhd ℝ rikitakePhi Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i ↦ ?_
  fin_cases i
  · exact ((analyticAt_coord 0 x).add (analyticAt_coord 1 x)).div analyticAt_const (by norm_num)
  · exact (analyticAt_coord 1 x).sub (analyticAt_coord 0 x)
  · exact ((analyticAt_coord 0 x).pow 2).add ((analyticAt_coord 2 x).pow 2)

/-- Local `C^ω` complete integrability of the Rikitake system at the singular point `![1, 1, 0]`. -/
theorem rikitakeField_locallyCompletelyIntegrableAt_singular :
    IsLocallyCompletelyIntegrableAt ⊤ rikitakeField ![1, 1, 0] := by
  have hΦp : rikitakePhi ![1, 1, 0] = ![1, 0, 1] := by
    ext i
    fin_cases i <;> norm_num
  have hGq : rikitakeG ![1, 0, 1] ≠ 0 := fun h ↦ by
    have h2 := congrFun h 2
    simp at h2
  have hG : ContDiffOn ℝ ⊤ rikitakeG Set.univ := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact ((contDiff_coord 0).div_const 2).contDiffOn
    · exact ((contDiff_coord 1).neg.div_const 2).contDiffOn
    · exact contDiffOn_const
  have hW : IsFullMeasureOpenOn {x : Fin 3 → ℝ | x 2 ≠ 0} Set.univ :=
    isFullMeasureOpenOn_coord_ne_zero 2
  exact isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero (R := fun _ ↦ (1 : ℝ)) le_top
    isOpen_univ isOpen_univ (mem_univ ![1, 1, 0]) (mem_univ ![1, 0, 1]) hΦp hGq hG
    (analyticOnNhd_rikitakePhi.contDiffOn isOpen_univ.uniqueDiffOn) hW
    (fun x hx ↦ by
      rw [det_coordJacobianMatrix_rikitakePhi]
      exact mul_ne_zero two_ne_zero hx)
    (fun x _ ↦ by simpa only [one_smul] using (adjugate_rikitakePhi_mulVec x).symm)

private lemma grad_rikitakeI1 (u : Fin 3 → ℝ) :
    grad (fun v : Fin 3 → ℝ ↦ v 1 ^ 2 * Real.exp (v 2)) u =
      ![0, 2 * u 1 * Real.exp (u 2), u 1 ^ 2 * Real.exp (u 2)] := by
  refine grad_eq_of_partialDeriv ?_ ?_ ?_ <;>
    rw [partialDeriv_mul _ (by fun_prop) (by fun_prop), partialDeriv_pow_two _ (by fun_prop),
      partialDeriv_exp_comp _ (by fun_prop), partialDeriv_coord, partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma rikitake_reduced_independent :
    IsFunctionallyIndependentOn
      ![fun u : Fin 3 → ℝ ↦ u 0 * u 1, fun u : Fin 3 → ℝ ↦ u 1 ^ 2 * Real.exp (u 2)] Set.univ := by
  rw [isFunctionallyIndependentOn_pi_iff]
  refine ⟨{u : Fin 3 → ℝ | u 1 ≠ 0}, isFullMeasureOpenOn_coord_ne_zero 1, fun u hu ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 := congrFun hc 0
  have h2 := congrFun hc 2
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, grad_mul_01, grad_rikitakeI1,
    Matrix.cons_val_two, Matrix.tail_cons, mul_zero, add_zero, zero_add] at h0 h2
  have hu1 : u 1 ≠ 0 := hu
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  rcases hj with rfl | rfl
  · exact (mul_eq_zero.mp h0).resolve_right hu1
  · exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero (pow_ne_zero 2 hu1) (Real.exp_ne_zero _))

/-- Explicit global `C^ω` first integrals `rikitakeH1`, `rikitakeH2` and their functional
independence on `Set.univ` for Example 12 (Rikitake system). -/
theorem rikitakeField_firstIntegrals :
    (∀ j : Fin 2, IsFirstIntegralOn ⊤ rikitakeField (![rikitakeH1, rikitakeH2] j) Set.univ) ∧
      IsFunctionallyIndependentOn ![rikitakeH1, rikitakeH2] Set.univ := by
  let I : Fin 2 → (Fin 3 → ℝ) → ℝ :=
    ![fun u ↦ u 0 * u 1, fun u ↦ u 1 ^ 2 * Real.exp (u 2)]
  have hdet : ∃ x : Fin 3 → ℝ, (coordJacobianMatrix rikitakePhi x).det ≠ 0 := by
    refine ⟨![0, 0, 1], ?_⟩
    rw [det_coordJacobianMatrix_rikitakePhi]
    norm_num
  have hI_cont : ∀ j : Fin 2, ContDiffOn ℝ ⊤ (I j) Set.univ :=
    Fin.forall_fin_two.mpr
      ⟨((contDiff_coord 0).mul (contDiff_coord 1)).contDiffOn,
        (((contDiff_coord 1).pow 2).mul (Real.contDiff_exp.comp (contDiff_coord 2))).contDiffOn⟩
  have hI_orth : ∀ (j : Fin 2) (u : Fin 3 → ℝ), dotProduct (grad (I j) u) (rikitakeG u) = 0 :=
    Fin.forall_fin_two.mpr ⟨fun u ↦ by
      simp only [I, Matrix.cons_val_zero, grad_mul_01, rikitakeG_def, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring, fun u ↦ by
      simp only [I, Matrix.cons_val_one, Matrix.head_cons, grad_rikitakeI1, rikitakeG_def,
        dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons]
      ring⟩
  obtain ⟨hfi, hind⟩ := pullback_completelyIntegrable_univ
    analyticOnNhd_rikitakePhi hdet hI_cont hI_orth rikitake_reduced_independent
    (fun x ↦ (adjugate_rikitakePhi_mulVec x).symm)
  have heq : (fun j : Fin 2 ↦ I j ∘ rikitakePhi) = ![rikitakeH1, rikitakeH2] := by
    ext j x
    fin_cases j
    · simp [I]
      ring
    · simp [I]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hfj := hfi j
    have heqj : I j ∘ rikitakePhi = ![rikitakeH1, rikitakeH2] j := congrFun heq j
    rwa [heqj] at hfj
  · rwa [heq] at hind

/-- Global `C^ω` complete integrability of the Rikitake system on `Set.univ`. -/
theorem rikitakeField_completelyIntegrableOn_univ :
    IsCompletelyIntegrableOn ⊤ rikitakeField Set.univ := by
  rw [isCompletelyIntegrableOn_pi_iff]
  exact ⟨![rikitakeH1, rikitakeH2], rikitakeField_firstIntegrals⟩

end Example12

/-! ### Example 14: Degenerate-differential 3D system -/

section Example14

/-- Degenerate polynomial map `Φ(x, y, z) = (x z - y^2, y z - y^2, x z - y z)` for Example 14. -/
@[expose, nolint defsWithUnderscore] def degenerate3DPhi (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * x 2 - x 1 ^ 2, x 1 * x 2 - x 1 ^ 2, x 0 * x 2 - x 1 * x 2]

/-- Definitional equality for `degenerate3DPhi`. -/
theorem degenerate3DPhi_def (x : Fin 3 → ℝ) :
    degenerate3DPhi x = ![x 0 * x 2 - x 1 ^ 2, x 1 * x 2 - x 1 ^ 2, x 0 * x 2 - x 1 * x 2] :=
  rfl

/-- Evaluation of `degenerate3DPhi`. -/
@[simp, grind =]
theorem degenerate3DPhi_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    degenerate3DPhi x i =
      ![x 0 * x 2 - x 1 ^ 2, x 1 * x 2 - x 1 ^ 2, x 0 * x 2 - x 1 * x 2] i :=
  rfl

/-- Constant reduced vector field `G(u) = (0, 0, 1)` for Example 14. -/
@[expose, nolint defsWithUnderscore] def degenerate3DG (_ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, 1]

/-- Definitional equality for `degenerate3DG`. -/
theorem degenerate3DG_def (u : Fin 3 → ℝ) : degenerate3DG u = ![0, 0, 1] :=
  rfl

/-- Evaluation of `degenerate3DG`. -/
@[simp, grind =]
theorem degenerate3DG_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    degenerate3DG u i = ![0, 0, 1] i :=
  rfl

/-- Degenerate-differential 3D polynomial vector field
`(2 x y - x z - 2 y^2, -y z, -2 y z + z^2)`. -/
@[expose, nolint defsWithUnderscore] def degenerate3DField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * x 0 * x 1 - x 0 * x 2 - 2 * x 1 ^ 2, -x 1 * x 2, -2 * x 1 * x 2 + x 2 ^ 2]

/-- Definitional equality for `degenerate3DField`. -/
theorem degenerate3DField_def (x : Fin 3 → ℝ) :
    degenerate3DField x =
      ![2 * x 0 * x 1 - x 0 * x 2 - 2 * x 1 ^ 2, -x 1 * x 2, -2 * x 1 * x 2 + x 2 ^ 2] :=
  rfl

/-- Evaluation of `degenerate3DField`. -/
@[simp, grind =]
theorem degenerate3DField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    degenerate3DField x i =
      ![2 * x 0 * x 1 - x 0 * x 2 - 2 * x 1 ^ 2, -x 1 * x 2, -2 * x 1 * x 2 + x 2 ^ 2] i :=
  rfl

/-- First explicit polynomial first integral `H₁(x, y, z) = x z - y^2` for Example 14. -/
@[expose, nolint defsWithUnderscore] noncomputable def degenerate3DH1 : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

/-- Definitional equality for `degenerate3DH1`. -/
theorem degenerate3DH1_def :
    degenerate3DH1 = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :=
  rfl

/-- Evaluation of `degenerate3DH1`. -/
@[simp, grind =]
theorem eval_degenerate3DH1 (x : Fin 3 → ℝ) :
    MvPolynomial.eval x degenerate3DH1 = x 0 * x 2 - x 1 ^ 2 := by
  simp [degenerate3DH1_def]

/-- Second explicit polynomial first integral `H₂(x, y, z) = y z - y^2` for Example 14. -/
@[expose, nolint defsWithUnderscore] noncomputable def degenerate3DH2 : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

/-- Definitional equality for `degenerate3DH2`. -/
theorem degenerate3DH2_def :
    degenerate3DH2 = MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :=
  rfl

/-- Evaluation of `degenerate3DH2`. -/
@[simp, grind =]
theorem eval_degenerate3DH2 (x : Fin 3 → ℝ) :
    MvPolynomial.eval x degenerate3DH2 = x 1 * x 2 - x 1 ^ 2 := by
  simp [degenerate3DH2_def]

private lemma partialDeriv_degenerate3DPhi_0 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ degenerate3DPhi y 0) x =
      if j = 0 then x 2 else if j = 1 then -2 * x 1 else x 0 := by
  have hfun : (fun y ↦ degenerate3DPhi y 0) = fun y ↦ y 0 * y 2 - y 1 ^ 2 := rfl
  rw [hfun, partialDeriv_sub j (by fun_prop) (by fun_prop),
    partialDeriv_mul j (by fun_prop) (by fun_prop), partialDeriv_pow_two j (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma partialDeriv_degenerate3DPhi_1 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ degenerate3DPhi y 1) x =
      if j = 0 then 0 else if j = 1 then x 2 - 2 * x 1 else x 1 := by
  have hfun : (fun y ↦ degenerate3DPhi y 1) = fun y ↦ y 1 * y 2 - y 1 ^ 2 := rfl
  rw [hfun, partialDeriv_sub j (by fun_prop) (by fun_prop),
    partialDeriv_mul j (by fun_prop) (by fun_prop), partialDeriv_pow_two j (by fun_prop)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [partialDeriv_coord] <;>
    split_ifs <;> first | omega | ring

private lemma partialDeriv_degenerate3DPhi_2 (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ degenerate3DPhi y 2) x =
      if j = 0 then x 2 else if j = 1 then -x 2 else x 0 - x 1 := by
  have hfun : (fun y ↦ degenerate3DPhi y 2) = fun y ↦ y 0 * y 2 - y 1 * y 2 := rfl
  rw [hfun]
  revert j
  rw [fin3_forall]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [partialDeriv_sub _ (by fun_prop) (by fun_prop),
      partialDeriv_mul _ (by fun_prop) (by fun_prop),
      partialDeriv_mul _ (by fun_prop) (by fun_prop), partialDeriv_coord, partialDeriv_coord,
      partialDeriv_coord]; split_ifs <;> first | omega | ring)

/-- Exact adjugate pullback identity for Example 14. -/
theorem adjugate_degenerate3DPhi_mulVec (x : Fin 3 → ℝ) :
    (coordJacobianMatrix degenerate3DPhi x).adjugate *ᵥ degenerate3DG (degenerate3DPhi x) =
      degenerate3DField x := by
  rw [adjugate_coordJacobianMatrix_three_mulVec]
  simp only [partialDeriv_degenerate3DPhi_0, partialDeriv_degenerate3DPhi_1,
    partialDeriv_degenerate3DPhi_2]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [degenerate3DG_def, degenerate3DField_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    split_ifs <;> first | omega | ring

/-- The Jacobian determinant of `degenerate3DPhi` vanishes identically. -/
theorem det_coordJacobianMatrix_degenerate3DPhi (x : Fin 3 → ℝ) :
    (coordJacobianMatrix degenerate3DPhi x).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_degenerate3DPhi_0,
    partialDeriv_degenerate3DPhi_1, partialDeriv_degenerate3DPhi_2]
  split_ifs <;> first | omega | ring

/-- The map `degenerate3DPhi` does not preserve dimension on `Set.univ`, since its image lies in
the hyperplane `u 0 - u 1 - u 2 = 0`. -/
theorem not_preservesDimensionOn_degenerate3DPhi :
    ¬ PreservesDimensionOn degenerate3DPhi Set.univ := by
  intro h
  obtain ⟨y, hy⟩ := h Set.univ Subset.rfl isOpen_univ univ_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  obtain ⟨x, _, rfl⟩ := interior_subset hy
  let y' : Fin 3 → ℝ :=
    ![degenerate3DPhi x 0, degenerate3DPhi x 1, degenerate3DPhi x 2 + r / 2]
  have hy'_ball : y' ∈ Metric.ball (degenerate3DPhi x) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · simpa [y'] using hr
    · simpa [y'] using hr
    · dsimp [y']
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
  obtain ⟨x', _, hx'⟩ := interior_subset (hball hy'_ball)
  have hrel : ∀ z : Fin 3 → ℝ,
      degenerate3DPhi z 0 - degenerate3DPhi z 1 - degenerate3DPhi z 2 = 0 := fun z ↦ by
    simp only [degenerate3DPhi_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have h0 := congrFun hx' 0
  have h1 := congrFun hx' 1
  have h2 := congrFun hx' 2
  have hz' := hrel x'
  have hz := hrel x
  dsimp [y'] at h0 h1 h2
  linarith

private lemma grad_degenerate3DH1 (x : Fin 3 → ℝ) :
    grad (fun y ↦ MvPolynomial.eval y degenerate3DH1) x = ![x 2, -2 * x 1, x 0] := by
  have hev0 : (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y degenerate3DH1) =
      fun y ↦ degenerate3DPhi y 0 := funext fun y ↦ by simp
  refine grad_eq_of_partialDeriv ?_ ?_ ?_ <;>
    rw [hev0, partialDeriv_degenerate3DPhi_0] <;>
    split_ifs <;> first | omega | rfl

private lemma grad_degenerate3DH2 (x : Fin 3 → ℝ) :
    grad (fun y ↦ MvPolynomial.eval y degenerate3DH2) x = ![0, x 2 - 2 * x 1, x 1] := by
  have hev1 : (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y degenerate3DH2) =
      fun y ↦ degenerate3DPhi y 1 := funext fun y ↦ by simp
  refine grad_eq_of_partialDeriv ?_ ?_ ?_ <;>
    rw [hev1, partialDeriv_degenerate3DPhi_1] <;>
    split_ifs <;> first | omega | rfl

/-- Explicit polynomial first integrals `degenerate3DH1`, `degenerate3DH2` and their functional
independence on `Set.univ` for Example 14. -/
theorem degenerate3DField_polynomiallyFirstIntegrals :
    (∀ j : Fin 2,
      IsPolynomiallyFirstIntegralOn degenerate3DField
        (![degenerate3DH1, degenerate3DH2] j) Set.univ) ∧
      IsFunctionallyIndependentOn
        (fun j x ↦ MvPolynomial.eval x (![degenerate3DH1, degenerate3DH2] j)) Set.univ := by
  have hind : IsFunctionallyIndependentOn
      (fun j x ↦ MvPolynomial.eval x (![degenerate3DH1, degenerate3DH2] j)) Set.univ := by
    rw [isFunctionallyIndependentOn_pi_iff]
    refine ⟨{x : Fin 3 → ℝ | x 2 ≠ 0}, isFullMeasureOpenOn_coord_ne_zero 2, fun x hx ↦ ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, grad_degenerate3DH1,
      grad_degenerate3DH2, Matrix.cons_val_two, Matrix.tail_cons, mul_zero, add_zero] at h0 h1 h2
    have hx2 : x 2 ≠ 0 := hx
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hx2
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_mul, zero_add] at h1 h2
      have hlin : c 1 * x 2 = 0 := by linear_combination h1 + 2 * h2
      exact (mul_eq_zero.mp hlin).resolve_right hx2
    have hj : j = 0 ∨ j = 1 := by revert j; decide
    rcases hj with rfl | rfl
    · exact hc0
    · exact hc1
  refine ⟨fun j ↦ ?_, hind⟩
  rw [isPolynomiallyFirstIntegralOn_iff_grad]
  refine ⟨hind.isLocallyNonconstantOn isOpen_univ j, ?_⟩
  revert j
  rw [Fin.forall_fin_two]
  exact ⟨fun x _ ↦ by
    simp only [Matrix.cons_val_zero, grad_degenerate3DH1, degenerate3DField_def, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring, fun x _ ↦ by
    simp only [Matrix.cons_val_one, Matrix.head_cons, grad_degenerate3DH2, degenerate3DField_def,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons]
    ring⟩

/-- Global polynomial complete integrability of the degenerate-differential 3D system on
`Set.univ`. -/
theorem degenerate3DField_polynomiallyCompletelyIntegrable :
    IsPolynomiallyCompletelyIntegrableOn degenerate3DField Set.univ := by
  obtain ⟨hfi, hind⟩ := degenerate3DField_polynomiallyFirstIntegrals
  exact ⟨![degenerate3DH1, degenerate3DH2], hfi, hind⟩

end Example14

end Papers.arxiv_2501_17946
