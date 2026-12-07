module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Spectral, Contour, and Preconditioning Definitions for `arXiv:2510.25571v1`

This module defines the spectral quantities, complexified matrix resolvents, rectangular and
segment arc-length integrals (`F`, `F₁`, `M₁`, `M₃`, `N₂`, `N₄`, `F₁^{[L]}`), interaction
functionals, and low-rank-plus-regularization preconditioner for Phuc Tran and Nisheeth K. Vishnoi,
*"Perturbation Bounds for Low-Rank Inverse Approximations under Noise"* (`arXiv:2510.25571v1`),
built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix`,
`Matrix.truncatedSVD`, `Matrix.IsHermitian.eigenvalues₀`, `Matrix.singularValue`,
`Matrix.toComplex`, `Matrix.pinv`, `Matrix.pcgPrecondMatrix`, and `Matrix.pcgIterate`).

## Main declarations

- `eigGap`: `0`-indexed descending eigenvalue gap `λ_k - λ_{k+1}` of a real symmetric matrix.
- `complexResolvent`: `(z • 1 - A.toComplex)⁻¹` on `Matrix ι ι ℂ` for a real matrix `A`.
- `resolventDiffIntegrand`: `z⁻¹ • (complexResolvent Atil z - complexResolvent A z)`.
- `firstOrderIntegrand`: `z⁻¹ • (complexResolvent A z * E.toComplex * complexResolvent A z)`.
- `vertArcIntegral`, `horizArcIntegral`, `rectArcIntegral`: arc-length integrals (`|dz|`) along
  vertical segments, horizontal segments, and four-sided axis-aligned rectangles.
- `contourF`, `contourF1`: contour perturbation functional `F` and first-order functional `F₁` on a
  rectangle `[x₀, x₁] × [-T, T]`.
- `interactionParam`: spectral interaction maximum `max_{i, j ∈ I} |⟨u_i, E u_j⟩|` with respect to
  an orthonormal eigenbasis `u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)`.
- `lowRankRegPrecond`: low-rank-plus-regularization preconditioner
  `M = (Ã⁻¹)_p + τ U_⊥ U_⊥ᵀ` (used with `Matrix.pcgPrecondMatrix` and `Matrix.pcgIterate`).

## Source correspondence

- `inverse-arxiv.tex`, lines 470–488, 594–674, 779–805, 906–945,
  982–997, 1410–1428, and 1922–1958 (Appendix H, Notation table).

## Formalization notes

None in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

section SpectralDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Descending eigenvalue gap `δ_k = λ_k(A) - λ_{k + 1}(A)` (with `0`-indexed `k`, corresponding to
the paper's `1`-indexed `δ_{k + 1} = λ_{k + 1} - λ_{k + 2}`) when `k + 1 < Fintype.card ι`, and `0`
otherwise. -/
noncomputable def eigGap {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) : ℝ :=
  if hk : k + 1 < Fintype.card ι then
    hA.eigenvalues₀ ⟨k, Nat.lt_of_succ_lt hk⟩ - hA.eigenvalues₀ ⟨k + 1, hk⟩
  else 0

theorem eigGap_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) :
    eigGap hA k =
      if hk : k + 1 < Fintype.card ι then
        hA.eigenvalues₀ ⟨k, Nat.lt_of_succ_lt hk⟩ - hA.eigenvalues₀ ⟨k + 1, hk⟩
      else 0 := by rfl

@[simp]
theorem eigGap_of_lt {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {k : ℕ}
    (hk : k + 1 < Fintype.card ι) :
    eigGap hA k = hA.eigenvalues₀ ⟨k, Nat.lt_of_succ_lt hk⟩ - hA.eigenvalues₀ ⟨k + 1, hk⟩ := by
  simp [eigGap_def, hk]

theorem eigGap_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) :
    0 ≤ eigGap hA k := by
  rw [eigGap_def]
  split_ifs with hk
  · exact sub_nonneg.mpr (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_succ k)))
  · exact le_rfl

/-- Complexified resolvent `(z • 1 - A.toComplex)⁻¹` matching the paper's `(z I - A)⁻¹` sign
convention. -/
noncomputable def complexResolvent (A : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  (z • (1 : Matrix ι ι ℂ) - A.toComplex)⁻¹

theorem complexResolvent_def (A : Matrix ι ι ℝ) (z : ℂ) :
    complexResolvent A z = (z • (1 : Matrix ι ι ℂ) - A.toComplex)⁻¹ := by rfl

theorem complexResolvent_eq_neg_inv_sub (A : Matrix ι ι ℝ) (z : ℂ) :
    complexResolvent A z = -(A.toComplex - z • (1 : Matrix ι ι ℂ))⁻¹ := by
  rw [complexResolvent_def, ← neg_sub A.toComplex (z • 1)]
  set M := A.toComplex - z • (1 : Matrix ι ι ℂ)
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [neg_mul_neg, Matrix.nonsing_inv_mul M hM]
  · have hneg : ¬ IsUnit (-M).det := by
      intro h
      rw [Matrix.det_neg, IsUnit.mul_iff] at h
      exact hM h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit (-M) hneg,
      Matrix.nonsing_inv_apply_not_isUnit M hM, neg_zero]

/-- Integrand `z⁻¹ • ((zI - Ã)⁻¹ - (zI - A)⁻¹)` of the contour perturbation representation. -/
noncomputable def resolventDiffIntegrand (A Atil : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  z⁻¹ • (complexResolvent Atil z - complexResolvent A z)

theorem resolventDiffIntegrand_def (A Atil : Matrix ι ι ℝ) (z : ℂ) :
    resolventDiffIntegrand A Atil z =
      z⁻¹ • (complexResolvent Atil z - complexResolvent A z) := by rfl

/-- First-order contour integrand `z⁻¹ • ((zI - A)⁻¹ * E * (zI - A)⁻¹)`. -/
noncomputable def firstOrderIntegrand (A E : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  z⁻¹ • (complexResolvent A z * E.toComplex * complexResolvent A z)

theorem firstOrderIntegrand_def (A E : Matrix ι ι ℝ) (z : ℂ) :
    firstOrderIntegrand A E z =
      z⁻¹ • (complexResolvent A z * E.toComplex * complexResolvent A z) := by rfl

/-- Interaction parameter `x = max_{i, j ∈ I} |⟨u i, E (u j)⟩|` over an index subset `I : Finset κ`
with respect to an orthonormal basis `u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)` (equal to `0`
when `I` is empty). -/
noncomputable def interactionParam {κ : Type*} [Fintype κ]
    (u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (E : Matrix ι ι ℝ) (I : Finset κ) : ℝ :=
  if hI : (I ×ˢ I).Nonempty then
    (I ×ˢ I).sup' hI (fun p ↦ |⟪u p.1, E.toEuclideanLin (u p.2)⟫_ℝ|)
  else 0

theorem interactionParam_def {κ : Type*} [Fintype κ]
    (u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (E : Matrix ι ι ℝ) (I : Finset κ) :
    interactionParam u E I =
      if hI : (I ×ˢ I).Nonempty then
        (I ×ˢ I).sup' hI (fun p ↦ |⟪u p.1, E.toEuclideanLin (u p.2)⟫_ℝ|)
      else 0 := by rfl

theorem interactionParam_nonneg {κ : Type*} [Fintype κ]
    (u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (E : Matrix ι ι ℝ) (I : Finset κ) :
    0 ≤ interactionParam u E I := by
  rw [interactionParam_def]
  split_ifs with hI
  · obtain ⟨p, hp⟩ := hI
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun q : κ × κ ↦ |⟪u q.1, E.toEuclideanLin (u q.2)⟫_ℝ|) hp)
  · exact le_rfl

theorem abs_inner_le_interactionParam {κ : Type*} [Fintype κ]
    (u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (E : Matrix ι ι ℝ) {I : Finset κ} {i j : κ}
    (hi : i ∈ I) (hj : j ∈ I) :
    |⟪u i, E.toEuclideanLin (u j)⟫_ℝ| ≤ interactionParam u E I := by
  have hmem : (i, j) ∈ I ×ˢ I := Finset.mem_product.mpr ⟨hi, hj⟩
  have hne : (I ×ˢ I).Nonempty := ⟨(i, j), hmem⟩
  rw [interactionParam_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun q : κ × κ ↦ |⟪u q.1, E.toEuclideanLin (u q.2)⟫_ℝ|) hmem

theorem interactionParam_le_norm {κ : Type*} [Fintype κ]
    (u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (E : Matrix ι ι ℝ) (I : Finset κ) :
    interactionParam u E I ≤ ‖E‖ := by
  rw [interactionParam_def]
  split_ifs with hI
  · refine Finset.sup'_le hI _ fun p _ ↦ ?_
    calc |⟪u p.1, E.toEuclideanLin (u p.2)⟫_ℝ|
        ≤ ‖u p.1‖ * ‖E.toEuclideanLin (u p.2)‖ := abs_real_inner_le_norm _ _
      _ = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) E) (u p.2)‖ := by
          rw [u.orthonormal.1 p.1, one_mul]; rfl
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) E‖ * ‖u p.2‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) E).le_opNorm (u p.2)
      _ = ‖E‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, u.orthonormal.1 p.2, mul_one]
  · exact norm_nonneg E

end SpectralDefs

/-! ### Arc-Length Integrals on Vertical/Horizontal Segments and Rectangles -/

section ContourDefs

/-- Arc-length integral `∫_{-T}^T g(x + i t) dt` along the vertical segment
`{x + i t | t ∈ [-T, T]}`. -/
noncomputable def vertArcIntegral (g : ℂ → ℝ) (x T : ℝ) : ℝ :=
  ∫ t : ℝ in (-T)..T, g ((x : ℂ) + (t : ℂ) * Complex.I)

theorem vertArcIntegral_def (g : ℂ → ℝ) (x T : ℝ) :
    vertArcIntegral g x T = ∫ t : ℝ in (-T)..T, g ((x : ℂ) + (t : ℂ) * Complex.I) := by rfl

/-- Arc-length integral `∫_{min x₀ x₁}^{max x₀ x₁} g(x + i y) dx` along the horizontal segment
connecting `x₀ + i y` and `x₁ + i y`. -/
noncomputable def horizArcIntegral (g : ℂ → ℝ) (x₀ x₁ y : ℝ) : ℝ :=
  ∫ x : ℝ in (min x₀ x₁)..(max x₀ x₁), g ((x : ℂ) + (y : ℂ) * Complex.I)

theorem horizArcIntegral_def (g : ℂ → ℝ) (x₀ x₁ y : ℝ) :
    horizArcIntegral g x₀ x₁ y =
      ∫ x : ℝ in (min x₀ x₁)..(max x₀ x₁), g ((x : ℂ) + (y : ℂ) * Complex.I) := by rfl

@[simp]
theorem horizArcIntegral_of_le (g : ℂ → ℝ) {x₀ x₁ : ℝ} (h : x₀ ≤ x₁) (y : ℝ) :
    horizArcIntegral g x₀ x₁ y = ∫ x : ℝ in x₀..x₁, g ((x : ℂ) + (y : ℂ) * Complex.I) := by
  rw [horizArcIntegral_def, min_eq_left h, max_eq_right h]

theorem horizArcIntegral_comm (g : ℂ → ℝ) (x₀ x₁ y : ℝ) :
    horizArcIntegral g x₀ x₁ y = horizArcIntegral g x₁ x₀ y := by
  rw [horizArcIntegral_def, horizArcIntegral_def, min_comm, max_comm]

/-- Total arc-length integral `∮_Γ g(z) |dz|` around the four sides of the rectangle with real
endpoints `x₀, x₁` and imaginary endpoints `-T, T`. -/
noncomputable def rectArcIntegral (g : ℂ → ℝ) (x₀ x₁ T : ℝ) : ℝ :=
  vertArcIntegral g x₀ T + horizArcIntegral g x₀ x₁ T +
    vertArcIntegral g x₁ T + horizArcIntegral g x₀ x₁ (-T)

theorem rectArcIntegral_def (g : ℂ → ℝ) (x₀ x₁ T : ℝ) :
    rectArcIntegral g x₀ x₁ T =
      vertArcIntegral g x₀ T + horizArcIntegral g x₀ x₁ T +
        vertArcIntegral g x₁ T + horizArcIntegral g x₀ x₁ (-T) := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contour perturbation functional
`F = (2π)⁻¹ ∮_Γ ‖z⁻¹ ((zI - Ã)⁻¹ - (zI - A)⁻¹)‖ |dz|` on `[x₀, x₁] × [-T, T]`. -/
noncomputable def contourF (A Atil : Matrix ι ι ℝ) (x₀ x₁ T : ℝ) : ℝ :=
  (2 * π)⁻¹ * rectArcIntegral (fun z ↦ ‖resolventDiffIntegrand A Atil z‖) x₀ x₁ T

theorem contourF_def (A Atil : Matrix ι ι ℝ) (x₀ x₁ T : ℝ) :
    contourF A Atil x₀ x₁ T =
      (2 * π)⁻¹ * rectArcIntegral (fun z ↦ ‖resolventDiffIntegrand A Atil z‖) x₀ x₁ T := by rfl

/-- First-order contour perturbation functional
`F₁ = (2π)⁻¹ ∮_Γ ‖z⁻¹ (zI - A)⁻¹ E (zI - A)⁻¹‖ |dz|` on `[x₀, x₁] × [-T, T]`. -/
noncomputable def contourF1 (A E : Matrix ι ι ℝ) (x₀ x₁ T : ℝ) : ℝ :=
  (2 * π)⁻¹ * rectArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T

theorem contourF1_def (A E : Matrix ι ι ℝ) (x₀ x₁ T : ℝ) :
    contourF1 A E x₀ x₁ T =
      (2 * π)⁻¹ * rectArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T := by rfl

/-- Vertical segment norm integral `M_vert(x) = ∫_{-T}^T ‖z⁻¹ (zI - A)⁻¹ E (zI - A)⁻¹‖ dt`
instantiating both `M₁` (at `x = x₀` or `a₀`) and `M₃` (at `x = x₁` or `a₁`). -/
noncomputable def vertFirstOrderM (A E : Matrix ι ι ℝ) (x T : ℝ) : ℝ :=
  vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x T

theorem vertFirstOrderM_def (A E : Matrix ι ι ℝ) (x T : ℝ) :
    vertFirstOrderM A E x T =
      vertArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x T := by rfl

/-- Horizontal segment scalar resolvent bound integral
`N(x₀, x₁, y) = ∫_{min x₀ x₁}^{max x₀ x₁} (‖z‖ · ‖(zI - A)⁻¹‖⁻¹²)⁻¹ dx` =
`∫ ‖z‖⁻¹ · ‖(zI - A)⁻¹‖² dx` instantiating `N₂` (at `y = T`) and `N₄` (at `y = -T`). -/
noncomputable def horizResolventN (A : Matrix ι ι ℝ) (x₀ x₁ y : ℝ) : ℝ :=
  horizArcIntegral (fun z ↦ ‖z‖⁻¹ * ‖complexResolvent A z‖ ^ 2) x₀ x₁ y

theorem horizResolventN_def (A : Matrix ι ι ℝ) (x₀ x₁ y : ℝ) :
    horizResolventN A x₀ x₁ y =
      horizArcIntegral (fun z ↦ ‖z‖⁻¹ * ‖complexResolvent A z‖ ^ 2) x₀ x₁ y := by rfl

/-- Connecting horizontal `L`-segment first-order functional
`F₁^{[L]} = (2π)⁻¹ ∫_L ‖z⁻¹ (zI - A)⁻¹ E (zI - A)⁻¹‖ |dz|` at height `y = T`. -/
noncomputable def segmentFL (A E : Matrix ι ι ℝ) (b₀ a₀ T : ℝ) : ℝ :=
  (2 * π)⁻¹ * horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) b₀ a₀ T

theorem segmentFL_def (A E : Matrix ι ι ℝ) (b₀ a₀ T : ℝ) :
    segmentFL A E b₀ a₀ T =
      (2 * π)⁻¹ * horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) b₀ a₀ T := by rfl

end ContourDefs

/-! ### Low-Rank-Plus-Regularization Preconditioned Conjugate Gradient -/

section PCGDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Low-rank-plus-regularization preconditioner `M = (Ã⁻¹)_p + τ U_⊥ U_⊥ᵀ` from Appendix B
(equation at line 1412), where
`U_⊥ U_⊥ᵀ = 1 - (Ã⁻¹)_p * ((Ã⁻¹)_p).pinv` is the orthogonal projection onto
`(range ((Ã⁻¹)_p))ᗮ`. -/
noncomputable def lowRankRegPrecond (Atil : Matrix ι ι ℝ) (p : ℕ) (τ : ℝ) : Matrix ι ι ℝ :=
  let P := Atil⁻¹.truncatedSVD p
  P + τ • (1 - P * P.pinv)

theorem lowRankRegPrecond_def (Atil : Matrix ι ι ℝ) (p : ℕ) (τ : ℝ) :
    lowRankRegPrecond Atil p τ =
      Atil⁻¹.truncatedSVD p +
        τ • (1 - Atil⁻¹.truncatedSVD p * (Atil⁻¹.truncatedSVD p).pinv) := by rfl

end PCGDefs

end Papers.arxiv_2510_25571
