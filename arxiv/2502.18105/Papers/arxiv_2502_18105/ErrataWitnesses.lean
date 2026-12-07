module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.LorentzianDirac4D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Concrete Counterexamples and Verified Repairs for Formalization Notes (`arXiv:2502.18105v3`)

Explicit compiling witnesses satisfying every standing and local hypothesis of
`arXiv:2502.18105v3`, disproving the three flawed claims in the source text and establishing the
sharp repaired statements:

1. **Note 1 (§4.2, Proposition 4.4 / Eq. (4.28), Remark 4.5, Proposition 4.6)**:
   On 2D Minkowski spacetime `g(y) = diag(1, -1)` with position-dependent `g`-isometric reflection
   `r(y) = [[cosh(y₀), sinh(y₀)], [-sinh(y₀), -cosh(y₀)]]` (`r² = 1`, `rᵀ g r = g`, smooth
   global orthonormal vielbeins `eVec, eInv`), the omitted `∂ r` terms are nonzero at `x = 0`:
   `reflectedChristoffel g r 0 0 0 1 = 1 ≠ 0` (Proposition 4.4 RHS),
   Remark 4.5 evaluates to `-2 ≠ 0`, and `repairedKTerm ... 0 0 0 1 = 1 ≠ 0 = paperKTerm ...`.
2. **Note 2 (§4.2, Proposition 4.6, §5.1, §5.3)**:
   On 4D flat Minkowski Dirac matrices `(diracGamma4D, diracK4)` and smooth spinor field
   `ψ(y) = y₀ e₀`, `K₄ (D_{K₄} ψ)(0) = i e₀ ≠ -i e₀`, confirming the `+i` sign in
   `D = +i γ̃^μ ∇̃_μ^{R,S}`.
3. **Note 3 (§3.4, Eq. (3.55), Proposition 3.17)**:
   On 4D signature `(2, 2)` (`PseudoEuclidean.e42Sign`) with `γ22` (`γ^1 := i γ^{1}_{3,1}`),
   `C22 := γ22 0 * γ22 3`, and `J22 := C22 ∘ cc`, the unphased product `P := γ22 2 * γ22 3`
   satisfies `P² = -1 ≠ 1` and `P† = -P ≠ P`, whereas the phased operator
   `K := explicitTwistMatrix γ22 e42Sign = i (γ22 2 * γ22 3)` satisfies `K² = 1`, `K† = K`,
   `K Γ = Γ K`, and `K J = -J K` (refuting `K J = J K` in Proposition 3.17).

## Main declarations

* `Papers.arxiv_2502_18105.erratum1_standing_hypotheses`,
  `Papers.arxiv_2502_18105.erratum1_relatChristos_and_eqDefDir_counterexample`
* `Papers.arxiv_2502_18105.erratum2_dirac_twist_sign_counterexample`
* `Papers.arxiv_2502_18105.erratum3_signature_22_counterexample`
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexStarModule Matrix

namespace Papers.arxiv_2502_18105

/-! ### 1. Note 1: Position-Dependent `r(x)` in Proposition 4.4 and Proposition 4.6 -/

section Erratum1Witness

/-- Constant 2D Minkowski metric `diag(1, -1)` for the §4.2 counterexample. -/
@[expose] def g2E1 : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, -1]

/-- Position-dependent `g2E1`-isometric reflection `r(y)` for the §4.2 counterexample. -/
@[expose] def r2E1 : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun y ↦ !![Real.cosh (y 0), Real.sinh (y 0); -Real.sinh (y 0), -Real.cosh (y 0)]

/-- Smooth global orthonormal vielbein matrix `eVec(y)` diagonalizing `r2E1(y)`. -/
@[expose] def eVec2E1 : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun y ↦ !![Real.cosh (y 0 / 2), -Real.sinh (y 0 / 2);
             -Real.sinh (y 0 / 2), Real.cosh (y 0 / 2)]

/-- Smooth inverse vielbein matrix `eInv(y)` satisfying `eInv(y) * eVec(y) = 1`. -/
@[expose] def eInv2E1 : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun y ↦ !![Real.cosh (y 0 / 2), Real.sinh (y 0 / 2);
             Real.sinh (y 0 / 2), Real.cosh (y 0 / 2)]

/-- Constant 2D Minkowski causal sign vector `![1, -1]` for the §4.2 counterexample. -/
@[expose] def sig2E1 : Fin 2 → ℝ := ![1, -1]

private lemma g2E1_unit (y : Fin 2 → ℝ) : IsUnit (g2E1 y) := by
  refine ⟨⟨g2E1 y, g2E1 y, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [g2E1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma r2E1_props (y : Fin 2 → ℝ) :
    r2E1 y * r2E1 y = 1 ∧ (g2E1 y)ᵀ = g2E1 y ∧ (r2E1 y)ᵀ * g2E1 y * r2E1 y = g2E1 y ∧
      eInv2E1 y * eVec2E1 y = 1 ∧ r2E1 y * eVec2E1 y = eVec2E1 y * Matrix.diagonal sig2E1 ∧
      (eVec2E1 y)ᵀ * g2E1 y * eVec2E1 y = Matrix.diagonal sig2E1 := by
  have hcs : Real.cosh (y 0) ^ 2 - Real.sinh (y 0) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (y 0)
  have hcs2 : Real.cosh (y 0 / 2) ^ 2 - Real.sinh (y 0 / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (y 0 / 2)
  have h2c : Real.cosh (y 0) = Real.cosh (y 0 / 2) ^ 2 + Real.sinh (y 0 / 2) ^ 2 := by
    have h := Real.cosh_two_mul (y 0 / 2)
    rw [show 2 * (y 0 / 2) = y 0 by ring] at h
    exact h
  have h2s : Real.sinh (y 0) = 2 * Real.sinh (y 0 / 2) * Real.cosh (y 0 / 2) := by
    have h := Real.sinh_two_mul (y 0 / 2)
    rw [show 2 * (y 0 / 2) = y 0 by ring] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [r2E1, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [g2E1]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [r2E1, g2E1, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [eInv2E1, eVec2E1, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [r2E1, eVec2E1, sig2E1, Matrix.mul_apply, Fin.sum_univ_two, h2c, h2s]
    · linear_combination Real.cosh (y 0 / 2) * hcs2
    · linear_combination Real.sinh (y 0 / 2) * hcs2
    · linear_combination (-Real.sinh (y 0 / 2)) * hcs2
    · linear_combination (-Real.cosh (y 0 / 2)) * hcs2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [eVec2E1, g2E1, sig2E1, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs2]

private lemma g2E1_diff (i j : Fin 2) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun y ↦ g2E1 y i j) x := by
  fin_cases i <;> fin_cases j <;> simp [g2E1]

private lemma proj0_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) x :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt

private lemma half_proj0_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 / 2)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) x := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (2 : ℝ)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0
  have h : (fun y : Fin 2 → ℝ ↦ y 0 / 2) = L := by
    ext y; simp [L, div_eq_inv_mul]
  rw [h]
  exact L.hasFDerivAt

private lemma r2E1_diff (i j : Fin 2) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun y ↦ r2E1 y i j) x := by
  have hcosh : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.cosh (y 0)) x :=
    (proj0_hasFDerivAt x).differentiableAt.cosh
  have hsinh : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.sinh (y 0)) x :=
    (proj0_hasFDerivAt x).differentiableAt.sinh
  fin_cases i <;> fin_cases j
  · simpa [r2E1] using hcosh
  · simpa [r2E1] using hsinh
  · simpa [r2E1] using hsinh.neg
  · simpa [r2E1] using hcosh.neg

private lemma eInv2E1_diff (i j : Fin 2) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun y ↦ eInv2E1 y i j) x := by
  have hcosh : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.cosh (y 0 / 2)) x :=
    (half_proj0_hasFDerivAt x).differentiableAt.cosh
  have hsinh : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.sinh (y 0 / 2)) x :=
    (half_proj0_hasFDerivAt x).differentiableAt.sinh
  fin_cases i <;> fin_cases j <;> simpa [eInv2E1]

private lemma partialDeriv_r2E1_at_zero :
    (∀ i j d, partialDeriv (fun y ↦ r2E1 y i j) 0 d =
      if d = 0 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) else 0) := by
  have hfc : fderiv ℝ (fun y : Fin 2 → ℝ ↦ Real.cosh (y 0)) 0 = 0 := by
    rw [fderiv_cosh (proj0_hasFDerivAt 0).differentiableAt, Pi.zero_apply, Real.sinh_zero,
      zero_smul]
  have hfs : fderiv ℝ (fun y : Fin 2 → ℝ ↦ Real.sinh (y 0)) 0 =
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 := by
    rw [fderiv_sinh (proj0_hasFDerivAt 0).differentiableAt, Pi.zero_apply, Real.cosh_zero,
      one_smul, (proj0_hasFDerivAt 0).fderiv]
  have hfc_neg : fderiv ℝ (fun y : Fin 2 → ℝ ↦ -Real.cosh (y 0)) 0 = 0 := by
    have hfun : (fun y : Fin 2 → ℝ ↦ -Real.cosh (y 0)) =
        fun y ↦ -(fun z : Fin 2 → ℝ ↦ Real.cosh (z 0)) y := rfl
    rw [hfun, fderiv_fun_neg, hfc, neg_zero]
  have hfs_neg : fderiv ℝ (fun y : Fin 2 → ℝ ↦ -Real.sinh (y 0)) 0 =
      -(ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) := by
    have hfun : (fun y : Fin 2 → ℝ ↦ -Real.sinh (y 0)) =
        fun y ↦ -(fun z : Fin 2 → ℝ ↦ Real.sinh (z 0)) y := rfl
    rw [hfun, fderiv_fun_neg, hfs]
  intro i j d
  fin_cases i <;> fin_cases j <;> fin_cases d <;>
    simp [r2E1, partialDeriv_def, hfc, hfs, hfc_neg, hfs_neg]

private lemma partialDeriv_gR2E1_at_zero :
    (∀ i j d, partialDeriv (fun y ↦ (g2E1 y * r2E1 y) i j) 0 d =
      if d = 0 then (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0) else 0) := by
  intro i j d
  have heq : (fun y ↦ (g2E1 y * r2E1 y) i j) =
      fun y ↦ ∑ k : Fin 2, g2E1 y i k * r2E1 y k j := by
    ext y; simp [Matrix.mul_apply]
  rw [heq, partialDeriv_sum Finset.univ (fun k y ↦ g2E1 y i k * r2E1 y k j)
    (fun k _ ↦ (g2E1_diff i k 0).mul (r2E1_diff k j 0)) d]
  have hterm : ∀ k : Fin 2, partialDeriv (fun y ↦ g2E1 y i k * r2E1 y k j) 0 d =
      g2E1 0 i k * partialDeriv (fun y ↦ r2E1 y k j) 0 d := fun k ↦ by
    rw [partialDeriv_mul (g2E1_diff i k 0) (r2E1_diff k j 0) d]
    have hg0 : partialDeriv (fun y ↦ g2E1 y i k) 0 d = 0 := by
      fin_cases i <;> fin_cases k <;> simp [g2E1]
    rw [hg0, zero_mul, zero_add]
  simp only [hterm, partialDeriv_r2E1_at_zero]
  fin_cases i <;> fin_cases j <;> fin_cases d <;> simp [g2E1]

/-- Standing assumptions of §4.2 verified on `(g2E1, r2E1, eVec2E1, eInv2E1, sig2E1)`. -/
theorem erratum1_standing_hypotheses (x : Fin 2 → ℝ) :
    IsUnit (g2E1 x) ∧ r2E1 x * r2E1 x = 1 ∧ (g2E1 x)ᵀ = g2E1 x ∧
      (r2E1 x)ᵀ * g2E1 x * r2E1 x = g2E1 x ∧
      eInv2E1 x * eVec2E1 x = 1 ∧ r2E1 x * eVec2E1 x = eVec2E1 x * Matrix.diagonal sig2E1 ∧
      (eVec2E1 x)ᵀ * g2E1 x * eVec2E1 x = Matrix.diagonal sig2E1 ∧
      (∀ i j, DifferentiableAt ℝ (fun y ↦ g2E1 y i j) x) ∧
      (∀ i j, DifferentiableAt ℝ (fun y ↦ r2E1 y i j) x) ∧
      (∀ i j, DifferentiableAt ℝ (fun y ↦ eInv2E1 y i j) x) :=
  ⟨g2E1_unit x, (r2E1_props x).1, (r2E1_props x).2.1, (r2E1_props x).2.2.1,
    (r2E1_props x).2.2.2.1, (r2E1_props x).2.2.2.2.1, (r2E1_props x).2.2.2.2.2,
    fun i j ↦ g2E1_diff i j x, fun i j ↦ r2E1_diff i j x, fun i j ↦ eInv2E1_diff i j x⟩

/-- Concrete counterexample to Proposition 4.4 (Eq. (4.28)), Remark 4.5, and Proposition 4.6
in `arXiv:2502.18105v3`, together with verification of the repaired identities from
`ReflectedChristoffel` and `TwistedSpinConnection`:
- `reflectedChristoffel g2E1 r2E1 0 0 0 1 = 1` (source RHS of Proposition 4.4 is `0`).
- The left-hand side of Remark 4.5 evaluates to `-2 ≠ 0` at `(μ, κ, ν) = (0, 0, 1)`.
- `repairedKTerm g2E1 r2E1 eVec2E1 eInv2E1 0 0 0 1 = 1 ≠ 0 = paperKTerm ...`. -/
theorem erratum1_relatChristos_and_eqDefDir_counterexample :
    let g_R : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ g2E1 y * r2E1 y
    let paperRelatChristosRHS : ℝ :=
      coordChristoffel g_R 0 0 0 1 +
        (2 : ℝ)⁻¹ * ∑ kappa : Fin 2, (g_R 0)⁻¹ 0 kappa *
          (∑ alpha : Fin 2, r2E1 0 alpha 1 * partialDeriv (fun y ↦ g2E1 y 0 kappa) 0 alpha -
            partialDeriv (fun y ↦ g_R y 0 kappa) 0 1)
    let paperL1953LHS : ℝ :=
      ∑ alpha : Fin 2, r2E1 0 alpha 1 * partialDeriv (fun y ↦ g2E1 y 0 0) 0 alpha -
        ∑ lam : Fin 2, g_R 0 lam 0 * reflectedChristoffel g2E1 r2E1 0 lam 0 1 -
        ∑ lam : Fin 2, g_R 0 0 lam * reflectedChristoffel g2E1 r2E1 0 lam 0 1
    reflectedChristoffel g2E1 r2E1 0 0 0 1 = 1 ∧
      paperRelatChristosRHS = 0 ∧
      reflectedChristoffel g2E1 r2E1 0 0 0 1 ≠ paperRelatChristosRHS ∧
      paperL1953LHS = -2 ∧ paperL1953LHS ≠ 0 ∧
      repairedKTerm g2E1 r2E1 eVec2E1 eInv2E1 0 0 0 1 = 1 ∧
      paperKTerm g2E1 r2E1 eVec2E1 eInv2E1 sig2E1 0 0 0 1 = 0 ∧
      repairedKTerm g2E1 r2E1 eVec2E1 eInv2E1 0 0 0 1 ≠
        paperKTerm g2E1 r2E1 eVec2E1 eInv2E1 sig2E1 0 0 0 1 ∧
      mixedChristoffel (reflectedChristoffel g2E1 r2E1) eVec2E1 eInv2E1 0 0 0 1 ≠
        mixedChristoffel (coordChristoffel g_R) eVec2E1 eInv2E1 0 0 0 1 +
          paperKTerm g2E1 r2E1 eVec2E1 eInv2E1 sig2E1 0 0 0 1 := by
  intro g_R paperRelatChristosRHS paperL1953LHS
  have hr0 : r2E1 0 = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [r2E1, Real.cosh_zero, Real.sinh_zero]
  have hgR0 : g_R 0 = 1 := by
    dsimp only [g_R]; rw [hr0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [g2E1, Matrix.mul_apply, Fin.sum_univ_two]
  have hgR0_inv : (g_R 0)⁻¹ = 1 := by rw [hgR0, inv_one]
  have heVec0 : eVec2E1 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eVec2E1, Real.cosh_zero, Real.sinh_zero]
  have heInv0 : eInv2E1 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eInv2E1, Real.cosh_zero, Real.sinh_zero]
  have hg_zero : ∀ a b dir, partialDeriv (fun y ↦ g2E1 y a b) 0 dir = 0 := fun a b dir ↦ by
    fin_cases a <;> fin_cases b <;> simp [g2E1]
  have hcg_zero : ∀ lam m n, coordChristoffel g2E1 0 lam m n = 0 := fun lam m n ↦ by
    simp [coordChristoffel_def, hg_zero]
  have href0 : ∀ lam m n, reflectedChristoffel g2E1 r2E1 0 lam m n =
      ∑ alpha : Fin 2, r2E1 0 lam alpha * partialDeriv (fun y ↦ r2E1 y alpha n) 0 m :=
    fun lam m n ↦ by
      simp [reflectedChristoffel_def, hcg_zero]
  have href_001 : reflectedChristoffel g2E1 r2E1 0 0 0 1 = 1 := by
    rw [href0, Fin.sum_univ_two, hr0]
    simp [partialDeriv_r2E1_at_zero]
  have hcgR_001 : coordChristoffel g_R 0 0 0 1 = 0 := by
    rw [coordChristoffel_def, hgR0_inv, Fin.sum_univ_two]
    dsimp only [g_R]
    simp [partialDeriv_gR2E1_at_zero]
  have hpaperRHS : paperRelatChristosRHS = 0 := by
    dsimp only [paperRelatChristosRHS]
    rw [hcgR_001, hgR0_inv, zero_add, Fin.sum_univ_two]
    dsimp only [g_R]
    simp [hg_zero, partialDeriv_gR2E1_at_zero]
  have hL1953 : paperL1953LHS = -2 := by
    dsimp only [paperL1953LHS]
    rw [hgR0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hg_zero, href_001]
    norm_num
  have hg0_eval : ∀ a b : Fin 2,
      g2E1 0 a b = if a = b then (if a = 0 then 1 else -1) else 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [g2E1]
  have hrepK : repairedKTerm g2E1 r2E1 eVec2E1 eInv2E1 0 0 0 1 = 1 := by
    rw [repairedKTerm_def, show g2E1 0 * r2E1 0 = g_R 0 from rfl, hgR0_inv, heInv0, heVec0]
    simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, hg_zero,
      partialDeriv_gR2E1_at_zero, partialDeriv_r2E1_at_zero, hg0_eval]
    norm_num
  have hpapK : paperKTerm g2E1 r2E1 eVec2E1 eInv2E1 sig2E1 0 0 0 1 = 0 := by
    rw [paperKTerm_def, heInv0, heVec0]
    simp only [Fin.sum_univ_two, hg_zero, partialDeriv_gR2E1_at_zero]
    norm_num
  have hnear : ∀ᶠ y in nhds (0 : Fin 2 → ℝ),
      r2E1 y * r2E1 y = 1 ∧ (g2E1 y)ᵀ = g2E1 y ∧ (r2E1 y)ᵀ * g2E1 y * r2E1 y = g2E1 y :=
    Filter.Eventually.of_forall fun y ↦
      ⟨(r2E1_props y).1, (r2E1_props y).2.1, (r2E1_props y).2.2.1⟩
  have hdecomp := mixedChristoffel_reflected_eq_repaired_EqDefDir
    (eVec := eVec2E1) (eInv := eInv2E1)
    (fun i j ↦ g2E1_diff i j 0) (fun i j ↦ r2E1_diff i j 0) hnear (g2E1_unit 0) 0 0 1
  have hmixed_ne :
      mixedChristoffel (reflectedChristoffel g2E1 r2E1) eVec2E1 eInv2E1 0 0 0 1 ≠
        mixedChristoffel (coordChristoffel g_R) eVec2E1 eInv2E1 0 0 0 1 +
          paperKTerm g2E1 r2E1 eVec2E1 eInv2E1 sig2E1 0 0 0 1 := by
    dsimp only [g_R]
    rw [hdecomp, hrepK, hpapK]
    intro heq
    linarith
  refine ⟨href_001, hpaperRHS, by rw [href_001, hpaperRHS]; norm_num, hL1953,
    by rw [hL1953]; norm_num, hrepK, hpapK, by rw [hrepK, hpapK]; norm_num, hmixed_ne⟩

end Erratum1Witness

/-! ### 2. Note 2: `+i` Sign in `D = K D_K = +i γ̃^μ ∇̃_μ^{R,S}` (§4.2, Proposition 4.6) -/

section Erratum2Witness

/-- Concrete 4D Minkowski spinor witness `ψ(y) = y₀ e₀` disproving `D = -i γ̃^μ ∇̃_μ^{R,S}`:
at `x = 0`, `K₄ (D_{K₄} ψ 0) = +i e₀ ≠ -i e₀`. -/
theorem erratum2_dirac_twist_sign_counterexample :
    let e₀ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inl 0) 1
    let ψ : (Fin 4 → ℝ) → EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := fun y ↦ (y 0 : ℂ) • e₀
    let K_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4
    let γCLM : Fin 4 → EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
      fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (diracGamma4D a)
    let γTildeCLM :
        Fin 4 → EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
      fun a ↦ K_CLM * γCLM a
    K_CLM (diracOpFlat4D diracGamma4D ψ 0) = Complex.I • e₀ ∧
      (Complex.I • ∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a)) = Complex.I • e₀ ∧
      ((-Complex.I) • ∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a)) = (-Complex.I) • e₀ ∧
      K_CLM (diracOpFlat4D diracGamma4D ψ 0) ≠
        (-Complex.I) • ∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a) := by
  intro e₀ ψ K_CLM γCLM γTildeCLM
  let L : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 0)).smulRight e₀
  have hψL : ψ = L := by ext y; rfl
  have hderiv : ∀ a : Fin 4, partialDeriv ψ 0 a = if a = 0 then e₀ else 0 := fun a ↦ by
    rw [partialDeriv_def, hψL, L.hasFDerivAt.fderiv]
    by_cases ha : a = 0
    · subst ha; simp [L]
    · simp [L, ha]
  have hKγ0 : K_CLM * γCLM 0 = 1 := by
    dsimp only [K_CLM, γCLM]
    rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← diracK4_def, diracK4_props.1, map_one]
  have hLHS : K_CLM (diracOpFlat4D diracGamma4D ψ 0) =
      Complex.I • ∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a) := by
    rw [diracOpFlat4D_def]
    exact dirac_twist_apply_sign_repair K_CLM γCLM (fun f x a ↦ partialDeriv f x a) ψ 0
  have hpos : (Complex.I • ∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a)) = Complex.I • e₀ := by
    have hsum : (∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a)) = e₀ := by
      simp only [hderiv]
      rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
      simp only [↓reduceIte]
      dsimp only [γTildeCLM]
      rw [hKγ0, one_apply_eq_self]
    rw [hsum]
  have hneg : ((-Complex.I) • ∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a)) =
      (-Complex.I) • e₀ := by
    have hsum : (∑ a : Fin 4, γTildeCLM a (partialDeriv ψ 0 a)) = e₀ := by
      simp only [hderiv]
      rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
      simp only [↓reduceIte]
      dsimp only [γTildeCLM]
      rw [hKγ0, one_apply_eq_self]
    rw [hsum]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) ↦ v (Sum.inl 0)) h0
    simp [e₀] at h
  have hne : Complex.I • e₀ ≠ (-Complex.I) • e₀ := fun h ↦
    he₀_ne ((neg_dirac_twist_eq_iff_zero e₀).mp h.symm)
  refine ⟨hLHS.trans hpos, hpos, hneg, ?_⟩
  rw [hLHS.trans hpos, hneg]
  exact hne

end Erratum2Witness

/-! ### 3. Note 3: Phase Factor in Eq. (3.55) and Proposition 3.17 for `(2, 2)` -/

section Erratum3Witness

/-- 4D Clifford gamma matrices of signature `(2, 2)` (`PseudoEuclidean.e42Sign`) obtained by
Wick-rotating `diracGamma4D 1 ↦ i • diracGamma4D 1`. -/
@[expose] def gamma22 : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => diracGamma4D 0
  | 1 => Complex.I • diracGamma4D 1
  | 2 => diracGamma4D 2
  | 3 => diracGamma4D 3

private lemma gamma22_eq_smul (a : Fin 4) :
    gamma22 a = (if a = 1 then Complex.I else 1) • diracGamma4D a := by
  fin_cases a <;> simp [gamma22]

private lemma gamma22_anticomm (a b : Fin 4) :
    gamma22 a * gamma22 b + gamma22 b * gamma22 a =
      (if a = b then (2 * PseudoEuclidean.e42Sign a : ℂ) else 0) • 1 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have h0 : gamma22 0 * gamma22 0 + gamma22 0 * gamma22 0 =
        (2 * PseudoEuclidean.e42Sign 0 : ℂ) • 1 := by
      have h := diracGamma4D_anticomm 0 0
      simpa [gamma22] using h
    have h1 : gamma22 1 * gamma22 1 + gamma22 1 * gamma22 1 =
        (2 * PseudoEuclidean.e42Sign 1 : ℂ) • 1 := by
      have h := diracGamma4D_anticomm 1 1
      simp only [↓reduceIte, eta4_one, Complex.ofReal_neg, Complex.ofReal_one, mul_neg,
        mul_one] at h
      simp only [gamma22, PseudoEuclidean.e42Sign_one, Complex.ofReal_one, mul_one,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, ← smul_add, h]
      simp
    have h2 : gamma22 2 * gamma22 2 + gamma22 2 * gamma22 2 =
        (2 * PseudoEuclidean.e42Sign 2 : ℂ) • 1 := by
      have h := diracGamma4D_anticomm 2 2
      simpa [gamma22] using h
    have h3 : gamma22 3 * gamma22 3 + gamma22 3 * gamma22 3 =
        (2 * PseudoEuclidean.e42Sign 3 : ℂ) • 1 := by
      have h := diracGamma4D_anticomm 3 3
      simpa [gamma22] using h
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), zero_smul]
    have h4 := diracGamma4D_anticomm a b
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), zero_smul] at h4
    calc gamma22 a * gamma22 b + gamma22 b * gamma22 a
        = ((if a = 1 then Complex.I else 1) * (if b = 1 then Complex.I else 1)) •
            (diracGamma4D a * diracGamma4D b + diracGamma4D b * diracGamma4D a) := by
          rw [gamma22_eq_smul a, gamma22_eq_smul b, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
            mul_comm (if b = 1 then Complex.I else 1), ← smul_add]
      _ = 0 := by rw [h4, smul_zero]

private lemma gamma22_conjTranspose (a : Fin 4) :
    Matrix.conjTranspose (gamma22 a) = (PseudoEuclidean.e42Sign a : ℂ) • gamma22 a := by
  have h0 : Matrix.conjTranspose (gamma22 0) = (PseudoEuclidean.e42Sign 0 : ℂ) • gamma22 0 := by
    simpa [gamma22] using diracGamma4D_conjTranspose 0
  have h1 : Matrix.conjTranspose (gamma22 1) = (PseudoEuclidean.e42Sign 1 : ℂ) • gamma22 1 := by
    dsimp only [gamma22]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      diracGamma4D_conjTranspose 1, eta4_one]
    simp [smul_smul]
  have h2 : Matrix.conjTranspose (gamma22 2) = (PseudoEuclidean.e42Sign 2 : ℂ) • gamma22 2 := by
    simpa [gamma22] using diracGamma4D_conjTranspose 2
  have h3 : Matrix.conjTranspose (gamma22 3) = (PseudoEuclidean.e42Sign 3 : ℂ) • gamma22 3 := by
    simpa [gamma22] using diracGamma4D_conjTranspose 3
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma gamma22_matConj :
    matConj (gamma22 0) = gamma22 0 ∧ matConj (gamma22 1) = -gamma22 1 ∧
      matConj (gamma22 2) = -gamma22 2 ∧ matConj (gamma22 3) = gamma22 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact diracGamma4D_matConj.1
  · dsimp only [gamma22]
    rw [matConj_smul, Complex.star_def, Complex.conj_I, diracGamma4D_matConj.2.1, neg_smul]
  · exact diracGamma4D_matConj.2.2.1
  · exact diracGamma4D_matConj.2.2.2

/-- Charge conjugation matrix `C₂₂ = γ22 0 * γ22 3` for the signature `(2, 2)` witness. -/
@[expose] def chargeC22 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := gamma22 0 * gamma22 3

private lemma gamma22_sq_and_anti :
    gamma22 0 * gamma22 0 = 1 ∧ gamma22 1 * gamma22 1 = 1 ∧
      gamma22 2 * gamma22 2 = -1 ∧ gamma22 3 * gamma22 3 = -1 ∧
      (∀ a b : Fin 4, a ≠ b → gamma22 a * gamma22 b = -(gamma22 b * gamma22 a)) := by
  have hsq : ∀ a : Fin 4, gamma22 a * gamma22 a = (PseudoEuclidean.e42Sign a : ℂ) • 1 := fun a ↦ by
    have h := gamma22_anticomm a a
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ← two_smul ℂ, ← smul_smul] at h
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
  refine ⟨by simpa using hsq 0, by simpa using hsq 1, by simpa using hsq 2,
    by simpa using hsq 3, fun a b hab ↦ ?_⟩
  have h := gamma22_anticomm a b
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab), zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Verification that `chargeC22` belongs to the unitary group. -/
theorem chargeC22_mem_unitaryGroup :
    chargeC22 ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, chargeC22,
    Matrix.conjTranspose_mul, gamma22_conjTranspose 0, gamma22_conjTranspose 3,
    PseudoEuclidean.e42Sign_zero, PseudoEuclidean.e42Sign_three]
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_one_smul,
    Matrix.neg_mul, gamma22_sq_and_anti.2.2.2.2 3 0 (by decide), neg_neg]
  calc (gamma22 0 * gamma22 3) * (gamma22 0 * gamma22 3)
      = gamma22 0 * (gamma22 3 * gamma22 0) * gamma22 3 := by simp only [Matrix.mul_assoc]
    _ = -(gamma22 0 * (gamma22 0 * gamma22 3) * gamma22 3) := by
        rw [gamma22_sq_and_anti.2.2.2.2 3 0 (by decide)]; simp [Matrix.mul_assoc]
    _ = -((gamma22 0 * gamma22 0) * (gamma22 3 * gamma22 3)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [gamma22_sq_and_anti.1, gamma22_sq_and_anti.2.2.2.1]; simp

/-- Antiunitary real structure `J₂₂ = C₂₂ ∘ cc` for the 4D signature `(2, 2)` witness. -/
@[expose] def realOpJ22 :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  realOpOfMatrix chargeC22 chargeC22_mem_unitaryGroup

/-- Concrete 4D signature `(2, 2)` witness refuting the unphased Eq. (3.55) and the
claim `K J = J K` for even `n` in Proposition 3.17, while confirming `explicitTwistMatrix` and
`repaired_propRelKJG`:
- Unphased `P := γ22 2 * γ22 3` satisfies `P² = -1 ≠ 1` and `P† = -P ≠ P`.
- Phased `K := explicitTwistMatrix γ22 e42Sign = i (γ22 2 * γ22 3)` satisfies `K² = 1`, `K† = K`,
  `K Γ = Γ K`, and `K (J ψ) = -J (K ψ)` (so `K (J e₀) ≠ J (K e₀)`). -/
theorem erratum3_signature_22_counterexample :
    let P := gamma22 2 * gamma22 3
    let K := explicitTwistMatrix (m := 2) gamma22 PseudoEuclidean.e42Sign
    let Γ := explicitGradingMatrix (m := 2) 2 gamma22
    let e₀ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inl 0) 1
    P * P = -1 ∧ P * P ≠ 1 ∧
      Matrix.conjTranspose P = -P ∧ Matrix.conjTranspose P ≠ P ∧
      K = Complex.I • P ∧
      K * K = 1 ∧ Matrix.conjTranspose K = K ∧ K * Γ = Γ * K ∧
      (∀ a : Fin 4, K * gamma22 a * K = (PseudoEuclidean.e42Sign a : ℂ) • gamma22 a) ∧
      (∀ (a : Fin 4) (ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)),
        realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) (gamma22 a) ψ) =
          -Matrix.toEuclideanCLM (𝕜 := ℂ) (gamma22 a) (realOpJ22 ψ)) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2),
        Matrix.toEuclideanCLM (𝕜 := ℂ) K (realOpJ22 ψ) =
          -realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ)) ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) K (realOpJ22 e₀) ≠
        realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) K e₀) := by
  intro P K Γ e₀
  have hP_sq : P * P = -1 := by
    dsimp only [P]
    calc (gamma22 2 * gamma22 3) * (gamma22 2 * gamma22 3)
        = gamma22 2 * (gamma22 3 * gamma22 2) * gamma22 3 := by simp only [Matrix.mul_assoc]
      _ = -(gamma22 2 * (gamma22 2 * gamma22 3) * gamma22 3) := by
          rw [gamma22_sq_and_anti.2.2.2.2 3 2 (by decide)]; simp [Matrix.mul_assoc]
      _ = -((gamma22 2 * gamma22 2) * (gamma22 3 * gamma22 3)) := by simp only [Matrix.mul_assoc]
      _ = -1 := by rw [gamma22_sq_and_anti.2.2.1, gamma22_sq_and_anti.2.2.2.1]; simp
  have hP_adj : Matrix.conjTranspose P = -P := by
    dsimp only [P]
    rw [Matrix.conjTranspose_mul, gamma22_conjTranspose 3, gamma22_conjTranspose 2,
      PseudoEuclidean.e42Sign_three, PseudoEuclidean.e42Sign_two]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    exact gamma22_sq_and_anti.2.2.2.2 3 2 (by decide)
  have hP_ne_zero : P ≠ 0 := fun h0 ↦ by
    have h1 := hP_sq; rw [h0, Matrix.zero_mul] at h1
    have h00 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ ↦
      M (Sum.inl 0) (Sum.inl 0)) h1
    simp at h00
  have hneg1_ne : (-1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ ↦
      M (Sum.inl 0) (Sum.inl 0)) h
    norm_num at h00
  have hnegP_ne : -P ≠ P := fun h ↦ by
    have h2 : (2 : ℂ) • P = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel P
    exact hP_ne_zero (smul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
  have hpos : (Finset.univ.filter fun a : Fin 4 ↦ PseudoEuclidean.e42Sign a = 1) = {0, 1} := by
    ext a; fin_cases a <;> simp <;> norm_num
  have hneg : (Finset.univ.filter fun a : Fin 4 ↦ PseudoEuclidean.e42Sign a ≠ 1) = {2, 3} := by
    ext a; fin_cases a <;> simp <;> norm_num
  have hK_eq : K = Complex.I • P := by
    dsimp only [K]
    rw [explicitTwistMatrix_def, hpos, hneg]
    have hnot : ¬ Odd ({0, 1} : Finset (Fin 4)).card := by decide
    have hmod : ({2, 3} : Finset (Fin 4)).card % 4 = 2 := by decide
    have hsort : ({2, 3} : Finset (Fin 4)).sort (· ≤ ·) = [2, 3] := by
      let l := ({2, 3} : Finset (Fin 4)).sort (· ≤ ·)
      have hlen : l.length = 2 := (Finset.length_sort _).trans (by decide)
      have hs : l.Pairwise (· < ·) := (({2, 3} : Finset (Fin 4)).sortedLT_sort).pairwise
      have hm2 : (2 : Fin 4) ∈ l := (Finset.mem_sort _).mpr (by simp)
      have hm3 : (3 : Fin 4) ∈ l := (Finset.mem_sort _).mpr (by simp)
      change l = [2, 3]
      rcases l with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> simp at hlen
      cases hs with | cons ha hb =>
      have hab : a.val < b.val := ha b (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 hm3
      obtain h2 | h2 := hm2 <;> obtain h3 | h3 := hm3
      · exact absurd (h2.trans h3.symm) (by decide)
      · simp [← h2, ← h3]
      · rw [← h2, ← h3] at hab; exact absurd hab (by decide)
      · exact absurd (h2.trans h3.symm) (by decide)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), matrixBasisProd_def, hsort]
    simp [P]
  have hK_props := explicitTwistMatrix_props (m := 2) gamma22 PseudoEuclidean.e42Sign
    PseudoEuclidean.isCausalSignVec_e42Sign gamma22_anticomm gamma22_conjTranspose
  have hcc_mat : ∀ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)),
      coordConj (Fin 2 ⊕ Fin 2) (Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (matConj M) (coordConj (Fin 2 ⊕ Fin 2) ψ) :=
    fun M ψ ↦ by
      rw [← antiunitaryConjCLM_coordConj, TauCeti.SpectralTriple.antiunitaryConjCLM_apply,
        coordConj_symm, coordConj_coordConj]
  have hC_conj : ∀ a : Fin 4,
      chargeC22 * matConj (gamma22 a) = -(gamma22 a * chargeC22) := fun a ↦ by
    have ha := gamma22_sq_and_anti.2.2.2.2
    have h0 : chargeC22 * matConj (gamma22 0) = -(gamma22 0 * chargeC22) := by
      rw [gamma22_matConj.1, chargeC22, Matrix.mul_assoc, ha 3 0 (by decide), Matrix.mul_neg,
        ← Matrix.mul_assoc]
    have h1 : chargeC22 * matConj (gamma22 1) = -(gamma22 1 * chargeC22) := by
      rw [gamma22_matConj.2.1, chargeC22, Matrix.mul_neg, Matrix.mul_assoc, ha 3 1 (by decide),
        Matrix.mul_neg, ← Matrix.mul_assoc, ha 0 1 (by decide), Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
    have h2 : chargeC22 * matConj (gamma22 2) = -(gamma22 2 * chargeC22) := by
      rw [gamma22_matConj.2.2.1, chargeC22, Matrix.mul_neg, Matrix.mul_assoc, ha 3 2 (by decide),
        Matrix.mul_neg, ← Matrix.mul_assoc, ha 0 2 (by decide), Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
    have h3 : chargeC22 * matConj (gamma22 3) = -(gamma22 3 * chargeC22) := by
      rw [gamma22_matConj.2.2.2, chargeC22, ← Matrix.mul_assoc, ha 0 3 (by decide),
        Matrix.neg_mul, Matrix.mul_assoc]
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hJγ : ∀ (a : Fin 4) (ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)),
      realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) (gamma22 a) ψ) =
        -Matrix.toEuclideanCLM (𝕜 := ℂ) (gamma22 a) (realOpJ22 ψ) := fun a ψ ↦ by
    dsimp only [realOpJ22]
    rw [realOpOfMatrix_apply, realOpOfMatrix_apply, hcc_mat, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hC_conj a,
      map_neg, map_mul, neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hrel := (repaired_propRelKJG (m := 2) gamma22 PseudoEuclidean.e42Sign
    PseudoEuclidean.isCausalSignVec_e42Sign gamma22_anticomm gamma22_conjTranspose
    realOpJ22 hJγ).2 (by rw [hpos]; decide)
  have hneg_card : (Finset.univ.filter fun a : Fin 4 ↦ PseudoEuclidean.e42Sign a ≠ 1).card = 2 :=
    by rw [hneg]; decide
  have hKΓ : K * Γ = Γ * K := by
    have h := hrel.1; rwa [show (Finset.univ.filter fun a : Fin 4 ↦
      PseudoEuclidean.e42Sign a = 1).card = 2 by rw [hpos]; decide] at h
  have hKJ : ∀ ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2),
      Matrix.toEuclideanCLM (𝕜 := ℂ) K (realOpJ22 ψ) =
        -realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ) := fun ψ ↦ by
    have h := hrel.2.1 ψ
    rw [hneg_card] at h
    simpa using h
  have hKe0_ne : Matrix.toEuclideanCLM (𝕜 := ℂ) K (realOpJ22 e₀) ≠
      realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) K e₀) := fun heq ↦ by
    rw [hKJ e₀] at heq
    have h0 : realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) K e₀) = 0 := by
      have h2 : (2 : ℂ) • realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) K e₀) = 0 := by
        rw [two_smul]
        nth_rw 1 [← heq]
        exact neg_add_cancel (realOpJ22 (Matrix.toEuclideanCLM (𝕜 := ℂ) K e₀))
      exact smul_eq_zero.mp h2 |>.resolve_left two_ne_zero
    have hk0 : Matrix.toEuclideanCLM (𝕜 := ℂ) K e₀ = 0 := realOpJ22.injective (by simpa using h0)
    have he0 : e₀ = 0 := by
      have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) K) hk0
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hK_props.1, map_one, one_apply_eq_self,
        map_zero] at h
      exact h
    have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) ↦ v (Sum.inl 0)) he0
    simp [e₀] at hc
  refine ⟨hP_sq, hP_sq.symm ▸ hneg1_ne, hP_adj, hP_adj.symm ▸ hnegP_ne, hK_eq,
    hK_props.1, hK_props.2.1, hKΓ, hK_props.2.2.2, hJγ, hKJ, hKe0_ne⟩

end Erratum3Witness

end Papers.arxiv_2502_18105
