module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulan Zhang, Kamil A. Khan, "New
   complementarity formulations for root-finding and optimization of piecewise-affine functions
   in abs-normal form", arXiv:2501.18503, https://arxiv.org/abs/2501.18503v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.Optimization.Complementarity.QMatrix
public import Papers.arxiv_2501_18503.Defs

/-!
# Complementarity Formulations for Root-Finding in Abs-Normal Form

This module formalizes the complementarity-based root-finding characterizations for
piecewise-affine functions in abs-normal form:

1. **Prior MLCP and LCP root-finding formulation**: `AbsNormalForm.oldS`, `AbsNormalForm.oldHatC`,
   `AbsNormalForm.exists_eq_zero_iff_oldMLCP`, and `AbsNormalForm.exists_eq_zero_iff_oldLCP`
   (under square `m = n` and nonsingular `J`, and additionally nonsingular `I - S` for the LCP).
2. **New MLCP and LCP root-finding formulation**: `AbsNormalForm.eq_zero_iff_newMLCP` (valid for
   arbitrary `m, n` with no nonsingularity assumption on `J`) and `AbsNormalForm.eq_zero_iff_newLCP`
   (for `m = n` with nonsingular `J̃ = J + Y Z̃`).
3. **Q-matrix existence, P-matrix uniqueness, and simply switched specialization**:
   `AbsNormalForm.exists_eq_zero_of_isQMatrix`, `AbsNormalForm.existsUnique_eq_zero_of_isPMatrix`,
   and `AbsNormalForm.eq_zero_iff_simplySwitched_MLCP`.

## Main declarations

- `Papers.arxiv_2501_18503.AbsNormalForm.oldS`, `AbsNormalForm.oldHatC`,
  `AbsNormalForm.exists_eq_zero_iff_oldMLCP`, `AbsNormalForm.eq_zero_iff_oldMLCP`,
  `AbsNormalForm.exists_eq_zero_iff_oldLCP`, `AbsNormalForm.eq_zero_iff_oldLCP`.
- `Papers.arxiv_2501_18503.AbsNormalForm.eq_zero_iff_newMLCP`,
  `AbsNormalForm.eq_zero_iff_newLCP`.
- `Papers.arxiv_2501_18503.AbsNormalForm.exists_eq_zero_of_isQMatrix`,
  `Papers.arxiv_2501_18503.AbsNormalForm.existsUnique_eq_zero_of_isPMatrix`,
  `Papers.arxiv_2501_18503.AbsNormalForm.eq_zero_iff_simplySwitched_MLCP`.

## Source correspondence

- `main.tex` (`arXiv:2501.18503v1`), Section 2.2 & Section 3:
  - Proposition 2.1, Equations (2)–(3) (`main.tex:269-296`):
    `AbsNormalForm.oldS`, `AbsNormalForm.oldHatC`, `AbsNormalForm.exists_eq_zero_iff_oldMLCP`,
    `AbsNormalForm.eq_zero_iff_oldMLCP`, `AbsNormalForm.exists_eq_zero_iff_oldLCP`,
    `AbsNormalForm.eq_zero_iff_oldLCP`.
  - Theorem 1, Equations (4)–(6) (`main.tex:371-393`):
    `AbsNormalForm.eq_zero_iff_newMLCP`, `AbsNormalForm.eq_zero_iff_newLCP`.
  - Corollary 3.1 (`main.tex:523-527`): `AbsNormalForm.exists_eq_zero_of_isQMatrix`,
    `AbsNormalForm.existsUnique_eq_zero_of_isPMatrix`.
  - Corollary 3.2 (`main.tex:535-545`): `AbsNormalForm.eq_zero_iff_simplySwitched_MLCP`,
    `AbsNormalForm.eq_zero_iff_simplySwitched_MLCP_square`.

## Formalization Notes

- In Proposition 2.1 (`main.tex:269-296`), equations `(2)` and `(3)` eliminate `x` via
  `x = -J⁻¹ (b + Y (u + w))` without displaying that recovery relation in the equation systems.
  `AbsNormalForm.exists_eq_zero_iff_oldMLCP` and `AbsNormalForm.exists_eq_zero_iff_oldLCP` match
  the `x`-free equations directly using `∃ x`, while `AbsNormalForm.eq_zero_iff_oldMLCP` and
  `AbsNormalForm.eq_zero_iff_oldLCP` state the pointwise-in-`x` equivalences coupling `x` with
  `-(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w)))`.
-/

public section

open Matrix

namespace Papers.arxiv_2501_18503

namespace AbsNormalForm

/-! ### Prior MLCP and LCP root-finding formulation (Griewank et al.) -/

section PriorRootFinding

variable {n s : ℕ} (A : AbsNormalForm n n s)

/-- Schur-complement matrix `S := L - Z J⁻¹ Y` in the prior root-finding formulation. -/
noncomputable def oldS : Matrix (Fin s) (Fin s) ℝ :=
  A.L - A.Z * A.J⁻¹ * A.Y

theorem oldS_def : A.oldS = A.L - A.Z * A.J⁻¹ * A.Y := by rfl

/-- Reduced offset vector `ĉ := c - Z J⁻¹ b` in the prior root-finding formulation. -/
noncomputable def oldHatC : Fin s → ℝ :=
  A.c - A.Z *ᵥ (A.J⁻¹ *ᵥ A.b)

theorem oldHatC_def : A.oldHatC = A.c - A.Z *ᵥ (A.J⁻¹ *ᵥ A.b) := by rfl

/-- **Prior MLCP root-finding characterization.** When `m = n` and `J` is nonsingular, `A.f` has
a root `x : Fin n → ℝ` if and only if there exist `u, w : Fin s → ℝ` solving
`u - w = ĉ + S (u + w)` and `0 ≤ u ⊥ w ≥ 0`, with `x = -J⁻¹ (b + Y (u + w))`. -/
theorem exists_eq_zero_iff_oldMLCP (hJ : IsUnit A.J) :
    (∃ x : Fin n → ℝ, A.f x = 0) ↔
      ∃ u w : Fin s → ℝ,
        u - w = A.oldHatC + A.oldS *ᵥ (u + w) ∧
        Complementarity.IsNCPSolution (fun _ ↦ u) w := by
  have hmul_inv : A.J * A.J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  have hinv_mul : A.J⁻¹ * A.J = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  constructor
  · rintro ⟨x, hfx⟩
    let z₀ := A.z x
    let u : Fin s → ℝ := fun i ↦ max 0 (z₀ i)
    let w : Fin s → ℝ := fun i ↦ max 0 (-z₀ i)
    obtain ⟨hz_sub, hz_abs, hncp⟩ := posPart_negPart_isNCPSolution z₀
    have hf0 : A.b + A.J *ᵥ x + A.Y *ᵥ (u + w) = 0 := by
      rw [← hz_abs, ← A.f_eq x, hfx]
    have hx_eq : x = -(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w))) := by
      have hJx : A.J *ᵥ x = -(A.b + A.Y *ᵥ (u + w)) := by
        calc A.J *ᵥ x
            = (A.b + A.J *ᵥ x + A.Y *ᵥ (u + w)) - (A.b + A.Y *ᵥ (u + w)) := by abel
          _ = 0 - (A.b + A.Y *ᵥ (u + w)) := by rw [hf0]
          _ = -(A.b + A.Y *ᵥ (u + w)) := zero_sub _
      calc x = (A.J⁻¹ * A.J) *ᵥ x := by rw [hinv_mul, Matrix.one_mulVec]
        _ = A.J⁻¹ *ᵥ (A.J *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = -(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w))) := by rw [hJx, Matrix.mulVec_neg]
    refine ⟨u, w, ?_, hncp⟩
    have hz_eq : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) := by
      rw [← hz_sub, ← hz_abs]
      exact A.z_eq x
    rw [hz_eq, hx_eq]
    simp only [oldHatC, oldS, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  · rintro ⟨u, w, huw, hncp⟩
    let x : Fin n → ℝ := -(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w)))
    obtain ⟨-, -, habs_eq⟩ := of_isNCPSolution_posPart_negPart hncp
    have hf_eq : A.b + A.J *ᵥ x + A.Y *ᵥ (u + w) = 0 := by
      simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
      abel
    have hz_eq : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) := by
      rw [huw]
      simp only [x, oldHatC, oldS, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    have hz_fixed : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (fun j ↦ |(u - w) j|) := by
      rwa [habs_eq]
    have hzw : u - w = A.z x := A.z_unique hz_fixed
    refine ⟨x, ?_⟩
    rw [A.f_eq x, ← hzw, habs_eq, hf_eq]

/-- **Prior LCP root-finding characterization.** When `m = n`, `J` is nonsingular, and `I - S` is
nonsingular, `A.f` has a root `x : Fin n → ℝ` if and only if there exists `w : Fin s → ℝ`
solving the LCP `0 ≤ w ⊥ (I - S)⁻¹ ĉ + (I - S)⁻¹ (I + S) w ≥ 0`. -/
theorem exists_eq_zero_iff_oldLCP (hJ : IsUnit A.J) (hS : IsUnit (1 - A.oldS)) :
    (∃ x : Fin n → ℝ, A.f x = 0) ↔
      ∃ w : Fin s → ℝ,
        Complementarity.IsLCPSolution ((1 - A.oldS)⁻¹ * (1 + A.oldS))
          ((1 - A.oldS)⁻¹ *ᵥ A.oldHatC) w := by
  have hmul_inv : (1 - A.oldS) * (1 - A.oldS)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  have hinv_mul : (1 - A.oldS)⁻¹ * (1 - A.oldS) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  rw [A.exists_eq_zero_iff_oldMLCP hJ]
  have helim (u w : Fin s → ℝ) :
      u - w = A.oldHatC + A.oldS *ᵥ (u + w) ↔
        u = ((1 - A.oldS)⁻¹ * (1 + A.oldS)) *ᵥ w + (1 - A.oldS)⁻¹ *ᵥ A.oldHatC := by
    have hrearr : u - w = A.oldHatC + A.oldS *ᵥ (u + w) ↔
        (1 - A.oldS) *ᵥ u = A.oldHatC + (1 + A.oldS) *ᵥ w := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
      constructor <;> intro h
      · calc u - A.oldS *ᵥ u
            = (u - w) - A.oldS *ᵥ (u + w) + (w + A.oldS *ᵥ w) := by
                rw [Matrix.mulVec_add]; abel
          _ = (A.oldHatC + A.oldS *ᵥ (u + w)) - A.oldS *ᵥ (u + w) + (w + A.oldS *ᵥ w) := by
                rw [h]
          _ = A.oldHatC + (w + A.oldS *ᵥ w) := by abel
      · calc u - w
            = (u - A.oldS *ᵥ u) + A.oldS *ᵥ u - w := by abel
          _ = (A.oldHatC + (w + A.oldS *ᵥ w)) + A.oldS *ᵥ u - w := by rw [h]
          _ = A.oldHatC + A.oldS *ᵥ (u + w) := by
                rw [Matrix.mulVec_add]; abel
    rw [hrearr]
    constructor
    · intro h
      calc u = ((1 - A.oldS)⁻¹ * (1 - A.oldS)) *ᵥ u := by rw [hinv_mul, Matrix.one_mulVec]
        _ = (1 - A.oldS)⁻¹ *ᵥ ((1 - A.oldS) *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (1 - A.oldS)⁻¹ *ᵥ (A.oldHatC + (1 + A.oldS) *ᵥ w) := by rw [h]
        _ = ((1 - A.oldS)⁻¹ * (1 + A.oldS)) *ᵥ w + (1 - A.oldS)⁻¹ *ᵥ A.oldHatC := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_comm]
    · intro h
      calc (1 - A.oldS) *ᵥ u
          = (1 - A.oldS) *ᵥ
              (((1 - A.oldS)⁻¹ * (1 + A.oldS)) *ᵥ w + (1 - A.oldS)⁻¹ *ᵥ A.oldHatC) := by
                rw [h]
        _ = (((1 - A.oldS) * (1 - A.oldS)⁻¹) * (1 + A.oldS)) *ᵥ w +
              ((1 - A.oldS) * (1 - A.oldS)⁻¹) *ᵥ A.oldHatC := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = A.oldHatC + (1 + A.oldS) *ᵥ w := by
              rw [hmul_inv, Matrix.one_mul, Matrix.one_mulVec, add_comm]
  constructor
  · rintro ⟨u, w, huw, hncp⟩
    rw [helim] at huw
    refine ⟨w, ?_⟩
    rw [Complementarity.isLCPSolution_def, Complementarity.isNCPSolution_iff]
    rw [Complementarity.isNCPSolution_iff] at hncp
    simpa only [← huw] using hncp
  · rintro ⟨w, hlcp⟩
    let u := ((1 - A.oldS)⁻¹ * (1 + A.oldS)) *ᵥ w + (1 - A.oldS)⁻¹ *ᵥ A.oldHatC
    refine ⟨u, w, (helim u w).mpr rfl, ?_⟩
    rw [Complementarity.isLCPSolution_def, Complementarity.isNCPSolution_iff] at hlcp
    rw [Complementarity.isNCPSolution_iff]
    simpa only [u] using hlcp

/-- **Pointwise prior MLCP root-finding characterization.** When `m = n` and `J` is nonsingular,
`A.f x = 0` if and only if there exist `u, w : Fin s → ℝ` with `x = -J⁻¹ (b + Y (u + w))`
solving `u - w = ĉ + S (u + w)` and `0 ≤ u ⊥ w ≥ 0`. -/
theorem eq_zero_iff_oldMLCP (hJ : IsUnit A.J) (x : Fin n → ℝ) :
    A.f x = 0 ↔
      ∃ u w : Fin s → ℝ,
        x = -(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w))) ∧
        u - w = A.oldHatC + A.oldS *ᵥ (u + w) ∧
        Complementarity.IsNCPSolution (fun _ ↦ u) w := by
  have hmul_inv : A.J * A.J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  have hinv_mul : A.J⁻¹ * A.J = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  constructor
  · intro hfx
    let z₀ := A.z x
    let u : Fin s → ℝ := fun i ↦ max 0 (z₀ i)
    let w : Fin s → ℝ := fun i ↦ max 0 (-z₀ i)
    obtain ⟨hz_sub, hz_abs, hncp⟩ := posPart_negPart_isNCPSolution z₀
    have hf0 : A.b + A.J *ᵥ x + A.Y *ᵥ (u + w) = 0 := by
      rw [← hz_abs, ← A.f_eq x, hfx]
    have hx_eq : x = -(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w))) := by
      have hJx : A.J *ᵥ x = -(A.b + A.Y *ᵥ (u + w)) := by
        calc A.J *ᵥ x
            = (A.b + A.J *ᵥ x + A.Y *ᵥ (u + w)) - (A.b + A.Y *ᵥ (u + w)) := by abel
          _ = 0 - (A.b + A.Y *ᵥ (u + w)) := by rw [hf0]
          _ = -(A.b + A.Y *ᵥ (u + w)) := zero_sub _
      calc x = (A.J⁻¹ * A.J) *ᵥ x := by rw [hinv_mul, Matrix.one_mulVec]
        _ = A.J⁻¹ *ᵥ (A.J *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = -(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w))) := by rw [hJx, Matrix.mulVec_neg]
    refine ⟨u, w, hx_eq, ?_, hncp⟩
    have hz_eq : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) := by
      rw [← hz_sub, ← hz_abs]
      exact A.z_eq x
    rw [hz_eq, hx_eq]
    simp only [oldHatC, oldS, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  · rintro ⟨u, w, hx_eq, huw, hncp⟩
    obtain ⟨-, -, habs_eq⟩ := of_isNCPSolution_posPart_negPart hncp
    have hf_eq : A.b + A.J *ᵥ x + A.Y *ᵥ (u + w) = 0 := by
      simp only [hx_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
      abel
    have hz_eq : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) := by
      rw [huw]
      simp only [hx_eq, oldHatC, oldS, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    have hz_fixed : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (fun j ↦ |(u - w) j|) := by
      rwa [habs_eq]
    have hzw : u - w = A.z x := A.z_unique hz_fixed
    rw [A.f_eq x, ← hzw, habs_eq, hf_eq]

/-- **Pointwise prior LCP root-finding characterization.** When `m = n`, `J` is nonsingular, and
`I - S` is nonsingular, `A.f x = 0` if and only if there exist `u, w : Fin s → ℝ` with
`x = -J⁻¹ (b + Y (u + w))`, `u - w = ĉ + S (u + w)`, and `w` solving the LCP
`0 ≤ w ⊥ (I - S)⁻¹ ĉ + (I - S)⁻¹ (I + S) w ≥ 0`. -/
theorem eq_zero_iff_oldLCP (hJ : IsUnit A.J) (hS : IsUnit (1 - A.oldS)) (x : Fin n → ℝ) :
    A.f x = 0 ↔
      ∃ u w : Fin s → ℝ,
        x = -(A.J⁻¹ *ᵥ (A.b + A.Y *ᵥ (u + w))) ∧
        u - w = A.oldHatC + A.oldS *ᵥ (u + w) ∧
        Complementarity.IsLCPSolution ((1 - A.oldS)⁻¹ * (1 + A.oldS))
          ((1 - A.oldS)⁻¹ *ᵥ A.oldHatC) w := by
  have hmul_inv : (1 - A.oldS) * (1 - A.oldS)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  have hinv_mul : (1 - A.oldS)⁻¹ * (1 - A.oldS) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  rw [A.eq_zero_iff_oldMLCP hJ x]
  have helim (u w : Fin s → ℝ) :
      u - w = A.oldHatC + A.oldS *ᵥ (u + w) ↔
        u = ((1 - A.oldS)⁻¹ * (1 + A.oldS)) *ᵥ w + (1 - A.oldS)⁻¹ *ᵥ A.oldHatC := by
    have hrearr : u - w = A.oldHatC + A.oldS *ᵥ (u + w) ↔
        (1 - A.oldS) *ᵥ u = A.oldHatC + (1 + A.oldS) *ᵥ w := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
      constructor <;> intro h
      · calc u - A.oldS *ᵥ u
            = (u - w) - A.oldS *ᵥ (u + w) + (w + A.oldS *ᵥ w) := by
                rw [Matrix.mulVec_add]; abel
          _ = (A.oldHatC + A.oldS *ᵥ (u + w)) - A.oldS *ᵥ (u + w) + (w + A.oldS *ᵥ w) := by
                rw [h]
          _ = A.oldHatC + (w + A.oldS *ᵥ w) := by abel
      · calc u - w
            = (u - A.oldS *ᵥ u) + A.oldS *ᵥ u - w := by abel
          _ = (A.oldHatC + (w + A.oldS *ᵥ w)) + A.oldS *ᵥ u - w := by rw [h]
          _ = A.oldHatC + A.oldS *ᵥ (u + w) := by
                rw [Matrix.mulVec_add]; abel
    rw [hrearr]
    constructor
    · intro h
      calc u = ((1 - A.oldS)⁻¹ * (1 - A.oldS)) *ᵥ u := by rw [hinv_mul, Matrix.one_mulVec]
        _ = (1 - A.oldS)⁻¹ *ᵥ ((1 - A.oldS) *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (1 - A.oldS)⁻¹ *ᵥ (A.oldHatC + (1 + A.oldS) *ᵥ w) := by rw [h]
        _ = ((1 - A.oldS)⁻¹ * (1 + A.oldS)) *ᵥ w + (1 - A.oldS)⁻¹ *ᵥ A.oldHatC := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_comm]
    · intro h
      calc (1 - A.oldS) *ᵥ u
          = (1 - A.oldS) *ᵥ
              (((1 - A.oldS)⁻¹ * (1 + A.oldS)) *ᵥ w + (1 - A.oldS)⁻¹ *ᵥ A.oldHatC) := by
                rw [h]
        _ = (((1 - A.oldS) * (1 - A.oldS)⁻¹) * (1 + A.oldS)) *ᵥ w +
              ((1 - A.oldS) * (1 - A.oldS)⁻¹) *ᵥ A.oldHatC := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = A.oldHatC + (1 + A.oldS) *ᵥ w := by
              rw [hmul_inv, Matrix.one_mul, Matrix.one_mulVec, add_comm]
  refine exists_congr fun u ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun huw ↦ ?_
  have huw' := (helim u w).mp huw
  rw [Complementarity.isLCPSolution_def, Complementarity.isNCPSolution_iff,
    Complementarity.isNCPSolution_iff]
  simp only [← huw']

end PriorRootFinding

/-! ### New MLCP and LCP root-finding formulations -/

section NewRootFinding

/-- **New MLCP root-finding characterization.** For any `A : AbsNormalForm n m s` (without
assuming `m = n` or nonsingularity of `J`), `A.f x = 0` if and only if there exists
`w : Fin s → ℝ` such that `(x, w)` solves the MLCP `0 = b̃ + J̃ x + Ỹ w` and
`0 ≤ w ⊥ c̃ + Z̃ x + L̃ w ≥ 0`. -/
theorem eq_zero_iff_newMLCP {n m s : ℕ} (A : AbsNormalForm n m s) (x : Fin n → ℝ) :
    A.f x = 0 ↔
      ∃ w : Fin s → ℝ,
        A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w = 0 ∧
        Complementarity.IsNCPSolution
          (fun v ↦ A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ v) w := by
  obtain ⟨w₀, ⟨hncp₀, hf₀⟩, _⟩ := A.exists_unique_w_newMLCP x
  constructor
  · intro hfx
    exact ⟨w₀, by rw [← hf₀, hfx], hncp₀⟩
  · rintro ⟨w, hlin, hncp⟩
    let u : Fin s → ℝ := A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w
    obtain ⟨-, -, habs_eq⟩ := of_isNCPSolution_posPart_negPart hncp
    have hz_eq : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) :=
      (A.u_eq_tilde_iff x u w).mpr rfl
    have hz_fixed : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (fun j ↦ |(u - w) j|) := by
      rwa [habs_eq]
    have hzw : u - w = A.z x := A.z_unique hz_fixed
    rw [A.f_eq x, ← hzw, habs_eq, A.f_eq_tilde_of_u_eq rfl, hlin]

/-- **New LCP root-finding characterization.** When `m = n` and `J̃ = J + Y Z̃` is nonsingular,
`A.f x = 0` if and only if there exists `w : Fin s → ℝ` solving the LCP
`0 ≤ w ⊥ č + Š w ≥ 0` such that `J̃ x = -b̃ - Ỹ w` (equivalently `x = -J̃⁻¹ b̃ - J̃⁻¹ Ỹ w`). -/
theorem eq_zero_iff_newLCP {n s : ℕ} (A : AbsNormalForm n n s) (hJ : IsUnit A.tildeJ)
    (x : Fin n → ℝ) :
    A.f x = 0 ↔
      ∃ w : Fin s → ℝ,
        A.tildeJ *ᵥ x = -A.tildeB - A.tildeY *ᵥ w ∧
        Complementarity.IsLCPSolution A.checkS A.checkC w := by
  have hmul_inv : A.tildeJ * A.tildeJ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  have hinv_mul : A.tildeJ⁻¹ * A.tildeJ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  rw [A.eq_zero_iff_newMLCP x]
  refine exists_congr fun w ↦ ?_
  have hlin_iff : A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w = 0 ↔
      A.tildeJ *ᵥ x = -A.tildeB - A.tildeY *ᵥ w := by
    constructor <;> intro h
    · calc A.tildeJ *ᵥ x
          = (A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w) - A.tildeB - A.tildeY *ᵥ w := by abel
        _ = 0 - A.tildeB - A.tildeY *ᵥ w := by rw [h]
        _ = -A.tildeB - A.tildeY *ᵥ w := by abel
    · calc A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w
          = A.tildeB + (-A.tildeB - A.tildeY *ᵥ w) + A.tildeY *ᵥ w := by rw [h]
        _ = 0 := by abel
  rw [hlin_iff]
  refine and_congr_right fun hlin ↦ ?_
  have hx_eq : x = -(A.tildeJ⁻¹ *ᵥ A.tildeB) - A.tildeJ⁻¹ *ᵥ (A.tildeY *ᵥ w) := by
    calc x = (A.tildeJ⁻¹ * A.tildeJ) *ᵥ x := by rw [hinv_mul, Matrix.one_mulVec]
      _ = A.tildeJ⁻¹ *ᵥ (A.tildeJ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A.tildeJ⁻¹ *ᵥ (-A.tildeB - A.tildeY *ᵥ w) := by rw [hlin]
      _ = -(A.tildeJ⁻¹ *ᵥ A.tildeB) - A.tildeJ⁻¹ *ᵥ (A.tildeY *ᵥ w) := by
            rw [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_neg,
              sub_eq_add_neg]
  have harg_eq : A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w = A.checkS *ᵥ w + A.checkC := by
    rw [hx_eq, checkC_def, checkS_def]
    simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  rw [Complementarity.isLCPSolution_def, Complementarity.isNCPSolution_iff,
    Complementarity.isNCPSolution_iff]
  simp only [harg_eq]

/-- **Q-matrix existence corollary.** When `m = n`, `J̃` is nonsingular, and `Š` is a Q-matrix,
there exists a root `x : Fin n → ℝ` of `A.f`. -/
theorem exists_eq_zero_of_isQMatrix {n s : ℕ} (A : AbsNormalForm n n s) (hJ : IsUnit A.tildeJ)
    (hQ : A.checkS.IsQMatrix) :
    ∃ x : Fin n → ℝ, A.f x = 0 := by
  have hmul_inv : A.tildeJ * A.tildeJ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  obtain ⟨w, hw⟩ := hQ A.checkC
  let x : Fin n → ℝ := -(A.tildeJ⁻¹ *ᵥ (A.tildeB + A.tildeY *ᵥ w))
  refine ⟨x, (A.eq_zero_iff_newLCP hJ x).mpr ⟨w, ?_, hw⟩⟩
  simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  abel

/-- **P-matrix uniqueness corollary.** When `m = n`, `J̃` is nonsingular, and `Š` is a P-matrix,
there exists a unique root `x : Fin n → ℝ` of `A.f`. -/
theorem existsUnique_eq_zero_of_isPMatrix {n s : ℕ} (A : AbsNormalForm n n s)
    (hJ : IsUnit A.tildeJ) (hP : A.checkS.IsPMatrix) :
    ∃! x : Fin n → ℝ, A.f x = 0 := by
  have hinv_mul : A.tildeJ⁻¹ * A.tildeJ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)
  obtain ⟨x₀, hx₀⟩ := A.exists_eq_zero_of_isQMatrix hJ hP.isQMatrix
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨w, hlin, hw⟩ := (A.eq_zero_iff_newLCP hJ x).mp hx
  obtain ⟨w₀, hlin₀, hw₀⟩ := (A.eq_zero_iff_newLCP hJ x₀).mp hx₀
  have hww₀ : w = w₀ := Complementarity.eq_of_isLCPSolution_of_isPMatrix hP hw hw₀
  have hJx : A.tildeJ *ᵥ x = A.tildeJ *ᵥ x₀ := by
    rw [hlin, hlin₀, hww₀]
  calc x = (A.tildeJ⁻¹ * A.tildeJ) *ᵥ x := by rw [hinv_mul, Matrix.one_mulVec]
    _ = A.tildeJ⁻¹ *ᵥ (A.tildeJ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = A.tildeJ⁻¹ *ᵥ (A.tildeJ *ᵥ x₀) := by rw [hJx]
    _ = (A.tildeJ⁻¹ * A.tildeJ) *ᵥ x₀ := Matrix.mulVec_mulVec _ _ _
    _ = x₀ := by rw [hinv_mul, Matrix.one_mulVec]

/-- **Simply switched specialization.** When `L = 0`, `A.f x = 0` if and only if there exists
`w : Fin s → ℝ` solving `(b + Y c) + (J + Y Z) x + 2 Y w = 0` and
`0 ≤ w ⊥ c + Z x + w ≥ 0`. -/
theorem eq_zero_iff_simplySwitched_MLCP {n m s : ℕ} (A : AbsNormalForm n m s) (hL : A.L = 0)
    (x : Fin n → ℝ) :
    A.f x = 0 ↔
      ∃ w : Fin s → ℝ,
        (A.b + A.Y *ᵥ A.c) + (A.J + A.Y * A.Z) *ᵥ x + ((2 : ℝ) • A.Y) *ᵥ w = 0 ∧
        Complementarity.IsNCPSolution (fun v ↦ A.c + A.Z *ᵥ x + v) w := by
  have htildeC : A.tildeC = A.c := by simp [tildeC_def, hL]
  have htildeB : A.tildeB = A.b + A.Y *ᵥ A.c := by simp [tildeB_def, htildeC]
  have htildeL : A.tildeL = 1 := by simp [tildeL_def, hL]
  have htildeY : A.tildeY = (2 : ℝ) • A.Y := by
    rw [tildeY_def, htildeL, ← two_smul ℝ (1 : Matrix (Fin s) (Fin s) ℝ), Matrix.mul_smul,
      Matrix.mul_one]
  have htildeZ : A.tildeZ = A.Z := by simp [tildeZ_def, hL]
  have htildeJ : A.tildeJ = A.J + A.Y * A.Z := by simp [tildeJ_def, htildeZ]
  rw [A.eq_zero_iff_newMLCP x]
  simp only [htildeC, htildeB, htildeL, htildeY, htildeZ, htildeJ, Matrix.one_mulVec]

/-- Square `m = n` specialization of `eq_zero_iff_simplySwitched_MLCP`. -/
theorem eq_zero_iff_simplySwitched_MLCP_square {n s : ℕ} (A : AbsNormalForm n n s) (hL : A.L = 0)
    (x : Fin n → ℝ) :
    A.f x = 0 ↔
      ∃ w : Fin s → ℝ,
        (A.b + A.Y *ᵥ A.c) + (A.J + A.Y * A.Z) *ᵥ x + ((2 : ℝ) • A.Y) *ᵥ w = 0 ∧
        Complementarity.IsNCPSolution (fun v ↦ A.c + A.Z *ᵥ x + v) w :=
  A.eq_zero_iff_simplySwitched_MLCP hL x

end NewRootFinding

end AbsNormalForm

end Papers.arxiv_2501_18503
