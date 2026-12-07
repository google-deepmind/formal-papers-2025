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

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import PaperLib.Optimization.Complementarity.Basic
public import TauCeti.Topology.PL.Map

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abs-Normal Form of Piecewise-Affine Functions and Auxiliary Matrices

This module defines the abs-normal form of piecewise-affine functions
`f : (Fin n → ℝ) → (Fin m → ℝ)` and the transformed auxiliary matrices and vectors used
for complementarity-based root-finding and optimization.

## Main declarations

- `Papers.arxiv_2501_18503.IsStrictlyLowerTriangular`: strict lower triangularity of square
  matrices (`L i j = 0` for `i ≤ j`), together with unit lower triangularity and invertibility
  of `1 - L` and `1 - L * diagonal d`.
- `Papers.arxiv_2501_18503.evalSwitching`: recursive evaluation of the switching vector `z(x)`
  solving `z = c + Z *ᵥ x + L *ᵥ |z|` for strictly lower triangular `L`, with uniqueness and
  polyhedral-chamber piecewise affineness (`isPiecewiseAffineOn_of_absNormalForm`).
- `Papers.arxiv_2501_18503.AbsNormalForm`: structure encoding a piecewise-affine function
  `f : (Fin n → ℝ) → (Fin m → ℝ)` in abs-normal form `(c, b, Z, L, J, Y)` with strictly
  lower triangular `L`, together with canonical constructor `AbsNormalForm.ofMatrices`.
- `Papers.arxiv_2501_18503.AbsNormalForm.tildeC`, `tildeB`, `tildeL`, `tildeY`, `tildeZ`,
  `tildeJ`, `checkC`, `checkS`: auxiliary transformed vectors and matrices, unit lower
  triangularity of `tildeL`, and complementarity elimination lemmas.

## Source correspondence

- `main.tex` (`arXiv:2501.18503v1`), Section 2.2 & Section 3:
  - Definition 2.1, Equation (1), and Assumption 2.1 (`main.tex:170-193,258-262`):
    `AbsNormalForm`, `AbsNormalForm.ofMatrices`, `AbsNormalForm.z`,
    `isPiecewiseAffineOn_of_absNormalForm`.
  - Definition 3.1 (`main.tex:306-324`): `AbsNormalForm.tildeC`, `AbsNormalForm.tildeB`,
    `AbsNormalForm.tildeL`, `AbsNormalForm.tildeY`, `AbsNormalForm.tildeZ`, `AbsNormalForm.tildeJ`,
    `AbsNormalForm.checkC`, `AbsNormalForm.checkS`, `AbsNormalForm.tildeL_isUnitLowerTriangular`.

## Formalization Notes

None.
-/

public section

open Matrix Set

namespace Papers.arxiv_2501_18503

/-! ### Strictly lower triangular matrices and unit lower triangular algebra -/

section StrictlyLowerTriangular

variable {s : ℕ} {R : Type*}

/-- A square matrix `L : Matrix (Fin s) (Fin s) R` is **strictly lower triangular** if all entries
on and above the main diagonal vanish (`L i j = 0` whenever `i ≤ j`). -/
@[expose] def IsStrictlyLowerTriangular [Zero R] (L : Matrix (Fin s) (Fin s) R) : Prop :=
  ∀ i j : Fin s, i ≤ j → L i j = 0

/-- Definitional expansion of `IsStrictlyLowerTriangular`. -/
theorem isStrictlyLowerTriangular_def [Zero R] (L : Matrix (Fin s) (Fin s) R) :
    IsStrictlyLowerTriangular L ↔ ∀ i j : Fin s, i ≤ j → L i j = 0 := by
  exact Iff.rfl

/-- Logical equivalence unfolding `IsStrictlyLowerTriangular`. -/
@[simp, grind =]
theorem isStrictlyLowerTriangular_iff [Zero R] {L : Matrix (Fin s) (Fin s) R} :
    IsStrictlyLowerTriangular L ↔ ∀ i j : Fin s, i ≤ j → L i j = 0 := by
  exact Iff.rfl

/-- The zero matrix is strictly lower triangular. -/
theorem isStrictlyLowerTriangular_zero [Zero R] :
    IsStrictlyLowerTriangular (0 : Matrix (Fin s) (Fin s) R) := by
  intro _ _ _
  rfl

/-- If `L` is strictly lower triangular, then `1 - L` is unit lower triangular. -/
theorem IsStrictlyLowerTriangular.one_sub_isUnitLowerTriangular [Ring R]
    {L : Matrix (Fin s) (Fin s) R} (hL : IsStrictlyLowerTriangular L) :
    (1 - L).IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i < j := hij
    simp [Matrix.one_apply_ne hij'.ne, hL i j hij'.le]
  · simp [hL i i le_rfl]

/-- If `L` is strictly lower triangular, then `1 + L` is unit lower triangular. -/
theorem IsStrictlyLowerTriangular.one_add_isUnitLowerTriangular [AddGroupWithOne R]
    {L : Matrix (Fin s) (Fin s) R} (hL : IsStrictlyLowerTriangular L) :
    (1 + L).IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i < j := hij
    simp [Matrix.one_apply_ne hij'.ne, hL i j hij'.le]
  · simp [hL i i le_rfl]

/-- If `L` is strictly lower triangular over a commutative ring, then `1 - L` is a unit. -/
theorem IsStrictlyLowerTriangular.isUnit_one_sub [CommRing R]
    {L : Matrix (Fin s) (Fin s) R} (hL : IsStrictlyLowerTriangular L) :
    IsUnit (1 - L) :=
  hL.one_sub_isUnitLowerTriangular.isUnit

/-- Multiplying a strictly lower triangular matrix on the right by a diagonal matrix preserves
strict lower triangularity. -/
theorem IsStrictlyLowerTriangular.mul_diagonal [NonUnitalNonAssocRing R]
    {L : Matrix (Fin s) (Fin s) R} (hL : IsStrictlyLowerTriangular L) (d : Fin s → R) :
    IsStrictlyLowerTriangular (L * diagonal d) := by
  intro i j hij
  simp [Matrix.mul_diagonal, hL i j hij]

/-- If `L` is strictly lower triangular over a commutative ring and `d : Fin s → R`, then
`1 - L * diagonal d` is unit lower triangular and invertible. -/
theorem IsStrictlyLowerTriangular.isUnit_one_sub_mul_diagonal [CommRing R]
    {L : Matrix (Fin s) (Fin s) R} (hL : IsStrictlyLowerTriangular L) (d : Fin s → R) :
    IsUnit (1 - L * diagonal d) :=
  (hL.mul_diagonal d).isUnit_one_sub

end StrictlyLowerTriangular

/-! ### Recursive switching-vector evaluation and piecewise affineness -/

section SwitchingEvaluation

/-- Auxiliary strong recursion on `k : ℕ` evaluating component `k` (for `k < s`) of the unique
solution `z` to `z = c + Z *ᵥ x + L *ᵥ |z|`. -/
def evalSwitchingAux {n s : ℕ} (c : Fin s → ℝ) (Z : Matrix (Fin s) (Fin n) ℝ)
    (L : Matrix (Fin s) (Fin s) ℝ) (x : Fin n → ℝ) : ℕ → ℝ
  | k =>
    if hk : k < s then
      c ⟨k, hk⟩ + (Z *ᵥ x) ⟨k, hk⟩ +
        ∑ j : Fin s, if j.1 < k then L ⟨k, hk⟩ j * |evalSwitchingAux c Z L x j.1| else 0
    else 0

theorem evalSwitchingAux_of_lt {n s : ℕ} (c : Fin s → ℝ) (Z : Matrix (Fin s) (Fin n) ℝ)
    (L : Matrix (Fin s) (Fin s) ℝ) (x : Fin n → ℝ) {k : ℕ} (hk : k < s) :
    evalSwitchingAux c Z L x k =
      c ⟨k, hk⟩ + (Z *ᵥ x) ⟨k, hk⟩ +
        ∑ j : Fin s, if j.1 < k then L ⟨k, hk⟩ j * |evalSwitchingAux c Z L x j.1| else 0 := by
  rw [evalSwitchingAux, dite_eq_left]

/-- The unique switching vector `z(x) : Fin s → ℝ` solving `z = c + Z *ᵥ x + L *ᵥ |z|`
when `L` is strictly lower triangular. -/
def evalSwitching {n s : ℕ} (c : Fin s → ℝ) (Z : Matrix (Fin s) (Fin n) ℝ)
    (L : Matrix (Fin s) (Fin s) ℝ) (x : Fin n → ℝ) : Fin s → ℝ :=
  fun i ↦ evalSwitchingAux c Z L x i.1

theorem evalSwitching_def {n s : ℕ} (c : Fin s → ℝ) (Z : Matrix (Fin s) (Fin n) ℝ)
    (L : Matrix (Fin s) (Fin s) ℝ) (x : Fin n → ℝ) :
    evalSwitching c Z L x = fun i ↦ evalSwitchingAux c Z L x i.1 := by rfl

/-- When `L` is strictly lower triangular, `evalSwitching c Z L x` satisfies the fixed-point
equation `z = c + Z *ᵥ x + L *ᵥ |z|`. -/
theorem evalSwitching_eq {n s : ℕ} {c : Fin s → ℝ} {Z : Matrix (Fin s) (Fin n) ℝ}
    {L : Matrix (Fin s) (Fin s) ℝ} (hL : IsStrictlyLowerTriangular L) (x : Fin n → ℝ) :
    evalSwitching c Z L x =
      c + Z *ᵥ x + L *ᵥ (fun j ↦ |evalSwitching c Z L x j|) := by
  ext i
  simp only [evalSwitching, evalSwitchingAux_of_lt c Z L x i.2, Pi.add_apply, Matrix.mulVec,
    dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · rfl
  · have hle : i ≤ j := Fin.not_lt.mp hij
    rw [hL i j hle, zero_mul]

/-- Uniqueness of the switching vector: if `L` is strictly lower triangular and
`z = c + Z *ᵥ x + L *ᵥ |z|`, then `z = evalSwitching c Z L x`. -/
theorem evalSwitching_unique {n s : ℕ} {c : Fin s → ℝ} {Z : Matrix (Fin s) (Fin n) ℝ}
    {L : Matrix (Fin s) (Fin s) ℝ} (hL : IsStrictlyLowerTriangular L) (x : Fin n → ℝ)
    {z : Fin s → ℝ} (hz : z = c + Z *ᵥ x + L *ᵥ (fun j ↦ |z j|)) :
    z = evalSwitching c Z L x := by
  ext i
  rcases i with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hzi := congrFun hz ⟨k, hk⟩
    have hev := congrFun (evalSwitching_eq (c := c) (Z := Z) hL x) ⟨k, hk⟩
    rw [hzi, hev]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.1 < k
    · rw [ih j.1 hjk j.2]
    · have hle : (⟨k, hk⟩ : Fin s) ≤ j := Fin.not_lt.mp hjk
      rw [hL ⟨k, hk⟩ j hle, zero_mul, zero_mul]

/-- Sign vector `±1` associated with a Boolean orthant signature `σ : Fin s → Bool`. -/
def signVec {s : ℕ} (σ : Fin s → Bool) : Fin s → ℝ :=
  fun i ↦ if σ i then 1 else -1

theorem signVec_def {s : ℕ} (σ : Fin s → Bool) :
    signVec σ = fun i ↦ if σ i then 1 else -1 := by rfl

@[simp]
theorem signVec_true {s : ℕ} {σ : Fin s → Bool} {i : Fin s} (h : σ i = true) :
    signVec σ i = 1 := by
  simp [signVec, h]

@[simp]
theorem signVec_false {s : ℕ} {σ : Fin s → Bool} {i : Fin s} (h : σ i = false) :
    signVec σ i = -1 := by
  simp [signVec, h]

/-- If `0 ≤ signVec σ i * v i`, then `|v i| = signVec σ i * v i`. -/
theorem abs_eq_signVec_mul {s : ℕ} {σ : Fin s → Bool} {v : Fin s → ℝ} {i : Fin s}
    (h : 0 ≤ signVec σ i * v i) : |v i| = signVec σ i * v i := by
  cases hσ : σ i <;> simp only [hσ, signVec_true, signVec_false, one_mul, neg_one_mul] at h ⊢
  · exact abs_of_nonpos (neg_nonneg.mp h)
  · exact abs_of_nonneg h

/-- Continuous affine map `(Fin n → ℝ) →ᴬ[ℝ] (Fin m → ℝ)` induced by `x ↦ M *ᵥ x + v`.
-/
noncomputable def matrixContinuousAffineMap {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) : (Fin n → ℝ) →ᴬ[ℝ] (Fin m → ℝ) :=
  (Matrix.mulVecLin M).toContinuousLinearMap.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin n → ℝ) v

@[simp]
theorem matrixContinuousAffineMap_apply {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (x : Fin n → ℝ) :
    matrixContinuousAffineMap M v x = M *ᵥ x + v := by
  rfl

/-- Any function `f(x) = b + J *ᵥ x + Y *ᵥ |evalSwitching c Z L x|` with strictly lower
triangular `L` is piecewise affine on `Set.univ` (`TauCeti.IsPiecewiseAffineOn f Set.univ`),
decomposing along the `2^s` polyhedral sign chambers. -/
theorem isPiecewiseAffineOn_of_absNormalForm {n m s : ℕ} (c : Fin s → ℝ) (b : Fin m → ℝ)
    (Z : Matrix (Fin s) (Fin n) ℝ) {L : Matrix (Fin s) (Fin s) ℝ}
    (hL : IsStrictlyLowerTriangular L) (J : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    TauCeti.IsPiecewiseAffineOn
      (fun x ↦ b + J *ᵥ x + Y *ᵥ (fun j ↦ |evalSwitching c Z L x j|)) Set.univ := by
  classical
  let D (σ : Fin s → Bool) : Matrix (Fin s) (Fin s) ℝ := diagonal (signVec σ)
  let invA (σ : Fin s → Bool) : Matrix (Fin s) (Fin s) ℝ := (1 - L * D σ)⁻¹
  let M (σ : Fin s → Bool) : Matrix (Fin s) (Fin n) ℝ := invA σ * Z
  let d (σ : Fin s → Bool) : Fin s → ℝ := invA σ *ᵥ c
  have hunit (σ : Fin s → Bool) : IsUnit (1 - L * D σ) :=
    hL.isUnit_one_sub_mul_diagonal (signVec σ)
  have hmul_inv (σ : Fin s → Bool) : (1 - L * D σ) * invA σ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit σ))
  have hinv_mul (σ : Fin s → Bool) : invA σ * (1 - L * D σ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit σ))
  let cell (σ : Fin s → Bool) : Set (Fin n → ℝ) :=
    {x | ∀ i : Fin s, 0 ≤ signVec σ i * (M σ *ᵥ x + d σ) i}
  let piece (σ : Fin s → Bool) : (Fin n → ℝ) →ᴬ[ℝ] (Fin m → ℝ) :=
    matrixContinuousAffineMap (J + Y * D σ * M σ) (b + Y *ᵥ (D σ *ᵥ d σ))
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin s → Bool)
    (C := cell) (A := piece) (fun σ ↦ ?_) (fun x _ ↦ ?_) (fun σ x hx ↦ ?_)
  · let g (i : Fin s) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
      ((LinearMap.proj i).comp
        (-(signVec σ i • Matrix.mulVecLin (M σ)))).toContinuousLinearMap.toContinuousAffineMap
        + ContinuousAffineMap.const ℝ (Fin n → ℝ) (-(signVec σ i * d σ i))
    have hgeval (i : Fin s) (x : Fin n → ℝ) :
        g i x = -(signVec σ i * (M σ *ᵥ x + d σ) i) := by
      dsimp only [g]
      rw [ContinuousAffineMap.coe_add, Pi.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Pi.add_apply]
      ring
    have hcell_eq : cell σ = {x | ∀ i : Fin s, g i x ≤ 0} := by
      ext x
      simp only [cell, mem_ofPred_eq, hgeval]
      refine forall_congr' fun i ↦ ?_
      constructor <;> intro h <;> linarith
    rw [hcell_eq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  · let σ : Fin s → Bool := fun i ↦ decide (0 ≤ evalSwitching c Z L x i)
    refine mem_iUnion.mpr ⟨σ, fun i ↦ ?_⟩
    have hsign : ∀ j : Fin s, 0 ≤ signVec σ j * evalSwitching c Z L x j := fun j ↦ by
      by_cases hj : 0 ≤ evalSwitching c Z L x j
      · have hσj : σ j = true := decide_eq_true hj
        simpa [signVec_true hσj] using hj
      · have hσj : σ j = false := decide_eq_false hj
        push Not at hj
        simp only [signVec_false hσj, neg_one_mul, Left.nonneg_neg_iff]
        exact hj.le
    have habs : (fun j ↦ |evalSwitching c Z L x j|) = D σ *ᵥ evalSwitching c Z L x := by
      ext j
      rw [Matrix.mulVec_diagonal]
      exact abs_eq_signVec_mul (hsign j)
    have hz_lin : (1 - L * D σ) *ᵥ evalSwitching c Z L x = c + Z *ᵥ x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← habs]
      have heq := evalSwitching_eq hL x (c := c) (Z := Z)
      calc evalSwitching c Z L x - L *ᵥ (fun j ↦ |evalSwitching c Z L x j|)
          = (c + Z *ᵥ x + L *ᵥ (fun j ↦ |evalSwitching c Z L x j|)) -
              L *ᵥ (fun j ↦ |evalSwitching c Z L x j|) := by rw [← heq]
        _ = c + Z *ᵥ x := add_sub_cancel_right _ _
    have hz_eq : evalSwitching c Z L x = M σ *ᵥ x + d σ := by
      calc evalSwitching c Z L x
          = (invA σ * (1 - L * D σ)) *ᵥ evalSwitching c Z L x := by
              rw [hinv_mul, Matrix.one_mulVec]
        _ = invA σ *ᵥ ((1 - L * D σ) *ᵥ evalSwitching c Z L x) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = invA σ *ᵥ (c + Z *ᵥ x) := by rw [hz_lin]
        _ = (invA σ * Z) *ᵥ x + invA σ *ᵥ c := by
              rw [Matrix.mulVec_add, add_comm, Matrix.mulVec_mulVec]
    rw [← hz_eq]
    exact hsign i
  · obtain ⟨-, hxσ⟩ := hx
    let zCand : Fin s → ℝ := M σ *ᵥ x + d σ
    have habsCand : (fun j ↦ |zCand j|) = D σ *ᵥ zCand := by
      ext j
      rw [Matrix.mulVec_diagonal]
      exact abs_eq_signVec_mul (hxσ j)
    have hlinCand : (1 - L * D σ) *ᵥ zCand = c + Z *ᵥ x := by
      calc (1 - L * D σ) *ᵥ (M σ *ᵥ x + d σ)
          = ((1 - L * D σ) * (invA σ * Z)) *ᵥ x + ((1 - L * D σ) * invA σ) *ᵥ c := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (((1 - L * D σ) * invA σ) * Z) *ᵥ x + 1 *ᵥ c := by
              rw [← Matrix.mul_assoc, hmul_inv]
        _ = c + Z *ᵥ x := by rw [hmul_inv, Matrix.one_mul, Matrix.one_mulVec, add_comm]
    have hzFixed : zCand = c + Z *ᵥ x + L *ᵥ (fun j ↦ |zCand j|) := by
      have hsub : zCand - L *ᵥ (D σ *ᵥ zCand) = c + Z *ᵥ x := by
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] using hlinCand
      rw [habsCand]
      exact eq_add_of_sub_eq hsub
    have hzEq : evalSwitching c Z L x = zCand :=
      (evalSwitching_unique hL x hzFixed).symm
    simp only [piece, matrixContinuousAffineMap_apply, hzEq, habsCand, zCand, Matrix.add_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel

end SwitchingEvaluation

/-! ### Abs-normal form structure and auxiliary transformed quantities -/

section AbsNormalFormDefs

/-- An **abs-normal form** representing a continuous piecewise-affine function
`f : (Fin n → ℝ) → (Fin m → ℝ)` by vectors `c : Fin s → ℝ`, `b : Fin m → ℝ` and
matrices `Z : Matrix (Fin s) (Fin n) ℝ`, `L : Matrix (Fin s) (Fin s) ℝ` (strictly lower
triangular), `J : Matrix (Fin m) (Fin n) ℝ`, and `Y : Matrix (Fin m) (Fin s) ℝ` such that for
every `x : Fin n → ℝ`, there exists a unique switching vector `z : Fin s → ℝ` satisfying
`z = c + Z *ᵥ x + L *ᵥ |z|` and `f x = b + J *ᵥ x + Y *ᵥ |z|`. -/
structure AbsNormalForm (n m s : ℕ) where
  /-- The represented piecewise-affine mapping `(Fin n → ℝ) → (Fin m → ℝ)`. -/
  f : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Switching offset vector `c ∈ ℝ^s`. -/
  c : Fin s → ℝ
  /-- Output offset vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Input-to-switching matrix `Z ∈ ℝ^{s × n}`. -/
  Z : Matrix (Fin s) (Fin n) ℝ
  /-- Strictly lower triangular switching-coupling matrix `L ∈ ℝ^{s × s}`. -/
  L : Matrix (Fin s) (Fin s) ℝ
  /-- Direct input-to-output Jacobian matrix `J ∈ ℝ^{m × n}`. -/
  J : Matrix (Fin m) (Fin n) ℝ
  /-- Switching-to-output matrix `Y ∈ ℝ^{m × s}`. -/
  Y : Matrix (Fin m) (Fin s) ℝ
  /-- Strict lower triangularity of `L`. -/
  strictLower_L : IsStrictlyLowerTriangular L
  /-- Piecewise affineness of `f` on `ℝ^n`. -/
  isPiecewiseAffine : TauCeti.IsPiecewiseAffineOn f Set.univ
  /-- Defining abs-normal form equation and uniqueness of `z` at every `x`. -/
  eval_eq : ∀ x : Fin n → ℝ, ∃! z : Fin s → ℝ,
    z = c + Z *ᵥ x + L *ᵥ (fun j ↦ |z j|) ∧
    f x = b + J *ᵥ x + Y *ᵥ (fun j ↦ |z j|)

/-- Construct an `AbsNormalForm` directly from its six defining vectors and matrices
`(c, b, Z, L, J, Y)` and a proof that `L` is strictly lower triangular. -/
@[expose] def AbsNormalForm.ofMatrices {n m s : ℕ} (c : Fin s → ℝ) (b : Fin m → ℝ)
    (Z : Matrix (Fin s) (Fin n) ℝ) (L : Matrix (Fin s) (Fin s) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (hL : IsStrictlyLowerTriangular L) : AbsNormalForm n m s where
  f x := b + J *ᵥ x + Y *ᵥ (fun j ↦ |evalSwitching c Z L x j|)
  c := c
  b := b
  Z := Z
  L := L
  J := J
  Y := Y
  strictLower_L := hL
  isPiecewiseAffine := isPiecewiseAffineOn_of_absNormalForm c b Z hL J Y
  eval_eq x := by
    refine ⟨evalSwitching c Z L x, ⟨evalSwitching_eq hL x, rfl⟩, ?_⟩
    rintro z ⟨hz, -⟩
    exact evalSwitching_unique hL x hz

namespace AbsNormalForm

variable {n m s : ℕ} (A : AbsNormalForm n m s)

/-- The unique switching vector `z(x) : Fin s → ℝ` associated with `x : Fin n → ℝ` in the
abs-normal form `A`. -/
def z (x : Fin n → ℝ) : Fin s → ℝ :=
  evalSwitching A.c A.Z A.L x

/-- The switching vector `A.z x` satisfies `A.z x = A.c + A.Z *ᵥ x + A.L *ᵥ |A.z x|`. -/
theorem z_eq (x : Fin n → ℝ) :
    A.z x = A.c + A.Z *ᵥ x + A.L *ᵥ (fun j ↦ |A.z x j|) :=
  evalSwitching_eq A.strictLower_L x

/-- Uniqueness of the switching vector `A.z x`. -/
theorem z_unique {x : Fin n → ℝ} {w : Fin s → ℝ}
    (hw : w = A.c + A.Z *ᵥ x + A.L *ᵥ (fun j ↦ |w j|)) :
    w = A.z x :=
  evalSwitching_unique A.strictLower_L x hw

/-- Evaluation formula `A.f x = A.b + A.J *ᵥ x + A.Y *ᵥ |A.z x|`. -/
theorem f_eq (x : Fin n → ℝ) :
    A.f x = A.b + A.J *ᵥ x + A.Y *ᵥ (fun j ↦ |A.z x j|) := by
  obtain ⟨z₀, ⟨hz₀, hf₀⟩, _⟩ := A.eval_eq x
  have hzz₀ : z₀ = A.z x := A.z_unique hz₀
  rwa [← hzz₀]

/-- Auxiliary vector `c̃ := (I - L)⁻¹ c`. -/
noncomputable def tildeC : Fin s → ℝ :=
  (1 - A.L)⁻¹ *ᵥ A.c

theorem tildeC_def : A.tildeC = (1 - A.L)⁻¹ *ᵥ A.c := by rfl

/-- Auxiliary vector `b̃ := b + Y c̃`. -/
noncomputable def tildeB : Fin m → ℝ :=
  A.b + A.Y *ᵥ A.tildeC

theorem tildeB_def : A.tildeB = A.b + A.Y *ᵥ A.tildeC := by rfl

/-- Auxiliary matrix `L̃ := (I - L)⁻¹ (I + L)`. -/
noncomputable def tildeL : Matrix (Fin s) (Fin s) ℝ :=
  (1 - A.L)⁻¹ * (1 + A.L)

theorem tildeL_def : A.tildeL = (1 - A.L)⁻¹ * (1 + A.L) := by rfl

/-- Auxiliary matrix `Ỹ := Y (I + L̃)`. -/
noncomputable def tildeY : Matrix (Fin m) (Fin s) ℝ :=
  A.Y * (1 + A.tildeL)

theorem tildeY_def : A.tildeY = A.Y * (1 + A.tildeL) := by rfl

/-- Auxiliary matrix `Z̃ := (I - L)⁻¹ Z`. -/
noncomputable def tildeZ : Matrix (Fin s) (Fin n) ℝ :=
  (1 - A.L)⁻¹ * A.Z

theorem tildeZ_def : A.tildeZ = (1 - A.L)⁻¹ * A.Z := by rfl

/-- Auxiliary matrix `J̃ := J + Y Z̃`. -/
noncomputable def tildeJ : Matrix (Fin m) (Fin n) ℝ :=
  A.J + A.Y * A.tildeZ

theorem tildeJ_def : A.tildeJ = A.J + A.Y * A.tildeZ := by rfl

/-- Auxiliary vector `č := c̃ - Z̃ J̃⁻¹ b̃` for square `m = n` systems. -/
noncomputable def checkC (A : AbsNormalForm n n s) : Fin s → ℝ :=
  A.tildeC - A.tildeZ *ᵥ (A.tildeJ⁻¹ *ᵥ A.tildeB)

theorem checkC_def (A : AbsNormalForm n n s) :
    A.checkC = A.tildeC - A.tildeZ *ᵥ (A.tildeJ⁻¹ *ᵥ A.tildeB) := by rfl

/-- Auxiliary matrix `Š := L̃ - Z̃ J̃⁻¹ Ỹ` for square `m = n` systems. -/
noncomputable def checkS (A : AbsNormalForm n n s) : Matrix (Fin s) (Fin s) ℝ :=
  A.tildeL - A.tildeZ * A.tildeJ⁻¹ * A.tildeY

theorem checkS_def (A : AbsNormalForm n n s) :
    A.checkS = A.tildeL - A.tildeZ * A.tildeJ⁻¹ * A.tildeY := by rfl

/-- Since `L` is strictly lower triangular, `L̃ = (I - L)⁻¹ (I + L)` is unit lower triangular.
-/
theorem tildeL_isUnitLowerTriangular : A.tildeL.IsUnitLowerTriangular :=
  A.strictLower_L.one_sub_isUnitLowerTriangular.inv.mul
    A.strictLower_L.one_add_isUnitLowerTriangular

/-- Decomposition of any vector `z : Fin s → ℝ` into nonnegative complementary parts
`u = max 0 z` and `w = max 0 (-z)`. -/
theorem posPart_negPart_isNCPSolution (z : Fin s → ℝ) :
    let u : Fin s → ℝ := fun i ↦ max 0 (z i)
    let w : Fin s → ℝ := fun i ↦ max 0 (-z i)
    z = u - w ∧ (fun i ↦ |z i|) = u + w ∧ Complementarity.IsNCPSolution (fun _ ↦ u) w := by
  dsimp only
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply]
    rcases le_total 0 (z i) with hi | hi
    · rw [max_eq_right hi, max_eq_left (neg_nonpos.mpr hi), sub_zero]
    · rw [max_eq_left hi, max_eq_right (neg_nonneg.mpr hi), zero_sub, neg_neg]
  · simp only [Pi.add_apply]
    rcases le_total 0 (z i) with hi | hi
    · rw [abs_of_nonneg hi, max_eq_right hi, max_eq_left (neg_nonpos.mpr hi), add_zero]
    · rw [abs_of_nonpos hi, max_eq_left hi, max_eq_right (neg_nonneg.mpr hi), zero_add]
  · rw [Complementarity.isNCPSolution_iff]
    refine ⟨fun i ↦ le_max_left 0 (-z i), fun i ↦ le_max_left 0 (z i), fun i ↦ ?_⟩
    rcases le_total 0 (z i) with hi | hi
    · rw [max_eq_left (neg_nonpos.mpr hi), zero_mul]
    · rw [max_eq_left hi, mul_zero]

/-- Conversely, any nonnegative complementary pair `0 ≤ u`, `0 ≤ w`, `w ⊥ u` reconstructs
`z = u - w` with `|z| = u + w`. -/
theorem of_isNCPSolution_posPart_negPart {u w : Fin s → ℝ}
    (hncp : Complementarity.IsNCPSolution (fun _ ↦ u) w) :
    (∀ i, max 0 ((u - w) i) = u i) ∧
    (∀ i, max 0 (-(u - w) i) = w i) ∧
    (fun i ↦ |(u - w) i|) = u + w := by
  rw [Complementarity.isNCPSolution_iff] at hncp
  obtain ⟨hw, hu, hperp⟩ := hncp
  have hu_eq : ∀ i, max 0 ((u - w) i) = u i := fun i ↦ by
    rcases (hw i).eq_or_lt with hwi | hwi
    · simp [← hwi, hu i]
    · have hui : u i = 0 := (mul_eq_zero.mp (hperp i)).resolve_left hwi.ne'
      simp only [Pi.sub_apply, hui, zero_sub]
      exact max_eq_left (neg_nonpos.mpr (hw i))
  have hw_eq : ∀ i, max 0 (-(u - w) i) = w i := fun i ↦ by
    rcases (hw i).eq_or_lt with hwi | hwi
    · simp [← hwi, hu i]
    · have hui : u i = 0 := (mul_eq_zero.mp (hperp i)).resolve_left hwi.ne'
      simp only [Pi.sub_apply, hui, zero_sub, neg_neg]
      exact max_eq_right (hw i)
  refine ⟨hu_eq, hw_eq, funext fun i ↦ ?_⟩
  rcases (hw i).eq_or_lt with hwi | hwi
  · simp [← hwi, abs_of_nonneg (hu i)]
  · have hui : u i = 0 := (mul_eq_zero.mp (hperp i)).resolve_left hwi.ne'
    simp [hui, abs_of_nonpos (neg_nonpos.mpr (hw i))]

/-- Elimination identity: `u - w = c + Z *ᵥ x + L *ᵥ (u + w)` is equivalent to
`u = c̃ + Z̃ *ᵥ x + L̃ *ᵥ w`. -/
theorem u_eq_tilde_iff (x : Fin n → ℝ) (u w : Fin s → ℝ) :
    u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) ↔
      u = A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w := by
  have hunit := A.strictLower_L.isUnit_one_sub
  have hmul_inv : (1 - A.L) * (1 - A.L)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv_mul : (1 - A.L)⁻¹ * (1 - A.L) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hrearr : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) ↔
      (1 - A.L) *ᵥ u = A.c + A.Z *ᵥ x + (1 + A.L) *ᵥ w := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
    constructor <;> intro h
    · calc u - A.L *ᵥ u
          = (u - w) - A.L *ᵥ (u + w) + (w + A.L *ᵥ w) := by
              rw [Matrix.mulVec_add]; abel
        _ = (A.c + A.Z *ᵥ x + A.L *ᵥ (u + w)) - A.L *ᵥ (u + w) + (w + A.L *ᵥ w) := by rw [h]
        _ = A.c + A.Z *ᵥ x + (w + A.L *ᵥ w) := by abel
    · calc u - w
          = (u - A.L *ᵥ u) + A.L *ᵥ u - w := by abel
        _ = (A.c + A.Z *ᵥ x + (w + A.L *ᵥ w)) + A.L *ᵥ u - w := by rw [h]
        _ = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) := by
              rw [Matrix.mulVec_add]; abel
  rw [hrearr]
  constructor
  · intro h
    calc u = ((1 - A.L)⁻¹ * (1 - A.L)) *ᵥ u := by rw [hinv_mul, Matrix.one_mulVec]
      _ = (1 - A.L)⁻¹ *ᵥ ((1 - A.L) *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (1 - A.L)⁻¹ *ᵥ (A.c + A.Z *ᵥ x + (1 + A.L) *ᵥ w) := by rw [h]
      _ = A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w := by
            simp only [tildeC, tildeZ, tildeL, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  · intro h
    calc (1 - A.L) *ᵥ u
        = (1 - A.L) *ᵥ (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) := by rw [h]
      _ = ((1 - A.L) * (1 - A.L)⁻¹) *ᵥ A.c + (((1 - A.L) * (1 - A.L)⁻¹) * A.Z) *ᵥ x +
            (((1 - A.L) * (1 - A.L)⁻¹) * (1 + A.L)) *ᵥ w := by
            simp only [tildeC, tildeZ, tildeL, Matrix.mulVec_add, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
      _ = A.c + A.Z *ᵥ x + (1 + A.L) *ᵥ w := by
            rw [hmul_inv, Matrix.one_mul, Matrix.one_mul, Matrix.one_mulVec]

/-- Substitution identity: when `u = c̃ + Z̃ *ᵥ x + L̃ *ᵥ w`, the output expression simplifies
to `b + J *ᵥ x + Y *ᵥ (u + w) = b̃ + J̃ *ᵥ x + Ỹ *ᵥ w`. -/
theorem f_eq_tilde_of_u_eq {x : Fin n → ℝ} {u w : Fin s → ℝ}
    (hu : u = A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) :
    A.b + A.J *ᵥ x + A.Y *ᵥ (u + w) = A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w := by
  rw [hu]
  simp only [tildeB, tildeJ, tildeY, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_add, Matrix.mul_one]
  abel

/-- Every `x : Fin n → ℝ` admits a unique complementarity vector `w : Fin s → ℝ` solving
`0 ≤ w ⊥ c̃ + Z̃ *ᵥ x + L̃ *ᵥ w ≥ 0`, and for this `w`,
`A.f x = b̃ + J̃ *ᵥ x + Ỹ *ᵥ w`. -/
theorem exists_unique_w_newMLCP (x : Fin n → ℝ) :
    ∃! w : Fin s → ℝ,
      Complementarity.IsNCPSolution (fun v ↦ A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ v) w ∧
      A.f x = A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w := by
  let z₀ := A.z x
  let u₀ : Fin s → ℝ := fun i ↦ max 0 (z₀ i)
  let w₀ : Fin s → ℝ := fun i ↦ max 0 (-z₀ i)
  obtain ⟨hz₀_sub, hz₀_abs, hncp₀⟩ := posPart_negPart_isNCPSolution z₀
  have hz₀_eq : u₀ - w₀ = A.c + A.Z *ᵥ x + A.L *ᵥ (u₀ + w₀) := by
    rw [← hz₀_sub, ← hz₀_abs]
    exact A.z_eq x
  have hu₀_eq : u₀ = A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w₀ :=
    (A.u_eq_tilde_iff x u₀ w₀).mp hz₀_eq
  have hncp_w₀ :
      Complementarity.IsNCPSolution
        (fun v ↦ A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ v) w₀ := by
    rw [Complementarity.isNCPSolution_iff] at hncp₀ ⊢
    simpa only [← hu₀_eq] using hncp₀
  have hf_w₀ : A.f x = A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w₀ := by
    rw [A.f_eq x, hz₀_abs]
    exact A.f_eq_tilde_of_u_eq hu₀_eq
  refine ⟨w₀, ⟨hncp_w₀, hf_w₀⟩, ?_⟩
  rintro w ⟨hncp_w, -⟩
  let u : Fin s → ℝ := A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w
  obtain ⟨-, hw_eq, habs_eq⟩ := of_isNCPSolution_posPart_negPart hncp_w
  have hz_eq : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) :=
    (A.u_eq_tilde_iff x u w).mpr rfl
  have hz_fixed : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (fun j ↦ |(u - w) j|) := by
    rwa [habs_eq]
  have hzw : u - w = z₀ := A.z_unique hz_fixed
  ext i
  rw [← hw_eq i, hzw]

end AbsNormalForm

end AbsNormalFormDefs

end Papers.arxiv_2501_18503
