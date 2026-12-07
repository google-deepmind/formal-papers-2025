module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Holroyd, Radu Cimpeanu, Susana N.
   Gomes, "Non-linear estimators for the observation and stabilisation of falling liquid films",
   arXiv:2506.16987 (v1), https://arxiv.org/abs/2506.16987v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2506_16987.NavierStokesFilm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Staggered Finite Differences and Cyclic Pentadiagonal Jacobian Schur Complement

This module formalizes Appendix A (`sec:computational_cost`, equation `(A.1)` `eqn:jacobian`
and `fig:jacobian_sparsity`, lines 443–459) of Oscar Holroyd, Radu Cimpeanu, and Susana N. Gomes,
*Non-linear estimators for the observation and stabilisation of falling liquid films*
(`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `staggeredForwardDiff`, `staggeredBackwardDiff`, `staggeredMidpointAvg`,
  `periodicCentralDiff1`, `periodicCentralDiff2`, `staggeredThirdDiff`: uniform periodic grid
  (`ZMod n`) and half-grid staggered finite-difference matrices (`Matrix.circulant`), proving
  `periodicCentralDiff2 = staggeredBackwardDiff * staggeredForwardDiff`, the asymmetric 4-point
  staggered third-derivative stencil `staggeredThirdDiff = staggeredForwardDiff *
  periodicCentralDiff2`, and transpose skew-symmetry/symmetry.
- `schurComplement`, `blockJacobianInvCandidate`, `fromBlocks_one₁₁_mul_inv_formula`,
  `isUnit_fromBlocks_one₁₁_iff`: Crank–Nicolson implicit Newton Jacobian
  `J = Matrix.fromBlocks 1 J_zw J_wz J_ww` (`eqn:jacobian`) with `J_zz = 1`, explicit blockwise
  inverse formula, and equivalence of invertibility with the Schur complement
  `S = J_ww - J_wz * J_zw`.
- `IsCirculantZMod`, `HasCyclicBandwidth`, `HasOffsetSupport`, `isCirculantZMod_schurComplement`,
  `hasCyclicBandwidth_schurComplement`, `hasOffsetSupport_schurComplement`: general circulant,
  symmetric bandwidth, and asymmetric cyclic offset-support preservation for Schur complements.
- `staggeredWRFluxRHS`, `staggeredWRJzw`, `staggeredWRJwz`, `staggeredWRJww`,
  `hasDerivAt_staggeredWR_crankNicolson`, `hasOffsetSupport_staggeredWRJwz`,
  `hasCyclicBandwidth_staggeredWR_schurComplement`,
  `isCirculantZMod_staggeredWR_schurComplement_uniform`: instantiation on the actual nonlinear
  Crank–Nicolson staggered weighted-residual estimator Jacobian (`eqn:wr_est_1`–`eqn:wr_est_2`),
  proving that `J_wz` has the asymmetric 4-point `z_{xxx}` stencil `{-1, 0, 1, 2}`, `J_zw` has
  stencil `{-1, 0}`, their product cancels asymmetry into `{-2, -1, 0, 1, 2}`, `S` is always
  cyclic pentadiagonal (`HasCyclicBandwidth S 2`), and at uniform states (such as Nusselt) `S` is
  both circulant and cyclic pentadiagonal.

## Source correspondence (`article-arxiv.tex`, Appendix A, lines 443–459)

- `sec:computational_cost` (equation `(A.1)`): `staggeredForwardDiff`, `staggeredBackwardDiff`,
  `staggeredMidpointAvg`, `periodicCentralDiff1`, `periodicCentralDiff2`, `staggeredThirdDiff`,
  `schurComplement`, `fromBlocks_one₁₁_mul_inv_formula`, `isUnit_fromBlocks_one₁₁_iff`,
  `isCirculantZMod_schurComplement`, `hasCyclicBandwidth_schurComplement`,
  `hasDerivAt_staggeredWR_crankNicolson`, `hasCyclicBandwidth_staggeredWR_schurComplement`,
  `isCirculantZMod_staggeredWR_schurComplement_uniform`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2506_16987

/-! ### 1. Periodic and Staggered Half-Grid Finite Differences on `ZMod n` -/

section StaggeredFiniteDifferences

/-- Staggered forward difference matrix `(δ⁺ v)_i = (v_{i+1} - v_i) / Δx` on `ZMod n` mapping
cell-centered heights `z_i` to half-grid locations `x_{i+1/2}`. -/
def staggeredForwardDiff (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    if k = 0 then -1 / Δx else if k = -1 then 1 / Δx else 0

theorem staggeredForwardDiff_def (n : ℕ) (Δx : ℝ) :
    staggeredForwardDiff n Δx = Matrix.circulant fun k : ZMod n ↦
      if k = 0 then -1 / Δx else if k = -1 then 1 / Δx else 0 := by rfl

/-- Staggered backward difference matrix `(δ⁻ w)_i = (w_i - w_{i-1}) / Δx` on `ZMod n` mapping
half-grid fluxes `w_{i+1/2}` back to cell centers `x_i`. -/
def staggeredBackwardDiff (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    if k = 0 then 1 / Δx else if k = 1 then -1 / Δx else 0

theorem staggeredBackwardDiff_def (n : ℕ) (Δx : ℝ) :
    staggeredBackwardDiff n Δx = Matrix.circulant fun k : ZMod n ↦
      if k = 0 then 1 / Δx else if k = 1 then -1 / Δx else 0 := by rfl

/-- Second-order periodic central first derivative `(D₁ v)_i = (v_{i+1} - v_{i-1}) / (2 Δx)`. -/
def periodicCentralDiff1 (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    (if k = -1 then 1 / (2 * Δx) else 0) - (if k = 1 then 1 / (2 * Δx) else 0)

theorem periodicCentralDiff1_def (n : ℕ) (Δx : ℝ) :
    periodicCentralDiff1 n Δx = Matrix.circulant fun k : ZMod n ↦
      (if k = -1 then 1 / (2 * Δx) else 0) - (if k = 1 then 1 / (2 * Δx) else 0) := by rfl

/-- Second-order periodic central second derivative
`(D₂ v)_i = (v_{i+1} - 2 v_i + v_{i-1}) / Δx^2`. -/
def periodicCentralDiff2 (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    (if k = 0 then -2 / Δx ^ 2 else 0) +
      (if k = 1 then 1 / Δx ^ 2 else 0) +
      (if k = -1 then 1 / Δx ^ 2 else 0)

theorem periodicCentralDiff2_def (n : ℕ) (Δx : ℝ) :
    periodicCentralDiff2 n Δx = Matrix.circulant fun k : ZMod n ↦
      (if k = 0 then -2 / Δx ^ 2 else 0) +
        (if k = 1 then 1 / Δx ^ 2 else 0) +
        (if k = -1 then 1 / Δx ^ 2 else 0) := by rfl

private lemma zmod_one_ne_zero {n : ℕ} (hn : 1 < n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  let : Fact (1 < n) := ⟨hn⟩
  rw [ZMod.val_one, ZMod.val_zero] at hval
  exact one_ne_zero hval

/-- Action of `staggeredForwardDiff` on a periodic grid vector `v : ZMod n → ℝ`. -/
theorem staggeredForwardDiff_mulVec {n : ℕ} [NeZero n] (hn : 1 < n) (Δx : ℝ) (v : ZMod n → ℝ)
    (i : ZMod n) :
    (staggeredForwardDiff n Δx).mulVec v i = (v (i + 1) - v i) / Δx := by
  have h10 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero hn
  have hm10 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr h10
  have hne : i ≠ i + 1 := by
    intro h
    apply h10
    have := congrArg (· - i) h
    simpa using this.symm
  simp only [staggeredForwardDiff, Matrix.circulant, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsub1 : (i - (i + 1) : ZMod n) = -1 := by ring
  rw [Finset.sum_eq_add_of_mem i (i + 1) (Finset.mem_univ i) (Finset.mem_univ (i + 1)) hne]
  · simp [sub_self, hsub1, hm10]
    ring
  · rintro j _ ⟨hji, hj1⟩
    have hsub0 : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hji)
    have hsubm1 : i - j ≠ -1 := by
      intro heq
      apply hj1
      calc j = i - (i - j) := (sub_sub_cancel i j).symm
        _ = i - (-1) := by rw [heq]
        _ = i + 1 := sub_neg_eq_add i 1
    simp [hsub0, hsubm1]

/-- Action of `staggeredBackwardDiff` on a staggered grid vector `w : ZMod n → ℝ`. -/
theorem staggeredBackwardDiff_mulVec {n : ℕ} [NeZero n] (hn : 1 < n) (Δx : ℝ) (w : ZMod n → ℝ)
    (i : ZMod n) :
    (staggeredBackwardDiff n Δx).mulVec w i = (w i - w (i - 1)) / Δx := by
  have h10 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero hn
  have hne : i ≠ i - 1 := by
    intro h
    apply h10
    have := congrArg (i - ·) h
    simpa using this.symm
  simp only [staggeredBackwardDiff, Matrix.circulant, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsub1 : (i - (i - 1) : ZMod n) = 1 := by ring
  rw [Finset.sum_eq_add_of_mem i (i - 1) (Finset.mem_univ i) (Finset.mem_univ (i - 1)) hne]
  · simp [sub_self, hsub1, h10]
    ring
  · rintro j _ ⟨hji, hj1⟩
    have hsub0 : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hji)
    have hsub1' : i - j ≠ 1 := by
      intro heq
      apply hj1
      calc j = i - (i - j) := (sub_sub_cancel i j).symm
        _ = i - 1 := by rw [heq]
    simp [hsub0, hsub1']

/-- **Staggered factorization of the periodic second derivative (`sec:computational_cost`):**
applying `staggeredForwardDiff` followed by `staggeredBackwardDiff` recovers
`periodicCentralDiff2` on `ZMod n` (`1 < n`). -/
theorem staggeredBackwardDiff_mul_staggeredForwardDiff {n : ℕ} [NeZero n] (hn : 1 < n) (Δx : ℝ) :
    staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx = periodicCentralDiff2 n Δx := by
  ext i j
  have hmul : (staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx) i j =
      ((staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx).mulVec (Pi.single j (1 : ℝ))) i :=
    (congrFun (Matrix.mulVec_single_one (staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx) j)
      i).symm
  rw [hmul, ← Matrix.mulVec_mulVec,
    staggeredBackwardDiff_mulVec hn,
    staggeredForwardDiff_mulVec hn,
    staggeredForwardDiff_mulVec hn]
  simp only [periodicCentralDiff2, Matrix.circulant, Matrix.of_apply, Pi.single_apply]
  have h_eq1 : (i + 1 = j) ↔ (i - j = -1) := by
    constructor <;> intro h <;> linear_combination h
  have h_eqm1 : (i - 1 = j) ↔ (i - j = 1) := by
    constructor <;> intro h <;> linear_combination h
  have h_eq0 : (i = j) ↔ (i - j = 0) := sub_eq_zero.symm
  have h_eq2 : (i - 1 + 1 = j) ↔ (i - j = 0) := by
    rw [sub_add_cancel]; exact h_eq0
  simp_rw [h_eq2, h_eq1, h_eqm1, h_eq0]
  split_ifs <;> ring

/-- Skew-symmetry of `periodicCentralDiff1`: `(D₁)ᵀ = -D₁`. -/
theorem periodicCentralDiff1_transpose (n : ℕ) (Δx : ℝ) :
    (periodicCentralDiff1 n Δx)ᵀ = -periodicCentralDiff1 n Δx := by
  ext i j
  simp only [periodicCentralDiff1, Matrix.transpose_apply, Matrix.neg_apply, Matrix.circulant,
    Matrix.of_apply]
  have h1 : (j - i = -1) ↔ (i - j = 1) := by
    constructor <;> intro h <;> linear_combination -h
  have hm1 : (j - i = 1) ↔ (i - j = -1) := by
    constructor <;> intro h <;> linear_combination -h
  simp_rw [h1, hm1]
  ring

/-- Symmetry of `periodicCentralDiff2`: `(D₂)ᵀ = D₂`. -/
theorem isSymm_periodicCentralDiff2 (n : ℕ) (Δx : ℝ) :
    (periodicCentralDiff2 n Δx).IsSymm := by
  ext i j
  simp only [periodicCentralDiff2, Matrix.transpose_apply, Matrix.circulant, Matrix.of_apply]
  have h0 : (j - i = 0) ↔ (i - j = 0) := by
    constructor <;> intro h <;> linear_combination -h
  have h1 : (j - i = 1) ↔ (i - j = -1) := by
    constructor <;> intro h <;> linear_combination -h
  have hm1 : (j - i = -1) ↔ (i - j = 1) := by
    constructor <;> intro h <;> linear_combination -h
  simp_rw [h0, h1, hm1]
  ring

end StaggeredFiniteDifferences

/-! ### 2. Appendix A Block Jacobian, Schur Complement & Cyclic Pentadiagonal Sparsity -/

section AppendixASchurComplement

variable {n : Type*}

/-- Schur complement `S = J_ww - J_wz * J_zw` of the 2×2 Crank–Nicolson Newton Jacobian
`J = Matrix.fromBlocks 1 J_zw J_wz J_ww` (`eqn:jacobian`, line 458) where `J_zz = 1`. -/
def schurComplement [Fintype n] (J_zw J_wz J_ww : Matrix n n ℝ) : Matrix n n ℝ :=
  J_ww - J_wz * J_zw

theorem schurComplement_def [Fintype n] (J_zw J_wz J_ww : Matrix n n ℝ) :
    schurComplement J_zw J_wz J_ww = J_ww - J_wz * J_zw := by
  rfl

@[simp, grind =]
theorem schurComplement_apply [Fintype n] (J_zw J_wz J_ww : Matrix n n ℝ) (i j : n) :
    schurComplement J_zw J_wz J_ww i j = (J_ww - J_wz * J_zw) i j := by
  rfl

/-- Explicit 2×2 block inverse candidate for `J = Matrix.fromBlocks 1 J_zw J_wz J_ww` in terms of
`S_inv` (inverse of `S = schurComplement J_zw J_wz J_ww`):
`[[1 + J_zw * S_inv * J_wz, -J_zw * S_inv], [-S_inv * J_wz, S_inv]]`. -/
def blockJacobianInvCandidate [Fintype n] [DecidableEq n]
    (J_zw J_wz S_inv : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (1 + J_zw * S_inv * J_wz) (-(J_zw * S_inv)) (-(S_inv * J_wz)) S_inv

/-- **Exact blockwise inverse identities (`eqn:jacobian`, line 458).** If `S * S_inv = 1` and
`S_inv * S = 1` where `S = schurComplement J_zw J_wz J_ww`, then `blockJacobianInvCandidate` is
both a right and left inverse of `Matrix.fromBlocks 1 J_zw J_wz J_ww`. -/
theorem fromBlocks_one₁₁_mul_inv_formula [Fintype n] [DecidableEq n]
    (J_zw J_wz J_ww S_inv : Matrix n n ℝ)
    (hR : schurComplement J_zw J_wz J_ww * S_inv = 1)
    (hL : S_inv * schurComplement J_zw J_wz J_ww = 1) :
    Matrix.fromBlocks 1 J_zw J_wz J_ww * blockJacobianInvCandidate J_zw J_wz S_inv = 1 ∧
      blockJacobianInvCandidate J_zw J_wz S_inv * Matrix.fromBlocks 1 J_zw J_wz J_ww = 1 := by
  have hSR : J_ww * S_inv - J_wz * (J_zw * S_inv) = 1 := by
    have h := hR
    rw [schurComplement_def, Matrix.sub_mul, Matrix.mul_assoc] at h
    exact h
  have hSL : S_inv * J_ww - (S_inv * J_wz) * J_zw = 1 := by
    have h := hL
    rw [schurComplement_def, Matrix.mul_sub, ← Matrix.mul_assoc] at h
    exact h
  refine ⟨?_, ?_⟩
  · dsimp only [blockJacobianInvCandidate]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel_right]
    · simp only [Matrix.one_mul, Matrix.mul_neg, neg_add_cancel]
    · have h1 : J_wz * (1 + J_zw * S_inv * J_wz) + J_ww * -(S_inv * J_wz) =
          J_wz - (J_ww * S_inv - J_wz * (J_zw * S_inv)) * J_wz := by
        noncomm_ring
      rw [h1, hSR, Matrix.one_mul, sub_self]
    · rw [Matrix.mul_neg, neg_add_eq_sub, hSR]
  · dsimp only [blockJacobianInvCandidate]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel_right]
    · have h1 : (1 + J_zw * S_inv * J_wz) * J_zw + -(J_zw * S_inv) * J_ww =
          J_zw - J_zw * (S_inv * J_ww - (S_inv * J_wz) * J_zw) := by
        noncomm_ring
      rw [h1, hSL, Matrix.mul_one, sub_self]
    · simp only [Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.neg_mul, neg_add_eq_sub, hSL]

/-- **Invertibility equivalence via the Schur complement (`eqn:jacobian`).** The `2n × 2n`
Crank–Nicolson Jacobian `Matrix.fromBlocks 1 J_zw J_wz J_ww` is a unit if and only if its Schur
complement `schurComplement J_zw J_wz J_ww` is a unit. -/
theorem isUnit_fromBlocks_one₁₁_iff [Fintype n] [DecidableEq n]
    (J_zw J_wz J_ww : Matrix n n ℝ) :
    IsUnit (Matrix.fromBlocks 1 J_zw J_wz J_ww) ↔ IsUnit (schurComplement J_zw J_wz J_ww) := by
  constructor
  · rintro ⟨uJ, huJ⟩
    let U₁₁ : Matrix n n ℝ := uJ.inv.toBlocks₁₁
    let U₁₂ : Matrix n n ℝ := uJ.inv.toBlocks₁₂
    let U₂₁ : Matrix n n ℝ := uJ.inv.toBlocks₂₁
    let U₂₂ : Matrix n n ℝ := uJ.inv.toBlocks₂₂
    have hJU : Matrix.fromBlocks 1 J_zw J_wz J_ww *
        Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ = 1 := by
      have hdecomp := Matrix.fromBlocks_toBlocks uJ.inv
      rw [hdecomp, ← huJ, uJ.val_inv]
    have hUJ : Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ *
        Matrix.fromBlocks 1 J_zw J_wz J_ww = 1 := by
      have hdecomp := Matrix.fromBlocks_toBlocks uJ.inv
      rw [hdecomp, ← huJ, uJ.inv_val]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hJU hUJ
    have hJU₁₂ : 1 * U₁₂ + J_zw * U₂₂ = 0 := congrArg Matrix.toBlocks₁₂ hJU
    have hJU₂₂ : J_wz * U₁₂ + J_ww * U₂₂ = 1 := congrArg Matrix.toBlocks₂₂ hJU
    have hUJ₂₁ : U₂₁ * 1 + U₂₂ * J_wz = 0 := congrArg Matrix.toBlocks₂₁ hUJ
    have hUJ₂₂ : U₂₁ * J_zw + U₂₂ * J_ww = 1 := congrArg Matrix.toBlocks₂₂ hUJ
    rw [Matrix.one_mul] at hJU₁₂
    rw [Matrix.mul_one] at hUJ₂₁
    have hU₁₂ : U₁₂ = -(J_zw * U₂₂) := eq_neg_of_add_eq_zero_left hJU₁₂
    have hU₂₁ : U₂₁ = -(U₂₂ * J_wz) := eq_neg_of_add_eq_zero_left hUJ₂₁
    have hSR : schurComplement J_zw J_wz J_ww * U₂₂ = 1 := by
      rw [schurComplement_def, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hU₁₂] at hJU₂₂
      calc J_ww * U₂₂ - J_wz * (J_zw * U₂₂)
          = J_wz * -(J_zw * U₂₂) + J_ww * U₂₂ := by rw [Matrix.mul_neg]; abel
        _ = 1 := hJU₂₂
    have hSL : U₂₂ * schurComplement J_zw J_wz J_ww = 1 := by
      rw [schurComplement_def, Matrix.mul_sub, ← Matrix.mul_assoc]
      rw [hU₂₁] at hUJ₂₂
      calc U₂₂ * J_ww - U₂₂ * J_wz * J_zw
          = -(U₂₂ * J_wz) * J_zw + U₂₂ * J_ww := by rw [Matrix.neg_mul]; abel
        _ = 1 := hUJ₂₂
    exact ⟨⟨schurComplement J_zw J_wz J_ww, U₂₂, hSR, hSL⟩, rfl⟩
  · rintro ⟨uS, huS⟩
    obtain ⟨hR, hL⟩ := fromBlocks_one₁₁_mul_inv_formula J_zw J_wz J_ww uS.inv
      (by rw [← huS]; exact uS.val_inv) (by rw [← huS]; exact uS.inv_val)
    exact ⟨⟨Matrix.fromBlocks 1 J_zw J_wz J_ww,
      blockJacobianInvCandidate J_zw J_wz uS.inv, hR, hL⟩, rfl⟩

/-- A matrix `M : Matrix (ZMod N) (ZMod N) ℝ` is **circulant** if there exists a first-column
generator `v : ZMod N → ℝ` with `M = Matrix.circulant v`. -/
def IsCirculantZMod {N : ℕ} (M : Matrix (ZMod N) (ZMod N) ℝ) : Prop :=
  ∃ v : ZMod N → ℝ, M = Matrix.circulant v

@[simp, grind =]
theorem isCirculantZMod_iff {N : ℕ} {M : Matrix (ZMod N) (ZMod N) ℝ} :
    IsCirculantZMod M ↔ ∃ v : ZMod N → ℝ, M = Matrix.circulant v := by
  rfl

/-- **Circulant preservation under Schur complement (`sec:computational_cost`, line 458):**
if `J_zw`, `J_wz`, and `J_ww` are circulant matrices on `ZMod N`, then the Schur complement
`S = schurComplement J_zw J_wz J_ww` is also circulant. -/
theorem isCirculantZMod_schurComplement {N : ℕ} [NeZero N]
    {J_zw J_wz J_ww : Matrix (ZMod N) (ZMod N) ℝ}
    (hzw : IsCirculantZMod J_zw) (hwz : IsCirculantZMod J_wz) (hww : IsCirculantZMod J_ww) :
    IsCirculantZMod (schurComplement J_zw J_wz J_ww) := by
  obtain ⟨vzw, rfl⟩ := hzw
  obtain ⟨vwz, rfl⟩ := hwz
  obtain ⟨vww, rfl⟩ := hww
  refine ⟨vww - Matrix.circulant vwz *ᵥ vzw, ?_⟩
  rw [schurComplement_def, Matrix.circulant_mul, Matrix.circulant_sub]

/-- Cyclic Lee distance `min ((i - j).val) ((j - i).val)` on `ZMod N`. -/
def cyclicDist {N : ℕ} (i j : ZMod N) : ℕ :=
  min (ZMod.val (i - j)) (ZMod.val (j - i))

/-- Triangle inequality for `cyclicDist` on `ZMod N` (`[NeZero N]`). -/
theorem cyclicDist_triangle {N : ℕ} [NeZero N] (i k j : ZMod N) :
    cyclicDist i j ≤ cyclicDist i k + cyclicDist k j := by
  have hval_add : ∀ a b : ZMod N, ZMod.val (a + b) ≤ ZMod.val a + ZMod.val b := fun a b ↦ by
    rw [ZMod.val_add]
    exact Nat.mod_le _ _
  have hval_sub_nat : ∀ a b : ZMod N, ZMod.val a ≤ ZMod.val b →
      ZMod.val (b - a) = ZMod.val b - ZMod.val a := fun a b hab ↦ by
    have hbN : ZMod.val b < N := ZMod.val_lt b
    have hcast : b - a = ((ZMod.val b - ZMod.val a : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdiff_sub : ∀ x y z : ZMod N,
      cyclicDist x y ≤ ZMod.val (x - z) + ZMod.val (y - z) := fun x y z ↦ by
    rcases le_total (ZMod.val (y - z)) (ZMod.val (x - z)) with hle | hle
    · have hsub : x - y = (x - z) - (y - z) := by ring
      have hv := hval_sub_nat (y - z) (x - z) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (x - y) := min_le_left _ _
      omega
    · have hsub : y - x = (y - z) - (x - z) := by ring
      have hv := hval_sub_nat (x - z) (y - z) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (y - x) := min_le_right _ _
      omega
  have hdiff_sub_left : ∀ x y z : ZMod N,
      cyclicDist x y ≤ ZMod.val (z - x) + ZMod.val (z - y) := fun x y z ↦ by
    rcases le_total (ZMod.val (z - y)) (ZMod.val (z - x)) with hle | hle
    · have hsub : y - x = (z - x) - (z - y) := by ring
      have hv := hval_sub_nat (z - y) (z - x) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (y - x) := min_le_right _ _
      omega
    · have hsub : x - y = (z - y) - (z - x) := by ring
      have hv := hval_sub_nat (z - x) (z - y) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (x - y) := min_le_left _ _
      omega
  have hik_l : cyclicDist i k = min (ZMod.val (i - k)) (ZMod.val (k - i)) := rfl
  have hkj_r : cyclicDist k j = min (ZMod.val (k - j)) (ZMod.val (j - k)) := rfl
  rw [hik_l, hkj_r]
  rcases le_total (ZMod.val (i - k)) (ZMod.val (k - i)) with hik | hik <;>
    rcases le_total (ZMod.val (k - j)) (ZMod.val (j - k)) with hkj | hkj
  · rw [min_eq_left hik, min_eq_left hkj]
    have h1 : ZMod.val (i - j) ≤ ZMod.val (i - k) + ZMod.val (k - j) := by
      have : i - j = (i - k) + (k - j) := by ring
      rw [this]
      exact hval_add _ _
    exact (min_le_left _ _).trans h1
  · rw [min_eq_left hik, min_eq_right hkj]
    exact hdiff_sub i j k
  · rw [min_eq_right hik, min_eq_left hkj]
    exact hdiff_sub_left i j k
  · rw [min_eq_right hik, min_eq_right hkj]
    have h2 : ZMod.val (j - i) ≤ ZMod.val (j - k) + ZMod.val (k - i) := by
      have : j - i = (j - k) + (k - i) := by ring
      rw [this]
      exact hval_add _ _
    have hmin : cyclicDist i j ≤ ZMod.val (j - i) := min_le_right _ _
    omega

/-- A matrix `M : Matrix (ZMod N) (ZMod N) ℝ` has **cyclic bandwidth `≤ b`** if `M i j = 0`
whenever `b < cyclicDist i j` (so `b = 1` is cyclic tridiagonal and `b = 2` is cyclic
pentadiagonal). -/
def HasCyclicBandwidth {N : ℕ} (M : Matrix (ZMod N) (ZMod N) ℝ) (b : ℕ) : Prop :=
  ∀ i j : ZMod N, b < cyclicDist i j → M i j = 0

@[simp, grind =]
theorem hasCyclicBandwidth_iff {N : ℕ} {M : Matrix (ZMod N) (ZMod N) ℝ} {b : ℕ} :
    HasCyclicBandwidth M b ↔ ∀ i j : ZMod N, b < cyclicDist i j → M i j = 0 := by
  rfl

/-- **Symmetric cyclic bandwidth preservation under Schur complement:**
if `J_wz` has cyclic bandwidth `≤ b₁`, `J_zw` has cyclic bandwidth `≤ b₂`, and `J_ww` has cyclic
bandwidth `≤ b₁ + b₂`, then `schurComplement J_zw J_wz J_ww` has cyclic bandwidth `≤ b₁ + b₂`.
Note that in the nonlinear staggered weighted-residual Jacobian (`eqn:jacobian`), `J_wz` has the
asymmetric 4-point `z_{xxx}` stencil `{-1, 0, 1, 2}` (symmetric bandwidth `2`) and `J_zw` has
stencil `{-1, 0}` (symmetric bandwidth `1`), so cyclic pentadiagonality (`b = 2`) follows from
asymmetric offset-support cancellation in `hasCyclicBandwidth_staggeredWR_schurComplement`. -/
theorem hasCyclicBandwidth_schurComplement {N : ℕ} [NeZero N]
    {J_zw J_wz J_ww : Matrix (ZMod N) (ZMod N) ℝ} {b₁ b₂ : ℕ}
    (hwz : HasCyclicBandwidth J_wz b₁) (hzw : HasCyclicBandwidth J_zw b₂)
    (hww : HasCyclicBandwidth J_ww (b₁ + b₂)) :
    HasCyclicBandwidth (schurComplement J_zw J_wz J_ww) (b₁ + b₂) := by
  intro i j hij
  rw [schurComplement_apply, Matrix.sub_apply, Matrix.mul_apply, hww i j hij, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have htri := cyclicDist_triangle i k j
  by_cases hk1 : b₁ < cyclicDist i k
  · rw [hwz i k hk1, zero_mul]
  · have hk2 : b₂ < cyclicDist k j := by omega
    rw [hzw k j hk2, mul_zero]

end AppendixASchurComplement

/-! ### 3. Staggered Weighted-Residual Crank–Nicolson Jacobian & 4-Point `z_{xxx}` Stencil -/

section StaggeredWRNonlinearJacobian

/-- Staggered midpoint interpolation matrix `(M z)_i = (z_i + z_{i+1}) / 2` mapping cell-centered
heights `z_i` to half-grid locations `x_{i+1/2}` on `ZMod n`. -/
def staggeredMidpointAvg (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    (if k = 0 then (1 / 2 : ℝ) else 0) + (if k = -1 then (1 / 2 : ℝ) else 0)

theorem staggeredMidpointAvg_def (n : ℕ) :
    staggeredMidpointAvg n = Matrix.circulant fun k : ZMod n ↦
      (if k = 0 then (1 / 2 : ℝ) else 0) + (if k = -1 then (1 / 2 : ℝ) else 0) := by
  rfl

/-- Action of `staggeredMidpointAvg` on `z : ZMod n → ℝ`. -/
theorem staggeredMidpointAvg_mulVec {n : ℕ} [NeZero n] (z : ZMod n → ℝ) (i : ZMod n) :
    (staggeredMidpointAvg n).mulVec z i = (z i + z (i + 1)) / 2 := by
  simp only [staggeredMidpointAvg, Matrix.circulant, Matrix.mulVec, dotProduct, Matrix.of_apply,
    add_mul, Finset.sum_add_distrib]
  have h0 : (∑ j : ZMod n, (if i - j = 0 then (1 / 2 : ℝ) else 0) * z j) = (1 / 2 : ℝ) * z i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      have hne : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
      simp [hne]
  have hm1 : (∑ j : ZMod n, (if i - j = -1 then (1 / 2 : ℝ) else 0) * z j) =
      (1 / 2 : ℝ) * z (i + 1) := by
    rw [Finset.sum_eq_single_of_mem (i + 1) (Finset.mem_univ _)]
    · have : i - (i + 1) = -1 := by ring
      simp [this]
    · intro j _ hj
      have hne : i - j ≠ -1 := by
        intro heq
        apply hj
        linear_combination -heq
      simp [hne]
  rw [h0, hm1]
  ring

/-- Staggered third-derivative operator `D₃⁺ = δ⁺ * D₂` evaluating `z_{xxx}` at half-grid
locations `x_{i+1/2}` via the asymmetric 4-point stencil
`(z_{i+2} - 3 z_{i+1} + 3 z_i - z_{i-1}) / Δx^3`. -/
def staggeredThirdDiff (n : ℕ) [NeZero n] (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  staggeredForwardDiff n Δx * periodicCentralDiff2 n Δx

theorem staggeredThirdDiff_def (n : ℕ) [NeZero n] (Δx : ℝ) :
    staggeredThirdDiff n Δx = staggeredForwardDiff n Δx * periodicCentralDiff2 n Δx := by
  rfl

/-- Explicit 4-point stencil action of `staggeredThirdDiff` on any `ZMod n` with `1 < n`,
summing the 4 offset positions `{i - 1, i, i + 1, i + 2}`. -/
theorem staggeredThirdDiff_mulVec {n : ℕ} [NeZero n] (hn : 1 < n) (Δx : ℝ) (z : ZMod n → ℝ)
    (i : ZMod n) :
    (staggeredThirdDiff n Δx).mulVec z i =
      (z (i + 2) - 3 * z (i + 1) + 3 * z i - z (i - 1)) / Δx ^ 3 := by
  rw [staggeredThirdDiff_def, ← Matrix.mulVec_mulVec, staggeredForwardDiff_mulVec hn]
  have hD2 : ∀ k : ZMod n, (periodicCentralDiff2 n Δx).mulVec z k =
      (z (k + 1) - 2 * z k + z (k - 1)) / Δx ^ 2 := fun k ↦ by
    have hfac := staggeredBackwardDiff_mul_staggeredForwardDiff hn Δx
    rw [← hfac, ← Matrix.mulVec_mulVec, staggeredBackwardDiff_mulVec hn,
      staggeredForwardDiff_mulVec hn, staggeredForwardDiff_mulVec hn]
    have hsub : k - 1 + 1 = k := sub_add_cancel k 1
    rw [hsub]
    ring
  rw [hD2 (i + 1), hD2 i]
  have h1 : i + 1 + 1 = i + 2 := by ring
  have h2 : i + 1 - 1 = i := by ring
  rw [h1, h2]
  ring

/-- A matrix `M : Matrix (ZMod N) (ZMod N) ℝ` has **asymmetric cyclic offset support** inside
`S : Finset (ZMod N)` if `M i j = 0` whenever `j - i ∉ S` (row `i` couples only to columns
`i + s` for `s ∈ S`). -/
def HasOffsetSupport {N : ℕ} (M : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset (ZMod N)) : Prop :=
  ∀ i j : ZMod N, (j - i) ∉ S → M i j = 0

theorem HasOffsetSupport.mono {N : ℕ} {M : Matrix (ZMod N) (ZMod N) ℝ} {S₁ S₂ : Finset (ZMod N)}
    (hsub : S₁ ⊆ S₂) (h : HasOffsetSupport M S₁) : HasOffsetSupport M S₂ :=
  fun i j hj ↦ h i j (fun hmem ↦ hj (hsub hmem))

theorem HasOffsetSupport.add {N : ℕ} {M₁ M₂ : Matrix (ZMod N) (ZMod N) ℝ}
    {S : Finset (ZMod N)} (h₁ : HasOffsetSupport M₁ S) (h₂ : HasOffsetSupport M₂ S) :
    HasOffsetSupport (M₁ + M₂) S := fun i j hj ↦ by
  simp only [Matrix.add_apply, h₁ i j hj, h₂ i j hj, add_zero]

theorem HasOffsetSupport.sub {N : ℕ} {M₁ M₂ : Matrix (ZMod N) (ZMod N) ℝ}
    {S : Finset (ZMod N)} (h₁ : HasOffsetSupport M₁ S) (h₂ : HasOffsetSupport M₂ S) :
    HasOffsetSupport (M₁ - M₂) S := fun i j hj ↦ by
  simp only [Matrix.sub_apply, h₁ i j hj, h₂ i j hj, sub_zero]

theorem HasOffsetSupport.smul {N : ℕ} (c : ℝ) {M : Matrix (ZMod N) (ZMod N) ℝ}
    {S : Finset (ZMod N)} (h : HasOffsetSupport M S) :
    HasOffsetSupport (c • M) S := fun i j hj ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul, h i j hj, mul_zero]

theorem HasOffsetSupport.diagonal_mul {N : ℕ} [NeZero N] (d : ZMod N → ℝ)
    {M : Matrix (ZMod N) (ZMod N) ℝ} {S : Finset (ZMod N)} (h : HasOffsetSupport M S) :
    HasOffsetSupport (Matrix.diagonal d * M) S := fun i j hj ↦ by
  rw [Matrix.diagonal_mul, h i j hj, mul_zero]

theorem HasOffsetSupport.mul {N : ℕ} [NeZero N] {M₁ M₂ : Matrix (ZMod N) (ZMod N) ℝ}
    {S₁ S₂ : Finset (ZMod N)} (h₁ : HasOffsetSupport M₁ S₁) (h₂ : HasOffsetSupport M₂ S₂) :
    HasOffsetSupport (M₁ * M₂) (Finset.image₂ (· + ·) S₁ S₂) := fun i j hj ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk1 : k - i ∈ S₁
  · have hk2 : j - k ∉ S₂ := by
      intro hmem
      apply hj
      refine Finset.mem_image₂.mpr ⟨k - i, hk1, j - k, hmem, ?_⟩
      ring
    rw [h₂ k j hk2, mul_zero]
  · rw [h₁ i k hk1, zero_mul]

/-- **Schur complement offset-support cancellation (`sec:computational_cost`).** If `J_wz` has
offset support `S₁`, `J_zw` has offset support `S₂`, and `J_ww` has offset support
`S₁ + S₂ := Finset.image₂ (· + ·) S₁ S₂`, then `schurComplement J_zw J_wz J_ww` has offset
support `S₁ + S₂`. -/
theorem hasOffsetSupport_schurComplement {N : ℕ} [NeZero N]
    {J_zw J_wz J_ww : Matrix (ZMod N) (ZMod N) ℝ} {S₁ S₂ : Finset (ZMod N)}
    (hwz : HasOffsetSupport J_wz S₁) (hzw : HasOffsetSupport J_zw S₂)
    (hww : HasOffsetSupport J_ww (Finset.image₂ (· + ·) S₁ S₂)) :
    HasOffsetSupport (schurComplement J_zw J_wz J_ww) (Finset.image₂ (· + ·) S₁ S₂) := by
  rw [schurComplement_def]
  exact hww.sub (hwz.mul hzw)

/-- Every matrix supported on offsets `{-2, -1, 0, 1, 2}` has cyclic pentadiagonal bandwidth
`≤ 2` (`HasCyclicBandwidth M 2`). -/
theorem HasOffsetSupport.hasCyclicBandwidth_two {N : ℕ}
    {M : Matrix (ZMod N) (ZMod N) ℝ}
    (h : HasOffsetSupport M ({-2, -1, 0, 1, 2} : Finset (ZMod N))) :
    HasCyclicBandwidth M 2 := by
  intro i j hij
  apply h i j
  intro hmem
  have hle2 : ∀ s : ZMod N, s ∈ ({-2, -1, 0, 1, 2} : Finset (ZMod N)) →
      min (ZMod.val (-s)) (ZMod.val s) ≤ 2 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · refine (min_le_left _ _).trans ?_
      rw [neg_neg]
      exact (ZMod.val_natCast (n := N) 2 ▸ Nat.mod_le 2 N)
    · refine (min_le_left _ _).trans ?_
      rw [neg_neg, ← Nat.cast_one, ZMod.val_natCast]
      exact (Nat.mod_le 1 N).trans (by norm_num)
    · simp
    · refine (min_le_right _ _).trans ?_
      rw [← Nat.cast_one, ZMod.val_natCast]
      exact (Nat.mod_le 1 N).trans (by norm_num)
    · exact (min_le_right _ _).trans (ZMod.val_natCast (n := N) 2 ▸ Nat.mod_le 2 N)
  have hd : cyclicDist i j = min (ZMod.val (-(j - i))) (ZMod.val (j - i)) := by
    have hneg : -(j - i) = i - j := by ring
    rw [cyclicDist, hneg]
  have hbd := hle2 (j - i) hmem
  omega

theorem hasOffsetSupport_one {N : ℕ} [DecidableEq (ZMod N)] :
    HasOffsetSupport (1 : Matrix (ZMod N) (ZMod N) ℝ) ({0} : Finset (ZMod N)) := fun i j hj ↦ by
  have hne : i ≠ j := fun heq ↦ hj (by simp [heq])
  simp [hne]

theorem hasOffsetSupport_diagonal {N : ℕ} [DecidableEq (ZMod N)] (d : ZMod N → ℝ) :
    HasOffsetSupport (Matrix.diagonal d) ({0} : Finset (ZMod N)) := fun i j hj ↦ by
  have hne : i ≠ j := fun heq ↦ hj (by simp [heq])
  simp [hne]

theorem hasOffsetSupport_staggeredBackwardDiff (N : ℕ) (Δx : ℝ) :
    HasOffsetSupport (staggeredBackwardDiff N Δx) ({-1, 0} : Finset (ZMod N)) := fun i j hj ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have h0 : i - j ≠ 0 := fun heq ↦ hj.2 (by linear_combination -heq)
  have h1 : i - j ≠ 1 := fun heq ↦ hj.1 (by linear_combination -heq)
  simp [staggeredBackwardDiff, Matrix.circulant, h0, h1]

theorem hasOffsetSupport_staggeredForwardDiff (N : ℕ) (Δx : ℝ) :
    HasOffsetSupport (staggeredForwardDiff N Δx) ({0, 1} : Finset (ZMod N)) := fun i j hj ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have h0 : i - j ≠ 0 := fun heq ↦ hj.1 (by linear_combination -heq)
  have hm1 : i - j ≠ -1 := fun heq ↦ hj.2 (by linear_combination -heq)
  simp [staggeredForwardDiff, Matrix.circulant, h0, hm1]

theorem hasOffsetSupport_staggeredMidpointAvg (N : ℕ) :
    HasOffsetSupport (staggeredMidpointAvg N) ({0, 1} : Finset (ZMod N)) := fun i j hj ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have h0 : i - j ≠ 0 := fun heq ↦ hj.1 (by linear_combination -heq)
  have hm1 : i - j ≠ -1 := fun heq ↦ hj.2 (by linear_combination -heq)
  simp [staggeredMidpointAvg, Matrix.circulant, h0, hm1]

theorem hasOffsetSupport_periodicCentralDiff1 (N : ℕ) (Δx : ℝ) :
    HasOffsetSupport (periodicCentralDiff1 N Δx) ({-1, 1} : Finset (ZMod N)) := fun i j hj ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have h1 : i - j ≠ 1 := fun heq ↦ hj.1 (by linear_combination -heq)
  have hm1 : i - j ≠ -1 := fun heq ↦ hj.2 (by linear_combination -heq)
  simp [periodicCentralDiff1, Matrix.circulant, h1, hm1]

theorem hasOffsetSupport_periodicCentralDiff2 (N : ℕ) (Δx : ℝ) :
    HasOffsetSupport (periodicCentralDiff2 N Δx) ({-1, 0, 1} : Finset (ZMod N)) :=
  fun i j hj ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have h0 : i - j ≠ 0 := fun heq ↦ hj.2.1 (by linear_combination -heq)
  have h1 : i - j ≠ 1 := fun heq ↦ hj.1 (by linear_combination -heq)
  have hm1 : i - j ≠ -1 := fun heq ↦ hj.2.2 (by linear_combination -heq)
  simp [periodicCentralDiff2, Matrix.circulant, h0, h1, hm1]

/-- **Asymmetric 4-point stencil of `staggeredThirdDiff`:** `z_{xxx}` at `x_{i+1/2}` couples
to `z_{i-1}, z_i, z_{i+1}, z_{i+2}` (offsets `{-1, 0, 1, 2}`). -/
theorem hasOffsetSupport_staggeredThirdDiff (N : ℕ) [NeZero N] (Δx : ℝ) :
    HasOffsetSupport (staggeredThirdDiff N Δx) ({-1, 0, 1, 2} : Finset (ZMod N)) := by
  have him : Finset.image₂ (· + ·) ({0, 1} : Finset (ZMod N)) ({-1, 0, 1} : Finset (ZMod N)) ⊆
      ({-1, 0, 1, 2} : Finset (ZMod N)) := by
    intro s hs
    rcases Finset.mem_image₂.mp hs with ⟨a, ha, b, hb, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · right; right; right; ring
  exact ((hasOffsetSupport_staggeredForwardDiff N Δx).mul
    (hasOffsetSupport_periodicCentralDiff2 N Δx)).mono him

/-- Discretized nonlinear weighted-residual flux right-hand side (`eqn:wr_est_2`, line 340)
evaluated at half-grid point `x_{i+1/2}` using staggered midpoint height `zMid`, staggered
derivatives `zx`, `zxxx`, and central flux derivative `wx`. -/
def staggeredWRFluxRHS (P : ThinFilmParams) (N : ℕ) [NeZero N] (Δx : ℝ)
    (fHalf g₂ z w : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  let zMid := (staggeredMidpointAvg N).mulVec z i;
  let zx := (staggeredForwardDiff N Δx).mulVec z i;
  let zxxx := (staggeredThirdDiff N Δx).mulVec z i;
  let wx := (periodicCentralDiff1 N Δx).mulVec w i;
  -(5 * w i / (2 * P.Re * zMid ^ 2)) +
    (5 * zMid / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * zx + zxxx / P.Ca) +
    9 * w i ^ 2 * zx / (7 * zMid ^ 2) - 17 * w i * wx / (7 * zMid) +
    fHalf i * w i / (2 * zMid) + g₂ i

/-- Upper-right `N × N` Crank–Nicolson Newton Jacobian block `J_zw = (Δt / 2) • δ⁻` from the
height equation `eqn:wr_est_1`. -/
def staggeredWRJzw (N : ℕ) (Δx Δt : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (Δt / 2) • staggeredBackwardDiff N Δx

/-- Lower-left `N × N` Crank–Nicolson Newton Jacobian block `J_wz` obtained by linearizing
`-(Δt / 2) * staggeredWRFluxRHS` with respect to `z`. -/
def staggeredWRJwz (P : ThinFilmParams) (N : ℕ) [NeZero N] (Δx Δt : ℝ)
    (fHalf z w : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  let zMid : ZMod N → ℝ := (staggeredMidpointAvg N).mulVec z;
  let zx : ZMod N → ℝ := (staggeredForwardDiff N Δx).mulVec z;
  let zxxx : ZMod N → ℝ := (staggeredThirdDiff N Δx).mulVec z;
  let wx : ZMod N → ℝ := (periodicCentralDiff1 N Δx).mulVec w;
  let α : ZMod N → ℝ := fun i ↦ -(Δt / 2) * (
    5 * w i / (P.Re * zMid i ^ 3) +
      (5 / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * zx i + zxxx i / P.Ca) -
      18 * w i ^ 2 * zx i / (7 * zMid i ^ 3) +
      17 * w i * wx i / (7 * zMid i ^ 2) -
      fHalf i * w i / (2 * zMid i ^ 2));
  let β : ZMod N → ℝ := fun i ↦ -(Δt / 2) * (
    -(5 * zMid i * Real.cot P.θ / (3 * P.Re)) + 9 * w i ^ 2 / (7 * zMid i ^ 2));
  let γ : ZMod N → ℝ := fun i ↦ -(Δt / 2) * (5 * zMid i / (6 * P.Re * P.Ca));
  Matrix.diagonal α * staggeredMidpointAvg N +
    Matrix.diagonal β * staggeredForwardDiff N Δx +
    Matrix.diagonal γ * staggeredThirdDiff N Δx

/-- Lower-right `N × N` Crank–Nicolson Newton Jacobian block `J_ww` obtained by linearizing
`w - wOld - (Δt / 2) * staggeredWRFluxRHS` with respect to `w`. -/
def staggeredWRJww (P : ThinFilmParams) (N : ℕ) [NeZero N] (Δx Δt : ℝ)
    (fHalf z w : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  let zMid : ZMod N → ℝ := (staggeredMidpointAvg N).mulVec z;
  let zx : ZMod N → ℝ := (staggeredForwardDiff N Δx).mulVec z;
  let wx : ZMod N → ℝ := (periodicCentralDiff1 N Δx).mulVec w;
  let μ : ZMod N → ℝ := fun i ↦ -(Δt / 2) * (
    -(5 / (2 * P.Re * zMid i ^ 2)) +
      18 * w i * zx i / (7 * zMid i ^ 2) -
      17 * wx i / (7 * zMid i) +
      fHalf i / (2 * zMid i));
  let ν : ZMod N → ℝ := fun i ↦ -(Δt / 2) * (-(17 * w i / (7 * zMid i)));
  1 + Matrix.diagonal μ + Matrix.diagonal ν * periodicCentralDiff1 N Δx

/-- **Exact Fréchet/Gateaux Jacobian verification for the nonlinear Crank–Nicolson staggered
weighted-residual step (`eqn:jacobian`, Appendix A).** At any state `(z, w)` with nonzero
half-grid heights `(staggeredMidpointAvg N *ᵥ z) i ≠ 0`, differentiating the Crank–Nicolson
height and flux residuals along any perturbation `(dz, dw)` recovers the `2N × 2N` block matrix
`Matrix.fromBlocks 1 (staggeredWRJzw N Δx Δt) (staggeredWRJwz ...) (staggeredWRJww ...)`. -/
theorem hasDerivAt_staggeredWR_crankNicolson (P : ThinFilmParams) (N : ℕ) [NeZero N]
    (Δx Δt : ℝ) (fCell fHalf g₁ g₂ zOld wOld z w dz dw : ZMod N → ℝ)
    (hzMid : ∀ i : ZMod N, (staggeredMidpointAvg N).mulVec z i ≠ 0) (i : ZMod N) :
    HasDerivAt
      (fun ε : ℝ ↦
        (z i + ε * dz i) - zOld i -
          (Δt / 2) * (fCell i - (staggeredBackwardDiff N Δx).mulVec (w + ε • dw) i + g₁ i))
      (((1 : Matrix (ZMod N) (ZMod N) ℝ) *ᵥ dz + (staggeredWRJzw N Δx Δt) *ᵥ dw) i) 0 ∧
    HasDerivAt
      (fun ε : ℝ ↦
        (w i + ε * dw i) - wOld i -
          (Δt / 2) * staggeredWRFluxRHS P N Δx fHalf g₂ (z + ε • dz) (w + ε • dw) i)
      (((staggeredWRJwz P N Δx Δt fHalf z w) *ᵥ dz +
        (staggeredWRJww P N Δx Δt fHalf z w) *ᵥ dw) i) 0 := by
  refine ⟨?_, ?_⟩
  · have hbw : ∀ ε : ℝ, (staggeredBackwardDiff N Δx).mulVec (w + ε • dw) i =
        (staggeredBackwardDiff N Δx).mulVec w i +
          ε * (staggeredBackwardDiff N Δx).mulVec dw i := fun ε ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hbw]
    have hdz : HasDerivAt (fun ε : ℝ ↦ z i + ε * dz i - zOld i) (dz i) 0 := by
      exact (((hasDerivAt_const 0 (z i)).add ((hasDerivAt_id 0).mul_const (dz i))).sub_const
        (zOld i)).congr_deriv (by simp)
    have hdw : HasDerivAt
        (fun ε : ℝ ↦ (Δt / 2) *
          (fCell i - ((staggeredBackwardDiff N Δx).mulVec w i +
            ε * (staggeredBackwardDiff N Δx).mulVec dw i) + g₁ i))
        (-((Δt / 2) * (staggeredBackwardDiff N Δx).mulVec dw i)) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ ↦
          fCell i - ((staggeredBackwardDiff N Δx).mulVec w i +
            ε * (staggeredBackwardDiff N Δx).mulVec dw i) + g₁ i)
          (-((staggeredBackwardDiff N Δx).mulVec dw i)) 0 := by
        have hm := (hasDerivAt_const 0 ((staggeredBackwardDiff N Δx).mulVec w i)).add
          ((hasDerivAt_id 0).mul_const ((staggeredBackwardDiff N Δx).mulVec dw i))
        exact (((hasDerivAt_const 0 (fCell i)).sub hm).add_const (g₁ i)).congr_deriv (by simp)
      exact (hlin.const_mul (Δt / 2)).congr_deriv (by ring)
    refine (hdz.sub hdw).congr_deriv ?_
    rw [Pi.add_apply, Matrix.one_mulVec, staggeredWRJzw, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
    ring
  · have hlin_add : ∀ (M : Matrix (ZMod N) (ZMod N) ℝ) (u du : ZMod N → ℝ) (ε : ℝ),
        M.mulVec (u + ε • du) i = M.mulVec u i + ε * M.mulVec du i := fun M u du ε ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    let zM := (staggeredMidpointAvg N).mulVec z i
    let dzM := (staggeredMidpointAvg N).mulVec dz i
    let zx := (staggeredForwardDiff N Δx).mulVec z i
    let dzx := (staggeredForwardDiff N Δx).mulVec dz i
    let z3 := (staggeredThirdDiff N Δx).mulVec z i
    let dz3 := (staggeredThirdDiff N Δx).mulVec dz i
    let wx := (periodicCentralDiff1 N Δx).mulVec w i
    let dwx := (periodicCentralDiff1 N Δx).mulVec dw i
    have hzm0 : zM ≠ 0 := hzMid i
    have hre0 : P.Re ≠ 0 := P.re_pos.ne'
    have h_zM : HasDerivAt (fun ε : ℝ ↦ zM + ε * dzM) dzM 0 :=
      ((hasDerivAt_const 0 zM).add ((hasDerivAt_id 0).mul_const dzM)).congr_deriv (by simp)
    have h_zx : HasDerivAt (fun ε : ℝ ↦ zx + ε * dzx) dzx 0 :=
      ((hasDerivAt_const 0 zx).add ((hasDerivAt_id 0).mul_const dzx)).congr_deriv (by simp)
    have h_z3 : HasDerivAt (fun ε : ℝ ↦ z3 + ε * dz3) dz3 0 :=
      ((hasDerivAt_const 0 z3).add ((hasDerivAt_id 0).mul_const dz3)).congr_deriv (by simp)
    have h_w : HasDerivAt (fun ε : ℝ ↦ w i + ε * dw i) (dw i) 0 :=
      ((hasDerivAt_const 0 (w i)).add ((hasDerivAt_id 0).mul_const (dw i))).congr_deriv (by simp)
    have h_wx : HasDerivAt (fun ε : ℝ ↦ wx + ε * dwx) dwx 0 :=
      ((hasDerivAt_const 0 wx).add ((hasDerivAt_id 0).mul_const dwx)).congr_deriv (by simp)
    have ht1 : HasDerivAt
        (fun ε : ℝ ↦ -(5 * (w i + ε * dw i) / (2 * P.Re * (zM + ε * dzM) ^ 2)))
        (-(5 * dw i / (2 * P.Re * zM ^ 2)) + 5 * w i * dzM / (P.Re * zM ^ 3)) 0 := by
      have hd : HasDerivAt (fun ε : ℝ ↦ 2 * P.Re * (zM + ε * dzM) ^ 2)
          (2 * P.Re * (2 * zM * dzM)) 0 :=
        ((h_zM.pow 2).const_mul (2 * P.Re)).congr_deriv (by simp)
      have hd0 : 2 * P.Re * (zM + (0 : ℝ) * dzM) ^ 2 ≠ 0 := by simp [hre0, hzm0]
      have hdiv := ((h_w.const_mul (5 : ℝ)).div hd hd0).neg
      refine hdiv.congr_deriv ?_
      simp only [zero_mul, add_zero]
      field_simp [hzm0, hre0]
      ring
    have ht2 : HasDerivAt
        (fun ε : ℝ ↦ (5 * (zM + ε * dzM) / (6 * P.Re)) *
          (2 - 2 * Real.cot P.θ * (zx + ε * dzx) + (z3 + ε * dz3) / P.Ca))
        ((5 * dzM / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * zx + z3 / P.Ca) +
          (5 * zM / (6 * P.Re)) * (-(2 * Real.cot P.θ * dzx) + dz3 / P.Ca)) 0 := by
      have hL := (h_zM.const_mul (5 : ℝ)).div_const (6 * P.Re)
      have hR := ((hasDerivAt_const 0 (2 : ℝ)).sub (h_zx.const_mul (2 * Real.cot P.θ))).add
        (h_z3.div_const P.Ca)
      refine (hL.mul hR).congr_deriv ?_
      simp only [Pi.add_apply, Pi.sub_apply, zero_mul, add_zero]
      ring
    have ht3 : HasDerivAt
        (fun ε : ℝ ↦ 9 * (w i + ε * dw i) ^ 2 * (zx + ε * dzx) / (7 * (zM + ε * dzM) ^ 2))
        (18 * w i * zx * dw i / (7 * zM ^ 2) + 9 * w i ^ 2 * dzx / (7 * zM ^ 2) -
          18 * w i ^ 2 * zx * dzM / (7 * zM ^ 3)) 0 := by
      have hnum := (((h_w.pow 2).const_mul (9 : ℝ)).mul h_zx)
      have hden := (h_zM.pow 2).const_mul (7 : ℝ)
      have hd0 : 7 * ((fun ε : ℝ ↦ zM + ε * dzM) ^ 2) 0 ≠ 0 := by simp [hzm0]
      have hdiv := hnum.div hden hd0
      refine hdiv.congr_deriv ?_
      dsimp only [Pi.mul_def, Pi.pow_def]
      simp only [zero_mul, add_zero]
      field_simp [hzm0]
      ring
    have ht4 : HasDerivAt
        (fun ε : ℝ ↦ -(17 * (w i + ε * dw i) * (wx + ε * dwx) / (7 * (zM + ε * dzM))))
        (-(17 * wx * dw i / (7 * zM)) - 17 * w i * dwx / (7 * zM) +
          17 * w i * wx * dzM / (7 * zM ^ 2)) 0 := by
      have hnum := (h_w.const_mul (17 : ℝ)).mul h_wx
      have hden := h_zM.const_mul (7 : ℝ)
      have hd0 : 7 * (zM + (0 : ℝ) * dzM) ≠ 0 := by simp [hzm0]
      have hdiv := (hnum.div hden hd0).neg
      refine hdiv.congr_deriv ?_
      dsimp only [Pi.mul_def]
      simp only [zero_mul, add_zero]
      field_simp [hzm0]
      ring
    have ht5 : HasDerivAt
        (fun ε : ℝ ↦ fHalf i * (w i + ε * dw i) / (2 * (zM + ε * dzM)))
        (fHalf i * dw i / (2 * zM) - fHalf i * w i * dzM / (2 * zM ^ 2)) 0 := by
      have hnum := h_w.const_mul (fHalf i)
      have hden := h_zM.const_mul (2 : ℝ)
      have hd0 : 2 * (zM + (0 : ℝ) * dzM) ≠ 0 := by simp [hzm0]
      have hdiv := hnum.div hden hd0
      refine hdiv.congr_deriv ?_
      simp only [zero_mul, add_zero]
      field_simp [hzm0]
    have hrhs_eq : ∀ ε : ℝ,
        staggeredWRFluxRHS P N Δx fHalf g₂ (z + ε • dz) (w + ε • dw) i =
          -(5 * (w i + ε * dw i) / (2 * P.Re * (zM + ε * dzM) ^ 2)) +
            (5 * (zM + ε * dzM) / (6 * P.Re)) *
              (2 - 2 * Real.cot P.θ * (zx + ε * dzx) + (z3 + ε * dz3) / P.Ca) +
            9 * (w i + ε * dw i) ^ 2 * (zx + ε * dzx) / (7 * (zM + ε * dzM) ^ 2) +
            -(17 * (w i + ε * dw i) * (wx + ε * dwx) / (7 * (zM + ε * dzM))) +
            fHalf i * (w i + ε * dw i) / (2 * (zM + ε * dzM)) + g₂ i := fun ε ↦ by
      simp only [staggeredWRFluxRHS, hlin_add, zM, dzM, zx, dzx, z3, dz3, wx, dwx,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hrhs := ((((ht1.add ht2).add ht3).add ht4).add ht5).add_const (g₂ i)
    have hstep := (h_w.sub_const (wOld i)).sub (hrhs.const_mul (Δt / 2))
    refine (hstep.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
    · rw [hrhs_eq]
      simp only [Pi.sub_apply, Pi.add_apply]
    · simp only [staggeredWRJwz, staggeredWRJww, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
      simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, zM, dzM, zx, dzx, z3, dz3,
        wx, dwx]
      ring

/-- `staggeredWRJzw` has 2-point lower-bidiagonal cyclic offset support `{-1, 0}`. -/
theorem hasOffsetSupport_staggeredWRJzw (N : ℕ) (Δx Δt : ℝ) :
    HasOffsetSupport (staggeredWRJzw N Δx Δt) ({-1, 0} : Finset (ZMod N)) :=
  (hasOffsetSupport_staggeredBackwardDiff N Δx).smul (Δt / 2)

/-- `staggeredWRJwz` has the **asymmetric 4-point `z_{xxx}` cyclic offset support**
`{-1, 0, 1, 2}` at every state `(z, w)`. -/
theorem hasOffsetSupport_staggeredWRJwz (P : ThinFilmParams) (N : ℕ) [NeZero N] (Δx Δt : ℝ)
    (fHalf z w : ZMod N → ℝ) :
    HasOffsetSupport (staggeredWRJwz P N Δx Δt fHalf z w) ({-1, 0, 1, 2} : Finset (ZMod N)) := by
  have hsub01 : ({0, 1} : Finset (ZMod N)) ⊆ {-1, 0, 1, 2} := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    tauto
  refine HasOffsetSupport.add (HasOffsetSupport.add ?_ ?_) ?_
  · exact ((hasOffsetSupport_staggeredMidpointAvg N).diagonal_mul _).mono hsub01
  · exact ((hasOffsetSupport_staggeredForwardDiff N Δx).diagonal_mul _).mono hsub01
  · exact (hasOffsetSupport_staggeredThirdDiff N Δx).diagonal_mul
      (fun i ↦ -(Δt / 2) * (5 * (staggeredMidpointAvg N *ᵥ z) i / (6 * P.Re * P.Ca)))

/-- `staggeredWRJww` has symmetric tridiagonal cyclic offset support `{-1, 0, 1}` at every
state `(z, w)`. -/
theorem hasOffsetSupport_staggeredWRJww (P : ThinFilmParams) (N : ℕ) [NeZero N] (Δx Δt : ℝ)
    (fHalf z w : ZMod N → ℝ) :
    HasOffsetSupport (staggeredWRJww P N Δx Δt fHalf z w) ({-1, 0, 1} : Finset (ZMod N)) := by
  have h0 : ({0} : Finset (ZMod N)) ⊆ {-1, 0, 1} := by intro s hs; simp_all
  have h11 : ({-1, 1} : Finset (ZMod N)) ⊆ {-1, 0, 1} := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    tauto
  refine ((hasOffsetSupport_one.mono h0).add ((hasOffsetSupport_diagonal
    (fun i ↦ -(Δt / 2) * (-(5 / (2 * P.Re * (staggeredMidpointAvg N *ᵥ z) i ^ 2)) +
      18 * w i * (staggeredForwardDiff N Δx *ᵥ z) i /
        (7 * (staggeredMidpointAvg N *ᵥ z) i ^ 2) -
      17 * (periodicCentralDiff1 N Δx *ᵥ w) i / (7 * (staggeredMidpointAvg N *ᵥ z) i) +
      fHalf i / (2 * (staggeredMidpointAvg N *ᵥ z) i)))).mono h0)).add
    (((hasOffsetSupport_periodicCentralDiff1 N Δx).diagonal_mul _).mono h11)

/-- **Instantiated Appendix A cyclic pentadiagonal Schur complement (`eqn:jacobian`, line 458):**
for the actual nonlinear staggered weighted-residual Crank–Nicolson Jacobian at ANY `(z, w)` with
the asymmetric 4-point `z_{xxx}` stencil `J_wz` (`{-1, 0, 1, 2}`) and 2-point `δ⁻` stencil
`J_zw` (`{-1, 0}`), the Schur complement `S = J_ww - J_wz * J_zw` is supported on
`{-2, -1, 0, 1, 2}` and is therefore **cyclic pentadiagonal** (`HasCyclicBandwidth S 2`). -/
theorem hasCyclicBandwidth_staggeredWR_schurComplement (P : ThinFilmParams) (N : ℕ) [NeZero N]
    (Δx Δt : ℝ) (fHalf z w : ZMod N → ℝ) :
    let J_zw := staggeredWRJzw N Δx Δt
    let J_wz := staggeredWRJwz P N Δx Δt fHalf z w
    let J_ww := staggeredWRJww P N Δx Δt fHalf z w
    HasOffsetSupport (schurComplement J_zw J_wz J_ww) ({-2, -1, 0, 1, 2} : Finset (ZMod N)) ∧
      HasCyclicBandwidth (schurComplement J_zw J_wz J_ww) 2 := by
  intro J_zw J_wz J_ww
  have him_eq : Finset.image₂ (· + ·) ({-1, 0, 1, 2} : Finset (ZMod N))
      ({-1, 0} : Finset (ZMod N)) = ({-2, -1, 0, 1, 2} : Finset (ZMod N)) := by
    ext s
    simp only [Finset.mem_image₂, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl
      · left; ring
      · right; left; ring
      · right; left; ring
      · right; right; left; ring
      · right; right; left; ring
      · right; right; right; left; ring
      · right; right; right; left; ring
      · right; right; right; right; ring
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨-1, Or.inl rfl, -1, Or.inl rfl, by ring⟩
      · exact ⟨-1, Or.inl rfl, 0, Or.inr rfl, by ring⟩
      · exact ⟨0, Or.inr (Or.inl rfl), 0, Or.inr rfl, by ring⟩
      · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), 0, Or.inr rfl, by ring⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inr rfl)), 0, Or.inr rfl, by ring⟩
  have hww_sub : ({-1, 0, 1} : Finset (ZMod N)) ⊆ ({-2, -1, 0, 1, 2} : Finset (ZMod N)) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    tauto
  have hsup : HasOffsetSupport (schurComplement J_zw J_wz J_ww)
      ({-2, -1, 0, 1, 2} : Finset (ZMod N)) := by
    rw [← him_eq]
    exact hasOffsetSupport_schurComplement
      (hasOffsetSupport_staggeredWRJwz P N Δx Δt fHalf z w)
      (hasOffsetSupport_staggeredWRJzw N Δx Δt)
      ((hasOffsetSupport_staggeredWRJww P N Δx Δt fHalf z w).mono (him_eq ▸ hww_sub))
  exact ⟨hsup, hsup.hasCyclicBandwidth_two⟩

/-- **Instantiated Appendix A circulant + cyclic pentadiagonal Schur complement at uniform states
(`eqn:jacobian`, line 458):** whenever `(z, w, fHalf)` is spatially uniform (in particular at the
Nusselt steady state `z ≡ 1, w ≡ 2/3, fHalf ≡ 0`), `J_zw`, `J_wz`, `J_ww`, and the Schur
complement `S = schurComplement J_zw J_wz J_ww` are **cyclic, circulant, and pentadiagonal**. -/
theorem isCirculantZMod_staggeredWR_schurComplement_uniform (P : ThinFilmParams) (N : ℕ)
    [NeZero N] (Δx Δt z₀ w₀ f₀ : ℝ) :
    let z : ZMod N → ℝ := fun _ ↦ z₀
    let w : ZMod N → ℝ := fun _ ↦ w₀
    let fHalf : ZMod N → ℝ := fun _ ↦ f₀
    let J_zw := staggeredWRJzw N Δx Δt
    let J_wz := staggeredWRJwz P N Δx Δt fHalf z w
    let J_ww := staggeredWRJww P N Δx Δt fHalf z w
    IsCirculantZMod (schurComplement J_zw J_wz J_ww) ∧
      HasCyclicBandwidth (schurComplement J_zw J_wz J_ww) 2 := by
  intro z w fHalf J_zw J_wz J_ww
  refine ⟨?_, (hasCyclicBandwidth_staggeredWR_schurComplement P N Δx Δt fHalf z w).2⟩
  have hconst_circ : ∀ (c : ℝ) (v : ZMod N → ℝ),
      Matrix.diagonal (fun _ ↦ c) * Matrix.circulant v = Matrix.circulant (fun k ↦ c * v k) := by
    intro c v
    ext i j
    simp [Matrix.diagonal_mul, Matrix.circulant]
  have h_mul_circ : ∀ (v₁ v₂ : ZMod N → ℝ),
      IsCirculantZMod (Matrix.circulant v₁ * Matrix.circulant v₂) := fun v₁ v₂ ↦
    ⟨Matrix.circulant v₁ *ᵥ v₂, by rw [Matrix.circulant_mul]⟩
  have h_add_circ : ∀ {A B : Matrix (ZMod N) (ZMod N) ℝ},
      IsCirculantZMod A → IsCirculantZMod B → IsCirculantZMod (A + B) := by
    rintro A B ⟨vA, rfl⟩ ⟨vB, rfl⟩
    exact ⟨vA + vB, (Matrix.circulant_add vA vB).symm⟩
  have h_smul_circ : ∀ (c : ℝ) {A : Matrix (ZMod N) (ZMod N) ℝ},
      IsCirculantZMod A → IsCirculantZMod (c • A) := by
    rintro c A ⟨vA, rfl⟩
    exact ⟨c • vA, (Matrix.circulant_smul c vA).symm⟩
  have h_diag_const_circ : ∀ c : ℝ, IsCirculantZMod (Matrix.diagonal (fun _ : ZMod N ↦ c)) := by
    intro c
    refine ⟨fun k ↦ if k = 0 then c else 0, ?_⟩
    ext i j
    simp [Matrix.diagonal_apply, Matrix.circulant, sub_eq_zero]
  have hcirc_mulVec_const : ∀ {M : Matrix (ZMod N) (ZMod N) ℝ} (c : ℝ),
      IsCirculantZMod M → ∃ c' : ℝ, M *ᵥ (fun _ ↦ c) = fun _ ↦ c' := by
    rintro M c ⟨v, rfl⟩
    refine ⟨(∑ k : ZMod N, v k) * c, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply, ← Finset.sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ rfl
  have hdiag_mul_circ : ∀ (c : ℝ) {M : Matrix (ZMod N) (ZMod N) ℝ},
      IsCirculantZMod M → IsCirculantZMod (Matrix.diagonal (fun _ ↦ c) * M) := by
    rintro c M ⟨v, rfl⟩
    exact ⟨fun k ↦ c * v k, hconst_circ c v⟩
  have hJzw_circ : IsCirculantZMod J_zw :=
    h_smul_circ (Δt / 2) ⟨_, rfl⟩
  have hD3_circ : IsCirculantZMod (staggeredThirdDiff N Δx) := by
    rw [staggeredThirdDiff_def]
    exact h_mul_circ _ _
  obtain ⟨czM, hczM⟩ := hcirc_mulVec_const (M := staggeredMidpointAvg N) z₀ ⟨_, rfl⟩
  obtain ⟨czx, hczx⟩ := hcirc_mulVec_const (M := staggeredForwardDiff N Δx) z₀ ⟨_, rfl⟩
  obtain ⟨cz3, hcz3⟩ := hcirc_mulVec_const (M := staggeredThirdDiff N Δx) z₀ hD3_circ
  obtain ⟨cwx, hcwx⟩ := hcirc_mulVec_const (M := periodicCentralDiff1 N Δx) w₀ ⟨_, rfl⟩
  have hJwz_circ : IsCirculantZMod J_wz := by
    dsimp only [J_wz, staggeredWRJwz]
    change IsCirculantZMod
      (Matrix.diagonal (fun i ↦ -(Δt / 2) * (5 * w₀ / (P.Re * (staggeredMidpointAvg N *ᵥ z) i ^ 3) +
          (5 / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * (staggeredForwardDiff N Δx *ᵥ z) i +
            (staggeredThirdDiff N Δx *ᵥ z) i / P.Ca) -
          18 * w₀ ^ 2 * (staggeredForwardDiff N Δx *ᵥ z) i /
            (7 * (staggeredMidpointAvg N *ᵥ z) i ^ 3) +
          17 * w₀ * (periodicCentralDiff1 N Δx *ᵥ w) i /
            (7 * (staggeredMidpointAvg N *ᵥ z) i ^ 2) -
          f₀ * w₀ / (2 * (staggeredMidpointAvg N *ᵥ z) i ^ 2))) * staggeredMidpointAvg N +
        Matrix.diagonal (fun i ↦ -(Δt / 2) * (-(5 * (staggeredMidpointAvg N *ᵥ z) i *
          Real.cot P.θ / (3 * P.Re)) + 9 * w₀ ^ 2 / (7 * (staggeredMidpointAvg N *ᵥ z) i ^ 2))) *
          staggeredForwardDiff N Δx +
        Matrix.diagonal (fun i ↦ -(Δt / 2) * (5 * (staggeredMidpointAvg N *ᵥ z) i /
          (6 * P.Re * P.Ca))) * staggeredThirdDiff N Δx)
    dsimp only [z, w]
    rw [hczM, hczx, hcz3, hcwx]
    exact h_add_circ (h_add_circ (hdiag_mul_circ _ ⟨_, rfl⟩) (hdiag_mul_circ _ ⟨_, rfl⟩))
      (hdiag_mul_circ _ hD3_circ)
  have hJww_circ : IsCirculantZMod J_ww := by
    dsimp only [J_ww, staggeredWRJww]
    change IsCirculantZMod
      (1 + Matrix.diagonal (fun i ↦ -(Δt / 2) * (-(5 / (2 * P.Re *
          (staggeredMidpointAvg N *ᵥ z) i ^ 2)) + 18 * w₀ * (staggeredForwardDiff N Δx *ᵥ z) i /
            (7 * (staggeredMidpointAvg N *ᵥ z) i ^ 2) -
          17 * (periodicCentralDiff1 N Δx *ᵥ w) i / (7 * (staggeredMidpointAvg N *ᵥ z) i) +
          f₀ / (2 * (staggeredMidpointAvg N *ᵥ z) i))) +
        Matrix.diagonal (fun i ↦ -(Δt / 2) * (-(17 * w₀ /
          (7 * (staggeredMidpointAvg N *ᵥ z) i)))) * periodicCentralDiff1 N Δx)
    dsimp only [z, w]
    rw [hczM, hczx, hcwx]
    have h1_circ : IsCirculantZMod (1 : Matrix (ZMod N) (ZMod N) ℝ) :=
      Matrix.diagonal_one (α := ℝ) (n := ZMod N) ▸ h_diag_const_circ 1
    exact h_add_circ (h_add_circ h1_circ (h_diag_const_circ _)) (hdiag_mul_circ _ ⟨_, rfl⟩)
  exact isCirculantZMod_schurComplement hJzw_circ hJwz_circ hJww_circ

end StaggeredWRNonlinearJacobian

end Papers.arxiv_2506_16987
