module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972v1, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# Slot-Vector Primitives, Halevi–Shoup, BSGS, and Rotate-and-Sum (Section 4 of `arXiv:2507.07972v1`)

This module formalizes the one-dimensional CKKS slot-space operations used by EinHops
(`main.tex`, Sections 4 and 6.1):

- Cyclic slot rotations `rotUp` (left shift up the vector, used in Halevi–Shoup, BSGS, and
  reductions) and `rotDown` (right shift down the vector, used in broadcasting and pre-rotating
  cleartext BSGS diagonals), together with their group and SIMD ring-automorphism laws.
- Power-of-two rotation key decomposition (`rotUpPow2`, `main.tex:592`), expressing any cyclic
  shift by `k < 2^m` as at most `m` power-of-two shifts using only `m` rotation keys.
- The Halevi–Shoup diagonal matrix-vector product (`haleviShoup`, `main.tex:409, 432`) and its
  exact equivalence to `M *ᵥ v`.
- The Baby-Step Giant-Step (BSGS) matrix-vector product (`bsgsMatVec`, `main.tex:409, 432, 515`),
  proving exact equivalence to `M *ᵥ v` whenever `S ≤ n₁ * n₂`, the `O(√S)` rotation count bound
  (`bsgsRotationCount`), and specialization to slot-alignment and permutation matrices.
- The logarithmic rotate-and-sum algorithms `rotSumDown` (for broadcasting, `main.tex:450`) and
  `rotSumUp` (for reduction, `main.tex:457, 495`), including exact block broadcast preservation
  (with zero leakage outside active slots) and exact contiguous outer-block reduction.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

open Matrix

/-! ### Cyclic Slot Rotations (`main.tex:240, 450, 457`) -/

/-- Cyclic rotation up (left shift) of an `S`-slot vector by `k` positions:
slot `i` receives slot `(i + k) mod S`. Used in Halevi–Shoup, BSGS, and reductions. -/
@[nolint defsWithUnderscore]
public def rotUp {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) : Fin S → R :=
  fun i ↦ v ⟨(i.val + k) % S, Nat.mod_lt _ (NeZero.pos S)⟩

/-- Cyclic rotation down (right shift) of an `S`-slot vector by `k` positions:
slot `i` receives slot `(i - k) mod S`. Used in broadcasting and BSGS diagonal pre-rotation. -/
@[nolint defsWithUnderscore]
public def rotDown {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) : Fin S → R :=
  fun i ↦ v ⟨(i.val + (S - k % S)) % S, Nat.mod_lt _ (NeZero.pos S)⟩

/-- Evaluation formula for `rotUp`. -/
public theorem rotUp_apply {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) (i : Fin S) :
    rotUp k v i = v ⟨(i.val + k) % S, Nat.mod_lt _ (NeZero.pos S)⟩ := by
  rfl

/-- Evaluation formula for `rotDown`. -/
public theorem rotDown_apply {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) (i : Fin S) :
    rotDown k v i = v ⟨(i.val + (S - k % S)) % S, Nat.mod_lt _ (NeZero.pos S)⟩ := by
  rfl

@[simp]
public theorem rotUp_zero {R : Type*} {S : ℕ} [NeZero S] (v : Fin S → R) :
    rotUp 0 v = v := by
  ext i
  simp only [rotUp_apply, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]

@[simp]
public theorem rotDown_zero {R : Type*} {S : ℕ} [NeZero S] (v : Fin S → R) :
    rotDown 0 v = v := by
  ext i
  simp only [rotDown_apply, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt, Fin.eta]

/-- Rotating up depends only on the shift modulo `S`. -/
public theorem rotUp_mod {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) :
    rotUp (k % S) v = rotUp k v := by
  ext i
  simp only [rotUp_apply]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Rotating down depends only on the shift modulo `S`. -/
public theorem rotDown_mod {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) :
    rotDown (k % S) v = rotDown k v := by
  ext i
  simp only [rotDown_apply, Nat.mod_mod]

/-- Composition of two upward rotations adds their shifts. -/
public theorem rotUp_rotUp {R : Type*} {S : ℕ} [NeZero S] (a b : ℕ) (v : Fin S → R) :
    rotUp a (rotUp b v) = rotUp (a + b) v := by
  ext i
  simp only [rotUp_apply]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Composition of two downward rotations adds their shifts. -/
public theorem rotDown_rotDown {R : Type*} {S : ℕ} [NeZero S] (a b : ℕ) (v : Fin S → R) :
    rotDown a (rotDown b v) = rotDown (a + b) v := by
  ext i
  simp only [rotDown_apply]
  congr 1
  apply Fin.ext
  dsimp only
  have hS : 0 < S := NeZero.pos S
  have ha : a % S < S := Nat.mod_lt a hS
  have hb : b % S < S := Nat.mod_lt b hS
  rw [Nat.add_mod ((i.val + (S - a % S)) % S), Nat.mod_mod, ← Nat.add_mod]
  have hab : (a + b) % S = (a % S + b % S) % S := Nat.add_mod a b S
  rw [hab]
  by_cases hlt : a % S + b % S < S
  · rw [Nat.mod_eq_of_lt hlt]
    have hEq : i.val + (S - a % S) + (S - b % S) = i.val + (S - (a % S + b % S)) + S := by omega
    rw [hEq, Nat.add_mod_right]
  · have hEqMod : (a % S + b % S) % S = a % S + b % S - S := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hEqMod]
    have hEq : i.val + (S - a % S) + (S - b % S) = i.val + (S - (a % S + b % S - S)) := by omega
    rw [hEq]

/-- `rotUp k` is left inverse to `rotDown k`. -/
@[simp]
public theorem rotUp_rotDown {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) :
    rotUp k (rotDown k v) = v := by
  ext i
  simp only [rotUp_apply, rotDown_apply]
  congr 1
  apply Fin.ext
  dsimp only
  have hS : 0 < S := NeZero.pos S
  have hk : k % S < S := Nat.mod_lt k hS
  rw [Nat.add_mod ((i.val + k) % S), Nat.mod_mod, ← Nat.add_mod]
  have hdiv : i.val + k + (S - k % S) = i.val + (k / S + 1) * S := by
    have := Nat.div_add_mod k S
    have hmul : (k / S + 1) * S = S * (k / S) + S := by ring
    omega
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- `rotDown k` is left inverse to `rotUp k`. -/
@[simp]
public theorem rotDown_rotUp {R : Type*} {S : ℕ} [NeZero S] (k : ℕ) (v : Fin S → R) :
    rotDown k (rotUp k v) = v := by
  ext i
  simp only [rotUp_apply, rotDown_apply]
  congr 1
  apply Fin.ext
  dsimp only
  have hS : 0 < S := NeZero.pos S
  have hk : k % S < S := Nat.mod_lt k hS
  rw [Nat.add_mod ((i.val + (S - k % S)) % S), Nat.mod_mod, ← Nat.add_mod]
  have hdiv : i.val + (S - k % S) + k = i.val + (k / S + 1) * S := by
    have := Nat.div_add_mod k S
    have hmul : (k / S + 1) * S = S * (k / S) + S := by ring
    omega
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- `rotUp` distributes over SIMD vector addition. -/
public theorem rotUp_add {R : Type*} [Add R] {S : ℕ} [NeZero S] (k : ℕ) (u v : Fin S → R) :
    rotUp k (u + v) = rotUp k u + rotUp k v := by
  rfl

/-- `rotUp` distributes over SIMD vector multiplication. -/
public theorem rotUp_mul {R : Type*} [Mul R] {S : ℕ} [NeZero S] (k : ℕ) (u v : Fin S → R) :
    rotUp k (u * v) = rotUp k u * rotUp k v := by
  rfl

/-- `rotUp` preserves the zero vector. -/
@[simp]
public theorem rotUp_zero_vec {R : Type*} [Zero R] {S : ℕ} [NeZero S] (k : ℕ) :
    rotUp k (0 : Fin S → R) = 0 := by
  rfl

/-- `rotUp` distributes over finite sums of slot vectors. -/
public theorem rotUp_sum {R ι : Type*} [AddCommMonoid R] {S : ℕ} [NeZero S]
    (k : ℕ) (s : Finset ι) (f : ι → Fin S → R) :
    rotUp k (∑ j ∈ s, f j) = ∑ j ∈ s, rotUp k (f j) := by
  ext i
  simp only [rotUp_apply, Finset.sum_apply]

/-- `rotDown` distributes over SIMD vector addition. -/
public theorem rotDown_add {R : Type*} [Add R] {S : ℕ} [NeZero S] (k : ℕ) (u v : Fin S → R) :
    rotDown k (u + v) = rotDown k u + rotDown k v := by
  rfl

/-- `rotDown` distributes over SIMD vector multiplication. -/
public theorem rotDown_mul {R : Type*} [Mul R] {S : ℕ} [NeZero S] (k : ℕ) (u v : Fin S → R) :
    rotDown k (u * v) = rotDown k u * rotDown k v := by
  rfl

/-- `rotDown` preserves the zero vector. -/
@[simp]
public theorem rotDown_zero_vec {R : Type*} [Zero R] {S : ℕ} [NeZero S] (k : ℕ) :
    rotDown k (0 : Fin S → R) = 0 := by
  rfl

/-- `rotDown` distributes over finite sums of slot vectors. -/
public theorem rotDown_sum {R ι : Type*} [AddCommMonoid R] {S : ℕ} [NeZero S]
    (k : ℕ) (s : Finset ι) (f : ι → Fin S → R) :
    rotDown k (∑ j ∈ s, f j) = ∑ j ∈ s, rotDown k (f j) := by
  ext i
  simp only [rotDown_apply, Finset.sum_apply]

/-! ### Power-of-Two Rotation Key Decomposition (`main.tex:592`) -/

/-- Auxiliary binary-expansion driver applying only power-of-two shifts `2^j, 2^(j+1), …`. -/
@[nolint defsWithUnderscore]
public def rotUpPow2Go {R : Type*} {S : ℕ} [NeZero S] :
    ℕ → ℕ → ℕ → (Fin S → R) → (Fin S → R)
  | 0, _, _, v => v
  | fuel + 1, j, k, v =>
      let w := if k % 2 = 1 then rotUp (2 ^ j) v else v
      rotUpPow2Go fuel (j + 1) (k / 2) w

/-- Decomposes an upward rotation by `k < 2^m` into power-of-two rotations from `{2^0, …, 2^(m-1)}`
(`main.tex:592`, e.g., `m = 14` keys for `16384` slots). -/
@[nolint defsWithUnderscore]
public def rotUpPow2 {R : Type*} {S : ℕ} [NeZero S] (m k : ℕ) (v : Fin S → R) : Fin S → R :=
  rotUpPow2Go m 0 k v

/-- Number of power-of-two homomorphic rotations performed by `rotUpPow2 m k`. -/
@[nolint defsWithUnderscore]
public def rotUpPow2Count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => (if k % 2 = 1 then 1 else 0) + rotUpPow2Count fuel (k / 2)

private theorem rotUpPow2Go_eq_rotUp {R : Type*} {S : ℕ} [NeZero S] :
    ∀ (fuel j k : ℕ) (v : Fin S → R),
      rotUpPow2Go fuel j k v = rotUp ((k % 2 ^ fuel) * 2 ^ j) v
  | 0, j, k, v => by
      simp only [rotUpPow2Go, pow_zero, Nat.mod_one, zero_mul, rotUp_zero]
  | fuel + 1, j, k, v => by
      simp only [rotUpPow2Go]
      rw [rotUpPow2Go_eq_rotUp fuel (j + 1) (k / 2)]
      have hw : (if k % 2 = 1 then rotUp (2 ^ j) v else v) = rotUp ((k % 2) * 2 ^ j) v := by
        by_cases h : k % 2 = 1
        · simp only [h, ↓reduceIte, one_mul]
        · have h0 : k % 2 = 0 := by omega
          simp only [h0, Nat.zero_ne_one, ↓reduceIte, zero_mul, rotUp_zero]
      rw [hw, rotUp_rotUp]
      congr 1
      have hmod : k % 2 ^ (fuel + 1) = (k / 2) % 2 ^ fuel * 2 + k % 2 := by
        rw [pow_succ, mul_comm (2 ^ fuel) 2, Nat.mod_mul]
        ring
      rw [hmod, add_mul, pow_succ, mul_assoc]
      ring

/-- Power-of-two rotation decomposition is exact for every shift `k < 2^m` (`main.tex:592`). -/
public theorem rotUpPow2_eq_rotUp {R : Type*} {S : ℕ} [NeZero S] {m k : ℕ}
    (hk : k < 2 ^ m) (v : Fin S → R) :
    rotUpPow2 m k v = rotUp k v := by
  unfold rotUpPow2
  rw [rotUpPow2Go_eq_rotUp, Nat.mod_eq_of_lt hk, pow_zero, mul_one]

/-- Using only the `m` power-of-two rotation keys, any shift `k < 2^m` requires at most `m`
rotations (`main.tex:592`). -/
public theorem rotUpPow2Count_le : ∀ (m k : ℕ), rotUpPow2Count m k ≤ m
  | 0, _ => le_rfl
  | m + 1, k => by
      simp only [rotUpPow2Count]
      have ih := rotUpPow2Count_le m (k / 2)
      split_ifs <;> omega

/-! ### Halevi–Shoup Diagonal Matrix-Vector Product (`main.tex:409, 432`) -/

/-- The `k`-th cyclic diagonal of an `S × S` matrix `M`: entry `i` is `M i ((i + k) mod S)`. -/
@[nolint defsWithUnderscore]
public def cyclicDiag {R : Type*} {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) (k : ℕ) : Fin S → R :=
  fun i ↦ M i ⟨(i.val + k) % S, Nat.mod_lt _ (NeZero.pos S)⟩

/-- Halevi–Shoup diagonal matrix-vector product (`main.tex:409, 432`):
`∑ k : Fin S, cyclicDiag M k * rotUp k v`. -/
@[nolint defsWithUnderscore]
public def haleviShoup {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) (v : Fin S → R) : Fin S → R :=
  ∑ k : Fin S, cyclicDiag M k.val * rotUp k.val v

/-- Exact correctness of Halevi–Shoup diagonal matrix-vector multiplication (`main.tex:409, 432`):
`haleviShoup M v = M *ᵥ v`. -/
public theorem haleviShoup_eq_mulVec {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) (v : Fin S → R) :
    haleviShoup M v = M *ᵥ v := by
  ext i
  simp only [haleviShoup, Finset.sum_apply, Pi.mul_apply, cyclicDiag, rotUp_apply,
    Matrix.mulVec, dotProduct]
  have hS : 0 < S := NeZero.pos S
  let e : Fin S ≃ Fin S :=
    { toFun := fun k ↦ ⟨(i.val + k.val) % S, Nat.mod_lt _ hS⟩
      invFun := fun j ↦ ⟨(j.val + (S - i.val)) % S, Nat.mod_lt _ hS⟩
      left_inv := fun k ↦ by
        apply Fin.ext
        dsimp only
        rw [Nat.add_mod ((i.val + k.val) % S), Nat.mod_mod, ← Nat.add_mod]
        have hEq : i.val + k.val + (S - i.val) = k.val + S := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun j ↦ by
        apply Fin.ext
        dsimp only
        rw [Nat.add_mod i.val, Nat.mod_mod, ← Nat.add_mod]
        have hEq : i.val + (j.val + (S - i.val)) = j.val + S := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
  exact Equiv.sum_comp e (fun j ↦ M i j * v j)

/-! ### Baby-Step Giant-Step (BSGS) Matrix-Vector Product (`main.tex:409, 432, 515–516`) -/

/-- Pre-rotated cleartext diagonal for giant step `g` and baby step `b` in BSGS
(`main.tex:409, 432`). Diagonals with `g * n₁ + b ≥ S` are zero-padded. -/
@[nolint defsWithUnderscore]
public def bsgsDiag {R : Type*} [Zero R] {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) (n₁ g b : ℕ) : Fin S → R :=
  if g * n₁ + b < S then rotDown (g * n₁) (cyclicDiag M (g * n₁ + b)) else 0

/-- Baby-Step Giant-Step (BSGS) matrix-vector product with baby-step count `n₁` and giant-step
count `n₂` (`main.tex:409, 432, 515–516`). -/
@[nolint defsWithUnderscore]
public def bsgsMatVec {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) (n₁ n₂ : ℕ) (v : Fin S → R) : Fin S → R :=
  ∑ g : Fin n₂, rotUp (g.val * n₁)
    (∑ b : Fin n₁, bsgsDiag M n₁ g.val b.val * rotUp b.val v)

/-- Expansion of `bsgsMatVec`. -/
public theorem bsgsMatVec_eq {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) (n₁ n₂ : ℕ) (v : Fin S → R) :
    bsgsMatVec M n₁ n₂ v =
      ∑ g : Fin n₂, rotUp (g.val * n₁)
        (∑ b : Fin n₁, bsgsDiag M n₁ g.val b.val * rotUp b.val v) := by
  rfl

/-- Number of non-trivial homomorphic rotations in hoisted BSGS:
`n₁ - 1` baby-step rotations of the input ciphertext plus `n₂ - 1` giant-step rotations
(`main.tex:409, 432, 516`). -/
@[nolint defsWithUnderscore]
public def bsgsRotationCount (n₁ n₂ : ℕ) : ℕ :=
  (n₁ - 1) + (n₂ - 1)

private theorem bsgs_sum_truncate {R : Type*} [AddCommMonoid R] {S M : ℕ} (hfit : S ≤ M)
    (f : ℕ → R) :
    (∑ k : Fin M, if k.val < S then f k.val else 0) = ∑ k : Fin S, f k.val := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by simpa only [Fin.mk.injEq] using h)
  · intro k _
    exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hfit⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
  · intro k _
    rfl

/-- BSGS computes the exact same matrix-vector product as Halevi–Shoup whenever `S ≤ n₁ * n₂`
(`main.tex:432`). -/
public theorem bsgsMatVec_eq_haleviShoup {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) {n₁ n₂ : ℕ} (hfit : S ≤ n₁ * n₂) (v : Fin S → R) :
    bsgsMatVec M n₁ n₂ v = haleviShoup M v := by
  unfold bsgsMatVec haleviShoup
  have hinner : ∀ g : Fin n₂,
      rotUp (g.val * n₁) (∑ b : Fin n₁, bsgsDiag M n₁ g.val b.val * rotUp b.val v) =
        ∑ b : Fin n₁,
          if g.val * n₁ + b.val < S then
            cyclicDiag M (g.val * n₁ + b.val) * rotUp (g.val * n₁ + b.val) v
          else 0 := by
    intro g
    rw [rotUp_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    unfold bsgsDiag
    split_ifs with hlt
    · rw [rotUp_mul, rotUp_rotDown, rotUp_rotUp]
    · rw [zero_mul, rotUp_zero_vec]
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type']
  have hprod : ∑ p : Fin n₂ × Fin n₁,
      (if p.1.val * n₁ + p.2.val < S then
        cyclicDiag M (p.1.val * n₁ + p.2.val) * rotUp (p.1.val * n₁ + p.2.val) v
      else 0) =
      ∑ k : Fin (n₂ * n₁),
        (if k.val < S then cyclicDiag M k.val * rotUp k.val v else 0) := by
    have hval : ∀ p : Fin n₂ × Fin n₁, (finProdFinEquiv p).val = p.1.val * n₁ + p.2.val :=
      fun p ↦ by
        change p.2.val + n₁ * p.1.val = p.1.val * n₁ + p.2.val
        ring
    simpa only [hval] using Equiv.sum_comp (finProdFinEquiv (m := n₂) (n := n₁))
      (fun k : Fin (n₂ * n₁) ↦
        if k.val < S then cyclicDiag M k.val * rotUp k.val v else 0)
  rw [hprod]
  have hfit' : S ≤ n₂ * n₁ := by simpa only [Nat.mul_comm] using hfit
  exact bsgs_sum_truncate hfit' (fun k ↦ cyclicDiag M k * rotUp k v)

/-- Exact correctness of Baby-Step Giant-Step (BSGS) matrix-vector multiplication
(`main.tex:409, 432`): whenever `S ≤ n₁ * n₂`, `bsgsMatVec M n₁ n₂ v = M *ᵥ v`. -/
public theorem bsgsMatVec_eq_mulVec {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (M : Matrix (Fin S) (Fin S) R) {n₁ n₂ : ℕ} (hfit : S ≤ n₁ * n₂) (v : Fin S → R) :
    bsgsMatVec M n₁ n₂ v = M *ᵥ v := by
  rw [bsgsMatVec_eq_haleviShoup M hfit v, haleviShoup_eq_mulVec]

/-- For a power-of-two slot count `S = 2^m`, choosing `n₁ = 2^(m/2)` and `n₂ = 2^((m+1)/2)`
factors `S = n₁ * n₂` exactly and achieves `bsgsRotationCount n₁ n₂ ≤ 3 * Nat.sqrt (2^m)`
(`O(√S)` homomorphic rotations, `main.tex:409, 432`). -/
public theorem bsgs_pow2_rotation_bound (m : ℕ) :
    2 ^ (m / 2) * 2 ^ ((m + 1) / 2) = 2 ^ m ∧
      bsgsRotationCount (2 ^ (m / 2)) (2 ^ ((m + 1) / 2)) ≤ 3 * Nat.sqrt (2 ^ m) := by
  constructor
  · rw [← pow_add]
    congr 1
    omega
  · unfold bsgsRotationCount
    have hsq : 2 ^ (m / 2) ≤ Nat.sqrt (2 ^ m) := by
      rw [Nat.le_sqrt]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hle : 2 ^ ((m + 1) / 2) ≤ 2 * 2 ^ (m / 2) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- For any positive slot count `S ≥ 1`, choosing `n₁ = Nat.sqrt S + 1` and
`n₂ = (S + n₁ - 1) / n₁` satisfies `S ≤ n₁ * n₂` and `bsgsRotationCount n₁ n₂ ≤ 2 * Nat.sqrt S`
(`O(√S)` homomorphic rotations, `main.tex:409, 432`). -/
public theorem bsgs_general_rotation_bound {S : ℕ} (hS : 1 ≤ S) :
    let n₁ := Nat.sqrt S + 1
    let n₂ := (S + n₁ - 1) / n₁
    S ≤ n₁ * n₂ ∧ bsgsRotationCount n₁ n₂ ≤ 2 * Nat.sqrt S := by
  intro n₁ n₂
  have hn₁ : 1 ≤ n₁ := by omega
  have hlt : S < n₁ * n₁ := Nat.lt_succ_sqrt S
  constructor
  · have hdiv := Nat.div_add_mod (S + n₁ - 1) n₁
    have hmod : (S + n₁ - 1) % n₁ < n₁ := Nat.mod_lt _ (by omega)
    dsimp only [n₂]
    omega
  · unfold bsgsRotationCount
    have hn₂_le : n₂ ≤ n₁ := by
      dsimp only [n₂]
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega
    omega

/-! ### Slot-Alignment and Permutation Matrices via BSGS (`main.tex:409, 432`) -/

/-- Matrix placing source slot `src i` (when `some j`) into target slot `i` and zeroing
placeholder slots (when `src i = none`). Captures both permutations and inner-dimension expansion
slot placement (`main.tex:429, 432`). -/
@[nolint defsWithUnderscore]
public def slotAlignMatrix {R : Type*} [Zero R] [One R] {S : ℕ}
    (src : Fin S → Option (Fin S)) : Matrix (Fin S) (Fin S) R :=
  fun i j ↦ if src i = some j then 1 else 0

/-- Applying `slotAlignMatrix src` moves each source entry into its aligned target slot and
zeros all placeholder slots. -/
public theorem slotAlignMatrix_mulVec {R : Type*} [CommSemiring R] {S : ℕ}
    (src : Fin S → Option (Fin S)) (v : Fin S → R) (i : Fin S) :
    (slotAlignMatrix src *ᵥ v) i = (src i).elim 0 v := by
  simp only [Matrix.mulVec, dotProduct, slotAlignMatrix]
  cases h : src i with
  | none =>
      simp only [Option.elim_none, reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  | some j =>
      simp only [Option.elim_some, Option.some.injEq]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul]
      · intro k _ hkj
        have hne : j ≠ k := hkj.symm
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hj
        exact absurd (Finset.mem_univ j) hj

/-- BSGS computes any slot-alignment linear transformation exactly whenever `S ≤ n₁ * n₂`
(`main.tex:409, 432`). -/
public theorem bsgsMatVec_slotAlignMatrix {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (src : Fin S → Option (Fin S)) {n₁ n₂ : ℕ} (hfit : S ≤ n₁ * n₂) (v : Fin S → R) (i : Fin S) :
    bsgsMatVec (slotAlignMatrix src) n₁ n₂ v i = (src i).elim 0 v := by
  rw [bsgsMatVec_eq_mulVec _ hfit, slotAlignMatrix_mulVec]

/-- Permutation matrix realizing `π : Equiv.Perm (Fin S)`: `(permMatrix π *ᵥ v) i = v (π.symm i)`
(`main.tex:409, 432`). -/
@[nolint defsWithUnderscore]
public def permMatrix {R : Type*} [Zero R] [One R] {S : ℕ} (π : Equiv.Perm (Fin S)) :
    Matrix (Fin S) (Fin S) R :=
  slotAlignMatrix (fun i ↦ some (π.symm i))

/-- BSGS realizes any slot permutation `π : Equiv.Perm (Fin S)` in `O(√S)` rotations
(`main.tex:409, 432`). -/
public theorem bsgsMatVec_permMatrix {R : Type*} [CommSemiring R] {S : ℕ} [NeZero S]
    (π : Equiv.Perm (Fin S)) {n₁ n₂ : ℕ} (hfit : S ≤ n₁ * n₂) (v : Fin S → R) :
    bsgsMatVec (permMatrix π) n₁ n₂ v = v ∘ π.symm := by
  ext i
  rw [permMatrix, bsgsMatVec_slotAlignMatrix _ hfit]
  rfl

/-! ### Logarithmic Rotate-and-Sum for Broadcasting and Reduction (`main.tex:450, 457, 495`) -/

/-- Logarithmic downward rotate-and-sum (`e` homomorphic rotations and `e` additions, 0 levels):
broadcasts along a power-of-two dimension of size `2^e` and stride `stride` (`main.tex:450`). -/
@[nolint defsWithUnderscore]
public def rotSumDown {R : Type*} [Add R] {S : ℕ} [NeZero S] (stride : ℕ) :
    ℕ → (Fin S → R) → (Fin S → R)
  | 0, v => v
  | e + 1, v =>
      let w := rotSumDown stride e v
      w + rotDown (2 ^ e * stride) w

/-- Logarithmic upward rotate-and-sum (`e` homomorphic rotations and `e` additions, 0 levels):
reduces along a power-of-two contraction dimension of size `2^e` and stride `stride`
(`main.tex:457, 495`). -/
@[nolint defsWithUnderscore]
public def rotSumUp {R : Type*} [Add R] {S : ℕ} [NeZero S] (stride : ℕ) :
    ℕ → (Fin S → R) → (Fin S → R)
  | 0, v => v
  | e + 1, v =>
      let w := rotSumUp stride e v
      w + rotUp (2 ^ e * stride) w

@[simp]
public theorem rotSumDown_zero {R : Type*} [Add R] {S : ℕ} [NeZero S] (stride : ℕ)
    (v : Fin S → R) :
    rotSumDown stride 0 v = v := by
  rfl

@[simp]
public theorem rotSumUp_zero {R : Type*} [Add R] {S : ℕ} [NeZero S] (stride : ℕ)
    (v : Fin S → R) :
    rotSumUp stride 0 v = v := by
  rfl

/-- Step equation for `rotSumDown`. -/
public theorem rotSumDown_succ {R : Type*} [Add R] {S : ℕ} [NeZero S] (stride e : ℕ)
    (v : Fin S → R) :
    rotSumDown stride (e + 1) v =
      rotSumDown stride e v + rotDown (2 ^ e * stride) (rotSumDown stride e v) := by
  rfl

/-- Step equation for `rotSumUp`. -/
public theorem rotSumUp_succ {R : Type*} [Add R] {S : ℕ} [NeZero S] (stride e : ℕ)
    (v : Fin S → R) :
    rotSumUp stride (e + 1) v =
      rotSumUp stride e v + rotUp (2 ^ e * stride) (rotSumUp stride e v) := by
  rfl

private theorem fin_pow_two_succ_sum {R : Type*} [AddCommMonoid R] (e : ℕ) (f : ℕ → R) :
    (∑ c : Fin (2 ^ (e + 1)), f c.val) =
      (∑ c : Fin (2 ^ e), f c.val) + (∑ c : Fin (2 ^ e), f (2 ^ e + c.val)) := by
  have h2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by
    rw [pow_succ, mul_two]
  let eqv : Fin (2 ^ e + 2 ^ e) ≃ Fin (2 ^ (e + 1)) := finCongr h2.symm
  rw [← Equiv.sum_comp eqv (fun c : Fin (2 ^ (e + 1)) ↦ f c.val)]
  simp only [eqv, finCongr_apply, Fin.val_cast]
  rw [Fin.sum_univ_add]
  congr 1

/-- `rotSumDown stride e v` computes the sum of all `2^e` downward shifts `c * stride` in only
`e = log₂(2^e)` rotations (`main.tex:450`). -/
public theorem rotSumDown_eq_sum {R : Type*} [AddCommMonoid R] {S : ℕ} [NeZero S]
    (stride : ℕ) :
    ∀ (e : ℕ) (v : Fin S → R),
      rotSumDown stride e v = ∑ c : Fin (2 ^ e), rotDown (c.val * stride) v
  | 0, v => by
      change v = ∑ c : Fin 1, rotDown (c.val * stride) v
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_mul, rotDown_zero]
  | e + 1, v => by
      simp only [rotSumDown]
      rw [rotSumDown_eq_sum stride e v, rotDown_sum]
      have hshift :
          (∑ c : Fin (2 ^ e), rotDown (2 ^ e * stride) (rotDown (c.val * stride) v)) =
            ∑ c : Fin (2 ^ e), rotDown ((2 ^ e + c.val) * stride) v := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [rotDown_rotDown, add_mul]
      rw [hshift, fin_pow_two_succ_sum e (fun c ↦ rotDown (c * stride) v)]

/-- `rotSumUp stride e v` computes the sum of all `2^e` upward shifts `c * stride` in only
`e = log₂(2^e)` rotations (`main.tex:457, 495`). -/
public theorem rotSumUp_eq_sum {R : Type*} [AddCommMonoid R] {S : ℕ} [NeZero S]
    (stride : ℕ) :
    ∀ (e : ℕ) (v : Fin S → R),
      rotSumUp stride e v = ∑ c : Fin (2 ^ e), rotUp (c.val * stride) v
  | 0, v => by
      change v = ∑ c : Fin 1, rotUp (c.val * stride) v
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_mul, rotUp_zero]
  | e + 1, v => by
      simp only [rotSumUp]
      rw [rotSumUp_eq_sum stride e v, rotUp_sum]
      have hshift :
          (∑ c : Fin (2 ^ e), rotUp (2 ^ e * stride) (rotUp (c.val * stride) v)) =
            ∑ c : Fin (2 ^ e), rotUp ((2 ^ e + c.val) * stride) v := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [rotUp_rotUp, add_mul]
      rw [hshift, fin_pow_two_succ_sum e (fun c ↦ rotUp (c * stride) v)]

/-- Composing adjacent upward rotate-and-sums merges their exponents:
`rotSumUp (2^e₁ * stride) e₂ (rotSumUp stride e₁ v) = rotSumUp stride (e₁ + e₂) v`. -/
public theorem rotSumUp_add_exp {R : Type*} [AddCommMonoid R] {S : ℕ} [NeZero S]
    (stride e₁ e₂ : ℕ) (v : Fin S → R) :
    rotSumUp (2 ^ e₁ * stride) e₂ (rotSumUp stride e₁ v) = rotSumUp stride (e₁ + e₂) v := by
  induction e₂ with
  | zero =>
      simp only [rotSumUp, Nat.add_zero]
  | succ k ih =>
      rw [Nat.add_succ]
      dsimp only [rotSumUp]
      rw [ih, ← mul_assoc, ← pow_add, add_comm k e₁]
      rfl

/-- Exact single-axis power-of-two broadcast theorem (`main.tex:450`):
when `block = 2^e * stride` divides both the slot count `S` and active size `total`, and `v`
is supported strictly on the 0-slice `(j / stride) % 2^e = 0` inside `[0, total)`, applying
`rotSumDown stride e` copies each 0-slice element across all `2^e` coordinates of the axis while
producing exact zeros on every slot `i ≥ total` (zero leakage outside active slots). -/
public theorem rotSumDown_broadcast_block {R : Type*} [AddCommMonoid R] {S : ℕ} [NeZero S]
    {stride e total : ℕ} (hstride : 0 < stride)
    (hdvdS : 2 ^ e * stride ∣ S) (hdvdT : 2 ^ e * stride ∣ total)
    {v : Fin S → R}
    (hzero_ge : ∀ j : Fin S, total ≤ j.val → v j = 0)
    (hzero_slice : ∀ j : Fin S, j.val < total → (j.val / stride) % 2 ^ e ≠ 0 → v j = 0)
    (i : Fin S) :
    rotSumDown stride e v i =
      if i.val < total then
        v ⟨i.val - ((i.val / stride) % 2 ^ e) * stride, by
          have : ((i.val / stride) % 2 ^ e) * stride ≤ i.val := by
            calc ((i.val / stride) % 2 ^ e) * stride
                ≤ (i.val / stride) * stride :=
                  Nat.mul_le_mul_right stride (Nat.mod_le _ _)
              _ ≤ i.val := Nat.div_mul_le_self i.val stride
          omega⟩
      else 0 := by
  rw [rotSumDown_eq_sum, Finset.sum_apply]
  have hS : 0 < S := NeZero.pos S
  have hpow : 0 < 2 ^ e := Nat.two_pow_pos e
  have hBpos : 0 < 2 ^ e * stride := Nat.mul_pos hpow hstride
  set B := 2 ^ e * stride with hB_def
  set r : ℕ := (i.val / stride) % 2 ^ e with hr_def
  have hr_lt : r < 2 ^ e := Nat.mod_lt _ hpow
  have hB_le_S : B ≤ S := Nat.le_of_dvd hS hdvdS
  have hr_mul_le : r * stride ≤ i.val := by
    calc r * stride ≤ (i.val / stride) * stride := Nat.mul_le_mul_right stride (Nat.mod_le _ _)
      _ ≤ i.val := Nat.div_mul_le_self i.val stride
  have hterm_zero : ∀ c : Fin (2 ^ e), c.val ≠ r → rotDown (c.val * stride) v i = 0 := by
    intro c hcne
    rw [rotDown_apply]
    set j : Fin S := ⟨(i.val + (S - c.val * stride % S)) % S, Nat.mod_lt _ hS⟩
    by_cases hjT : j.val < total
    · apply hzero_slice j hjT
      have hcs_lt : c.val * stride < S := by
        calc c.val * stride < 2 ^ e * stride := Nat.mul_lt_mul_of_pos_right c.isLt hstride
          _ ≤ S := hB_le_S
      have hmodB : j.val % B = (i.val + (B - c.val * stride)) % B := by
        have h1 : j.val % B = (i.val + (S - c.val * stride)) % B := by
          dsimp only [j]
          rw [Nat.mod_eq_of_lt hcs_lt, Nat.mod_mod_of_dvd _ hdvdS]
        rw [h1]
        rcases hdvdS with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk'
          · simp only [mul_zero] at hk; omega
          · exact hk'
        have hcs_ltB : c.val * stride < B := Nat.mul_lt_mul_of_pos_right c.isLt hstride
        have hEq : i.val + (S - c.val * stride) =
            i.val + (B - c.val * stride) + (k - 1) * B := by
          have hkB : B * k = B + (k - 1) * B := by
            calc B * k = B * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hkpos]
              _ = B * (k - 1) + B := by rw [mul_add, mul_one]
              _ = B + (k - 1) * B := by ring
          omega
        rw [hEq, Nat.add_mul_mod_self_right]
      have hcoord : (j.val / stride) % 2 ^ e = (r + (2 ^ e - c.val)) % 2 ^ e := by
        have hdivB : (j.val / stride) % 2 ^ e = (j.val % B) / stride := by
          rw [hB_def, Nat.mod_mul_left_div_self]
        rw [hdivB, hmodB]
        have hdivB' : ((i.val + (B - c.val * stride)) % B) / stride =
            ((i.val + (B - c.val * stride)) / stride) % 2 ^ e := by
          rw [hB_def, Nat.mod_mul_left_div_self]
        rw [hdivB']
        have hBsub : B - c.val * stride = (2 ^ e - c.val) * stride := by
          rw [hB_def, Nat.sub_mul]
        rw [hBsub, Nat.add_mul_div_right _ _ hstride, hr_def, Nat.mod_add_mod]
      rw [hcoord]
      intro hzero
      have hlt2 : c.val < 2 ^ e := c.isLt
      by_cases hle : c.val ≤ r
      · have hEq : r + (2 ^ e - c.val) = (r - c.val) + 2 ^ e := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hzero
        exact hcne (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hzero
        omega
    · exact hzero_ge j (not_lt.mp hjT)
  rw [Finset.sum_eq_single ⟨r, hr_lt⟩]
  · rw [rotDown_apply]
    have hrs_lt : r * stride < S := by
      calc r * stride < 2 ^ e * stride := Nat.mul_lt_mul_of_pos_right hr_lt hstride
        _ ≤ S := hB_le_S
    have hidx : (i.val + (S - r * stride % S)) % S = i.val - r * stride := by
      rw [Nat.mod_eq_of_lt hrs_lt]
      have hEq : i.val + (S - r * stride) = (i.val - r * stride) + S := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(i.val + (S - r * stride % S)) % S, Nat.mod_lt _ hS⟩ : Fin S) =
        ⟨i.val - r * stride, by omega⟩ := Fin.ext hidx
    rw [hfin]
    by_cases hiT : i.val < total
    · simp only [hiT, ↓reduceIte]
      rfl
    · simp only [hiT, ↓reduceIte]
      apply hzero_ge
      have hgeT : total ≤ i.val := not_lt.mp hiT
      have hq : total / B ≤ i.val / B := Nat.div_le_div_right hgeT
      have hmul_div : total = (total / B) * B := (Nat.div_mul_cancel hdvdT).symm
      have hi_decomp : i.val = (i.val / B) * B + i.val % B := by
        have := Nat.div_add_mod i.val B
        linarith
      have hr_le_mod : r * stride ≤ i.val % B := by
        have hrem : (i.val % B) / stride = r := by
          rw [hr_def, hB_def, Nat.mod_mul_left_div_self]
        rw [← hrem]
        exact Nat.div_mul_le_self (i.val % B) stride
      have hq_mul : total ≤ (i.val / B) * B := by
        rw [hmul_div]
        exact Nat.mul_le_mul_right B hq
      change total ≤ i.val - r * stride
      omega
  · intro c _ hcne
    exact hterm_zero c (fun h ↦ hcne (Fin.ext h))
  · intro hmem
    exact absurd (Finset.mem_univ (⟨r, hr_lt⟩ : Fin (2 ^ e))) hmem

/-- Exact outer-block reduction theorem (`main.tex:457, 459, 495`):
when `2^e * stride ≤ S`, applying `rotSumUp stride e` places the exact sum over all `2^e` outer
slices directly in the contiguous prefix slots `0, 1, …, stride - 1` without modular wraparound. -/
public theorem rotSumUp_reduce_block {R : Type*} [AddCommMonoid R] {S : ℕ} [NeZero S]
    {stride e : ℕ} (hfit : 2 ^ e * stride ≤ S) (v : Fin S → R)
    (i : Fin S) (hi : i.val < stride) :
    rotSumUp stride e v i =
      ∑ c : Fin (2 ^ e), v ⟨c.val * stride + i.val, by
        have hc : c.val + 1 ≤ 2 ^ e := c.isLt
        have : c.val * stride + i.val < (c.val + 1) * stride := by
          rw [add_mul, one_mul]; omega
        calc c.val * stride + i.val < (c.val + 1) * stride := this
          _ ≤ 2 ^ e * stride := Nat.mul_le_mul_right stride hc
          _ ≤ S := hfit⟩ := by
  rw [rotSumUp_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [rotUp_apply]
  congr 1
  apply Fin.ext
  dsimp only
  have hlt : i.val + c.val * stride < S := by
    have hc : c.val + 1 ≤ 2 ^ e := c.isLt
    have : i.val + c.val * stride < (c.val + 1) * stride := by
      rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right stride hc) hfit)
  rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]

/-- Non-vacuity witness for BSGS and power-of-two rotation keys on `S = 4` slots with a
non-identity permutation matrix and `n₁ = n₂ = 2`, plus the `main.tex:592` example of shift `k = 3`
decomposing into exactly `2` power-of-two rotations (`1` then `2`) under `14` keys. -/
public theorem slotOps_nonvacuity :
    ∃ (π : Equiv.Perm (Fin 4)) (v : Fin 4 → ℤ),
      π ≠ 1 ∧
      bsgsMatVec (permMatrix π) 2 2 v = v ∘ π.symm ∧
      bsgsRotationCount 2 2 = 2 ∧
      rotUpPow2Count 14 3 = 2 ∧
      rotUpPow2 (S := 4) 14 3 v = rotUp 3 v := by
  refine ⟨Equiv.swap (0 : Fin 4) (1 : Fin 4), ![10, 20, 30, 40], ?_,
    bsgsMatVec_permMatrix _ (by decide) _, rfl, rfl, rotUpPow2_eq_rotUp (by decide) _⟩
  intro h
  have h0 : Equiv.swap (0 : Fin 4) (1 : Fin 4) 0 = (1 : Equiv.Perm (Fin 4)) 0 :=
    congr_arg (fun e ↦ e 0) h
  simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
  exact absurd h0 (by decide)

end Papers.arxiv_2507_07972
