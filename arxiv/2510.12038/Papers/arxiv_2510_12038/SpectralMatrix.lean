module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2510_12038.FourierDynamics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Block-Spectral Splitting and Diagonalizability of Tilted Fourier Matrices

This file formalizes the invariant subspaces `A = span {e₀ + e₂, e₁ + e₃}` and
`B = span {e₀ - e₂, e₁ - e₃}` splitting the tilted `4 × 4` Fourier matrix `P_k` into the `2 × 2`
blocks `A(k)` and `B(k)`, their explicit eigenvalues `λ_{A, j}(k)` and `λ_{B, j}(k)`, the
characteristic determinant factorization of `P_k`, explicit `2 × 2` eigenbases diagonalizing `B(k)`
unconditionally and `A(k)` away from `cos² k cosh² θ = 1`, and the critical-wavenumber Jordan-block
counterexample for `A(k)` when `θ > 0`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».subspaceA`, `Papers.«arxiv-2510.12038».subspaceB`,
  `Papers.«arxiv-2510.12038».matrixA`, `Papers.«arxiv-2510.12038».matrixB`,
  `Papers.«arxiv-2510.12038».tiltedMatrix_pow_eq_block_sum`: invariant subspaces, `2 × 2` blocks
  `A(k)` and `B(k)`, and block-power decomposition of `P_k^n`.
* `Papers.«arxiv-2510.12038».upperSqrt`, `Papers.«arxiv-2510.12038».eigenvalA`,
  `Papers.«arxiv-2510.12038».eigenvalB`, `Papers.«arxiv-2510.12038».det_tiltedMatrix_sub_smul`:
  upper-half-plane square root, explicit eigenvalues, and determinant factorization of `P_k`.
* `Papers.«arxiv-2510.12038».eigBasisA`, `Papers.«arxiv-2510.12038».eigBasisB`,
  `Papers.«arxiv-2510.12038».exists_isDiag_conj_matrixB`,
  `Papers.«arxiv-2510.12038».exists_isDiag_conj_matrixA`,
  `Papers.«arxiv-2510.12038».not_exists_isDiag_conj_matrixA_crit`: explicit `2 × 2` eigenbases,
  diagonalizability of `B(k)` and generic `A(k)`, and Jordan-block counterexample for `A(k)`.

## Source correspondence

Formalizes Proposition 3.2 (`\label{prop: split_spectrum}`, `\label{eqns: split_matrix}`,
`Section3.tex` lines 139–172) of `arXiv:2510.12038v2`.

## Formalization notes

In `Section3.tex` lines 140–150 (`\label{prop: split_spectrum}`), `A(k)` is stated to be
diagonalizable for all `k ∈ (-π, π)`. For every `θ > 0`, at `k = arccos((cosh θ)⁻¹) ∈ (0, π/2)`,
`cos² k cosh² θ = 1` so `λ_{A,1}(k) = λ_{A,2}(k) = e^{-θ}`, whereas
`A(k)_{0,1} = e^{-θ} e^{ik} sinh θ ≠ 0`, making `A(k)` non-diagonalizable
(`not_exists_isDiag_conj_matrixA_crit`).
-/

public section

open scoped NNReal ENNReal Nat ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Invariant subspaces `A` and `B`, `2 × 2` blocks `A(k)` and `B(k)`, and eigenvalues -/

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | 0 => h0
  | 1 => h1

private lemma zmod4_forall {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ s : ZMod 4, P s := by
  intro s; have hs : s.val < 4 := s.val_lt; rw [← ZMod.natCast_zmod_val s]
  match hv : s.val, hs with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | n + 4, h => omega

private lemma zmod4_ne_table :
    (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3 ∧
    (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 ∧
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3 ∧
    (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

/-- Basis vectors `vecA 0 = e₀ + e₂` and `vecA 1 = e₁ + e₃` of the even-parity subspace `A`. -/
def vecA (i : Fin 2) : ZMod 4 → ℂ :=
  match i with | 0 => Pi.single 0 1 + Pi.single 2 1 | 1 => Pi.single 1 1 + Pi.single 3 1

/-- Basis vectors `vecB 0 = e₀ - e₂` and `vecB 1 = e₁ - e₃` of the odd-parity subspace `B`. -/
def vecB (i : Fin 2) : ZMod 4 → ℂ :=
  match i with | 0 => Pi.single 0 1 - Pi.single 2 1 | 1 => Pi.single 1 1 - Pi.single 3 1

@[simp] theorem vecA_zero_apply (s : ZMod 4) : vecA 0 s = if s = 0 ∨ s = 2 then 1 else 0 := by
  have hne := zmod4_ne_table; revert s; refine zmod4_forall ?_ ?_ ?_ ?_ <;> simp [vecA, hne]

@[simp] theorem vecA_one_apply (s : ZMod 4) : vecA 1 s = if s = 1 ∨ s = 3 then 1 else 0 := by
  have hne := zmod4_ne_table; revert s; refine zmod4_forall ?_ ?_ ?_ ?_ <;> simp [vecA, hne]

@[simp] theorem vecB_zero_apply (s : ZMod 4) :
    vecB 0 s = if s = 0 then 1 else if s = 2 then -1 else 0 := by
  have hne := zmod4_ne_table; revert s; refine zmod4_forall ?_ ?_ ?_ ?_ <;> simp [vecB, hne]

@[simp] theorem vecB_one_apply (s : ZMod 4) :
    vecB 1 s = if s = 1 then 1 else if s = 3 then -1 else 0 := by
  have hne := zmod4_ne_table; revert s; refine zmod4_forall ?_ ?_ ?_ ?_ <;> simp [vecB, hne]

/-- The two-dimensional subspace `A = span {e₀ + e₂, e₁ + e₃}` of `ZMod 4 → ℂ`. -/
def subspaceA : Submodule ℂ (ZMod 4 → ℂ) := Submodule.span ℂ {vecA 0, vecA 1}

/-- The two-dimensional subspace `B = span {e₀ - e₂, e₁ - e₃}` of `ZMod 4 → ℂ`. -/
def subspaceB : Submodule ℂ (ZMod 4 → ℂ) := Submodule.span ℂ {vecB 0, vecB 1}

theorem subspaceA_def : subspaceA = Submodule.span ℂ {vecA 0, vecA 1} := by rfl
theorem subspaceB_def : subspaceB = Submodule.span ℂ {vecB 0, vecB 1} := by rfl

/-- `4 × 2` matrix whose columns are `vecA 0` and `vecA 1`. -/
def embedMatA : Matrix (ZMod 4) (Fin 2) ℂ := Matrix.of fun s i ↦ vecA i s

/-- `4 × 2` matrix whose columns are `vecB 0` and `vecB 1`. -/
def embedMatB : Matrix (ZMod 4) (Fin 2) ℂ := Matrix.of fun s i ↦ vecB i s

@[simp] theorem embedMatA_apply (s : ZMod 4) (i : Fin 2) : embedMatA s i = vecA i s := by rfl
@[simp] theorem embedMatB_apply (s : ZMod 4) (i : Fin 2) : embedMatB s i = vecB i s := by rfl

private lemma mem_subspace_iff_exists_mulVec {f : Fin 2 → ZMod 4 → ℂ} {v : ZMod 4 → ℂ} :
    v ∈ Submodule.span ℂ {f 0, f 1} ↔ ∃ u : Fin 2 → ℂ, (Matrix.of fun s i ↦ f i s) *ᵥ u = v := by
  rw [Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨![a, b], ?_⟩, fun ⟨u, h⟩ ↦ ⟨u 0, u 1, ?_⟩⟩ <;>
    (ext s; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congr_fun h s)

/-- Every vector `embedMatA *ᵥ u` belongs to `subspaceA`. -/
theorem embedMatA_mulVec_mem_subspaceA (u : Fin 2 → ℂ) : embedMatA *ᵥ u ∈ subspaceA :=
  mem_subspace_iff_exists_mulVec.mpr ⟨u, rfl⟩

/-- Every vector `embedMatB *ᵥ u` belongs to `subspaceB`. -/
theorem embedMatB_mulVec_mem_subspaceB (u : Fin 2 → ℂ) : embedMatB *ᵥ u ∈ subspaceB :=
  mem_subspace_iff_exists_mulVec.mpr ⟨u, rfl⟩

/-- The `2 × 2` block matrix `A(k)` representing `tiltedMatrix θ k` on `subspaceA`. -/
noncomputable def matrixA (θ : ℝ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.exp (-θ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Complex.exp (Complex.I * (k : ℂ)) * (Real.cosh θ : ℂ)
    | 0, 1 => Complex.exp (Complex.I * (k : ℂ)) * (Real.sinh θ : ℂ)
    | 1, 0 => Complex.exp (-Complex.I * (k : ℂ)) * (Real.sinh θ : ℂ)
    | 1, 1 => Complex.exp (-Complex.I * (k : ℂ)) * (Real.cosh θ : ℂ)

/-- The `2 × 2` block matrix `B(k)` representing `tiltedMatrix θ k` on `subspaceB`. -/
noncomputable def matrixB (θ : ℝ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.exp (-θ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Complex.exp (Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)
    | 0, 1 => Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)
    | 1, 0 => -Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)
    | 1, 1 => Complex.exp (-Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)

@[simp] theorem matrixA_zero_zero (θ k : ℝ) : matrixA θ k 0 0 =
    (Real.exp (-θ) : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) * (Real.cosh θ : ℂ)) := by rfl

@[simp] theorem matrixA_zero_one (θ k : ℝ) : matrixA θ k 0 1 =
    (Real.exp (-θ) : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) * (Real.sinh θ : ℂ)) := by rfl

@[simp] theorem matrixA_one_zero (θ k : ℝ) : matrixA θ k 1 0 =
    (Real.exp (-θ) : ℂ) * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.sinh θ : ℂ)) := by rfl

@[simp] theorem matrixA_one_one (θ k : ℝ) : matrixA θ k 1 1 =
    (Real.exp (-θ) : ℂ) * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.cosh θ : ℂ)) := by rfl

@[simp] theorem matrixB_zero_zero (θ k : ℝ) : matrixB θ k 0 0 =
    (Real.exp (-θ) : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)) := by rfl

@[simp] theorem matrixB_zero_one (θ k : ℝ) : matrixB θ k 0 1 =
    (Real.exp (-θ) : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) := by rfl

@[simp] theorem matrixB_one_zero (θ k : ℝ) : matrixB θ k 1 0 =
    (Real.exp (-θ) : ℂ) * (-Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) := by rfl

@[simp] theorem matrixB_one_one (θ k : ℝ) : matrixB θ k 1 1 =
    (Real.exp (-θ) : ℂ) * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)) := by rfl

private lemma tiltedMatrix_intertwine_aux (θ k : ℝ) :
    (tiltedMatrix θ k * embedMatA = embedMatA * matrixA θ k ∧
      tiltedMatrix θ k * embedMatB = embedMatB * matrixB θ k) ∧
    (embedMatAᵀ * tiltedMatrix θ k = matrixA θ k * embedMatAᵀ ∧
      embedMatBᵀ * tiltedMatrix θ k = matrixB θ k * embedMatBᵀ) := by
  have hval : (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧
      (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hsub :
      (0 - 0 : ZMod 4) = 0 ∧ (1 - 0 : ZMod 4) = 1 ∧ (2 - 0 : ZMod 4) = 2 ∧ (3 - 0 : ZMod 4) = 3 ∧
      (0 - 1 : ZMod 4) = 3 ∧ (1 - 1 : ZMod 4) = 0 ∧ (2 - 1 : ZMod 4) = 1 ∧ (3 - 1 : ZMod 4) = 2 ∧
      (0 - 2 : ZMod 4) = 2 ∧ (1 - 2 : ZMod 4) = 3 ∧ (2 - 2 : ZMod 4) = 0 ∧ (3 - 2 : ZMod 4) = 1 ∧
      (0 - 3 : ZMod 4) = 1 ∧ (1 - 3 : ZMod 4) = 2 ∧ (2 - 3 : ZMod 4) = 3 ∧ (3 - 3 : ZMod 4) = 0 :=
    by decide
  have hne := zmod4_ne_table
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine Matrix.ext (zmod4_forall ?_ ?_ ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
      (rw [Matrix.mul_apply, sum_zmod4, Matrix.mul_apply, Fin.sum_univ_two]
       simp [hval, hsub, hne, mod4Prob_zero, mod4Prob_one, mod4Prob_two, mod4Prob_three]; ring)
  · refine Matrix.ext (zmod4_forall ?_ ?_ ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
      (rw [Matrix.mul_apply, sum_zmod4, Matrix.mul_apply, Fin.sum_univ_two]
       simp [hval, hsub, hne, mod4Prob_zero, mod4Prob_one, mod4Prob_two, mod4Prob_three]; ring)
  · refine Matrix.ext (fin2_forall ?_ ?_) <;> refine zmod4_forall ?_ ?_ ?_ ?_ <;>
      (rw [Matrix.mul_apply, sum_zmod4, Matrix.mul_apply, Fin.sum_univ_two]
       simp [hval, hsub, hne, mod4Prob_zero, mod4Prob_one, mod4Prob_two, mod4Prob_three]; ring)
  · refine Matrix.ext (fin2_forall ?_ ?_) <;> refine zmod4_forall ?_ ?_ ?_ ?_ <;>
      (rw [Matrix.mul_apply, sum_zmod4, Matrix.mul_apply, Fin.sum_univ_two]
       simp [hval, hsub, hne, mod4Prob_zero, mod4Prob_one, mod4Prob_two, mod4Prob_three]; ring)

/-- Right intertwining identity `tiltedMatrix θ k * embedMatA = embedMatA * matrixA θ k`. -/
theorem tiltedMatrix_mul_embedMatA (θ k : ℝ) :
    tiltedMatrix θ k * embedMatA = embedMatA * matrixA θ k := (tiltedMatrix_intertwine_aux θ k).1.1

/-- Right intertwining identity `tiltedMatrix θ k * embedMatB = embedMatB * matrixB θ k`. -/
theorem tiltedMatrix_mul_embedMatB (θ k : ℝ) :
    tiltedMatrix θ k * embedMatB = embedMatB * matrixB θ k := (tiltedMatrix_intertwine_aux θ k).1.2

/-- Left intertwining identity `embedMatAᵀ * tiltedMatrix θ k = matrixA θ k * embedMatAᵀ`. -/
theorem embedMatA_transpose_mul_tiltedMatrix (θ k : ℝ) :
    embedMatAᵀ * tiltedMatrix θ k = matrixA θ k * embedMatAᵀ :=
  (tiltedMatrix_intertwine_aux θ k).2.1

/-- Left intertwining identity `embedMatBᵀ * tiltedMatrix θ k = matrixB θ k * embedMatBᵀ`. -/
theorem embedMatB_transpose_mul_tiltedMatrix (θ k : ℝ) :
    embedMatBᵀ * tiltedMatrix θ k = matrixB θ k * embedMatBᵀ :=
  (tiltedMatrix_intertwine_aux θ k).2.2

/-- `subspaceA` is invariant under right column-vector multiplication by `tiltedMatrix θ k`. -/
theorem subspaceA_invariant_mulVec (θ k : ℝ) {v : ZMod 4 → ℂ} (hv : v ∈ subspaceA) :
    tiltedMatrix θ k *ᵥ v ∈ subspaceA := by
  obtain ⟨u, rfl⟩ := mem_subspace_iff_exists_mulVec.mp hv
  change tiltedMatrix θ k *ᵥ (embedMatA *ᵥ u) ∈ subspaceA
  rw [Matrix.mulVec_mulVec, tiltedMatrix_mul_embedMatA, ← Matrix.mulVec_mulVec]
  exact embedMatA_mulVec_mem_subspaceA _

/-- `subspaceB` is invariant under right column-vector multiplication by `tiltedMatrix θ k`. -/
theorem subspaceB_invariant_mulVec (θ k : ℝ) {v : ZMod 4 → ℂ} (hv : v ∈ subspaceB) :
    tiltedMatrix θ k *ᵥ v ∈ subspaceB := by
  obtain ⟨u, rfl⟩ := mem_subspace_iff_exists_mulVec.mp hv
  change tiltedMatrix θ k *ᵥ (embedMatB *ᵥ u) ∈ subspaceB
  rw [Matrix.mulVec_mulVec, tiltedMatrix_mul_embedMatB, ← Matrix.mulVec_mulVec]
  exact embedMatB_mulVec_mem_subspaceB _

/-- `subspaceA` is invariant under left row-vector multiplication by `tiltedMatrix θ k`. -/
theorem subspaceA_invariant_vecMul (θ k : ℝ) {v : ZMod 4 → ℂ} (hv : v ∈ subspaceA) :
    v ᵥ* tiltedMatrix θ k ∈ subspaceA := by
  obtain ⟨u, rfl⟩ := mem_subspace_iff_exists_mulVec.mp hv
  change (embedMatA *ᵥ u) ᵥ* tiltedMatrix θ k ∈ subspaceA
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, embedMatA_transpose_mul_tiltedMatrix,
    ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  exact embedMatA_mulVec_mem_subspaceA _

/-- `subspaceB` is invariant under left row-vector multiplication by `tiltedMatrix θ k`. -/
theorem subspaceB_invariant_vecMul (θ k : ℝ) {v : ZMod 4 → ℂ} (hv : v ∈ subspaceB) :
    v ᵥ* tiltedMatrix θ k ∈ subspaceB := by
  obtain ⟨u, rfl⟩ := mem_subspace_iff_exists_mulVec.mp hv
  change (embedMatB *ᵥ u) ᵥ* tiltedMatrix θ k ∈ subspaceB
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, embedMatB_transpose_mul_tiltedMatrix,
    ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  exact embedMatB_mulVec_mem_subspaceB _

/-- Orthogonality and norm-2 Gram relation `embedMatAᵀ * embedMatA = 2 • 1`. -/
@[simp] theorem embedMatA_transpose_mul_self :
    embedMatAᵀ * embedMatA = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
    (rw [Matrix.mul_apply, sum_zmod4]; simp [zmod4_ne_table, one_add_one_eq_two])

/-- Orthogonality and norm-2 Gram relation `embedMatBᵀ * embedMatB = 2 • 1`. -/
@[simp] theorem embedMatB_transpose_mul_self :
    embedMatBᵀ * embedMatB = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
    (rw [Matrix.mul_apply, sum_zmod4]; simp [zmod4_ne_table, one_add_one_eq_two])

/-- Mutual orthogonality `embedMatAᵀ * embedMatB = 0`. -/
@[simp] theorem embedMatA_transpose_mul_embedMatB :
    embedMatAᵀ * embedMatB = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
    (rw [Matrix.mul_apply, sum_zmod4]; simp [zmod4_ne_table])

/-- Mutual orthogonality `embedMatBᵀ * embedMatA = 0`. -/
@[simp] theorem embedMatB_transpose_mul_embedMatA :
    embedMatBᵀ * embedMatA = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
    (rw [Matrix.mul_apply, sum_zmod4]; simp [zmod4_ne_table])

/-- Resolution of the identity `(1 / 2) • (embedMatA * embedMatAᵀ + embedMatB * embedMatBᵀ) = 1`. -/
theorem embedMat_proj_sum_eq_one :
    ((1 : ℂ) / 2) • (embedMatA * embedMatAᵀ + embedMatB * embedMatBᵀ) =
      (1 : Matrix (ZMod 4) (ZMod 4) ℂ) := by
  refine Matrix.ext (zmod4_forall ?_ ?_ ?_ ?_) <;> refine zmod4_forall ?_ ?_ ?_ ?_ <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, zmod4_ne_table]

/-- Exact block-power decomposition expressing `(tiltedMatrix θ k) ^ n` via `(matrixA θ k) ^ n`
and `(matrixB θ k) ^ n` for every `n : ℕ`. -/
theorem tiltedMatrix_pow_eq_block_sum (θ k : ℝ) (n : ℕ) :
    (tiltedMatrix θ k) ^ n =
      ((1 : ℂ) / 2) •
        (embedMatA * (matrixA θ k) ^ n * embedMatAᵀ +
          embedMatB * (matrixB θ k) ^ n * embedMatBᵀ) := by
  induction n with
  | zero => simp only [pow_zero, Matrix.mul_one]; exact embedMat_proj_sum_eq_one.symm
  | succ n ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.add_mul]
    have hA : embedMatA * (matrixA θ k) ^ n * embedMatAᵀ * tiltedMatrix θ k =
        embedMatA * (matrixA θ k) ^ (n + 1) * embedMatAᵀ := by
      rw [Matrix.mul_assoc (embedMatA * _), embedMatA_transpose_mul_tiltedMatrix,
        ← Matrix.mul_assoc, Matrix.mul_assoc embedMatA, ← pow_succ]
    have hB : embedMatB * (matrixB θ k) ^ n * embedMatBᵀ * tiltedMatrix θ k =
        embedMatB * (matrixB θ k) ^ (n + 1) * embedMatBᵀ := by
      rw [Matrix.mul_assoc (embedMatB * _), embedMatB_transpose_mul_tiltedMatrix,
        ← Matrix.mul_assoc, Matrix.mul_assoc embedMatB, ← pow_succ]
    rw [hA, hB]

/-- Upper-half-plane square root `√c` for `c : ℝ`, equal to `Real.sqrt c` when `0 ≤ c` and
`i * Real.sqrt (-c)` when `c < 0`. -/
noncomputable def upperSqrt (c : ℝ) : ℂ :=
  if 0 ≤ c then (Real.sqrt c : ℂ) else Complex.I * (Real.sqrt (-c) : ℂ)

theorem upperSqrt_def (c : ℝ) :
    upperSqrt c = if 0 ≤ c then (Real.sqrt c : ℂ) else Complex.I * (Real.sqrt (-c) : ℂ) := by rfl

/-- Squaring `upperSqrt c` recovers `(c : ℂ)` for every real `c`. -/
@[simp] theorem upperSqrt_sq (c : ℝ) : upperSqrt c ^ 2 = (c : ℂ) := by
  rw [upperSqrt_def]; split_ifs with hc
  · exact_mod_cast Real.sq_sqrt hc
  · push Not at hc; rw [mul_pow, Complex.I_sq]
    have hsq : ((Real.sqrt (-c) : ℝ) : ℂ) ^ 2 = ((-c : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by linarith)
    rw [hsq]; push_cast; ring

/-- `upperSqrt c` vanishes if and only if `c = 0`. -/
@[simp] theorem upperSqrt_eq_zero_iff (c : ℝ) : upperSqrt c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [upperSqrt_def]⟩
  have hsq := congr_arg (· ^ 2) h; rw [upperSqrt_sq, zero_pow two_ne_zero] at hsq
  exact Complex.ofReal_injective hsq

/-- Norm of `upperSqrt c` equals `Real.sqrt |c|`. -/
@[simp] theorem norm_upperSqrt (c : ℝ) : ‖upperSqrt c‖ = Real.sqrt |c| := by
  rw [upperSqrt_def]; split_ifs with hc
  · rw [abs_of_nonneg hc, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c)]
  · push Not at hc; rw [abs_of_neg hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg (-c))]

/-- `upperSqrt` is continuous on `ℝ`. -/
theorem continuous_upperSqrt : Continuous upperSqrt := by
  have heq : upperSqrt = fun c : ℝ ↦
      if c ≤ 0 then Complex.I * (Real.sqrt (-c) : ℂ) else (Real.sqrt c : ℂ) := by
    ext c; rw [upperSqrt_def]; by_cases h0 : c = 0
    · subst h0; simp
    · by_cases hc : 0 ≤ c
      · simp [hc, show ¬ c ≤ 0 from fun h ↦ h0 (le_antisymm h hc)]
      · simp [hc, le_of_not_ge hc]
  rw [heq]
  exact continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun c hc ↦ by subst hc; simp)

/-- Eigenvalues `λ_{A, 0}(k)` and `λ_{A, 1}(k)` of `matrixA θ k` (corresponding to `j = 1, 2`). -/
noncomputable def eigenvalA (θ k : ℝ) (j : Fin 2) : ℂ :=
  (Real.exp (-θ) : ℂ) * ((Real.cos k * Real.cosh θ : ℂ) +
    (if j = 0 then 1 else -1) * upperSqrt (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1))

/-- Eigenvalues `λ_{B, 0}(k)` and `λ_{B, 1}(k)` of `matrixB θ k` (corresponding to `j = 1, 2`). -/
noncomputable def eigenvalB (θ k : ℝ) (j : Fin 2) : ℂ :=
  (Real.exp (-θ) : ℂ) * ((Real.cos k * Real.cos θ : ℂ) +
    (if j = 0 then 1 else -1) * upperSqrt (Real.cos k ^ 2 * Real.cos θ ^ 2 - 1))

theorem eigenvalA_def (θ k : ℝ) (j : Fin 2) :
    eigenvalA θ k j = (Real.exp (-θ) : ℂ) * ((Real.cos k * Real.cosh θ : ℂ) +
      (if j = 0 then 1 else -1) * upperSqrt (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1)) := by rfl

theorem eigenvalB_def (θ k : ℝ) (j : Fin 2) :
    eigenvalB θ k j = (Real.exp (-θ) : ℂ) * ((Real.cos k * Real.cos θ : ℂ) +
      (if j = 0 then 1 else -1) * upperSqrt (Real.cos k ^ 2 * Real.cos θ ^ 2 - 1)) := by rfl

private lemma exp_I_add_neg (k : ℝ) :
    Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-Complex.I * (k : ℂ)) =
      2 * (Real.cos k : ℂ) := by
  have he1 : Complex.exp (Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he2 : Complex.exp (-Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) - (Real.sin k : ℂ) * Complex.I := by
    have hrew : -Complex.I * (k : ℂ) = (-(k : ℂ)) * Complex.I := by ring
    rw [hrew, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]; ring
  rw [he1, he2]; ring

/-- Sum of the two eigenvalues of `matrixA θ k` equals its trace. -/
theorem eigenvalA_add (θ k : ℝ) :
    eigenvalA θ k 0 + eigenvalA θ k 1 = matrixA θ k 0 0 + matrixA θ k 1 1 := by
  rw [eigenvalA_def, eigenvalA_def, matrixA_zero_zero, matrixA_one_one]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  linear_combination -(Real.exp (-θ) : ℂ) * (Real.cosh θ : ℂ) * exp_I_add_neg k

/-- Sum of the two eigenvalues of `matrixB θ k` equals its trace. -/
theorem eigenvalB_add (θ k : ℝ) :
    eigenvalB θ k 0 + eigenvalB θ k 1 = matrixB θ k 0 0 + matrixB θ k 1 1 := by
  rw [eigenvalB_def, eigenvalB_def, matrixB_zero_zero, matrixB_one_one]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  linear_combination -(Real.exp (-θ) : ℂ) * (Real.cos θ : ℂ) * exp_I_add_neg k

/-- Product of the two eigenvalues of `matrixA θ k` equals `Matrix.det (matrixA θ k)`. -/
theorem eigenvalA_mul (θ k : ℝ) : eigenvalA θ k 0 * eigenvalA θ k 1 = Matrix.det (matrixA θ k) := by
  rw [eigenvalA_def, eigenvalA_def, Matrix.det_fin_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, matrixA_zero_zero, matrixA_zero_one,
    matrixA_one_zero, matrixA_one_one]
  have hsq := upperSqrt_sq (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1)
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_one] at hsq
  have hexp : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hhyp : (Real.cosh θ : ℂ) ^ 2 - (Real.sinh θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq θ
  linear_combination
    -(Real.exp (-θ) : ℂ) ^ 2 * hsq -
      (Real.exp (-θ) : ℂ) ^ 2 * ((Real.cosh θ : ℂ) ^ 2 - (Real.sinh θ : ℂ) ^ 2) * hexp -
      (Real.exp (-θ) : ℂ) ^ 2 * hhyp

/-- Product of the two eigenvalues of `matrixB θ k` equals `Matrix.det (matrixB θ k)`. -/
theorem eigenvalB_mul (θ k : ℝ) : eigenvalB θ k 0 * eigenvalB θ k 1 = Matrix.det (matrixB θ k) := by
  rw [eigenvalB_def, eigenvalB_def, Matrix.det_fin_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, matrixB_zero_zero, matrixB_zero_one,
    matrixB_one_zero, matrixB_one_one]
  have hsq := upperSqrt_sq (Real.cos k ^ 2 * Real.cos θ ^ 2 - 1)
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_one] at hsq
  have hexp : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  linear_combination
    -(Real.exp (-θ) : ℂ) ^ 2 * hsq -
      (Real.exp (-θ) : ℂ) ^ 2 * ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * hexp -
      (Real.exp (-θ) : ℂ) ^ 2 * htrig

/-- Each `eigenvalA θ k j` satisfies the characteristic equation of `matrixA θ k`. -/
@[simp] theorem det_matrixA_sub_eigenvalA (θ k : ℝ) (j : Fin 2) :
    Matrix.det (matrixA θ k - eigenvalA θ k j • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  have htr := eigenvalA_add θ k; have hdet := eigenvalA_mul θ k
  rw [Matrix.det_fin_two] at hdet ⊢
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, sub_zero]
  revert j; refine fin2_forall ?_ ?_
  · linear_combination eigenvalA θ k 0 * htr - hdet
  · linear_combination eigenvalA θ k 1 * htr - hdet

/-- Each `eigenvalB θ k j` satisfies the characteristic equation of `matrixB θ k`. -/
@[simp] theorem det_matrixB_sub_eigenvalB (θ k : ℝ) (j : Fin 2) :
    Matrix.det (matrixB θ k - eigenvalB θ k j • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  have htr := eigenvalB_add θ k; have hdet := eigenvalB_mul θ k
  rw [Matrix.det_fin_two] at hdet ⊢
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, sub_zero]
  revert j; refine fin2_forall ?_ ?_
  · linear_combination eigenvalB θ k 0 * htr - hdet
  · linear_combination eigenvalB θ k 1 * htr - hdet

private def zmod4EquivSumFin2 : ZMod 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun s := match s.val with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | _ => Sum.inr 1
  invFun x := match x with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
  left_inv := zmod4_forall (by decide) (by decide) (by decide) (by decide)
  right_inv x := by rcases x with i | i <;> revert i <;> exact fin2_forall (by decide) (by decide)

private lemma embed_gram_mul {E₁ E₂ : Matrix (ZMod 4) (Fin 2) ℂ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) : ∑ s : ZMod 4, E₁ s i * (E₂ * M) s j = ((E₁ᵀ * E₂) * M) i j := by
  change (E₁ᵀ * (E₂ * M)) i j = ((E₁ᵀ * E₂) * M) i j; rw [Matrix.mul_assoc]

/-- Characteristic determinant factorization of `tiltedMatrix θ k` into the `2 × 2` blocks
`matrixA θ k` and `matrixB θ k`. -/
theorem det_tiltedMatrix_sub_smul (θ k : ℝ) (μ : ℂ) :
    Matrix.det (tiltedMatrix θ k - μ • (1 : Matrix (ZMod 4) (ZMod 4) ℂ)) =
      Matrix.det (matrixA θ k - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        Matrix.det (matrixB θ k - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let e := zmod4EquivSumFin2
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let I₄ : Matrix (ZMod 4) (ZMod 4) ℂ := 1
  let colM : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ →
      Matrix (ZMod 4) (Fin 2 ⊕ Fin 2) ℂ := fun A B ↦
    Matrix.of fun s x ↦ match x with
      | Sum.inl j => (embedMatA * A) s j
      | Sum.inr j => (embedMatB * B) s j
  let R := colM I₂ I₂
  let L : Matrix (Fin 2 ⊕ Fin 2) (ZMod 4) ℂ := ((1 : ℂ) / 2) • Rᵀ
  have hL_mul : ∀ A B, L * colM A B = Matrix.fromBlocks A 0 0 B := by
    intro A B; dsimp only [L]; rw [Matrix.smul_mul]; ext x y
    change ((1 : ℂ) / 2) * ∑ s : ZMod 4, R s x * colM A B s y = Matrix.fromBlocks A 0 0 B x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [R, colM, I₂, -embedMatA_apply, -embedMatB_apply, embed_gram_mul]
  have hA : (tiltedMatrix θ k - μ • I₄) * embedMatA = embedMatA * (matrixA θ k - μ • I₂) := by
    simp [I₄, I₂, Matrix.sub_mul, Matrix.mul_sub, tiltedMatrix_mul_embedMatA]
  have hB : (tiltedMatrix θ k - μ • I₄) * embedMatB = embedMatB * (matrixB θ k - μ • I₂) := by
    simp [I₄, I₂, Matrix.sub_mul, Matrix.mul_sub, tiltedMatrix_mul_embedMatB]
  have hMR : (tiltedMatrix θ k - μ • I₄) * R =
      colM (matrixA θ k - μ • I₂) (matrixB θ k - μ • I₂) := by
    ext s x; rcases x with j | j
    · change ∑ t : ZMod 4, (tiltedMatrix θ k - μ • I₄) s t * R t (Sum.inl j) =
        (embedMatA * (matrixA θ k - μ • I₂)) s j
      simp only [R, colM, I₂, Matrix.mul_one, Matrix.of_apply, ← hA]; rfl
    · change ∑ t : ZMod 4, (tiltedMatrix θ k - μ • I₄) s t * R t (Sum.inr j) =
        (embedMatB * (matrixB θ k - μ • I₂)) s j
      simp only [R, colM, I₂, Matrix.mul_one, Matrix.of_apply, ← hB]; rfl
  let R₀ := R.submatrix e.symm id
  let L₀ := L.submatrix id e.symm
  let M₀ := (tiltedMatrix θ k - μ • I₄).submatrix e.symm e.symm
  have hLR : L₀ * R₀ = 1 := by
    rw [← Matrix.submatrix_mul L R id e.symm id e.symm.bijective, hL_mul I₂ I₂]
    simp [I₂, Matrix.fromBlocks_one]
  have hconj : L₀ * M₀ * R₀ =
      Matrix.fromBlocks (matrixA θ k - μ • I₂) 0 0 (matrixB θ k - μ • I₂) := by
    rw [Matrix.mul_assoc,
      ← Matrix.submatrix_mul (tiltedMatrix θ k - μ • I₄) R e.symm e.symm id e.symm.bijective,
      ← Matrix.submatrix_mul L ((tiltedMatrix θ k - μ • I₄) * R) id e.symm id e.symm.bijective,
      hMR, hL_mul]
    rfl
  have hdet_LR : Matrix.det L₀ * Matrix.det R₀ = 1 := by rw [← Matrix.det_mul, hLR, Matrix.det_one]
  have hdet_conj := congr_arg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at hdet_conj
  have hdet_re : Matrix.det (tiltedMatrix θ k - μ • I₄) = Matrix.det M₀ :=
    (Matrix.det_reindex_self e (tiltedMatrix θ k - μ • I₄)).symm
  change Matrix.det (tiltedMatrix θ k - μ • I₄) =
    Matrix.det (matrixA θ k - μ • I₂) * Matrix.det (matrixB θ k - μ • I₂)
  rw [hdet_re]; linear_combination hdet_conj - Matrix.det M₀ * hdet_LR

/-! ### Explicit `2 × 2` eigenbases, diagonalizability, and Jordan-block counterexample -/

private noncomputable def eigMat2x2 (M : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if M 0 1 ≠ 0 then
    Matrix.of fun i j : Fin 2 ↦ match i with | 0 => M 0 1 | 1 => d j - M 0 0
  else if M 0 0 = d 0 then 1
  else Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

private noncomputable def eigMat2x2Inv (M : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.det (eigMat2x2 M d))⁻¹ • Matrix.adjugate (eigMat2x2 M d)

private lemma eigMat2x2_intertwine {M : Matrix (Fin 2) (Fin 2) ℂ} {d : Fin 2 → ℂ}
    (htr : d 0 + d 1 = M 0 0 + M 1 1) (hdet : d 0 * d 1 = Matrix.det M)
    (hoff : M 0 1 = 0 → M 1 0 = 0) :
    M * eigMat2x2 M d = eigMat2x2 M d * Matrix.diagonal d := by
  rw [Matrix.det_fin_two] at hdet; dsimp only [eigMat2x2]; split_ifs with h01 h00
  · refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_zero, add_zero]
      linear_combination -d 0 * htr + hdet
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
        ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_zero, zero_add]
      linear_combination -d 1 * htr + hdet
  · push Not at h01
    have h10 := hoff h01; have h11 : M 1 1 = d 1 := by linear_combination -htr - h00
    rw [Matrix.mul_one, Matrix.one_mul]
    refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
      simp [h00, h11, h01, h10]
  · push Not at h01
    have h10 := hoff h01
    have hprod : (M 0 0 - d 0) * (M 0 0 - d 1) = 0 := by
      rw [h01, zero_mul, sub_zero] at hdet; linear_combination -M 0 0 * htr + hdet
    have hd1 : M 0 0 = d 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h00))
    have hd0 : M 1 1 = d 0 := by linear_combination -htr - hd1
    refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hd1, hd0, h01, h10]

private lemma det_eigMat2x2_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} {d : Fin 2 → ℂ}
    (hdiag : M 0 1 = 0 ∨ d 0 ≠ d 1) : Matrix.det (eigMat2x2 M d) ≠ 0 := by
  dsimp only [eigMat2x2]; split_ifs with h01 h00
  · have hd : d 0 ≠ d 1 := hdiag.resolve_left h01
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]
    have hsub : M 0 1 * (d 1 - M 0 0) - M 0 1 * (d 0 - M 0 0) = M 0 1 * (d 1 - d 0) := by ring
    rw [hsub]; exact mul_ne_zero h01 (sub_ne_zero.mpr hd.symm)
  · simp
  · rw [Matrix.det_fin_two]; norm_num

private lemma eigMat2x2_mul_inv {M : Matrix (Fin 2) (Fin 2) ℂ} {d : Fin 2 → ℂ}
    (hdetP : Matrix.det (eigMat2x2 M d) ≠ 0) :
    eigMat2x2 M d * eigMat2x2Inv M d = 1 ∧ eigMat2x2Inv M d * eigMat2x2 M d = 1 := by
  dsimp only [eigMat2x2Inv]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_adjugate, Matrix.adjugate_mul,
    smul_smul, inv_mul_cancel₀ hdetP, one_smul]
  exact ⟨rfl, rfl⟩

private lemma eigMat2x2Inv_intertwine {M : Matrix (Fin 2) (Fin 2) ℂ} {d : Fin 2 → ℂ}
    (htr : d 0 + d 1 = M 0 0 + M 1 1) (hdet : d 0 * d 1 = Matrix.det M)
    (hoff : M 0 1 = 0 → M 1 0 = 0) (hdiag : M 0 1 = 0 ∨ d 0 ≠ d 1) :
    eigMat2x2Inv M d * M = Matrix.diagonal d * eigMat2x2Inv M d := by
  obtain ⟨hR, hL⟩ := eigMat2x2_mul_inv (det_eigMat2x2_ne_zero hdiag)
  calc
    eigMat2x2Inv M d * M = eigMat2x2Inv M d * (M * eigMat2x2 M d) * eigMat2x2Inv M d := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_one]
    _ = (eigMat2x2Inv M d * eigMat2x2 M d) * Matrix.diagonal d * eigMat2x2Inv M d := by
      rw [eigMat2x2_intertwine htr hdet hoff, ← Matrix.mul_assoc]
    _ = Matrix.diagonal d * eigMat2x2Inv M d := by rw [hL, Matrix.one_mul]

private lemma pow_eq_eigMat2x2_conj {M : Matrix (Fin 2) (Fin 2) ℂ} {d : Fin 2 → ℂ}
    (htr : d 0 + d 1 = M 0 0 + M 1 1) (hdet : d 0 * d 1 = Matrix.det M)
    (hoff : M 0 1 = 0 → M 1 0 = 0) (hdiag : M 0 1 = 0 ∨ d 0 ≠ d 1) (n : ℕ) :
    M ^ n = eigMat2x2 M d * Matrix.diagonal (fun j ↦ d j ^ n) * eigMat2x2Inv M d := by
  obtain ⟨hR, _⟩ := eigMat2x2_mul_inv (det_eigMat2x2_ne_zero hdiag)
  induction n with
  | zero => simp [hR]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.mul_assoc (eigMat2x2 M d * _),
      eigMat2x2Inv_intertwine htr hdet hoff hdiag, ← Matrix.mul_assoc,
      Matrix.mul_assoc (eigMat2x2 M d), Matrix.diagonal_mul_diagonal]
    rfl

private lemma matrixB_off_zero (θ k : ℝ) (h01 : matrixB θ k 0 1 = 0) : matrixB θ k 1 0 = 0 := by
  rw [matrixB_zero_one] at h01
  have hexp : (Real.exp (-θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have h1 := (mul_eq_zero.mp h01).resolve_left hexp
  have hsin : (Real.sin θ : ℂ) = 0 := (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
  simp [hsin]

private lemma matrixA_off_zero (θ k : ℝ) (h01 : matrixA θ k 0 1 = 0) : matrixA θ k 1 0 = 0 := by
  rw [matrixA_zero_one] at h01
  have hexp : (Real.exp (-θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have h1 := (mul_eq_zero.mp h01).resolve_left hexp
  have hsinh : (Real.sinh θ : ℂ) = 0 := (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
  simp [hsinh]

private lemma matrixB_diag_cond (θ k : ℝ) :
    matrixB θ k 0 1 = 0 ∨ eigenvalB θ k 0 ≠ eigenvalB θ k 1 := by
  by_cases hsin : Real.sin θ = 0
  · exact Or.inl (by simp [hsin])
  · right; intro heq
    have hlt : Real.cos k ^ 2 * Real.cos θ ^ 2 - 1 < 0 := by
      nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
    have hdiff : eigenvalB θ k 0 - eigenvalB θ k 1 =
        2 * (Real.exp (-θ) : ℂ) * upperSqrt (Real.cos k ^ 2 * Real.cos θ ^ 2 - 1) := by
      rw [eigenvalB_def, eigenvalB_def]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; ring
    rw [heq, sub_self] at hdiff
    have hexp : (2 : ℂ) * (Real.exp (-θ) : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    exact hlt.ne (upperSqrt_eq_zero_iff _ |>.mp ((mul_eq_zero.mp hdiff.symm).resolve_left hexp))

private lemma matrixA_diag_cond {θ k : ℝ}
    (h : θ = 0 ∨ Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1) :
    matrixA θ k 0 1 = 0 ∨ eigenvalA θ k 0 ≠ eigenvalA θ k 1 := by
  rcases h with rfl | hne
  · exact Or.inl (by simp)
  · right; intro heq
    have hdiff : eigenvalA θ k 0 - eigenvalA θ k 1 =
        2 * (Real.exp (-θ) : ℂ) * upperSqrt (Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1) := by
      rw [eigenvalA_def, eigenvalA_def]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; ring
    rw [heq, sub_self] at hdiff
    have hexp : (2 : ℂ) * (Real.exp (-θ) : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    have hzero := upperSqrt_eq_zero_iff _ |>.mp ((mul_eq_zero.mp hdiff.symm).resolve_left hexp)
    exact hne (by linarith)

/-- Explicit `2 × 2` right-eigenvector matrix for `matrixA θ k`. -/
noncomputable def eigBasisA (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  eigMat2x2 (matrixA θ k) (eigenvalA θ k)

/-- Explicit `2 × 2` left-eigenvector matrix `(det P)⁻¹ • adjugate P` for `matrixA θ k`. -/
noncomputable def eigBasisAInv (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  eigMat2x2Inv (matrixA θ k) (eigenvalA θ k)

/-- Explicit `2 × 2` right-eigenvector matrix for `matrixB θ k`. -/
noncomputable def eigBasisB (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  eigMat2x2 (matrixB θ k) (eigenvalB θ k)

/-- Explicit `2 × 2` inverse eigenbasis matrix `(det P)⁻¹ • adjugate P` for `matrixB θ k`. -/
noncomputable def eigBasisBInv (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  eigMat2x2Inv (matrixB θ k) (eigenvalB θ k)

theorem eigBasisAInv_def (θ k : ℝ) :
    eigBasisAInv θ k = (Matrix.det (eigBasisA θ k))⁻¹ • Matrix.adjugate (eigBasisA θ k) := by rfl

theorem eigBasisBInv_def (θ k : ℝ) :
    eigBasisBInv θ k = (Matrix.det (eigBasisB θ k))⁻¹ • Matrix.adjugate (eigBasisB θ k) := by rfl

/-- Right eigenbasis identity for `matrixB θ k`. -/
theorem matrixB_mul_eigBasisB (θ k : ℝ) :
    matrixB θ k * eigBasisB θ k = eigBasisB θ k * Matrix.diagonal (eigenvalB θ k) :=
  eigMat2x2_intertwine (eigenvalB_add θ k) (eigenvalB_mul θ k) (matrixB_off_zero θ k)

/-- Left eigenbasis identity for `matrixB θ k`. -/
theorem eigBasisBInv_mul_matrixB (θ k : ℝ) :
    eigBasisBInv θ k * matrixB θ k = Matrix.diagonal (eigenvalB θ k) * eigBasisBInv θ k :=
  eigMat2x2Inv_intertwine (eigenvalB_add θ k) (eigenvalB_mul θ k)
    (matrixB_off_zero θ k) (matrixB_diag_cond θ k)

/-- Spectral power factorization of `(matrixB θ k) ^ n` for all `θ, k : ℝ`. -/
theorem matrixB_pow_eq_eigBasisB_conj (θ k : ℝ) (n : ℕ) :
    (matrixB θ k) ^ n =
      eigBasisB θ k * Matrix.diagonal (fun j ↦ eigenvalB θ k j ^ n) * eigBasisBInv θ k :=
  pow_eq_eigMat2x2_conj (eigenvalB_add θ k) (eigenvalB_mul θ k)
    (matrixB_off_zero θ k) (matrixB_diag_cond θ k) n

/-- Right eigenbasis identity for `matrixA θ k`. -/
theorem matrixA_mul_eigBasisA (θ k : ℝ) :
    matrixA θ k * eigBasisA θ k = eigBasisA θ k * Matrix.diagonal (eigenvalA θ k) :=
  eigMat2x2_intertwine (eigenvalA_add θ k) (eigenvalA_mul θ k) (matrixA_off_zero θ k)

/-- Left eigenbasis identity for `matrixA θ k` whenever `θ = 0` or `cos² k cosh² θ ≠ 1`. -/
theorem eigBasisAInv_mul_matrixA {θ k : ℝ}
    (h : θ = 0 ∨ Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1) :
    eigBasisAInv θ k * matrixA θ k = Matrix.diagonal (eigenvalA θ k) * eigBasisAInv θ k :=
  eigMat2x2Inv_intertwine (eigenvalA_add θ k) (eigenvalA_mul θ k)
    (matrixA_off_zero θ k) (matrixA_diag_cond h)

/-- Spectral power factorization of `(matrixA θ k) ^ n` whenever `θ = 0` or `cos² k cosh² θ ≠ 1`. -/
theorem matrixA_pow_eq_eigBasisA_conj {θ k : ℝ}
    (h : θ = 0 ∨ Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1) (n : ℕ) :
    (matrixA θ k) ^ n =
      eigBasisA θ k * Matrix.diagonal (fun j ↦ eigenvalA θ k j ^ n) * eigBasisAInv θ k :=
  pow_eq_eigMat2x2_conj (eigenvalA_add θ k) (eigenvalA_mul θ k)
    (matrixA_off_zero θ k) (matrixA_diag_cond h) n

/-- Explicit formula for `eigBasisB θ k` when `sin θ ≠ 0`. -/
theorem eigBasisB_of_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    eigBasisB θ k = Matrix.of fun i j : Fin 2 ↦
      match i with | 0 => matrixB θ k 0 1 | 1 => eigenvalB θ k j - matrixB θ k 0 0 := by
  have hb01 : matrixB θ k 0 1 ≠ 0 := by
    rw [matrixB_zero_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hsin))
  dsimp [eigBasisB, eigMat2x2]; exact ite_eq_left_iff.mpr fun h ↦ absurd hb01 h

/-- Explicit formula for `eigBasisB θ k` when `sin θ = 0`. -/
theorem eigBasisB_of_sin_eq_zero {θ : ℝ} (hsin : Real.sin θ = 0) (k : ℝ) :
    eigBasisB θ k = if matrixB θ k 0 0 = eigenvalB θ k 0 then 1
      else Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by
  have hb01 : matrixB θ k 0 1 = 0 := by simp [hsin]
  dsimp [eigBasisB, eigMat2x2]; exact ite_eq_right_iff.mpr fun h ↦ absurd hb01 h

/-- Explicit formula for `eigBasisA θ k` when `θ ≠ 0`. -/
theorem eigBasisA_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) :
    eigBasisA θ k = Matrix.of fun i j : Fin 2 ↦
      match i with | 0 => matrixA θ k 0 1 | 1 => eigenvalA θ k j - matrixA θ k 0 0 := by
  have hsinh : Real.sinh θ ≠ 0 := by
    rcases lt_or_gt_of_ne hθ with h | h
    · have hp : 0 < Real.sinh (-θ) := sinh_pos_of_pos (neg_pos.mpr h)
      rw [Real.sinh_neg] at hp; exact (neg_pos.mp hp).ne
    · exact (sinh_pos_of_pos h).ne'
  have ha01 : matrixA θ k 0 1 ≠ 0 := by
    rw [matrixA_zero_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hsinh))
  dsimp [eigBasisA, eigMat2x2]; exact ite_eq_left_iff.mpr fun h ↦ absurd ha01 h

/-- Explicit formula for `eigBasisA 0 k`. -/
theorem eigBasisA_zero (k : ℝ) :
    eigBasisA 0 k = if matrixA 0 k 0 0 = eigenvalA 0 k 0 then 1
      else Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by
  have ha01 : matrixA 0 k 0 1 = 0 := by simp
  dsimp [eigBasisA, eigMat2x2]; exact ite_eq_right_iff.mpr fun h ↦ absurd ha01 h

/-- For every angle `θ` and wavenumber `k`, `matrixB θ k` is conjugate over `ℂ` to
`Matrix.diagonal (eigenvalB θ k)`. -/
theorem exists_isDiag_conj_matrixB (θ k : ℝ) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * matrixB θ k * (P : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (eigenvalB θ k) := by
  obtain ⟨hR, hL⟩ := eigMat2x2_mul_inv (det_eigMat2x2_ne_zero (matrixB_diag_cond θ k))
  have hL' : eigBasisBInv θ k * eigBasisB θ k = 1 := hL
  refine ⟨⟨eigBasisB θ k, eigBasisBInv θ k, hR, hL'⟩, ?_⟩
  change eigBasisBInv θ k * matrixB θ k * eigBasisB θ k = Matrix.diagonal (eigenvalB θ k)
  rw [Matrix.mul_assoc, matrixB_mul_eigBasisB, ← Matrix.mul_assoc, hL', Matrix.one_mul]

/-- Whenever `cos² k cosh² θ ≠ 1`, `matrixA θ k` is conjugate over `ℂ` to
`Matrix.diagonal (eigenvalA θ k)`. -/
theorem exists_isDiag_conj_matrixA {θ k : ℝ} (h : Real.cos k ^ 2 * Real.cosh θ ^ 2 ≠ 1) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * matrixA θ k * (P : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (eigenvalA θ k) := by
  obtain ⟨hR, hL⟩ := eigMat2x2_mul_inv (det_eigMat2x2_ne_zero (matrixA_diag_cond (Or.inr h)))
  have hL' : eigBasisAInv θ k * eigBasisA θ k = 1 := hL
  refine ⟨⟨eigBasisA θ k, eigBasisAInv θ k, hR, hL'⟩, ?_⟩
  change eigBasisAInv θ k * matrixA θ k * eigBasisA θ k = Matrix.diagonal (eigenvalA θ k)
  rw [Matrix.mul_assoc, matrixA_mul_eigBasisA, ← Matrix.mul_assoc, hL', Matrix.one_mul]

/-- Critical-wavenumber counterexample for `matrixA`: for every `θ > 0`, there exists
`k ∈ (-π, π)` (namely `k = arccos((cosh θ)⁻¹)`) at which `matrixA θ k` is not diagonalizable over
`ℂ`. -/
theorem not_exists_isDiag_conj_matrixA_crit {θ : ℝ} (hθ : 0 < θ) :
    ∃ k ∈ Set.Ioo (-Real.pi) Real.pi,
      ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (d : Fin 2 → ℂ),
        (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * matrixA θ k * (P : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal d := by
  have hcosh_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hcosh_gt : 1 < Real.cosh θ := by
    nlinarith [Real.cosh_sq_sub_sinh_sq θ, sq_pos_of_pos (sinh_pos_of_pos hθ)]
  set c : ℝ := (Real.cosh θ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hcosh_pos
  have hc_lt : c < 1 := inv_lt_one_of_one_lt₀ hcosh_gt
  set k : ℝ := Real.arccos c
  have hk_pos : 0 < k := Real.arccos_pos.mpr hc_lt
  have hk_lt : k < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  refine ⟨k, ⟨by linarith [Real.pi_pos], hk_lt⟩, ?_⟩
  rintro ⟨P, d, hconj⟩
  have hcos : Real.cos k * Real.cosh θ = 1 := by
    rw [Real.cos_arccos (by linarith) hc_lt.le]; exact inv_mul_cancel₀ hcosh_pos.ne'
  have hc_sq : Real.cos k ^ 2 * Real.cosh θ ^ 2 - 1 = 0 := by nlinarith
  have hcos_c : (Real.cos k : ℂ) * (Real.cosh θ : ℂ) = 1 := by exact_mod_cast hcos
  have heig0 : eigenvalA θ k 0 = (Real.exp (-θ) : ℂ) := by
    rw [eigenvalA_def, hc_sq, upperSqrt_def, hcos_c]; simp
  have heig1 : eigenvalA θ k 1 = (Real.exp (-θ) : ℂ) := by
    rw [eigenvalA_def, hc_sq, upperSqrt_def, hcos_c]; simp
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := P
  let Q₁ : Matrix (Fin 2) (Fin 2) ℂ := ↑(P⁻¹)
  have hPQ : P₁ * Q₁ = 1 := P.mul_inv
  have hQP : Q₁ * P₁ = 1 := P.inv_mul
  have htr_diag : d 0 + d 1 = 2 * (Real.exp (-θ) : ℂ) := by
    have htr_c : Matrix.trace (Q₁ * matrixA θ k * P₁) = Matrix.trace (matrixA θ k) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    have h1 := congr_arg Matrix.trace hconj
    rw [htr_c, Matrix.trace_fin_two, Matrix.trace_fin_two, ← eigenvalA_add, heig0, heig1] at h1
    simpa [two_mul] using h1.symm
  have hdet_diag : d 0 * d 1 = (Real.exp (-θ) : ℂ) ^ 2 := by
    have hdet_c : Matrix.det (Q₁ * matrixA θ k * P₁) = Matrix.det (matrixA θ k) := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQP,
        Matrix.det_one, one_mul]
    have h1 := congr_arg Matrix.det hconj
    rw [hdet_c, ← eigenvalA_mul, heig0, heig1, Matrix.det_diagonal, Fin.prod_univ_two] at h1
    simpa [sq] using h1.symm
  have hsq_diff : (d 0 - d 1) ^ 2 = 0 := by
    linear_combination (d 0 + d 1 + 2 * (Real.exp (-θ) : ℂ)) * htr_diag - 4 * hdet_diag
  have hd_eq : d 0 = d 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_diff)
  have hd0 : d 0 = (Real.exp (-θ) : ℂ) := by
    linear_combination (1 / 2 : ℂ) * htr_diag + (1 / 2 : ℂ) * hd_eq
  have hdiag_scalar : Matrix.diagonal d = (Real.exp (-θ) : ℂ) • 1 := by
    refine Matrix.ext (fin2_forall ?_ ?_) <;> refine fin2_forall ?_ ?_ <;> simp [hd0, ← hd_eq]
  have hconj' : Q₁ * matrixA θ k * P₁ = (Real.exp (-θ) : ℂ) • 1 := hconj.trans hdiag_scalar
  have hmat : matrixA θ k = (Real.exp (-θ) : ℂ) • 1 := by
    calc
      matrixA θ k = P₁ * (Q₁ * matrixA θ k * P₁) * Q₁ := by
        rw [← Matrix.mul_assoc P₁, ← Matrix.mul_assoc P₁, hPQ, Matrix.one_mul,
          Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = P₁ * ((Real.exp (-θ) : ℂ) • 1) * Q₁ := by rw [hconj']
      _ = (Real.exp (-θ) : ℂ) • 1 := by simp [hPQ]
  have h01 := congr_arg (fun M ↦ M 0 1) hmat
  simp only [matrixA_zero_one, Matrix.smul_apply, Matrix.one_apply,
    show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, smul_eq_mul, mul_zero] at h01
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (sinh_pos_of_pos hθ).ne')) h01

end Papers.arxiv_2510_12038
