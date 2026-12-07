module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11797.PartialCauchy

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Modified Izergin Determinants, Mixed Rectangular Formula, and Equivalences

This module formalizes the three known determinant representations of the modified Izergin
determinant (`K_1`, `K_2`, `K_3`), the mixed Cauchy–Vandermonde rectangular determinant formula
(`newformulaZ`), the rank-one homogeneous boundary prefactor `Z_{nm}^0(B | Ĉ)`, and the algebraic
equivalences of Appendix A.2.2 in Lean under standard Lean axioms.

## Main declarations

- `modIzerginK1Mat`, `modIzerginK1`: `m × m` modified Izergin matrix and determinant (`\ref{K1}`).
- `modIzerginK2Mat`, `modIzerginK2`: `n × n` modified Izergin matrix and `(1 - β)^(m - n)`-scaled
  determinant (`\ref{K2}`).
- `modIzerginK3`: `n × n` square-lattice `φ_β` determinant formula (`\ref{K3}`).
- `mixedIzerginMatLe`, `mixedIzerginMatGe`, `mixedIzerginMat`, `mixedIzerginFactor`: rectangular
  `max n m × max n m` mixed Cauchy–Vandermonde determinant and rational prefactor
  (`\ref{newformulaZ}`).
- `rankOnePrefactor`, `rankOnePrefactor_eq_div_one_sub_twistBeta`: homogeneous rank-one boundary
  prefactor `Z_{nm}^0(B | Ĉ)` and its `1 - β` quotient representation.
- `mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat`,
  `pow_one_sub_mul_mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK2`: Appendix A.2.2 equivalence
  for `n ≤ m`.
- `mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1`: Appendix A.2.2 equivalence for `m ≤ n`.
- `modIzerginK3_eq_modIzerginK1`, `modIzerginK3_eq_modIzerginK2`,
  `modIzerginK1_eq_modIzerginK2`: square-lattice coincidences `K_3 = K_1 = K_2`.
- `nonvacuity_rect_le`, `nonvacuity_rect_ge`, `nonvacuity_square`, `nonvacuity_rankOnePrefactor`:
  concrete nonzero witnesses checking joint satisfiability of the non-pole hypotheses.

## Source correspondence

- Section 1.2 (`\label{ZwithK}`, lines 399–417 of
  `article_hiver_2024.tex`): `modIzerginK1Mat`, `modIzerginK1`, `modIzerginK2Mat`,
  `modIzerginK2`, `modIzerginK3`.
- Section 1.3 (`\label{propnewZ}`, lines 456–474): `mixedIzerginMatLe`,
  `mixedIzerginMatGe`, `mixedIzerginMat`, `mixedIzerginFactor`, `mixedIzerginFactor_eq_le`,
  `mixedIzerginFactor_eq_ge`, `mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3`.
- Section 2.1 (lines 562–570): `rankOnePrefactor`, `rankOnePrefactor_eq_div_one_sub_twistBeta`.
- Appendix A.2.2 (`\label{equalitynewknown}`, lines 1299–1424):
  `mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat`,
  `pow_one_sub_mul_mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK2`,
  `mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1`, `modIzerginK3_eq_modIzerginK1`,
  `modIzerginK3_eq_modIzerginK2`, `modIzerginK1_eq_modIzerginK2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2509_11797

/-! ### 1. Modified Izergin determinants, mixed rectangular matrices, and rank-one prefactor -/

/-- `m × m` matrix appearing in the first representation `K_{nm}^{(β)}(ū | v̄)` of the modified
Izergin determinant, with `(k, l)` entry `-β δ_{kl} + f(ū, v_k) f(v_k, v̄_k) / h(v_k, v_l)`. -/
noncomputable def modIzerginK1Mat (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun k l ↦
    (if k = l then -β else 0) +
      prodLeft (ratF c) u (v k) * prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l)

/-- Unapplied unfolding identity for `modIzerginK1Mat`. -/
theorem modIzerginK1Mat_def (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    modIzerginK1Mat c β u v = Matrix.of fun k l ↦
      (if k = l then -β else 0) +
        prodLeft (ratF c) u (v k) * prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l) := by
  rfl

/-- Entrywise evaluation of `modIzerginK1Mat`. -/
@[simp, grind =]
theorem modIzerginK1Mat_apply (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (k l : Fin m) :
    modIzerginK1Mat c β u v k l =
      (if k = l then -β else 0) +
        prodLeft (ratF c) u (v k) * prodOmitRight (ratF c) (v k) v k / ratH c (v k) (v l) := by
  rfl

/-- First modified Izergin determinant representation `K_{nm}^{(β)}(ū | v̄)` as an `m × m`
determinant. -/
noncomputable def modIzerginK1 (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) : ℂ :=
  (modIzerginK1Mat c β u v).det

/-- Unapplied unfolding identity for `modIzerginK1`. -/
theorem modIzerginK1_def (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) :
    modIzerginK1 c β (m := m) u = fun v ↦ (modIzerginK1Mat c β u v).det := by
  rfl

/-- Pointwise evaluation of `modIzerginK1`. -/
@[simp, grind =]
theorem modIzerginK1_apply (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    modIzerginK1 c β u v = (modIzerginK1Mat c β u v).det := by
  rfl

/-- `n × n` matrix appearing in the second representation `K_{nm}^{(β)}(ū | v̄)` of the modified
Izergin determinant, with `(k, l)` entry `δ_{kl} f(u_k, v̄) - β f(u_k, ū_k) / h(u_k, u_l)`. -/
noncomputable def modIzerginK2Mat (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l ↦
    (if k = l then prodRight (ratF c) (u k) v else 0) -
      β * (prodOmitRight (ratF c) (u k) u k / ratH c (u k) (u l))

/-- Unapplied unfolding identity for `modIzerginK2Mat`. -/
theorem modIzerginK2Mat_def (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    modIzerginK2Mat c β u v = Matrix.of fun k l ↦
      (if k = l then prodRight (ratF c) (u k) v else 0) -
        β * (prodOmitRight (ratF c) (u k) u k / ratH c (u k) (u l)) := by
  rfl

/-- Entrywise evaluation of `modIzerginK2Mat`. -/
@[simp, grind =]
theorem modIzerginK2Mat_apply (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (k l : Fin n) :
    modIzerginK2Mat c β u v k l =
      (if k = l then prodRight (ratF c) (u k) v else 0) -
        β * (prodOmitRight (ratF c) (u k) u k / ratH c (u k) (u l)) := by
  rfl

/-- Second modified Izergin determinant representation `(1 - β)^(m - n) det(modIzerginK2Mat)`. -/
noncomputable def modIzerginK2 (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) : ℂ :=
  (1 - β) ^ ((m : ℤ) - (n : ℤ)) * (modIzerginK2Mat c β u v).det

/-- Unapplied unfolding identity for `modIzerginK2`. -/
theorem modIzerginK2_def (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) :
    modIzerginK2 c β (m := m) u = fun v ↦
      (1 - β) ^ ((m : ℤ) - (n : ℤ)) * (modIzerginK2Mat c β u v).det := by
  rfl

/-- Pointwise evaluation of `modIzerginK2`. -/
@[simp, grind =]
theorem modIzerginK2_apply (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    modIzerginK2 c β u v = (1 - β) ^ ((m : ℤ) - (n : ℤ)) * (modIzerginK2Mat c β u v).det := by
  rfl

/-- Square-lattice modified Izergin determinant `K_n^{(β)}(ū | v̄)` via `φ_β(u_i - v_j)`. -/
noncomputable def modIzerginK3 (c β : ℂ) {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  prodPair (ratH c) u v / (vdmDelta c u * vdmDeltaPrime c v) *
    (Matrix.of fun i j : Fin n ↦ phiBeta c β (u i - v j)).det

/-- Unapplied unfolding identity for `modIzerginK3`. -/
theorem modIzerginK3_def (c β : ℂ) {n : ℕ} (u : Fin n → ℂ) :
    modIzerginK3 c β u = fun v ↦
      prodPair (ratH c) u v / (vdmDelta c u * vdmDeltaPrime c v) *
        (Matrix.of fun i j : Fin n ↦ phiBeta c β (u i - v j)).det := by
  rfl

/-- Pointwise evaluation of `modIzerginK3`. -/
@[simp, grind =]
theorem modIzerginK3_apply (c β : ℂ) {n : ℕ} (u v : Fin n → ℂ) :
    modIzerginK3 c β u v =
      prodPair (ratH c) u v / (vdmDelta c u * vdmDeltaPrime c v) *
        (Matrix.of fun i j : Fin n ↦ phiBeta c β (u i - v j)).det := by
  rfl

/-- Mixed `m × m` rectangular Izergin matrix when `n ≤ m`, with `φ_β(u_i - v_j)` in the top `n`
rows and `ψ_{m - 1 - i}(-v_j)` in the bottom `m - n` rows. -/
noncomputable def mixedIzerginMatLe (c β : ℂ) {n m : ℕ} (_hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if h : i.1 < n then phiBeta c β (u ⟨i.1, h⟩ - v j) else psiPoly c (m - 1 - i.1) (-v j)

/-- Unapplied unfolding identity for `mixedIzerginMatLe`. -/
theorem mixedIzerginMatLe_def (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    mixedIzerginMatLe c β hnm u v = Matrix.of fun i j ↦
      if h : i.1 < n then phiBeta c β (u ⟨i.1, h⟩ - v j) else psiPoly c (m - 1 - i.1) (-v j) := by
  rfl

/-- Entrywise evaluation of `mixedIzerginMatLe`. -/
@[simp, grind =]
theorem mixedIzerginMatLe_apply (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) (i j : Fin m) :
    mixedIzerginMatLe c β hnm u v i j =
      if h : i.1 < n then phiBeta c β (u ⟨i.1, h⟩ - v j) else psiPoly c (m - 1 - i.1) (-v j) := by
  rfl

/-- Mixed `n × n` rectangular Izergin matrix when `m ≤ n`, with `φ_β(u_i - v_j)` in the left `m`
columns and `ψ_{n - 1 - j}(u_i)` in the right `n - m` columns. -/
noncomputable def mixedIzerginMatGe (c β : ℂ) {n m : ℕ} (_hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if h : j.1 < m then phiBeta c β (u i - v ⟨j.1, h⟩) else psiPoly c (n - 1 - j.1) (u i)

/-- Unapplied unfolding identity for `mixedIzerginMatGe`. -/
theorem mixedIzerginMatGe_def (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    mixedIzerginMatGe c β hmn u v = Matrix.of fun i j ↦
      if h : j.1 < m then phiBeta c β (u i - v ⟨j.1, h⟩) else psiPoly c (n - 1 - j.1) (u i) := by
  rfl

/-- Entrywise evaluation of `mixedIzerginMatGe`. -/
@[simp, grind =]
theorem mixedIzerginMatGe_apply (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) (i j : Fin n) :
    mixedIzerginMatGe c β hmn u v i j =
      if h : j.1 < m then phiBeta c β (u i - v ⟨j.1, h⟩) else psiPoly c (n - 1 - j.1) (u i) := by
  rfl

/-- Unified `max n m × max n m` mixed rectangular Izergin matrix for arbitrary `(n, m)`. -/
noncomputable def mixedIzerginMat (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin (max n m)) (Fin (max n m)) ℂ :=
  if hnm : n ≤ m then
    (mixedIzerginMatLe c β hnm u v).submatrix
      (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
  else
    (mixedIzerginMatGe c β (Nat.le_of_not_ge hnm) u v).submatrix
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))

/-- Unapplied unfolding identity for `mixedIzerginMat`. -/
theorem mixedIzerginMat_def (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    mixedIzerginMat c β u v =
      if hnm : n ≤ m then
        (mixedIzerginMatLe c β hnm u v).submatrix
          (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
      else
        (mixedIzerginMatGe c β (Nat.le_of_not_ge hnm) u v).submatrix
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm))) := by
  rfl

/-- Entrywise evaluation of `mixedIzerginMat`. -/
@[simp, grind =]
theorem mixedIzerginMat_apply (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (i j : Fin (max n m)) :
    mixedIzerginMat c β u v i j =
      if hnm : n ≤ m then
        mixedIzerginMatLe c β hnm u v
          (Fin.cast (Nat.max_eq_right hnm) i) (Fin.cast (Nat.max_eq_right hnm) j)
      else
        mixedIzerginMatGe c β (Nat.le_of_not_ge hnm) u v
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) i)
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) j) := by
  rw [mixedIzerginMat_def]
  split_ifs <;> rfl

/-- On a square `n × n` lattice, `mixedIzerginMatLe` and `mixedIzerginMatGe` coincide. -/
theorem mixedIzerginMatLe_self_eq_mixedIzerginMatGe_self (c β : ℂ) {n : ℕ} (u v : Fin n → ℂ) :
    mixedIzerginMatLe c β (le_refl n) u v = mixedIzerginMatGe c β (le_refl n) u v := by
  ext i j
  simp [i.isLt, j.isLt]

/-- Reduction of `mixedIzerginMat c β u v` to `mixedIzerginMatLe c β hnm u v` when `n ≤ m`. -/
theorem mixedIzerginMat_of_le (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    mixedIzerginMat c β u v =
      (mixedIzerginMatLe c β hnm u v).submatrix
        (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm)) := by
  simp [mixedIzerginMat_def, hnm]

/-- Reduction of `mixedIzerginMat c β u v` to `mixedIzerginMatGe c β hmn u v` when `m ≤ n`. -/
theorem mixedIzerginMat_of_ge (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    mixedIzerginMat c β u v =
      (mixedIzerginMatGe c β hmn u v).submatrix
        (Fin.cast (Nat.max_eq_left hmn)) (Fin.cast (Nat.max_eq_left hmn)) := by
  rw [mixedIzerginMat_def]
  split_ifs with hnm
  · cases Nat.le_antisymm hnm hmn
    congr 1
    exact mixedIzerginMatLe_self_eq_mixedIzerginMatGe_self c β u v
  · rfl

/-- Transpose duality `(mixedIzerginMatLe c β hnm u v)ᵀ = mixedIzerginMatGe c β hnm (-v) (-u)`. -/
theorem mixedIzerginMatLe_transpose (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    (mixedIzerginMatLe c β hnm u v)ᵀ = mixedIzerginMatGe c β hnm (-v) (-u) := by
  ext i j
  simp only [Matrix.transpose_apply, mixedIzerginMatLe_apply, mixedIzerginMatGe_apply,
    Pi.neg_apply]
  split_ifs with hj
  · congr 1
    ring
  · rfl

/-- Transpose duality `(mixedIzerginMatGe c β hmn u v)ᵀ = mixedIzerginMatLe c β hmn (-v) (-u)`. -/
theorem mixedIzerginMatGe_transpose (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    (mixedIzerginMatGe c β hmn u v)ᵀ = mixedIzerginMatLe c β hmn (-v) (-u) := by
  rw [← Matrix.transpose_inj, Matrix.transpose_transpose, mixedIzerginMatLe_transpose, neg_neg,
    neg_neg]

/-- Mixed rectangular determinant factor
`h(ū, v̄) / (g(ū, v̄) Δ(ū) Δ'(v̄)) * det(mixedIzerginMat)` appearing in `\ref{newformulaZ}`. -/
noncomputable def mixedIzerginFactor (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) : ℂ :=
  prodPair (ratH c) u v / (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v) *
    (mixedIzerginMat c β u v).det

/-- Unapplied unfolding identity for `mixedIzerginFactor`. -/
theorem mixedIzerginFactor_def (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) :
    mixedIzerginFactor c β (m := m) u = fun v ↦
      prodPair (ratH c) u v / (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v) *
        (mixedIzerginMat c β u v).det := by
  rfl

/-- Pointwise evaluation of `mixedIzerginFactor`. -/
@[simp, grind =]
theorem mixedIzerginFactor_apply (c β : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    mixedIzerginFactor c β u v =
      prodPair (ratH c) u v / (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v) *
        (mixedIzerginMat c β u v).det := by
  rfl

/-- Specialization of `mixedIzerginFactor` to `mixedIzerginMatLe` when `n ≤ m`. -/
theorem mixedIzerginFactor_eq_le (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    mixedIzerginFactor c β u v =
      prodPair (ratH c) u v / (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v) *
        (mixedIzerginMatLe c β hnm u v).det := by
  rw [mixedIzerginFactor_apply, mixedIzerginMat_of_le c β hnm]
  let e := finCongr (Nat.max_eq_right hnm)
  change _ * ((mixedIzerginMatLe c β hnm u v).submatrix e e).det = _
  rw [Matrix.det_submatrix_equiv_self]

/-- Specialization of `mixedIzerginFactor` to `mixedIzerginMatGe` when `m ≤ n`. -/
theorem mixedIzerginFactor_eq_ge (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    mixedIzerginFactor c β u v =
      prodPair (ratH c) u v / (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v) *
        (mixedIzerginMatGe c β hmn u v).det := by
  rw [mixedIzerginFactor_apply, mixedIzerginMat_of_ge c β hmn]
  let e := finCongr (Nat.max_eq_left hmn)
  change _ * ((mixedIzerginMatGe c β hmn u v).submatrix e e).det = _
  rw [Matrix.det_submatrix_equiv_self]

/-- On a square `n × n` lattice, `mixedIzerginFactor` equals
`prodPair (ratG c) u v⁻¹ * modIzerginK3 c β u v`. -/
theorem mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3 (c β : ℂ) {n : ℕ}
    (u v : Fin n → ℂ) :
    mixedIzerginFactor c β u v = (prodPair (ratG c) u v)⁻¹ * modIzerginK3 c β u v := by
  have hmat : mixedIzerginMatLe c β (le_refl n) u v =
      Matrix.of fun i j : Fin n ↦ phiBeta c β (u i - v j) := by
    ext i j
    simp [i.isLt]
  rw [mixedIzerginFactor_eq_le c β (le_refl n) u v, hmat, modIzerginK3_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- On a square `n × n` lattice, multiplying `mixedIzerginFactor` by `prodPair (ratG c) u v`
recovers `modIzerginK3` whenever `c ≠ 0` and `∀ i j, u i ≠ v j`. -/
theorem prodPair_mul_mixedIzerginFactor_self {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n : ℕ}
    {u v : Fin n → ℂ} (huv : ∀ i j, u i ≠ v j) :
    prodPair (ratG c) u v * mixedIzerginFactor c β u v = modIzerginK3 c β u v := by
  have hpp : prodPair (ratG c) u v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero hc (sub_ne_zero.mpr (huv i j))
  rw [mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3, ← mul_assoc,
    mul_inv_cancel₀ hpp, one_mul]

/-- Homogeneous rank-one boundary prefactor `Z_{nm}^0(B | Ĉ)` defined cleanly without division by
`1 - β`: `tr(B Ĉ)^{min n m}` times `tr(Ĉ)^{m - n}` if `n ≤ m` or `tr(B)^{n - m}` if `m < n`. -/
noncomputable def rankOnePrefactor (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (B * Chat).trace ^ min n m * if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m)

/-- Unapplied unfolding identity for `rankOnePrefactor`. -/
theorem rankOnePrefactor_def (n m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    rankOnePrefactor n m B = fun Chat ↦
      (B * Chat).trace ^ min n m * if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m) := by
  rfl

/-- Pointwise evaluation of `rankOnePrefactor`. -/
@[simp, grind =]
theorem rankOnePrefactor_apply (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    rankOnePrefactor n m B Chat =
      (B * Chat).trace ^ min n m * if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m) := by
  rfl

/-- Quotient expression `rankOnePrefactor n m B Chat = tr(B)^n tr(Ĉ)^m / (1 - β)^{min n m}`
whenever `tr(B Ĉ) ≠ 0` and `twistBeta B Chat ≠ 1`. -/
theorem rankOnePrefactor_eq_div_one_sub_twistBeta (n m : ℕ)
    {B Chat : Matrix (Fin 2) (Fin 2) ℂ} (hBC : (B * Chat).trace ≠ 0)
    (hbeta : twistBeta B Chat ≠ 1) :
    rankOnePrefactor n m B Chat =
      B.trace ^ n * Chat.trace ^ m / (1 - twistBeta B Chat) ^ min n m := by
  have h1b : 1 - twistBeta B Chat ≠ 0 := sub_ne_zero.mpr hbeta.symm
  have hpow : (1 - twistBeta B Chat) ^ min n m ≠ 0 := pow_ne_zero _ h1b
  have hmul : (1 - twistBeta B Chat) * (B * Chat).trace = B.trace * Chat.trace :=
    one_sub_twistBeta_mul_trace hBC
  rw [eq_div_iff hpow, rankOnePrefactor_apply]
  by_cases hnm : n ≤ m
  · simp only [hnm, ↓reduceIte, Nat.min_eq_left hnm]
    calc
      (B * Chat).trace ^ n * Chat.trace ^ (m - n) * (1 - twistBeta B Chat) ^ n
          = ((1 - twistBeta B Chat) * (B * Chat).trace) ^ n * Chat.trace ^ (m - n) := by
            rw [mul_pow]; ring
      _ = (B.trace * Chat.trace) ^ n * Chat.trace ^ (m - n) := by rw [hmul]
      _ = B.trace ^ n * (Chat.trace ^ n * Chat.trace ^ (m - n)) := by rw [mul_pow]; ring
      _ = B.trace ^ n * Chat.trace ^ m := by rw [← pow_add, Nat.add_sub_of_le hnm]
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    simp only [hnm, ↓reduceIte, Nat.min_eq_right hmn]
    calc
      (B * Chat).trace ^ m * B.trace ^ (n - m) * (1 - twistBeta B Chat) ^ m
          = ((1 - twistBeta B Chat) * (B * Chat).trace) ^ m * B.trace ^ (n - m) := by
            rw [mul_pow]; ring
      _ = (B.trace * Chat.trace) ^ m * B.trace ^ (n - m) := by rw [hmul]
      _ = (B.trace ^ m * B.trace ^ (n - m)) * Chat.trace ^ m := by rw [mul_pow]; ring
      _ = B.trace ^ n * Chat.trace ^ m := by rw [← pow_add, Nat.add_sub_of_le hmn]

/-! ### 2. Appendix A.2.2 equivalence for `n ≤ m` -/

private lemma prodPair_ratG_ne_zero {c : ℂ} (hc : c ≠ 0) {n m : ℕ} {u : Fin n → ℂ}
    {v : Fin m → ℂ} (huv : ∀ i j, u i ≠ v j) : prodPair (ratG c) u v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero hc (sub_ne_zero.mpr (huv i j))

private lemma prodPair_ratH_ne_zero {c : ℂ} (hc : c ≠ 0) {n m : ℕ} {u : Fin n → ℂ}
    {v : Fin m → ℂ} (huvc : ∀ i j, u i - v j + c ≠ 0) : prodPair (ratH c) u v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero (huvc i j) hc

private lemma vdmDelta_ne_zero {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ}
    (hu : Function.Injective u) : vdmDelta c u ≠ 0 := by
  rw [vdmDelta_eq_prod_sub_div]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hij (hu h).symm) hc

private lemma vdmDeltaPrime_ne_zero {c : ℂ} (hc : c ≠ 0) {m : ℕ} {v : Fin m → ℂ}
    (hv : Function.Injective v) : vdmDeltaPrime c v ≠ 0 := by
  rw [vdmDeltaPrime_eq_prod_sub_div]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hij (hv h)) hc

private lemma prodRight_ratG_ne_zero {c : ℂ} (hc : c ≠ 0) {m : ℕ} {w : ℂ} {v : Fin m → ℂ}
    (hwv : ∀ k, w ≠ v k) : prodRight (ratG c) w v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero hc (sub_ne_zero.mpr (hwv k))

private lemma prodRight_ratH_ne_zero {c : ℂ} (hc : c ≠ 0) {m : ℕ} {w : ℂ} {v : Fin m → ℂ}
    (hwvc : ∀ k, w - v k + c ≠ 0) : prodRight (ratH c) w v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hwvc k) hc

private lemma prodLeft_ratH_ne_zero {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ} {w : ℂ}
    (huwc : ∀ i, u i - w + c ≠ 0) : prodLeft (ratH c) u w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (huwc i) hc

private lemma prodOmitRight_ratG_self_ne_zero {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ}
    (hu : Function.Injective u) (i : Fin n) : prodOmitRight (ratG c) (u i) u i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    div_ne_zero hc (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hp).1 (hu h.symm))

private lemma prodOmitRight_ratF_eq_mul {c : ℂ} (hc : c ≠ 0) (z : ℂ) {n : ℕ} (u : Fin n → ℂ)
    (i : Fin n) :
    prodOmitRight (ratF c) z u i =
      prodOmitRight (ratG c) z u i * prodOmitRight (ratH c) z u i := by
  simp only [prodOmitRight_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ ratF_eq_ratG_mul_ratH hc

private lemma prodRight_ratF_eq_mul {c : ℂ} (hc : c ≠ 0) (z : ℂ) {m : ℕ} (v : Fin m → ℂ) :
    prodRight (ratF c) z v = prodRight (ratG c) z v * prodRight (ratH c) z v := by
  simp only [prodRight_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ ratF_eq_ratG_mul_ratH hc

private lemma prodLeft_ratF_eq_mul {c : ℂ} (hc : c ≠ 0) {n : ℕ} (u : Fin n → ℂ) (z : ℂ) :
    prodLeft (ratF c) u z = prodLeft (ratG c) u z * prodLeft (ratH c) u z := by
  simp only [prodLeft_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ ratF_eq_ratG_mul_ratH hc

private lemma prodPair_ratF_eq_mul {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    prodPair (ratF c) u v = prodPair (ratG c) u v * prodPair (ratH c) u v := by
  simp only [prodPair_apply]
  simp_rw [ratF_eq_ratG_mul_ratH hc, Finset.prod_mul_distrib]

private lemma poly_natDegree_prod_C_sub_X_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    (∏ p ∈ s, (Polynomial.C (a p) - Polynomial.X)).natDegree ≤ s.card := by
  have h1 : ∀ p ∈ s, (Polynomial.C (a p) - Polynomial.X).natDegree ≤ 1 := fun p _ ↦
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  exact (Polynomial.natDegree_prod_le s _).trans ((Finset.sum_le_sum h1).trans_eq (by simp))

private lemma poly_natDegree_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    (∏ p ∈ s, (Polynomial.X - Polynomial.C (a p))).natDegree ≤ s.card := by
  have h1 : ∀ p ∈ s, (Polynomial.X - Polynomial.C (a p)).natDegree ≤ 1 := fun p _ ↦
    (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  exact (Polynomial.natDegree_prod_le s _).trans ((Finset.sum_le_sum h1).trans_eq (by simp))

private lemma prodOmitRight_ratG_self_eq_pow_div {c : ℂ} {m : ℕ} (v : Fin m → ℂ) (k : Fin m) :
    prodOmitRight (ratG c) (v k) v k =
      c ^ (m - 1) / ∏ q : Fin m with q ≠ k, (v k - v q) := by
  have hcard : ((Finset.univ : Finset (Fin m)).erase k).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  have hfilt : ({q : Fin m | q ≠ k} : Finset (Fin m)) = Finset.univ.erase k := by ext q; simp
  rw [prodOmitRight_apply, hfilt]
  simp_rw [ratG_def]
  rw [Finset.prod_div_distrib, Finset.prod_const, hcard]

private lemma prodOmitLeft_ratG_inv {c : ℂ} {n : ℕ} (u : Fin n → ℂ) (j : Fin n) (z : ℂ) :
    (prodOmitLeft (ratG c) u j z)⁻¹ = ∏ p ∈ Finset.univ.erase j, (u p - z) / c := by
  rw [prodOmitLeft_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [ratG_def, inv_div]

private lemma prodOmitLeft_ratG_self_eq {c : ℂ} {n : ℕ} (u : Fin n → ℂ) (j : Fin n) :
    prodOmitLeft (ratG c) u j (u j) = (-1 : ℂ) ^ (n - 1) * prodOmitRight (ratG c) (u j) u j := by
  have hcard : ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simp only [prodOmitLeft_apply, prodOmitRight_apply]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n)).erase j,
      ratG c (u p) (u j) = (-1 : ℂ) * ratG c (u j) (u p) := fun p _ ↦ by
    rw [ratG_def, ratG_def, show u p - u j = -(u j - u p) by ring, div_neg]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard]

private lemma prodOmitRight_ratH_eq_div {c : ℂ} (hc : c ≠ 0) {n : ℕ} (u : Fin n → ℂ)
    (huuc : ∀ p q, u p - u q + c ≠ 0) (i j : Fin n) :
    prodOmitRight (ratH c) (u i) u j =
      prodOmitRight (ratH c) (u i) u i / ratH c (u i) (u j) := by
  have hsplit_i : prodRight (ratH c) (u i) u =
      ratH c (u i) (u i) * prodOmitRight (ratH c) (u i) u i :=
    (Finset.mul_prod_erase Finset.univ (fun p ↦ ratH c (u i) (u p)) (Finset.mem_univ i)).symm
  have hsplit_j : prodRight (ratH c) (u i) u =
      ratH c (u i) (u j) * prodOmitRight (ratH c) (u i) u j :=
    (Finset.mul_prod_erase Finset.univ (fun p ↦ ratH c (u i) (u p)) (Finset.mem_univ j)).symm
  rw [ratH_self hc, one_mul] at hsplit_i
  have hij_ne : ratH c (u i) (u j) ≠ 0 := div_ne_zero (huuc i j) hc
  rw [eq_div_iff hij_ne, mul_comm, ← hsplit_j, hsplit_i]

private lemma sum_ratG_mul_prodOmitRight_div_ratH_prodLeft {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) {u : Fin n → ℂ} {v : Fin m → ℂ} (hv : Function.Injective v)
    (huv : ∀ p k, u p ≠ v k) (huvc : ∀ p k, u p - v k + c ≠ 0)
    (huuc : ∀ p q, u p - u q + c ≠ 0) (i j : Fin n) :
    ∑ k : Fin m,
        ratG c (u j) (v k) * prodOmitRight (ratG c) (v k) v k /
          (ratH c (u i) (v k) * prodLeft (ratG c) u (v k)) =
      (-1 : ℂ) ^ (n - 1) * prodOmitRight (ratH c) (u i) u i /
        (ratH c (u i) (u j) * prodRight (ratH c) (u i) v) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt i.2
  have hm1 : 1 ≤ m := hn1.trans hnm
  let a : Fin (m + 1) → ℂ := Fin.snoc v (u i + c)
  have ha : Function.Injective a := by
    intro r s
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun s' ↦ ?_) s <;>
      intro hrs
    · rfl
    · simp only [a, Fin.snoc_last, Fin.snoc_castSucc] at hrs
      exact (huvc i s' (by linear_combination hrs)).elim
    · simp only [a, Fin.snoc_last, Fin.snoc_castSucc] at hrs
      exact (huvc i r' (by linear_combination -hrs)).elim
    · simp only [a, Fin.snoc_castSucc] at hrs
      exact congr_arg Fin.castSucc (hv hrs)
  let P : Polynomial ℂ :=
    Polynomial.C (c⁻¹ ^ (n - 1)) *
      ∏ p ∈ (Finset.univ : Finset (Fin n)).erase j, (Polynomial.C (u p) - Polynomial.X)
  have hP_eval : ∀ z : ℂ,
      P.eval z = c⁻¹ ^ (n - 1) * ∏ p ∈ (Finset.univ : Finset (Fin n)).erase j, (u p - z) := by
    intro z
    simp [P, Polynomial.eval_prod]
  have hP_deg : P ≠ 0 → P.natDegree + 1 < m + 1 := fun _ ↦ by
    have hcard : ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hd1 : P.natDegree ≤
        (∏ p ∈ (Finset.univ : Finset (Fin n)).erase j,
          (Polynomial.C (u p) - Polynomial.X)).natDegree :=
      Polynomial.natDegree_C_mul_le (c⁻¹ ^ (n - 1)) _
    have hd2 := (poly_natDegree_prod_C_sub_X_le ((Finset.univ : Finset (Fin n)).erase j) u).trans_eq
      hcard
    have hd := hd1.trans hd2
    omega
  have hres := sum_ratSimpleResidue_eq_zero ha hP_deg
  rw [Fin.sum_univ_castSucc] at hres
  have hden_last : (∏ r : Fin (m + 1) with r ≠ Fin.last m, (a (Fin.last m) - a r)) =
      c ^ m * prodRight (ratH c) (u i) v := by
    have hset : ({r : Fin (m + 1) | r ≠ Fin.last m} : Finset (Fin (m + 1))) =
        Finset.univ.map Fin.castSuccEmb := by
      ext r
      refine Fin.lastCases ?_ (fun q ↦ ?_) r
      · simp
      · simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, a, Fin.snoc_last, Fin.snoc_castSucc, prodRight_apply,
      ratH_def]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      mul_div_cancel₀ _ (pow_ne_zero m hc)]
    exact Finset.prod_congr rfl fun k _ ↦ by ring
  have hden_cast : ∀ k : Fin m,
      (∏ r : Fin (m + 1) with r ≠ k.castSucc, (a k.castSucc - a r)) =
        -(c * ratH c (u i) (v k) * ∏ q : Fin m with q ≠ k, (v k - v q)) := by
    intro k
    have hset : ({r : Fin (m + 1) | r ≠ k.castSucc} : Finset (Fin (m + 1))) =
        insert (Fin.last m) (({q : Fin m | q ≠ k} : Finset (Fin m)).map Fin.castSuccEmb) := by
      ext r
      refine Fin.lastCases ?_ (fun q ↦ ?_) r
      · simp [(Fin.castSucc_ne_last k).symm]
      · simp [Fin.castSucc_ne_last]
    have hnot : Fin.last m ∉ ({q : Fin m | q ≠ k} : Finset (Fin m)).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_insert hnot, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, a, Fin.snoc_last, Fin.snoc_castSucc, ratH_def]
    have hsub : v k - (u i + c) = -(c * ((u i - v k + c) / c)) := by
      field_simp [hc]
      ring
    rw [hsub, neg_mul, mul_assoc]
  have hP_vk : ∀ k : Fin m, P.eval (v k) = ratG c (u j) (v k) / prodLeft (ratG c) u (v k) := by
    intro k
    have hsplit : prodLeft (ratG c) u (v k) =
        ratG c (u j) (v k) * prodOmitLeft (ratG c) u j (v k) :=
      (Finset.mul_prod_erase Finset.univ (fun p ↦ ratG c (u p) (v k)) (Finset.mem_univ j)).symm
    have hgj_ne : ratG c (u j) (v k) ≠ 0 := div_ne_zero hc (sub_ne_zero.mpr (huv j k))
    have hcard : ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    rw [hsplit, div_mul_eq_div_div, div_self hgj_ne, one_div, prodOmitLeft_ratG_inv,
      Finset.prod_div_distrib, Finset.prod_const, hcard, hP_eval, div_eq_mul_inv, mul_comm,
      inv_pow]
  have hterm_cast : ∀ k : Fin m,
      c ^ m * ratSimpleResidue P a k.castSucc =
        -(ratG c (u j) (v k) * prodOmitRight (ratG c) (v k) v k /
          (ratH c (u i) (v k) * prodLeft (ratG c) u (v k))) := by
    intro k
    have hD_ne : (∏ q : Fin m with q ≠ k, (v k - v q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact sub_ne_zero.mpr fun h ↦ hq (hv h).symm
    have hH_ne : ratH c (u i) (v k) ≠ 0 := div_ne_zero (huvc i k) hc
    have hpow : c * c ^ (m - 1) = c ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm1]
    have ha_k : a k.castSucc = v k := by simp [a]
    rw [ratSimpleResidue_def, hden_cast k, ha_k, hP_vk k, prodOmitRight_ratG_self_eq_pow_div]
    set D : ℂ := ∏ q : Fin m with q ≠ k, (v k - v q)
    set G0 : ℂ := ratG c (u j) (v k)
    set GL : ℂ := prodLeft (ratG c) u (v k)
    set H0 : ℂ := ratH c (u i) (v k)
    rw [← hpow]
    field_simp [hc, hD_ne, hH_ne]
  have hterm_last : c ^ m * ratSimpleResidue P a (Fin.last m) =
      (-1 : ℂ) ^ (n - 1) * prodOmitRight (ratH c) (u i) u i /
        (ratH c (u i) (u j) * prodRight (ratH c) (u i) v) := by
    have hP_last : P.eval (u i + c) =
        (-1 : ℂ) ^ (n - 1) * prodOmitRight (ratH c) (u i) u j := by
      have hcard : ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      have hprod : (∏ p ∈ (Finset.univ : Finset (Fin n)).erase j, (u p - (u i + c))) =
          (-1 : ℂ) ^ (n - 1) * ∏ p ∈ (Finset.univ : Finset (Fin n)).erase j, (u i - u p + c) := by
        have ht : ∀ p ∈ (Finset.univ : Finset (Fin n)).erase j,
            u p - (u i + c) = (-1 : ℂ) * (u i - u p + c) := fun p _ ↦ by ring
        rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [hP_eval, hprod, prodOmitRight_apply]
      simp_rw [ratH_def]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard, div_eq_mul_inv, inv_pow]
      ring
    have ha_last : a (Fin.last m) = u i + c := by simp [a]
    rw [ratSimpleResidue_def, hden_last, ha_last, hP_last,
      prodOmitRight_ratH_eq_div hc u huuc i j]
    have hH_ne : ratH c (u i) (u j) ≠ 0 := div_ne_zero (huuc i j) hc
    have hHv_ne : prodRight (ratH c) (u i) v ≠ 0 :=
      prodRight_ratH_ne_zero hc fun k ↦ huvc i k
    field_simp [hc, hH_ne, hHv_ne]
  have hmul := congrArg (c ^ m * ·) hres
  rw [mul_add, Finset.mul_sum, mul_zero] at hmul
  simp_rw [hterm_cast, Finset.sum_neg_distrib] at hmul
  rw [hterm_last, neg_add_eq_zero] at hmul
  exact hmul

private def blockEquivLe {n m : ℕ} (hnm : n ≤ m) : Fin n ⊕ Fin (m - n) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnm))

private lemma blockEquivLe_inl {n m : ℕ} (hnm : n ≤ m) (i : Fin n) :
    (blockEquivLe hnm (Sum.inl i)).1 = i.1 := by
  simp [blockEquivLe]

private lemma blockEquivLe_inr {n m : ℕ} (hnm : n ≤ m) (i : Fin (m - n)) :
    (blockEquivLe hnm (Sum.inr i)).1 = n + i.1 := by
  simp [blockEquivLe]

private lemma blockEquivLe_inl_lt {n m : ℕ} (hnm : n ≤ m) (i : Fin n) :
    (blockEquivLe hnm (Sum.inl i)).1 < n := by
  rw [blockEquivLe_inl]; exact i.isLt

private lemma blockEquivLe_inr_not_lt {n m : ℕ} (hnm : n ≤ m) (i : Fin (m - n)) :
    ¬ (blockEquivLe hnm (Sum.inr i)).1 < n := by
  rw [blockEquivLe_inr]; omega

private lemma mixedIzerginMatLe_mul_partialCauchyInvLe_topLeft {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {n m : ℕ} (hnm : n ≤ m) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (huvc : ∀ i j, u i - v j + c ≠ 0) (huuc : ∀ i j, u i - u j + c ≠ 0) (i j : Fin n) :
    (mixedIzerginMatLe c β hnm u v * partialCauchyInvLe c hnm u v)
        (blockEquivLe hnm (Sum.inl i)) (blockEquivLe hnm (Sum.inl j)) =
      (if i = j then 1 else 0) -
        β * (prodOmitRight (ratG c) (u j) u j / prodRight (ratG c) (u j) v *
          (prodOmitRight (ratH c) (u i) u i / (ratH c (u i) (u j) * prodRight (ratH c) (u i) v))) :=
  by
    have hm1 : 1 ≤ m := (Nat.one_le_of_lt i.2).trans hnm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let ri : Fin (m' + 1) := blockEquivLe hnm (Sum.inl i)
    let rj : Fin (m' + 1) := blockEquivLe hnm (Sum.inl j)
    have hri : ri.1 < n := blockEquivLe_inl_lt hnm i
    have hrj : rj.1 < n := blockEquivLe_inl_lt hnm j
    have hi_eq : (⟨ri.1, hri⟩ : Fin n) = i := Fin.ext (blockEquivLe_inl hnm i)
    have hj_eq : (⟨rj.1, hrj⟩ : Fin n) = j := Fin.ext (blockEquivLe_inl hnm j)
    have hr_iff : ri = rj ↔ i = j := (blockEquivLe hnm).apply_eq_iff_eq.trans Sum.inl.inj_iff
    have hpc :
        (∑ k : Fin (m' + 1),
          ratG c (u i) (v k) * partialCauchyInvLe c hnm u v k rj) =
          if i = j then 1 else 0 := by
      have hid := congrFun (congrFun (partialCauchyLe_mul_inv hc hnm hu hv huv) ri) rj
      rw [Matrix.mul_apply, Matrix.one_apply] at hid
      simp only [hr_iff] at hid
      rw [← hid]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [partialCauchyLe_apply, hri, hi_eq]
    rw [Matrix.mul_apply]
    have hsplit :
        (∑ k : Fin (m' + 1),
          mixedIzerginMatLe c β hnm u v ri k * partialCauchyInvLe c hnm u v k rj) =
        (∑ k : Fin (m' + 1), ratG c (u i) (v k) * partialCauchyInvLe c hnm u v k rj) -
          β * ∑ k : Fin (m' + 1),
            (ratH c (u i) (v k))⁻¹ * partialCauchyInvLe c hnm u v k rj := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mixedIzerginMatLe_apply, hri, ↓reduceDIte, hi_eq,
        phiBeta_eq_ratG_sub_beta_div_ratH, div_eq_mul_inv]
      ring
    rw [hsplit, hpc]
    congr 1
    have hsum_eq :
        (∑ k : Fin (m' + 1), (ratH c (u i) (v k))⁻¹ * partialCauchyInvLe c hnm u v k rj) =
          (prodOmitLeft (ratG c) u j (u j) / prodRight (ratG c) (u j) v) *
            ∑ k : Fin (m' + 1),
              ratG c (u j) (v k) * prodOmitRight (ratG c) (v k) v k /
                (ratH c (u i) (v k) * prodLeft (ratG c) u (v k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [partialCauchyInvLe_apply, hrj, ↓reduceDIte, hj_eq, div_eq_mul_inv, mul_inv]
      ring
    rw [hsum_eq, sum_ratG_mul_prodOmitRight_div_ratH_prodLeft hc hnm hv huv huvc huuc i j,
      prodOmitLeft_ratG_self_eq]
    have hpow : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1) = 1 := by
      rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow]
    calc
      β * ((((-1 : ℂ) ^ (n - 1) * prodOmitRight (ratG c) (u j) u j) /
          prodRight (ratG c) (u j) v) *
          ((-1 : ℂ) ^ (n - 1) * prodOmitRight (ratH c) (u i) u i /
            (ratH c (u i) (u j) * prodRight (ratH c) (u i) v)))
          = β * (((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1)) *
              (prodOmitRight (ratG c) (u j) u j / prodRight (ratG c) (u j) v *
                (prodOmitRight (ratH c) (u i) u i /
                  (ratH c (u i) (u j) * prodRight (ratH c) (u i) v)))) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
      _ = β * (prodOmitRight (ratG c) (u j) u j / prodRight (ratG c) (u j) v *
            (prodOmitRight (ratH c) (u i) u i /
              (ratH c (u i) (u j) * prodRight (ratH c) (u i) v))) := by
            rw [hpow, one_mul]

/-- Appendix A.2.2 (`n ≤ m`): under the non-pole and injectivity conditions on `(c, u, v)`, the
mixed rectangular factor `mixedIzerginFactor c β u v` equals
`(prodPair (ratG c) u v)⁻¹ * (modIzerginK2Mat c β u v).det` (for all `β : ℂ`, including `β = 1`).
-/
theorem mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {n m : ℕ} (hnm : n ≤ m) {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) :
    mixedIzerginFactor c β u v = (prodPair (ratG c) u v)⁻¹ * (modIzerginK2Mat c β u v).det := by
  let e := blockEquivLe hnm
  let M : Matrix (Fin m) (Fin m) ℂ := mixedIzerginMatLe c β hnm u v * partialCauchyInvLe c hnm u v
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ M (e (Sum.inl i)) (e (Sum.inl j))
  let B : Matrix (Fin n) (Fin (m - n)) ℂ := Matrix.of fun i j ↦ M (e (Sum.inl i)) (e (Sum.inr j))
  have hM_bot : ∀ (i : Fin (m - n)) (s : Fin m),
      M (e (Sum.inr i)) s = (1 : Matrix (Fin m) (Fin m) ℂ) (e (Sum.inr i)) s := by
    intro i s
    have hnot : ¬ (e (Sum.inr i)).1 < n := blockEquivLe_inr_not_lt hnm i
    have hid := congrFun (congrFun (partialCauchyLe_mul_inv hc hnm hu hv huv) (e (Sum.inr i))) s
    rw [← hid]
    simp only [M, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mixedIzerginMatLe_apply, partialCauchyLe_apply, hnot]
  have hM_blocks : M.submatrix e e = Matrix.fromBlocks A B 0 1 := by
    ext (i | i) (j | j)
    · simp [A]
    · simp [B]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hM_bot]
      rw [Matrix.one_apply_ne (by simp)]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, hM_bot, Matrix.one_apply]
      simp [e.apply_eq_iff_eq]
  have hM_det : M.det = A.det := by
    rw [← Matrix.det_submatrix_equiv_self e M, hM_blocks, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  let d₁ : Fin n → ℂ := fun i ↦ prodOmitRight (ratG c) (u i) u i / prodRight (ratG c) (u i) v
  let D₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d₁
  let D₁_inv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (d₁ i)⁻¹
  let F_diag : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ prodRight (ratF c) (u i) v
  have hd₁_ne : ∀ i : Fin n, d₁ i ≠ 0 := fun i ↦
    div_ne_zero (prodOmitRight_ratG_self_ne_zero hc hu i)
      (prodRight_ratG_ne_zero hc fun k ↦ huv i k)
  have hD₁_mul : D₁ * D₁_inv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D₁, D₁_inv, mul_inv_cancel₀ (hd₁_ne i)]
    · simp [D₁, D₁_inv, hij]
  have hK2_mat : modIzerginK2Mat c β u v = F_diag * D₁ * A * D₁_inv := by
    ext i j
    have hAij := mixedIzerginMatLe_mul_partialCauchyInvLe_topLeft hc β hnm hu hv huv huvc huuc i j
    rw [Matrix.mul_diagonal, Matrix.mul_assoc F_diag D₁ A, Matrix.diagonal_mul,
      Matrix.diagonal_mul]
    simp only [A, Matrix.of_apply, modIzerginK2Mat_apply, d₁]
    dsimp only [M, e]
    rw [hAij]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, prodRight_ratF_eq_mul hc, prodOmitRight_ratF_eq_mul hc]
      have hGi_ne : prodRight (ratG c) (u i) v ≠ 0 := prodRight_ratG_ne_zero hc fun k ↦ huv i k
      have hHi_ne : prodRight (ratH c) (u i) v ≠ 0 := prodRight_ratH_ne_zero hc fun k ↦ huvc i k
      have hGii_ne : prodOmitRight (ratG c) (u i) u i ≠ 0 := prodOmitRight_ratG_self_ne_zero hc hu i
      have hHii_ne : ratH c (u i) (u i) ≠ 0 := by simp [ratH_self hc]
      field_simp [hGi_ne, hHi_ne, hGii_ne, hHii_ne]
    · simp only [hij, ↓reduceIte, prodRight_ratF_eq_mul hc, prodOmitRight_ratF_eq_mul hc]
      have hGi_ne : prodRight (ratG c) (u i) v ≠ 0 := prodRight_ratG_ne_zero hc fun k ↦ huv i k
      have hHi_ne : prodRight (ratH c) (u i) v ≠ 0 := prodRight_ratH_ne_zero hc fun k ↦ huvc i k
      have hGj_ne : prodRight (ratG c) (u j) v ≠ 0 := prodRight_ratG_ne_zero hc fun k ↦ huv j k
      have hGjj_ne : prodOmitRight (ratG c) (u j) u j ≠ 0 := prodOmitRight_ratG_self_ne_zero hc hu j
      have hHij_ne : ratH c (u i) (u j) ≠ 0 := div_ne_zero (huuc i j) hc
      field_simp [hGi_ne, hHi_ne, hGj_ne, hGjj_ne, hHij_ne]
      ring
  have hK2_det : (modIzerginK2Mat c β u v).det = prodPair (ratF c) u v * A.det := by
    have hD_det : D₁.det * D₁_inv.det = 1 := by rw [← Matrix.det_mul, hD₁_mul, Matrix.det_one]
    have hF_det : F_diag.det = prodPair (ratF c) u v := by
      rw [Matrix.det_diagonal]
      rfl
    rw [hK2_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hF_det]
    calc
      prodPair (ratF c) u v * D₁.det * A.det * D₁_inv.det
          = prodPair (ratF c) u v * A.det * (D₁.det * D₁_inv.det) := by ring
      _ = prodPair (ratF c) u v * A.det := by rw [hD_det, mul_one]
  have hC_det : (partialCauchyLe c hnm u v).det * (partialCauchyInvLe c hnm u v).det = 1 := by
    rw [← Matrix.det_mul, partialCauchyLe_mul_inv hc hnm hu hv huv, Matrix.det_one]
  have hden_ne : prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (prodPair_ratG_ne_zero hc huv) (vdmDelta_ne_zero hc hu))
      (vdmDeltaPrime_ne_zero hc hv)
  have hCinv_det : (partialCauchyInvLe c hnm u v).det =
      (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v)⁻¹ := by
    rw [det_partialCauchyLe hc hnm huv] at hC_det
    exact eq_inv_of_mul_eq_one_right hC_det
  have hA_eq : A.det =
      (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v)⁻¹ *
        (mixedIzerginMatLe c β hnm u v).det := by
    rw [← hM_det]
    simp only [M, Matrix.det_mul, hCinv_det]
    ring
  have hF_ne : prodPair (ratF c) u v ≠ 0 := by
    rw [prodPair_ratF_eq_mul hc]
    exact mul_ne_zero (prodPair_ratG_ne_zero hc huv) (prodPair_ratH_ne_zero hc huvc)
  have hH_ne : prodPair (ratH c) u v ≠ 0 := prodPair_ratH_ne_zero hc huvc
  rw [mixedIzerginFactor_eq_le c β hnm u v, div_eq_mul_inv, mul_assoc, ← hA_eq,
    show A.det = (modIzerginK2Mat c β u v).det / prodPair (ratF c) u v by
      rw [hK2_det, mul_div_cancel_left₀ _ hF_ne],
    prodPair_ratF_eq_mul hc]
  field_simp [hH_ne]

/-- Appendix A.2.2 (`n ≤ m`), scaled `(1 - β)^(m - n)` form matching `\ref{K2}`:
`(1 - β) ^ (m - n) * mixedIzerginFactor c β u v = (prodPair (ratG c) u v)⁻¹ * modIzerginK2 c β u v`
(for all `β : ℂ`, including `β = 1`). -/
theorem pow_one_sub_mul_mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK2 {c : ℂ} (hc : c ≠ 0)
    (β : ℂ) {n m : ℕ} (hnm : n ≤ m) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (huvc : ∀ i j, u i - v j + c ≠ 0) (huuc : ∀ i j, u i - u j + c ≠ 0) :
    (1 - β) ^ (m - n) * mixedIzerginFactor c β u v =
      (prodPair (ratG c) u v)⁻¹ * modIzerginK2 c β u v := by
  have hzpow : (1 - β) ^ ((m : ℤ) - (n : ℤ)) = (1 - β) ^ (m - n) := by
    rw [← Int.ofNat_sub hnm, zpow_natCast]
  rw [mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat hc β hnm hu hv huv huvc huuc,
    modIzerginK2_apply, hzpow]
  ring

/-! ### 3. Appendix A.2.2 equivalence for `m ≤ n` -/

private lemma prodOmitLeft_ratG_self_ne_zero {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ}
    (hu : Function.Injective u) (k : Fin n) : prodOmitLeft (ratG c) u k (u k) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    div_ne_zero hc (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hp).1 (hu h))

private lemma prodOmitRight_ratG_sub_self (c : ℂ) {m : ℕ} (v : Fin m → ℂ) (k : Fin m) :
    prodOmitRight (ratG c) (v k - c) (fun q ↦ v q - c) k = prodOmitRight (ratG c) (v k) v k := by
  simp only [prodOmitRight_apply, ratG_def]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

private lemma prodRight_ratG_sub (c z : ℂ) {m : ℕ} (v : Fin m → ℂ) :
    prodRight (ratG c) z (fun q ↦ v q - c) = (prodRight (ratH c) z v)⁻¹ := by
  simp only [prodRight_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [ratH_eq_inv_ratG_sub, inv_inv]

private lemma prodLeft_ratG_sub (c : ℂ) {n : ℕ} (u : Fin n → ℂ) (z : ℂ) :
    prodLeft (ratG c) u (z - c) = (prodLeft (ratH c) u z)⁻¹ := by
  simp only [prodLeft_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [ratH_eq_inv_ratG_sub, inv_inv]

private lemma prodOmitRight_ratH_v_eq_div {c : ℂ} (hc : c ≠ 0) {m : ℕ} (v : Fin m → ℂ)
    (hvvc : ∀ k l, v k - v l + c ≠ 0) (j i : Fin m) :
    prodOmitRight (ratH c) (v j) v i =
      prodOmitRight (ratH c) (v j) v j / ratH c (v j) (v i) := by
  have hsplit_j : prodRight (ratH c) (v j) v =
      ratH c (v j) (v j) * prodOmitRight (ratH c) (v j) v j :=
    (Finset.mul_prod_erase Finset.univ (fun q ↦ ratH c (v j) (v q)) (Finset.mem_univ j)).symm
  have hsplit_i : prodRight (ratH c) (v j) v =
      ratH c (v j) (v i) * prodOmitRight (ratH c) (v j) v i :=
    (Finset.mul_prod_erase Finset.univ (fun q ↦ ratH c (v j) (v q)) (Finset.mem_univ i)).symm
  rw [ratH_self hc, one_mul] at hsplit_j
  have hji_ne : ratH c (v j) (v i) ≠ 0 := div_ne_zero (hvvc j i) hc
  rw [eq_div_iff hji_ne, mul_comm, ← hsplit_i, hsplit_j]

private lemma prod_sub_self_eq_pow_div_prodOmitLeft {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ}
    (hu : Function.Injective u) (k : Fin n) :
    (∏ p : Fin n with p ≠ k, (u k - u p)) =
      (-1 : ℂ) ^ (n - 1) * c ^ (n - 1) / prodOmitLeft (ratG c) u k (u k) := by
  have hcard : ((Finset.univ : Finset (Fin n)).erase k).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  have hfilt : ({p : Fin n | p ≠ k} : Finset (Fin n)) = Finset.univ.erase k := by ext p; simp
  have hprod_ne : (∏ p : Fin n with p ≠ k, (u k - u p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact sub_ne_zero.mpr fun h ↦ hp (hu h).symm
  have hpol : prodOmitLeft (ratG c) u k (u k) =
      (-1 : ℂ) ^ (n - 1) * c ^ (n - 1) / ∏ p : Fin n with p ≠ k, (u k - u p) := by
    rw [prodOmitLeft_apply]
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n)).erase k,
        ratG c (u p) (u k) = (-c) / (u k - u p) := fun p _ ↦ by
      rw [ratG_def, show u p - u k = -(u k - u p) by ring, div_neg, neg_div]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, hcard, ← hfilt,
      neg_eq_neg_one_mul, mul_pow]
  rw [hpol, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc)

private lemma prodLeft_ratG_eq_pow_div {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ} {w : ℂ}
    (huw : ∀ k, u k ≠ w) :
    (∏ k : Fin n, (w - u k)) = (-1 : ℂ) ^ n * c ^ n / prodLeft (ratG c) u w := by
  have hprod_ne : (∏ k : Fin n, (w - u k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (huw k).symm
  have hpol : prodLeft (ratG c) u w = (-1 : ℂ) ^ n * c ^ n / ∏ k : Fin n, (w - u k) := by
    rw [prodLeft_apply]
    have hterm : ∀ k : Fin n, ratG c (u k) w = (-c) / (w - u k) := fun k ↦ by
      rw [ratG_def, show u k - w = -(w - u k) by ring, div_neg, neg_div]
    rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_fin, neg_eq_neg_one_mul, mul_pow]
  rw [hpol, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc)

private lemma sum_ratG_mul_prodOmitLeft_mul_prodRight_div_ratH {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hmn : m ≤ n) {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u)
    (huv : ∀ p k, u p ≠ v k) (huvc : ∀ p k, u p - v k + c ≠ 0)
    (hvvc : ∀ k l, v k - v l + c ≠ 0) (i j : Fin m) :
    ∑ k : Fin n,
        ratG c (u k) (v j) * prodOmitLeft (ratG c) u k (u k) * prodRight (ratH c) (u k) v /
          ratH c (u k) (v i) =
      prodLeft (ratG c) u (v j) * prodOmitRight (ratH c) (v j) v j / ratH c (v j) (v i) := by
  have hm1 : 1 ≤ m := Nat.one_le_of_lt i.2
  have hn1 : 1 ≤ n := hm1.trans hmn
  let a : Fin (n + 1) → ℂ := Fin.snoc u (v j)
  have ha : Function.Injective a := by
    intro r s
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun s' ↦ ?_) s <;>
      intro hrs
    · rfl
    · simp only [a, Fin.snoc_last, Fin.snoc_castSucc] at hrs
      exact (huv s' j hrs.symm).elim
    · simp only [a, Fin.snoc_last, Fin.snoc_castSucc] at hrs
      exact (huv r' j hrs).elim
    · simp only [a, Fin.snoc_castSucc] at hrs
      exact congr_arg Fin.castSucc (hu hrs)
  let P : Polynomial ℂ :=
    Polynomial.C (c⁻¹ ^ (m - 1)) *
      ∏ q ∈ (Finset.univ : Finset (Fin m)).erase i, (Polynomial.X - Polynomial.C (v q - c))
  have hP_eval : ∀ z : ℂ,
      P.eval z =
        c⁻¹ ^ (m - 1) * ∏ q ∈ (Finset.univ : Finset (Fin m)).erase i, (z - (v q - c)) := by
    intro z
    simp [P, Polynomial.eval_prod]
  have hP_deg : P ≠ 0 → P.natDegree + 1 < n + 1 := fun _ ↦ by
    have hcard : ((Finset.univ : Finset (Fin m)).erase i).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hd1 : P.natDegree ≤
        (∏ q ∈ (Finset.univ : Finset (Fin m)).erase i,
          (Polynomial.X - Polynomial.C (v q - c))).natDegree :=
      Polynomial.natDegree_C_mul_le (c⁻¹ ^ (m - 1)) _
    have hd2 := (poly_natDegree_prod_X_sub_C_le ((Finset.univ : Finset (Fin m)).erase i)
      (fun q ↦ v q - c)).trans_eq hcard
    have hd := hd1.trans hd2
    omega
  have hres := sum_ratSimpleResidue_eq_zero ha hP_deg
  rw [Fin.sum_univ_castSucc] at hres
  have hP_ratH : ∀ z : ℂ, P.eval z = prodOmitRight (ratH c) z v i := by
    intro z
    have hcard : ((Finset.univ : Finset (Fin m)).erase i).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [hP_eval, prodOmitRight_apply]
    simp_rw [ratH_def, show ∀ q, z - (v q - c) = z - v q + c by intro q; ring]
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard, div_eq_mul_inv, inv_pow, mul_comm]
  have hden_last : (∏ r : Fin (n + 1) with r ≠ Fin.last n, (a (Fin.last n) - a r)) =
      (-1 : ℂ) ^ n * c ^ n / prodLeft (ratG c) u (v j) := by
    have hset : ({r : Fin (n + 1) | r ≠ Fin.last n} : Finset (Fin (n + 1))) =
        Finset.univ.map Fin.castSuccEmb := by
      ext r
      refine Fin.lastCases ?_ (fun q ↦ ?_) r
      · simp
      · simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, a, Fin.snoc_last, Fin.snoc_castSucc]
    exact prodLeft_ratG_eq_pow_div hc fun k ↦ huv k j
  have hden_cast : ∀ k : Fin n,
      (∏ r : Fin (n + 1) with r ≠ k.castSucc, (a k.castSucc - a r)) =
        (-1 : ℂ) ^ (n - 1) * c ^ n /
          (ratG c (u k) (v j) * prodOmitLeft (ratG c) u k (u k)) := by
    intro k
    have hset : ({r : Fin (n + 1) | r ≠ k.castSucc} : Finset (Fin (n + 1))) =
        insert (Fin.last n) (({p : Fin n | p ≠ k} : Finset (Fin n)).map Fin.castSuccEmb) := by
      ext r
      refine Fin.lastCases ?_ (fun p ↦ ?_) r
      · simp [(Fin.castSucc_ne_last k).symm]
      · simp [Fin.castSucc_ne_last]
    have hnot : Fin.last n ∉ ({p : Fin n | p ≠ k} : Finset (Fin n)).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_insert hnot, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, a, Fin.snoc_last, Fin.snoc_castSucc]
    rw [prod_sub_self_eq_pow_div_prodOmitLeft hc hu k]
    have hgj_ne : ratG c (u k) (v j) ≠ 0 := div_ne_zero hc (sub_ne_zero.mpr (huv k j))
    have hsub : u k - v j = c / ratG c (u k) (v j) := by rw [ratG_def, div_div_cancel₀ hc]
    have hpow : c * c ^ (n - 1) = c ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn1]
    rw [hsub]
    calc
      (c / ratG c (u k) (v j)) *
          ((-1 : ℂ) ^ (n - 1) * c ^ (n - 1) / prodOmitLeft (ratG c) u k (u k))
          = (-1 : ℂ) ^ (n - 1) * (c * c ^ (n - 1)) /
              (ratG c (u k) (v j) * prodOmitLeft (ratG c) u k (u k)) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
      _ = (-1 : ℂ) ^ (n - 1) * c ^ n /
            (ratG c (u k) (v j) * prodOmitLeft (ratG c) u k (u k)) := by rw [hpow]
  have hterm_cast : ∀ k : Fin n,
      (-1 : ℂ) ^ (n - 1) * c ^ n * ratSimpleResidue P a k.castSucc =
        ratG c (u k) (v j) * prodOmitLeft (ratG c) u k (u k) * prodRight (ratH c) (u k) v /
          ratH c (u k) (v i) := by
    intro k
    have ha_k : a k.castSucc = u k := by simp [a]
    have hsplit : prodRight (ratH c) (u k) v =
        ratH c (u k) (v i) * prodOmitRight (ratH c) (u k) v i :=
      (Finset.mul_prod_erase Finset.univ (fun q ↦ ratH c (u k) (v q)) (Finset.mem_univ i)).symm
    have hHi_ne : ratH c (u k) (v i) ≠ 0 := div_ne_zero (huvc k i) hc
    have hS_ne : (-1 : ℂ) ^ (n - 1) * c ^ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc)
    rw [ratSimpleResidue_def, hden_cast k, ha_k, hP_ratH,
      show prodOmitRight (ratH c) (u k) v i = prodRight (ratH c) (u k) v / ratH c (u k) (v i) from
        eq_div_of_mul_eq hHi_ne (by rw [mul_comm, ← hsplit])]
    set R := ratG c (u k) (v j) * prodOmitLeft (ratG c) u k (u k)
    set H := prodRight (ratH c) (u k) v
    set D := ratH c (u k) (v i)
    field_simp [hS_ne, hHi_ne]
  have hterm_last : (-1 : ℂ) ^ (n - 1) * c ^ n * ratSimpleResidue P a (Fin.last n) =
      -(prodLeft (ratG c) u (v j) * prodOmitRight (ratH c) (v j) v j / ratH c (v j) (v i)) := by
    have ha_last : a (Fin.last n) = v j := by simp [a]
    have hneg_pow : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
      ring
    have hS_ne : (-1 : ℂ) ^ (n - 1) * c ^ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc)
    have hD_ne : ratH c (v j) (v i) ≠ 0 := div_ne_zero (hvvc j i) hc
    rw [ratSimpleResidue_def, hden_last, ha_last, hP_ratH,
      prodOmitRight_ratH_v_eq_div hc v hvvc j i, hneg_pow]
    set G := prodLeft (ratG c) u (v j)
    set H := prodOmitRight (ratH c) (v j) v j
    set D := ratH c (v j) (v i)
    field_simp [hS_ne, hD_ne]
  have hmul := congrArg (((-1 : ℂ) ^ (n - 1) * c ^ n) * ·) hres
  rw [mul_add, Finset.mul_sum, mul_zero] at hmul
  simp_rw [hterm_cast] at hmul
  rw [hterm_last, ← sub_eq_add_neg, sub_eq_zero] at hmul
  exact hmul

private def blockEquivGe {n m : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))

private lemma blockEquivGe_inl {n m : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (blockEquivGe hmn (Sum.inl i)).1 = i.1 := by
  simp [blockEquivGe]

private lemma blockEquivGe_inr {n m : ℕ} (hmn : m ≤ n) (i : Fin (n - m)) :
    (blockEquivGe hmn (Sum.inr i)).1 = m + i.1 := by
  simp [blockEquivGe]

private lemma blockEquivGe_inl_lt {n m : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (blockEquivGe hmn (Sum.inl i)).1 < m := by
  rw [blockEquivGe_inl]; exact i.isLt

private lemma blockEquivGe_inr_not_lt {n m : ℕ} (hmn : m ≤ n) (i : Fin (n - m)) :
    ¬ (blockEquivGe hmn (Sum.inr i)).1 < m := by
  rw [blockEquivGe_inr]; omega

private lemma shiftedPartialCauchyInvGe_mul_mixedIzerginMatGe_topLeft {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {n m : ℕ} (hmn : m ≤ n) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (huvc : ∀ i j, u i - v j + c ≠ 0) (hvvc : ∀ k l, v k - v l + c ≠ 0) (i j : Fin m) :
    (shiftedPartialCauchyInvGe c hmn u v * mixedIzerginMatGe c β hmn u v)
        (blockEquivGe hmn (Sum.inl i)) (blockEquivGe hmn (Sum.inl j)) =
      (if i = j then -β else 0) +
        (prodLeft (ratH c) u (v i) * prodOmitRight (ratG c) (v i) v i) *
          (prodLeft (ratG c) u (v j) * prodOmitRight (ratH c) (v j) v j / ratH c (v j) (v i)) :=
  by
    have hn1 : 1 ≤ n := (Nat.one_le_of_lt i.2).trans hmn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let ri : Fin (n' + 1) := blockEquivGe hmn (Sum.inl i)
    let rj : Fin (n' + 1) := blockEquivGe hmn (Sum.inl j)
    have hri : ri.1 < m := blockEquivGe_inl_lt hmn i
    have hrj : rj.1 < m := blockEquivGe_inl_lt hmn j
    have hi_eq : (⟨ri.1, hri⟩ : Fin m) = i := Fin.ext (blockEquivGe_inl hmn i)
    have hj_eq : (⟨rj.1, hrj⟩ : Fin m) = j := Fin.ext (blockEquivGe_inl hmn j)
    have hr_iff : ri = rj ↔ i = j := (blockEquivGe hmn).apply_eq_iff_eq.trans Sum.inl.inj_iff
    have hpc :
        (∑ k : Fin (n' + 1),
          shiftedPartialCauchyInvGe c hmn u v ri k * (ratH c (u k) (v j))⁻¹) =
          if i = j then 1 else 0 := by
      have hid := congrFun (congrFun (shiftedPartialCauchyInvGe_mul hc hmn hu hv huvc) ri) rj
      rw [Matrix.mul_apply, Matrix.one_apply] at hid
      simp only [hr_iff] at hid
      rw [← hid]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [shiftedPartialCauchyGe_apply, hrj, hj_eq]
    rw [Matrix.mul_apply]
    have hsplit :
        (∑ k : Fin (n' + 1),
          shiftedPartialCauchyInvGe c hmn u v ri k * mixedIzerginMatGe c β hmn u v k rj) =
        (-β) * (∑ k : Fin (n' + 1),
          shiftedPartialCauchyInvGe c hmn u v ri k * (ratH c (u k) (v j))⁻¹) +
          ∑ k : Fin (n' + 1),
            shiftedPartialCauchyInvGe c hmn u v ri k * ratG c (u k) (v j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mixedIzerginMatGe_apply, hrj, ↓reduceDIte, hj_eq,
        phiBeta_eq_ratG_sub_beta_div_ratH, div_eq_mul_inv]
      ring
    rw [hsplit, hpc]
    have hfirst : -β * (if i = j then (1 : ℂ) else 0) = if i = j then -β else 0 := by
      split_ifs <;> ring
    rw [hfirst]
    congr 1
    have hsum_eq :
        (∑ k : Fin (n' + 1), shiftedPartialCauchyInvGe c hmn u v ri k * ratG c (u k) (v j)) =
          (prodLeft (ratH c) u (v i) * prodOmitRight (ratG c) (v i) v i) *
            ∑ k : Fin (n' + 1),
              ratG c (u k) (v j) * prodOmitLeft (ratG c) u k (u k) * prodRight (ratH c) (u k) v /
                ratH c (u k) (v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hgk : ratG c (u k) (v i - c) = (ratH c (u k) (v i))⁻¹ := by
        rw [ratH_eq_inv_ratG_sub, inv_inv]
      simp only [shiftedPartialCauchyInvGe_apply, partialCauchyInvGe_apply, hri, ↓reduceDIte,
        hi_eq, prodOmitRight_ratG_sub_self, prodRight_ratG_sub, prodLeft_ratG_sub, hgk]
      simp only [div_eq_mul_inv, inv_inv, mul_inv]
      ring
    rw [hsum_eq,
      sum_ratG_mul_prodOmitLeft_mul_prodRight_div_ratH hc hmn hu huv huvc hvvc i j]

/-- Appendix A.2.2 (`m ≤ n`): under the non-pole and injectivity conditions on `(c, u, v)`, the
mixed rectangular factor `mixedIzerginFactor c β u v` equals
`(prodPair (ratG c) u v)⁻¹ * modIzerginK1 c β u v`. -/
theorem mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1 {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {n m : ℕ} (hmn : m ≤ n) {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    mixedIzerginFactor c β u v = (prodPair (ratG c) u v)⁻¹ * modIzerginK1 c β u v := by
  let e := blockEquivGe hmn
  let M : Matrix (Fin n) (Fin n) ℂ :=
    shiftedPartialCauchyInvGe c hmn u v * mixedIzerginMatGe c β hmn u v
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ M (e (Sum.inl i)) (e (Sum.inl j))
  let C : Matrix (Fin (n - m)) (Fin m) ℂ := Matrix.of fun i j ↦ M (e (Sum.inr i)) (e (Sum.inl j))
  have hM_right : ∀ (r : Fin n) (j : Fin (n - m)),
      M r (e (Sum.inr j)) = (1 : Matrix (Fin n) (Fin n) ℂ) r (e (Sum.inr j)) := by
    intro r j
    have hnot : ¬ (e (Sum.inr j)).1 < m := blockEquivGe_inr_not_lt hmn j
    have hid := congrFun (congrFun (shiftedPartialCauchyInvGe_mul hc hmn hu hv huvc) r)
      (e (Sum.inr j))
    rw [← hid]
    simp only [M, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mixedIzerginMatGe_apply, shiftedPartialCauchyGe_apply, hnot]
  have hM_blocks : M.submatrix e e = Matrix.fromBlocks A 0 C 1 := by
    ext (i | i) (j | j)
    · simp [A]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hM_right]
      rw [Matrix.one_apply_ne (by simp)]
    · simp [C]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, hM_right, Matrix.one_apply]
      simp [e.apply_eq_iff_eq]
  have hM_det : M.det = A.det := by
    rw [← Matrix.det_submatrix_equiv_self e M, hM_blocks, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one]
  let d₂ : Fin m → ℂ := fun k ↦ prodLeft (ratH c) u (v k) * prodOmitRight (ratG c) (v k) v k
  let D₂ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal d₂
  let D₂_inv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ (d₂ k)⁻¹
  have hd₂_ne : ∀ k : Fin m, d₂ k ≠ 0 := fun k ↦
    mul_ne_zero (prodLeft_ratH_ne_zero hc fun p ↦ huvc p k)
      (prodOmitRight_ratG_self_ne_zero hc hv k)
  have hD₂_mul : D₂_inv * D₂ = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D₂, D₂_inv, inv_mul_cancel₀ (hd₂_ne i)]
    · simp [D₂, D₂_inv, hij]
  have hK1_mat : (modIzerginK1Mat c β u v)ᵀ = D₂_inv * A * D₂ := by
    ext i j
    have hAij :=
      shiftedPartialCauchyInvGe_mul_mixedIzerginMatGe_topLeft hc β hmn hu hv huv huvc hvvc i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.transpose_apply, modIzerginK1Mat_apply, A, Matrix.of_apply, d₂]
    dsimp only [M, e]
    rw [hAij]
    have hLi_ne : prodLeft (ratH c) u (v i) ≠ 0 := prodLeft_ratH_ne_zero hc fun p ↦ huvc p i
    have hRi_ne : prodOmitRight (ratG c) (v i) v i ≠ 0 := prodOmitRight_ratG_self_ne_zero hc hv i
    have hLj_ne : prodLeft (ratH c) u (v j) ≠ 0 := prodLeft_ratH_ne_zero hc fun p ↦ huvc p j
    have hRj_ne : prodOmitRight (ratG c) (v j) v j ≠ 0 := prodOmitRight_ratG_self_ne_zero hc hv j
    have hHji_ne : ratH c (v j) (v i) ≠ 0 := div_ne_zero (hvvc j i) hc
    rw [prodLeft_ratF_eq_mul hc, prodOmitRight_ratF_eq_mul hc]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [hLi_ne, hRi_ne, hHji_ne]
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp only [hij, hji, ↓reduceIte]
      field_simp [hLi_ne, hRi_ne, hLj_ne, hRj_ne, hHji_ne]
      ring
  have hK1_det : modIzerginK1 c β u v = A.det := by
    have hD_det : D₂_inv.det * D₂.det = 1 := by rw [← Matrix.det_mul, hD₂_mul, Matrix.det_one]
    rw [modIzerginK1_apply, ← Matrix.det_transpose, hK1_mat, Matrix.det_mul, Matrix.det_mul]
    calc
      D₂_inv.det * A.det * D₂.det = A.det * (D₂_inv.det * D₂.det) := by ring
      _ = A.det := by rw [hD_det, mul_one]
  have hC_det :
      (shiftedPartialCauchyInvGe c hmn u v).det * (shiftedPartialCauchyGe c hmn u v).det = 1 := by
    rw [← Matrix.det_mul, shiftedPartialCauchyInvGe_mul hc hmn hu hv huvc, Matrix.det_one]
  have hvdm_ne : vdmDelta c u * vdmDeltaPrime c v ≠ 0 :=
    mul_ne_zero (vdmDelta_ne_zero hc hu) (vdmDeltaPrime_ne_zero hc hv)
  have hH_ne : prodPair (ratH c) u v ≠ 0 := prodPair_ratH_ne_zero hc huvc
  have hCinv_det : (shiftedPartialCauchyInvGe c hmn u v).det =
      prodPair (ratH c) u v / (vdmDelta c u * vdmDeltaPrime c v) := by
    rw [det_shiftedPartialCauchyGe hc hmn huvc] at hC_det
    refine eq_div_of_mul_eq hvdm_ne ?_
    calc
      (shiftedPartialCauchyInvGe c hmn u v).det * (vdmDelta c u * vdmDeltaPrime c v)
          = (shiftedPartialCauchyInvGe c hmn u v).det *
              (vdmDelta c u * vdmDeltaPrime c v / prodPair (ratH c) u v) * prodPair (ratH c) u v :=
            by field_simp [hH_ne]
      _ = prodPair (ratH c) u v := by rw [hC_det, one_mul]
  have hA_eq : A.det =
      prodPair (ratH c) u v / (vdmDelta c u * vdmDeltaPrime c v) *
        (mixedIzerginMatGe c β hmn u v).det := by
    rw [← hM_det]
    simp only [M, Matrix.det_mul, hCinv_det]
  have hG_ne : prodPair (ratG c) u v ≠ 0 := prodPair_ratG_ne_zero hc huv
  rw [mixedIzerginFactor_eq_ge c β hmn u v, hK1_det, hA_eq]
  field_simp [hG_ne, hvdm_ne]

/-! ### 4. Square-lattice coincidences (`n = m`) and non-vacuity witnesses -/

/-- Square-lattice coincidence (`n = m`): `modIzerginK3 c β u v = modIzerginK1 c β u v`. -/
theorem modIzerginK3_eq_modIzerginK1 {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n : ℕ} {u v : Fin n → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (huvc : ∀ i j, u i - v j + c ≠ 0) (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    modIzerginK3 c β u v = modIzerginK1 c β u v := by
  have hpp : prodPair (ratG c) u v ≠ 0 := prodPair_ratG_ne_zero hc huv
  have h1 := mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3 c β u v
  have h2 :=
    mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1 hc β (le_refl n) hu hv huv huvc hvvc
  exact mul_left_cancel₀ (inv_ne_zero hpp) (h1.symm.trans h2)

/-- Square-lattice coincidence (`n = m`): `modIzerginK3 c β u v = (modIzerginK2Mat c β u v).det`
(valid for all `β : ℂ`, including `β = 1`). -/
theorem modIzerginK3_eq_det_modIzerginK2Mat {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n : ℕ}
    {u v : Fin n → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0)
    (huuc : ∀ i j, u i - u j + c ≠ 0) :
    modIzerginK3 c β u v = (modIzerginK2Mat c β u v).det := by
  have hpp : prodPair (ratG c) u v ≠ 0 := prodPair_ratG_ne_zero hc huv
  have h1 := mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3 c β u v
  have h2 :=
    mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat hc β (le_refl n) hu hv huv huvc huuc
  exact mul_left_cancel₀ (inv_ne_zero hpp) (h1.symm.trans h2)

/-- Square-lattice coincidence (`n = m`): `modIzerginK3 c β u v = modIzerginK2 c β u v`
(valid for all `β : ℂ`, including `β = 1`). -/
theorem modIzerginK3_eq_modIzerginK2 {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n : ℕ} {u v : Fin n → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (huvc : ∀ i j, u i - v j + c ≠ 0) (huuc : ∀ i j, u i - u j + c ≠ 0) :
    modIzerginK3 c β u v = modIzerginK2 c β u v := by
  rw [modIzerginK2_apply, sub_self, zpow_zero, one_mul]
  exact modIzerginK3_eq_det_modIzerginK2Mat hc β hu hv huv huvc huuc

/-- Square-lattice coincidence (`n = m`): `modIzerginK1 c β u v = modIzerginK2 c β u v`. -/
theorem modIzerginK1_eq_modIzerginK2 {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n : ℕ} {u v : Fin n → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (huvc : ∀ i j, u i - v j + c ≠ 0) (huuc : ∀ i j, u i - u j + c ≠ 0)
    (hvvc : ∀ k l, v k - v l + c ≠ 0) :
    modIzerginK1 c β u v = modIzerginK2 c β u v :=
  (modIzerginK3_eq_modIzerginK1 hc β hu hv huv huvc hvvc).symm.trans
    (modIzerginK3_eq_modIzerginK2 hc β hu hv huv huvc huuc)

/-- Non-vacuity witness (`Fin 1 × Fin 2`): joint satisfiability of the `n ≤ m` non-pole hypotheses
at `c = 1`, `u = ![0]`, `v = ![2, 4]`, `β = 2`, with nonzero partition factor `-13`. -/
theorem nonvacuity_rect_le :
    let c : ℂ := 1
    let β : ℂ := 2
    let u : Fin 1 → ℂ := ![0]
    let v : Fin 2 → ℂ := ![2, 4]
    c ≠ 0 ∧ (1 : ℕ) ≤ 2 ∧ Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i j, u i - v j + c ≠ 0) ∧ (∀ i j, u i - u j + c ≠ 0) ∧
      mixedIzerginFactor c β u v = -13 ∧ mixedIzerginFactor c β u v ≠ 0 := by
  let c : ℂ := 1
  let β : ℂ := 2
  let u : Fin 1 → ℂ := ![0]
  let v : Fin 2 → ℂ := ![2, 4]
  have hc : c ≠ 0 := one_ne_zero
  have hu : Function.Injective u := fun i j _ ↦ Fin.ext (by omega)
  have hv : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have huv : ∀ i j, u i ≠ v j := fun i j ↦ by
    fin_cases i; fin_cases j <;> norm_num [u, v]
  have huvc : ∀ i j, u i - v j + c ≠ 0 := fun i j ↦ by
    fin_cases i; fin_cases j <;> norm_num [c, u, v]
  have huuc : ∀ i j, u i - u j + c ≠ 0 := fun i j ↦ by
    fin_cases i; fin_cases j; norm_num [c, u]
  have heq :=
    mixedIzerginFactor_eq_inv_prodPair_mul_det_modIzerginK2Mat hc β (by omega) hu hv huv huvc huuc
  have hval : (prodPair (ratG c) u v)⁻¹ * (modIzerginK2Mat c β u v).det = -13 := by
    rw [prodPair_apply, Fin.prod_univ_one, Fin.prod_univ_two, Matrix.det_fin_one]
    norm_num [c, β, u, v, ratG_def, ratF_def, ratH_def]
  rw [hval] at heq
  refine ⟨hc, by omega, hu, hv, huv, huvc, huuc, heq, ?_⟩
  rw [heq]; norm_num

/-- Non-vacuity witness (`Fin 2 × Fin 1`): joint satisfiability of the `m ≤ n` non-pole hypotheses
at `c = 1`, `u = ![0, 2]`, `v = ![-2]`, `β = 2`, with nonzero partition factor `-1`. -/
theorem nonvacuity_rect_ge :
    let c : ℂ := 1
    let β : ℂ := 2
    let u : Fin 2 → ℂ := ![0, 2]
    let v : Fin 1 → ℂ := ![-2]
    c ≠ 0 ∧ (1 : ℕ) ≤ 2 ∧ Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i j, u i - v j + c ≠ 0) ∧ (∀ k l, v k - v l + c ≠ 0) ∧
      mixedIzerginFactor c β u v = -1 ∧ mixedIzerginFactor c β u v ≠ 0 := by
  let c : ℂ := 1
  let β : ℂ := 2
  let u : Fin 2 → ℂ := ![0, 2]
  let v : Fin 1 → ℂ := ![-2]
  have hc : c ≠ 0 := one_ne_zero
  have hu : Function.Injective u := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u]
  have hv : Function.Injective v := fun i j _ ↦ Fin.ext (by omega)
  have huv : ∀ i j, u i ≠ v j := fun i j ↦ by
    fin_cases i <;> (fin_cases j; norm_num [u, v])
  have huvc : ∀ i j, u i - v j + c ≠ 0 := fun i j ↦ by
    fin_cases i <;> (fin_cases j; norm_num [c, u, v])
  have hvvc : ∀ k l, v k - v l + c ≠ 0 := fun k l ↦ by
    fin_cases k; fin_cases l; norm_num [c, v]
  have heq :=
    mixedIzerginFactor_eq_inv_prodPair_mul_modIzerginK1 hc β (by omega) hu hv huv huvc hvvc
  have hval : (prodPair (ratG c) u v)⁻¹ * modIzerginK1 c β u v = -1 := by
    rw [prodPair_apply, modIzerginK1_apply, Matrix.det_fin_one, Fin.prod_univ_two,
      Fin.prod_univ_one]
    simp only [modIzerginK1Mat_apply, Fin.isValue, ↓reduceIte, prodLeft_apply, Fin.prod_univ_two,
      prodOmitRight_apply]
    norm_num [c, β, u, v, ratG_def, ratF_def, ratH_def]
  rw [hval] at heq
  refine ⟨hc, by omega, hu, hv, huv, huvc, hvvc, heq, ?_⟩
  rw [heq]; norm_num

/-- Non-vacuity witness (`Fin 2 × Fin 2`): joint satisfiability of all square-lattice non-pole
hypotheses at `c = 1`, `u = ![0, 2]`, `v = ![-2, -4]`, `β = 2`, with `K_3 = K_1 = K_2 = -67 / 192`
and nonzero `mixedIzerginFactor c β u v = -67`. -/
theorem nonvacuity_square :
    let c : ℂ := 1
    let β : ℂ := 2
    let u : Fin 2 → ℂ := ![0, 2]
    let v : Fin 2 → ℂ := ![-2, -4]
    c ≠ 0 ∧ Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i j, u i - v j + c ≠ 0) ∧
      (∀ i j, u i - u j + c ≠ 0) ∧ (∀ k l, v k - v l + c ≠ 0) ∧
      modIzerginK3 c β u v = modIzerginK1 c β u v ∧
      modIzerginK3 c β u v = modIzerginK2 c β u v ∧
      mixedIzerginFactor c β u v = -67 ∧ mixedIzerginFactor c β u v ≠ 0 := by
  let c : ℂ := 1
  let β : ℂ := 2
  let u : Fin 2 → ℂ := ![0, 2]
  let v : Fin 2 → ℂ := ![-2, -4]
  have hc : c ≠ 0 := one_ne_zero
  have hu : Function.Injective u := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u]
  have hv : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have huv : ∀ i j, u i ≠ v j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [u, v]
  have huvc : ∀ i j, u i - v j + c ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [c, u, v]
  have huuc : ∀ i j, u i - u j + c ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [c, u]
  have hvvc : ∀ k l, v k - v l + c ≠ 0 := fun k l ↦ by
    fin_cases k <;> fin_cases l <;> norm_num [c, v]
  have h31 := modIzerginK3_eq_modIzerginK1 hc β hu hv huv huvc hvvc
  have h32 := modIzerginK3_eq_modIzerginK2 hc β hu hv huv huvc huuc
  have hfac := mixedIzerginFactor_self_eq_inv_prodPair_mul_modIzerginK3 c β u v
  have hk3 : modIzerginK3 c β u v = -67 / 192 := by
    rw [modIzerginK3_apply, Matrix.det_fin_two, prodPair_apply, vdmDelta_eq_prod_sub_div,
      vdmDeltaPrime_eq_prod_sub_div]
    simp_rw [Fin.prod_univ_two, Matrix.of_apply]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
    rw [h0, h1]
    norm_num [c, β, u, v, ratH_def, phiBeta_def]
  have hpp : prodPair (ratG c) u v = 1 / 192 := by
    rw [prodPair_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [c, u, v, ratG_def]
  have heq : mixedIzerginFactor c β u v = -67 := by
    rw [hfac, hk3, hpp]
    norm_num
  refine ⟨hc, hu, hv, huv, huvc, huuc, hvvc, h31, h32, heq, ?_⟩
  rw [heq]; norm_num

/-- Non-vacuity witness for `rankOnePrefactor_eq_div_one_sub_twistBeta`: nondegenerate rank-one
boundary twists with `tr(B Ĉ) ≠ 0`, `twistBeta B Chat ≠ 1`, and nonzero prefactor. -/
theorem nonvacuity_rankOnePrefactor :
    let e : SpinSpace := ![1, 1]
    let w : SpinSpace := ![1, 0]
    let s : SpinSpace := ![1, 0]
    let nVec : SpinSpace := ![1, 1]
    let B := rankOneTwist e w
    let Chat := rankOneTwist s nVec
    (B * Chat).trace ≠ 0 ∧ twistBeta B Chat ≠ 1 ∧ rankOnePrefactor 1 2 B Chat = 2 ∧
      rankOnePrefactor 1 2 B Chat = B.trace ^ 1 * Chat.trace ^ 2 / (1 - twistBeta B Chat) ^ 1 := by
  let e : SpinSpace := ![1, 1]
  let w : SpinSpace := ![1, 0]
  let s : SpinSpace := ![1, 0]
  let nVec : SpinSpace := ![1, 1]
  let B := rankOneTwist e w
  let Chat := rankOneTwist s nVec
  have hBC : (B * Chat).trace ≠ 0 := by
    rw [trace_rankOneTwist_mul]
    norm_num [e, w, s, nVec]
  have hbeta : twistBeta B Chat ≠ 1 := by
    rw [twistBeta_def, trace_rankOneTwist, trace_rankOneTwist, trace_rankOneTwist_mul]
    norm_num [e, w, s, nVec]
  have hval : rankOnePrefactor 1 2 B Chat = 2 := by
    rw [rankOnePrefactor_apply, trace_rankOneTwist_mul, trace_rankOneTwist]
    norm_num [e, w, s, nVec]
  exact ⟨hBC, hbeta, hval, rankOnePrefactor_eq_div_one_sub_twistBeta 1 2 hBC hbeta⟩

end Papers.arxiv_2509_11797
