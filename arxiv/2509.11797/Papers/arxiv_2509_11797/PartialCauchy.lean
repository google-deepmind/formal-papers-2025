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

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Papers.arxiv_2509_11797.LatticeModel
public import Papers.arxiv_2509_11797.Tools

/-!
# Partial Cauchy Matrices, Explicit Inverses, and Exact Determinants

This module formalizes the rectangular partial Cauchy matrix, its transpose symmetry, its explicit
two-sided inverse, its closed-form Cauchy–Vandermonde determinant, and its shifted partial Cauchy
counterpart in Lean under standard Lean axioms.

## Main declarations

- `partialCauchyLe`, `partialCauchyGe`, `partialCauchy`, `partialCauchyLe_transpose`: rectangular
  partial Cauchy matrices for `n ≤ m`, `m ≤ n`, and arbitrary `(n, m)` on `Fin (max n m)`, together
  with row-column sign-transpose duality.
- `partialCauchyAuxF`, `partialCauchyInvLe`, `partialCauchyInvGe`, `partialCauchyInv`: symmetric
  polynomial transition coefficients and explicit inverse partial Cauchy matrices, together with
  two-sided matrix inversion (`partialCauchyLe_mul_inv`, `partialCauchyInvLe_mul`,
  `partialCauchyGe_mul_inv`, `partialCauchyInvGe_mul`, `partialCauchy_inv`).
- `det_partialCauchyLe`, `det_partialCauchyGe`, `det_partialCauchy`: exact determinant formula
  `prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v`.
- `shiftedPartialCauchyLe`, `shiftedPartialCauchyGe`, `shiftedPartialCauchy`,
  `shiftedPartialCauchyInvLe`, `shiftedPartialCauchyInvGe`, `det_shiftedPartialCauchyLe`,
  `det_shiftedPartialCauchyGe`: shifted partial Cauchy matrices with `(ratH c (u i) (v j))⁻¹`
  blocks, parameter-translation identities, determinants, and explicit inverses.

## Source correspondence

- Appendix A.2.1 (`\label{equalitynewknown}`, lines 1053–1296 of `article_hiver_2024.tex`):
  - Partial Cauchy matrix definition (lines 1057–1073): `partialCauchyLe`, `partialCauchyGe`,
    `partialCauchy`, `partialCauchyLe_transpose`, `partialCauchyGe_transpose`.
  - Partial Cauchy determinant proposition (lines 1075–1120): `det_partialCauchyLe`,
    `det_partialCauchyGe`, `det_partialCauchy`.
  - Explicit partial Cauchy inverse proposition (lines 1122–1262): `partialCauchyAuxF`,
    `partialCauchyInvLe`, `partialCauchyInvGe`, `partialCauchyInv`,
    `sum_ratG_mul_prodOmitRight_mul_prod`, `sum_ratG_mul_ratG_prodOmitRight_div_prodLeft`,
    `partialCauchyLe_mul_inv`, `partialCauchyInvLe_mul`, `partialCauchyLe_inv`,
    `partialCauchyInvGe_mul`, `partialCauchyGe_mul_inv`, `partialCauchyGe_inv`,
    `partialCauchy_inv`.
  - Shifted partial Cauchy remark (`\label{inverseCauchyparttrans}`, lines 1264–1296):
    `shiftedPartialCauchyLe`, `shiftedPartialCauchyGe`, `shiftedPartialCauchy`,
    `shiftedPartialCauchyLe_eq_partialCauchyLe_add`,
    `shiftedPartialCauchyGe_eq_partialCauchyGe_sub`, `det_shiftedPartialCauchyLe`,
    `det_shiftedPartialCauchyGe`, `det_shiftedPartialCauchy`, `shiftedPartialCauchyInvLe`,
    `shiftedPartialCauchyInvGe`, `shiftedPartialCauchyInv`, `shiftedPartialCauchyLe_inv`,
    `shiftedPartialCauchyGe_inv`, `shiftedPartialCauchy_inv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2509_11797

/-! ### 1. Partial Cauchy matrices and transpose duality -/

/-- Partial Cauchy matrix `C_{nm}(ū | v̄)` of size `m × m` when `n ≤ m`, with Cauchy entries
`g(u_i, v_j)` in the top `n` rows and scaled monomials `ψ_{m - 1 - i}(-v_j)` in the bottom `m - n`
rows. -/
noncomputable def partialCauchyLe (c : ℂ) {n m : ℕ} (_hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if h : i.1 < n then ratG c (u ⟨i.1, h⟩) (v j) else psiPoly c (m - 1 - i.1) (-v j)

/-- Unfolding identity for `partialCauchyLe`. -/
theorem partialCauchyLe_def (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchyLe c hnm u v = Matrix.of fun i j ↦
      if h : i.1 < n then ratG c (u ⟨i.1, h⟩) (v j) else psiPoly c (m - 1 - i.1) (-v j) := rfl

/-- Entrywise evaluation of `partialCauchyLe`. -/
@[simp, grind =]
theorem partialCauchyLe_apply (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ)
    (i j : Fin m) :
    partialCauchyLe c hnm u v i j =
      if h : i.1 < n then ratG c (u ⟨i.1, h⟩) (v j) else psiPoly c (m - 1 - i.1) (-v j) := rfl

/-- Partial Cauchy matrix `C_{nm}(ū | v̄)` of size `n × n` when `m ≤ n`, with Cauchy entries
`g(u_i, v_j)` in the left `m` columns and scaled monomials `ψ_{n - 1 - j}(u_i)` in the right `n - m`
columns. -/
noncomputable def partialCauchyGe (c : ℂ) {n m : ℕ} (_hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if h : j.1 < m then ratG c (u i) (v ⟨j.1, h⟩) else psiPoly c (n - 1 - j.1) (u i)

/-- Unfolding identity for `partialCauchyGe`. -/
theorem partialCauchyGe_def (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchyGe c hmn u v = Matrix.of fun i j ↦
      if h : j.1 < m then ratG c (u i) (v ⟨j.1, h⟩) else psiPoly c (n - 1 - j.1) (u i) := rfl

/-- Entrywise evaluation of `partialCauchyGe`. -/
@[simp, grind =]
theorem partialCauchyGe_apply (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ)
    (i j : Fin n) :
    partialCauchyGe c hmn u v i j =
      if h : j.1 < m then ratG c (u i) (v ⟨j.1, h⟩) else psiPoly c (n - 1 - j.1) (u i) := rfl

/-- Unified `max n m × max n m` partial Cauchy matrix `C_{nm}(ū | v̄)` for arbitrary `(n, m)`. -/
noncomputable def partialCauchy (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin (max n m)) (Fin (max n m)) ℂ :=
  if hnm : n ≤ m then
    (partialCauchyLe c hnm u v).submatrix
      (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
  else
    (partialCauchyGe c (Nat.le_of_not_ge hnm) u v).submatrix
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))

/-- Unfolding identity for `partialCauchy`. -/
theorem partialCauchy_def (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchy c u v =
      if hnm : n ≤ m then
        (partialCauchyLe c hnm u v).submatrix
          (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
      else
        (partialCauchyGe c (Nat.le_of_not_ge hnm) u v).submatrix
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm))) := rfl

/-- Entrywise evaluation of `partialCauchy`. -/
@[simp]
theorem partialCauchy_apply (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (i j : Fin (max n m)) :
    partialCauchy c u v i j =
      if hnm : n ≤ m then
        partialCauchyLe c hnm u v
          (Fin.cast (Nat.max_eq_right hnm) i) (Fin.cast (Nat.max_eq_right hnm) j)
      else
        partialCauchyGe c (Nat.le_of_not_ge hnm) u v
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) i)
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) j) := by
  rw [partialCauchy_def]; split_ifs <;> rfl

/-- On a square `n × n` lattice, `partialCauchyLe` equals `c • Matrix.cauchySubMatrix u v`. -/
theorem partialCauchyLe_self_eq_smul_cauchySubMatrix (c : ℂ) {n : ℕ} (u v : Fin n → ℂ) :
    partialCauchyLe c (le_refl n) u v = c • Matrix.cauchySubMatrix u v := by
  ext i j; simp [i.isLt, ratG_def, div_eq_mul_inv]

/-- On a square `n × n` lattice, `partialCauchyLe` and `partialCauchyGe` agree entrywise. -/
theorem partialCauchyLe_self_eq_partialCauchyGe_self (c : ℂ) {n : ℕ} (u v : Fin n → ℂ) :
    partialCauchyLe c (le_refl n) u v = partialCauchyGe c (le_refl n) u v := by
  ext i j; simp [i.isLt, j.isLt]

/-- Reduction of `partialCauchy c u v` to `partialCauchyLe c hnm u v` when `n ≤ m`. -/
theorem partialCauchy_of_le (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchy c u v =
      (partialCauchyLe c hnm u v).submatrix
        (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm)) := by
  simp [partialCauchy_def, hnm]

/-- Reduction of `partialCauchy c u v` to `partialCauchyGe c hmn u v` when `m ≤ n`. -/
theorem partialCauchy_of_ge (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchy c u v =
      (partialCauchyGe c hmn u v).submatrix
        (Fin.cast (Nat.max_eq_left hmn)) (Fin.cast (Nat.max_eq_left hmn)) := by
  rw [partialCauchy_def]; split_ifs with hnm
  · cases Nat.le_antisymm hnm hmn; congr 1; exact partialCauchyLe_self_eq_partialCauchyGe_self c u v
  · rfl

private lemma ratG_neg_neg (c u v : ℂ) : ratG c (-u) (-v) = ratG c v u := by
  simp only [ratG_def]; ring_nf

/-- Transpose duality `(partialCauchyLe c hnm u v)ᵀ = partialCauchyGe c hnm (-v) (-u)`. -/
theorem partialCauchyLe_transpose (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    (partialCauchyLe c hnm u v)ᵀ = partialCauchyGe c hnm (-v) (-u) := by
  ext i j
  simp only [Matrix.transpose_apply, partialCauchyLe_apply, partialCauchyGe_apply, Pi.neg_apply]
  split_ifs with hj
  · exact (ratG_neg_neg c (v i) (u ⟨j.1, hj⟩)).symm
  · rfl

/-- Transpose duality `(partialCauchyGe c hmn u v)ᵀ = partialCauchyLe c hmn (-v) (-u)`. -/
theorem partialCauchyGe_transpose (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    (partialCauchyGe c hmn u v)ᵀ = partialCauchyLe c hmn (-v) (-u) := by
  rw [← Matrix.transpose_inj, Matrix.transpose_transpose, partialCauchyLe_transpose, neg_neg,
    neg_neg]

/-! ### 2. Explicit inverse of the partial Cauchy matrix -/

/-- Auxiliary symmetric-function convolution
`f_p(x̄ | ȳ) = c⁻ᵖ ∑_{l = 0}^p h_{p - l}(x̄) e_l(ȳ)` appearing in the partial Cauchy inverse. -/
noncomputable def partialCauchyAuxF (c : ℂ) (p : ℕ) {N M : ℕ} (x : Fin N → ℂ)
    (y : Fin M → ℂ) : ℂ :=
  c⁻¹ ^ p * ∑ l ∈ Finset.range (p + 1), compSymm x (p - l) * elemSymm y l

/-- Unfolding identity for `partialCauchyAuxF`. -/
theorem partialCauchyAuxF_def (c : ℂ) (p : ℕ) {N M : ℕ} (x : Fin N → ℂ) (y : Fin M → ℂ) :
    partialCauchyAuxF c p x y =
      c⁻¹ ^ p * ∑ l ∈ Finset.range (p + 1), compSymm x (p - l) * elemSymm y l := rfl

/-- Evaluation of `partialCauchyAuxF` at `p = 0`: `f_0(x̄ | ȳ) = 1`. -/
@[simp, grind =]
theorem partialCauchyAuxF_zero (c : ℂ) {N M : ℕ} (x : Fin N → ℂ) (y : Fin M → ℂ) :
    partialCauchyAuxF c 0 x y = 1 := by simp [partialCauchyAuxF]

/-- Explicit inverse matrix `IC_{nm}(ū | v̄)` of `partialCauchyLe c hnm u v` when `n ≤ m`. -/
noncomputable def partialCauchyInvLe (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  match m, hnm, v with
  | 0, _, _ => 1
  | _ + 1, _, v => Matrix.of fun i j ↦
      if hj : j.1 < n then
        let j' : Fin n := ⟨j.1, hj⟩
        ratG c (u j') (v i) *
          (prodOmitLeft (ratG c) u j' (u j') * prodOmitRight (ratG c) (v i) v i) /
          (prodRight (ratG c) (u j') v * prodLeft (ratG c) u (v i))
      else
        prodOmitRight (ratG c) (v i) v i / prodRight (ratG c) (v i) u *
          partialCauchyAuxF c (j.1 - n) u (-omitElem v i)

/-- Unfolding identity for `partialCauchyInvLe` on `Fin (m + 1)`. -/
theorem partialCauchyInvLe_def (c : ℂ) {n m : ℕ} (hnm : n ≤ m + 1) (u : Fin n → ℂ)
    (v : Fin (m + 1) → ℂ) :
    partialCauchyInvLe c hnm u v = Matrix.of fun i j ↦
      if hj : j.1 < n then
        let j' : Fin n := ⟨j.1, hj⟩
        ratG c (u j') (v i) *
          (prodOmitLeft (ratG c) u j' (u j') * prodOmitRight (ratG c) (v i) v i) /
          (prodRight (ratG c) (u j') v * prodLeft (ratG c) u (v i))
      else
        prodOmitRight (ratG c) (v i) v i / prodRight (ratG c) (v i) u *
          partialCauchyAuxF c (j.1 - n) u (-omitElem v i) := rfl

/-- Entrywise evaluation of `partialCauchyInvLe` on `Fin (m + 1)`. -/
@[simp, grind =]
theorem partialCauchyInvLe_apply (c : ℂ) {n m : ℕ} (hnm : n ≤ m + 1) (u : Fin n → ℂ)
    (v : Fin (m + 1) → ℂ) (i j : Fin (m + 1)) :
    partialCauchyInvLe c hnm u v i j =
      if hj : j.1 < n then
        let j' : Fin n := ⟨j.1, hj⟩
        ratG c (u j') (v i) *
          (prodOmitLeft (ratG c) u j' (u j') * prodOmitRight (ratG c) (v i) v i) /
          (prodRight (ratG c) (u j') v * prodLeft (ratG c) u (v i))
      else
        prodOmitRight (ratG c) (v i) v i / prodRight (ratG c) (v i) u *
          partialCauchyAuxF c (j.1 - n) u (-omitElem v i) := rfl

/-- Explicit inverse matrix `IC_{nm}(ū | v̄)` of `partialCauchyGe c hmn u v` when `m ≤ n`. -/
noncomputable def partialCauchyInvGe (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  match n, hmn, u with
  | 0, _, _ => 1
  | _ + 1, _, u => Matrix.of fun i j ↦
      if hi : i.1 < m then
        let i' : Fin m := ⟨i.1, hi⟩
        ratG c (u j) (v i') *
          (prodOmitLeft (ratG c) u j (u j) * prodOmitRight (ratG c) (v i') v i') /
          (prodRight (ratG c) (u j) v * prodLeft (ratG c) u (v i'))
      else
        prodOmitLeft (ratG c) u j (u j) / prodLeft (ratG c) v (u j) *
          partialCauchyAuxF c (i.1 - m) (-v) (omitElem u j)

/-- Unfolding identity for `partialCauchyInvGe` on `Fin (n + 1)`. -/
theorem partialCauchyInvGe_def (c : ℂ) {n m : ℕ} (hmn : m ≤ n + 1) (u : Fin (n + 1) → ℂ)
    (v : Fin m → ℂ) :
    partialCauchyInvGe c hmn u v = Matrix.of fun i j ↦
      if hi : i.1 < m then
        let i' : Fin m := ⟨i.1, hi⟩
        ratG c (u j) (v i') *
          (prodOmitLeft (ratG c) u j (u j) * prodOmitRight (ratG c) (v i') v i') /
          (prodRight (ratG c) (u j) v * prodLeft (ratG c) u (v i'))
      else
        prodOmitLeft (ratG c) u j (u j) / prodLeft (ratG c) v (u j) *
          partialCauchyAuxF c (i.1 - m) (-v) (omitElem u j) := rfl

/-- Entrywise evaluation of `partialCauchyInvGe` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem partialCauchyInvGe_apply (c : ℂ) {n m : ℕ} (hmn : m ≤ n + 1) (u : Fin (n + 1) → ℂ)
    (v : Fin m → ℂ) (i j : Fin (n + 1)) :
    partialCauchyInvGe c hmn u v i j =
      if hi : i.1 < m then
        let i' : Fin m := ⟨i.1, hi⟩
        ratG c (u j) (v i') *
          (prodOmitLeft (ratG c) u j (u j) * prodOmitRight (ratG c) (v i') v i') /
          (prodRight (ratG c) (u j) v * prodLeft (ratG c) u (v i'))
      else
        prodOmitLeft (ratG c) u j (u j) / prodLeft (ratG c) v (u j) *
          partialCauchyAuxF c (i.1 - m) (-v) (omitElem u j) := rfl

/-- On a square `n × n` lattice, `partialCauchyInvLe` and `partialCauchyInvGe` agree. -/
theorem partialCauchyInvLe_self_eq_partialCauchyInvGe_self (c : ℂ) {n : ℕ} (u v : Fin n → ℂ) :
    partialCauchyInvLe c (le_refl n) u v = partialCauchyInvGe c (le_refl n) u v := by
  cases n with
  | zero => rfl
  | succ n => ext i j; simp [i.isLt, j.isLt]

/-- Unified `max n m × max n m` explicit inverse matrix `IC_{nm}(ū | v̄)` for `(n, m)`. -/
noncomputable def partialCauchyInv (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin (max n m)) (Fin (max n m)) ℂ :=
  if hnm : n ≤ m then
    (partialCauchyInvLe c hnm u v).submatrix
      (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
  else
    (partialCauchyInvGe c (Nat.le_of_not_ge hnm) u v).submatrix
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))

/-- Unfolding identity for `partialCauchyInv`. -/
theorem partialCauchyInv_def (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchyInv c u v =
      if hnm : n ≤ m then
        (partialCauchyInvLe c hnm u v).submatrix
          (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
      else
        (partialCauchyInvGe c (Nat.le_of_not_ge hnm) u v).submatrix
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm))) := rfl

/-- Entrywise evaluation of `partialCauchyInv`. -/
@[simp]
theorem partialCauchyInv_apply (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (i j : Fin (max n m)) :
    partialCauchyInv c u v i j =
      if hnm : n ≤ m then
        partialCauchyInvLe c hnm u v
          (Fin.cast (Nat.max_eq_right hnm) i) (Fin.cast (Nat.max_eq_right hnm) j)
      else
        partialCauchyInvGe c (Nat.le_of_not_ge hnm) u v
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) i)
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) j) := by
  rw [partialCauchyInv_def]; split_ifs <;> rfl

/-- Reduction of `partialCauchyInv c u v` to `partialCauchyInvLe c hnm u v` when `n ≤ m`. -/
theorem partialCauchyInv_of_le (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchyInv c u v =
      (partialCauchyInvLe c hnm u v).submatrix
        (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm)) := by
  simp [partialCauchyInv_def, hnm]

/-- Reduction of `partialCauchyInv c u v` to `partialCauchyInvGe c hmn u v` when `m ≤ n`. -/
theorem partialCauchyInv_of_ge (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    partialCauchyInv c u v =
      (partialCauchyInvGe c hmn u v).submatrix
        (Fin.cast (Nat.max_eq_left hmn)) (Fin.cast (Nat.max_eq_left hmn)) := by
  rw [partialCauchyInv_def]; split_ifs with hnm
  · cases Nat.le_antisymm hnm hmn; congr 1
    exact partialCauchyInvLe_self_eq_partialCauchyInvGe_self c u v
  · rfl

/-- Transpose duality `(partialCauchyInvLe c hnm u v)ᵀ = partialCauchyInvGe c hnm (-v) (-u)`. -/
theorem partialCauchyInvLe_transpose (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    (partialCauchyInvLe c hnm u v)ᵀ = partialCauchyInvGe c hnm (-v) (-u) := by
  cases m with
  | zero => ext i; exact i.elim0
  | succ m =>
    ext i j
    have h2 : prodOmitLeft (ratG c) (-v) j (-v j) = prodOmitRight (ratG c) (v j) v j :=
      Finset.prod_congr rfl fun _ _ ↦ ratG_neg_neg _ _ _
    have h4 : prodLeft (ratG c) (-u) (-v j) = prodRight (ratG c) (v j) u :=
      Finset.prod_congr rfl fun _ _ ↦ ratG_neg_neg _ _ _
    simp only [Matrix.transpose_apply, partialCauchyInvLe_apply, partialCauchyInvGe_apply]
    split_ifs with hi
    · let i' : Fin n := ⟨i.1, hi⟩
      have h3 : prodOmitRight (ratG c) (-u i') (-u) i' = prodOmitLeft (ratG c) u i' (u i') :=
        Finset.prod_congr rfl fun _ _ ↦ ratG_neg_neg _ _ _
      have h4' : prodRight (ratG c) (-v j) (-u) = prodLeft (ratG c) u (v j) :=
        Finset.prod_congr rfl fun _ _ ↦ ratG_neg_neg _ _ _
      have h5 : prodLeft (ratG c) (-v) (-u i') = prodRight (ratG c) (u i') v :=
        Finset.prod_congr rfl fun _ _ ↦ ratG_neg_neg _ _ _
      change ratG c (u i') (v j) * _ / _ = ratG c ((-v) j) ((-u) i') * _ / _
      simp only [Pi.neg_apply] at h2 h3 h4' h5 ⊢
      rw [ratG_neg_neg, h2, h3, h4', h5, mul_comm (prodOmitRight _ _ _ _),
        mul_comm (prodLeft _ _ _)]
    · change _ = prodOmitLeft (ratG c) (-v) j ((-v) j) / prodLeft (ratG c) (-u) ((-v) j) * _
      simp only [Pi.neg_apply] at h2 h4 ⊢
      rw [h2, h4, neg_neg]; rfl

/-- Transpose duality `(partialCauchyInvGe c hmn u v)ᵀ = partialCauchyInvLe c hmn (-v) (-u)`. -/
theorem partialCauchyInvGe_transpose (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    (partialCauchyInvGe c hmn u v)ᵀ = partialCauchyInvLe c hmn (-v) (-u) := by
  rw [← Matrix.transpose_inj, Matrix.transpose_transpose, partialCauchyInvLe_transpose, neg_neg,
    neg_neg]

private lemma prodOmitRight_ratG_eq_pow_div {c : ℂ} {m : ℕ} (v : Fin m → ℂ) (k : Fin m) :
    prodOmitRight (ratG c) (v k) v k =
      c ^ (m - 1) / ∏ q : Fin m with q ≠ k, (v k - v q) := by
  have hcard : ((Finset.univ : Finset (Fin m)).erase k).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  have hfilt : ({q : Fin m | q ≠ k} : Finset (Fin m)) = Finset.univ.erase k := by ext q; simp
  rw [prodOmitRight_apply, hfilt]; simp_rw [ratG_def]
  rw [Finset.prod_div_distrib, Finset.prod_const, hcard]

private lemma prodOmitLeft_ratG_inv {c : ℂ} {n : ℕ} (u : Fin n → ℂ) (j : Fin n) (z : ℂ) :
    (prodOmitLeft (ratG c) u j z)⁻¹ = ∏ p ∈ Finset.univ.erase j, (u p - z) / c := by
  rw [prodOmitLeft_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [ratG_def, inv_div]

private lemma poly_natDegree_prod_linear_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (∏ p ∈ s, (Polynomial.C (a p) + Polynomial.C (b p) * Polynomial.X)).natDegree ≤ s.card := by
  have h1 : ∀ p ∈ s, (Polynomial.C (a p) + Polynomial.C (b p) * Polynomial.X).natDegree ≤ 1 := by
    intro p _
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    · exact (Polynomial.natDegree_C_mul_le (b p) Polynomial.X).trans Polynomial.natDegree_X_le
  exact (Polynomial.natDegree_prod_le s _).trans ((Finset.sum_le_sum h1).trans_eq (by simp))

/-- Simple-pole residue sum identity for Cauchy products over `Fin m`: when `s.card < m`, `v` is
injective, `c ≠ 0`, and `∀ k, w ≠ v k`,
`∑ k, ratG c w (v k) * prodOmitRight (ratG c) (v k) v k * ∏ p ∈ s, (f p - v k) / c =`
`prodRight (ratG c) w v * ∏ p ∈ s, (f p - w) / c`. -/
theorem sum_ratG_mul_prodOmitRight_mul_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {c : ℂ} (_hc : c ≠ 0) {m : ℕ} (hsm : s.card < m) {v : Fin m → ℂ}
    (hv : Function.Injective v) {w : ℂ} (hwv : ∀ k, w ≠ v k) :
    ∑ k : Fin m,
        ratG c w (v k) * prodOmitRight (ratG c) (v k) v k * (∏ p ∈ s, (f p - v k) / c) =
      prodRight (ratG c) w v * ∏ p ∈ s, (f p - w) / c := by
  have hm : 1 ≤ m := Nat.one_le_of_lt hsm
  let a : Fin (m + 1) → ℂ := Fin.cons w v
  have ha : Function.Injective a := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · exact (hwv j' hij).elim
    · exact (hwv i' hij.symm).elim
    · exact congr_arg Fin.succ (hv hij)
  let P : Polynomial ℂ := ∏ p ∈ s, (Polynomial.C (f p / c) + Polynomial.C (-c⁻¹) * Polynomial.X)
  have hP_eval : ∀ z : ℂ, P.eval z = ∏ p ∈ s, (f p - z) / c := fun z ↦ by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  have hP_deg : P ≠ 0 → P.natDegree + 1 < m + 1 := fun _ ↦ by
    have hle : P.natDegree ≤ s.card := poly_natDegree_prod_linear_le s _ _; omega
  have hres := sum_ratSimpleResidue_eq_zero ha hP_deg
  rw [Fin.sum_univ_succ] at hres
  have hden0 : (∏ r : Fin (m + 1) with r ≠ 0, (a 0 - a r)) = ∏ k : Fin m, (w - v k) := by
    have hset : ({r : Fin (m + 1) | r ≠ 0} : Finset (Fin (m + 1))) =
        Finset.univ.map (Fin.succEmb m) := by
      ext r; refine Fin.cases ?_ (fun k ↦ ?_) r <;> simp
    rw [hset, Finset.prod_map]; rfl
  have hden_succ : ∀ k : Fin m,
      (∏ r : Fin (m + 1) with r ≠ k.succ, (a k.succ - a r)) =
        (v k - w) * ∏ q : Fin m with q ≠ k, (v k - v q) := by
    intro k
    have hset : ({r : Fin (m + 1) | r ≠ k.succ} : Finset (Fin (m + 1))) =
        insert 0 (({q : Fin m | q ≠ k} : Finset (Fin m)).map (Fin.succEmb m)) := by
      ext r; refine Fin.cases ?_ (fun q ↦ ?_) r
      · simp [(Fin.succ_ne_zero k).symm]
      · simp [Fin.succ_ne_zero]
    rw [hset, Finset.prod_insert (by simp [Fin.succ_ne_zero]), Finset.prod_map]; rfl
  have hprod_w : prodRight (ratG c) w v = c ^ m / ∏ k : Fin m, (w - v k) := by
    rw [prodRight_apply]; simp_rw [ratG_def]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  have hterm0 : c ^ m * ratSimpleResidue P a 0 =
      prodRight (ratG c) w v * ∏ p ∈ s, (f p - w) / c := by
    rw [ratSimpleResidue_def, hden0, show a 0 = w from rfl, hP_eval, hprod_w]; ring
  have hterm_succ : ∀ k : Fin m,
      ratG c w (v k) * prodOmitRight (ratG c) (v k) v k * (∏ p ∈ s, (f p - v k) / c) =
        -(c ^ m * ratSimpleResidue P a k.succ) := by
    intro k
    rw [ratSimpleResidue_def, hden_succ k, hP_eval, prodOmitRight_ratG_eq_pow_div, ratG_def,
      show w - v k = -(v k - w) by ring, div_neg]
    have hpow : c * c ^ (m - 1) = c ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    set D1 : ℂ := v k - w; set D2 : ℂ := ∏ q : Fin m with q ≠ k, (v k - v q)
    set E : ℂ := ∏ p ∈ s, (f p - v k) / c
    calc
      -(c / D1) * (c ^ (m - 1) / D2) * E = -((c * c ^ (m - 1)) * E / (D1 * D2)) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      _ = -(c ^ m * (E / (D1 * D2))) := by rw [hpow, mul_div_assoc]
  simp_rw [hterm_succ]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← hterm0,
    eq_neg_of_add_eq_zero_right hres]
  ring

/-- Residue evaluation of the partial-Cauchy product sum: for `n ≤ m`, `c ≠ 0`, injective `v`,
`∀ p k, u p ≠ v k`, and `∀ k, w ≠ v k`,
`∑ k : Fin m, ratG c w (v k) * ratG c (u j) (v k) * prodOmitRight (ratG c) (v k) v k /`
`prodLeft (ratG c) u (v k) = prodRight (ratG c) w v * ∏ p ∈ Finset.univ.erase j, (u p - w) / c`. -/
theorem sum_ratG_mul_ratG_prodOmitRight_div_prodLeft {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) {u : Fin n → ℂ} {v : Fin m → ℂ} (hv : Function.Injective v)
    (huv : ∀ p k, u p ≠ v k) {w : ℂ} (hwv : ∀ k, w ≠ v k) (j : Fin n) :
    ∑ k : Fin m,
        ratG c w (v k) * ratG c (u j) (v k) * prodOmitRight (ratG c) (v k) v k /
          prodLeft (ratG c) u (v k) =
      prodRight (ratG c) w v * ∏ p ∈ Finset.univ.erase j, (u p - w) / c := by
  have hcard : ((Finset.univ : Finset (Fin n)).erase j).card < m := by
    have hn : 1 ≤ n := Nat.one_le_of_lt j.2
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
  rw [← sum_ratG_mul_prodOmitRight_mul_prod (Finset.univ.erase j) u hc hcard hv hwv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : prodLeft (ratG c) u (v k) = ratG c (u j) (v k) * prodOmitLeft (ratG c) u j (v k) :=
    (Finset.mul_prod_erase Finset.univ (fun p ↦ ratG c (u p) (v k)) (Finset.mem_univ j)).symm
  have hgj_ne : ratG c (u j) (v k) ≠ 0 := div_ne_zero hc (sub_ne_zero.mpr (huv j k))
  rw [hsplit, ← prodOmitLeft_ratG_inv, div_eq_mul_inv, mul_inv]
  calc
    ratG c w (v k) * ratG c (u j) (v k) * prodOmitRight (ratG c) (v k) v k *
        ((ratG c (u j) (v k))⁻¹ * (prodOmitLeft (ratG c) u j (v k))⁻¹)
        = ratG c w (v k) * prodOmitRight (ratG c) (v k) v k * (prodOmitLeft (ratG c) u j (v k))⁻¹ *
            (ratG c (u j) (v k) * (ratG c (u j) (v k))⁻¹) := by ring
    _ = ratG c w (v k) * prodOmitRight (ratG c) (v k) v k * (prodOmitLeft (ratG c) u j (v k))⁻¹ :=
      by rw [mul_inv_cancel₀ hgj_ne, mul_one]

private lemma block1_partialCauchyLe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m + 1) {u : Fin n → ℂ} {v : Fin (m + 1) → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ p k, u p ≠ v k)
    (i j : Fin n) :
    (∑ k : Fin (m + 1),
        ratG c (u i) (v k) *
          (ratG c (u j) (v k) *
            (prodOmitLeft (ratG c) u j (u j) * prodOmitRight (ratG c) (v k) v k) /
            (prodRight (ratG c) (u j) v * prodLeft (ratG c) u (v k)))) =
      if i = j then 1 else 0 := by
  have hfac :
      (∑ k : Fin (m + 1),
          ratG c (u i) (v k) *
            (ratG c (u j) (v k) *
              (prodOmitLeft (ratG c) u j (u j) * prodOmitRight (ratG c) (v k) v k) /
              (prodRight (ratG c) (u j) v * prodLeft (ratG c) u (v k)))) =
        (prodOmitLeft (ratG c) u j (u j) / prodRight (ratG c) (u j) v) *
          ∑ k : Fin (m + 1),
            ratG c (u i) (v k) * ratG c (u j) (v k) * prodOmitRight (ratG c) (v k) v k /
              prodLeft (ratG c) u (v k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hfac, sum_ratG_mul_ratG_prodOmitRight_div_prodLeft hc hnm hv huv (fun k ↦ huv i k) j]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← prodOmitLeft_ratG_inv]
    have hu_ne : prodOmitLeft (ratG c) u i (u i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        div_ne_zero hc (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hp).1 (hu h))
    have hv_ne : prodRight (ratG c) (u i) v ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero hc (sub_ne_zero.mpr (huv i k))
    field_simp [hu_ne, hv_ne]
  · simp only [hij, ↓reduceIte]
    have hzero : (∏ p ∈ Finset.univ.erase j, (u p - u i) / c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp)
    rw [hzero, mul_zero, mul_zero]

private lemma block2_partialCauchyLe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (_hnm : n ≤ m + 1) {u : Fin n → ℂ} {v : Fin (m + 1) → ℂ}
    (hv : Function.Injective v) (huv : ∀ p k, u p ≠ v k)
    {i : Fin (m + 1)} (hi : ¬ i.1 < n) (j : Fin n) :
    (∑ k : Fin (m + 1),
        psiPoly c (m - i.1) (-v k) *
          (ratG c (u j) (v k) *
            (prodOmitLeft (ratG c) u j (u j) * prodOmitRight (ratG c) (v k) v k) /
            (prodRight (ratG c) (u j) v * prodLeft (ratG c) u (v k)))) = 0 := by
  have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
  let P : Polynomial ℂ :=
    (Polynomial.C c⁻¹ * Polynomial.X) ^ (m - i.1) *
      ∏ p ∈ Finset.univ.erase j, (Polynomial.C (u p / c) + Polynomial.C (-c⁻¹) * Polynomial.X)
  have hP_eval : ∀ z : ℂ,
      P.eval z = psiPoly c (m - i.1) (-z) * ∏ p ∈ Finset.univ.erase j, (u p - z) / c := fun z ↦ by
    simp only [P, psiPoly_def, neg_neg, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
    congr 1; · (congr 1; ring)
    · exact Finset.prod_congr rfl fun p _ ↦ by ring
  have hP_deg : P ≠ 0 → P.natDegree + 1 < m + 1 := fun _ ↦ by
    have hx : (Polynomial.C c⁻¹ * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le c⁻¹ Polynomial.X).trans (by simp)
    have hd1 := Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (m - i.1) hx).trans_eq (Nat.mul_one _))
    have hd2 := poly_natDegree_prod_linear_le (Finset.univ.erase j)
      (fun p ↦ u p / c) (fun _ ↦ -c⁻¹)
    have hcard : ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hj_lt : 1 ≤ n := Nat.one_le_of_lt j.2
    have hle : P.natDegree ≤ (m - i.1) + (n - 1) :=
      (Polynomial.natDegree_mul_le (p := (Polynomial.C c⁻¹ * Polynomial.X) ^ (m - i.1))
        (q := _)).trans (Nat.add_le_add hd1 (hd2.trans_eq hcard))
    omega
  have hfac :
      (∑ k : Fin (m + 1),
          psiPoly c (m - i.1) (-v k) *
            (ratG c (u j) (v k) *
              (prodOmitLeft (ratG c) u j (u j) * prodOmitRight (ratG c) (v k) v k) /
              (prodRight (ratG c) (u j) v * prodLeft (ratG c) u (v k)))) =
        (prodOmitLeft (ratG c) u j (u j) / prodRight (ratG c) (u j) v * c ^ m) *
          ∑ k : Fin (m + 1), ratSimpleResidue P v k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : prodLeft (ratG c) u (v k) =
        ratG c (u j) (v k) * prodOmitLeft (ratG c) u j (v k) :=
      (Finset.mul_prod_erase Finset.univ (fun p ↦ ratG c (u p) (v k)) (Finset.mem_univ j)).symm
    have hgj_ne : ratG c (u j) (v k) ≠ 0 := div_ne_zero hc (sub_ne_zero.mpr (huv j k))
    rw [hsplit, prodOmitRight_ratG_eq_pow_div, Nat.add_sub_cancel, ratSimpleResidue_def, hP_eval,
      ← prodOmitLeft_ratG_inv]
    set A1 := prodOmitLeft (ratG c) u j (u j); set A2 := prodRight (ratG c) (u j) v
    set D := ∏ q : Fin (m + 1) with q ≠ k, (v k - v q); set P0 := psiPoly c (m - i.1) (-v k)
    calc
      P0 * (ratG c (u j) (v k) * (A1 * (c ^ m / D)) /
          (A2 * (ratG c (u j) (v k) * prodOmitLeft (ratG c) u j (v k))))
          = (A1 / A2 * c ^ m) * (P0 * (prodOmitLeft (ratG c) u j (v k))⁻¹ / D) *
              (ratG c (u j) (v k) * (ratG c (u j) (v k))⁻¹) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (A1 / A2 * c ^ m) * (P0 * (prodOmitLeft (ratG c) u j (v k))⁻¹ / D) := by
            rw [mul_inv_cancel₀ hgj_ne, mul_one]
  rw [hfac, sum_ratSimpleResidue_eq_zero hv hP_deg, mul_zero]

private lemma block3_partialCauchyLe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (hnm : n ≤ m + 1) {u : Fin n → ℂ} {v : Fin (m + 1) → ℂ}
    (hv : Function.Injective v) (huv : ∀ p k, u p ≠ v k)
    (i : Fin n) {j : Fin (m + 1)} (hj : ¬ j.1 < n) :
    (∑ k : Fin (m + 1),
        ratG c (u i) (v k) *
          (prodOmitRight (ratG c) (v k) v k / prodRight (ratG c) (v k) u *
            partialCauchyAuxF c (j.1 - n) u (-omitElem v k))) = 0 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (fun h ↦ by subst h; exact i.elim0)
  let u' : Fin n' → ℂ := omitElem u i
  have hterm : ∀ k : Fin (m + 1),
      ratG c (u i) (v k) *
          (prodOmitRight (ratG c) (v k) v k / prodRight (ratG c) (v k) u *
            partialCauchyAuxF c (j.1 - (n' + 1)) u (-omitElem v k)) =
        -(c ^ m * c⁻¹ ^ n' * c⁻¹ ^ (j.1 - (n' + 1))) *
          ∑ l ∈ Finset.range (j.1 - (n' + 1) + 1),
            compSymm u (j.1 - (n' + 1) - l) *
              ∑ p ∈ Finset.range (n' + 1),
                (-1 : ℂ) ^ p * elemSymm u' p *
                  (v k ^ (n' - p) * (-1 : ℂ) ^ l * elemSymm (omitElem v k) l *
                    (∏ q : Fin (m + 1) with q ≠ k, (v k - v q))⁻¹) := by
    intro k
    have hsplit : prodRight (ratG c) (v k) u =
        ratG c (v k) (u i) * prodOmitRight (ratG c) (v k) u i :=
      (Finset.mul_prod_erase Finset.univ (fun p ↦ ratG c (v k) (u p)) (Finset.mem_univ i)).symm
    have hgi_neg : ratG c (u i) (v k) = -ratG c (v k) (u i) := by
      rw [ratG_def, ratG_def, show u i - v k = -(v k - u i) by ring, div_neg]
    have hgi_ne : ratG c (v k) (u i) ≠ 0 := div_ne_zero hc (sub_ne_zero.mpr (huv i k).symm)
    have homit_inv : (prodOmitRight (ratG c) (v k) u i)⁻¹ = c⁻¹ ^ n' * ∏ p : Fin n', (v k - u' p) :=
      by
        rw [prodOmitRight_eq_prod_succAbove, ← Finset.prod_inv_distrib]
        have h1 : (∏ p : Fin n', (ratG c (v k) (u (i.succAbove p)))⁻¹) =
            ∏ p : Fin n', c⁻¹ * (v k - u' p) :=
          Finset.prod_congr rfl fun p _ ↦ by simp [ratG_def, u', div_eq_mul_inv, mul_comm]
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hsplit, hgi_neg, prodOmitRight_ratG_eq_pow_div, Nat.add_sub_cancel, partialCauchyAuxF]
    set G0 := ratG c (v k) (u i); set D := ∏ q : Fin (m + 1) with q ≠ k, (v k - v q)
    set S := ∑ l ∈ Finset.range (j.1 - (n' + 1) + 1),
      compSymm u (j.1 - (n' + 1) - l) * elemSymm (-omitElem v k) l
    have hcancel : -G0 * (c ^ m / D / (G0 * prodOmitRight (ratG c) (v k) u i) *
        (c⁻¹ ^ (j.1 - (n' + 1)) * S)) =
          -(c ^ m * c⁻¹ ^ n' * c⁻¹ ^ (j.1 - (n' + 1))) *
            ((∏ p : Fin n', (v k - u' p)) * D⁻¹ * S) := by
      calc
        -G0 * (c ^ m / D / (G0 * prodOmitRight (ratG c) (v k) u i) *
            (c⁻¹ ^ (j.1 - (n' + 1)) * S))
            = -(c ^ m * (prodOmitRight (ratG c) (v k) u i)⁻¹ *
                c⁻¹ ^ (j.1 - (n' + 1)) * D⁻¹ * S) * (G0 * G0⁻¹) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ = -(c ^ m * c⁻¹ ^ n' * c⁻¹ ^ (j.1 - (n' + 1))) *
              ((∏ p : Fin n', (v k - u' p)) * D⁻¹ * S) := by
              rw [mul_inv_cancel₀ hgi_ne, mul_one, homit_inv]; ring
    rw [hcancel, prod_sub_eq_sum_elemSymm u' (v k)]; congr 1
    dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [elemSymm_neg]
    calc
      (∑ p ∈ Finset.range (n' + 1), (-1 : ℂ) ^ p * elemSymm u' p * v k ^ (n' - p)) * D⁻¹ *
          (compSymm u (j.1 - (n' + 1) - l) * ((-1 : ℂ) ^ l * elemSymm (omitElem v k) l))
          = compSymm u (j.1 - (n' + 1) - l) *
              ((∑ p ∈ Finset.range (n' + 1), (-1 : ℂ) ^ p * elemSymm u' p * v k ^ (n' - p)) *
                ((-1 : ℂ) ^ l * elemSymm (omitElem v k) l * D⁻¹)) := by ring
      _ = compSymm u (j.1 - (n' + 1) - l) *
            ∑ p ∈ Finset.range (n' + 1), (-1 : ℂ) ^ p * elemSymm u' p *
              (v k ^ (n' - p) * (-1 : ℂ) ^ l * elemSymm (omitElem v k) l * D⁻¹) := by
            congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  suffices h0 :
      (∑ x : Fin (m + 1), ∑ l ∈ Finset.range (j.1 - (n' + 1) + 1),
        compSymm u (j.1 - (n' + 1) - l) * ∑ p ∈ Finset.range (n' + 1),
          (-1 : ℂ) ^ p * elemSymm u' p *
            (v x ^ (n' - p) * (-1 : ℂ) ^ l * elemSymm (omitElem v x) l *
              (∏ q : Fin (m + 1) with q ≠ x, (v x - v q))⁻¹)) = 0 by rw [h0, mul_zero]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l hl ↦ ?_
  simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
  suffices hp0 :
      (∑ y ∈ Finset.range (n' + 1), ∑ x : Fin (m + 1),
        (-1 : ℂ) ^ y * elemSymm u' y *
          (v x ^ (n' - y) * (-1 : ℂ) ^ l * elemSymm (omitElem v x) l *
            (∏ q : Fin (m + 1) with q ≠ x, (v x - v q))⁻¹)) = 0 by rw [hp0, mul_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Finset.mul_sum]
  have hvand := sum_pow_mul_elemSymm_omit_eq_ite hv (show n' - p ≤ m by omega) l
  simp only [← omitElem_def] at hvand
  have hl_lt := Finset.mem_range.mp hl; have hj_lt := j.2
  simp [hvand, show (n' - p) + l ≠ m by omega]

private lemma block4_partialCauchyLe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (_hnm : n ≤ m + 1) {u : Fin n → ℂ} {v : Fin (m + 1) → ℂ}
    (hv : Function.Injective v) {i j : Fin (m + 1)} (hi : ¬ i.1 < n) (hj : ¬ j.1 < n) :
    (∑ k : Fin (m + 1),
        psiPoly c (m - i.1) (-v k) *
          (prodOmitRight (ratG c) (v k) v k / prodRight (ratG c) (v k) u *
            partialCauchyAuxF c (j.1 - n) u (-omitElem v k))) =
      if i = j then 1 else 0 := by
  have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
  have hj_ge : n ≤ j.1 := Nat.le_of_not_lt hj
  have hterm : ∀ k : Fin (m + 1),
      psiPoly c (m - i.1) (-v k) *
          (prodOmitRight (ratG c) (v k) v k / prodRight (ratG c) (v k) u *
            partialCauchyAuxF c (j.1 - n) u (-omitElem v k)) =
        (c ^ i.1 * c⁻¹ ^ j.1) *
          ∑ l ∈ Finset.range (j.1 - n + 1),
            compSymm u (j.1 - n - l) *
              ∑ p ∈ Finset.range (n + 1),
                elemSymm (-u) p *
                  (v k ^ ((m - i.1) + (n - p)) * (-1 : ℂ) ^ l * elemSymm (omitElem v k) l *
                    (∏ q : Fin (m + 1) with q ≠ k, (v k - v q))⁻¹) := by
    intro k
    have hprod_inv : (prodRight (ratG c) (v k) u)⁻¹ = c⁻¹ ^ n * ∏ p : Fin n, (v k - u p) := by
      rw [prodRight_apply, ← Finset.prod_inv_distrib]
      have h1 : (∏ p : Fin n, (ratG c (v k) (u p))⁻¹) = ∏ p : Fin n, c⁻¹ * (v k - u p) :=
        Finset.prod_congr rfl fun p _ ↦ by simp [ratG_def, div_eq_mul_inv, mul_comm]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hc_pow : c⁻¹ ^ (m - i.1) * c ^ m * c⁻¹ ^ n * c⁻¹ ^ (j.1 - n) = c ^ i.1 * c⁻¹ ^ j.1 := by
      have hm_pow : c ^ m = c ^ (m - i.1) * c ^ i.1 := by rw [← pow_add, Nat.sub_add_cancel hi_le]
      have hj_pow : c⁻¹ ^ j.1 = c⁻¹ ^ n * c⁻¹ ^ (j.1 - n) := by
        rw [← pow_add, Nat.add_sub_of_le hj_ge]
      have hci : c⁻¹ ^ (m - i.1) * c ^ (m - i.1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]
      rw [hm_pow, hj_pow]
      calc
        c⁻¹ ^ (m - i.1) * (c ^ (m - i.1) * c ^ i.1) * c⁻¹ ^ n * c⁻¹ ^ (j.1 - n)
            = (c⁻¹ ^ (m - i.1) * c ^ (m - i.1)) * (c ^ i.1 * (c⁻¹ ^ n * c⁻¹ ^ (j.1 - n))) := by ring
        _ = c ^ i.1 * (c⁻¹ ^ n * c⁻¹ ^ (j.1 - n)) := by rw [hci, one_mul]
    have hpsi : psiPoly c (m - i.1) (-v k) = c⁻¹ ^ (m - i.1) * v k ^ (m - i.1) := by
      simp [psiPoly_def, div_eq_mul_inv, mul_pow, mul_comm]
    rw [hpsi, prodOmitRight_ratG_eq_pow_div, Nat.add_sub_cancel, div_eq_mul_inv (c ^ m / _),
      hprod_inv, partialCauchyAuxF, prod_sub_eq_sum_elemSymm u (v k)]
    set D : ℂ := ∏ q : Fin (m + 1) with q ≠ k, (v k - v q)
    calc
      c⁻¹ ^ (m - i.1) * v k ^ (m - i.1) *
          (c ^ m / D * (c⁻¹ ^ n * ∑ r ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ r * elemSymm u r * v k ^ (n - r)) *
            (c⁻¹ ^ (j.1 - n) * ∑ l ∈ Finset.range (j.1 - n + 1),
              compSymm u (j.1 - n - l) * elemSymm (-omitElem v k) l))
          = (c⁻¹ ^ (m - i.1) * c ^ m * c⁻¹ ^ n * c⁻¹ ^ (j.1 - n)) *
              (v k ^ (m - i.1) * D⁻¹ *
                (∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * elemSymm u r * v k ^ (n - r)) *
                ∑ l ∈ Finset.range (j.1 - n + 1),
                  compSymm u (j.1 - n - l) * elemSymm (-omitElem v k) l) := by
            simp only [div_eq_mul_inv]; ring
      _ = (c ^ i.1 * c⁻¹ ^ j.1) *
            ∑ l ∈ Finset.range (j.1 - n + 1), compSymm u (j.1 - n - l) *
              ∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
                (v k ^ ((m - i.1) + (n - p)) * (-1 : ℂ) ^ l * elemSymm (omitElem v k) l * D⁻¹) := by
            rw [hc_pow]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [elemSymm_neg (omitElem v k) l]
            calc
              (v k ^ (m - i.1) * D⁻¹ *
                  ∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * elemSymm u r * v k ^ (n - r)) *
                  (compSymm u (j.1 - n - l) * ((-1 : ℂ) ^ l * elemSymm (omitElem v k) l))
                  = compSymm u (j.1 - n - l) *
                      ((∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * elemSymm u r * v k ^ (n - r)) *
                        (v k ^ (m - i.1) * (-1 : ℂ) ^ l * elemSymm (omitElem v k) l * D⁻¹)) := by
                    ring
              _ = compSymm u (j.1 - n - l) *
                    ∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
                      (v k ^ ((m - i.1) + (n - p)) * (-1 : ℂ) ^ l *
                        elemSymm (omitElem v k) l * D⁻¹) := by
                    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
                    rw [elemSymm_neg u p, pow_add (v k) (m - i.1) (n - p)]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hswap :
      (∑ k : Fin (m + 1), ∑ l ∈ Finset.range (j.1 - n + 1), compSymm u (j.1 - n - l) *
        ∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
          (v k ^ ((m - i.1) + (n - p)) * (-1 : ℂ) ^ l * elemSymm (omitElem v k) l *
            (∏ q : Fin (m + 1) with q ≠ k, (v k - v q))⁻¹)) =
        ∑ l ∈ Finset.range (j.1 - n + 1), compSymm u (j.1 - n - l) *
          ∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
            if (m - i.1) + (n - p) + l = m then 1 else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    simpa only [← omitElem_def] using
      sum_pow_mul_elemSymm_omit_eq_ite hv (show (m - i.1) + (n - p) ≤ m by omega) l
  rw [hswap]
  by_cases hij_lt : j.1 < i.1
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    suffices h0 : (∑ l ∈ Finset.range (j.1 - n + 1), compSymm u (j.1 - n - l) *
        ∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
          if (m - i.1) + (n - p) + l = m then (1 : ℂ) else 0) = 0 by rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl_lt := Finset.mem_range.mp hl
    suffices hp0 : (∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
        if (m - i.1) + (n - p) + l = m then (1 : ℂ) else 0) = 0 by rw [hp0, mul_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_lt := Finset.mem_range.mp hp
    simp [show (m - i.1) + (n - p) + l ≠ m by omega]
  · have hij_le : i.1 ≤ j.1 := Nat.le_of_not_lt hij_lt
    rw [← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]
    have hrefl :
        (∑ r ∈ Finset.range (j.1 - n + 1), compSymm u (j.1 - n - (j.1 - n - r)) *
          ∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
            if (m - i.1) + (n - p) + (j.1 - n - r) = m then (1 : ℂ) else 0) =
          ∑ r ∈ Finset.range (j.1 - n + 1),
            if r ≤ j.1 - i.1 then compSymm u r * elemSymm (-u) (j.1 - i.1 - r) else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ j.1 - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Nat.sub_sub_self hr_le]; split_ifs with hrs
      · congr 1
        by_cases hqn : j.1 - i.1 - r ≤ n
        · rw [Finset.sum_eq_single (j.1 - i.1 - r)]
          · simp [show (m - i.1) + (n - (j.1 - i.1 - r)) + (j.1 - n - r) = m by omega]
          · intro p hp hne
            have hp_lt := Finset.mem_range.mp hp
            simp [show (m - i.1) + (n - p) + (j.1 - n - r) ≠ m by omega]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        · rw [elemSymm_of_gt (Nat.lt_of_not_ge hqn)]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_lt := Finset.mem_range.mp hp
          simp [show (m - i.1) + (n - p) + (j.1 - n - r) ≠ m by omega]
      · suffices hp0 : (∑ p ∈ Finset.range (n + 1), elemSymm (-u) p *
            if (m - i.1) + (n - p) + (j.1 - n - r) = m then (1 : ℂ) else 0) = 0 by
          rw [hp0, mul_zero]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp_lt := Finset.mem_range.mp hp
        simp [show (m - i.1) + (n - p) + (j.1 - n - r) ≠ m by omega]
    rw [hrefl]
    have hsub_sum :
        (∑ r ∈ Finset.range (j.1 - n + 1),
            if r ≤ j.1 - i.1 then compSymm u r * elemSymm (-u) (j.1 - i.1 - r) else 0) =
          ∑ r ∈ Finset.range (j.1 - i.1 + 1), compSymm u r * elemSymm (-u) (j.1 - i.1 - r) := by
      rw [← Finset.sum_subset (Finset.range_mono (show j.1 - i.1 + 1 ≤ j.1 - n + 1 by omega))]
      · exact Finset.sum_congr rfl fun r hr ↦ by
          simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
      · intro r _ hr_not
        simp [show ¬ r ≤ j.1 - i.1 from fun h ↦ hr_not (Finset.mem_range.mpr (by omega))]
    rw [hsub_sum, sum_compSymm_mul_elemSymm_neg]
    by_cases hij_eq : i = j
    · subst hij_eq; simp only [Nat.sub_self, ↓reduceIte, mul_one]
      rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
    · have hval_ne : i.1 ≠ j.1 := fun h ↦ hij_eq (Fin.ext h)
      simp [hij_eq, show j.1 - i.1 ≠ 0 by omega]

/-- Right inverse identity `C_{nm}(ū | v̄) * IC_{nm}(ū | v̄) = 1` when `n ≤ m`, `c ≠ 0`, `u` and
`v` are injective, and `∀ i j, u i ≠ v j`. -/
theorem partialCauchyLe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    partialCauchyLe c hnm u v * partialCauchyInvLe c hnm u v = 1 := by
  cases m with
  | zero => ext i; exact i.elim0
  | succ m =>
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [partialCauchyLe_apply, partialCauchyInvLe_apply, Nat.add_sub_cancel]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · simp only [hi, hj, ↓reduceDIte]
      have hiff : (⟨i.1, hi⟩ : Fin n) = ⟨j.1, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa only [hiff] using block1_partialCauchyLe_mul_inv hc hnm hu hv huv ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
      exact block3_partialCauchyLe_mul_inv hc hnm hv huv ⟨i.1, hi⟩ hj
    · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceIte]
      exact block2_partialCauchyLe_mul_inv hc hnm hv huv hi ⟨j.1, hj⟩
    · simp only [hi, hj, ↓reduceDIte]
      exact block4_partialCauchyLe_mul_inv hc hnm hv hi hj

/-- Left inverse identity `IC_{nm}(ū | v̄) * C_{nm}(ū | v̄) = 1` when `n ≤ m`. -/
theorem partialCauchyInvLe_mul {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    partialCauchyInvLe c hnm u v * partialCauchyLe c hnm u v = 1 :=
  mul_eq_one_comm.mp (partialCauchyLe_mul_inv hc hnm hu hv huv)

/-- Nonsingular matrix inverse `(partialCauchyLe c hnm u v)⁻¹ = partialCauchyInvLe c hnm u v`. -/
theorem partialCauchyLe_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    (partialCauchyLe c hnm u v)⁻¹ = partialCauchyInvLe c hnm u v :=
  Matrix.inv_eq_right_inv (partialCauchyLe_mul_inv hc hnm hu hv huv)

/-- Left inverse identity `IC_{nm}(ū | v̄) * C_{nm}(ū | v̄) = 1` when `m ≤ n`. -/
theorem partialCauchyInvGe_mul {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    partialCauchyInvGe c hmn u v * partialCauchyGe c hmn u v = 1 := by
  have hnv : Function.Injective (-v) := fun i j h ↦ hv (neg_inj.mp h)
  have hnu : Function.Injective (-u) := fun i j h ↦ hu (neg_inj.mp h)
  have hvnu : ∀ j i, (-v) j ≠ (-u) i := fun j i h ↦ huv i j (neg_inj.mp h).symm
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_one,
    partialCauchyGe_transpose, partialCauchyInvGe_transpose,
    partialCauchyLe_mul_inv hc hmn hnv hnu hvnu]

/-- Right inverse identity `C_{nm}(ū | v̄) * IC_{nm}(ū | v̄) = 1` when `m ≤ n`. -/
theorem partialCauchyGe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    partialCauchyGe c hmn u v * partialCauchyInvGe c hmn u v = 1 :=
  mul_eq_one_comm.mp (partialCauchyInvGe_mul hc hmn hu hv huv)

/-- Nonsingular matrix inverse `(partialCauchyGe c hmn u v)⁻¹ = partialCauchyInvGe c hmn u v`. -/
theorem partialCauchyGe_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    (partialCauchyGe c hmn u v)⁻¹ = partialCauchyInvGe c hmn u v :=
  Matrix.inv_eq_right_inv (partialCauchyGe_mul_inv hc hmn hu hv huv)

/-- Unified right inverse `partialCauchy c u v * partialCauchyInv c u v = 1`. -/
theorem partialCauchy_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    partialCauchy c u v * partialCauchyInv c u v = 1 := by
  by_cases hnm : n ≤ m
  · rw [partialCauchy_of_le c hnm, partialCauchyInv_of_le c hnm]
    let e := finCongr (Nat.max_eq_right hnm)
    change (partialCauchyLe c hnm u v).submatrix e e *
      (partialCauchyInvLe c hnm u v).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, partialCauchyLe_mul_inv hc hnm hu hv huv,
      Matrix.submatrix_one_equiv]
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    rw [partialCauchy_of_ge c hmn, partialCauchyInv_of_ge c hmn]
    let e := finCongr (Nat.max_eq_left hmn)
    change (partialCauchyGe c hmn u v).submatrix e e *
      (partialCauchyInvGe c hmn u v).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, partialCauchyGe_mul_inv hc hmn hu hv huv,
      Matrix.submatrix_one_equiv]

/-- Unified left inverse `partialCauchyInv c u v * partialCauchy c u v = 1`. -/
theorem partialCauchyInv_mul {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    partialCauchyInv c u v * partialCauchy c u v = 1 :=
  mul_eq_one_comm.mp (partialCauchy_mul_inv hc hu hv huv)

/-- Unified nonsingular matrix inverse `(partialCauchy c u v)⁻¹ = partialCauchyInv c u v`. -/
theorem partialCauchy_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    (partialCauchy c u v)⁻¹ = partialCauchyInv c u v :=
  Matrix.inv_eq_right_inv (partialCauchy_mul_inv hc hu hv huv)

/-! ### 3. Exact determinant of the partial Cauchy matrix -/

private lemma det_eq_entry_of_row_eq_one {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (r : Fin m)
    (hM : ∀ i ≠ r, ∀ j, M i j = (1 : Matrix (Fin m) (Fin m) ℂ) i j) :
    M.det = M r r := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M i i) (Finset.mem_univ r)]
    have h1 : ∏ i ∈ Finset.univ.erase r, M i i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [hM i (Finset.mem_erase.mp hi).1 i, Matrix.one_apply_eq]
    rw [h1, mul_one]
  · intro σ _ hσ1
    have hex : ∃ k : Fin m, σ k ≠ k := by by_contra! hall; exact hσ1 (Equiv.ext hall)
    obtain ⟨k, hk⟩ := hex
    suffices h0 : ∏ i : Fin m, M (σ i) i = 0 by simp [h0]
    by_cases hskr : σ k = r
    · have hkr : k ≠ r := fun h ↦ hk (h ▸ hskr)
      have hsrr : σ r ≠ r := fun h ↦ hkr (σ.injective (hskr.trans h.symm))
      exact Finset.prod_eq_zero (Finset.mem_univ r)
        (by rw [hM (σ r) hsrr r, Matrix.one_apply_ne hsrr])
    · exact Finset.prod_eq_zero (Finset.mem_univ k)
        (by rw [hM (σ k) hskr k, Matrix.one_apply_ne hk])
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma prod_pair_const_eq_mul_Ioi (c : ℂ) (n : ℕ) :
    (∏ _i : Fin n, ∏ _j : Fin n, c) =
      c ^ n * ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (c * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ (f := fun i : Fin (n + 1) ↦ ∏ _j ∈ Finset.Ioi i, (c * c)),
      Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.prod_Ioi_succ]
    simp only [Finset.prod_const, Finset.card_fin] at ih ⊢
    calc
      (c ^ (n + 1)) ^ (n + 1) = c * (c * c) ^ n * (c ^ n) ^ n := by ring
      _ = c * (c * c) ^ n * (c ^ n * ∏ x : Fin n, (c * c) ^ (Finset.Ioi x).card) := by rw [ih]
      _ = c ^ (n + 1) * ((c * c) ^ n * ∏ x : Fin n, (c * c) ^ (Finset.Ioi x).card) := by ring

private lemma det_partialCauchyLe_self {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u v : Fin n → ℂ}
    (huv : ∀ i j, u i ≠ v j) :
    (partialCauchyLe c (le_refl n) u v).det =
      prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v := by
  rw [partialCauchyLe_self_eq_smul_cauchySubMatrix, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_cauchySubMatrix (fun i j ↦ sub_ne_zero.mpr (huv i j)),
    prodPair_apply, vdmDelta_eq_prod_sub_div, vdmDeltaPrime_eq_prod_sub_div]
  have hp1 : (∏ i : Fin n, ∏ j : Fin n, ratG c (u i) (v j)) =
      (∏ _i : Fin n, ∏ _j : Fin n, c) / ∏ i : Fin n, ∏ j : Fin n, (u i - v j) := by
    simp_rw [ratG_def, Finset.prod_div_distrib]
  have hp2 :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i) / c) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) / c) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i) * (v i - v j)) /
        ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (c * c) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ (mul_div_mul_comm _ _ _ _).symm
  have hc_ne : (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (c * c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ mul_ne_zero hc hc
  rw [hp1, prod_pair_const_eq_mul_Ioi, mul_assoc, hp2]
  set P_num : ℂ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i) * (v i - v j)
  set P_den : ℂ := ∏ i : Fin n, ∏ j : Fin n, (u i - v j)
  set C_ioi : ℂ := ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (c * c)
  field_simp [hc_ne]

private lemma exists_complex_notMem (s : Finset ℂ) : ∃ x : ℂ, x ∉ s := by
  let R : ℝ := 1 + ∑ z ∈ s, ‖z‖
  refine ⟨(R : ℂ), fun hmem ↦ ?_⟩
  have hle : ‖(R : ℂ)‖ ≤ ∑ z ∈ s, ‖z‖ := Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hmem
  have hpos : 0 ≤ ∑ z ∈ s, ‖z‖ := Finset.sum_nonneg fun z _ ↦ norm_nonneg z
  rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [R]; linarith)] at hle
  dsimp [R] at hle; linarith

private lemma vdmDelta_snoc (c : ℂ) {n : ℕ} (u : Fin n → ℂ) (x : ℂ) :
    vdmDelta c (Fin.snoc (α := fun _ ↦ ℂ) u x) =
      vdmDelta c u * ∏ p : Fin n, (x - u p) / c := by
  let u' : Fin (n + 1) → ℂ := Fin.snoc u x
  change vdmDelta c u' = _
  rw [vdmDelta_eq_prod_sub_div, vdmDelta_eq_prod_sub_div, Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
  rw [hlast, Finset.prod_empty, mul_one]
  have hstep : ∀ p : Fin n,
      (∏ j ∈ Finset.Ioi p.castSucc, (u' j - u' p.castSucc) / c) =
        (∏ q ∈ Finset.Ioi p, (u q - u p) / c) * ((x - u p) / c) := by
    intro p
    have hset : Finset.Ioi p.castSucc =
        insert (Fin.last n) ((Finset.Ioi p).map Fin.castSuccEmb) := by
      ext j; refine Fin.lastCases ?_ (fun q ↦ ?_) j
      · simp [Fin.castSucc_lt_last]
      · simp [Fin.le_last]
    rw [hset, Finset.prod_insert (by simp), Finset.prod_map]
    simp [u', Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
  simp_rw [hstep]; rw [Finset.prod_mul_distrib]

private lemma vdmDelta_eq_zero_of_not_injective (c : ℂ) {n : ℕ} {u : Fin n → ℂ}
    (hu : ¬ Function.Injective u) : vdmDelta c u = 0 := by
  simp only [Function.Injective, not_forall] at hu
  rcases hu with ⟨i, j, hij, hne⟩
  rw [vdmDelta_eq_prod_sub_div]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hij]))
  · exact (hne rfl).elim
  · exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hij]))

private lemma det_partialCauchyLe_inj {c : ℂ} (hc : c ≠ 0) {m : ℕ} (k : ℕ) :
    ∀ {n : ℕ} (_hk : n + k = m) (hnm : n ≤ m) {u : Fin n → ℂ} {v : Fin m → ℂ},
      Function.Injective u → Function.Injective v → (∀ i j, u i ≠ v j) →
      (partialCauchyLe c hnm u v).det =
        prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v := by
  induction k with
  | zero => intro n hk _ u v _ _ huv; subst hk; exact det_partialCauchyLe_self hc huv
  | succ k ih =>
    intro n hk hnm u v hu hv huv
    have hnm' : n + 1 ≤ m := by omega
    obtain ⟨x, hx_not⟩ := exists_complex_notMem (Finset.univ.image u ∪ Finset.univ.image v)
    have hxu : ∀ p : Fin n, x ≠ u p := fun p h ↦
      hx_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, h.symm⟩))
    have hxv : ∀ q : Fin m, x ≠ v q := fun q h ↦
      hx_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, h.symm⟩))
    let u' : Fin (n + 1) → ℂ := Fin.snoc u x
    have hu' : Function.Injective u' := by
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        intro hij
      · rfl
      · simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hxu j' hij).elim
      · simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hxu i' hij.symm).elim
      · simp only [u', Fin.snoc_castSucc] at hij; exact congr_arg Fin.castSucc (hu hij)
    have huv' : ∀ i j, u' i ≠ v j := fun i j ↦
      Fin.lastCases (by simpa [u', Fin.snoc_last] using hxv j)
        (fun i' ↦ by simpa [u', Fin.snoc_castSucc] using huv i' j) i
    let A := partialCauchyLe c hnm' u' v
    let B := partialCauchyLe c hnm u v
    let Binv := partialCauchyInvLe c hnm u v
    let r : Fin m := ⟨n, hnm'⟩
    have hAB_row : ∀ i : Fin m, i ≠ r → ∀ j : Fin m,
        (A * Binv) i j = (1 : Matrix (Fin m) (Fin m) ℂ) i j := by
      intro i hir j
      have hrow : ∀ q : Fin m, A i q = B i q := by
        intro q; simp only [A, B, partialCauchyLe_apply]
        by_cases hi : i.1 < n
        · have hi' : i.1 < n + 1 := Nat.lt_succ_of_lt hi
          simp only [hi, hi', ↓reduceDIte]
          have hcast : (⟨i.1, hi'⟩ : Fin (n + 1)) = (⟨i.1, hi⟩ : Fin n).castSucc := rfl
          dsimp only [u']; rw [hcast, Fin.snoc_castSucc]
        · have hi_ne : i.1 ≠ n := fun h ↦ hir (Fin.ext h)
          simp [hi, show ¬ i.1 < n + 1 by omega]
      have hmul : (A * Binv) i j = (B * Binv) i j := by
        simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hrow q]
      rw [hmul, partialCauchyLe_mul_inv hc hnm hu hv huv]
    have hdet_AB : (A * Binv).det = (A * Binv) r r := det_eq_entry_of_row_eq_one _ r hAB_row
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by omega : m ≠ 0)).ne'
    subst hm'
    have hrr : (A * Binv) r r = prodRight (ratG c) x v * ∏ p : Fin n, (x - u p) / c := by
      rw [Matrix.mul_apply]
      have hcard : (Finset.univ : Finset (Fin n)).card < m' + 1 := by simp; omega
      have hsum_x := sum_ratG_mul_prodOmitRight_mul_prod (Finset.univ : Finset (Fin n)) u hc
        hcard hv hxv
      have hterm : ∀ q : Fin (m' + 1), A r q * Binv q r =
          (-1 : ℂ) ^ n * (ratG c x (v q) * prodOmitRight (ratG c) (v q) v q *
            ∏ p ∈ (Finset.univ : Finset (Fin n)), (u p - v q) / c) := by
        intro q
        have hAr : A r q = ratG c x (v q) := by
          simp only [A, partialCauchyLe_apply, r, Nat.lt_succ_self, ↓reduceDIte]
          have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
          dsimp only [u']; rw [hlast, Fin.snoc_last]
        have hBr : Binv q r = prodOmitRight (ratG c) (v q) v q / prodRight (ratG c) (v q) u := by
          simp [Binv, r]
        have hpinv : (prodRight (ratG c) (v q) u)⁻¹ =
            (-1 : ℂ) ^ n * ∏ p ∈ (Finset.univ : Finset (Fin n)), (u p - v q) / c := by
          rw [prodRight_apply, ← Finset.prod_inv_distrib]
          have h1 : (∏ p : Fin n, (ratG c (v q) (u p))⁻¹) =
              ∏ p : Fin n, (-1 : ℂ) * ((u p - v q) / c) :=
            Finset.prod_congr rfl fun p _ ↦ by rw [ratG_def, inv_div]; ring
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        rw [hAr, hBr, div_eq_mul_inv, hpinv]; ring
      simp_rw [hterm]; rw [← Finset.mul_sum, hsum_x]
      have hsign : (-1 : ℂ) ^ n * (∏ p : Fin n, (u p - x) / c) = ∏ p : Fin n, (x - u p) / c := by
        have h1 : (∏ p : Fin n, (x - u p) / c) = ∏ p : Fin n, (-1 : ℂ) * ((u p - x) / c) :=
          Finset.prod_congr rfl fun p _ ↦ by ring
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      calc
        (-1 : ℂ) ^ n * (prodRight (ratG c) x v * ∏ p : Fin n, (u p - x) / c)
            = prodRight (ratG c) x v * ((-1 : ℂ) ^ n * ∏ p : Fin n, (u p - x) / c) := by ring
        _ = prodRight (ratG c) x v * ∏ p : Fin n, (x - u p) / c := by rw [hsign]
    have hA_det : A.det =
        (prodRight (ratG c) x v * ∏ p : Fin n, (x - u p) / c) *
          (prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v) := by
      rw [ih (by omega) hnm' hu' hv huv']
      have hpp : prodPair (ratG c) u' v = prodPair (ratG c) u v * prodRight (ratG c) x v := by
        rw [prodPair_apply, Fin.prod_univ_castSucc]
        simp [u', Fin.snoc_castSucc, Fin.snoc_last, prodPair_apply, prodRight_apply]
      rw [hpp, vdmDelta_snoc]; ring
    have hα_ne : prodRight (ratG c) x v * (∏ p : Fin n, (x - u p) / c) ≠ 0 :=
      mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun q _ ↦ div_ne_zero hc (sub_ne_zero.mpr (hxv q)))
        (Finset.prod_ne_zero_iff.mpr fun p _ ↦ div_ne_zero (sub_ne_zero.mpr (hxu p)) hc)
    have hmul_det : (A * Binv).det * B.det = A.det := by
      rw [← Matrix.det_mul, mul_assoc, partialCauchyInvLe_mul hc hnm hu hv huv, mul_one]
    rw [hdet_AB, hrr, hA_det] at hmul_det
    exact mul_left_cancel₀ hα_ne hmul_det

/-- Exact determinant formula for `partialCauchyLe`: when `c ≠ 0` and `∀ i j, u i ≠ v j`,
`(partialCauchyLe c hnm u v).det = prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v`. -/
theorem det_partialCauchyLe {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (huv : ∀ i j, u i ≠ v j) :
    (partialCauchyLe c hnm u v).det =
      prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v := by
  by_cases hu : Function.Injective u
  · by_cases hv : Function.Injective v
    · exact det_partialCauchyLe_inj hc (m - n) (Nat.add_sub_of_le hnm) hnm hu hv huv
    · have hlhs : (partialCauchyLe c hnm u v).det = 0 := by
        simp only [Function.Injective, not_forall] at hv
        rcases hv with ⟨j₁, j₂, hj, hne⟩
        exact Matrix.det_zero_of_column_eq hne fun i ↦ by simp [partialCauchyLe_apply, hj]
      have hnv : ¬ Function.Injective (-v) := fun h ↦ hv fun j₁ j₂ hj ↦ h (congr_arg Neg.neg hj)
      rw [hlhs, vdmDeltaPrime_eq_vdmDelta_neg, vdmDelta_eq_zero_of_not_injective c hnv, mul_zero]
  · have hlhs : (partialCauchyLe c hnm u v).det = 0 := by
      simp only [Function.Injective, not_forall] at hu
      rcases hu with ⟨i₁, i₂, hi, hne⟩
      have hcast_ne : Fin.castLE hnm i₁ ≠ Fin.castLE hnm i₂ := fun h ↦
        hne (Fin.castLE_injective hnm h)
      refine Matrix.det_zero_of_row_eq hcast_ne ?_
      ext j; simp [partialCauchyLe_apply, i₁.2, i₂.2, hi]
    rw [hlhs, vdmDelta_eq_zero_of_not_injective c hu, mul_zero, zero_mul]

/-- Exact determinant formula for `partialCauchyGe`: when `c ≠ 0` and `∀ i j, u i ≠ v j`,
`(partialCauchyGe c hmn u v).det = prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v`. -/
theorem det_partialCauchyGe {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (huv : ∀ i j, u i ≠ v j) :
    (partialCauchyGe c hmn u v).det =
      prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v := by
  have hvnu : ∀ j i, (-v) j ≠ (-u) i := fun j i h ↦ huv i j (neg_inj.mp h).symm
  rw [← Matrix.det_transpose, partialCauchyGe_transpose, det_partialCauchyLe hc hmn hvnu]
  have hpp : prodPair (ratG c) (-v) (-u) = prodPair (ratG c) u v := by
    rw [prodPair_apply, prodPair_apply, Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ratG_neg_neg c (v j) (u i)
  rw [hpp, ← vdmDeltaPrime_eq_vdmDelta_neg c v, vdmDeltaPrime_eq_vdmDelta_neg c (-u), neg_neg]
  ring

/-- Unified exact determinant formula for `partialCauchy`: when `c ≠ 0` and `∀ i j, u i ≠ v j`,
`(partialCauchy c u v).det = prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v`. -/
theorem det_partialCauchy {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    {u : Fin n → ℂ} {v : Fin m → ℂ} (huv : ∀ i j, u i ≠ v j) :
    (partialCauchy c u v).det =
      prodPair (ratG c) u v * vdmDelta c u * vdmDeltaPrime c v := by
  by_cases hnm : n ≤ m
  · rw [partialCauchy_of_le c hnm]
    let e := finCongr (Nat.max_eq_right hnm)
    change ((partialCauchyLe c hnm u v).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self, det_partialCauchyLe hc hnm huv]
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    rw [partialCauchy_of_ge c hmn]
    let e := finCongr (Nat.max_eq_left hmn)
    change ((partialCauchyGe c hmn u v).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self, det_partialCauchyGe hc hmn huv]

/-! ### 4. Shifted partial Cauchy matrices, determinants, and inverses -/

/-- Shifted partial Cauchy matrix `C̃_{nm}(ū | v̄)` of size `m × m` when `n ≤ m`, replacing
`g(u_i, v_j)` by `h(u_i, v_j)⁻¹` in the top `n` rows. -/
noncomputable def shiftedPartialCauchyLe (c : ℂ) {n m : ℕ} (_hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if h : i.1 < n then (ratH c (u ⟨i.1, h⟩) (v j))⁻¹ else psiPoly c (m - 1 - i.1) (-v j)

/-- Unfolding identity for `shiftedPartialCauchyLe`. -/
theorem shiftedPartialCauchyLe_def (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    shiftedPartialCauchyLe c hnm u v = Matrix.of fun i j ↦
      if h : i.1 < n then (ratH c (u ⟨i.1, h⟩) (v j))⁻¹ else psiPoly c (m - 1 - i.1) (-v j) := rfl

/-- Entrywise evaluation of `shiftedPartialCauchyLe`. -/
@[simp, grind =]
theorem shiftedPartialCauchyLe_apply (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) (i j : Fin m) :
    shiftedPartialCauchyLe c hnm u v i j =
      if h : i.1 < n then (ratH c (u ⟨i.1, h⟩) (v j))⁻¹ else psiPoly c (m - 1 - i.1) (-v j) := rfl

/-- Shifted partial Cauchy matrix `C̃_{nm}(ū | v̄)` of size `n × n` when `m ≤ n`, replacing
`g(u_i, v_j)` by `h(u_i, v_j)⁻¹` in the left `m` columns. -/
noncomputable def shiftedPartialCauchyGe (c : ℂ) {n m : ℕ} (_hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if h : j.1 < m then (ratH c (u i) (v ⟨j.1, h⟩))⁻¹ else psiPoly c (n - 1 - j.1) (u i)

/-- Unfolding identity for `shiftedPartialCauchyGe`. -/
theorem shiftedPartialCauchyGe_def (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    shiftedPartialCauchyGe c hmn u v = Matrix.of fun i j ↦
      if h : j.1 < m then (ratH c (u i) (v ⟨j.1, h⟩))⁻¹ else psiPoly c (n - 1 - j.1) (u i) := rfl

/-- Entrywise evaluation of `shiftedPartialCauchyGe`. -/
@[simp, grind =]
theorem shiftedPartialCauchyGe_apply (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) (i j : Fin n) :
    shiftedPartialCauchyGe c hmn u v i j =
      if h : j.1 < m then (ratH c (u i) (v ⟨j.1, h⟩))⁻¹ else psiPoly c (n - 1 - j.1) (u i) := rfl

/-- Unified `max n m × max n m` shifted partial Cauchy matrix `C̃_{nm}(ū | v̄)`. -/
noncomputable def shiftedPartialCauchy (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin (max n m)) (Fin (max n m)) ℂ :=
  if hnm : n ≤ m then
    (shiftedPartialCauchyLe c hnm u v).submatrix
      (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
  else
    (shiftedPartialCauchyGe c (Nat.le_of_not_ge hnm) u v).submatrix
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))

/-- Unfolding identity for `shiftedPartialCauchy`. -/
theorem shiftedPartialCauchy_def (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    shiftedPartialCauchy c u v =
      if hnm : n ≤ m then
        (shiftedPartialCauchyLe c hnm u v).submatrix
          (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
      else
        (shiftedPartialCauchyGe c (Nat.le_of_not_ge hnm) u v).submatrix
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm))) := rfl

/-- Entrywise evaluation of `shiftedPartialCauchy`. -/
@[simp]
theorem shiftedPartialCauchy_apply (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (i j : Fin (max n m)) :
    shiftedPartialCauchy c u v i j =
      if hnm : n ≤ m then
        shiftedPartialCauchyLe c hnm u v
          (Fin.cast (Nat.max_eq_right hnm) i) (Fin.cast (Nat.max_eq_right hnm) j)
      else
        shiftedPartialCauchyGe c (Nat.le_of_not_ge hnm) u v
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) i)
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) j) := by
  rw [shiftedPartialCauchy_def]; split_ifs <;> rfl

/-- Parameter-shift identity `C̃_{nm}(ū | v̄) = C_{nm}(ū + c | v̄)` for `n ≤ m`. -/
theorem shiftedPartialCauchyLe_eq_partialCauchyLe_add (c : ℂ) {n m : ℕ} (hnm : n ≤ m)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    shiftedPartialCauchyLe c hnm u v = partialCauchyLe c hnm (fun i ↦ u i + c) v := by
  ext i j; simp only [shiftedPartialCauchyLe_apply, partialCauchyLe_apply]
  split_ifs with hi
  · rw [ratH_eq_inv_ratG_add, inv_inv]
  · rfl

/-- Parameter-shift identity `C̃_{nm}(ū | v̄) = C_{nm}(ū | v̄ - c)` for `m ≤ n`. -/
theorem shiftedPartialCauchyGe_eq_partialCauchyGe_sub (c : ℂ) {n m : ℕ} (hmn : m ≤ n)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    shiftedPartialCauchyGe c hmn u v = partialCauchyGe c hmn u (fun j ↦ v j - c) := by
  ext i j; simp only [shiftedPartialCauchyGe_apply, partialCauchyGe_apply]
  split_ifs with hj
  · rw [ratH_eq_inv_ratG_sub, inv_inv]
  · rfl

/-- Determinant of `shiftedPartialCauchyLe`: when `c ≠ 0` and `∀ i j, u i - v j + c ≠ 0`,
`(shiftedPartialCauchyLe c hnm u v).det =`
`vdmDelta c u * vdmDeltaPrime c v / prodPair (ratH c) u v`. -/
theorem det_shiftedPartialCauchyLe {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (huvc : ∀ i j, u i - v j + c ≠ 0) :
    (shiftedPartialCauchyLe c hnm u v).det =
      vdmDelta c u * vdmDeltaPrime c v / prodPair (ratH c) u v := by
  have huv' : ∀ i j, u i + c ≠ v j := fun i j h ↦ huvc i j (by linear_combination h)
  rw [shiftedPartialCauchyLe_eq_partialCauchyLe_add, det_partialCauchyLe hc hnm huv']
  have hvdm : vdmDelta c (fun i ↦ u i + c) = vdmDelta c u := by
    simp only [vdmDelta_eq_prod_sub_div]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring
  have hpp : prodPair (ratG c) (fun i ↦ u i + c) v = (prodPair (ratH c) u v)⁻¹ := by
    simp only [prodPair_apply, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      rw [ratH_eq_inv_ratG_add, inv_inv]
  rw [hvdm, hpp, div_eq_mul_inv]; ring

/-- Determinant of `shiftedPartialCauchyGe`: when `c ≠ 0` and `∀ i j, u i - v j + c ≠ 0`,
`(shiftedPartialCauchyGe c hmn u v).det =`
`vdmDelta c u * vdmDeltaPrime c v / prodPair (ratH c) u v`. -/
theorem det_shiftedPartialCauchyGe {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (huvc : ∀ i j, u i - v j + c ≠ 0) :
    (shiftedPartialCauchyGe c hmn u v).det =
      vdmDelta c u * vdmDeltaPrime c v / prodPair (ratH c) u v := by
  have huv' : ∀ i j, u i ≠ v j - c := fun i j h ↦ huvc i j (by linear_combination h)
  rw [shiftedPartialCauchyGe_eq_partialCauchyGe_sub, det_partialCauchyGe hc hmn huv']
  have hvdm : vdmDeltaPrime c (fun j ↦ v j - c) = vdmDeltaPrime c v := by
    simp only [vdmDeltaPrime_eq_prod_sub_div]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring
  have hpp : prodPair (ratG c) u (fun j ↦ v j - c) = (prodPair (ratH c) u v)⁻¹ := by
    simp only [prodPair_apply, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      rw [ratH_eq_inv_ratG_sub, inv_inv]
  rw [hvdm, hpp, div_eq_mul_inv]; ring

/-- Unified determinant formula for `shiftedPartialCauchy`. -/
theorem det_shiftedPartialCauchy {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    {u : Fin n → ℂ} {v : Fin m → ℂ} (huvc : ∀ i j, u i - v j + c ≠ 0) :
    (shiftedPartialCauchy c u v).det =
      vdmDelta c u * vdmDeltaPrime c v / prodPair (ratH c) u v := by
  rw [shiftedPartialCauchy_def]; split_ifs with hnm
  · let e := finCongr (Nat.max_eq_right hnm)
    change ((shiftedPartialCauchyLe c hnm u v).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self, det_shiftedPartialCauchyLe hc hnm huvc]
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    let e := finCongr (Nat.max_eq_left hmn)
    change ((shiftedPartialCauchyGe c hmn u v).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self, det_shiftedPartialCauchyGe hc hmn huvc]

/-- Explicit inverse `partialCauchyInvLe c hnm (fun i ↦ u i + c) v` of `shiftedPartialCauchyLe`. -/
noncomputable def shiftedPartialCauchyInvLe (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  partialCauchyInvLe c hnm (fun i ↦ u i + c) v

/-- Unfolding identity for `shiftedPartialCauchyInvLe`. -/
theorem shiftedPartialCauchyInvLe_def (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    shiftedPartialCauchyInvLe c hnm u v = partialCauchyInvLe c hnm (fun i ↦ u i + c) v := rfl

/-- Entrywise evaluation of `shiftedPartialCauchyInvLe`. -/
@[simp, grind =]
theorem shiftedPartialCauchyInvLe_apply (c : ℂ) {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ)
    (v : Fin m → ℂ) (i j : Fin m) :
    shiftedPartialCauchyInvLe c hnm u v i j = partialCauchyInvLe c hnm (fun k ↦ u k + c) v i j :=
  rfl

/-- Explicit inverse `partialCauchyInvGe c hmn u (fun j ↦ v j - c)` of `shiftedPartialCauchyGe`. -/
noncomputable def shiftedPartialCauchyInvGe (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  partialCauchyInvGe c hmn u (fun j ↦ v j - c)

/-- Unfolding identity for `shiftedPartialCauchyInvGe`. -/
theorem shiftedPartialCauchyInvGe_def (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) :
    shiftedPartialCauchyInvGe c hmn u v = partialCauchyInvGe c hmn u (fun j ↦ v j - c) := rfl

/-- Entrywise evaluation of `shiftedPartialCauchyInvGe`. -/
@[simp, grind =]
theorem shiftedPartialCauchyInvGe_apply (c : ℂ) {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ)
    (v : Fin m → ℂ) (i j : Fin n) :
    shiftedPartialCauchyInvGe c hmn u v i j = partialCauchyInvGe c hmn u (fun k ↦ v k - c) i j :=
  rfl

/-- Unified explicit inverse matrix for `shiftedPartialCauchy`. -/
noncomputable def shiftedPartialCauchyInv (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    Matrix (Fin (max n m)) (Fin (max n m)) ℂ :=
  if hnm : n ≤ m then
    (shiftedPartialCauchyInvLe c hnm u v).submatrix
      (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
  else
    (shiftedPartialCauchyInvGe c (Nat.le_of_not_ge hnm) u v).submatrix
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))

/-- Unfolding identity for `shiftedPartialCauchyInv`. -/
theorem shiftedPartialCauchyInv_def (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) :
    shiftedPartialCauchyInv c u v =
      if hnm : n ≤ m then
        (shiftedPartialCauchyInvLe c hnm u v).submatrix
          (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
      else
        (shiftedPartialCauchyInvGe c (Nat.le_of_not_ge hnm) u v).submatrix
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm))) := rfl

/-- Entrywise evaluation of `shiftedPartialCauchyInv`. -/
@[simp]
theorem shiftedPartialCauchyInv_apply (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (i j : Fin (max n m)) :
    shiftedPartialCauchyInv c u v i j =
      if hnm : n ≤ m then
        shiftedPartialCauchyInvLe c hnm u v
          (Fin.cast (Nat.max_eq_right hnm) i) (Fin.cast (Nat.max_eq_right hnm) j)
      else
        shiftedPartialCauchyInvGe c (Nat.le_of_not_ge hnm) u v
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) i)
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) j) := by
  rw [shiftedPartialCauchyInv_def]; split_ifs <;> rfl

/-- Right inverse `shiftedPartialCauchyLe * shiftedPartialCauchyInvLe = 1`. -/
theorem shiftedPartialCauchyLe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huvc : ∀ i j, u i - v j + c ≠ 0) :
    shiftedPartialCauchyLe c hnm u v * shiftedPartialCauchyInvLe c hnm u v = 1 := by
  rw [shiftedPartialCauchyLe_eq_partialCauchyLe_add, shiftedPartialCauchyInvLe_def]
  exact partialCauchyLe_mul_inv hc hnm (fun i j h ↦ hu (add_right_cancel h)) hv
    (fun i j h ↦ huvc i j (by linear_combination h))

/-- Left inverse `shiftedPartialCauchyInvLe * shiftedPartialCauchyLe = 1`. -/
theorem shiftedPartialCauchyInvLe_mul {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huvc : ∀ i j, u i - v j + c ≠ 0) :
    shiftedPartialCauchyInvLe c hnm u v * shiftedPartialCauchyLe c hnm u v = 1 :=
  mul_eq_one_comm.mp (shiftedPartialCauchyLe_mul_inv hc hnm hu hv huvc)

/-- Inverse `(shiftedPartialCauchyLe c hnm u v)⁻¹ = shiftedPartialCauchyInvLe c hnm u v`. -/
theorem shiftedPartialCauchyLe_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huvc : ∀ i j, u i - v j + c ≠ 0) :
    (shiftedPartialCauchyLe c hnm u v)⁻¹ = shiftedPartialCauchyInvLe c hnm u v :=
  Matrix.inv_eq_right_inv (shiftedPartialCauchyLe_mul_inv hc hnm hu hv huvc)

/-- Left inverse `shiftedPartialCauchyInvGe * shiftedPartialCauchyGe = 1`. -/
theorem shiftedPartialCauchyInvGe_mul {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huvc : ∀ i j, u i - v j + c ≠ 0) :
    shiftedPartialCauchyInvGe c hmn u v * shiftedPartialCauchyGe c hmn u v = 1 := by
  rw [shiftedPartialCauchyGe_eq_partialCauchyGe_sub, shiftedPartialCauchyInvGe_def]
  exact partialCauchyInvGe_mul hc hmn hu (fun i j h ↦ hv (by linear_combination h))
    (fun i j h ↦ huvc i j (by linear_combination h))

/-- Right inverse `shiftedPartialCauchyGe * shiftedPartialCauchyInvGe = 1`. -/
theorem shiftedPartialCauchyGe_mul_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huvc : ∀ i j, u i - v j + c ≠ 0) :
    shiftedPartialCauchyGe c hmn u v * shiftedPartialCauchyInvGe c hmn u v = 1 :=
  mul_eq_one_comm.mp (shiftedPartialCauchyInvGe_mul hc hmn hu hv huvc)

/-- Inverse `(shiftedPartialCauchyGe c hmn u v)⁻¹ = shiftedPartialCauchyInvGe c hmn u v`. -/
theorem shiftedPartialCauchyGe_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huvc : ∀ i j, u i - v j + c ≠ 0) :
    (shiftedPartialCauchyGe c hmn u v)⁻¹ = shiftedPartialCauchyInvGe c hmn u v :=
  Matrix.inv_eq_right_inv (shiftedPartialCauchyGe_mul_inv hc hmn hu hv huvc)

/-- Unified inverse `(shiftedPartialCauchy c u v)⁻¹ = shiftedPartialCauchyInv c u v`. -/
theorem shiftedPartialCauchy_inv {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huvc : ∀ i j, u i - v j + c ≠ 0) :
    (shiftedPartialCauchy c u v)⁻¹ = shiftedPartialCauchyInv c u v := by
  refine Matrix.inv_eq_right_inv ?_
  rw [shiftedPartialCauchy_def, shiftedPartialCauchyInv_def]; split_ifs with hnm
  · let e := finCongr (Nat.max_eq_right hnm)
    change (shiftedPartialCauchyLe c hnm u v).submatrix e e *
      (shiftedPartialCauchyInvLe c hnm u v).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, shiftedPartialCauchyLe_mul_inv hc hnm hu hv huvc,
      Matrix.submatrix_one_equiv]
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    let e := finCongr (Nat.max_eq_left hmn)
    change (shiftedPartialCauchyGe c hmn u v).submatrix e e *
      (shiftedPartialCauchyInvGe c hmn u v).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, shiftedPartialCauchyGe_mul_inv hc hmn hu hv huvc,
      Matrix.submatrix_one_equiv]

end Papers.arxiv_2509_11797
