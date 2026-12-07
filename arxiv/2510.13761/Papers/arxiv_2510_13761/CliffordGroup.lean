module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Nemirovsky, Lee Peleg, Amit Ben
   Kish, Yotam Shapira, "Reduced constant-cost implementations of Clifford operations using
   global interactions", arXiv:2510.13761, https://arxiv.org/abs/2510.13761. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Papers.arxiv_2510_13761.SymplecticDecomposition

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Clifford Group and Symplectic Homomorphism

This module constructs the `n`-qubit Clifford group as the genuine unitary normalizer of the
multi-qubit Pauli group (`InformationTheory.Coding.PauliOp`) inside
`Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`, together with the canonical symplectic group
homomorphism `cliffordGroup n →* Matrix.symplecticGroup (Fin n) (ZMod 2)` (`main.tex:97-117`) and
the uniqueness theorem characterizing Clifford operators up to a layer of single-qubit Pauli gates
and a global phase (`main.tex:103, 206-221`).

## Main definitions

- `Papers.arxiv_2510_13761.pauliSympVec`: binary symplectic vector `(a₁,…,aₙ | b₁,…,bₙ)` of a
  multi-qubit Pauli operator (Eq. (3), `main.tex:101`).
- `Papers.arxiv_2510_13761.siteX`, `Papers.arxiv_2510_13761.siteZ`,
  `Papers.arxiv_2510_13761.siteY`: single-qubit Pauli operators `Xₖ, Zₖ, Yₖ`.
- `Papers.arxiv_2510_13761.cliffordGroup`: the `n`-qubit Clifford group as a `Subgroup` of
  `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`.
- `Papers.arxiv_2510_13761.symplecticHom`: group homomorphism
  `cliffordGroup n →* Matrix.symplecticGroup (Fin n) (ZMod 2)`.
- `Papers.arxiv_2510_13761.pauliLayerZMat`, `Papers.arxiv_2510_13761.pauliLayerXMat`:
  single-qubit Pauli rotation layers `exp(i (π/2) ∑_k μ_k Z_k)` and
  `exp(i (π/2) ∑_k η_k X_k)` (Eqs. (15)–(16), `main.tex:210, 218`).

## Main results

- `Papers.arxiv_2510_13761.pauli_commute_iff_sympOmega`: commutation characterization
  `uᵀ Ω v = 0` (`main.tex:112`).
- `Papers.arxiv_2510_13761.symplecticHom_spec`: conjugation by `U ∈ cliffordGroup n` acts on
  `pauliSympVec` by matrix-vector multiplication with `symplecticHom n U`.
- `Papers.arxiv_2510_13761.eq_mul_pauliLayer_of_symplecticHom_eq`: uniqueness of Clifford
  operators with equal symplectic matrix up to a single-qubit Pauli layer and global phase
  (`main.tex:103, 206-221`).
-/

public section

namespace Papers.arxiv_2510_13761

open InformationTheory.Coding
open scoped Matrix

private lemma zmod2_cases_local (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self_local (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma unitary_mul_ct {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : (U.1 : Matrix α α ℂ) * (U.1 : Matrix α α ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_ct_mul {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : (U.1 : Matrix α α ℂ)ᴴ * (U.1 : Matrix α α ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases_local a with rfl | rfl <;> rcases zmod2_cases_local b with rfl | rfl <;>
    simp [zmod2_add_self_local, ZMod.val_one]

private lemma prod_neg_one_pow_val_local {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

/-- Matrix exponential of a diagonal complex matrix evaluates `Complex.exp` entrywise. -/
theorem exp_diagonal_complex {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun v ↦ Complex.exp (d v)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  ext v
  exact (congrFun Complex.exp_eq_exp_ℂ (d v)).symm

/-- Matrix exponential of a purely imaginary diagonal matrix `Matrix.diagonal (fun v ↦ I * θ v)`
belongs to `Matrix.unitaryGroup α ℂ`. -/
theorem diagonal_exp_I_real_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (θ : α → ℝ) :
    Matrix.diagonal (fun v ↦ Complex.exp (Complex.I * (θ v : ℂ))) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext u v
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have h0 : -Complex.I * (θ u : ℂ) + Complex.I * (θ u : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  · simp [huv]

section PauliSymplectic

/-- Binary symplectic vector `(a₁, …, aₙ | b₁, …, bₙ) ∈ (Fin n ⊕ Fin n) → ZMod 2` of a
multi-qubit Pauli operator (Eq. (3), `main.tex:101`). -/
def pauliSympVec {n : ℕ} (P : PauliOp (Fin n)) : Fin n ⊕ Fin n → ZMod 2 :=
  Sum.elim P.xVec P.zVec

@[simp]
theorem pauliSympVec_inl {n : ℕ} (P : PauliOp (Fin n)) (k : Fin n) :
    pauliSympVec P (.inl k) = P.xVec k := by
  rfl

@[simp]
theorem pauliSympVec_inr {n : ℕ} (P : PauliOp (Fin n)) (k : Fin n) :
    pauliSympVec P (.inr k) = P.zVec k := by
  rfl

@[simp]
theorem pauliSympVec_one (n : ℕ) : pauliSympVec (1 : PauliOp (Fin n)) = 0 := by
  ext x; cases x <;> rfl

@[simp]
theorem pauliSympVec_mul {n : ℕ} (P Q : PauliOp (Fin n)) :
    pauliSympVec (P * Q) = pauliSympVec P + pauliSympVec Q := by
  ext x; cases x <;> rfl

@[simp]
theorem pauliSympVec_inv {n : ℕ} (P : PauliOp (Fin n)) :
    pauliSympVec P⁻¹ = pauliSympVec P := by
  ext x; cases x <;> rfl

/-- Single-qubit Pauli `X_k` operator acting on qubit `k : Fin n`. -/
def siteX {n : ℕ} (k : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliX (Pi.single k 1)

/-- Single-qubit Pauli `Z_k` operator acting on qubit `k : Fin n`. -/
def siteZ {n : ℕ} (k : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliZ (Pi.single k 1)

/-- Single-qubit Pauli `Y_k = i X_k Z_k` operator acting on qubit `k : Fin n`. -/
def siteY {n : ℕ} (k : Fin n) : PauliOp (Fin n) :=
  ⟨1, Pi.single k 1, Pi.single k 1⟩

@[simp]
theorem siteX_phase {n : ℕ} (k : Fin n) : (siteX k).phase = 0 := by
  simp [siteX]

@[simp]
theorem siteX_xVec {n : ℕ} (k : Fin n) : (siteX k).xVec = Pi.single k 1 := by
  simp [siteX]

@[simp]
theorem siteX_zVec {n : ℕ} (k : Fin n) : (siteX k).zVec = 0 := by
  simp [siteX]

@[simp]
theorem siteZ_phase {n : ℕ} (k : Fin n) : (siteZ k).phase = 0 := by
  simp [siteZ]

@[simp]
theorem siteZ_xVec {n : ℕ} (k : Fin n) : (siteZ k).xVec = 0 := by
  simp [siteZ]

@[simp]
theorem siteZ_zVec {n : ℕ} (k : Fin n) : (siteZ k).zVec = Pi.single k 1 := by
  simp [siteZ]

@[simp]
theorem siteY_phase {n : ℕ} (k : Fin n) : (siteY k).phase = 1 := by
  rfl

@[simp]
theorem siteY_xVec {n : ℕ} (k : Fin n) : (siteY k).xVec = Pi.single k 1 := by
  rfl

@[simp]
theorem siteY_zVec {n : ℕ} (k : Fin n) : (siteY k).zVec = Pi.single k 1 := by
  rfl

/-- Matrix entry formula for `siteX k`. -/
theorem siteX_toMatrix_apply {n : ℕ} (k : Fin n) (u v : Fin n → ZMod 2) :
    (siteX k).toMatrix u v = if u = v + Pi.single k 1 then 1 else 0 := by
  simp [siteX, PauliOp.toMatrix_apply]

@[simp]
theorem pauliSympVec_siteX {n : ℕ} (k : Fin n) :
    pauliSympVec (siteX k) = Pi.single (.inl k) 1 := by
  ext x
  cases x with
  | inl j =>
    by_cases h : j = k
    · subst h; simp [siteX, pauliSympVec]
    · simp [siteX, pauliSympVec, Pi.single_eq_of_ne h,
        Pi.single_eq_of_ne (show (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl k by simp [h])]
  | inr j => simp [siteX, pauliSympVec]

@[simp]
theorem pauliSympVec_siteZ {n : ℕ} (k : Fin n) :
    pauliSympVec (siteZ k) = Pi.single (.inr k) 1 := by
  ext x
  cases x with
  | inl j => simp [siteZ, pauliSympVec]
  | inr j =>
    by_cases h : j = k
    · subst h; simp [siteZ, pauliSympVec]
    · simp [siteZ, pauliSympVec, Pi.single_eq_of_ne h,
        Pi.single_eq_of_ne (show (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr k by simp [h])]

/-- Matrix of `siteZ k` is the diagonal matrix with `(-1)^(v k).val` on the diagonal. -/
theorem siteZ_toMatrix_eq_diagonal {n : ℕ} (k : Fin n) :
    (siteZ k).toMatrix = Matrix.diagonal (fun v : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (v k).val) := by
  ext u v
  simp only [siteZ, PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ,
    PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, one_mul, add_zero, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · simp [huv]

/-- Bilinear form `pauliSympVec P ⬝ᵥ (sympOmega n *ᵥ pauliSympVec Q)` agrees with
`PauliOp.symplecticInner P.symplecticVec Q.symplecticVec`. -/
theorem pauliSympVec_dot_sympOmega_eq_symplecticInner {n : ℕ} (P Q : PauliOp (Fin n)) :
    pauliSympVec P ⬝ᵥ (sympOmega n *ᵥ pauliSympVec Q) =
      PauliOp.symplecticInner P.symplecticVec Q.symplecticVec := by
  rw [sympOmega_eq_J, Matrix.J, show (-1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 by
    ext i j
    simp only [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, pauliSympVec_inl,
    pauliSympVec_inr, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, PauliOp.symplecticInner_def, PauliOp.symplecticVec_apply, Finset.sum_add_distrib]

/-- **Pauli commutation via symplectic form (`main.tex:112`)**: two `n`-qubit Pauli operators
commute if and only if `uᵀ Ω v = 0` over `ZMod 2` (and anticommute iff `uᵀ Ω v = 1`). -/
theorem pauli_commute_iff_sympOmega {n : ℕ} (P Q : PauliOp (Fin n)) :
    Commute P Q ↔ pauliSympVec P ⬝ᵥ (sympOmega n *ᵥ pauliSympVec Q) = 0 := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, pauliSympVec_dot_sympOmega_eq_symplecticInner]

/-- Every Pauli operator `P` factors (up to global phase in `{1, i, -1, -i}`) as
`PauliOp.pauliX P.xVec * PauliOp.pauliZ P.zVec`. -/
theorem pauliOp_eq_phase_mul_pauliX_mul_pauliZ {n : ℕ} (P : PauliOp (Fin n)) :
    P = ⟨P.phase, 0, 0⟩ * (PauliOp.pauliX P.xVec * PauliOp.pauliZ P.zVec) := by
  ext <;> simp

end PauliSymplectic

section CliffordGroupDef

/-- The `n`-qubit Clifford group: the subgroup of `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`
consisting of all `2^n × 2^n` unitary matrices that normalize the `n`-qubit Pauli group
`PauliOp (Fin n)` (`main.tex:103`). -/
def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) where
  carrier := {U | ∀ P : PauliOp (Fin n), ∃ Q : PauliOp (Fin n),
    (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * P.toMatrix *
      (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ = Q.toMatrix}
  one_mem' P := ⟨P, by simp⟩
  mul_mem' {U V} hU hV P := by
    obtain ⟨Q₁, hQ₁⟩ := hV P
    obtain ⟨Q₂, hQ₂⟩ := hU Q₁
    refine ⟨Q₂, ?_⟩
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc (U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ) * P.toMatrix *
            ((V : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)ᴴ)
        = (U : Matrix _ _ ℂ) * ((V : Matrix _ _ ℂ) * P.toMatrix * (V : Matrix _ _ ℂ)ᴴ) *
            (U : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix _ _ ℂ) * Q₁.toMatrix * (U : Matrix _ _ ℂ)ᴴ := by rw [hQ₁]
      _ = Q₂.toMatrix := hQ₂
  inv_mem' {U} hU Q := by
    let f : PauliOp (Fin n) → PauliOp (Fin n) := fun P ↦ (hU P).choose
    have hf_spec : ∀ P, (U : Matrix _ _ ℂ) * P.toMatrix * (U : Matrix _ _ ℂ)ᴴ = (f P).toMatrix :=
      fun P ↦ (hU P).choose_spec
    have hct_mul_U : (U.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ * U.1 = 1 :=
      unitary_ct_mul U
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ hEq
      apply PauliOp.toMatrix_injective
      have h1 : (U : Matrix _ _ ℂ) * P₁.toMatrix * (U : Matrix _ _ ℂ)ᴴ =
          (U : Matrix _ _ ℂ) * P₂.toMatrix * (U : Matrix _ _ ℂ)ᴴ := by
        rw [hf_spec P₁, hf_spec P₂, hEq]
      calc P₁.toMatrix
          = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * P₁.toMatrix *
              ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by
            rw [hct_mul_U, Matrix.one_mul, Matrix.mul_one]
        _ = (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * P₁.toMatrix * (U : Matrix _ _ ℂ)ᴴ) *
              (U : Matrix _ _ ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * P₂.toMatrix * (U : Matrix _ _ ℂ)ᴴ) *
              (U : Matrix _ _ ℂ) := by rw [h1]
        _ = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * P₂.toMatrix *
              ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]
        _ = P₂.toMatrix := by rw [hct_mul_U, Matrix.one_mul, Matrix.mul_one]
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    obtain ⟨P, hP⟩ := hf_surj Q
    refine ⟨P, ?_⟩
    have hinv_coe : ((U⁻¹ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
        Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
        (U.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ := by
      rw [← Matrix.star_eq_conjTranspose]; rfl
    rw [hinv_coe, Matrix.conjTranspose_conjTranspose, ← hP, ← hf_spec P]
    calc (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * P.toMatrix * (U : Matrix _ _ ℂ)ᴴ) *
            (U : Matrix _ _ ℂ)
        = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * P.toMatrix *
            ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]
      _ = P.toMatrix := by rw [hct_mul_U, Matrix.one_mul, Matrix.mul_one]

/-- Membership criterion for `cliffordGroup n`. -/
theorem mem_cliffordGroup_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
    U ∈ cliffordGroup n ↔
      ∀ P : PauliOp (Fin n), ∃ Q : PauliOp (Fin n),
        (U : Matrix _ _ ℂ) * P.toMatrix * (U : Matrix _ _ ℂ)ᴴ = Q.toMatrix :=
  Iff.rfl

private lemma finset_insert_mask_split {n : ℕ} {a : Fin n} {t : Finset (Fin n)} (hat : a ∉ t)
    (x : Fin n → ZMod 2) :
    (fun k : Fin n ↦ if k ∈ insert a t then x k else 0) =
      (if x a = 1 then Pi.single a (1 : ZMod 2) else 0) +
        (fun k ↦ if k ∈ t then x k else 0) := by
  ext k
  simp only [Pi.add_apply, Finset.mem_insert]
  by_cases hka : k = a
  · subst hka; rcases zmod2_cases_local (x k) with hx | hx <;> simp [hat, hx]
  · by_cases hxa : x a = 1 <;> simp [hka, hxa]

/-- Sufficient generator criterion for membership in `cliffordGroup n`: a unitary matrix
normalizes the full `n`-qubit Pauli group if it conjugates every single-qubit `X_k` and `Z_k`
into `PauliOp (Fin n)`. -/
theorem mem_cliffordGroup_of_site_generators {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
    (hX : ∀ k : Fin n, ∃ Q : PauliOp (Fin n),
      (U : Matrix _ _ ℂ) * (siteX k).toMatrix * (U : Matrix _ _ ℂ)ᴴ = Q.toMatrix)
    (hZ : ∀ k : Fin n, ∃ Q : PauliOp (Fin n),
      (U : Matrix _ _ ℂ) * (siteZ k).toMatrix * (U : Matrix _ _ ℂ)ᴴ = Q.toMatrix) :
    U ∈ cliffordGroup n := by
  have hct_mul : (U.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ * U.1 = 1 := unitary_ct_mul U
  have hmul_ct : (U.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * U.1ᴴ = 1 := unitary_mul_ct U
  have hmul_closed : ∀ {P₁ P₂ : PauliOp (Fin n)},
      (∃ Q₁ : PauliOp (Fin n), (U : Matrix _ _ ℂ) * P₁.toMatrix * (U : Matrix _ _ ℂ)ᴴ =
        Q₁.toMatrix) →
      (∃ Q₂ : PauliOp (Fin n), (U : Matrix _ _ ℂ) * P₂.toMatrix * (U : Matrix _ _ ℂ)ᴴ =
        Q₂.toMatrix) →
      ∃ Q : PauliOp (Fin n), (U : Matrix _ _ ℂ) * (P₁ * P₂).toMatrix * (U : Matrix _ _ ℂ)ᴴ =
        Q.toMatrix := by
    rintro P₁ P₂ ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩
    refine ⟨Q₁ * Q₂, ?_⟩
    rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, ← hQ₁, ← hQ₂]
    calc (U : Matrix _ _ ℂ) * (P₁.toMatrix * P₂.toMatrix) * (U : Matrix _ _ ℂ)ᴴ
        = (U : Matrix _ _ ℂ) * (P₁.toMatrix * (1 * P₂.toMatrix)) * (U : Matrix _ _ ℂ)ᴴ := by
          rw [Matrix.one_mul]
      _ = (U : Matrix _ _ ℂ) * (P₁.toMatrix * (((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) *
            P₂.toMatrix)) * (U : Matrix _ _ ℂ)ᴴ := by rw [hct_mul]
      _ = ((U : Matrix _ _ ℂ) * P₁.toMatrix * (U : Matrix _ _ ℂ)ᴴ) *
            ((U : Matrix _ _ ℂ) * P₂.toMatrix * (U : Matrix _ _ ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hscalar : ∀ α : ZMod 4,
      ∃ Q : PauliOp (Fin n), (U : Matrix _ _ ℂ) * (⟨α, 0, 0⟩ : PauliOp (Fin n)).toMatrix *
        (U : Matrix _ _ ℂ)ᴴ = Q.toMatrix := by
    intro α
    refine ⟨⟨α, 0, 0⟩, ?_⟩
    have hmat : (⟨α, 0, 0⟩ : PauliOp (Fin n)).toMatrix =
        (Complex.I ^ α.val) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
      ext u v
      simp [PauliOp.toMatrix_apply, Matrix.one_apply]
    rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmul_ct]
  have hprodX : ∀ s : Finset (Fin n), ∀ x : Fin n → ZMod 2,
      ∃ Q : PauliOp (Fin n),
        (U : Matrix _ _ ℂ) * (PauliOp.pauliX (fun k ↦ if k ∈ s then x k else 0)).toMatrix *
          (U : Matrix _ _ ℂ)ᴴ = Q.toMatrix := by
    intro s x
    classical
    induction s using Finset.induction with
    | empty =>
      refine ⟨1, ?_⟩
      have h0 : (fun k : Fin n ↦ if k ∈ (∅ : Finset (Fin n)) then x k else 0) = 0 := by
        ext k; simp
      rw [h0, PauliOp.pauliX_zero, PauliOp.toMatrix_one, Matrix.mul_one, hmul_ct]
    | insert a t hat ih =>
      rw [finset_insert_mask_split hat x, ← PauliOp.pauliX_mul_pauliX]
      refine hmul_closed ?_ ih
      split_ifs
      · exact hX a
      · exact ⟨1, by rw [PauliOp.pauliX_zero, PauliOp.toMatrix_one, Matrix.mul_one, hmul_ct]⟩
  have hprodZ : ∀ s : Finset (Fin n), ∀ z : Fin n → ZMod 2,
      ∃ Q : PauliOp (Fin n),
        (U : Matrix _ _ ℂ) * (PauliOp.pauliZ (fun k ↦ if k ∈ s then z k else 0)).toMatrix *
          (U : Matrix _ _ ℂ)ᴴ = Q.toMatrix := by
    intro s z
    classical
    induction s using Finset.induction with
    | empty =>
      refine ⟨1, ?_⟩
      have h0 : (fun k : Fin n ↦ if k ∈ (∅ : Finset (Fin n)) then z k else 0) = 0 := by
        ext k; simp
      rw [h0, PauliOp.pauliZ_zero, PauliOp.toMatrix_one, Matrix.mul_one, hmul_ct]
    | insert a t hat ih =>
      rw [finset_insert_mask_split hat z, ← PauliOp.pauliZ_mul_pauliZ]
      refine hmul_closed ?_ ih
      split_ifs
      · exact hZ a
      · exact ⟨1, by rw [PauliOp.pauliZ_zero, PauliOp.toMatrix_one, Matrix.mul_one, hmul_ct]⟩
  intro P
  rw [pauliOp_eq_phase_mul_pauliX_mul_pauliZ P]
  refine hmul_closed (hscalar P.phase) (hmul_closed ?_ ?_)
  · simpa using hprodX Finset.univ P.xVec
  · simpa using hprodZ Finset.univ P.zVec

/-- The unique Pauli operator obtained by conjugating `P` by `U ∈ cliffordGroup n`. -/
noncomputable def cliffordConjPauli {n : ℕ} (U : cliffordGroup n) (P : PauliOp (Fin n)) :
    PauliOp (Fin n) :=
  (U.2 P).choose

/-- Conjugation characterization of `cliffordConjPauli`. -/
theorem cliffordConjPauli_toMatrix {n : ℕ} (U : cliffordGroup n) (P : PauliOp (Fin n)) :
    (cliffordConjPauli U P).toMatrix =
      ((U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) * P.toMatrix *
        ((U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ :=
  (U.2 P).choose_spec.symm

/-- Uniqueness of `cliffordConjPauli`: if `U * P.toMatrix * Uᴴ = Q.toMatrix`, then
`cliffordConjPauli U P = Q`. -/
theorem cliffordConjPauli_eq_of_conj {n : ℕ} (U : cliffordGroup n) {P Q : PauliOp (Fin n)}
    (h : ((U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) * P.toMatrix *
      ((U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ)ᴴ = Q.toMatrix) :
    cliffordConjPauli U P = Q :=
  PauliOp.toMatrix_injective ((cliffordConjPauli_toMatrix U P).trans h)

@[simp]
theorem cliffordConjPauli_one_left {n : ℕ} (P : PauliOp (Fin n)) :
    cliffordConjPauli (1 : cliffordGroup n) P = P :=
  cliffordConjPauli_eq_of_conj 1 (by simp)

@[simp]
theorem cliffordConjPauli_mul_left {n : ℕ} (U V : cliffordGroup n) (P : PauliOp (Fin n)) :
    cliffordConjPauli (U * V) P = cliffordConjPauli U (cliffordConjPauli V P) := by
  apply cliffordConjPauli_eq_of_conj
  rw [cliffordConjPauli_toMatrix, cliffordConjPauli_toMatrix]
  change ((U.1 : Matrix _ _ ℂ) * (V.1 : Matrix _ _ ℂ)) * P.toMatrix *
      ((U.1 : Matrix _ _ ℂ) * (V.1 : Matrix _ _ ℂ))ᴴ = _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

@[simp]
theorem cliffordConjPauli_mul_right {n : ℕ} (U : cliffordGroup n) (P Q : PauliOp (Fin n)) :
    cliffordConjPauli U (P * Q) = cliffordConjPauli U P * cliffordConjPauli U Q := by
  apply cliffordConjPauli_eq_of_conj
  rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, cliffordConjPauli_toMatrix,
    cliffordConjPauli_toMatrix]
  have hct : (U.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ * U.1.1 = 1 := unitary_ct_mul U.1
  calc (U.1 : Matrix _ _ ℂ) * (P.toMatrix * Q.toMatrix) * (U.1 : Matrix _ _ ℂ)ᴴ
      = (U.1 : Matrix _ _ ℂ) * (P.toMatrix * (1 * Q.toMatrix)) * (U.1 : Matrix _ _ ℂ)ᴴ := by
        rw [Matrix.one_mul]
    _ = (U.1 : Matrix _ _ ℂ) * (P.toMatrix * (((U.1 : Matrix _ _ ℂ)ᴴ * (U.1 : Matrix _ _ ℂ)) *
          Q.toMatrix)) * (U.1 : Matrix _ _ ℂ)ᴴ := by rw [hct]
    _ = ((U.1 : Matrix _ _ ℂ) * P.toMatrix * (U.1 : Matrix _ _ ℂ)ᴴ) *
          ((U.1 : Matrix _ _ ℂ) * Q.toMatrix * (U.1 : Matrix _ _ ℂ)ᴴ) := by
        simp only [Matrix.mul_assoc]

@[simp]
theorem cliffordConjPauli_scalar {n : ℕ} (U : cliffordGroup n) (α : ZMod 4) :
    cliffordConjPauli U ⟨α, 0, 0⟩ = ⟨α, 0, 0⟩ := by
  apply cliffordConjPauli_eq_of_conj
  have hmat : (⟨α, 0, 0⟩ : PauliOp (Fin n)).toMatrix =
      (Complex.I ^ α.val) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
    ext u v; simp [PauliOp.toMatrix_apply, Matrix.one_apply]
  have hmul : (U.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * U.1.1ᴴ = 1 :=
    unitary_mul_ct U.1
  rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmul]

@[simp]
theorem cliffordConjPauli_one_right {n : ℕ} (U : cliffordGroup n) :
    cliffordConjPauli U (1 : PauliOp (Fin n)) = 1 := by
  apply cliffordConjPauli_eq_of_conj
  have hmul : (U.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * U.1.1ᴴ = 1 :=
    unitary_mul_ct U.1
  rw [PauliOp.toMatrix_one, Matrix.mul_one, hmul]

/-- Conjugation by `U ∈ cliffordGroup n` preserves commutation of Pauli operators. -/
theorem commute_cliffordConjPauli_iff {n : ℕ} (U : cliffordGroup n) (P Q : PauliOp (Fin n)) :
    Commute (cliffordConjPauli U P) (cliffordConjPauli U Q) ↔ Commute P Q := by
  constructor
  · intro h
    have hmul : cliffordConjPauli U (P * Q) = cliffordConjPauli U (Q * P) := by
      rw [cliffordConjPauli_mul_right, cliffordConjPauli_mul_right, h.eq]
    have h1 := congrArg (cliffordConjPauli U⁻¹) hmul
    simpa [← cliffordConjPauli_mul_left, Commute, SemiconjBy] using h1
  · intro h
    change cliffordConjPauli U P * cliffordConjPauli U Q =
      cliffordConjPauli U Q * cliffordConjPauli U P
    rw [← cliffordConjPauli_mul_right, ← cliffordConjPauli_mul_right, h.eq]

/-- Underlying `2n × 2n` binary matrix of the symplectic representation of `U ∈ cliffordGroup n`,
whose columns are the symplectic vectors of `U X_k Uᴴ` and `U Z_k Uᴴ`. -/
noncomputable def symplecticMat {n : ℕ} (U : cliffordGroup n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.of fun row col ↦
    match col with
    | .inl k => pauliSympVec (cliffordConjPauli U (siteX k)) row
    | .inr k => pauliSympVec (cliffordConjPauli U (siteZ k)) row

/-- `symplecticMat U` acts linearly on `pauliSympVec P` by matrix-vector multiplication for
every Pauli operator `P`. -/
theorem symplecticMat_mulVec_pauliSympVec {n : ℕ} (U : cliffordGroup n) (P : PauliOp (Fin n)) :
    symplecticMat U *ᵥ pauliSympVec P = pauliSympVec (cliffordConjPauli U P) := by
  have hX : ∀ k : Fin n, symplecticMat U *ᵥ pauliSympVec (siteX k) =
      pauliSympVec (cliffordConjPauli U (siteX k)) := by
    intro k
    ext r
    rw [pauliSympVec_siteX, Matrix.mulVec_single_one]
    rfl
  have hZ : ∀ k : Fin n, symplecticMat U *ᵥ pauliSympVec (siteZ k) =
      pauliSympVec (cliffordConjPauli U (siteZ k)) := by
    intro k
    ext r
    rw [pauliSympVec_siteZ, Matrix.mulVec_single_one]
    rfl
  have hmul : ∀ {P₁ P₂ : PauliOp (Fin n)},
      symplecticMat U *ᵥ pauliSympVec P₁ = pauliSympVec (cliffordConjPauli U P₁) →
      symplecticMat U *ᵥ pauliSympVec P₂ = pauliSympVec (cliffordConjPauli U P₂) →
      symplecticMat U *ᵥ pauliSympVec (P₁ * P₂) = pauliSympVec (cliffordConjPauli U (P₁ * P₂)) := by
    intro P₁ P₂ h1 h2
    rw [pauliSympVec_mul, Matrix.mulVec_add, h1, h2, cliffordConjPauli_mul_right, pauliSympVec_mul]
  have hprodX : ∀ s : Finset (Fin n), ∀ x : Fin n → ZMod 2,
      symplecticMat U *ᵥ pauliSympVec (PauliOp.pauliX (fun k ↦ if k ∈ s then x k else 0)) =
        pauliSympVec (cliffordConjPauli U (PauliOp.pauliX (fun k ↦ if k ∈ s then x k else 0))) := by
    intro s x
    classical
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun k : Fin n ↦ if k ∈ (∅ : Finset (Fin n)) then x k else 0) = 0 := by
        ext k; simp
      rw [h0, PauliOp.pauliX_zero, cliffordConjPauli_one_right, pauliSympVec_one,
        Matrix.mulVec_zero]
    | insert a t hat ih =>
      rw [finset_insert_mask_split hat x, ← PauliOp.pauliX_mul_pauliX]
      refine hmul ?_ ih
      split_ifs
      · exact hX a
      · rw [PauliOp.pauliX_zero, cliffordConjPauli_one_right, pauliSympVec_one, Matrix.mulVec_zero]
  have hprodZ : ∀ s : Finset (Fin n), ∀ z : Fin n → ZMod 2,
      symplecticMat U *ᵥ pauliSympVec (PauliOp.pauliZ (fun k ↦ if k ∈ s then z k else 0)) =
        pauliSympVec (cliffordConjPauli U (PauliOp.pauliZ (fun k ↦ if k ∈ s then z k else 0))) := by
    intro s z
    classical
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun k : Fin n ↦ if k ∈ (∅ : Finset (Fin n)) then z k else 0) = 0 := by
        ext k; simp
      rw [h0, PauliOp.pauliZ_zero, cliffordConjPauli_one_right, pauliSympVec_one,
        Matrix.mulVec_zero]
    | insert a t hat ih =>
      rw [finset_insert_mask_split hat z, ← PauliOp.pauliZ_mul_pauliZ]
      refine hmul ?_ ih
      split_ifs
      · exact hZ a
      · rw [PauliOp.pauliZ_zero, cliffordConjPauli_one_right, pauliSympVec_one, Matrix.mulVec_zero]
  conv_lhs => rw [pauliOp_eq_phase_mul_pauliX_mul_pauliZ P]
  conv_rhs => rw [pauliOp_eq_phase_mul_pauliX_mul_pauliZ P]
  refine hmul ?_ (hmul (by simpa using hprodX Finset.univ P.xVec)
    (by simpa using hprodZ Finset.univ P.zVec))
  rw [cliffordConjPauli_scalar]
  have h0 : pauliSympVec (⟨P.phase, 0, 0⟩ : PauliOp (Fin n)) = 0 := by ext x; cases x <;> rfl
  rw [h0, Matrix.mulVec_zero]

/-- `symplecticMat U` belongs to `Matrix.symplecticGroup (Fin n) (ZMod 2)` (Eq. (5),
`main.tex:114`). -/
theorem symplecticMat_mem_symplecticGroup {n : ℕ} (U : cliffordGroup n) :
    symplecticMat U ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [mem_symplecticGroup_iff_transpose_mul_sympOmega_mul]
  ext a b
  have hbasis : ∀ c : Fin n ⊕ Fin n, ∃ P : PauliOp (Fin n), pauliSympVec P = Pi.single c 1 := by
    intro c
    cases c with
    | inl k => exact ⟨siteX k, pauliSympVec_siteX k⟩
    | inr k => exact ⟨siteZ k, pauliSympVec_siteZ k⟩
  obtain ⟨P, hP⟩ := hbasis a
  obtain ⟨Q, hQ⟩ := hbasis b
  have hcomm : Commute (cliffordConjPauli U P) (cliffordConjPauli U Q) ↔ Commute P Q :=
    commute_cliffordConjPauli_iff U P Q
  rw [pauli_commute_iff_sympOmega, pauli_commute_iff_sympOmega,
    ← symplecticMat_mulVec_pauliSympVec, ← symplecticMat_mulVec_pauliSympVec, hP, hQ] at hcomm
  have hlhs : (symplecticMat U *ᵥ Pi.single a 1) ⬝ᵥ
      (sympOmega n *ᵥ (symplecticMat U *ᵥ Pi.single b 1)) =
      ((symplecticMat U)ᵀ * sympOmega n * symplecticMat U) a b := by
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  have hrhs : Pi.single a (1 : ZMod 2) ⬝ᵥ (sympOmega n *ᵥ Pi.single b 1) = sympOmega n a b := by
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  rw [hlhs, hrhs] at hcomm
  rcases zmod2_cases_local (((symplecticMat U)ᵀ * sympOmega n * symplecticMat U) a b)
    with h1 | h1 <;> rcases zmod2_cases_local (sympOmega n a b) with h2 | h2
  · rw [h1, h2]
  · exfalso; rw [h1, h2] at hcomm; exact absurd (hcomm.mp rfl) (by decide)
  · exfalso; rw [h1, h2] at hcomm; exact absurd (hcomm.mpr rfl) (by decide)
  · rw [h1, h2]

/-- Canonical symplectic group homomorphism `cliffordGroup n →* Matrix.symplecticGroup (Fin n)
(ZMod 2)` (`main.tex:103`). -/
noncomputable def symplecticHom (n : ℕ) :
    cliffordGroup n →* Matrix.symplecticGroup (Fin n) (ZMod 2) where
  toFun U := ⟨symplecticMat U, symplecticMat_mem_symplecticGroup U⟩
  map_one' := by
    ext r c
    change symplecticMat (1 : cliffordGroup n) r c = (1 : Matrix _ _ (ZMod 2)) r c
    cases c with
    | inl k =>
      simp [symplecticMat, pauliSympVec_siteX, Pi.single_apply, Matrix.one_apply]
    | inr k =>
      simp [symplecticMat, pauliSympVec_siteZ, Pi.single_apply, Matrix.one_apply]
  map_mul' U V := by
    ext r c
    change symplecticMat (U * V) r c = (symplecticMat U * symplecticMat V) r c
    have hcol : ∀ P : PauliOp (Fin n),
        (symplecticMat (U * V) *ᵥ pauliSympVec P) r =
          ((symplecticMat U * symplecticMat V) *ᵥ pauliSympVec P) r := fun P ↦ by
      rw [symplecticMat_mulVec_pauliSympVec, cliffordConjPauli_mul_left,
        ← symplecticMat_mulVec_pauliSympVec, ← symplecticMat_mulVec_pauliSympVec,
        Matrix.mulVec_mulVec]
    cases c with
    | inl k =>
      have hk := hcol (siteX k)
      simpa only [pauliSympVec_siteX, Matrix.mulVec_single_one, Matrix.col_apply] using hk
    | inr k =>
      have hk := hcol (siteZ k)
      simpa only [pauliSympVec_siteZ, Matrix.mulVec_single_one, Matrix.col_apply] using hk

/-- Conjugation action of `U : cliffordGroup n` on symplectic vectors. -/
theorem symplecticHom_spec {n : ℕ} (U : cliffordGroup n) (P : PauliOp (Fin n)) :
    (symplecticHom n U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ pauliSympVec P =
      pauliSympVec (cliffordConjPauli U P) :=
  symplecticMat_mulVec_pauliSympVec U P

/-- Uniqueness criterion for computing `(symplecticHom n U : Matrix _ _ _)`: a matrix `S` equals
`symplecticHom n U` iff it matches the symplectic images of every `siteX k` and `siteZ k`. -/
theorem symplecticHom_eq_of_site_generators {n : ℕ} (U : cliffordGroup n)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))
    (hX : ∀ k : Fin n, pauliSympVec (cliffordConjPauli U (siteX k)) = S *ᵥ Pi.single (.inl k) 1)
    (hZ : ∀ k : Fin n, pauliSympVec (cliffordConjPauli U (siteZ k)) = S *ᵥ Pi.single (.inr k) 1) :
    (symplecticHom n U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) = S := by
  ext r c
  cases c with
  | inl k =>
    have hk := congrFun (hX k) r
    simpa [symplecticHom, symplecticMat, Matrix.mulVec_single_one, Matrix.col_apply] using hk
  | inr k =>
    have hk := congrFun (hZ k) r
    simpa [symplecticHom, symplecticMat, Matrix.mulVec_single_one, Matrix.col_apply] using hk

end CliffordGroupDef

section PauliLayersAndUniqueness

/-- Single-qubit `Z`-Pauli rotation layer `exp(i (π/2) ∑_k μ_k Z_k)` (`main.tex:210, 218`). -/
noncomputable def pauliLayerZMat {n : ℕ} (μ : Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (∑ k : Fin n, (Complex.I * (Real.pi / 2) * ((μ k).val : ℂ)) • (siteZ k).toMatrix)

/-- Single-qubit `X`-Pauli rotation layer `exp(i (π/2) ∑_k η_k X_k)` (`main.tex:210, 218`). -/
noncomputable def pauliLayerXMat {n : ℕ} (η : Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (∑ k : Fin n, (Complex.I * (Real.pi / 2) * ((η k).val : ℂ)) • (siteX k).toMatrix)

private lemma exp_I_pi_div_two_mul_sign (b : ZMod 2) (a : ZMod 2) :
    Complex.exp (Complex.I * (Real.pi / 2) * (a.val : ℂ) * (-1 : ℂ) ^ b.val) =
      Complex.I ^ a.val * (-1 : ℂ) ^ (a * b).val := by
  rcases zmod2_cases_local a with rfl | rfl <;> rcases zmod2_cases_local b with rfl | rfl
  · simp
  · simp
  · simp only [ZMod.val_one, Nat.cast_one, mul_one, ZMod.val_zero, pow_zero, pow_one, mul_zero]
    rw [mul_comm Complex.I (Real.pi / 2 : ℂ), Complex.exp_pi_div_two_mul_I]
  · simp only [ZMod.val_one, Nat.cast_one, mul_one, pow_one, mul_neg_one]
    have hneg : -(Complex.I * ((Real.pi : ℂ) / 2)) = -((Real.pi : ℂ) / 2 * Complex.I) := by ring
    rw [hneg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Explicit matrix formula:
`pauliLayerZMat μ = I ^ (∑ k, (μ k).val) • (PauliOp.pauliZ μ).toMatrix`. -/
theorem pauliLayerZMat_eq_smul_pauliZ {n : ℕ} (μ : Fin n → ZMod 2) :
    pauliLayerZMat μ = (Complex.I ^ (∑ k : Fin n, (μ k).val)) • (PauliOp.pauliZ μ).toMatrix := by
  have hsum_diag :
      (∑ k : Fin n, (Complex.I * (Real.pi / 2) * ((μ k).val : ℂ)) • (siteZ k).toMatrix) =
        Matrix.diagonal fun v : Fin n → ZMod 2 ↦
          ∑ k : Fin n, Complex.I * (Real.pi / 2) * ((μ k).val : ℂ) * (-1 : ℂ) ^ (v k).val := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, siteZ_toMatrix_eq_diagonal,
      Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [pauliLayerZMat, hsum_diag, exp_diagonal_complex]
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, PauliOp.toMatrix_apply,
    PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero,
    one_mul, add_zero]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Complex.exp_sum]
    simp_rw [exp_I_pi_div_two_mul_sign]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  · simp [huv]

private lemma exp_I_pi_div_two_smul_involution {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℂ} (hQ : Q * Q = 1) (a : ZMod 2) :
    NormedSpace.exp ((Complex.I * (Real.pi / 2) * (a.val : ℂ)) • Q) =
      if a = 0 then 1 else Complex.I • Q := by
  rcases zmod2_cases_local a with rfl | rfl
  · simp [NormedSpace.exp_zero]
  · simp only [ZMod.val_one, Nat.cast_one, mul_one, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    let P₁ : Matrix α α ℂ := (2 : ℂ)⁻¹ • (1 + Q)
    let P₂ : Matrix α α ℂ := (2 : ℂ)⁻¹ • (1 - Q)
    have hP11 : P₁ * P₁ = P₁ := by
      simp only [P₁, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
        Matrix.mul_one, hQ]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    have hP22 : P₂ * P₂ = P₂ := by
      simp only [P₂, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul,
        Matrix.mul_one, hQ]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have hP12 : P₁ * P₂ = 0 := by
      simp only [P₁, P₂, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
        Matrix.one_mul, Matrix.mul_one, hQ]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
    have hP21 : P₂ * P₁ = 0 := by
      simp only [P₁, P₂, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add,
        Matrix.one_mul, Matrix.mul_one, hQ]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
    have hPsum : P₁ + P₂ = 1 := by
      ext i j; simp only [P₁, P₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    have hPdiff : P₁ - P₂ = Q := by
      ext i j; simp only [P₁, P₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    let φ : (Fin 2 → ℂ) →+* Matrix α α ℂ :=
      { toFun := fun c ↦ c 0 • P₁ + c 1 • P₂
        map_one' := by simpa only [Pi.one_apply, one_smul] using hPsum
        map_mul' := fun c d ↦ by
          simp only [Pi.mul_apply, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            hP11, hP22, hP12, hP21, smul_zero, add_zero, zero_add]
          rw [mul_comm (d 0) (c 0), mul_comm (d 1) (c 1)]
        map_zero' := by simp
        map_add' := fun c d ↦ by simp only [Pi.add_apply, add_smul]; abel }
    have hφ_cont : Continuous φ := by
      change Continuous fun c : Fin 2 → ℂ ↦ c 0 • P₁ + c 1 • P₂
      exact ((continuous_apply 0).smul continuous_const).add
        ((continuous_apply 1).smul continuous_const)
    let z : ℂ := Complex.I * ((Real.pi : ℂ) / 2)
    have hz_eq : φ ![z, -z] = z • Q := by
      change z • P₁ + (-z) • P₂ = z • Q
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hPdiff]
    have hφ_rat_smul : ∀ (q : ℚ) (c : Fin 2 → ℂ), φ (q • c) = q • φ c := fun q c ↦ by
      simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Pi.smul_apply, smul_add,
        smul_assoc]
    have hmap : φ (NormedSpace.exp (![z, -z] : Fin 2 → ℂ)) =
        NormedSpace.exp (φ ![z, -z]) := by
      have hhs : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (![z, -z] : Fin 2 → ℂ) ^ k)
          (NormedSpace.exp (![z, -z] : Fin 2 → ℂ)) := by
        rw [NormedSpace.exp_eq_tsum_rat]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℚ) (![z, -z] : Fin 2 → ℂ)).hasSum
      have hhs' := hhs.map φ.toAddMonoidHom hφ_cont
      have hterm : (fun k : ℕ ↦ φ (((k.factorial : ℚ)⁻¹) • (![z, -z] : Fin 2 → ℂ) ^ k)) =
          (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (φ ![z, -z]) ^ k) := by
        ext k; rw [hφ_rat_smul, map_pow]
      have hhs'' : HasSum (fun k : ℕ ↦ φ (((k.factorial : ℚ)⁻¹) • (![z, -z] : Fin 2 → ℂ) ^ k))
          (φ (NormedSpace.exp (![z, -z] : Fin 2 → ℂ))) := hhs'
      rw [hterm] at hhs''
      conv_rhs => rw [NormedSpace.exp_eq_tsum_rat]
      exact hhs''.tsum_eq.symm
    rw [← hz_eq, ← hmap, Pi.exp_def]
    change (NormedSpace.exp z) • P₁ + (NormedSpace.exp (-z)) • P₂ = Complex.I • Q
    rw [← congrFun Complex.exp_eq_exp_ℂ z, ← congrFun Complex.exp_eq_exp_ℂ (-z)]
    have hexp_pos : Complex.exp z = Complex.I := by
      dsimp only [z]
      rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
    have hexp_neg : Complex.exp (-z) = -Complex.I := by
      rw [Complex.exp_neg, hexp_pos, Complex.inv_I]
    rw [hexp_pos, hexp_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub, hPdiff]

/-- Explicit matrix formula:
`pauliLayerXMat η = I ^ (∑ k, (η k).val) • (PauliOp.pauliX η).toMatrix`. -/
theorem pauliLayerXMat_eq_smul_pauliX {n : ℕ} (η : Fin n → ZMod 2) :
    pauliLayerXMat η = (Complex.I ^ (∑ k : Fin n, (η k).val)) • (PauliOp.pauliX η).toMatrix := by
  have hcomm : ∀ j k : Fin n,
      Commute ((Complex.I * (Real.pi / 2) * ((η j).val : ℂ)) • (siteX j).toMatrix)
        ((Complex.I * (Real.pi / 2) * ((η k).val : ℂ)) • (siteX k).toMatrix) := by
    intro j k
    have hXcomm : Commute (siteX j).toMatrix (siteX k).toMatrix := by
      change (siteX j).toMatrix * (siteX k).toMatrix = (siteX k).toMatrix * (siteX j).toMatrix
      rw [← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul, siteX, siteX, PauliOp.pauliX_mul_pauliX,
        PauliOp.pauliX_mul_pauliX, add_comm]
    exact (hXcomm.smul_left _).smul_right _
  have hprod : ∀ s : Finset (Fin n),
      NormedSpace.exp
          (∑ k ∈ s, (Complex.I * (Real.pi / 2) * ((η k).val : ℂ)) • (siteX k).toMatrix) =
        (Complex.I ^ (∑ k ∈ s, (η k).val)) •
          (PauliOp.pauliX (fun j ↦ if j ∈ s then η j else 0)).toMatrix := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun j : Fin n ↦ if j ∈ (∅ : Finset (Fin n)) then η j else 0) = 0 := by
        ext j; simp
      rw [Finset.sum_empty, NormedSpace.exp_zero, Finset.sum_empty, pow_zero, one_smul, h0,
        PauliOp.pauliX_zero, PauliOp.toMatrix_one]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Matrix.exp_add_of_commute _ _
          (Commute.sum_right t _ _ fun k _ ↦ hcomm a k), ih, Finset.sum_insert hat, pow_add]
      have hXa_sq : (siteX a).toMatrix * (siteX a).toMatrix = 1 := by
        rw [← PauliOp.toMatrix_mul, siteX, PauliOp.pauliX_mul_pauliX]
        have hzero : (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) + Pi.single a 1 = 0 := by
          ext k; simp only [Pi.add_apply, Pi.zero_apply]; exact zmod2_add_self_local _
        rw [hzero, PauliOp.pauliX_zero, PauliOp.toMatrix_one]
      rw [exp_I_pi_div_two_smul_involution hXa_sq (η a)]
      have hsplit : (fun j : Fin n ↦ if j ∈ insert a t then η j else 0) =
          (if η a = 0 then 0 else Pi.single a (1 : ZMod 2)) +
            (fun j ↦ if j ∈ t then η j else 0) := by
        ext j
        simp only [Pi.add_apply, Finset.mem_insert]
        by_cases hja : j = a
        · subst hja; rcases zmod2_cases_local (η j) with h | h <;> simp [hat, h]
        · rcases zmod2_cases_local (η a) with h | h <;> simp [hja, h]
      rw [hsplit, ← PauliOp.pauliX_mul_pauliX, PauliOp.toMatrix_mul]
      rcases zmod2_cases_local (η a) with h0 | h1
      · simp [h0]
      · simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, ZMod.val_one, pow_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, siteX]
        rw [mul_comm Complex.I]
  rw [pauliLayerXMat]
  simpa using hprod Finset.univ

private lemma comm_pauli_scalar {n : ℕ} {V : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hV_unit : V ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
    (hX : ∀ k : Fin n, V * (siteX k).toMatrix = (siteX k).toMatrix * V)
    (hZ : ∀ k : Fin n, V * (siteZ k).toMatrix = (siteZ k).toMatrix * V) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ V = ω • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
  -- Step 1: Commuting with all `Z_k` forces `V` to be diagonal.
  have hdiag : ∀ u v : Fin n → ZMod 2, u ≠ v → V u v = 0 := by
    intro u v huv
    obtain ⟨k, hkv⟩ : ∃ k : Fin n, u k ≠ v k := Function.ne_iff.mp huv
    have hk := congrFun₂ (hZ k) u v
    simp only [siteZ_toMatrix_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hk
    have hsign : (-1 : ℂ) ^ (u k).val = -((-1 : ℂ) ^ (v k).val) := by
      rcases zmod2_cases_local (u k) with hu | hu <;> rcases zmod2_cases_local (v k) with hv | hv
      · exact (hkv (hu.trans hv.symm)).elim
      · simp [hu, hv, ZMod.val_one]
      · simp [hu, hv, ZMod.val_one]
      · exact (hkv (hu.trans hv.symm)).elim
    rw [hsign] at hk
    have h2 : (2 : ℂ) * V u v * (-1 : ℂ) ^ (v k).val = 0 := by linear_combination hk
    have hpow_ne : (-1 : ℂ) ^ (v k).val ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2V : (2 : ℂ) * V u v = 0 := (mul_eq_zero.mp h2).resolve_right hpow_ne
    exact (mul_eq_zero.mp h2V).resolve_left (by norm_num)
  -- Step 2: Commuting with all `X_k` forces `V` to commute with every `pauliX x`.
  have hcommX : ∀ s : Finset (Fin n), ∀ x : Fin n → ZMod 2,
      V * (PauliOp.pauliX (fun k ↦ if k ∈ s then x k else 0)).toMatrix =
        (PauliOp.pauliX (fun k ↦ if k ∈ s then x k else 0)).toMatrix * V := by
    intro s x
    classical
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun k : Fin n ↦ if k ∈ (∅ : Finset (Fin n)) then x k else 0) = 0 := by
        ext k; simp
      rw [h0, PauliOp.pauliX_zero, PauliOp.toMatrix_one, Matrix.mul_one, Matrix.one_mul]
    | insert a t hat ih =>
      rw [finset_insert_mask_split hat x, ← PauliOp.pauliX_mul_pauliX, PauliOp.toMatrix_mul,
        ← Matrix.mul_assoc]
      have ha : V * (PauliOp.pauliX (if x a = 1 then Pi.single a 1 else 0)).toMatrix =
          (PauliOp.pauliX (if x a = 1 then Pi.single a 1 else 0)).toMatrix * V := by
        split_ifs
        · exact hX a
        · simp
      rw [ha, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
  have hconst : ∀ u : Fin n → ZMod 2, V u u = V 0 0 := by
    intro u
    have hXu : V * (PauliOp.pauliX u).toMatrix = (PauliOp.pauliX u).toMatrix * V := by
      simpa using hcommX Finset.univ u
    have h0 := congrFun₂ hXu u 0
    rw [Matrix.mul_apply, Matrix.mul_apply] at h0
    rw [Finset.sum_eq_single u, Finset.sum_eq_single 0] at h0
    · simp only [PauliOp.toMatrix_apply, PauliOp.phase_pauliX, PauliOp.xVec_pauliX,
        PauliOp.zVec_pauliX, ZMod.val_zero, pow_zero, one_mul, zero_add, ↓reduceIte] at h0
      have huu : u + u = 0 := by ext k; exact zmod2_add_self_local (u k)
      have h0u : (0 : Fin n → ZMod 2) = u + u := huu.symm
      simpa [PauliOp.toMatrix_apply, h0u] using h0
    · intro w _ hw0
      have hne : u ≠ w + u := by
        intro h; apply hw0; exact add_right_cancel (b := u) (by simpa [zero_add] using h.symm)
      simp [PauliOp.toMatrix_apply, hne]
    · intro h; exact (h (Finset.mem_univ 0)).elim
    · intro w _ hwu
      simp [PauliOp.toMatrix_apply, hwu]
    · intro h; exact (h (Finset.mem_univ u)).elim
  have hV_eq : V = V 0 0 • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [hconst u]
    · simp [hdiag u v huv, huv]
  have hnorm : ‖V 0 0‖ = 1 := by
    have hu := congrFun₂ (Matrix.mem_unitaryGroup_iff'.mp hV_unit) 0 0
    rw [Matrix.star_eq_conjTranspose, hV_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def, Complex.conj_mul'] at hu
    have hnsq : (‖V 0 0‖ : ℝ) ^ 2 = 1 := by
      have := congrArg Complex.re hu
      simpa [← Complex.ofReal_pow] using this
    nlinarith [norm_nonneg (V 0 0)]
  exact ⟨V 0 0, hnorm, hV_eq⟩

/-- **Unique characterization of Clifford operators by their symplectic matrix (`main.tex:103,
206-221`)**: if two Clifford unitaries `U, V : cliffordGroup n` induce the same symplectic matrix
`symplecticHom n U = symplecticHom n V`, then they coincide up to a layer of single-qubit Pauli
rotations `pauliLayerZMat μ * pauliLayerXMat η` and a unit-modulus global phase `ω`. -/
theorem eq_mul_pauliLayer_of_symplecticHom_eq {n : ℕ} {U V : cliffordGroup n}
    (hS : symplecticHom n U = symplecticHom n V) :
    ∃ (ω : ℂ) (μ η : Fin n → ZMod 2), ‖ω‖ = 1 ∧
      ((U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) =
        ω • (((V : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) *
          pauliLayerZMat μ * pauliLayerXMat η) := by
  let W : cliffordGroup n := V⁻¹ * U
  have hW_symp : symplecticHom n W = 1 := by
    simp [W, map_mul, map_inv, hS]
  have hW_conj_X : ∀ k : Fin n,
      ∃ μk : ZMod 2, cliffordConjPauli W (siteX k) = ⟨2 * (μk.val : ZMod 4), Pi.single k 1, 0⟩ := by
    intro k
    have hvec : pauliSympVec (cliffordConjPauli W (siteX k)) = pauliSympVec (siteX k) := by
      rw [← symplecticHom_spec W (siteX k), hW_symp]
      exact Matrix.one_mulVec _
    have hx : (cliffordConjPauli W (siteX k)).xVec = Pi.single k 1 := by
      ext j; simpa [siteX] using congrFun hvec (.inl j)
    have hz : (cliffordConjPauli W (siteX k)).zVec = 0 := by
      ext j; simpa [siteX] using congrFun hvec (.inr j)
    have hsq : cliffordConjPauli W (siteX k) * cliffordConjPauli W (siteX k) = 1 := by
      rw [← cliffordConjPauli_mul_right]
      have h1 : siteX k * siteX k = 1 := by
        rw [siteX, PauliOp.pauliX_mul_pauliX]
        have hzero : (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) + Pi.single k 1 = 0 := by
          ext j; simp only [Pi.add_apply, Pi.zero_apply]; exact zmod2_add_self_local _
        rw [hzero, PauliOp.pauliX_zero]
      rw [h1, cliffordConjPauli_one_right]
    have hph2 : (cliffordConjPauli W (siteX k)).phase +
        (cliffordConjPauli W (siteX k)).phase = 0 := by
      have := congrArg PauliOp.phase hsq
      simp only [PauliOp.phase_mul, hz, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, PauliOp.phase_one] at this
      exact this
    have hph_cases : (cliffordConjPauli W (siteX k)).phase = 0 ∨
        (cliffordConjPauli W (siteX k)).phase = 2 :=
      (by decide : ∀ α : ZMod 4, α + α = 0 → α = 0 ∨ α = 2) _ hph2
    rcases hph_cases with h0 | h2
    · exact ⟨0, PauliOp.ext h0 hx hz⟩
    · exact ⟨1, PauliOp.ext h2 hx hz⟩
  have hW_conj_Z : ∀ k : Fin n,
      ∃ ηk : ZMod 2, cliffordConjPauli W (siteZ k) = ⟨2 * (ηk.val : ZMod 4), 0, Pi.single k 1⟩ := by
    intro k
    have hvec : pauliSympVec (cliffordConjPauli W (siteZ k)) = pauliSympVec (siteZ k) := by
      rw [← symplecticHom_spec W (siteZ k), hW_symp]
      exact Matrix.one_mulVec _
    have hx : (cliffordConjPauli W (siteZ k)).xVec = 0 := by
      ext j; simpa [siteZ] using congrFun hvec (.inl j)
    have hz : (cliffordConjPauli W (siteZ k)).zVec = Pi.single k 1 := by
      ext j; simpa [siteZ] using congrFun hvec (.inr j)
    have hsq : cliffordConjPauli W (siteZ k) * cliffordConjPauli W (siteZ k) = 1 := by
      rw [← cliffordConjPauli_mul_right]
      have h1 : siteZ k * siteZ k = 1 := by
        rw [siteZ, PauliOp.pauliZ_mul_pauliZ]
        have hzero : (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) + Pi.single k 1 = 0 := by
          ext j; simp only [Pi.add_apply, Pi.zero_apply]; exact zmod2_add_self_local _
        rw [hzero, PauliOp.pauliZ_zero]
      rw [h1, cliffordConjPauli_one_right]
    have hph2 : (cliffordConjPauli W (siteZ k)).phase +
        (cliffordConjPauli W (siteZ k)).phase = 0 := by
      have := congrArg PauliOp.phase hsq
      simp only [PauliOp.phase_mul, hx, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at this
      exact this
    have hph_cases : (cliffordConjPauli W (siteZ k)).phase = 0 ∨
        (cliffordConjPauli W (siteZ k)).phase = 2 :=
      (by decide : ∀ α : ZMod 4, α + α = 0 → α = 0 ∨ α = 2) _ hph2
    rcases hph_cases with h0 | h2
    · exact ⟨0, PauliOp.ext h0 hx hz⟩
    · exact ⟨1, PauliOp.ext h2 hx hz⟩
  let μ : Fin n → ZMod 2 := fun k ↦ (hW_conj_X k).choose
  let η : Fin n → ZMod 2 := fun k ↦ (hW_conj_Z k).choose
  let Q : PauliOp (Fin n) := PauliOp.pauliZ μ * PauliOp.pauliX η
  have hQ_unit : Q.toMatrix ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact PauliOp.toMatrix_conjTranspose_mul_self Q
  let Rmat : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := Q.toMatrixᴴ * (W.1 : Matrix _ _ ℂ)
  have hR_unit : Rmat ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    rw [show Rmat = Q.toMatrixᴴ * (W.1 : Matrix _ _ ℂ) from rfl, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hctW : (W.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ * W.1.1 = 1 :=
      unitary_ct_mul W.1
    calc W.1.1ᴴ * Q.toMatrix * (Q.toMatrixᴴ * W.1.1)
        = W.1.1ᴴ * ((Q.toMatrix * Q.toMatrixᴴ) * W.1.1) := by
          simp only [Matrix.mul_assoc]
      _ = W.1.1ᴴ * W.1.1 := by
          rw [PauliOp.toMatrix_mul_conjTranspose, Matrix.one_mul]
      _ = 1 := hctW
  have hQ_conj_X : ∀ k : Fin n,
      Q * siteX k * Q⁻¹ = ⟨2 * ((μ k).val : ZMod 4), Pi.single k 1, 0⟩ := by
    intro k
    have hZX : PauliOp.pauliZ μ * siteX k =
        ⟨2 * ((μ k).val : ZMod 4), Pi.single k 1, μ⟩ := by
      ext j
      · simp only [PauliOp.phase_mul, PauliOp.phase_pauliZ, PauliOp.zVec_pauliZ, siteX,
          PauliOp.phase_pauliX, PauliOp.xVec_pauliX, zero_add]
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · simp [siteX]
      · simp [siteX]
    have h1 : Q * siteX k = (PauliOp.pauliZ μ * siteX k) * PauliOp.pauliX η := by
      have hcomm : PauliOp.pauliX η * siteX k = siteX k * PauliOp.pauliX η := by
        rw [siteX, PauliOp.pauliX_mul_pauliX, PauliOp.pauliX_mul_pauliX, add_comm]
      rw [show Q = PauliOp.pauliZ μ * PauliOp.pauliX η from rfl, mul_assoc, hcomm, ← mul_assoc]
    have h2 : Q * siteX k = ⟨2 * ((μ k).val : ZMod 4), 0, 0⟩ * (siteX k * Q) := by
      rw [h1, hZX, show Q = PauliOp.pauliZ μ * PauliOp.pauliX η from rfl]
      ext j
      · simp [siteX]
      · simp only [PauliOp.xVec_mul, PauliOp.xVec_pauliX, PauliOp.xVec_pauliZ, siteX, zero_add,
          Pi.add_apply, Pi.zero_apply]
      · simp [siteX]
    rw [h2, mul_assoc, mul_inv_cancel_right]
    ext j <;> simp [siteX]
  have hQ_conj_Z : ∀ k : Fin n,
      Q * siteZ k * Q⁻¹ = ⟨2 * ((η k).val : ZMod 4), 0, Pi.single k 1⟩ := by
    intro k
    have hXZ : PauliOp.pauliX η * siteZ k =
        ⟨2 * ((η k).val : ZMod 4), 0, 0⟩ * (siteZ k * PauliOp.pauliX η) := by
      ext j
      · simp only [PauliOp.phase_mul, PauliOp.phase_pauliX, PauliOp.zVec_pauliX, siteZ,
          PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, PauliOp.xVec_pauliX,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
          add_zero, zero_add]
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, one_mul]
          exact (by decide : ∀ a : ZMod 2, (0 : ZMod 4) = 2 * (a.val : ZMod 4) +
            2 * (a.val : ZMod 4)) (η k)
        · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · simp [siteZ]
      · simp [siteZ]
    have h2 : Q * siteZ k = ⟨2 * ((η k).val : ZMod 4), 0, 0⟩ * (siteZ k * Q) := by
      rw [show Q = PauliOp.pauliZ μ * PauliOp.pauliX η from rfl, mul_assoc, hXZ]
      ext j
      · simp only [PauliOp.phase_mul, PauliOp.phase_pauliZ, PauliOp.zVec_pauliZ, PauliOp.xVec_mul,
          PauliOp.xVec_pauliX, PauliOp.xVec_pauliZ, siteZ, Pi.zero_apply, Pi.add_apply, zero_add,
          add_zero, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero]
        ring
      · simp [siteZ]
      · simp only [PauliOp.zVec_mul, PauliOp.zVec_pauliZ, PauliOp.zVec_pauliX, siteZ, Pi.add_apply,
          Pi.zero_apply, zero_add, add_zero]
        rw [add_comm]
    rw [h2, mul_assoc, mul_inv_cancel_right]
    ext j <;> simp [siteZ]
  have hQ_ct : Q.toMatrixᴴ = (Q⁻¹).toMatrix := by
    calc Q.toMatrixᴴ = Q.toMatrixᴴ * (Q * Q⁻¹).toMatrix := by simp
      _ = (Q.toMatrixᴴ * Q.toMatrix) * (Q⁻¹).toMatrix := by
          rw [PauliOp.toMatrix_mul Q Q⁻¹, Matrix.mul_assoc]
      _ = (Q⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
  have hR_comm : ∀ P : PauliOp (Fin n),
      (W.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * P.toMatrix * W.1.1ᴴ =
        (Q * P * Q⁻¹).toMatrix →
      Rmat * P.toMatrix = P.toMatrix * Rmat := by
    intro P hP
    have hctW : (W.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ * W.1.1 = 1 :=
      unitary_ct_mul W.1
    have hctQ : Q.toMatrixᴴ * Q.toMatrix = 1 := PauliOp.toMatrix_conjTranspose_mul_self Q
    calc Rmat * P.toMatrix
        = Q.toMatrixᴴ * (W.1.1 * P.toMatrix * 1) := by
          simp only [Rmat, Matrix.mul_one, Matrix.mul_assoc]
      _ = Q.toMatrixᴴ * (W.1.1 * P.toMatrix * (W.1.1ᴴ * W.1.1)) := by rw [hctW]
      _ = Q.toMatrixᴴ * ((W.1.1 * P.toMatrix * W.1.1ᴴ) * W.1.1) := by simp only [Matrix.mul_assoc]
      _ = Q.toMatrixᴴ * ((Q * P * Q⁻¹).toMatrix * W.1.1) := by rw [hP]
      _ = (Q.toMatrixᴴ * Q.toMatrix) * P.toMatrix * (Q.toMatrixᴴ * W.1.1) := by
          rw [PauliOp.toMatrix_mul (Q * P) Q⁻¹, PauliOp.toMatrix_mul Q P, ← hQ_ct]
          simp only [Matrix.mul_assoc]
      _ = P.toMatrix * Rmat := by rw [hctQ, Matrix.one_mul]
  have hR_comm_X : ∀ k : Fin n, Rmat * (siteX k).toMatrix = (siteX k).toMatrix * Rmat := fun k ↦
    hR_comm (siteX k) (by rw [← cliffordConjPauli_toMatrix, (hW_conj_X k).choose_spec, hQ_conj_X k])
  have hR_comm_Z : ∀ k : Fin n, Rmat * (siteZ k).toMatrix = (siteZ k).toMatrix * Rmat := fun k ↦
    hR_comm (siteZ k) (by rw [← cliffordConjPauli_toMatrix, (hW_conj_Z k).choose_spec, hQ_conj_Z k])
  obtain ⟨ω₀, hω₀_norm, hR_eq⟩ := comm_pauli_scalar hR_unit hR_comm_X hR_comm_Z
  have hW_eq : (W.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) = ω₀ • Q.toMatrix := by
    calc W.1.1
        = (Q.toMatrix * Q.toMatrixᴴ) * W.1.1 := by
          rw [PauliOp.toMatrix_mul_conjTranspose, Matrix.one_mul]
      _ = Q.toMatrix * Rmat := Matrix.mul_assoc _ _ _
      _ = Q.toMatrix * (ω₀ • 1) := by rw [hR_eq]
      _ = ω₀ • Q.toMatrix := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hU_eq_VQ : (U.1.1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
      ω₀ • (V.1.1 * Q.toMatrix) := by
    have hVW : V.1.1 * W.1.1 = U.1.1 := by
      have : V * W = U := mul_inv_cancel_left V U
      exact congrArg (fun x : cliffordGroup n ↦ x.1.1) this
    rw [← hVW, hW_eq, Matrix.mul_smul]
  set pZ : ℂ := Complex.I ^ (∑ k : Fin n, (μ k).val)
  set pX : ℂ := Complex.I ^ (∑ k : Fin n, (η k).val)
  have hpZ_norm : ‖pZ‖ = 1 := by simp [pZ]
  have hpX_norm : ‖pX‖ = 1 := by simp [pX]
  let ω : ℂ := ω₀ * (pZ * pX)⁻¹
  have hω_norm : ‖ω‖ = 1 := by
    simp [ω, norm_inv, hω₀_norm, hpZ_norm, hpX_norm]
  have hpZ_ne : pZ ≠ 0 := by intro h; rw [h, norm_zero] at hpZ_norm; norm_num at hpZ_norm
  have hpX_ne : pX ≠ 0 := by intro h; rw [h, norm_zero] at hpX_norm; norm_num at hpX_norm
  refine ⟨ω, μ, η, hω_norm, ?_⟩
  rw [pauliLayerZMat_eq_smul_pauliZ, pauliLayerXMat_eq_smul_pauliX, hU_eq_VQ]
  rw [show Q.toMatrix = (PauliOp.pauliZ μ).toMatrix * (PauliOp.pauliX η).toMatrix from
    PauliOp.toMatrix_mul _ _]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  congr 1
  dsimp only [ω, pZ, pX]
  field_simp [hpZ_ne, hpX_ne]

end PauliLayersAndUniqueness

end Papers.arxiv_2510_13761
