module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v1),
   https://arxiv.org/abs/2503.05249v1, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Data.ZMod.Basic

/-!
# Multi-Qubit Pauli Algebra and Ket Action

Pauli symplectic algebra and Hilbert-space action on the canonical $N$-qubit Pauli group
`QuantumInformation.pauliQubitGroup` and `QuantumInformation.QubitSpace`:
1. Symplectic inner product `symplecticInner`, exact commutation/anticommutation criteria
   for `QuantumInformation.pauliNUnitary` and `QuantumInformation.pauliNMat`, involutive
   phase characterization, `-I` (`pauliNegOne`), and Pauli weights `pauliWeight` /
   `pauliElementWeight`.
2. Action of `Matrix.toEuclideanLin (pauliNMat k x z)` on computational basis kets
   `QuantumInformation.ket` and unitarity `inner_toEuclideanLin_pauliNMat`.

## Source correspondence

- `arxiv.tex`, Section II (`Preliminary`, lines 216-238)
  (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation
open scoped InnerProductSpace Matrix

private lemma toEuclideanLin_mul {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B :=
  Matrix.toLpLin_mul_same 2 A B

/-! ### 1. Pauli Symplectic Inner Product, Commutation, and Weights -/

section PauliSymplectic

/-- Symplectic inner product `∑ i, (x₁ i && z₂ i) + (z₁ i && x₂ i)` in `ZMod 2` between
two binary `(X, Z)`-exponent pairs on `n` qubits. -/
@[nolint defsWithUnderscore]
def symplecticInner {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) : ZMod 2 :=
  ∑ i : Fin n, ((if x₁ i && z₂ i then 1 else 0) + (if z₁ i && x₂ i then 1 else 0))

/-- Definitional expansion of `symplecticInner`. -/
theorem symplecticInner_def {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    symplecticInner x₁ z₁ x₂ z₂ =
      ∑ i : Fin n, ((if x₁ i && z₂ i then 1 else 0) + (if z₁ i && x₂ i then 1 else 0)) := by
  rfl

@[simp]
theorem symplecticInner_zero_left {n : ℕ} (x₂ z₂ : Fin n → Bool) :
    symplecticInner (fun _ ↦ false) (fun _ ↦ false) x₂ z₂ = 0 := by
  simp [symplecticInner_def]

@[simp]
theorem symplecticInner_zero_right {n : ℕ} (x₁ z₁ : Fin n → Bool) :
    symplecticInner x₁ z₁ (fun _ ↦ false) (fun _ ↦ false) = 0 := by
  simp [symplecticInner_def]

@[simp]
theorem symplecticInner_self {n : ℕ} (x z : Fin n → Bool) :
    symplecticInner x z x z = 0 := by
  simp only [symplecticInner_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  generalize x i = a; generalize z i = b; revert a b; decide

/-- Symmetry of `symplecticInner` over `ZMod 2`. -/
theorem symplecticInner_comm {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    symplecticInner x₁ z₁ x₂ z₂ = symplecticInner x₂ z₂ x₁ z₁ := by
  simp only [symplecticInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize x₁ i = a; generalize z₁ i = b; generalize x₂ i = c; generalize z₂ i = d
  revert a b c d; decide

/-- Left bilinearity of `symplecticInner` under coordinatewise `xor`. -/
theorem symplecticInner_xor_left {n : ℕ} (x₁ x₁' z₁ z₁' x₂ z₂ : Fin n → Bool) :
    symplecticInner (fun i ↦ xor (x₁ i) (x₁' i)) (fun i ↦ xor (z₁ i) (z₁' i)) x₂ z₂ =
      symplecticInner x₁ z₁ x₂ z₂ + symplecticInner x₁' z₁' x₂ z₂ := by
  simp only [symplecticInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize x₁ i = a; generalize x₁' i = a'; generalize z₁ i = b; generalize z₁' i = b'
  generalize x₂ i = c; generalize z₂ i = d
  revert a a' b b' c d; decide

/-- Right bilinearity of `symplecticInner` under coordinatewise `xor`. -/
theorem symplecticInner_xor_right {n : ℕ} (x₁ z₁ x₂ x₂' z₂ z₂' : Fin n → Bool) :
    symplecticInner x₁ z₁ (fun i ↦ xor (x₂ i) (x₂' i)) (fun i ↦ xor (z₂ i) (z₂' i)) =
      symplecticInner x₁ z₁ x₂ z₂ + symplecticInner x₁ z₁ x₂' z₂' := by
  rw [symplecticInner_comm, symplecticInner_xor_left,
    symplecticInner_comm x₂ z₂, symplecticInner_comm x₂' z₂']

private lemma pauliMulPhase_sub_swap (x₁ z₁ x₂ z₂ : Bool) :
    pauliMulPhase x₁ z₁ x₂ z₂ - pauliMulPhase x₂ z₂ x₁ z₁ =
      if (x₁ && z₂) != (z₁ && x₂) then 2 else 0 := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

private lemma sum_pauliMulPhase_sub_swap {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) -
        (∑ i : Fin n, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) =
      if symplecticInner x₁ z₁ x₂ z₂ = 0 then (0 : ZMod 4) else 2 := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [pauliMulPhase_sub_swap]
  have hparity : ∀ s : Finset (Fin n),
      (∑ i ∈ s, (if (x₁ i && z₂ i) != (z₁ i && x₂ i) then (2 : ZMod 4) else 0)) =
        if (∑ i ∈ s, ((if x₁ i && z₂ i then (1 : ZMod 2) else 0) +
          (if z₁ i && x₂ i then 1 else 0))) = 0 then (0 : ZMod 4) else 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
      generalize x₁ i = a; generalize z₂ i = b; generalize z₁ i = c; generalize x₂ i = d
      generalize (∑ j ∈ s, ((if x₁ j && z₂ j then (1 : ZMod 2) else 0) +
        (if z₁ j && x₂ j then 1 else 0))) = t
      revert a b c d t; decide
  simpa [symplecticInner_def] using hparity Finset.univ

/-- **Exact symplectic commutation law** for `pauliNUnitary`:
`U₁ * U₂ = (-1)^{symplecticInner} • (U₂ * U₁)` expressed via `pauliNUnitary 2 0 0 = -I`. -/
theorem pauliNUnitary_mul_comm_symplectic {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ =
      (if symplecticInner x₁ z₁ x₂ z₂ = 0 then 1 else
          pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false)) *
        (pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁) := by
  rw [pauliNUnitary_mul, pauliNUnitary_mul]
  have hdiff := sum_pauliMulPhase_sub_swap x₁ z₁ x₂ z₂
  have hsum : k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i) =
      (if symplecticInner x₁ z₁ x₂ z₂ = 0 then (0 : ZMod 4) else 2) +
        (k₂ + k₁ + ∑ i : Fin n, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) := by
    rw [← hdiff]
    ring
  by_cases h0 : symplecticInner x₁ z₁ x₂ z₂ = 0
  · simp only [h0, ↓reduceIte, one_mul, zero_add] at hsum ⊢
    have hx : (fun i ↦ xor (x₁ i) (x₂ i)) = fun i ↦ xor (x₂ i) (x₁ i) :=
      funext fun i ↦ Bool.xor_comm (x₁ i) (x₂ i)
    have hz : (fun i ↦ xor (z₁ i) (z₂ i)) = fun i ↦ xor (z₂ i) (z₁ i) :=
      funext fun i ↦ Bool.xor_comm (z₁ i) (z₂ i)
    rw [hsum, hx, hz]
  · simp only [h0, ↓reduceIte] at hsum ⊢
    rw [pauliNUnitary_mul]
    have hx : (fun i ↦ xor (x₁ i) (x₂ i)) = fun i ↦ xor false (xor (x₂ i) (x₁ i)) :=
      funext fun i ↦ by simp [Bool.xor_comm]
    have hz : (fun i ↦ xor (z₁ i) (z₂ i)) = fun i ↦ xor false (xor (z₂ i) (z₁ i)) :=
      funext fun i ↦ by simp [Bool.xor_comm]
    have hk : k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i) =
        2 + (k₂ + k₁ + ∑ i : Fin n, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) +
          ∑ i : Fin n, pauliMulPhase false false (xor (x₂ i) (x₁ i)) (xor (z₂ i) (z₁ i)) := by
      simpa [pauliMulPhase_false_false_left] using hsum
    rw [hk, hx, hz]

/-- Matrix-level commutation / anticommutation sign for `pauliNMat`. -/
theorem pauliNMat_mul_comm_symplectic {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      (if symplecticInner x₁ z₁ x₂ z₂ = 0 then (1 : ℂ) else -1) •
        (pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) := by
  have h := congrArg (fun u : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦
    (u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (pauliNUnitary_mul_comm_symplectic k₁ k₂ x₁ z₁ x₂ z₂)
  by_cases h0 : symplecticInner x₁ z₁ x₂ z₂ = 0
  · simpa [h0, one_smul] using h
  · simp only [h0, ↓reduceIte, Matrix.UnitaryGroup.mul_val, coe_pauliNUnitary] at h ⊢
    rw [h]
    have hneg : pauliNMat (n := n) 2 (fun _ ↦ false) (fun _ ↦ false) = (-1 : ℂ) • 1 := by
      ext a b
      rw [pauliNMat_def, pauliPhase_two, Matrix.smul_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
        rw [Matrix.one_apply_ne hab, mul_zero]
        have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
          finTwoEquiv.symm.injective.ne hi
        have hprod : (∏ j : Fin n, pauliBitMat false false (finTwoEquiv.symm (a j))
            (finTwoEquiv.symm (b j))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hne])
        rw [hprod, mul_zero]
    rw [hneg, smul_mul_assoc, one_mul]

/-- Two `pauliNUnitary` operators commute iff their symplectic inner product vanishes. -/
theorem commute_pauliNUnitary_iff {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    Commute (pauliNUnitary k₁ x₁ z₁) (pauliNUnitary k₂ x₂ z₂) ↔
      symplecticInner x₁ z₁ x₂ z₂ = 0 := by
  constructor
  · intro hc
    by_contra hne
    have hm := congrArg (fun u : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦
      (u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) hc.eq
    simp only [Matrix.UnitaryGroup.mul_val, coe_pauliNUnitary] at hm
    have hs := pauliNMat_mul_comm_symplectic k₁ k₂ x₁ z₁ x₂ z₂
    simp only [hne, ↓reduceIte, neg_smul, one_smul] at hs
    have hprod : pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁ =
        -(pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) := by
      rw [hm] at hs; exact hs
    have hzero : pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁ = 0 := by
      have h2 : (2 : ℂ) • (pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) = 0 := by
        calc (2 : ℂ) • (pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁)
            = (pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) +
                (pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) := two_smul ℂ _
          _ = (pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) +
                (-(pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁)) := by nth_rw 2 [hprod]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hinv := congrArg (fun u : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦
      (u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      (mul_inv_cancel (pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁))
    simp only [Matrix.UnitaryGroup.mul_val, coe_pauliNUnitary, Matrix.UnitaryGroup.one_val] at hinv
    rw [hzero, zero_mul] at hinv
    have h01 := congrFun (congrFun hinv (fun _ ↦ false)) (fun _ ↦ false)
    simp at h01
  · intro h0
    change pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ =
      pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁
    rw [pauliNUnitary_mul_comm_symplectic]
    simp [h0]

/-- Two `pauliNUnitary` operators anticommute (`U₁ * U₂ = -U₂ * U₁` as matrices) iff their
symplectic inner product equals `1`. -/
theorem anticommute_pauliNMat_iff {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ = -(pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) ↔
      symplecticInner x₁ z₁ x₂ z₂ = 1 := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 (symplecticInner x₁ z₁ x₂ z₂) with h0 | h1
  · simp only [h0, zero_ne_one, iff_false]
    intro heq
    have hc : Commute (pauliNUnitary k₁ x₁ z₁) (pauliNUnitary k₂ x₂ z₂) :=
      (commute_pauliNUnitary_iff k₁ k₂ x₁ z₁ x₂ z₂).mpr h0
    have hm : pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
        pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁ := by
      simpa using congrArg (fun u : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦
        (u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) hc.eq
    rw [hm] at heq
    have h2 : (2 : ℂ) • (pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁) = 0 := by
      rw [two_smul]; nth_rw 2 [heq]; exact add_neg_cancel _
    have hz : pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁ = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hinv := congrArg (fun u : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦
      (u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      (mul_inv_cancel (pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁))
    simp only [Matrix.UnitaryGroup.mul_val, coe_pauliNUnitary, Matrix.UnitaryGroup.one_val] at hinv
    rw [hz, zero_mul] at hinv
    have h01 := congrFun (congrFun hinv (fun _ ↦ false)) (fun _ ↦ false)
    simp at h01
  · simp only [h1, iff_true]
    have hs := pauliNMat_mul_comm_symplectic k₁ k₂ x₁ z₁ x₂ z₂
    simpa [h1] using hs

/-- Squaring `pauliNUnitary k x z` yields `pauliNUnitary (2 * k) 0 0`. -/
theorem pauliNUnitary_sq {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNUnitary k x z * pauliNUnitary k x z =
      pauliNUnitary (2 * k) (fun _ ↦ false) (fun _ ↦ false) := by
  rw [pauliNUnitary_mul]
  simp only [pauliMulPhase_self, Finset.sum_const_zero, add_zero, Bool.xor_self]
  congr 1
  ring

/-- `pauliNUnitary k x z` is an involution (`U^2 = 1`) iff `k = 0 ∨ k = 2`. -/
theorem pauliNUnitary_mul_self_eq_one_iff {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNUnitary k x z * pauliNUnitary k x z = 1 ↔ k = 0 ∨ k = 2 := by
  rw [pauliNUnitary_sq, ← pauliNUnitary_zero_false_false]
  constructor
  · intro h
    have hk := pauliNUnitary_injective (a₁ := (2 * k, fun _ ↦ false, fun _ ↦ false))
      (a₂ := (0, fun _ ↦ false, fun _ ↦ false)) h
    have h2k : (2 : ZMod 4) * k = 0 := congrArg Prod.fst hk
    have hk4 : ∀ m : ZMod 4, (2 : ZMod 4) * m = 0 → m = 0 ∨ m = 2 := by decide
    exact hk4 k h2k
  · intro hk
    rcases hk with rfl | rfl
    · rw [mul_zero]
    · rw [show (2 : ZMod 4) * 2 = 0 from rfl]

/-- Matrix `-I` in `pauliQubitGroup n` is `pauliNUnitary 2 0 0`. -/
@[nolint defsWithUnderscore]
noncomputable def pauliNegOne (n : ℕ) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false)

/-- Definitional expansion of `pauliNegOne`. -/
theorem pauliNegOne_def (n : ℕ) :
    pauliNegOne n = pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false) := by
  rfl

/-- `pauliNegOne n` belongs to `pauliQubitGroup n`. -/
theorem pauliNegOne_mem_pauliQubitGroup (n : ℕ) : pauliNegOne n ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup 2 _ _

@[simp]
theorem coe_pauliNegOne (n : ℕ) :
    (pauliNegOne n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (-1 : ℂ) • 1 := by
  ext a b
  rw [pauliNegOne_def, coe_pauliNUnitary, pauliNMat_def, pauliPhase_two, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab, mul_zero]
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    have hprod : (∏ j : Fin n, pauliBitMat false false (finTwoEquiv.symm (a j))
        (finTwoEquiv.symm (b j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hne])
    rw [hprod, mul_zero]

/-- Pauli weight of `(x, z)` on `n` qubits: number of qubits with `x i || z i`. -/
@[nolint defsWithUnderscore]
def pauliWeight {n : ℕ} (x z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i || z i).card

/-- Definitional expansion of `pauliWeight`. -/
theorem pauliWeight_def {n : ℕ} (x z : Fin n → Bool) :
    pauliWeight x z = (Finset.univ.filter fun i : Fin n ↦ x i || z i).card := by
  rfl

@[simp]
theorem pauliWeight_zero (n : ℕ) :
    pauliWeight (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) = 0 := by
  simp [pauliWeight_def]

@[simp]
theorem pauliWeight_eq_zero_iff {n : ℕ} (x z : Fin n → Bool) :
    pauliWeight x z = 0 ↔ x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) := by
  rw [pauliWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    constructor <;> funext i
    · have hi := h (Finset.mem_univ i); cases hx : x i <;> simp_all
    · have hi := h (Finset.mem_univ i); cases hz : z i <;> simp_all
  · rintro ⟨rfl, rfl⟩ i _; simp

/-- Pauli weight of a product is at most the sum of weights. -/
theorem pauliWeight_xor_le {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliWeight (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) ≤
      pauliWeight x₁ z₁ + pauliWeight x₂ z₂ := by
  classical
  rw [pauliWeight_def, pauliWeight_def, pauliWeight_def]
  refine (Finset.card_le_card (t := (Finset.univ.filter fun i ↦ x₁ i || z₁ i) ∪
      (Finset.univ.filter fun i ↦ x₂ i || z₂ i)) ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  generalize x₁ i = a at hi ⊢
  generalize z₁ i = b at hi ⊢
  generalize x₂ i = c at hi ⊢
  generalize z₂ i = d at hi ⊢
  revert a b c d hi
  decide

/-- Pauli weight of an element in `pauliQubitGroup n` via `equivPauliQubitGroup`. -/
@[nolint defsWithUnderscore]
noncomputable def pauliElementWeight {n : ℕ} (g : pauliQubitGroup n) : ℕ :=
  let p := (equivPauliQubitGroup n).symm g
  pauliWeight p.2.1 p.2.2

/-- Definitional expansion of `pauliElementWeight`. -/
theorem pauliElementWeight_def {n : ℕ} (g : pauliQubitGroup n) :
    pauliElementWeight g =
      pauliWeight ((equivPauliQubitGroup n).symm g).2.1
        ((equivPauliQubitGroup n).symm g).2.2 := by
  rfl

@[simp]
theorem pauliElementWeight_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliElementWeight ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      pauliWeight x z := by
  simp [pauliElementWeight]

@[simp]
theorem pauliElementWeight_one {n : ℕ} :
    pauliElementWeight (1 : pauliQubitGroup n) = 0 := by
  have h1 : (1 : pauliQubitGroup n) =
      ⟨pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ :=
    Subtype.ext pauliNUnitary_zero_false_false.symm
  rw [h1, pauliElementWeight_pauliNUnitary, pauliWeight_zero]

/-- Characterization of weight-1 elements in `pauliQubitGroup n` (up to phase `k`). -/
theorem pauliWeight_eq_one_iff {n : ℕ} (x z : Fin n → Bool) :
    pauliWeight x z = 1 ↔ ∃ i : Fin n,
      (∀ j ≠ i, x j = false ∧ z j = false) ∧ (x i = true ∨ z i = true) := by
  rw [pauliWeight_def, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, fun j hji ↦ ?_, ?_⟩
    · have hj : j ∉ ({i} : Finset (Fin n)) := by simp [hji]
      rw [← hi, Finset.mem_filter] at hj
      have hfalse : (x j || z j) = false := by
        by_contra ht
        exact hj ⟨Finset.mem_univ j, by cases hxj : x j <;> cases hzj : z j <;> simp_all⟩
      cases hxj : x j <;> cases hzj : z j <;> simp_all
    · have him : i ∈ ({i} : Finset (Fin n)) := Finset.mem_singleton_self i
      rw [← hi, Finset.mem_filter] at him
      cases hxi : x i <;> cases hzi : z i <;> simp_all
  · rintro ⟨i, hother, hi⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      obtain ⟨hxj, hzj⟩ := hother j hji
      simp [hxj, hzj] at hj
    · rintro rfl
      rcases hi with h | h <;> simp [h]

end PauliSymplectic

/-! ### 2. Action of `pauliNMat` on Computational Basis Kets -/

section KetAction

private lemma pauliBitMat_ket_coeff (x z y a : Bool) :
    pauliBitMat x z (finTwoEquiv.symm a) (finTwoEquiv.symm y) =
      if a = xor x y then
        (if x && z then Complex.I else 1) * (if z then (bitSpin y : ℂ) else 1)
      else 0 := by
  cases x <;> cases z <;> cases y <;> cases a <;> simp [finTwoEquiv]

/-- Exact action of `Matrix.toEuclideanLin (pauliNMat k x z)` on a computational basis ket. -/
theorem toEuclideanLin_pauliNMat_ket {n : ℕ} (k : ZMod 4) (x z y : Fin n → Bool) :
    Matrix.toEuclideanLin (pauliNMat k x z) (ket y) =
      (pauliPhase k * ∏ i : Fin n,
          (if x i && z i then Complex.I else 1) * (if z i then (bitSpin (y i) : ℂ) else 1)) •
        ket (fun i ↦ xor (x i) (y i)) := by
  ext a
  change (pauliNMat k x z *ᵥ (ket y).ofLp) a = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · simp only [pauliNMat_def, ket_apply, ↓reduceIte, mul_one, PiLp.smul_apply, smul_eq_mul]
    simp_rw [pauliBitMat_ket_coeff]
    by_cases ha : a = fun i ↦ xor (x i) (y i)
    · subst ha
      simp only [↓reduceIte, mul_one]
    · simp only [ha, ↓reduceIte, mul_zero]
      have hex : ∃ i : Fin n, a i ≠ xor (x i) (y i) := Function.ne_iff.mp ha
      obtain ⟨i, hi⟩ := hex
      have hprod : (∏ j : Fin n,
          if a j = xor (x j) (y j) then
            (if x j && z j then Complex.I else 1) * (if z j then (bitSpin (y j) : ℂ) else 1)
          else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hprod, mul_zero]
  · intro b _ hby
    simp [ket_apply, hby]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Matrix `toEuclideanLin (pauliNMat k x z)` is unitary (preserves inner products). -/
theorem inner_toEuclideanLin_pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool)
    (ψ φ : QubitSpace n) :
    ⟪Matrix.toEuclideanLin (pauliNMat k x z) ψ,
      Matrix.toEuclideanLin (pauliNMat k x z) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hunit := pauliNMat_mem_unitaryGroup k x z
  rw [Matrix.mem_unitaryGroup_iff'] at hunit
  have hadj : ∀ u v : QubitSpace n,
      ⟪Matrix.toEuclideanLin (pauliNMat k x z) u, v⟫_ℂ =
        ⟪u, Matrix.toEuclideanLin (pauliNMat k x z)ᴴ v⟫_ℂ := by
    intro u v
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin (pauliNMat k x z)) u v).symm
  rw [hadj ψ _, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
    show (pauliNMat k x z)ᴴ * pauliNMat k x z = 1 from hunit, Matrix.toLpLin_one 2,
    LinearMap.id_apply]

end KetAction

end Papers.arxiv_2503_05249
