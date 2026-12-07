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

public import Papers.arxiv_2510_13761.CliffordGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Native Single-Qubit Gates, Hadamard Layers, and Single-Qubit Rotations

This module constructs genuine `2^n × 2^n` unitary matrix realizations of single-qubit gates,
Hadamard layers `H(J)`, and single-qubit `π/4` rotations `R_{Z_k}^{1/2}`, `R_{X_k}^{1/2}`
(`arXiv:2510.13761`, `main.tex:85, 135-145`) inside `cliffordGroup n`, proves their exact images
under `symplecticHom n`, and decomposes Hadamard and Pauli layers into products of single-qubit
unitaries.

## Main definitions

- `Papers.arxiv_2510_13761.singleQubitMat`, `Papers.arxiv_2510_13761.singleQubitUnitary`:
  tensor embedding of an arbitrary `2 × 2` single-qubit unitary on qubit `k : Fin n`.
- `Papers.arxiv_2510_13761.hadamard2`, `Papers.arxiv_2510_13761.rotZHalf2`,
  `Papers.arxiv_2510_13761.rotXHalf2`, `Papers.arxiv_2510_13761.pauliZPhase2`,
  `Papers.arxiv_2510_13761.pauliXPhase2`: standard `2 × 2` single-qubit gates in `U(2)`.
- `Papers.arxiv_2510_13761.hadLayerMat`, `Papers.arxiv_2510_13761.hadLayerGate`:
  single-qubit Hadamard layer acting on a qubit subset `J : Finset (Fin n)`.
- `Papers.arxiv_2510_13761.rotZHalfMat`, `Papers.arxiv_2510_13761.rotXHalfMat`,
  `Papers.arxiv_2510_13761.rotZHalfGate`, `Papers.arxiv_2510_13761.rotXHalfGate`:
  single-qubit `π/4` rotations `R_{Z_k}^{1/2} = exp(-i (π/4) Z_k)` and
  `R_{X_k}^{1/2} = exp(-i (π/4) X_k)` (Eq. (7), `main.tex:135`).

## Main results

- `Papers.arxiv_2510_13761.symplecticHom_hadLayerGate`: exact symplectic action of `H(J)`.
- `Papers.arxiv_2510_13761.symplecticHom_rotZHalfGate`,
  `Papers.arxiv_2510_13761.symplecticHom_rotXHalfGate`: exact Eq. (7) (`main.tex:137-145`).
- `Papers.arxiv_2510_13761.hadLayerMat_eq_list_prod`,
  `Papers.arxiv_2510_13761.rotZHalfMat_eq_singleQubit`,
  `Papers.arxiv_2510_13761.rotXHalfMat_eq_singleQubit`,
  `Papers.arxiv_2510_13761.pauliLayerZMat_eq_list_prod`,
  `Papers.arxiv_2510_13761.pauliLayerXMat_eq_had_conj`: explicit single-qubit decompositions
  for native circuit compilation.
-/

public section

namespace Papers.arxiv_2510_13761

open InformationTheory.Coding
open scoped Matrix

private lemma zmod2_cases_sq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self_sq (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma list_map_prod_eq_finset_prod {α β : Type*} [DecidableEq α] [CommMonoid β]
    (L : List α) (hnd : L.Nodup) (f : α → β) :
    (L.map f).prod = ∏ a ∈ L.toFinset, f a := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simpa using hnd.1
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha, ih hnd.2]

/-- Ratio identity for `exp(-i (π/4) (-1)^a)` under flipping bit `a ↦ a + 1`. -/
theorem exp_neg_I_pi_div_four_ratio (a : ZMod 2) :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (a + 1).val) *
      star (Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ a.val)) =
      Complex.I * (-1 : ℂ) ^ a.val := by
  have hconj : star (Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ a.val)) =
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4) * (-1 : ℂ) ^ a.val) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rcases zmod2_cases_sq a with rfl | rfl <;> simp [map_ofNat]
  rw [hconj, ← Complex.exp_add]
  rcases zmod2_cases_sq a with rfl | rfl
  · simp only [zero_add, ZMod.val_one, pow_one, ZMod.val_zero, pow_zero, mul_one, mul_neg_one]
    have hsum : - -(Complex.I * ((Real.pi : ℂ) / 4)) + Complex.I * ((Real.pi : ℂ) / 4) =
        ((Real.pi : ℂ) / 2) * Complex.I := by ring
    rw [hsum, Complex.exp_pi_div_two_mul_I]
  · simp only [zmod2_add_self_sq, ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one,
      mul_neg_one]
    have hsum : -(Complex.I * ((Real.pi : ℂ) / 4)) + -(Complex.I * ((Real.pi : ℂ) / 4)) =
        -(((Real.pi : ℂ) / 2) * Complex.I) := by ring
    rw [hsum, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Ratio identity for `exp(-i (π/2) (-1)^a)` under flipping bit `a ↦ a + 1`. -/
theorem exp_neg_I_pi_div_two_ratio (a : ZMod 2) :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * (-1 : ℂ) ^ (a + 1).val) *
      star (Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * (-1 : ℂ) ^ a.val)) = -1 := by
  have hconj : star (Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) * (-1 : ℂ) ^ a.val)) =
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 2) * (-1 : ℂ) ^ a.val) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rcases zmod2_cases_sq a with rfl | rfl <;> simp [map_ofNat]
  rw [hconj, ← Complex.exp_add]
  rcases zmod2_cases_sq a with rfl | rfl
  · simp only [zero_add, ZMod.val_one, pow_one, ZMod.val_zero, pow_zero, mul_one, mul_neg_one]
    have hsum : - -(Complex.I * ((Real.pi : ℂ) / 2)) + Complex.I * ((Real.pi : ℂ) / 2) =
        (Real.pi : ℂ) * Complex.I := by ring
    rw [hsum, Complex.exp_pi_mul_I]
  · simp only [zmod2_add_self_sq, ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one,
      mul_neg_one]
    have hsum : -(Complex.I * ((Real.pi : ℂ) / 2)) + -(Complex.I * ((Real.pi : ℂ) / 2)) =
        -((Real.pi : ℂ) * Complex.I) := by ring
    rw [hsum, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Conjugating `siteZ k` by any diagonal unitary leaves `siteZ k` invariant. -/
theorem diagonal_conj_siteZ {n : ℕ} (φ : (Fin n → ZMod 2) → ℂ)
    (hφ : ∀ v, φ v * star (φ v) = 1) (k : Fin n) :
    Matrix.diagonal φ * (siteZ k).toMatrix * (Matrix.diagonal φ)ᴴ = (siteZ k).toMatrix := by
  rw [siteZ_toMatrix_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext v
  calc φ v * (-1 : ℂ) ^ (v k).val * star (φ v)
      = (φ v * star (φ v)) * (-1 : ℂ) ^ (v k).val := by ring
    _ = (-1 : ℂ) ^ (v k).val := by rw [hφ v, one_mul]

/-- Conjugating `siteX k` by a diagonal matrix `Matrix.diagonal φ` multiplies each basis transition
by `φ (v + e_k) * star (φ v)`. -/
theorem diagonal_conj_siteX {n : ℕ} (φ : (Fin n → ZMod 2) → ℂ) (k : Fin n)
    (α : ZMod 4) (z : Fin n → ZMod 2)
    (hratio : ∀ v : Fin n → ZMod 2,
      φ (v + Pi.single k 1) * star (φ v) =
        Complex.I ^ α.val * ∏ q : Fin n, (-1 : ℂ) ^ (z q * v q).val) :
    Matrix.diagonal φ * (siteX k).toMatrix * (Matrix.diagonal φ)ᴴ =
      (⟨α, Pi.single k 1, z⟩ : PauliOp (Fin n)).toMatrix := by
  ext u v
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    siteX_toMatrix_apply, PauliOp.toMatrix_apply]
  simp only [Pi.star_apply]
  by_cases huv : u = v + Pi.single k 1
  · subst huv
    simp only [↓reduceIte, mul_one]
    exact hratio v
  · simp [huv]

/-- Extract the pointwise unit-modulus identity `φ v * star (φ v) = 1` from unitarity of
`Matrix.diagonal φ`. -/
theorem diagonal_mul_star_of_mem_unitaryGroup {n : ℕ} {φ : (Fin n → ZMod 2) → ℂ}
    (hmem : Matrix.diagonal φ ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) (v : Fin n → ZMod 2) :
    φ v * star (φ v) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hmem
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at h
  have hv := congrFun₂ h v v
  simpa [Matrix.diagonal_apply, Matrix.one_apply] using hv

/-- Convert `ZMod 2` to `Fin 2` via `ZMod.val`. -/
def zmodTwoToFinTwo (a : ZMod 2) : Fin 2 :=
  ⟨a.val, a.val_lt⟩

/-- Convert `Fin 2` to `ZMod 2`. -/
def finTwoToZModTwo (a : Fin 2) : ZMod 2 :=
  (a.val : ZMod 2)

@[simp]
theorem zmodTwoToFinTwo_finTwoToZModTwo (a : Fin 2) :
    zmodTwoToFinTwo (finTwoToZModTwo a) = a := by
  fin_cases a <;> decide

@[simp]
theorem finTwoToZModTwo_zmodTwoToFinTwo (a : ZMod 2) :
    finTwoToZModTwo (zmodTwoToFinTwo a) = a := by
  rcases zmod2_cases_sq a with rfl | rfl <;> decide

/-- Tensor embedding of an arbitrary `2 × 2` single-qubit operator `U` acting on qubit `k : Fin n`
and as the identity on all other qubits `j ≠ k`. -/
def singleQubitMat {n : ℕ} (k : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if ∀ j : Fin n, j ≠ k → u j = v j then
      U (zmodTwoToFinTwo (u k)) (zmodTwoToFinTwo (v k))
    else 0

/-- Product law for two single-qubit operators acting on the same qubit `k`. -/
theorem singleQubitMat_mul {n : ℕ} (k : Fin n) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitMat k U * singleQubitMat k V = singleQubitMat k (U * V) := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  conv_rhs => rw [singleQubitMat, Matrix.of_apply]
  split_ifs with huv
  · rw [Matrix.mul_apply]
    let s : Finset (Fin n → ZMod 2) := {Function.update u k 0, Function.update u k 1}
    have hsum_sub :
        (∑ w : Fin n → ZMod 2, singleQubitMat k U u w * singleQubitMat k V w v) =
          ∑ w ∈ s, singleQubitMat k U u w * singleQubitMat k V w v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun w _ hws ↦ ?_
      have hne : ¬ ∀ j : Fin n, j ≠ k → u j = w j := by
        intro hEq
        apply hws
        rcases zmod2_cases_sq (w k) with hw0 | hw1
        · have hw : w = Function.update u k 0 := by
            ext j
            by_cases hjk : j = k
            · subst hjk; simp [hw0]
            · simp [Function.update_of_ne hjk, (hEq j hjk).symm]
          simp [s, hw]
        · have hw : w = Function.update u k 1 := by
            ext j
            by_cases hjk : j = k
            · subst hjk; simp [hw1]
            · simp [Function.update_of_ne hjk, (hEq j hjk).symm]
          simp [s, hw]
      simp [singleQubitMat, hne]
    rw [hsum_sub]
    have hdisj : Function.update u k (0 : ZMod 2) ≠ Function.update u k 1 := by
      intro h
      have := congrFun h k
      simp at this
    rw [Finset.sum_pair hdisj, Fin.sum_univ_two]
    have hterm : ∀ b : ZMod 2,
        singleQubitMat k U u (Function.update u k b) *
          singleQubitMat k V (Function.update u k b) v =
          U (zmodTwoToFinTwo (u k)) (zmodTwoToFinTwo b) *
            V (zmodTwoToFinTwo b) (zmodTwoToFinTwo (v k)) := fun b ↦ by
      simp only [singleQubitMat, Matrix.of_apply]
      split_ifs with h1 h2
      · simp
      · exact (h2 fun j hjk ↦ by simp [Function.update_of_ne hjk, huv j hjk]).elim
      · exact (h1 fun j hjk ↦ by simp [Function.update_of_ne hjk]).elim
      · exact (h1 fun j hjk ↦ by simp [Function.update_of_ne hjk]).elim
    rw [hterm 0, hterm 1]
    simp [zmodTwoToFinTwo, ZMod.val_one]
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : ∀ j : Fin n, j ≠ k → u j = w j
    · have h2 : ¬ ∀ j : Fin n, j ≠ k → w j = v j := fun h2 ↦
        huv fun j hjk ↦ (h1 j hjk).trans (h2 j hjk)
      simp [singleQubitMat, h2]
    · simp [singleQubitMat, h1]

/-- Embedding the `2 × 2` identity gives the `2^n × 2^n` identity. -/
theorem singleQubitMat_one {n : ℕ} (k : Fin n) :
    singleQubitMat k (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext u v
  simp only [singleQubitMat, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hne : ∀ j : Fin n, j ≠ k → u j = v j
    · have hk : u k ≠ v k := by
        intro h; apply huv; ext j
        by_cases hjk : j = k
        · subst hjk; exact h
        · exact hne j hjk
      have hfin : zmodTwoToFinTwo (u k) ≠ zmodTwoToFinTwo (v k) := fun h ↦ hk (by
        have := congrArg finTwoToZModTwo h
        simpa using this)
      simp [hfin, huv]
    · simp [hne, huv]

/-- Conjugate transpose commutes with single-qubit tensor embedding. -/
theorem singleQubitMat_conjTranspose {n : ℕ} (k : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitMat k U)ᴴ = singleQubitMat k Uᴴ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, singleQubitMat, Matrix.of_apply]
  have hiff : (∀ j : Fin n, j ≠ k → v j = u j) ↔ (∀ j : Fin n, j ≠ k → u j = v j) :=
    ⟨fun h j hjk ↦ (h j hjk).symm, fun h j hjk ↦ (h j hjk).symm⟩
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h3)).elim
  · simp

/-- Unitary tensor embedding of a single-qubit unitary `U ∈ U(2)` acting on qubit `k`. -/
def singleQubitUnitary {n : ℕ} (k : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  ⟨singleQubitMat k U.1, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      singleQubitMat_conjTranspose, singleQubitMat_mul]
    have hU : (U.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hU, singleQubitMat_one]⟩

/-- Underlying matrix of `singleQubitUnitary k U` is `singleQubitMat k U.1`. -/
@[simp]
theorem singleQubitUnitary_coe {n : ℕ} (k : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (singleQubitUnitary k U).1 = singleQubitMat k U.1 := by
  rfl

/-- Single-qubit Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]` as an element of `U(2)`. -/
noncomputable def hadamard2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (i.val * j.val), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    have hsum2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
      calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
          = 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = 1 := by rw [hsq]; norm_num
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, hstar, hsum2]⟩

/-- Single-qubit `π/4` `Z`-rotation `diag(exp(-iπ/4), exp(iπ/4))` in `U(2)`. -/
noncomputable def rotZHalf2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal fun a : Fin 2 ↦
      Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ a.val), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : starRingEnd ℂ (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ i.val) +
          -(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ i.val = 0 := by
        fin_cases i <;> simp [map_ofNat]
      rw [h0, Complex.exp_zero]
    · simp [hij]⟩

/-- Single-qubit `π/4` `X`-rotation `H · rotZHalf2 · H` in `U(2)`. -/
noncomputable def rotXHalf2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  hadamard2 * rotZHalf2 * hadamard2

/-- Single-qubit `i Z` gate `diag(i, -i) = exp(i (π/2) Z)` in `U(2)`. -/
noncomputable def pauliZPhase2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal fun a : Fin 2 ↦ Complex.I * (-1 : ℂ) ^ a.val, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp
    · simp [hij]⟩

/-- Single-qubit `i X` gate `H · pauliZPhase2 · H = exp(i (π/2) X)` in `U(2)`. -/
noncomputable def pauliXPhase2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  hadamard2 * pauliZPhase2 * hadamard2

/-- Hadamard layer matrix `H(J)` acting as Hadamard on every qubit `k ∈ J` and identity on
`k ∉ J`. -/
noncomputable def hadLayerMat {n : ℕ} (J : Finset (Fin n)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if ∀ k : Fin n, k ∉ J → u k = v k then
      ((Real.sqrt 2 : ℂ)⁻¹ ^ J.card) * ∏ k ∈ J, (-1 : ℂ) ^ (u k * v k).val
    else 0

/-- Empty Hadamard layer equals the identity matrix. -/
theorem hadLayerMat_empty (n : ℕ) : hadLayerMat (∅ : Finset (Fin n)) = 1 := by
  ext u v
  simp only [hadLayerMat, Matrix.of_apply, Finset.notMem_empty, not_false_eq_true, forall_const,
    Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : ¬ ∀ k : Fin n, u k = v k := fun h ↦ huv (funext h)
    simp [huv, hne]

/-- Singleton Hadamard layer equals a single-qubit Hadamard gate. -/
theorem hadLayerMat_singleton {n : ℕ} (k : Fin n) :
    hadLayerMat ({k} : Finset (Fin n)) = singleQubitMat k hadamard2.1 := by
  ext u v
  simp only [hadLayerMat, singleQubitMat, hadamard2, Matrix.of_apply, Finset.mem_singleton,
    Finset.card_singleton, pow_one, Finset.prod_singleton]
  have hpow : (-1 : ℂ) ^ (u k * v k).val =
      (-1 : ℂ) ^ ((zmodTwoToFinTwo (u k)).val * (zmodTwoToFinTwo (v k)).val) := by
    rcases zmod2_cases_sq (u k) with hu | hu <;> rcases zmod2_cases_sq (v k) with hv | hv <;>
      simp [hu, hv, zmodTwoToFinTwo, ZMod.val_one]
  rw [hpow]

/-- Inserting a fresh qubit `a ∉ J` multiplies `hadLayerMat J` on the left by `H_a`. -/
theorem hadLayerMat_insert {n : ℕ} {a : Fin n} {J : Finset (Fin n)} (ha : a ∉ J) :
    hadLayerMat (insert a J) = singleQubitMat a hadamard2.1 * hadLayerMat J := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  conv_lhs => rw [hadLayerMat, Matrix.of_apply]
  split_ifs with huv
  · rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.prod_insert ha]
    let w0 : Fin n → ZMod 2 := Function.update u a 0
    let w1 : Fin n → ZMod 2 := Function.update u a 1
    have hdisj : w0 ≠ w1 := by
      intro h; have := congrFun h a; simp [w0, w1] at this
    have hsub :
        (∑ w : Fin n → ZMod 2, singleQubitMat a hadamard2.1 u w * hadLayerMat J w v) =
          ∑ w ∈ ({w0, w1} : Finset (Fin n → ZMod 2)),
            singleQubitMat a hadamard2.1 u w * hadLayerMat J w v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hws ↦ ?_
      have hne : ¬ ∀ j : Fin n, j ≠ a → u j = w j := by
        intro hEq
        apply hws
        rcases zmod2_cases_sq (w a) with hw | hw
        · have : w = w0 := by
            ext j; by_cases hja : j = a
            · subst hja; simp [w0, hw]
            · simp [w0, Function.update_of_ne hja, (hEq j hja).symm]
          simp [this]
        · have : w = w1 := by
            ext j; by_cases hja : j = a
            · subst hja; simp [w1, hw]
            · simp [w1, Function.update_of_ne hja, (hEq j hja).symm]
          simp [this]
      simp [singleQubitMat, hne]
    rw [hsub, Finset.sum_pair hdisj]
    have hw_other : ∀ b : ZMod 2, ∀ j : Fin n, j ≠ a → u j = Function.update u a b j :=
      fun b j hja ↦ by simp [Function.update_of_ne hja]
    have hw_J : ∀ b : ZMod 2,
        (∀ k : Fin n, k ∉ J → Function.update u a b k = v k) ↔ b = v a := by
      intro b
      constructor
      · intro h; simpa using h a ha
      · intro hb k hk
        by_cases hka : k = a
        · subst hka; simpa using hb
        · rw [Function.update_of_ne hka]
          exact huv k (by simp [Finset.mem_insert, hka, hk])
    have hprod_eq : ∀ b : ZMod 2,
        (∏ k ∈ J, (-1 : ℂ) ^ (Function.update u a b k * v k).val) =
          ∏ k ∈ J, (-1 : ℂ) ^ (u k * v k).val := fun b ↦
      Finset.prod_congr rfl fun k hk ↦ by
        have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
        rw [Function.update_of_ne hka]
    have hsingle : ∀ b : ZMod 2,
        singleQubitMat a hadamard2.1 u (Function.update u a b) =
          ((Real.sqrt 2 : ℂ)⁻¹) *
            (-1 : ℂ) ^ ((zmodTwoToFinTwo (u a)).val * (zmodTwoToFinTwo b).val) := fun b ↦ by
      simp only [singleQubitMat, hadamard2, Matrix.of_apply]
      split_ifs with h1
      · simp
      · exact (h1 (hw_other b)).elim
    have hlayer : ∀ b : ZMod 2,
        hadLayerMat J (Function.update u a b) v =
          if b = v a then
            ((Real.sqrt 2 : ℂ)⁻¹ ^ J.card) * ∏ k ∈ J, (-1 : ℂ) ^ (u k * v k).val
          else 0 := fun b ↦ by
      simp only [hadLayerMat, Matrix.of_apply]
      split_ifs with h1 h2 h3
      · rw [hprod_eq b]
      · exact (h2 ((hw_J b).mp h1)).elim
      · exact (h1 ((hw_J b).mpr h3)).elim
      · rfl
    dsimp only [w0, w1]
    rw [hsingle 0, hsingle 1, hlayer 0, hlayer 1]
    rcases zmod2_cases_sq (v a) with hva | hva
    · simp only [hva, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, mul_zero, add_zero,
        ZMod.val_zero, pow_zero, one_mul, zmodTwoToFinTwo]
      ring
    · simp only [hva, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide, mul_zero, zero_add, mul_one,
        ZMod.val_one, zmodTwoToFinTwo]
      rcases zmod2_cases_sq (u a) with hua | hua <;>
        simp [hua, ZMod.val_one] <;> ring
  · symm
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : ∀ j : Fin n, j ≠ a → u j = w j
    · have h2 : ¬ ∀ k : Fin n, k ∉ J → w k = v k := by
        intro h2; apply huv; intro k hk
        simp only [Finset.mem_insert, not_or] at hk
        exact (h1 k hk.1).trans (h2 k hk.2)
      simp [hadLayerMat, h2]
    · simp [singleQubitMat, h1]

/-- Every Hadamard layer matrix is Hermitian. -/
theorem hadLayerMat_conjTranspose {n : ℕ} (J : Finset (Fin n)) :
    (hadLayerMat J)ᴴ = hadLayerMat J := by
  ext u v
  simp only [Matrix.conjTranspose_apply, hadLayerMat, Matrix.of_apply]
  have hiff : (∀ k : Fin n, k ∉ J → v k = u k) ↔ (∀ k : Fin n, k ∉ J → u k = v k) :=
    ⟨fun h k hk ↦ (h k hk).symm, fun h k hk ↦ (h k hk).symm⟩
  split_ifs with h1 h2 h3
  · simp only [star_mul', star_pow, star_prod, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_neg, map_one, mul_comm (v k) (u k)]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h3)).elim
  · simp

/-- Every Hadamard layer matrix is unitary. -/
theorem hadLayerMat_mem_unitaryGroup {n : ℕ} (J : Finset (Fin n)) :
    hadLayerMat J ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  classical
  induction J using Finset.induction with
  | empty => rw [hadLayerMat_empty]; exact one_mem (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
  | insert a t hat ih =>
    rw [hadLayerMat_insert hat]
    exact mul_mem (singleQubitUnitary a hadamard2).2 ih

/-- Every Hadamard layer matrix is involutive (`H(J) * H(J) = 1`). -/
@[simp]
theorem hadLayerMat_mul_self {n : ℕ} (J : Finset (Fin n)) :
    hadLayerMat J * hadLayerMat J = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (hadLayerMat_mem_unitaryGroup J)
  rw [Matrix.star_eq_conjTranspose, hadLayerMat_conjTranspose] at h
  exact h

/-- Explicit factorization of `hadLayerMat J` as a `List.prod` of single-qubit Hadamard gates. -/
theorem hadLayerMat_eq_list_prod {n : ℕ} (J : Finset (Fin n)) :
    hadLayerMat J =
      ((List.finRange n).filter (· ∈ J) |>.map fun k ↦ singleQubitMat k hadamard2.1).prod := by
  have haux : ∀ L : List (Fin n), L.Nodup →
      hadLayerMat L.toFinset = (L.map fun k ↦ singleQubitMat k hadamard2.1).prod := by
    intro L hnd
    induction L with
    | nil => simp [hadLayerMat_empty]
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have ha : a ∉ t.toFinset := by simpa using hnd.1
      rw [List.toFinset_cons, hadLayerMat_insert ha, List.map_cons, List.prod_cons, ih hnd.2]
  have hnd : ((List.finRange n).filter (· ∈ J)).Nodup :=
    (List.nodup_finRange n).filter _
  have hto : ((List.finRange n).filter (· ∈ J)).toFinset = J := by
    ext k; simp
  conv_lhs => rw [← hto]
  exact haux _ hnd

private lemma hadamard_single_sq {n : ℕ} (a : Fin n) :
    singleQubitMat a hadamard2.1 * singleQubitMat a hadamard2.1 = 1 := by
  rw [← hadLayerMat_singleton, hadLayerMat_mul_self]

private lemma hadamard_single_conj_siteZ_ne {n : ℕ} {a k : Fin n} (ha : a ≠ k) :
    singleQubitMat a hadamard2.1 * (siteZ k).toMatrix * singleQubitMat a hadamard2.1 =
      (siteZ k).toMatrix := by
  have hcomm : singleQubitMat a hadamard2.1 * (siteZ k).toMatrix =
      (siteZ k).toMatrix * singleQubitMat a hadamard2.1 := by
    ext u v
    rw [siteZ_toMatrix_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [singleQubitMat, Matrix.of_apply]
    split_ifs with huv
    · rw [huv k ha.symm, mul_comm]
    · simp
  rw [hcomm, Matrix.mul_assoc, hadamard_single_sq a, Matrix.mul_one]

private lemma hadamard_single_conj_siteX_ne {n : ℕ} {a k : Fin n} (ha : a ≠ k) :
    singleQubitMat a hadamard2.1 * (siteX k).toMatrix * singleQubitMat a hadamard2.1 =
      (siteX k).toMatrix := by
  let ek : Fin n → ZMod 2 := Pi.single k 1
  have hcomm : singleQubitMat a hadamard2.1 * (siteX k).toMatrix =
      (siteX k).toMatrix * singleQubitMat a hadamard2.1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (v + ek), Finset.sum_eq_single (u + ek)]
    · rw [siteX_toMatrix_apply, siteX_toMatrix_apply]
      have hadd : u = u + ek + ek := by
        ext j; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self_sq, add_zero]
      simp only [ek, ↓reduceIte, mul_one, hadd.symm, one_mul, singleQubitMat, Matrix.of_apply]
      have hiff : (∀ j : Fin n, j ≠ a → u j = (v + ek) j) ↔
          (∀ j : Fin n, j ≠ a → (u + ek) j = v j) := by
        constructor <;> intro h j hja
        · have := congrArg (· + ek j) (h j hja)
          simpa [Pi.add_apply, add_assoc, zmod2_add_self_sq] using this
        · have := congrArg (· + ek j) (h j hja)
          simpa [Pi.add_apply, add_assoc, zmod2_add_self_sq] using this
      have hu_a : (u + ek) a = u a := by simp [ek, Pi.single_eq_of_ne ha]
      have hv_a : (v + ek) a = v a := by simp [ek, Pi.single_eq_of_ne ha]
      change (if ∀ j : Fin n, j ≠ a → u j = (v + ek) j then
          hadamard2.1 (zmodTwoToFinTwo (u a)) (zmodTwoToFinTwo ((v + ek) a)) else 0) =
        if ∀ j : Fin n, j ≠ a → (u + ek) j = v j then
          hadamard2.1 (zmodTwoToFinTwo ((u + ek) a)) (zmodTwoToFinTwo (v a)) else 0
      split_ifs with h1 h2 h3
      · rw [hu_a, hv_a]
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h3)).elim
      · rfl
    · intro w _ hwu
      have hne : u ≠ w + ek := fun h ↦ hwu (by
        ext j
        have := congrArg (· + ek j) (congrFun h j)
        simpa [Pi.add_apply, add_assoc, zmod2_add_self_sq] using this.symm)
      rw [siteX_toMatrix_apply]
      simp [ek, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro w _ hwv
      rw [siteX_toMatrix_apply]
      simp [ek, hwv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcomm, Matrix.mul_assoc, hadamard_single_sq a, Matrix.mul_one]

private lemma hadamard_single_comm_hadLayer {n : ℕ} {a : Fin n} {t : Finset (Fin n)} (hat : a ∉ t) :
    singleQubitMat a hadamard2.1 * hadLayerMat t =
      hadLayerMat t * singleQubitMat a hadamard2.1 := by
  have h1 := hadLayerMat_conjTranspose (insert a t)
  rw [hadLayerMat_insert hat, Matrix.conjTranspose_mul, hadLayerMat_conjTranspose] at h1
  have h2 : (singleQubitMat a hadamard2.1)ᴴ = singleQubitMat a hadamard2.1 := by
    rw [← hadLayerMat_singleton, hadLayerMat_conjTranspose]
  rw [h2] at h1
  exact h1.symm

/-- Conjugation action of `hadLayerMat J` on `siteZ k`: maps `Z_k ↦ X_k` if `k ∈ J`, else `Z_k`. -/
theorem hadLayerMat_conj_siteZ {n : ℕ} (J : Finset (Fin n)) (k : Fin n) :
    hadLayerMat J * (siteZ k).toMatrix * hadLayerMat J =
      if k ∈ J then (siteX k).toMatrix else (siteZ k).toMatrix := by
  have hsame : singleQubitMat k hadamard2.1 * (siteZ k).toMatrix * singleQubitMat k hadamard2.1 =
      (siteX k).toMatrix := by
    have hZ_eq : (siteZ k).toMatrix = singleQubitMat k (Matrix.diagonal ![1, -1]) := by
      ext u v
      rw [siteZ_toMatrix_eq_diagonal, Matrix.diagonal_apply, singleQubitMat, Matrix.of_apply]
      by_cases huv : u = v
      · subst huv
        rcases zmod2_cases_sq (u k) with h | h <;>
          simp [h, zmodTwoToFinTwo, ZMod.val_one]
      · by_cases hne : ∀ j : Fin n, j ≠ k → u j = v j
        · have hk : u k ≠ v k := fun h ↦ huv (funext fun j ↦ by
            by_cases hjk : j = k; · subst hjk; exact h
            · exact hne j hjk)
          rcases zmod2_cases_sq (u k) with hu | hu <;> rcases zmod2_cases_sq (v k) with hv | hv <;>
            simp [hu, hv, huv, zmodTwoToFinTwo, ZMod.val_one] at hk ⊢
        · simp [huv, hne]
    have hX_eq : (siteX k).toMatrix = singleQubitMat k (Matrix.of ![![0, 1], ![1, 0]]) := by
      ext u v
      rw [siteX_toMatrix_apply, singleQubitMat, Matrix.of_apply]
      split_ifs with h1 h2 h3
      · have hne : u k = v k + 1 := by simpa using congrFun h1 k
        rcases zmod2_cases_sq (u k) with hu | hu <;> rcases zmod2_cases_sq (v k) with hv | hv <;>
          simp [hu, hv, zmodTwoToFinTwo, zmod2_add_self_sq, ZMod.val_one] at hne ⊢
      · exfalso; apply h2; intro j hjk
        simpa [Pi.single_eq_of_ne hjk] using congrFun h1 j
      · have hk : u k ≠ v k + 1 := fun hk ↦ h1 (funext fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simpa using hk
          · simp [Pi.single_eq_of_ne hjk, h3 j hjk])
        rcases zmod2_cases_sq (u k) with hu | hu <;> rcases zmod2_cases_sq (v k) with hv | hv <;>
          simp [hu, hv, zmodTwoToFinTwo, zmod2_add_self_sq, ZMod.val_one] at hk ⊢
      · rfl
    rw [hZ_eq, hX_eq, singleQubitMat_mul, singleQubitMat_mul]
    congr 1
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hsum2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
      calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
          = 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = 1 := by rw [hsq]; norm_num
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamard2, Matrix.of_apply,
      Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [hsum2]
  classical
  induction J using Finset.induction with
  | empty => simp [hadLayerMat_empty]
  | insert a t hat ih =>
    rw [hadLayerMat_insert hat]
    calc (singleQubitMat a hadamard2.1 * hadLayerMat t) * (siteZ k).toMatrix *
            (singleQubitMat a hadamard2.1 * hadLayerMat t)
        = (singleQubitMat a hadamard2.1 * hadLayerMat t) * (siteZ k).toMatrix *
            (hadLayerMat t * singleQubitMat a hadamard2.1) := by
          rw [hadamard_single_comm_hadLayer hat]
      _ = singleQubitMat a hadamard2.1 *
            (hadLayerMat t * (siteZ k).toMatrix * hadLayerMat t) *
            singleQubitMat a hadamard2.1 := by simp only [Matrix.mul_assoc]
      _ = singleQubitMat a hadamard2.1 *
            (if k ∈ t then (siteX k).toMatrix else (siteZ k).toMatrix) *
            singleQubitMat a hadamard2.1 := by rw [ih]
      _ = if k ∈ insert a t then (siteX k).toMatrix else (siteZ k).toMatrix := by
          by_cases hka : k = a
          · subst hka
            simp only [hat, ↓reduceIte, Finset.mem_insert_self]
            exact hsame
          · simp only [Finset.mem_insert, hka, false_or]
            split_ifs
            · exact hadamard_single_conj_siteX_ne (Ne.symm hka)
            · exact hadamard_single_conj_siteZ_ne (Ne.symm hka)

/-- Conjugation action of `hadLayerMat J` on `siteX k`: maps `X_k ↦ Z_k` if `k ∈ J`, else `X_k`. -/
theorem hadLayerMat_conj_siteX {n : ℕ} (J : Finset (Fin n)) (k : Fin n) :
    hadLayerMat J * (siteX k).toMatrix * hadLayerMat J =
      if k ∈ J then (siteZ k).toMatrix else (siteX k).toMatrix := by
  by_cases hk : k ∈ J
  · simp only [hk, ↓reduceIte]
    have h := hadLayerMat_conj_siteZ J k
    simp only [hk, ↓reduceIte] at h
    rw [← h]
    simp only [Matrix.mul_assoc, hadLayerMat_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hadLayerMat_mul_self, Matrix.one_mul]
  · simp only [hk, ↓reduceIte]
    classical
    induction J using Finset.induction with
    | empty => simp [hadLayerMat_empty]
    | insert a t hat ih =>
      simp only [Finset.mem_insert, not_or] at hk
      rw [hadLayerMat_insert hat]
      calc (singleQubitMat a hadamard2.1 * hadLayerMat t) * (siteX k).toMatrix *
              (singleQubitMat a hadamard2.1 * hadLayerMat t)
          = (singleQubitMat a hadamard2.1 * hadLayerMat t) * (siteX k).toMatrix *
              (hadLayerMat t * singleQubitMat a hadamard2.1) := by
            rw [hadamard_single_comm_hadLayer hat]
        _ = singleQubitMat a hadamard2.1 *
              (hadLayerMat t * (siteX k).toMatrix * hadLayerMat t) *
              singleQubitMat a hadamard2.1 := by simp only [Matrix.mul_assoc]
        _ = singleQubitMat a hadamard2.1 * (siteX k).toMatrix *
              singleQubitMat a hadamard2.1 := by rw [ih hk.2]
        _ = (siteX k).toMatrix := hadamard_single_conj_siteX_ne (Ne.symm hk.1)

/-- Single-qubit Hadamard layer `H(J)` bundled as an element of `cliffordGroup n`. -/
noncomputable def hadLayerGate {n : ℕ} (J : Finset (Fin n)) : cliffordGroup n :=
  ⟨⟨hadLayerMat J, hadLayerMat_mem_unitaryGroup J⟩,
    mem_cliffordGroup_of_site_generators ⟨hadLayerMat J, hadLayerMat_mem_unitaryGroup J⟩
      (fun k ↦ by
        refine ⟨if k ∈ J then siteZ k else siteX k, ?_⟩
        change hadLayerMat J * (siteX k).toMatrix * (hadLayerMat J)ᴴ = _
        rw [hadLayerMat_conjTranspose, hadLayerMat_conj_siteX]
        split_ifs <;> rfl)
      (fun k ↦ by
        refine ⟨if k ∈ J then siteX k else siteZ k, ?_⟩
        change hadLayerMat J * (siteZ k).toMatrix * (hadLayerMat J)ᴴ = _
        rw [hadLayerMat_conjTranspose, hadLayerMat_conj_siteZ]
        split_ifs <;> rfl)⟩

/-- Underlying matrix of `hadLayerGate J` is `hadLayerMat J`. -/
@[simp]
theorem hadLayerGate_coe {n : ℕ} (J : Finset (Fin n)) :
    ((hadLayerGate J : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) =
      hadLayerMat J := by
  rfl

/-- `symplecticHom n (hadLayerGate J) = sympHadLayer J`. -/
theorem symplecticHom_hadLayerGate {n : ℕ} (J : Finset (Fin n)) :
    (symplecticHom n (hadLayerGate J) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympHadLayer J := by
  refine symplecticHom_eq_of_site_generators (hadLayerGate J) (sympHadLayer J) ?_ ?_
  · intro k
    have hconj : cliffordConjPauli (hadLayerGate J) (siteX k) =
        if k ∈ J then siteZ k else siteX k := by
      apply cliffordConjPauli_eq_of_conj
      change hadLayerMat J * (siteX k).toMatrix * (hadLayerMat J)ᴴ = _
      rw [hadLayerMat_conjTranspose, hadLayerMat_conj_siteX]
      split_ifs <;> rfl
    rw [hconj, Matrix.mulVec_single_one]
    ext r
    cases r with
    | inl i =>
      by_cases hk : k ∈ J <;> by_cases hik : i = k <;>
        simp [hk, hik, zmod2_add_self_sq]
    | inr i =>
      by_cases hk : k ∈ J <;> by_cases hik : i = k <;>
        simp [hk, hik]
  · intro k
    have hconj : cliffordConjPauli (hadLayerGate J) (siteZ k) =
        if k ∈ J then siteX k else siteZ k := by
      apply cliffordConjPauli_eq_of_conj
      change hadLayerMat J * (siteZ k).toMatrix * (hadLayerMat J)ᴴ = _
      rw [hadLayerMat_conjTranspose, hadLayerMat_conj_siteZ]
      split_ifs <;> rfl
    rw [hconj, Matrix.mulVec_single_one]
    ext r
    cases r with
    | inl i =>
      by_cases hk : k ∈ J <;> by_cases hik : i = k <;>
        simp [hk, hik]
    | inr i =>
      by_cases hk : k ∈ J <;> by_cases hik : i = k <;>
        simp [hk, hik, zmod2_add_self_sq]

/-- Single-qubit `π/4` `Z`-rotation `R_{Z_k}^{1/2} = exp(-i (π/4) Z_k)` (Eq. (7),
`main.tex:135`). -/
noncomputable def rotZHalfMat {n : ℕ} (k : Fin n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) • (siteZ k).toMatrix)

/-- Single-qubit `π/4` `X`-rotation `R_{X_k}^{1/2} = exp(-i (π/4) X_k)` (Eq. (7),
`main.tex:135`). -/
noncomputable def rotXHalfMat {n : ℕ} (k : Fin n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) • (siteX k).toMatrix)

/-- Diagonal expression for `rotZHalfMat k`. -/
theorem rotZHalfMat_eq_diagonal {n : ℕ} (k : Fin n) :
    rotZHalfMat k = Matrix.diagonal fun v : Fin n → ZMod 2 ↦
      Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (v k).val) := by
  rw [rotZHalfMat, siteZ_toMatrix_eq_diagonal, ← Matrix.diagonal_smul, exp_diagonal_complex]
  rfl

/-- `rotZHalfMat k` is literally the single-qubit tensor embedding of `rotZHalf2` on qubit `k`. -/
theorem rotZHalfMat_eq_singleQubit {n : ℕ} (k : Fin n) :
    rotZHalfMat k = singleQubitMat k rotZHalf2.1 := by
  rw [rotZHalfMat_eq_diagonal]
  ext u v
  simp only [Matrix.diagonal_apply, singleQubitMat, rotZHalf2, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp [zmodTwoToFinTwo]
  · by_cases hne : ∀ j : Fin n, j ≠ k → u j = v j
    · have hk : u k ≠ v k := fun h ↦ huv (funext fun j ↦ by
        by_cases hjk : j = k; · subst hjk; exact h
        · exact hne j hjk)
      have hfin : zmodTwoToFinTwo (u k) ≠ zmodTwoToFinTwo (v k) := fun h ↦ hk (by
        have := congrArg finTwoToZModTwo h; simpa using this)
      simp [huv, hfin]
    · simp [huv, hne]

/-- `rotXHalfMat k` is conjugate to `rotZHalfMat k` by `H^{⊗ n}`. -/
theorem rotXHalfMat_eq_had_conj {n : ℕ} (k : Fin n) :
    rotXHalfMat k = hadLayerMat Finset.univ * rotZHalfMat k * hadLayerMat Finset.univ := by
  have hu : IsUnit (hadLayerMat (Finset.univ : Finset (Fin n))) :=
    ⟨⟨hadLayerMat Finset.univ, hadLayerMat Finset.univ, hadLayerMat_mul_self _,
      hadLayerMat_mul_self _⟩, rfl⟩
  have hinv : (hadLayerMat (Finset.univ : Finset (Fin n)))⁻¹ = hadLayerMat Finset.univ :=
    Matrix.inv_eq_right_inv (hadLayerMat_mul_self _)
  calc rotXHalfMat k
      = NormedSpace.exp (hadLayerMat Finset.univ *
          (-(Complex.I * ((Real.pi : ℂ) / 4)) • (siteZ k).toMatrix) *
          (hadLayerMat Finset.univ)⁻¹) := by
        rw [rotXHalfMat, hinv, Matrix.mul_smul, Matrix.smul_mul, hadLayerMat_conj_siteZ]
        simp
    _ = hadLayerMat Finset.univ * rotZHalfMat k * (hadLayerMat Finset.univ)⁻¹ :=
        Matrix.exp_conj _ _ hu
    _ = hadLayerMat Finset.univ * rotZHalfMat k * hadLayerMat Finset.univ := by rw [hinv]

/-- `rotXHalfMat k` is literally the single-qubit tensor embedding of `rotXHalf2` on qubit `k`. -/
theorem rotXHalfMat_eq_singleQubit {n : ℕ} (k : Fin n) :
    rotXHalfMat k = singleQubitMat k rotXHalf2.1 := by
  have hU : rotXHalf2.1 = hadamard2.1 * rotZHalf2.1 * hadamard2.1 := rfl
  rw [hU, ← singleQubitMat_mul, ← singleQubitMat_mul, ← rotZHalfMat_eq_singleQubit]
  have hhad_split : hadLayerMat (Finset.univ : Finset (Fin n)) =
      singleQubitMat k hadamard2.1 * hadLayerMat (Finset.univ.erase k) := by
    have hins : insert k (Finset.univ.erase k) = (Finset.univ : Finset (Fin n)) :=
      Finset.insert_erase (Finset.mem_univ k)
    rw [← hins, hadLayerMat_insert (Finset.notMem_erase k Finset.univ), hins]
  have hcomm : hadLayerMat (Finset.univ.erase k) * rotZHalfMat k =
      rotZHalfMat k * hadLayerMat (Finset.univ.erase k) := by
    ext u v
    rw [rotZHalfMat_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hadLayerMat, Matrix.of_apply]
    split_ifs with h
    · have hk : u k = v k := h k (Finset.notMem_erase k Finset.univ)
      rw [hk, mul_comm]
    · simp
  rw [rotXHalfMat_eq_had_conj, hhad_split]
  calc (singleQubitMat k hadamard2.1 * hadLayerMat (Finset.univ.erase k)) * rotZHalfMat k *
          (singleQubitMat k hadamard2.1 * hadLayerMat (Finset.univ.erase k))
      = (singleQubitMat k hadamard2.1 * hadLayerMat (Finset.univ.erase k)) * rotZHalfMat k *
          (hadLayerMat (Finset.univ.erase k) * singleQubitMat k hadamard2.1) := by
        rw [hadamard_single_comm_hadLayer (Finset.notMem_erase k Finset.univ)]
    _ = singleQubitMat k hadamard2.1 *
          (hadLayerMat (Finset.univ.erase k) * rotZHalfMat k) *
          hadLayerMat (Finset.univ.erase k) * singleQubitMat k hadamard2.1 := by
        simp only [Matrix.mul_assoc]
    _ = singleQubitMat k hadamard2.1 * rotZHalfMat k *
          (hadLayerMat (Finset.univ.erase k) * hadLayerMat (Finset.univ.erase k)) *
          singleQubitMat k hadamard2.1 := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = singleQubitMat k hadamard2.1 * rotZHalfMat k * singleQubitMat k hadamard2.1 := by
        rw [hadLayerMat_mul_self, Matrix.mul_one]

/-- `rotZHalfMat k` is unitary. -/
theorem rotZHalfMat_mem_unitaryGroup {n : ℕ} (k : Fin n) :
    rotZHalfMat k ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [rotZHalfMat_eq_singleQubit]
  exact (singleQubitUnitary k rotZHalf2).2

private lemma rotZHalfMat_conj_siteX {n : ℕ} (k m : Fin n) :
    rotZHalfMat k * (siteX m).toMatrix * (rotZHalfMat k)ᴴ =
      (if m = k then siteY m else siteX m).toMatrix := by
  rw [rotZHalfMat_eq_diagonal]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte]
    have hY : siteY m = ⟨1, Pi.single m 1, Pi.single m 1⟩ := by ext <;> simp
    conv_rhs => rw [hY]
    exact diagonal_conj_siteX
      (fun v : Fin n → ZMod 2 ↦
        Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (v m).val))
      m 1 (Pi.single m 1) fun v ↦ by
      simp only [Pi.add_apply, Pi.single_eq_same, exp_neg_I_pi_div_four_ratio]
      have hval1 : (1 : ZMod 4).val = 1 := rfl
      rw [hval1, pow_one]
      congr 1
      rw [Finset.prod_eq_single m]
      · simp
      · intro q _ hqm; simp [Pi.single_eq_of_ne hqm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
  · simp only [hmk, ↓reduceIte]
    have hX : siteX m = ⟨0, Pi.single m 1, 0⟩ := by ext <;> simp
    conv_rhs => rw [hX]
    exact diagonal_conj_siteX
      (fun v : Fin n → ZMod 2 ↦
        Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (v k).val))
      m 0 0 fun v ↦ by
      simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hmk), add_zero, ZMod.val_zero,
        pow_zero, one_mul, Pi.zero_apply, zero_mul, Finset.prod_const_one]
      have hmem : Matrix.diagonal (fun w : Fin n → ZMod 2 ↦
          Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (w k).val)) ∈
          Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
        rw [← rotZHalfMat_eq_diagonal]; exact rotZHalfMat_mem_unitaryGroup k
      exact diagonal_mul_star_of_mem_unitaryGroup hmem v

private lemma rotZHalfMat_conj_siteZ {n : ℕ} (k m : Fin n) :
    rotZHalfMat k * (siteZ m).toMatrix * (rotZHalfMat k)ᴴ = (siteZ m).toMatrix := by
  rw [rotZHalfMat_eq_diagonal]
  have hmem : Matrix.diagonal (fun w : Fin n → ZMod 2 ↦
      Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)) * (-1 : ℂ) ^ (w k).val)) ∈
      Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
    rw [← rotZHalfMat_eq_diagonal]; exact rotZHalfMat_mem_unitaryGroup k
  exact diagonal_conj_siteZ _ (diagonal_mul_star_of_mem_unitaryGroup hmem) m

/-- `R_{Z_k}^{1/2}` as an element of `cliffordGroup n`. -/
noncomputable def rotZHalfGate {n : ℕ} (k : Fin n) : cliffordGroup n :=
  ⟨⟨rotZHalfMat k, rotZHalfMat_mem_unitaryGroup k⟩,
    mem_cliffordGroup_of_site_generators ⟨rotZHalfMat k, rotZHalfMat_mem_unitaryGroup k⟩
      (fun m ↦ ⟨if m = k then siteY m else siteX m, rotZHalfMat_conj_siteX k m⟩)
      (fun m ↦ ⟨siteZ m, rotZHalfMat_conj_siteZ k m⟩)⟩

/-- Underlying matrix of `rotZHalfGate k` is `rotZHalfMat k`. -/
@[simp]
theorem rotZHalfGate_coe {n : ℕ} (k : Fin n) :
    ((rotZHalfGate k : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) =
      rotZHalfMat k := by
  rfl

/-- `R_{X_k}^{1/2} = H^{⊗ n} R_{Z_k}^{1/2} H^{⊗ n}` as an element of `cliffordGroup n`. -/
noncomputable def rotXHalfGate {n : ℕ} (k : Fin n) : cliffordGroup n :=
  hadLayerGate Finset.univ * rotZHalfGate k * hadLayerGate Finset.univ

/-- Underlying matrix of `rotXHalfGate k` is `rotXHalfMat k`. -/
theorem rotXHalfGate_coe {n : ℕ} (k : Fin n) :
    ((rotXHalfGate k : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : Matrix _ _ ℂ) =
      rotXHalfMat k :=
  (rotXHalfMat_eq_had_conj k).symm

/-- **Eq. (7), first identity (`main.tex:137-140`)**:
`symplecticHom n (rotZHalfGate k) = sympZ (Matrix.single k k 1)`. -/
theorem symplecticHom_rotZHalfGate {n : ℕ} (k : Fin n) :
    (symplecticHom n (rotZHalfGate k) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympZ (Matrix.single k k 1) := by
  refine symplecticHom_eq_of_site_generators (rotZHalfGate k) (sympZ (Matrix.single k k 1)) ?_ ?_
  · intro m
    have hconj : cliffordConjPauli (rotZHalfGate k) (siteX m) =
        if m = k then siteY m else siteX m :=
      cliffordConjPauli_eq_of_conj (rotZHalfGate k) (rotZHalfMat_conj_siteX k m)
    rw [hconj, Matrix.mulVec_single_one]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte]
      ext r; cases r with
      | inl i =>
        by_cases him : i = m <;> simp [him]
      | inr i =>
        by_cases him : i = m
        · subst him; simp
        · simp [him, Ne.symm him]
    · simp only [hmk, ↓reduceIte]
      ext r; cases r with
      | inl i =>
        by_cases him : i = m <;> simp [him]
      | inr i =>
        simp [Ne.symm hmk]
  · intro m
    have hconj : cliffordConjPauli (rotZHalfGate k) (siteZ m) = siteZ m :=
      cliffordConjPauli_eq_of_conj (rotZHalfGate k) (rotZHalfMat_conj_siteZ k m)
    rw [hconj, Matrix.mulVec_single_one]
    ext r; cases r with
    | inl i => simp
    | inr i =>
      by_cases him : i = m <;> simp [him]

/-- **Eq. (7), second identity (`main.tex:141-145`)**:
`symplecticHom n (rotXHalfGate k) = sympX (Matrix.single k k 1)`. -/
theorem symplecticHom_rotXHalfGate {n : ℕ} (k : Fin n) :
    (symplecticHom n (rotXHalfGate k) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympX (Matrix.single k k 1) := by
  rw [rotXHalfGate, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    symplecticHom_hadLayerGate, symplecticHom_rotZHalfGate, sympHadLayer_univ_conj_sympZ]

/-- Helper: a `List.prod` of diagonal matrices equals the diagonal of the `List.prod` of entries. -/
theorem list_prod_diagonal {ι α : Type*} [Fintype α] [DecidableEq α]
    (L : List ι) (f : ι → α → ℂ) :
    (L.map fun a ↦ Matrix.diagonal (f a)).prod =
      Matrix.diagonal (fun v ↦ (L.map fun a ↦ f a v).prod) := by
  induction L with
  | nil => ext u v; simp [Matrix.diagonal_apply, Matrix.one_apply]
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    rfl

/-- Decomposition of `pauliLayerZMat μ` as a product of single-qubit `pauliZPhase2` gates. -/
theorem pauliLayerZMat_eq_list_prod {n : ℕ} (μ : Fin n → ZMod 2) :
    pauliLayerZMat μ =
      (((List.finRange n).filter (fun k ↦ μ k = 1)).map fun k ↦
        singleQubitMat k pauliZPhase2.1).prod := by
  have hsingle : ∀ k : Fin n,
      singleQubitMat k pauliZPhase2.1 =
        Matrix.diagonal fun v : Fin n → ZMod 2 ↦ Complex.I * (-1 : ℂ) ^ (v k).val := by
    intro k
    ext u v
    simp only [singleQubitMat, pauliZPhase2, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp [zmodTwoToFinTwo]
    · by_cases hne : ∀ j : Fin n, j ≠ k → u j = v j
      · have hk : u k ≠ v k := fun h ↦ huv (funext fun j ↦ by
          by_cases hjk : j = k; · subst hjk; exact h
          · exact hne j hjk)
        have hfin : zmodTwoToFinTwo (u k) ≠ zmodTwoToFinTwo (v k) := fun h ↦ hk (by
          have := congrArg finTwoToZModTwo h; simpa using this)
        simp [huv, hfin]
      · simp [huv, hne]
  simp_rw [hsingle]
  rw [list_prod_diagonal, pauliLayerZMat_eq_smul_pauliZ]
  ext u v
  simp only [Matrix.smul_apply, smul_eq_mul, PauliOp.toMatrix_apply, PauliOp.phase_pauliZ,
    PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, one_mul, add_zero,
    Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hnd : ((List.finRange n).filter (fun k ↦ μ k = 1)).Nodup :=
      (List.nodup_finRange n).filter _
    have hto : ((List.finRange n).filter (fun k ↦ μ k = 1)).toFinset =
        Finset.univ.filter (fun k : Fin n ↦ μ k = 1) := by
      ext k; simp
    rw [list_map_prod_eq_finset_prod _ hnd, hto, Finset.prod_mul_distrib, Finset.prod_const]
    have hsum : (∑ k : Fin n, (μ k).val) =
        (Finset.univ.filter (fun k : Fin n ↦ μ k = 1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases zmod2_cases_sq (μ k) with h | h <;> simp [h, ZMod.val_one]
    rw [hsum]
    congr 1
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rcases zmod2_cases_sq (μ k) with h | h <;> simp [h]
  · simp [huv]

/-- `pauliLayerXMat η` is conjugate to `pauliLayerZMat η` by `H^{⊗ n}`. -/
theorem pauliLayerXMat_eq_had_conj {n : ℕ} (η : Fin n → ZMod 2) :
    pauliLayerXMat η = hadLayerMat Finset.univ * pauliLayerZMat η * hadLayerMat Finset.univ := by
  rw [pauliLayerXMat_eq_smul_pauliX, pauliLayerZMat_eq_smul_pauliZ, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  have hconj : ∀ s : Finset (Fin n),
      hadLayerMat Finset.univ * (PauliOp.pauliZ fun k ↦ if k ∈ s then η k else 0).toMatrix *
        hadLayerMat Finset.univ = (PauliOp.pauliX fun k ↦ if k ∈ s then η k else 0).toMatrix := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun k : Fin n ↦ if k ∈ (∅ : Finset (Fin n)) then η k else 0) = 0 := by
        ext k; simp
      rw [h0, PauliOp.pauliZ_zero, PauliOp.pauliX_zero, PauliOp.toMatrix_one, Matrix.mul_one,
        hadLayerMat_mul_self]
    | insert a t hat ih =>
      have hsplit : (fun k : Fin n ↦ if k ∈ insert a t then η k else 0) =
          (if η a = 1 then Pi.single a (1 : ZMod 2) else 0) +
            (fun k ↦ if k ∈ t then η k else 0) := by
        ext k
        simp only [Pi.add_apply, Finset.mem_insert]
        by_cases hka : k = a
        · subst hka; rcases zmod2_cases_sq (η k) with h | h <;> simp [hat, h]
        · by_cases ha1 : η a = 1 <;> simp [hka, ha1]
      rw [hsplit, ← PauliOp.pauliZ_mul_pauliZ, ← PauliOp.pauliX_mul_pauliX,
        PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
      calc hadLayerMat Finset.univ *
              ((PauliOp.pauliZ (if η a = 1 then Pi.single a 1 else 0)).toMatrix *
                (PauliOp.pauliZ fun k ↦ if k ∈ t then η k else 0).toMatrix) *
              hadLayerMat Finset.univ
          = (hadLayerMat Finset.univ *
              (PauliOp.pauliZ (if η a = 1 then Pi.single a 1 else 0)).toMatrix *
              hadLayerMat Finset.univ) *
            (hadLayerMat Finset.univ *
              (PauliOp.pauliZ fun k ↦ if k ∈ t then η k else 0).toMatrix *
              hadLayerMat Finset.univ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (hadLayerMat Finset.univ) (hadLayerMat Finset.univ),
              hadLayerMat_mul_self, Matrix.one_mul]
        _ = (PauliOp.pauliX (if η a = 1 then Pi.single a 1 else 0)).toMatrix *
              (PauliOp.pauliX fun k ↦ if k ∈ t then η k else 0).toMatrix := by
            rw [ih]
            congr 1
            split_ifs
            · have hZ : PauliOp.pauliZ (Pi.single a 1) = siteZ a := by ext <;> simp
              have hX : PauliOp.pauliX (Pi.single a 1) = siteX a := by ext <;> simp
              rw [hZ, hX, hadLayerMat_conj_siteZ]
              simp
            · rw [PauliOp.pauliZ_zero, PauliOp.pauliX_zero, PauliOp.toMatrix_one, Matrix.mul_one,
                hadLayerMat_mul_self]
  simpa using (hconj Finset.univ).symm

end Papers.arxiv_2510_13761
