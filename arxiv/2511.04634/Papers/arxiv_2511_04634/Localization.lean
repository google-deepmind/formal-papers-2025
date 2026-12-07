module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Okada, Kenta Kasai, "Random
   Construction of Quantum LDPC Codes", arXiv:2511.04634 (v2), https://arxiv.org/abs/2511.04634.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExpanderCode.TannerGraph
public import PaperLib.InformationTheory.QuantumCode.CSS
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Violation Localization and Signed-Balance Weight Preservation

Formalizes Sections II-C and II-D of Okada and Kasai,
*Random Construction of Quantum LDPC Codes* (`arXiv:2511.04634v2`).

## Main declarations

* `Papers.arxiv_2511_04634.violatedRows`, `Papers.arxiv_2511_04634.affectedCols`,
  `Papers.arxiv_2511_04634.affectedChecks`, `Papers.arxiv_2511_04634.SupportedOn`:
  index sets `I`, `J`, `K` localizing orthogonality violations after a perturbation.
* `Papers.arxiv_2511_04634.isCSSPair_add_iff_submatrix_eq`: exact equivalence between global
  CSS orthogonality `HX' * (HZ + Δ)ᵀ = 0` and the localized `K × I` matrix equation
  `(HX')_{K,J} * (Δ_{I,J})ᵀ = (HX' * HZᵀ)_{K,I}` for `Δ` supported on `I × J`.
* `Papers.arxiv_2511_04634.signedBalanceTerm`,
  `Papers.arxiv_2511_04634.rowSignedBalance`,
  `Papers.arxiv_2511_04634.colSignedBalance`: signed-balance sums and equivalence with equal
  `1 → 0` and `0 → 1` flip counts and exact row/column Hamming weight preservation.

## Source correspondence

* `main.tex` (`arXiv:2511.04634v2`), Section II-C:
  `violatedRows`, `affectedCols`, `affectedChecks`, `isCSSPair_add_iff_submatrix_eq`.
* `main.tex` (`arXiv:2511.04634v2`), Section II-D:
  `signedBalanceTerm`, `rowSignedBalance`, `colSignedBalance`,
  `rowSignedBalance_eq_zero_iff_card_flips`, `hammingNorm_row_add_iff_rowSignedBalance`,
  `hammingNorm_col_add_iff_colSignedBalance`.

## Formalization Notes

None in Sections II-C and II-D.
-/

public section

namespace Papers.arxiv_2511_04634

open Finset Matrix PaperLib TauCeti

/-! ### 1. Violation Localization Index Sets and Submatrix Reduction (Section II-C) -/

section Localization

variable {rX rZ ι : Type*}

/-- Index set `I = {i | (HX' * HZᵀ)_{*, i} ≠ 0}` of `HZ` rows whose orthogonality with `HX'`
is violated. -/
def violatedRows [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) : Finset rZ :=
  Finset.univ.filter fun i ↦ ∃ k : rX, (HX' * HZᵀ) k i ≠ 0

theorem violatedRows_def [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    violatedRows HX' HZ = Finset.univ.filter fun i ↦ ∃ k : rX, (HX' * HZᵀ) k i ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_violatedRows [Fintype rX] [Fintype ι] [Fintype rZ]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} {i : rZ} :
    i ∈ violatedRows HX' HZ ↔ ∃ k : rX, (HX' * HZᵀ) k i ≠ 0 := by
  simp [violatedRows]

theorem notMem_violatedRows_iff [Fintype rX] [Fintype ι] [Fintype rZ]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} {i : rZ} :
    i ∉ violatedRows HX' HZ ↔ ∀ k : rX, (HX' * HZᵀ) k i = 0 := by
  simp

/-- Index set `J = {j | (HZ)_{I, j} ≠ 0}` of qubit columns incident to violated rows `I`. -/
def affectedCols [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) : Finset ι :=
  Matrix.checkSetNeighbors HZ (violatedRows HX' HZ)

theorem affectedCols_def [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    affectedCols HX' HZ = Matrix.checkSetNeighbors HZ (violatedRows HX' HZ) := by
  rfl

@[simp, grind =]
theorem mem_affectedCols [Fintype rX] [Fintype ι] [Fintype rZ]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} {j : ι} :
    j ∈ affectedCols HX' HZ ↔ ∃ i ∈ violatedRows HX' HZ, HZ i j ≠ 0 := by
  simp [affectedCols, Matrix.checkSetNeighbors_def, Finset.card_pos, Finset.Nonempty]

/-- Index set `K = {k | (HX')_{k, J} ≠ 0}` of `HX'` rows incident to affected columns `J`. -/
def affectedChecks [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) : Finset rX :=
  Matrix.tannerNeighbors HX' (affectedCols HX' HZ)

theorem affectedChecks_def [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    affectedChecks HX' HZ = Matrix.tannerNeighbors HX' (affectedCols HX' HZ) := by
  rfl

@[simp, grind =]
theorem mem_affectedChecks [Fintype rX] [Fintype ι] [Fintype rZ]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} {k : rX} :
    k ∈ affectedChecks HX' HZ ↔ ∃ j ∈ affectedCols HX' HZ, HX' k j ≠ 0 := by
  simp [affectedChecks, Matrix.tannerNeighbors_def, Finset.card_pos, Finset.Nonempty]

/-- Support containment predicate: every nonzero entry of `Δ` lies in `I × J`. -/
def SupportedOn (Δ : Matrix rZ ι (ZMod 2)) (I : Finset rZ) (J : Finset ι) : Prop :=
  ∀ i j, Δ i j ≠ 0 → i ∈ I ∧ j ∈ J

theorem supportedOn_def (Δ : Matrix rZ ι (ZMod 2)) (I : Finset rZ) (J : Finset ι) :
    SupportedOn Δ I J = ∀ i j, Δ i j ≠ 0 → i ∈ I ∧ j ∈ J := by
  rfl

@[simp, grind =]
theorem supportedOn_iff {Δ : Matrix rZ ι (ZMod 2)} {I : Finset rZ} {J : Finset ι} :
    SupportedOn Δ I J ↔ ∀ i j, Δ i j ≠ 0 → i ∈ I ∧ j ∈ J := by
  rfl

theorem SupportedOn.eq_zero_of_notMem_left {Δ : Matrix rZ ι (ZMod 2)}
    {I : Finset rZ} {J : Finset ι} (h : SupportedOn Δ I J) {i : rZ} (hi : i ∉ I) (j : ι) :
    Δ i j = 0 :=
  by_contra fun hne ↦ hi (h i j hne).1

theorem SupportedOn.eq_zero_of_notMem_right {Δ : Matrix rZ ι (ZMod 2)}
    {I : Finset rZ} {J : Finset ι} (h : SupportedOn Δ I J) (i : rZ) {j : ι} (hj : j ∉ J) :
    Δ i j = 0 :=
  by_contra fun hne ↦ hj (h i j hne).2

/-- Zero-extension of a local submatrix `Δ_IJ : Matrix I J (ZMod 2)` to `Matrix rZ ι (ZMod 2)`. -/
def extendSubmatrix [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} (Δ_IJ : Matrix I J (ZMod 2)) : Matrix rZ ι (ZMod 2) :=
  Matrix.of fun i j ↦
    if hi : i ∈ I then (if hj : j ∈ J then Δ_IJ ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0

theorem extendSubmatrix_def [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} (Δ_IJ : Matrix I J (ZMod 2)) :
    extendSubmatrix Δ_IJ = Matrix.of fun i j ↦
      if hi : i ∈ I then (if hj : j ∈ J then Δ_IJ ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0 := by
  rfl

@[simp] theorem extendSubmatrix_apply_mem [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} (Δ_IJ : Matrix I J (ZMod 2))
    {i : rZ} (hi : i ∈ I) {j : ι} (hj : j ∈ J) :
    extendSubmatrix Δ_IJ i j = Δ_IJ ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [extendSubmatrix, hi, hj]

@[simp] theorem extendSubmatrix_apply_notMem_left [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} (Δ_IJ : Matrix I J (ZMod 2))
    {i : rZ} (hi : i ∉ I) (j : ι) :
    extendSubmatrix Δ_IJ i j = 0 := by
  simp [extendSubmatrix, hi]

@[simp] theorem extendSubmatrix_apply_notMem_right [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} (Δ_IJ : Matrix I J (ZMod 2))
    (i : rZ) {j : ι} (hj : j ∉ J) :
    extendSubmatrix Δ_IJ i j = 0 := by
  simp [extendSubmatrix, hj]

theorem supportedOn_extendSubmatrix [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} (Δ_IJ : Matrix I J (ZMod 2)) :
    SupportedOn (extendSubmatrix Δ_IJ) I J := by
  intro i j hne
  by_contra hnot
  have hzero : extendSubmatrix Δ_IJ i j = 0 := by
    by_cases hi : i ∈ I
    · have hj : j ∉ J := fun hj ↦ hnot ⟨hi, hj⟩
      exact extendSubmatrix_apply_notMem_right Δ_IJ i hj
    · exact extendSubmatrix_apply_notMem_left Δ_IJ hi j
  exact hne hzero

@[simp] theorem submatrix_extendSubmatrix [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} (Δ_IJ : Matrix I J (ZMod 2)) :
    (extendSubmatrix Δ_IJ).submatrix (Subtype.val : I → rZ) (Subtype.val : J → ι) = Δ_IJ := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp [Matrix.submatrix_apply, hi, hj]

theorem extendSubmatrix_submatrix [DecidableEq rZ] [DecidableEq ι]
    {I : Finset rZ} {J : Finset ι} {Δ : Matrix rZ ι (ZMod 2)} (hsupp : SupportedOn Δ I J) :
    extendSubmatrix (Δ.submatrix (Subtype.val : I → rZ) (Subtype.val : J → ι)) = Δ := by
  ext i j
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ J
    · simp [hi, hj]
    · simp [hi, hj, (hsupp.eq_zero_of_notMem_right i hj).symm]
  · simp [hi, (hsupp.eq_zero_of_notMem_left hi j).symm]

private theorem mul_transpose_eq_zero_of_notMem_I [Fintype rX] [Fintype ι] [Fintype rZ]
    {HX' : Matrix rX ι (ZMod 2)} {HZ Δ : Matrix rZ ι (ZMod 2)}
    (hsupp : SupportedOn Δ (violatedRows HX' HZ) (affectedCols HX' HZ))
    (k : rX) {i : rZ} (hi : i ∉ violatedRows HX' HZ) :
    (HX' * Δᵀ) k i = (HX' * HZᵀ) k i := by
  rw [notMem_violatedRows_iff.mp hi k, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Matrix.transpose_apply, hsupp.eq_zero_of_notMem_left hi j, mul_zero]

private theorem mul_transpose_eq_zero_of_notMem_K [Fintype rX] [Fintype ι] [Fintype rZ]
    {HX' : Matrix rX ι (ZMod 2)} {HZ Δ : Matrix rZ ι (ZMod 2)}
    (hsupp : SupportedOn Δ (violatedRows HX' HZ) (affectedCols HX' HZ))
    {k : rX} (hk : k ∉ affectedChecks HX' HZ) {i : rZ} (hi : i ∈ violatedRows HX' HZ) :
    (HX' * Δᵀ) k i = (HX' * HZᵀ) k i := by
  have hkJ : ∀ j ∈ affectedCols HX' HZ, HX' k j = 0 := fun j hj ↦
    by_contra fun hne ↦ hk (mem_affectedChecks.mpr ⟨j, hj, hne⟩)
  have h1 : (HX' * Δᵀ) k i = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j ∈ affectedCols HX' HZ
      · rw [hkJ j hj, zero_mul]
      · rw [Matrix.transpose_apply, hsupp.eq_zero_of_notMem_right i hj, mul_zero]
  have h2 : (HX' * HZᵀ) k i = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j ∈ affectedCols HX' HZ
      · rw [hkJ j hj, zero_mul]
      · have hZ : HZ i j = 0 := by_contra fun hne ↦ hj (mem_affectedCols.mpr ⟨i, hi, hne⟩)
        rw [Matrix.transpose_apply, hZ, mul_zero]
  exact h1.trans h2.symm

private theorem mul_transpose_apply_mem_KI [Fintype rX] [Fintype ι] [Fintype rZ]
    {HX' : Matrix rX ι (ZMod 2)} {HZ Δ : Matrix rZ ι (ZMod 2)}
    (hsupp : SupportedOn Δ (violatedRows HX' HZ) (affectedCols HX' HZ))
    (k : affectedChecks HX' HZ) (i : violatedRows HX' HZ) :
    (HX' * Δᵀ) k.1 i.1 =
      ((HX'.submatrix (Subtype.val : affectedChecks HX' HZ → rX)
          (Subtype.val : affectedCols HX' HZ → ι)) *
        (Δ.submatrix (Subtype.val : violatedRows HX' HZ → rZ)
          (Subtype.val : affectedCols HX' HZ → ι))ᵀ) k i := by
  classical
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsub : (∑ j : ι, HX' k.1 j * Δᵀ j i.1) =
      ∑ j ∈ affectedCols HX' HZ, HX' k.1 j * Δᵀ j i.1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [Matrix.transpose_apply, hsupp.eq_zero_of_notMem_right i.1 hj, mul_zero]
  rw [hsub, ← Finset.sum_coe_sort (affectedCols HX' HZ)]
  rfl

/-- **Violation Localization Theorem (Section II-C)**: For any perturbation `Δ` supported on
`I × J`, restoring CSS orthogonality `HX' * (HZ + Δ)ᵀ = 0` over `ZMod 2` is equivalent to the
localized `K × I` matrix equation `(HX')_{K,J} * (Δ_{I,J})ᵀ = (HX' * HZᵀ)_{K,I}`. -/
theorem isCSSPair_add_iff_submatrix_eq [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ Δ : Matrix rZ ι (ZMod 2))
    (hsupp : SupportedOn Δ (violatedRows HX' HZ) (affectedCols HX' HZ)) :
    IsCSSPair HX' (HZ + Δ) ↔
      (HX'.submatrix (Subtype.val : affectedChecks HX' HZ → rX)
          (Subtype.val : affectedCols HX' HZ → ι)) *
        (Δ.submatrix (Subtype.val : violatedRows HX' HZ → rZ)
          (Subtype.val : affectedCols HX' HZ → ι))ᵀ =
      (HX' * HZᵀ).submatrix (Subtype.val : affectedChecks HX' HZ → rX)
        (Subtype.val : violatedRows HX' HZ → rZ) := by
  have hchar : ∀ A B : Matrix rX rZ (ZMod 2), A + B = 0 ↔ A = B := by
    intro A B
    constructor
    · intro h
      ext k i
      have hk := congrArg (fun M ↦ M k i) h
      simp only [Matrix.add_apply, Matrix.zero_apply] at hk
      exact CharTwo.add_eq_zero.mp hk
    · intro h
      subst h
      ext k i
      simp [CharTwo.add_self_eq_zero]
  rw [isCSSPair_def, Matrix.transpose_add, Matrix.mul_add, hchar, eq_comm]
  constructor
  · intro h
    ext k i
    rw [Matrix.submatrix_apply, ← mul_transpose_apply_mem_KI hsupp k i]
    exact congrArg (fun M ↦ M k.1 i.1) h
  · intro h
    ext k i
    by_cases hi : i ∈ violatedRows HX' HZ
    · by_cases hk : k ∈ affectedChecks HX' HZ
      · have hk' := congrArg (fun M ↦ M ⟨k, hk⟩ ⟨i, hi⟩) h
        rw [Matrix.submatrix_apply, ← mul_transpose_apply_mem_KI hsupp ⟨k, hk⟩ ⟨i, hi⟩] at hk'
        exact hk'
      · exact mul_transpose_eq_zero_of_notMem_K hsupp hk hi
    · exact mul_transpose_eq_zero_of_notMem_I hsupp k hi

/-- Localized orthogonality equivalence formulated directly for a `Matrix I J (ZMod 2)` block
`Δ_IJ` zero-extended via `extendSubmatrix`. -/
theorem isCSSPair_add_extendSubmatrix_iff [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (Δ_IJ : Matrix (violatedRows HX' HZ) (affectedCols HX' HZ) (ZMod 2)) :
    IsCSSPair HX' (HZ + extendSubmatrix Δ_IJ) ↔
      (HX'.submatrix (Subtype.val : affectedChecks HX' HZ → rX)
          (Subtype.val : affectedCols HX' HZ → ι)) * Δ_IJᵀ =
      (HX' * HZᵀ).submatrix (Subtype.val : affectedChecks HX' HZ → rX)
        (Subtype.val : violatedRows HX' HZ → rZ) := by
  have heq := isCSSPair_add_iff_submatrix_eq HX' HZ (extendSubmatrix Δ_IJ)
    (supportedOn_extendSubmatrix Δ_IJ)
  rwa [submatrix_extendSubmatrix] at heq

end Localization

/-! ### 2. Signed-Balance Weight-Preservation Constraints (Section II-D) -/

section SignedBalance

variable {rZ ι : Type*}

/-- Entrywise signed weight change `δ * (1 - 2 * h)` in `ℤ` induced by toggling `h : ZMod 2` by
`δ : ZMod 2`. -/
def signedBalanceTerm (h δ : ZMod 2) : ℤ :=
  (δ.val : ℤ) * (1 - 2 * (h.val : ℤ))

theorem signedBalanceTerm_def (h δ : ZMod 2) :
    signedBalanceTerm h δ = (δ.val : ℤ) * (1 - 2 * (h.val : ℤ)) := by
  rfl

@[simp] theorem signedBalanceTerm_zero_right (h : ZMod 2) :
    signedBalanceTerm h 0 = 0 := by
  simp [signedBalanceTerm]

theorem val_add_sub_val_eq_signedBalanceTerm (h δ : ZMod 2) :
    ((h + δ).val : ℤ) - (h.val : ℤ) = signedBalanceTerm h δ := by
  fin_cases h <;> fin_cases δ <;> decide

/-- Row signed-balance sum `∑ j ∈ J, Δ_{i,j} (1 - 2 H_{Z,i,j})`. -/
def rowSignedBalance (HZ Δ : Matrix rZ ι (ZMod 2)) (J : Finset ι) (i : rZ) : ℤ :=
  ∑ j ∈ J, signedBalanceTerm (HZ i j) (Δ i j)

theorem rowSignedBalance_def (HZ Δ : Matrix rZ ι (ZMod 2)) (J : Finset ι) (i : rZ) :
    rowSignedBalance HZ Δ J i = ∑ j ∈ J, signedBalanceTerm (HZ i j) (Δ i j) := by
  rfl

/-- Column signed-balance sum `∑ i ∈ I, Δ_{i,j} (1 - 2 H_{Z,i,j})`. -/
def colSignedBalance (HZ Δ : Matrix rZ ι (ZMod 2)) (I : Finset rZ) (j : ι) : ℤ :=
  ∑ i ∈ I, signedBalanceTerm (HZ i j) (Δ i j)

theorem colSignedBalance_def (HZ Δ : Matrix rZ ι (ZMod 2)) (I : Finset rZ) (j : ι) :
    colSignedBalance HZ Δ I j = ∑ i ∈ I, signedBalanceTerm (HZ i j) (Δ i j) := by
  rfl

theorem rowSignedBalance_eq_sub_cards (HZ Δ : Matrix rZ ι (ZMod 2)) (J : Finset ι) (i : rZ) :
    rowSignedBalance HZ Δ J i =
      ((J.filter fun j ↦ HZ i j = 0 ∧ Δ i j = 1).card : ℤ) -
        ((J.filter fun j ↦ HZ i j = 1 ∧ Δ i j = 1).card : ℤ) := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hterm : ∀ j : ι, signedBalanceTerm (HZ i j) (Δ i j) =
      (if HZ i j = 0 ∧ Δ i j = 1 then (1 : ℤ) else 0) -
        (if HZ i j = 1 ∧ Δ i j = 1 then 1 else 0) := by
    intro j
    rcases hz2 (HZ i j) with hZ | hZ <;> rcases hz2 (Δ i j) with hD | hD <;>
      simp [signedBalanceTerm, hZ, hD, (by decide : (1 : ZMod 2).val = 1)]
  simp_rw [rowSignedBalance, hterm, Finset.sum_sub_distrib, Finset.sum_boole]

/-- Row signed balance vanishes iff the number of `0 → 1` flips equals the number of `1 → 0`
flips in row `i` over `J`. -/
theorem rowSignedBalance_eq_zero_iff_card_flips (HZ Δ : Matrix rZ ι (ZMod 2))
    (J : Finset ι) (i : rZ) :
    rowSignedBalance HZ Δ J i = 0 ↔
      (J.filter fun j ↦ HZ i j = 0 ∧ Δ i j = 1).card =
        (J.filter fun j ↦ HZ i j = 1 ∧ Δ i j = 1).card := by
  rw [rowSignedBalance_eq_sub_cards, sub_eq_zero]
  exact Int.ofNat_inj

theorem colSignedBalance_eq_sub_cards (HZ Δ : Matrix rZ ι (ZMod 2)) (I : Finset rZ) (j : ι) :
    colSignedBalance HZ Δ I j =
      ((I.filter fun i ↦ HZ i j = 0 ∧ Δ i j = 1).card : ℤ) -
        ((I.filter fun i ↦ HZ i j = 1 ∧ Δ i j = 1).card : ℤ) := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hterm : ∀ i : rZ, signedBalanceTerm (HZ i j) (Δ i j) =
      (if HZ i j = 0 ∧ Δ i j = 1 then (1 : ℤ) else 0) -
        (if HZ i j = 1 ∧ Δ i j = 1 then 1 else 0) := by
    intro i
    rcases hz2 (HZ i j) with hZ | hZ <;> rcases hz2 (Δ i j) with hD | hD <;>
      simp [signedBalanceTerm, hZ, hD, (by decide : (1 : ZMod 2).val = 1)]
  simp_rw [colSignedBalance, hterm, Finset.sum_sub_distrib, Finset.sum_boole]

/-- Column signed balance vanishes iff the number of `0 → 1` flips equals the number of `1 → 0`
flips in column `j` over `I`. -/
theorem colSignedBalance_eq_zero_iff_card_flips (HZ Δ : Matrix rZ ι (ZMod 2))
    (I : Finset rZ) (j : ι) :
    colSignedBalance HZ Δ I j = 0 ↔
      (I.filter fun i ↦ HZ i j = 0 ∧ Δ i j = 1).card =
        (I.filter fun i ↦ HZ i j = 1 ∧ Δ i j = 1).card := by
  rw [colSignedBalance_eq_sub_cards, sub_eq_zero]
  exact Int.ofNat_inj

theorem hammingNorm_row_add_sub_eq_rowSignedBalance [Fintype ι]
    (HZ : Matrix rZ ι (ZMod 2)) {Δ : Matrix rZ ι (ZMod 2)} {I : Finset rZ} {J : Finset ι}
    (hsupp : SupportedOn Δ I J) (i : rZ) :
    (hammingNorm ((HZ + Δ).row i) : ℤ) - (hammingNorm (HZ.row i) : ℤ) =
      rowSignedBalance HZ Δ J i := by
  rw [← TauCeti.sum_val_eq_hammingNorm ((HZ + Δ).row i),
    ← TauCeti.sum_val_eq_hammingNorm (HZ.row i)]
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp only [Matrix.row_apply, Matrix.add_apply, val_add_sub_val_eq_signedBalanceTerm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [hsupp.eq_zero_of_notMem_right i hj, signedBalanceTerm_zero_right]

theorem hammingNorm_row_add_eq_of_notMem [Fintype ι]
    {HZ Δ : Matrix rZ ι (ZMod 2)} {I : Finset rZ} {J : Finset ι}
    (hsupp : SupportedOn Δ I J) {i : rZ} (hi : i ∉ I) :
    hammingNorm ((HZ + Δ).row i) = hammingNorm (HZ.row i) := by
  have hrow : (HZ + Δ).row i = HZ.row i := funext fun j ↦ by
    simp [Matrix.row_apply, hsupp.eq_zero_of_notMem_left hi j]
  rw [hrow]

/-- For `Δ` supported on `I × J`, every row weight of `HZ + Δ` equals the corresponding row
weight of `HZ` iff the row signed-balance constraints vanish for all `i ∈ I`. -/
theorem hammingNorm_row_add_iff_rowSignedBalance [Fintype ι]
    {HZ Δ : Matrix rZ ι (ZMod 2)} {I : Finset rZ} {J : Finset ι}
    (hsupp : SupportedOn Δ I J) :
    (∀ i : rZ, hammingNorm ((HZ + Δ).row i) = hammingNorm (HZ.row i)) ↔
      ∀ i ∈ I, rowSignedBalance HZ Δ J i = 0 := by
  constructor
  · intro h i _hi
    rw [← hammingNorm_row_add_sub_eq_rowSignedBalance HZ hsupp i, h i, sub_self]
  · intro h i
    by_cases hi : i ∈ I
    · have hsub := hammingNorm_row_add_sub_eq_rowSignedBalance HZ hsupp i
      rw [h i hi, sub_eq_zero] at hsub
      exact Int.ofNat.inj hsub
    · exact hammingNorm_row_add_eq_of_notMem hsupp hi

theorem hammingNorm_col_add_sub_eq_colSignedBalance [Fintype rZ]
    (HZ : Matrix rZ ι (ZMod 2)) {Δ : Matrix rZ ι (ZMod 2)} {I : Finset rZ} {J : Finset ι}
    (hsupp : SupportedOn Δ I J) (j : ι) :
    (hammingNorm ((HZ + Δ).col j) : ℤ) - (hammingNorm (HZ.col j) : ℤ) =
      colSignedBalance HZ Δ I j := by
  have hsuppT : SupportedOn Δᵀ J I := fun j' i' hne ↦ ⟨(hsupp i' j' hne).2, (hsupp i' j' hne).1⟩
  have h := hammingNorm_row_add_sub_eq_rowSignedBalance HZᵀ hsuppT j
  rw [← Matrix.transpose_add] at h
  simpa only [colSignedBalance_def, rowSignedBalance_def, Matrix.row, Matrix.col,
    Matrix.transpose_apply] using h

theorem hammingNorm_col_add_eq_of_notMem [Fintype rZ]
    {HZ Δ : Matrix rZ ι (ZMod 2)} {I : Finset rZ} {J : Finset ι}
    (hsupp : SupportedOn Δ I J) {j : ι} (hj : j ∉ J) :
    hammingNorm ((HZ + Δ).col j) = hammingNorm (HZ.col j) := by
  have hcol : (HZ + Δ).col j = HZ.col j := funext fun i ↦ by
    simp [Matrix.col_apply, hsupp.eq_zero_of_notMem_right i hj]
  rw [hcol]

/-- For `Δ` supported on `I × J`, every column weight of `HZ + Δ` equals the corresponding
column weight of `HZ` iff the column signed-balance constraints vanish for all `j ∈ J`. -/
theorem hammingNorm_col_add_iff_colSignedBalance [Fintype rZ]
    {HZ Δ : Matrix rZ ι (ZMod 2)} {I : Finset rZ} {J : Finset ι}
    (hsupp : SupportedOn Δ I J) :
    (∀ j : ι, hammingNorm ((HZ + Δ).col j) = hammingNorm (HZ.col j)) ↔
      ∀ j ∈ J, colSignedBalance HZ Δ I j = 0 := by
  constructor
  · intro h j _hj
    rw [← hammingNorm_col_add_sub_eq_colSignedBalance HZ hsupp j, h j, sub_self]
  · intro h j
    by_cases hj : j ∈ J
    · have hsub := hammingNorm_col_add_sub_eq_colSignedBalance HZ hsupp j
      rw [h j hj, sub_eq_zero] at hsub
      exact Int.ofNat.inj hsub
    · exact hammingNorm_col_add_eq_of_notMem hsupp hj

end SignedBalance

end Papers.arxiv_2511_04634
