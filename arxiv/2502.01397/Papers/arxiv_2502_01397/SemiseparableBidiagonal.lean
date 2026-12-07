module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ekaterina Muravleva,
   Ivan Oseledets, "Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations",
   arXiv:2502.01397 (v1), https://arxiv.org/abs/2502.01397. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bidirectional Characterization of Bidiagonal Matrices and Rank-1 Semiseparable Inverses

Formalizes Section 5.1 (`gnn_benchmark.tex:336–338`) of Trifonov, Muravleva, and Oseledets
(`arXiv:2502.01397v3`):
1. Given vectors `u, v : Fin n → ℝ` with `uᵢ vᵢ ≠ 0` for all `i`, the upper-triangular rank-1
   semiseparable matrix `M_{ij} = uᵢ vⱼ` (`i ≤ j`, `0` for `j < i`) is invertible and its
   inverse `M⁻¹` is upper bidiagonal with diagonal `(uᵢ vᵢ)⁻¹` and superdiagonal `-(uₖ v_{k+1})⁻¹`.
2. Conversely, any nonsingular upper bidiagonal matrix `U` with nonzero superdiagonal entries has
   upper-triangular rank-1 semiseparable inverse `U⁻¹_{ij} = uᵢ vⱼ` (`i ≤ j`).
3. By transposition, the exact analogous bidirectional equivalence holds between lower bidiagonal
   matrices and lower-triangular rank-1 semiseparable matrices `M_{ij} = uᵢ vⱼ` (`j ≤ i`).

## Main declarations

* `Papers.arxiv_2502_01397.upperRankOneSemiseparable`,
  `Papers.arxiv_2502_01397.IsUpperRankOneSemiseparable`: upper-triangular rank-1 semiseparable
  matrices `M_{ij} = uᵢ vⱼ` for `i ≤ j`.
* `Papers.arxiv_2502_01397.lowerRankOneSemiseparable`,
  `Papers.arxiv_2502_01397.IsLowerRankOneSemiseparable`: lower-triangular rank-1 semiseparable
  matrices `M_{ij} = uᵢ vⱼ` for `j ≤ i`.
* `Papers.arxiv_2502_01397.upperRankOneSemiseparable_inv_isUpperBidiagonal`,
  `Papers.arxiv_2502_01397.upperBidiagonal_inv_isUpperRankOneSemiseparable`: bidirectional
  characterization in the upper-triangular orientation (`i ≤ j`).
* `Papers.arxiv_2502_01397.lowerRankOneSemiseparable_inv_isLowerBidiagonal`,
  `Papers.arxiv_2502_01397.lowerBidiagonal_inv_isLowerRankOneSemiseparable`: bidirectional
  characterization in the lower-triangular orientation (`j ≤ i`).

## Source correspondence

Corresponds to `gnn_benchmark.tex`, Section 5.1 (`Synthetic
benchmark`, lines 329–341, specifically lines 336–338).

## Formalization Notes

In `gnn_benchmark.tex` line 337, the formula `L⁻¹_{i,j} = uᵢ vⱼ` for `i ≤ j` describes an upper
bidiagonal matrix `L`, whereas Sections 2–4 take `L` lower bidiagonal (for which `L⁻¹_{i,j} =
uᵢ vⱼ` holds for `j ≤ i`); both orientations are proved here.
-/

public section

open scoped Matrix
open Finset

namespace Papers.arxiv_2502_01397

/-! ### 1. Upper- and lower-triangular rank-1 semiseparable matrices -/

/-- Upper-triangular rank-1 semiseparable `n × n` matrix with entries `uᵢ vⱼ` for `i ≤ j` and
`0` for `j < i`. -/
def upperRankOneSemiseparable {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if (i : ℕ) ≤ (j : ℕ) then u i * v j else 0

@[simp]
theorem upperRankOneSemiseparable_apply_of_le {n : ℕ} (u v : Fin n → ℝ) {i j : Fin n}
    (hij : (i : ℕ) ≤ (j : ℕ)) :
    upperRankOneSemiseparable u v i j = u i * v j := by
  simp only [upperRankOneSemiseparable, Matrix.of_apply, hij, ↓reduceIte]

@[simp]
theorem upperRankOneSemiseparable_apply_of_gt {n : ℕ} (u v : Fin n → ℝ) {i j : Fin n}
    (hij : (j : ℕ) < (i : ℕ)) :
    upperRankOneSemiseparable u v i j = 0 := by
  simp only [upperRankOneSemiseparable, Matrix.of_apply, not_le.mpr hij, ↓reduceIte]

/-- Predicate asserting that `M` is upper-triangular rank-1 semiseparable (`M_{ij} = uᵢ vⱼ` for
`i ≤ j`). -/
def IsUpperRankOneSemiseparable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ u v : Fin n → ℝ, M = upperRankOneSemiseparable u v

/-- Lower-triangular rank-1 semiseparable `n × n` matrix with entries `uᵢ vⱼ` for `j ≤ i` and
`0` for `i < j`. -/
def lowerRankOneSemiseparable {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if (j : ℕ) ≤ (i : ℕ) then u i * v j else 0

@[simp]
theorem lowerRankOneSemiseparable_apply_of_le {n : ℕ} (u v : Fin n → ℝ) {i j : Fin n}
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    lowerRankOneSemiseparable u v i j = u i * v j := by
  simp only [lowerRankOneSemiseparable, Matrix.of_apply, hji, ↓reduceIte]

@[simp]
theorem lowerRankOneSemiseparable_apply_of_gt {n : ℕ} (u v : Fin n → ℝ) {i j : Fin n}
    (hji : (i : ℕ) < (j : ℕ)) :
    lowerRankOneSemiseparable u v i j = 0 := by
  simp only [lowerRankOneSemiseparable, Matrix.of_apply, not_le.mpr hji, ↓reduceIte]

/-- Predicate asserting that `M` is lower-triangular rank-1 semiseparable (`M_{ij} = uᵢ vⱼ` for
`j ≤ i`). -/
def IsLowerRankOneSemiseparable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ u v : Fin n → ℝ, M = lowerRankOneSemiseparable u v

theorem transpose_upperRankOneSemiseparable {n : ℕ} (u v : Fin n → ℝ) :
    (upperRankOneSemiseparable u v)ᵀ = lowerRankOneSemiseparable v u := by
  ext i j
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · simp [hji, mul_comm]
  · simp [not_le.mp hji]

/-! ### 2. Bidirectional equivalence in the upper-triangular orientation -/

private lemma matrix_isUnit_of_mul_eq_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A * B = 1) : IsUnit A :=
  ⟨⟨A, B, h, mul_eq_one_comm.mp h⟩, rfl⟩

private lemma matrix_isUnit_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit Aᵀ := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨(u : Matrix (Fin n) (Fin n) ℝ)ᵀ, ((u⁻¹ : Units _) : Matrix (Fin n) (Fin n) ℝ)ᵀ,
    ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, u.inv_mul, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, u.mul_inv, Matrix.transpose_one]

private noncomputable def upperSemisepInvCandidate {n : ℕ} (u v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = (j : ℕ) then (u i * v i)⁻¹
    else if (j : ℕ) = (i : ℕ) + 1 then -(u j * v i)⁻¹
    else 0

private lemma upperSemisepInvCandidate_isUpperBidiagonal {n : ℕ} (u v : Fin n → ℝ) :
    (upperSemisepInvCandidate u v).IsUpperBidiagonal := by
  rw [Matrix.isUpperBidiagonal_iff]
  intro i j hij
  simp [upperSemisepInvCandidate, hij.1.symm, hij.2]

private lemma upperRankOneSemiseparable_mul_candidate {n : ℕ} {u v : Fin n → ℝ}
    (huv : ∀ i : Fin n, u i * v i ≠ 0) :
    upperRankOneSemiseparable u v * upperSemisepInvCandidate u v = 1 := by
  have hu : ∀ i : Fin n, u i ≠ 0 := fun i ↦ left_ne_zero_of_mul (huv i)
  have hv : ∀ i : Fin n, v i ≠ 0 := fun i ↦ right_ne_zero_of_mul (huv i)
  ext i j
  rw [Matrix.mul_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij_lt | hij_eq | hij_gt
  · rw [Matrix.one_apply_ne (fun h ↦ by omega)]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : (j : ℕ) ≠ 0) with ⟨m, hm⟩
    have hm_lt : m < n := by omega
    let k₀ : Fin n := ⟨m, hm_lt⟩
    have hk₀_succ : (j : ℕ) = (k₀ : ℕ) + 1 := hm
    have hne : k₀ ≠ j := by
      intro h; have := congrArg Fin.val h; simp [k₀] at this; omega
    rw [← Finset.sum_subset (s₁ := {k₀, j}) (Finset.subset_univ _), Finset.sum_pair hne]
    · have hik₀ : (i : ℕ) ≤ (k₀ : ℕ) := by simp [k₀]; omega
      have hij_le : (i : ℕ) ≤ (j : ℕ) := by omega
      have hU1 : upperSemisepInvCandidate u v k₀ j = -(u j * v k₀)⁻¹ := by
        simp [upperSemisepInvCandidate, hk₀_succ]
      have hU2 : upperSemisepInvCandidate u v j j = (u j * v j)⁻¹ := by
        simp [upperSemisepInvCandidate]
      rw [upperRankOneSemiseparable_apply_of_le u v hik₀, hU1,
        upperRankOneSemiseparable_apply_of_le u v hij_le, hU2]
      have huk₀ : u k₀ ≠ 0 := hu k₀
      have hvk₀ : v k₀ ≠ 0 := hv k₀
      have huj : u j ≠ 0 := hu j
      have hvj : v j ≠ 0 := hv j
      field_simp
      ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hx1 : (x : ℕ) ≠ (k₀ : ℕ) := fun h ↦ hx.1 (Fin.ext h)
      have hx2 : (x : ℕ) ≠ (j : ℕ) := fun h ↦ hx.2 (Fin.ext h)
      have hU0 : upperSemisepInvCandidate u v x j = 0 := by
        simp only [upperSemisepInvCandidate, Matrix.of_apply, k₀] at *
        simp [hx2, show (j : ℕ) ≠ (x : ℕ) + 1 by omega]
      rw [hU0, mul_zero]
  · have hij : i = j := Fin.ext hij_eq
    subst hij
    rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · simp only [upperRankOneSemiseparable_apply_of_le u v le_rfl, upperSemisepInvCandidate,
        Matrix.of_apply, ↓reduceIte]
      exact mul_inv_cancel₀ (huv i)
    · intro k _ hki
      by_cases hik : (i : ℕ) ≤ (k : ℕ)
      · have hU0 : upperSemisepInvCandidate u v k i = 0 := by
          simp [upperSemisepInvCandidate, show (k : ℕ) ≠ (i : ℕ) by omega,
            show (i : ℕ) ≠ (k : ℕ) + 1 by omega]
        rw [hU0, mul_zero]
      · rw [upperRankOneSemiseparable_apply_of_gt u v (not_le.mp hik), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  · rw [Matrix.one_apply_ne (fun h ↦ by omega)]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : (i : ℕ) ≤ (k : ℕ)
    · have hU0 : upperSemisepInvCandidate u v k j = 0 := by
        simp [upperSemisepInvCandidate, show (k : ℕ) ≠ (j : ℕ) by omega,
          show (j : ℕ) ≠ (k : ℕ) + 1 by omega]
      rw [hU0, mul_zero]
    · rw [upperRankOneSemiseparable_apply_of_gt u v (not_le.mp hik), zero_mul]

/-- **Section 5.1 Backward Direction (`gnn_benchmark.tex:337–338`)**:
Given vectors `u, v : Fin n → ℝ` with `uᵢ vᵢ ≠ 0` for all `i`, the upper-triangular rank-1
semiseparable matrix `M = upperRankOneSemiseparable u v` is invertible, and its inverse `M⁻¹`
is upper bidiagonal with `M⁻¹_{ii} = (uᵢ vᵢ)⁻¹` and `M⁻¹_{k, k+1} = -(u_{k+1} vₖ)⁻¹`. -/
theorem upperRankOneSemiseparable_inv_isUpperBidiagonal {n : ℕ} {u v : Fin n → ℝ}
    (huv : ∀ i : Fin n, u i * v i ≠ 0) :
    let M := upperRankOneSemiseparable u v
    IsUnit M ∧ M⁻¹.IsUpperBidiagonal ∧
      (∀ i : Fin n, M⁻¹ i i = (u i * v i)⁻¹) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        M⁻¹ ⟨k, by omega⟩ ⟨k + 1, hk⟩ = -(u ⟨k + 1, hk⟩ * v ⟨k, by omega⟩)⁻¹) := by
  dsimp only
  set M := upperRankOneSemiseparable u v
  have hmul : M * upperSemisepInvCandidate u v = 1 :=
    upperRankOneSemiseparable_mul_candidate huv
  have hunit : IsUnit M := matrix_isUnit_of_mul_eq_one hmul
  have hinv : M⁻¹ = upperSemisepInvCandidate u v :=
    Matrix.inv_eq_right_inv hmul
  refine ⟨hunit, ?_, ?_, ?_⟩
  · rw [hinv]
    exact upperSemisepInvCandidate_isUpperBidiagonal u v
  · intro i
    rw [hinv]
    simp [upperSemisepInvCandidate]
  · intro k hk
    rw [hinv]
    simp [upperSemisepInvCandidate]

private noncomputable def bidiagRightScale {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < n then
      -(U ⟨k, by omega⟩ ⟨k, by omega⟩ / U ⟨k, by omega⟩ ⟨k + 1, hk⟩) * bidiagRightScale U k
    else 1

private lemma bidiagRightScale_ne_zero {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, U i i ≠ 0)
    (hsup : ∀ (k : ℕ) (hk : k + 1 < n), U ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0) :
    ∀ k : ℕ, k < n → bidiagRightScale U k ≠ 0
  | 0, _ => by simp [bidiagRightScale]
  | k + 1, hk => by
    have ih := bidiagRightScale_ne_zero hdiag hsup k (by omega)
    simp only [bidiagRightScale, hk, ↓reduceDIte]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hdiag _) (hsup k hk))) ih

private lemma bidiagRightScale_step {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hsup : ∀ (k : ℕ) (hk : k + 1 < n), U ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0)
    (k : ℕ) (hk : k + 1 < n) :
    U ⟨k, by omega⟩ ⟨k, by omega⟩ * bidiagRightScale U k +
      U ⟨k, by omega⟩ ⟨k + 1, hk⟩ * bidiagRightScale U (k + 1) = 0 := by
  simp only [bidiagRightScale, hk, ↓reduceDIte]
  have hs := hsup k hk
  field_simp
  ring

/-- **Section 5.1 Forward Direction (`gnn_benchmark.tex:336–337`)**:
If `U` is a nonsingular upper bidiagonal matrix with nonzero superdiagonal entries, then `U` is
invertible and `U⁻¹` is upper-triangular rank-1 semiseparable (`U⁻¹_{ij} = uᵢ vⱼ` for `i ≤ j`). -/
theorem upperBidiagonal_inv_isUpperRankOneSemiseparable {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperBidiagonal) (hdiag : ∀ i : Fin n, U i i ≠ 0)
    (hsup : ∀ (k : ℕ) (hk : k + 1 < n), U ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0) :
    IsUnit U ∧ IsUpperRankOneSemiseparable U⁻¹ := by
  let u : Fin n → ℝ := fun i ↦ bidiagRightScale U (i : ℕ)
  let v : Fin n → ℝ := fun j ↦ (U j j * u j)⁻¹
  have hu_ne : ∀ i : Fin n, u i ≠ 0 := fun i ↦ bidiagRightScale_ne_zero hdiag hsup i.1 i.2
  have hmul : U * upperRankOneSemiseparable u v = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij_lt | hij_eq | hij_gt
    · rw [Matrix.one_apply_ne (fun h ↦ by omega)]
      have hi1_lt : (i : ℕ) + 1 < n := by omega
      let i1 : Fin n := ⟨(i : ℕ) + 1, hi1_lt⟩
      have hne : i ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i1] at this
      rw [← Finset.sum_subset (s₁ := {i, i1}) (Finset.subset_univ _), Finset.sum_pair hne]
      · have hle1 : (i : ℕ) ≤ (j : ℕ) := by omega
        have hle2 : (i1 : ℕ) ≤ (j : ℕ) := by simp [i1]; omega
        rw [upperRankOneSemiseparable_apply_of_le u v hle1,
          upperRankOneSemiseparable_apply_of_le u v hle2]
        have hstep := bidiagRightScale_step hsup (i : ℕ) hi1_lt
        have hcalc : U i i * (u i * v j) + U i i1 * (u i1 * v j) =
            (U ⟨i.1, i.2⟩ ⟨i.1, i.2⟩ * bidiagRightScale U i.1 +
              U ⟨i.1, i.2⟩ ⟨i.1 + 1, hi1_lt⟩ * bidiagRightScale U (i.1 + 1)) * v j := by
          simp only [u, i1, Fin.eta]
          ring
        rw [hcalc, hstep, zero_mul]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hx1 : (x : ℕ) ≠ (i : ℕ) := fun h ↦ hx.1 (Fin.ext h)
        have hx2 : (x : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hx.2 (Fin.ext h)
        have hU0 : U i x = 0 := Matrix.isUpperBidiagonal_iff.mp hU i x ⟨hx1, hx2⟩
        rw [hU0, zero_mul]
    · have hij : i = j := Fin.ext hij_eq
      subst hij
      rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
      · simp only [upperRankOneSemiseparable_apply_of_le u v le_rfl, v]
        have hne : U i i * u i ≠ 0 := mul_ne_zero (hdiag i) (hu_ne i)
        calc U i i * (u i * (U i i * u i)⁻¹) = (U i i * u i) * (U i i * u i)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hne
      · intro x _ hxi
        by_cases hxi1 : (x : ℕ) = (i : ℕ) + 1
        · rw [upperRankOneSemiseparable_apply_of_gt u v (by omega), mul_zero]
        · have hU0 : U i x = 0 := Matrix.isUpperBidiagonal_iff.mp hU i x
            ⟨fun h ↦ hxi (Fin.ext h), hxi1⟩
          rw [hU0, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · rw [Matrix.one_apply_ne (fun h ↦ by omega)]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxj : (x : ℕ) ≤ (j : ℕ)
      · have hx1 : (x : ℕ) ≠ (i : ℕ) := by omega
        have hx2 : (x : ℕ) ≠ (i : ℕ) + 1 := by omega
        rw [Matrix.isUpperBidiagonal_iff.mp hU i x ⟨hx1, hx2⟩, zero_mul]
      · rw [upperRankOneSemiseparable_apply_of_gt u v (not_le.mp hxj), mul_zero]
  refine ⟨matrix_isUnit_of_mul_eq_one hmul, u, v, Matrix.inv_eq_right_inv hmul⟩

/-! ### 3. Bidirectional equivalence in the lower-triangular orientation -/

/-- **Section 5.1 Backward Direction (Lower-Triangular Orientation)**:
Given vectors `u, v : Fin n → ℝ` with `uᵢ vᵢ ≠ 0` for all `i`, the lower-triangular rank-1
semiseparable matrix `M = lowerRankOneSemiseparable u v` (`M_{ij} = uᵢ vⱼ` for `j ≤ i`) is
invertible and its inverse `M⁻¹` is lower bidiagonal. -/
theorem lowerRankOneSemiseparable_inv_isLowerBidiagonal {n : ℕ} {u v : Fin n → ℝ}
    (huv : ∀ i : Fin n, u i * v i ≠ 0) :
    let M := lowerRankOneSemiseparable u v
    IsUnit M ∧ M⁻¹.IsLowerBidiagonal ∧
      (∀ i : Fin n, M⁻¹ i i = (u i * v i)⁻¹) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        M⁻¹ ⟨k + 1, hk⟩ ⟨k, by omega⟩ = -(u ⟨k, by omega⟩ * v ⟨k + 1, hk⟩)⁻¹) := by
  dsimp only
  have hvu : ∀ i : Fin n, v i * u i ≠ 0 := fun i ↦ by rw [mul_comm]; exact huv i
  obtain ⟨hunitU, hbidiagU, hdiagU, hsupU⟩ :=
    upperRankOneSemiseparable_inv_isUpperBidiagonal hvu
  set U := upperRankOneSemiseparable v u
  have hMT : lowerRankOneSemiseparable u v = Uᵀ :=
    (transpose_upperRankOneSemiseparable v u).symm
  rw [hMT]
  refine ⟨matrix_isUnit_transpose hunitU, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_nonsing_inv, Matrix.isLowerBidiagonal_transpose_iff]
    exact hbidiagU
  · intro i
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply, hdiagU i, mul_comm]
  · intro k hk
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply, hsupU k hk, mul_comm]

/-- **Section 5.1 Forward Direction (Lower-Triangular Orientation)**:
If `L` is a nonsingular lower bidiagonal matrix with nonzero subdiagonal entries, then `L` is
invertible and `L⁻¹` is lower-triangular rank-1 semiseparable (`L⁻¹_{ij} = uᵢ vⱼ` for `j ≤ i`). -/
theorem lowerBidiagonal_inv_isLowerRankOneSemiseparable {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerBidiagonal) (hdiag : ∀ i : Fin n, L i i ≠ 0)
    (hsub : ∀ (k : ℕ) (hk : k + 1 < n), L ⟨k + 1, hk⟩ ⟨k, by omega⟩ ≠ 0) :
    IsUnit L ∧ IsLowerRankOneSemiseparable L⁻¹ := by
  have hLT : Lᵀ.IsUpperBidiagonal := Matrix.isLowerBidiagonal_transpose_iff.mp hL
  obtain ⟨hunitT, u, v, hinvT⟩ := upperBidiagonal_inv_isUpperRankOneSemiseparable hLT
    (fun i ↦ by simpa using hdiag i)
    (fun k hk ↦ by simpa using hsub k hk)
  have hunit : IsUnit L := by
    simpa [Matrix.transpose_transpose] using matrix_isUnit_transpose hunitT
  refine ⟨hunit, v, u, ?_⟩
  have h1 : (L⁻¹)ᵀ = upperRankOneSemiseparable u v := by
    rw [Matrix.transpose_nonsing_inv]
    exact hinvT
  calc L⁻¹ = ((L⁻¹)ᵀ)ᵀ := (Matrix.transpose_transpose L⁻¹).symm
    _ = (upperRankOneSemiseparable u v)ᵀ := by rw [h1]
    _ = lowerRankOneSemiseparable v u := transpose_upperRankOneSemiseparable u v

/-- **Source Discrepancy Counterexample (`n = 2`, `gnn_benchmark.tex:337`)**:
For the lower bidiagonal matrix `L` with `L = [[1, 0], [1, 1]]`, `L⁻¹ = [[1, 0], [-1, 1]]` vanishes
above the diagonal (`L⁻¹ 0 1 = 0`) and is nonzero below the diagonal (`L⁻¹ 1 0 = -1`), so `L⁻¹`
cannot be upper-triangular rank-1 semiseparable (`L⁻¹_{ij} = uᵢ vⱼ` for `i ≤ j`), whereas it is
lower-triangular rank-1 semiseparable (`j ≤ i`). -/
theorem errata_semiseparable_orientation_counterexample :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0
    L.IsLowerBidiagonal ∧ L⁻¹ 0 1 = 0 ∧ L⁻¹ 1 0 = -1 ∧
      ¬ IsUpperRankOneSemiseparable L⁻¹ ∧ IsLowerRankOneSemiseparable L⁻¹ := by
  dsimp only
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0
  have hL_bi : L.IsLowerBidiagonal := by
    rw [Matrix.isLowerBidiagonal_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  let Linv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 0 then -1 else if i = j then 1 else 0
  have hmul : L * Linv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Linv, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : L⁻¹ = Linv := Matrix.inv_eq_right_inv hmul
  have h01 : L⁻¹ 0 1 = 0 := by rw [hinv]; simp [Linv]
  have h10 : L⁻¹ 1 0 = -1 := by rw [hinv]; simp [Linv]
  refine ⟨hL_bi, h01, h10, ?_, ?_⟩
  · rintro ⟨u, v, huv⟩
    have h := congrFun (congrFun huv 1) 0
    rw [h10, upperRankOneSemiseparable_apply_of_gt u v (by decide)] at h
    norm_num at h
  · exact (lowerBidiagonal_inv_isLowerRankOneSemiseparable hL_bi
      (fun i ↦ by fin_cases i <;> simp [L])
      (fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        simp [L])).2

end Papers.arxiv_2502_01397
