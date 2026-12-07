module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ClusterAlgebra.WeightedQuiver

/-!
# Rank-Three Real Weighted Quivers, Sorted Weights, Cyclicity, and Connectivity

Establishes the foundational representation, sorted weight invariants, cyclic normal form, and
connectivity classification for rank-3 quivers with real weights from Section 1
(`arXiv:2505.16955v3`) on canonical skew-symmetric real exchange matrices
`B : Matrix (Fin 3) (Fin 3) ℝ` (`Bᵀ = -B`), built on
`PaperLib.Algebra.ClusterAlgebra.OrderedMutation` and
`PaperLib.Algebra.ClusterAlgebra.WeightedQuiver`.

## Main declarations

- `Papers.arxiv_2505_16955.signedQuiverMatrix`,
  `Papers.arxiv_2505_16955.acyclicQuiverMatrix`,
  `Papers.arxiv_2505_16955.cyclicQuiverMatrix`
- `Papers.arxiv_2505_16955.maxWeight`, `Papers.arxiv_2505_16955.midWeight`,
  `Papers.arxiv_2505_16955.minWeight`,
  `Papers.arxiv_2505_16955.maxWeight_eq_quiverNorm`
- `Papers.arxiv_2505_16955.isCyclicWeightedQuiver_fin_three_iff`,
  `Papers.arxiv_2505_16955.exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic`,
  `Papers.arxiv_2505_16955.exists_submatrix_eq_acyclicQuiverMatrix_of_isAcyclic`,
  `Papers.arxiv_2505_16955.isConnectedWeightedQuiver_fin_three_iff`,
  `Papers.arxiv_2505_16955.isMutationBounded_of_not_isConnected`

## Source correspondence

- `main.tex` lines 221--236 (exchange matrix $B_Q$ of a rank-3 real quiver):
  `signedQuiverMatrix`, `acyclicQuiverMatrix`, `cyclicQuiverMatrix`.
- `main.tex` lines 258--262, 301, 312 (quiver norm $\|Q\|$, sorted weights $p \ge q \ge r \ge 0$,
  cyclicity, and connectivity on rank-3 quivers):
  `maxWeight_eq_quiverNorm`, `isCyclicWeightedQuiver_fin_three_iff`,
  `exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic`,
  `isConnectedWeightedQuiver_fin_three_iff`, `isMutationBounded_of_not_isConnected`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix
open scoped ENNReal

/-! ### 1. Skew-Symmetric Rank-3 Quiver Builders -/

/-- Skew-symmetric `3 × 3` real exchange matrix with upper entries `B 0 1 = x`, `B 1 2 = y`,
and `B 0 2 = z` (`B 2 0 = -z`). -/
def signedQuiverMatrix (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => x
    | 1, 0 => -x
    | 1, 2 => y
    | 2, 1 => -y
    | 0, 2 => z
    | 2, 0 => -z
    | _, _ => 0

theorem signedQuiverMatrix_def (x y z : ℝ) :
    signedQuiverMatrix x y z = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => x | 1, 0 => -x | 1, 2 => y | 2, 1 => -y | 0, 2 => z | 2, 0 => -z
      | _, _ => 0 := by rfl

@[simp, grind =] theorem signedQuiverMatrix_zero_zero (x y z : ℝ) :
    signedQuiverMatrix x y z 0 0 = 0 := by rfl
@[simp, grind =] theorem signedQuiverMatrix_one_one (x y z : ℝ) :
    signedQuiverMatrix x y z 1 1 = 0 := by rfl
@[simp, grind =] theorem signedQuiverMatrix_two_two (x y z : ℝ) :
    signedQuiverMatrix x y z 2 2 = 0 := by rfl
@[simp, grind =] theorem signedQuiverMatrix_zero_one (x y z : ℝ) :
    signedQuiverMatrix x y z 0 1 = x := by rfl
@[simp, grind =] theorem signedQuiverMatrix_one_zero (x y z : ℝ) :
    signedQuiverMatrix x y z 1 0 = -x := by rfl
@[simp, grind =] theorem signedQuiverMatrix_one_two (x y z : ℝ) :
    signedQuiverMatrix x y z 1 2 = y := by rfl
@[simp, grind =] theorem signedQuiverMatrix_two_one (x y z : ℝ) :
    signedQuiverMatrix x y z 2 1 = -y := by rfl
@[simp, grind =] theorem signedQuiverMatrix_zero_two (x y z : ℝ) :
    signedQuiverMatrix x y z 0 2 = z := by rfl
@[simp, grind =] theorem signedQuiverMatrix_two_zero (x y z : ℝ) :
    signedQuiverMatrix x y z 2 0 = -z := by rfl

/-- `signedQuiverMatrix x y z` is skew-symmetric. -/
theorem skewSymm_signedQuiverMatrix (x y z : ℝ) :
    (signedQuiverMatrix x y z)ᵀ = -signedQuiverMatrix x y z := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem neg_signedQuiverMatrix (x y z : ℝ) :
    -signedQuiverMatrix x y z = signedQuiverMatrix (-x) (-y) (-z) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

/-- Every skew-symmetric `3 × 3` real matrix has zero diagonal entries. -/
theorem diag_eq_zero_of_skewSymm {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (i : Fin 3) :
    B i i = 0 := by
  have h : B i i = -B i i := congr_fun (congr_fun hB i) i
  linarith

private lemma skewSymm_entries_fin_three {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 2 2 = 0 ∧
      B 1 0 = -B 0 1 ∧ B 2 1 = -B 1 2 ∧ B 0 2 = -B 2 0 ∧ B 2 0 = -B 0 2 :=
  ⟨diag_eq_zero_of_skewSymm hB 0, diag_eq_zero_of_skewSymm hB 1, diag_eq_zero_of_skewSymm hB 2,
    congr_fun (congr_fun hB 0) 1, congr_fun (congr_fun hB 1) 2,
    congr_fun (congr_fun hB 2) 0, congr_fun (congr_fun hB 0) 2⟩

/-- Every skew-symmetric `3 × 3` real matrix equals `signedQuiverMatrix (B 0 1) (B 1 2) (B 0 2)`.
-/
theorem eq_signedQuiverMatrix_of_skewSymm {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    B = signedQuiverMatrix (B 0 1) (B 1 2) (B 0 2) := by
  obtain ⟨h00, h11, h22, h10, h21, _, h20⟩ := skewSymm_entries_fin_three hB
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h10, h21, h20]

/-- Standard acyclic rank-3 quiver matrix with arrows `0 → 1` (`p`), `1 → 2` (`q`),
and `0 → 2` (`r`) when `p, q, r ≥ 0`. -/
def acyclicQuiverMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  signedQuiverMatrix p q r

theorem acyclicQuiverMatrix_def (p q r : ℝ) :
    acyclicQuiverMatrix p q r = signedQuiverMatrix p q r := by rfl

theorem skewSymm_acyclicQuiverMatrix (p q r : ℝ) :
    (acyclicQuiverMatrix p q r)ᵀ = -acyclicQuiverMatrix p q r :=
  skewSymm_signedQuiverMatrix p q r

@[simp, grind =] theorem acyclicQuiverMatrix_zero_one (p q r : ℝ) :
    acyclicQuiverMatrix p q r 0 1 = p := by rfl
@[simp, grind =] theorem acyclicQuiverMatrix_one_zero (p q r : ℝ) :
    acyclicQuiverMatrix p q r 1 0 = -p := by rfl
@[simp, grind =] theorem acyclicQuiverMatrix_one_two (p q r : ℝ) :
    acyclicQuiverMatrix p q r 1 2 = q := by rfl
@[simp, grind =] theorem acyclicQuiverMatrix_two_one (p q r : ℝ) :
    acyclicQuiverMatrix p q r 2 1 = -q := by rfl
@[simp, grind =] theorem acyclicQuiverMatrix_zero_two (p q r : ℝ) :
    acyclicQuiverMatrix p q r 0 2 = r := by rfl
@[simp, grind =] theorem acyclicQuiverMatrix_two_zero (p q r : ℝ) :
    acyclicQuiverMatrix p q r 2 0 = -r := by rfl
@[simp, grind =] theorem acyclicQuiverMatrix_diag (p q r : ℝ) (i : Fin 3) :
    acyclicQuiverMatrix p q r i i = 0 := by
  fin_cases i <;> simp [acyclicQuiverMatrix_def]

/-- Standard cyclic rank-3 quiver matrix with directed 3-cycle `0 → 1` (`p`), `1 → 2` (`q`),
and `2 → 0` (`r`, so entry `(0, 2)` is `-r`) when `p, q, r > 0`. -/
def cyclicQuiverMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  signedQuiverMatrix p q (-r)

theorem cyclicQuiverMatrix_def (p q r : ℝ) :
    cyclicQuiverMatrix p q r = signedQuiverMatrix p q (-r) := by rfl

theorem skewSymm_cyclicQuiverMatrix (p q r : ℝ) :
    (cyclicQuiverMatrix p q r)ᵀ = -cyclicQuiverMatrix p q r :=
  skewSymm_signedQuiverMatrix p q (-r)

@[simp, grind =] theorem cyclicQuiverMatrix_zero_one (p q r : ℝ) :
    cyclicQuiverMatrix p q r 0 1 = p := by rfl
@[simp, grind =] theorem cyclicQuiverMatrix_one_zero (p q r : ℝ) :
    cyclicQuiverMatrix p q r 1 0 = -p := by rfl
@[simp, grind =] theorem cyclicQuiverMatrix_one_two (p q r : ℝ) :
    cyclicQuiverMatrix p q r 1 2 = q := by rfl
@[simp, grind =] theorem cyclicQuiverMatrix_two_one (p q r : ℝ) :
    cyclicQuiverMatrix p q r 2 1 = -q := by rfl
@[simp, grind =] theorem cyclicQuiverMatrix_two_zero (p q r : ℝ) :
    cyclicQuiverMatrix p q r 2 0 = r := by simp [cyclicQuiverMatrix_def]
@[simp, grind =] theorem cyclicQuiverMatrix_zero_two (p q r : ℝ) :
    cyclicQuiverMatrix p q r 0 2 = -r := by rfl
@[simp, grind =] theorem cyclicQuiverMatrix_diag (p q r : ℝ) (i : Fin 3) :
    cyclicQuiverMatrix p q r i i = 0 := by
  fin_cases i <;> simp [cyclicQuiverMatrix_def]

/-! ### 2. Sorted Edge Weights on Rank-3 Quivers -/

/-- Largest off-diagonal edge weight `max |B 0 1| (max |B 1 2| |B 2 0|)` of `B`. -/
def maxWeight (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max |B 0 1| (max |B 1 2| |B 2 0|)

/-- Smallest off-diagonal edge weight `min |B 0 1| (min |B 1 2| |B 2 0|)` of `B`. -/
def minWeight (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  min |B 0 1| (min |B 1 2| |B 2 0|)

/-- Middle off-diagonal edge weight of `B` in sorted order
`minWeight B ≤ midWeight B ≤ maxWeight B`. -/
def midWeight (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  |B 0 1| + |B 1 2| + |B 2 0| - maxWeight B - minWeight B

theorem maxWeight_def (B : Matrix (Fin 3) (Fin 3) ℝ) :
    maxWeight B = max |B 0 1| (max |B 1 2| |B 2 0|) := by rfl

theorem minWeight_def (B : Matrix (Fin 3) (Fin 3) ℝ) :
    minWeight B = min |B 0 1| (min |B 1 2| |B 2 0|) := by rfl

theorem midWeight_def (B : Matrix (Fin 3) (Fin 3) ℝ) :
    midWeight B = |B 0 1| + |B 1 2| + |B 2 0| - maxWeight B - minWeight B := by rfl

private lemma triple_sorted_props (a b c : ℝ) :
    let mx := max a (max b c)
    let mn := min a (min b c)
    let md := a + b + c - mx - mn
    mn ≤ md ∧ md ≤ mx ∧ mx * md * mn = a * b * c ∧
      mx ^ 2 + md ^ 2 + mn ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      ((mx = a ∧ md = b ∧ mn = c) ∨ (mx = a ∧ md = c ∧ mn = b) ∨
       (mx = b ∧ md = a ∧ mn = c) ∨ (mx = b ∧ md = c ∧ mn = a) ∨
       (mx = c ∧ md = a ∧ mn = b) ∨ (mx = c ∧ md = b ∧ mn = a)) := by
  dsimp only
  rcases le_or_gt a b with hab | hba <;>
    rcases le_or_gt b c with hbc | hcb <;>
    rcases le_or_gt a c with hac | hca
  · have hmx : max a (max b c) = c := by rw [max_eq_right hbc, max_eq_right hac]
    have hmn : min a (min b c) = a := by rw [min_eq_left hbc, min_eq_left hab]
    rw [hmx, hmn]; refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
    right; right; right; right; right; exact ⟨rfl, by ring, rfl⟩
  · linarith
  · have hmx : max a (max b c) = b := by rw [max_eq_left hcb.le, max_eq_right hab]
    have hmn : min a (min b c) = a := by rw [min_eq_right hcb.le, min_eq_left hac]
    rw [hmx, hmn]; refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
    right; right; right; left; exact ⟨rfl, by ring, rfl⟩
  · have hmx : max a (max b c) = b := by rw [max_eq_left hcb.le, max_eq_right hab]
    have hmn : min a (min b c) = c := by rw [min_eq_right hcb.le, min_eq_right hca.le]
    rw [hmx, hmn]; refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
    right; right; left; exact ⟨rfl, by ring, rfl⟩
  · have hmx : max a (max b c) = c := by rw [max_eq_right hbc, max_eq_right hac]
    have hmn : min a (min b c) = b := by rw [min_eq_left hbc, min_eq_right hba.le]
    rw [hmx, hmn]; refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
    right; right; right; right; left; exact ⟨rfl, by ring, rfl⟩
  · have hmx : max a (max b c) = a := by rw [max_eq_right hbc, max_eq_left hca.le]
    have hmn : min a (min b c) = b := by rw [min_eq_left hbc, min_eq_right hba.le]
    rw [hmx, hmn]; refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
    right; left; exact ⟨rfl, by ring, rfl⟩
  · linarith
  · have hmx : max a (max b c) = a := by rw [max_eq_left hcb.le, max_eq_left hba.le]
    have hmn : min a (min b c) = c := by rw [min_eq_right hcb.le, min_eq_right hca.le]
    rw [hmx, hmn]; refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
    left; exact ⟨rfl, by ring, rfl⟩

/-- The sorted weights `(maxWeight B, midWeight B, minWeight B)` form a permutation of
`(|B 0 1|, |B 1 2|, |B 2 0|)`. -/
theorem sortedWeights_perm_cases (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (maxWeight B = |B 0 1| ∧ midWeight B = |B 1 2| ∧ minWeight B = |B 2 0|) ∨
    (maxWeight B = |B 0 1| ∧ midWeight B = |B 2 0| ∧ minWeight B = |B 1 2|) ∨
    (maxWeight B = |B 1 2| ∧ midWeight B = |B 0 1| ∧ minWeight B = |B 2 0|) ∨
    (maxWeight B = |B 1 2| ∧ midWeight B = |B 2 0| ∧ minWeight B = |B 0 1|) ∨
    (maxWeight B = |B 2 0| ∧ midWeight B = |B 0 1| ∧ minWeight B = |B 1 2|) ∨
    (maxWeight B = |B 2 0| ∧ midWeight B = |B 1 2| ∧ minWeight B = |B 0 1|) := by
  simpa only [← maxWeight_def, ← minWeight_def, ← midWeight_def] using
    (triple_sorted_props |B 0 1| |B 1 2| |B 2 0|).2.2.2.2

theorem minWeight_nonneg (B : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ minWeight B := by
  rw [minWeight_def]; positivity

theorem minWeight_le_midWeight (B : Matrix (Fin 3) (Fin 3) ℝ) :
    minWeight B ≤ midWeight B :=
  (triple_sorted_props |B 0 1| |B 1 2| |B 2 0|).1

theorem midWeight_le_maxWeight (B : Matrix (Fin 3) (Fin 3) ℝ) :
    midWeight B ≤ maxWeight B :=
  (triple_sorted_props |B 0 1| |B 1 2| |B 2 0|).2.1

theorem midWeight_nonneg (B : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ midWeight B :=
  (minWeight_nonneg B).trans (minWeight_le_midWeight B)

theorem maxWeight_nonneg (B : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ maxWeight B :=
  (midWeight_nonneg B).trans (midWeight_le_maxWeight B)

theorem sum_sortedWeights (B : Matrix (Fin 3) (Fin 3) ℝ) :
    maxWeight B + midWeight B + minWeight B = |B 0 1| + |B 1 2| + |B 2 0| := by
  rw [midWeight_def]; ring

theorem prod_sortedWeights (B : Matrix (Fin 3) (Fin 3) ℝ) :
    maxWeight B * midWeight B * minWeight B = |B 0 1| * |B 1 2| * |B 2 0| :=
  (triple_sorted_props |B 0 1| |B 1 2| |B 2 0|).2.2.1

theorem sum_sq_sortedWeights (B : Matrix (Fin 3) (Fin 3) ℝ) :
    maxWeight B ^ 2 + midWeight B ^ 2 + minWeight B ^ 2 =
      B 0 1 ^ 2 + B 1 2 ^ 2 + B 2 0 ^ 2 := by
  have h := (triple_sorted_props |B 0 1| |B 1 2| |B 2 0|).2.2.2.1
  simpa only [← maxWeight_def, ← minWeight_def, ← midWeight_def, sq_abs] using h

/-- On any skew-symmetric `3 × 3` real matrix, `maxWeight B` equals `B.quiverNorm`. -/
theorem maxWeight_eq_quiverNorm {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    maxWeight B = B.quiverNorm := by
  obtain ⟨h00, h11, h22, h10, h21, h02, _⟩ := skewSymm_entries_fin_three hB
  refine le_antisymm ?_ ((quiverNorm_le_iff (maxWeight_nonneg B)).mpr fun i j ↦ ?_)
  · rw [maxWeight_def]
    exact max_le (B.abs_apply_le_quiverNorm 0 1)
      (max_le (B.abs_apply_le_quiverNorm 1 2) (B.abs_apply_le_quiverNorm 2 0))
  · rw [maxWeight_def]
    fin_cases i <;> fin_cases j <;>
      simp [h00, h11, h22, h10, h21, h02, le_max_iff]

@[simp, grind =] theorem maxWeight_neg (B : Matrix (Fin 3) (Fin 3) ℝ) :
    maxWeight (-B) = maxWeight B := by simp [maxWeight_def]

@[simp, grind =] theorem minWeight_neg (B : Matrix (Fin 3) (Fin 3) ℝ) :
    minWeight (-B) = minWeight B := by simp [minWeight_def]

@[simp, grind =] theorem midWeight_neg (B : Matrix (Fin 3) (Fin 3) ℝ) :
    midWeight (-B) = midWeight B := by simp [midWeight_def]

/-- Transposition `1 ↔ 2` on `Fin 3`. -/
@[expose] def perm021 : Fin 3 ≃ Fin 3 where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Cyclic shift `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
@[expose] def perm120 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Transposition `0 ↔ 2` on `Fin 3`. -/
@[expose] def perm210 : Fin 3 ≃ Fin 3 where
  toFun := ![2, 1, 0]
  invFun := ![2, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Cyclic shift `0 ↦ 2 ↦ 1 ↦ 0` on `Fin 3`. -/
@[expose] def perm201 : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Transposition `0 ↔ 1` on `Fin 3`. -/
@[expose] def perm102 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma perm_fin_three_cases (σ : Fin 3 ≃ Fin 3) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
    (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = a0
  generalize h1 : σ 1 = a1
  generalize h2 : σ 2 = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all

theorem sortedWeights_submatrix_equiv {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (σ : Fin 3 ≃ Fin 3) :
    maxWeight (B.submatrix σ σ) = maxWeight B ∧
      midWeight (B.submatrix σ σ) = midWeight B ∧
      minWeight (B.submatrix σ σ) = minWeight B := by
  have h10 : B 1 0 = -B 0 1 := congr_fun (congr_fun hB 0) 1
  have h21 : B 2 1 = -B 1 2 := congr_fun (congr_fun hB 1) 2
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  have hmax : maxWeight (B.submatrix σ σ) = maxWeight B := by
    rw [maxWeight_eq_quiverNorm (by rw [transpose_submatrix, hB]; rfl),
      maxWeight_eq_quiverNorm hB, quiverNorm_submatrix_equiv]
  have hmin : minWeight (B.submatrix σ σ) = minWeight B := by
    rcases perm_fin_three_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [minWeight_def, h0, h1, h2, h10, h21, h02, min_comm, min_left_comm]
  have hsum : |(B.submatrix σ σ) 0 1| + |(B.submatrix σ σ) 1 2| + |(B.submatrix σ σ) 2 0| =
      |B 0 1| + |B 1 2| + |B 2 0| := by
    rcases perm_fin_three_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [h0, h1, h2, h10, h21, h02] <;> ring
  exact ⟨hmax, by rw [midWeight_def, midWeight_def, hsum, hmax, hmin], hmin⟩

theorem sortedWeights_cyclicQuiverMatrix {p q r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hqp : q ≤ p) :
    maxWeight (cyclicQuiverMatrix p q r) = p ∧
      midWeight (cyclicQuiverMatrix p q r) = q ∧
      minWeight (cyclicQuiverMatrix p q r) = r := by
  have hp : 0 ≤ p := hr.trans (hrq.trans hqp)
  have hq : 0 ≤ q := hr.trans hrq
  have hmx : maxWeight (cyclicQuiverMatrix p q r) = p := by
    simp [maxWeight_def, abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hr,
      max_eq_left hrq, max_eq_left hqp]
  have hmn : minWeight (cyclicQuiverMatrix p q r) = r := by
    simp [minWeight_def, abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hr,
      min_eq_right hrq, min_eq_right (hrq.trans hqp)]
  refine ⟨hmx, ?_, hmn⟩
  rw [midWeight_def, hmx, hmn]
  simp [abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hr]
  ring

theorem sortedWeights_acyclicQuiverMatrix {p q r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hqp : q ≤ p) :
    maxWeight (acyclicQuiverMatrix p q r) = p ∧
      midWeight (acyclicQuiverMatrix p q r) = q ∧
      minWeight (acyclicQuiverMatrix p q r) = r := by
  have hp : 0 ≤ p := hr.trans (hrq.trans hqp)
  have hq : 0 ≤ q := hr.trans hrq
  have hmx : maxWeight (acyclicQuiverMatrix p q r) = p := by
    simp [acyclicQuiverMatrix_def, maxWeight_def, abs_of_nonneg hp, abs_of_nonneg hq,
      abs_of_nonneg hr, max_eq_left hrq, max_eq_left hqp]
  have hmn : minWeight (acyclicQuiverMatrix p q r) = r := by
    simp [acyclicQuiverMatrix_def, minWeight_def, abs_of_nonneg hp, abs_of_nonneg hq,
      abs_of_nonneg hr, min_eq_right hrq, min_eq_right (hrq.trans hqp)]
  refine ⟨hmx, ?_, hmn⟩
  rw [midWeight_def, hmx, hmn]
  simp [abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hr]
  ring

/-! ### 3. Cyclicity, Canonical Normal Form, and Connectivity on `Fin 3` -/

private lemma acyclic_of_rank_fn {B : Matrix (Fin 3) (Fin 3) ℝ} (rk : Fin 3 → ℕ)
    (hrk : ∀ i j : Fin 3, 0 < B i j → rk i < rk j) : B.IsAcyclicWeightedQuiver := by
  rw [isAcyclicWeightedQuiver_iff]
  intro i hi
  suffices ∀ u v : Fin 3, Relation.TransGen B.HasWeightedArrow u v → rk u < rk v from
    Nat.lt_irrefl _ (this i i hi)
  intro u v huv
  induction huv with
  | single h => exact hrk _ _ (hasWeightedArrow_iff.mp h)
  | tail _ hbc ih => exact ih.trans (hrk _ _ (hasWeightedArrow_iff.mp hbc))

/-- A skew-symmetric `3 × 3` real matrix is cyclic iff `(B 0 1, B 1 2, B 2 0)` are all strictly
positive or all strictly negative. -/
theorem isCyclicWeightedQuiver_fin_three_iff {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    B.IsCyclicWeightedQuiver ↔
      (0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) ∨ (B 0 1 < 0 ∧ B 1 2 < 0 ∧ B 2 0 < 0) := by
  obtain ⟨h00, h11, h22, h10, h21, h02, _⟩ := skewSymm_entries_fin_three hB
  refine ⟨fun hcyc ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨hpos, hneg⟩ := hnot
    suffices B.IsAcyclicWeightedQuiver from not_isCyclicWeightedQuiver_iff.mpr this hcyc
    rcases le_or_gt 0 (B 0 1) with h01 | h01 <;>
      rcases le_or_gt 0 (B 1 2) with h12 | h12 <;>
      rcases le_or_gt 0 (B 2 0) with h20 | h20
    · rcases eq_or_lt_of_le h01 with h01z | h01'
      · exact acyclic_of_rank_fn ![2, 0, 1] fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all <;> linarith
      · rcases eq_or_lt_of_le h12 with h12z | h12'
        · exact acyclic_of_rank_fn ![1, 2, 0] fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp_all <;> linarith
        · have h20' : B 2 0 ≤ 0 := hpos h01' h12'
          have h20z : B 2 0 = 0 := le_antisymm h20' h20
          exact acyclic_of_rank_fn ![0, 1, 2] fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · exact acyclic_of_rank_fn ![0, 1, 2] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · exact acyclic_of_rank_fn ![1, 2, 0] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · exact acyclic_of_rank_fn ![0, 2, 1] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · exact acyclic_of_rank_fn ![2, 0, 1] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · exact acyclic_of_rank_fn ![1, 0, 2] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · exact acyclic_of_rank_fn ![2, 1, 0] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · exact absurd h20 (not_lt_of_ge (hneg h01 h12))
  · rw [isCyclicWeightedQuiver_iff]
    rcases h with ⟨h01, h12, h20⟩ | ⟨h01, h12, h20⟩
    · refine ⟨0, ((Relation.TransGen.single (hasWeightedArrow_iff.mpr h01)).tail
        (hasWeightedArrow_iff.mpr h12)).tail (hasWeightedArrow_iff.mpr h20)⟩
    · refine ⟨0, ((Relation.TransGen.single
          (hasWeightedArrow_iff.mpr (by linarith : 0 < B 0 2))).tail
        (hasWeightedArrow_iff.mpr (by linarith : 0 < B 2 1))).tail
        (hasWeightedArrow_iff.mpr (by linarith : 0 < B 1 0))⟩

theorem isCyclicWeightedQuiver_cyclicQuiverMatrix {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (cyclicQuiverMatrix p q r).IsCyclicWeightedQuiver :=
  (isCyclicWeightedQuiver_fin_three_iff (skewSymm_cyclicQuiverMatrix p q r)).mpr
    (Or.inl ⟨hp, hq, by simpa using hr⟩)

theorem isCyclicWeightedQuiver_cyclicQuiverMatrix_iff {p q r : ℝ} (hp : 0 ≤ p) :
    (cyclicQuiverMatrix p q r).IsCyclicWeightedQuiver ↔ 0 < p ∧ 0 < q ∧ 0 < r := by
  rw [isCyclicWeightedQuiver_fin_three_iff (skewSymm_cyclicQuiverMatrix p q r)]
  simp only [cyclicQuiverMatrix_zero_one, cyclicQuiverMatrix_one_two, cyclicQuiverMatrix_two_zero]
  exact ⟨fun h ↦ h.elim id fun ⟨hp', _, _⟩ ↦ absurd hp' (not_lt_of_ge hp), Or.inl⟩

theorem isAcyclicWeightedQuiver_acyclicQuiverMatrix {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (q : ℝ) :
    (acyclicQuiverMatrix p q r).IsAcyclicWeightedQuiver := by
  rw [← not_isCyclicWeightedQuiver_iff,
    isCyclicWeightedQuiver_fin_three_iff (skewSymm_acyclicQuiverMatrix p q r)]
  simp only [acyclicQuiverMatrix_zero_one, acyclicQuiverMatrix_one_two,
    acyclicQuiverMatrix_two_zero]
  rintro (⟨_, _, hneg⟩ | ⟨hp', _, _⟩) <;> linarith

/-- Every cyclic skew-symmetric `3 × 3` real quiver has `0 < minWeight B`. -/
theorem minWeight_pos_of_isCyclic {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hcyc : B.IsCyclicWeightedQuiver) : 0 < minWeight B := by
  rw [minWeight_def, lt_min_iff, lt_min_iff]
  rcases (isCyclicWeightedQuiver_fin_three_iff hB).mp hcyc with ⟨h01, h12, h20⟩ | ⟨h01, h12, h20⟩
  · exact ⟨abs_pos.mpr h01.ne', abs_pos.mpr h12.ne', abs_pos.mpr h20.ne'⟩
  · exact ⟨abs_pos.mpr h01.ne, abs_pos.mpr h12.ne, abs_pos.mpr h20.ne⟩

/-- Up to vertex relabeling `σ : Fin 3 ≃ Fin 3` and optional sign flip, every cyclic
skew-symmetric `3 × 3` real quiver equals `cyclicQuiverMatrix (maxWeight B) (midWeight B)
(minWeight B)`. -/
theorem exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hcyc : B.IsCyclicWeightedQuiver) :
    ∃ (σ : Fin 3 ≃ Fin 3) (s : Bool),
      (if s then -B else B).submatrix σ σ =
        cyclicQuiverMatrix (maxWeight B) (midWeight B) (minWeight B) := by
  have h10 : B 1 0 = -B 0 1 := congr_fun (congr_fun hB 0) 1
  have h21 : B 2 1 = -B 1 2 := congr_fun (congr_fun hB 1) 2
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  suffices ∃ σ : Fin 3 ≃ Fin 3,
      |(B.submatrix σ σ) 0 1| = maxWeight B ∧
      |(B.submatrix σ σ) 1 2| = midWeight B ∧
      |(B.submatrix σ σ) 2 0| = minWeight B by
    obtain ⟨σ, h01, h12, h20⟩ := this
    have hBσ : (B.submatrix σ σ)ᵀ = -B.submatrix σ σ := by rw [transpose_submatrix, hB]; rfl
    have hcycσ : (B.submatrix σ σ).IsCyclicWeightedQuiver :=
      (isCyclicWeightedQuiver_submatrix_equiv_iff σ B).mpr hcyc
    have h02σ : B (σ 0) (σ 2) = -B (σ 2) (σ 0) := congr_fun (congr_fun hB (σ 2)) (σ 0)
    rcases (isCyclicWeightedQuiver_fin_three_iff hBσ).mp hcycσ with
      ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
    · refine ⟨σ, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eq_signedQuiverMatrix_of_skewSymm hBσ, cyclicQuiverMatrix_def,
        ← h01, ← h12, ← h20, abs_of_pos hp, abs_of_pos hq, abs_of_pos hr]
      simp [h02σ]
    · refine ⟨σ, true, ?_⟩
      simp only [↓reduceIte]
      have hnegσ : ((-B).submatrix σ σ)ᵀ = -(-B).submatrix σ σ := by
        rw [transpose_submatrix, transpose_neg, hB, neg_neg]
        ext i j; simp
      rw [eq_signedQuiverMatrix_of_skewSymm hnegσ, cyclicQuiverMatrix_def,
        ← h01, ← h12, ← h20, abs_of_neg hp, abs_of_neg hq, abs_of_neg hr]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [h02σ]
  rcases sortedWeights_perm_cases B with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨Equiv.refl _, h1.symm, h2.symm, h3.symm⟩
  · exact ⟨perm102, by simp [perm102, h10, h1], by simp [perm102, h02, h2],
      by simp [perm102, h21, h3]⟩
  · exact ⟨perm210, by simp [perm210, h21, h1], by simp [perm210, h10, h2],
      by simp [perm210, h02, h3]⟩
  · exact ⟨perm120, by simp [perm120, h1], by simp [perm120, h2], by simp [perm120, h3]⟩
  · exact ⟨perm201, by simp [perm201, h1], by simp [perm201, h2], by simp [perm201, h3]⟩
  · exact ⟨perm021, by simp [perm021, h02, h1], by simp [perm021, h21, h2],
      by simp [perm021, h10, h3]⟩

/-- Every acyclic skew-symmetric `3 × 3` real quiver admits a topological vertex relabeling
`σ : Fin 3 ≃ Fin 3` such that `B.submatrix σ σ = acyclicQuiverMatrix p q r` with `0 ≤ p`,
`0 ≤ q`, `0 ≤ r`. -/
theorem exists_submatrix_eq_acyclicQuiverMatrix_of_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hacyc : B.IsAcyclicWeightedQuiver) :
    ∃ (σ : Fin 3 ≃ Fin 3) (p q r : ℝ),
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ B.submatrix σ σ = acyclicQuiverMatrix p q r := by
  have h10 : B 1 0 = -B 0 1 := congr_fun (congr_fun hB 0) 1
  have h21 : B 2 1 = -B 1 2 := congr_fun (congr_fun hB 1) 2
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  have hncyc : ¬ B.IsCyclicWeightedQuiver := not_isCyclicWeightedQuiver_iff.mpr hacyc
  rw [isCyclicWeightedQuiver_fin_three_iff hB] at hncyc
  push Not at hncyc
  obtain ⟨hpos, hneg⟩ := hncyc
  suffices ∃ σ : Fin 3 ≃ Fin 3,
      0 ≤ (B.submatrix σ σ) 0 1 ∧ 0 ≤ (B.submatrix σ σ) 1 2 ∧ 0 ≤ (B.submatrix σ σ) 0 2 by
    obtain ⟨σ, hp, hq, hr⟩ := this
    have hBσ : (B.submatrix σ σ)ᵀ = -B.submatrix σ σ := by rw [transpose_submatrix, hB]; rfl
    exact ⟨σ, (B.submatrix σ σ) 0 1, (B.submatrix σ σ) 1 2, (B.submatrix σ σ) 0 2, hp, hq, hr,
      eq_signedQuiverMatrix_of_skewSymm hBσ⟩
  rcases le_or_gt 0 (B 0 1) with h01 | h01 <;>
    rcases le_or_gt 0 (B 1 2) with h12 | h12 <;>
    rcases le_or_gt 0 (B 2 0) with h20 | h20
  · rcases eq_or_lt_of_le h01 with h01z | h01'
    · exact ⟨perm120, h12, h20, by simp [perm120, h10, ← h01z]⟩
    · rcases eq_or_lt_of_le h12 with h12z | h12'
      · exact ⟨perm201, h20, h01, by simp [perm201, h21, ← h12z]⟩
      · have h20' : B 2 0 ≤ 0 := hpos h01' h12'
        exact ⟨Equiv.refl _, h01, h12, by simp [h02]; linarith⟩
  · exact ⟨Equiv.refl _, h01, h12, by simp [h02]; linarith⟩
  · exact ⟨perm201, h20, h01, by simp [perm201, h21]; linarith⟩
  · exact ⟨perm021, by simp [perm021, h02]; linarith, by simp [perm021, h21]; linarith, h01⟩
  · exact ⟨perm120, h12, h20, by simp [perm120, h10]; linarith⟩
  · exact ⟨perm102, by simp [perm102, h10]; linarith, by simp [perm102, h02]; linarith, h12⟩
  · exact ⟨perm210, by simp [perm210, h21]; linarith, by simp [perm210, h10]; linarith, h20⟩
  · exact absurd h20 (not_lt_of_ge (hneg h01 h12))

private lemma pos_midWeight_iff {B : Matrix (Fin 3) (Fin 3) ℝ} :
    0 < midWeight B ↔
      (B 0 1 ≠ 0 ∧ B 1 2 ≠ 0) ∨ (B 0 1 ≠ 0 ∧ B 2 0 ≠ 0) ∨ (B 1 2 ≠ 0 ∧ B 2 0 ≠ 0) := by
  have hmn := minWeight_le_midWeight B
  have hmx := midWeight_le_maxWeight B
  constructor
  · intro hpos
    by_contra hnot; push Not at hnot; obtain ⟨h1, h2, h3⟩ := hnot
    by_cases ha : B 0 1 = 0
    · by_cases hb : B 1 2 = 0
      · have : midWeight B = 0 := by simp [midWeight_def, maxWeight_def, minWeight_def, ha, hb]
        linarith
      · have hc : B 2 0 = 0 := h3 hb
        have : midWeight B = 0 := by simp [midWeight_def, maxWeight_def, minWeight_def, ha, hc]
        linarith
    · have hb : B 1 2 = 0 := h1 ha
      have hc : B 2 0 = 0 := h2 ha
      have : midWeight B = 0 := by simp [midWeight_def, maxWeight_def, minWeight_def, hb, hc]
      linarith
  · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
    · have := abs_pos.mpr ha; have := abs_pos.mpr hb; have := abs_nonneg (B 2 0)
      rcases sortedWeights_perm_cases B with
        ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> linarith
    · have := abs_pos.mpr ha; have := abs_pos.mpr hc; have := abs_nonneg (B 1 2)
      rcases sortedWeights_perm_cases B with
        ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> linarith
    · have := abs_pos.mpr hb; have := abs_pos.mpr hc; have := abs_nonneg (B 0 1)
      rcases sortedWeights_perm_cases B with
        ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> linarith

/-- A skew-symmetric `3 × 3` real quiver is connected iff `0 < midWeight B` (at least two of the
three edges have nonzero weight). -/
theorem isConnectedWeightedQuiver_fin_three_iff {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    B.IsConnectedWeightedQuiver ↔ 0 < midWeight B := by
  have h10 : B 1 0 = -B 0 1 := congr_fun (congr_fun hB 0) 1
  have h21 : B 2 1 = -B 1 2 := congr_fun (congr_fun hB 1) 2
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  rw [pos_midWeight_iff, isConnectedWeightedQuiver_iff,
    SimpleGraph.connected_iff_exists_forall_reachable]
  constructor
  · rintro ⟨v, hv⟩
    have hreach : ∀ a b : Fin 3, B.quiverSupportGraph.Reachable a b := fun a b ↦
      (hv a).symm.trans (hv b)
    by_contra hnot; push Not at hnot; obtain ⟨h1, h2, h3⟩ := hnot
    by_cases ha : B 0 1 = 0
    · by_cases hb : B 1 2 = 0
      · have no1 : ∀ w : Fin 3, ¬ B.quiverSupportGraph.Adj 1 w := by
          intro w; fin_cases w <;> simp [quiverSupportGraph_adj, ha, hb, h10, h21]
        rcases hreach 1 0 with ⟨p⟩
        cases p with
        | @cons _ w _ hab _ => exact no1 w hab
      · have hc : B 2 0 = 0 := h3 hb
        have no0 : ∀ w : Fin 3, ¬ B.quiverSupportGraph.Adj 0 w := by
          intro w; fin_cases w <;> simp [quiverSupportGraph_adj, ha, hc, h10, h02]
        rcases hreach 0 1 with ⟨p⟩
        cases p with
        | @cons _ w _ hab _ => exact no0 w hab
    · have hb : B 1 2 = 0 := h1 ha
      have hc : B 2 0 = 0 := h2 ha
      have no2 : ∀ w : Fin 3, ¬ B.quiverSupportGraph.Adj 2 w := by
        intro w; fin_cases w <;> simp [quiverSupportGraph_adj, hb, hc, h21, h02]
      rcases hreach 2 0 with ⟨p⟩
      cases p with
      | @cons _ w _ hab _ => exact no2 w hab
  · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
    · refine ⟨1, fun w ↦ ?_⟩
      fin_cases w
      · exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj 1 0).mpr ⟨by decide, Or.inr ha⟩)
      · exact .rfl
      · exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj 1 2).mpr ⟨by decide, Or.inl hb⟩)
    · refine ⟨0, fun w ↦ ?_⟩
      fin_cases w
      · exact .rfl
      · exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj 0 1).mpr ⟨by decide, Or.inl ha⟩)
      · exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj 0 2).mpr ⟨by decide, Or.inr hc⟩)
    · refine ⟨2, fun w ↦ ?_⟩
      fin_cases w
      · exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj 2 0).mpr ⟨by decide, Or.inl hc⟩)
      · exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj 2 1).mpr ⟨by decide, Or.inr hb⟩)
      · exact .rfl

/-- Every disconnected skew-symmetric `3 × 3` real quiver mutates to `B` or `-B` at each vertex. -/
theorem orderedMatrixMutation_of_not_isConnected {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hdis : ¬ B.IsConnectedWeightedQuiver) (k : Fin 3) :
    B.orderedMatrixMutation k = B ∨ B.orderedMatrixMutation k = -B := by
  have hnot_pair : ¬ ((B 0 1 ≠ 0 ∧ B 1 2 ≠ 0) ∨ (B 0 1 ≠ 0 ∧ B 2 0 ≠ 0) ∨
      (B 1 2 ≠ 0 ∧ B 2 0 ≠ 0)) :=
    fun h ↦ hdis ((isConnectedWeightedQuiver_fin_three_iff hB).mpr (pos_midWeight_iff.mpr h))
  push Not at hnot_pair
  obtain ⟨h1, h2, h3⟩ := hnot_pair
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  set x := B 0 1
  set y := B 1 2
  set z := B 0 2
  have hBeq : B = signedQuiverMatrix x y z := eq_signedQuiverMatrix_of_skewSymm hB
  by_cases ha : x = 0
  · by_cases hb : y = 0
    · rw [hBeq, ha, hb]
      fin_cases k
      · right; refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]; ring
      · left; refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]
      · right; refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]; ring
    · have hc : B 2 0 = 0 := h3 hb
      have hc' : z = 0 := by linarith
      rw [hBeq, ha, hc']
      fin_cases k
      · left; refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]
      · right; refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]; ring
      · right; refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]; ring
  · have hb : y = 0 := h1 ha
    have hc : B 2 0 = 0 := h2 ha
    have hc' : z = 0 := by linarith
    rw [hBeq, hb, hc']
    fin_cases k
    · right; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]; ring
    · right; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]; ring
    · left; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply]

theorem subset_pair_of_not_isConnected {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hdis : ¬ B.IsConnectedWeightedQuiver) :
    B.orderedMutationClass ⊆ {B, -B} := by
  suffices ∀ (v : List (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      Aᵀ = -A → ¬ A.IsConnectedWeightedQuiver →
        (A.orderedMatrixAtWord v = A ∨ A.orderedMatrixAtWord v = -A) by
    intro A hA
    rcases mem_orderedMutationClass_iff.mp hA with ⟨w, rfl⟩
    exact this w B hB hdis
  intro v
  induction v with
  | nil => intro A _ _; left; exact A.orderedMatrixAtWord_nil
  | cons m v ihv =>
    intro A hAs hAdis
    rw [orderedMatrixAtWord_cons]
    rcases orderedMatrixMutation_of_not_isConnected hAs hAdis m with heq | heq
    · rw [heq]; exact ihv A hAs hAdis
    · rw [heq, orderedMatrixAtWord_neg]
      rcases ihv A hAs hAdis with h | h <;> rw [h]
      · right; rfl
      · left; exact neg_neg A

/-- Every disconnected skew-symmetric `3 × 3` real quiver is mutation-finite and mutation-bounded.
-/
theorem isMutationBounded_of_not_isConnected {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hdis : ¬ B.IsConnectedWeightedQuiver) :
    B.IsMutationFinite ∧ B.IsMutationBounded ∧
      B.mutationClassNorm = ENNReal.ofReal B.quiverNorm := by
  have hsub := subset_pair_of_not_isConnected hB hdis
  have hfin : B.IsMutationFinite :=
    isMutationFinite_iff.mpr (((Set.finite_singleton (-B)).insert B).subset hsub)
  refine ⟨hfin, hfin.isMutationBounded,
    le_antisymm ?_ B.ennreal_ofReal_quiverNorm_le_mutationClassNorm⟩
  rw [mutationClassNorm_le_ofReal_iff B.quiverNorm_nonneg]
  intro B' hB'
  rcases hsub hB' with rfl | rfl <;> simp

end Papers.arxiv_2505_16955
