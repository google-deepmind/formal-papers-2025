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

public import PaperLib.Algebra.ClusterAlgebra.Pentagon
public import Papers.arxiv_2505_16955.Basic

/-!
# The Markov Constant, Mutation Invariance, and the Markov Quiver

Defines the cyclic and acyclic Markov polynomials and the Markov constant $C(B)$ of a rank-3 real
quiver `B : Matrix (Fin 3) (Fin 3) ℝ` (`arXiv:2505.16955v3`, Section 1.2), proves its invariance
under single-step mutation and across the entire mutation class, provides explicit mutation formulas
for canonical cyclic and acyclic rank-3 quivers, and characterizes the Markov quiver $(2, 2, 2)$ and
its mutation class.

## Main declarations

- `Papers.arxiv_2505_16955.cyclicMarkov`, `Papers.arxiv_2505_16955.acyclicMarkov`,
  `Papers.arxiv_2505_16955.markovConstant`
- `Papers.arxiv_2505_16955.markovConstant_orderedMatrixMutation`,
  `Papers.arxiv_2505_16955.markovConstant_of_mem_orderedMutationClass`
- `Papers.arxiv_2505_16955.orderedMatrixMutation_cyclicQuiverMatrix_zero`,
  `Papers.arxiv_2505_16955.orderedMatrixMutation_cyclicQuiverMatrix_one`,
  `Papers.arxiv_2505_16955.orderedMatrixMutation_cyclicQuiverMatrix_two`,
  `Papers.arxiv_2505_16955.orderedMatrixMutation_acyclicQuiverMatrix_one`
- `Papers.arxiv_2505_16955.markovQuiver`, `Papers.arxiv_2505_16955.markovQuiver_eq_map_intCast`,
  `Papers.arxiv_2505_16955.IsMarkovQuiver`,
  `Papers.arxiv_2505_16955.orderedMutationClass_of_isMarkovQuiver`,
  `Papers.arxiv_2505_16955.isMutationBounded_of_isMarkovQuiver`

## Source correspondence

- `main.tex` lines 262--268 (definition and mutation invariance of the Markov constant $C(Q)$):
  `cyclicMarkov`, `acyclicMarkov`, `markovConstant`, `markovConstant_orderedMatrixMutation`,
  `markovConstant_of_mem_orderedMutationClass`.
- `main.tex` lines 279--282, 525, 662 (Markov quiver $(2, 2, 2)$, $C = 4$, boundedness):
  `markovQuiver`, `IsMarkovQuiver`, `orderedMutationClass_of_isMarkovQuiver`,
  `isMutationBounded_of_isMarkovQuiver`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix
open scoped ENNReal

/-! ### 1. Markov Constant and Mutation Invariance -/

/-- Cyclic Markov polynomial $p^2 + q^2 + r^2 - pqr$. -/
def cyclicMarkov (p q r : ℝ) : ℝ := p ^ 2 + q ^ 2 + r ^ 2 - p * q * r

/-- Acyclic Markov polynomial $p^2 + q^2 + r^2 + pqr$. -/
def acyclicMarkov (p q r : ℝ) : ℝ := p ^ 2 + q ^ 2 + r ^ 2 + p * q * r

theorem cyclicMarkov_def (p q r : ℝ) :
    cyclicMarkov p q r = p ^ 2 + q ^ 2 + r ^ 2 - p * q * r := by rfl

theorem acyclicMarkov_def (p q r : ℝ) :
    acyclicMarkov p q r = p ^ 2 + q ^ 2 + r ^ 2 + p * q * r := by rfl

/-- The Markov constant $C(B)$ of a rank-3 real quiver `B : Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def markovConstant (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := by
  classical
  exact if B.IsCyclicWeightedQuiver then
    cyclicMarkov |B 0 1| |B 1 2| |B 2 0|
  else
    acyclicMarkov |B 0 1| |B 1 2| |B 2 0|

theorem markovConstant_of_isCyclic {B : Matrix (Fin 3) (Fin 3) ℝ} (h : B.IsCyclicWeightedQuiver) :
    markovConstant B = cyclicMarkov |B 0 1| |B 1 2| |B 2 0| := by
  classical simp [markovConstant, h]

theorem markovConstant_of_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : B.IsAcyclicWeightedQuiver) :
    markovConstant B = acyclicMarkov |B 0 1| |B 1 2| |B 2 0| := by
  classical simp [markovConstant, not_isCyclicWeightedQuiver_iff.mpr h]

theorem markovConstant_eq_sorted_of_isCyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hcyc : B.IsCyclicWeightedQuiver) :
    markovConstant B = cyclicMarkov (maxWeight B) (midWeight B) (minWeight B) := by
  have hsq := sum_sq_sortedWeights B
  have hpr := prod_sortedWeights B
  rw [markovConstant_of_isCyclic hcyc, cyclicMarkov_def, cyclicMarkov_def]
  simp only [sq_abs]
  linarith

theorem markovConstant_eq_sorted_of_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hacyc : B.IsAcyclicWeightedQuiver) :
    markovConstant B = acyclicMarkov (maxWeight B) (midWeight B) (minWeight B) := by
  have hsq := sum_sq_sortedWeights B
  have hpr := prod_sortedWeights B
  rw [markovConstant_of_isAcyclic hacyc, acyclicMarkov_def, acyclicMarkov_def]
  simp only [sq_abs]
  linarith

theorem markovConstant_neg {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    markovConstant (-B) = markovConstant B := by
  by_cases hcyc : B.IsCyclicWeightedQuiver
  · rw [markovConstant_of_isCyclic ((isCyclicWeightedQuiver_neg_iff hB).mpr hcyc),
      markovConstant_of_isCyclic hcyc]
    simp
  · have hacyc := not_isCyclicWeightedQuiver_iff.mp hcyc
    rw [markovConstant_of_isAcyclic ((isAcyclicWeightedQuiver_neg_iff hB).mpr hacyc),
      markovConstant_of_isAcyclic hacyc]
    simp

theorem markovConstant_submatrix_equiv {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (σ : Fin 3 ≃ Fin 3) : markovConstant (B.submatrix σ σ) = markovConstant B := by
  obtain ⟨hmx, hmd, hmn⟩ := sortedWeights_submatrix_equiv hB σ
  by_cases hcyc : B.IsCyclicWeightedQuiver
  · rw [markovConstant_eq_sorted_of_isCyclic ((isCyclicWeightedQuiver_submatrix_equiv_iff σ B).mpr
      hcyc), markovConstant_eq_sorted_of_isCyclic hcyc, hmx, hmd, hmn]
  · have hacyc := not_isCyclicWeightedQuiver_iff.mp hcyc
    rw [markovConstant_eq_sorted_of_isAcyclic
      ((isAcyclicWeightedQuiver_submatrix_equiv_iff σ B).mpr hacyc),
      markovConstant_eq_sorted_of_isAcyclic hacyc, hmx, hmd, hmn]

private lemma markovConstant_mutation_one_nonneg {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hx0 : 0 ≤ B 0 1) : markovConstant (B.orderedMatrixMutation 1) = markovConstant B := by
  let x := B 0 1
  let y := B 1 2
  let z := B 2 0
  have hz : B 0 2 = -z := congr_fun (congr_fun hB 2) 0
  have hBeq : B = signedQuiverMatrix x y (-z) := by
    rw [← hz]; exact eq_signedQuiverMatrix_of_skewSymm hB
  have hmut : B.orderedMatrixMutation 1 =
      signedQuiverMatrix (-x) (-y) (-z + x⁺ * y⁺ - x⁻ * y⁻) := by
    rw [hBeq]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [orderedMatrixMutation_apply] <;> ring
  have hmut_skew : (B.orderedMatrixMutation 1)ᵀ = -B.orderedMatrixMutation 1 :=
    skewSymm_orderedMatrixMutation hB 1
  have h01' : (B.orderedMatrixMutation 1) 0 1 = -x := by rw [hmut]; simp
  have h12' : (B.orderedMatrixMutation 1) 1 2 = -y := by rw [hmut]; simp
  have h20' : (B.orderedMatrixMutation 1) 2 0 = z - x⁺ * y⁺ + x⁻ * y⁻ := by
    rw [hmut, signedQuiverMatrix_two_zero]; ring
  obtain hxz | hx := eq_or_lt_of_le (show 0 ≤ x from hx0)
  · have hz' : (B.orderedMatrixMutation 1) 2 0 = z := by simp [h20', ← hxz]
    have hacyc : B.IsAcyclicWeightedQuiver := by
      rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hB]
      change ¬ ((0 < x ∧ _ ∧ _) ∨ (x < 0 ∧ _ ∧ _))
      simp [← hxz]
    have hacyc' : (B.orderedMatrixMutation 1).IsAcyclicWeightedQuiver := by
      rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hmut_skew, h01']
      simp [← hxz]
    rw [markovConstant_of_isAcyclic hacyc', markovConstant_of_isAcyclic hacyc,
      h01', h12', hz', acyclicMarkov_def, acyclicMarkov_def]
    change |-x| ^ 2 + |-y| ^ 2 + |z| ^ 2 + |-x| * |-y| * |z| =
      |x| ^ 2 + |y| ^ 2 + |z| ^ 2 + |x| * |y| * |z|
    simp [← hxz]
  · rcases le_or_gt y 0 with hy | hy
    · have hz' : (B.orderedMatrixMutation 1) 2 0 = z := by
        rw [h20', posPart_eq_zero.mpr hy, negPart_eq_zero.mpr hx.le]; ring
      have hacyc : B.IsAcyclicWeightedQuiver := by
        rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hB]
        change ¬ ((0 < x ∧ 0 < y ∧ 0 < z) ∨ (x < 0 ∧ y < 0 ∧ z < 0))
        rintro (⟨_, hy', _⟩ | ⟨hx', _, _⟩) <;> linarith
      have hacyc' : (B.orderedMatrixMutation 1).IsAcyclicWeightedQuiver := by
        rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hmut_skew,
          h01', h12']
        rintro (⟨hx', _, _⟩ | ⟨_, hy', _⟩) <;> linarith
      rw [markovConstant_of_isAcyclic hacyc', markovConstant_of_isAcyclic hacyc,
        h01', h12', hz', acyclicMarkov_def, acyclicMarkov_def]
      change |-x| ^ 2 + |-y| ^ 2 + |z| ^ 2 + |-x| * |-y| * |z| =
        |x| ^ 2 + |y| ^ 2 + |z| ^ 2 + |x| * |y| * |z|
      simp
    · have hz' : (B.orderedMatrixMutation 1) 2 0 = z - x * y := by
        rw [h20', posPart_eq_self.mpr hx.le, posPart_eq_self.mpr hy.le,
          negPart_eq_zero.mpr hx.le]; ring
      rcases le_or_gt z 0 with hz0 | hz0
      · have hacyc : B.IsAcyclicWeightedQuiver := by
          rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hB]
          change ¬ ((0 < x ∧ 0 < y ∧ 0 < z) ∨ (x < 0 ∧ y < 0 ∧ z < 0))
          rintro (⟨_, _, hz''⟩ | ⟨hx', _, _⟩) <;> linarith
        have hzp : z - x * y < 0 := by nlinarith
        have hcyc' : (B.orderedMatrixMutation 1).IsCyclicWeightedQuiver :=
          (isCyclicWeightedQuiver_fin_three_iff hmut_skew).mpr
            (Or.inr ⟨by rw [h01']; linarith, by rw [h12']; linarith, by rw [hz']; exact hzp⟩)
        rw [markovConstant_of_isCyclic hcyc', markovConstant_of_isAcyclic hacyc,
          h01', h12', hz', cyclicMarkov_def, acyclicMarkov_def]
        change |-x| ^ 2 + |-y| ^ 2 + |z - x * y| ^ 2 - |-x| * |-y| * |z - x * y| =
          |x| ^ 2 + |y| ^ 2 + |z| ^ 2 + |x| * |y| * |z|
        simp only [abs_neg, abs_of_pos hx, abs_of_pos hy, abs_of_neg hzp, abs_of_nonpos hz0]
        ring
      · have hcyc : B.IsCyclicWeightedQuiver :=
          (isCyclicWeightedQuiver_fin_three_iff hB).mpr (Or.inl ⟨hx, hy, hz0⟩)
        rcases lt_or_ge (z - x * y) 0 with hzp | hzp
        · have hcyc' : (B.orderedMatrixMutation 1).IsCyclicWeightedQuiver :=
            (isCyclicWeightedQuiver_fin_three_iff hmut_skew).mpr
              (Or.inr ⟨by rw [h01']; linarith, by rw [h12']; linarith, by rw [hz']; exact hzp⟩)
          rw [markovConstant_of_isCyclic hcyc', markovConstant_of_isCyclic hcyc,
            h01', h12', hz', cyclicMarkov_def, cyclicMarkov_def]
          change |-x| ^ 2 + |-y| ^ 2 + |z - x * y| ^ 2 - |-x| * |-y| * |z - x * y| =
            |x| ^ 2 + |y| ^ 2 + |z| ^ 2 - |x| * |y| * |z|
          simp only [abs_neg, abs_of_pos hx, abs_of_pos hy, abs_of_neg hzp, abs_of_pos hz0]
          ring
        · have hacyc' : (B.orderedMatrixMutation 1).IsAcyclicWeightedQuiver := by
            rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hmut_skew,
              h01', h12', hz']
            rintro (⟨hx', _, _⟩ | ⟨_, _, hz''⟩) <;> linarith
          rw [markovConstant_of_isAcyclic hacyc', markovConstant_of_isCyclic hcyc,
            h01', h12', hz', acyclicMarkov_def, cyclicMarkov_def]
          change |-x| ^ 2 + |-y| ^ 2 + |z - x * y| ^ 2 + |-x| * |-y| * |z - x * y| =
            |x| ^ 2 + |y| ^ 2 + |z| ^ 2 - |x| * |y| * |z|
          simp only [abs_neg, abs_of_pos hx, abs_of_pos hy, abs_of_nonneg hzp, abs_of_pos hz0]
          ring

/-- The Markov constant $C(B)$ is invariant under single-step quiver mutation in any direction
`k : Fin 3`. -/
theorem markovConstant_orderedMatrixMutation {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (k : Fin 3) : markovConstant (B.orderedMatrixMutation k) = markovConstant B := by
  have hmut1 : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A →
      markovConstant (A.orderedMatrixMutation 1) = markovConstant A := by
    intro A hA
    rcases le_or_gt 0 (A 0 1) with hx | hx
    · exact markovConstant_mutation_one_nonneg hA hx
    · have hnegA : (-A)ᵀ = -(-A) := by rw [transpose_neg, hA]
      have h1 := markovConstant_mutation_one_nonneg hnegA (by simp; linarith)
      rw [orderedMatrixMutation_neg,
        markovConstant_neg (skewSymm_orderedMatrixMutation hA 1), markovConstant_neg hA] at h1
      exact h1
  fin_cases k
  · have hσ : (B.submatrix perm201 perm201)ᵀ = -B.submatrix perm201 perm201 := by
      rw [transpose_submatrix, hB]; rfl
    have h1 := hmut1 (B.submatrix perm201 perm201) hσ
    have hp0 : perm201 1 = 0 := rfl
    rw [orderedMatrixMutation_submatrix_equiv perm201 B 1,
      markovConstant_submatrix_equiv (skewSymm_orderedMatrixMutation hB (perm201 1)),
      markovConstant_submatrix_equiv hB, hp0] at h1
    exact h1
  · exact hmut1 B hB
  · have hσ : (B.submatrix perm120 perm120)ᵀ = -B.submatrix perm120 perm120 := by
      rw [transpose_submatrix, hB]; rfl
    have h1 := hmut1 (B.submatrix perm120 perm120) hσ
    have hp2 : perm120 1 = 2 := rfl
    rw [orderedMatrixMutation_submatrix_equiv perm120 B 1,
      markovConstant_submatrix_equiv (skewSymm_orderedMatrixMutation hB (perm120 1)),
      markovConstant_submatrix_equiv hB, hp2] at h1
    exact h1

/-- The Markov constant $C(B)$ is constant across the entire mutation class of a skew-symmetric
rank-3 real quiver `B`. -/
theorem markovConstant_of_mem_orderedMutationClass {B B' : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hB' : B' ∈ B.orderedMutationClass) :
    markovConstant B' = markovConstant B := by
  suffices ∀ (w : List (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      Aᵀ = -A → markovConstant (A.orderedMatrixAtWord w) = markovConstant A by
    rcases mem_orderedMutationClass_iff.mp hB' with ⟨w, rfl⟩
    exact this w B hB
  intro w
  induction w with
  | nil => intro A _; simp
  | cons k w ih =>
    intro A hA
    rw [orderedMatrixAtWord_cons, ih _ (skewSymm_orderedMatrixMutation hA k),
      markovConstant_orderedMatrixMutation hA k]

/-! ### 2. Explicit Mutation Formulas and the Markov Quiver -/

/-- Mutating `cyclicQuiverMatrix p q r` (`0 ≤ p`, `0 ≤ r`) at vertex `0` (opposite `q`) yields
`signedQuiverMatrix (-p) (q - p * r) r`. -/
theorem orderedMatrixMutation_cyclicQuiverMatrix_zero {p q r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (cyclicQuiverMatrix p q r).orderedMatrixMutation 0 =
      signedQuiverMatrix (-p) (q - p * r) r := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [orderedMatrixMutation_apply, cyclicQuiverMatrix_def, posPart_eq_self.mpr hp,
      posPart_eq_self.mpr hr, negPart_eq_zero.mpr hp, negPart_eq_zero.mpr hr]
  ring

/-- Mutating `cyclicQuiverMatrix p q r` (`0 ≤ p`, `0 ≤ q`) at vertex `1` (opposite `r`) yields
`signedQuiverMatrix (-p) (-q) (p * q - r)`. -/
theorem orderedMatrixMutation_cyclicQuiverMatrix_one {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (cyclicQuiverMatrix p q r).orderedMatrixMutation 1 =
      signedQuiverMatrix (-p) (-q) (p * q - r) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [orderedMatrixMutation_apply, cyclicQuiverMatrix_def, posPart_eq_self.mpr hp,
      posPart_eq_self.mpr hq, negPart_eq_zero.mpr hp, negPart_eq_zero.mpr hq] <;> ring

/-- Mutating `cyclicQuiverMatrix p q r` (`0 ≤ q`, `0 ≤ r`) at vertex `2` (opposite `p`) yields
`signedQuiverMatrix (p - q * r) (-q) r`. -/
theorem orderedMatrixMutation_cyclicQuiverMatrix_two {p q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (cyclicQuiverMatrix p q r).orderedMatrixMutation 2 =
      signedQuiverMatrix (p - q * r) (-q) r := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [orderedMatrixMutation_apply, cyclicQuiverMatrix_def, posPart_eq_self.mpr hq,
      posPart_eq_self.mpr hr, negPart_eq_zero.mpr hq, negPart_eq_zero.mpr hr] <;> ring

/-- Mutating `acyclicQuiverMatrix p q r` (`0 ≤ p`, `0 ≤ q`) at the middle vertex `1` yields
`signedQuiverMatrix (-p) (-q) (p * q + r)` (cyclic with weights `p, q, p * q + r` when `p, q > 0`,
`r ≥ 0`). -/
theorem orderedMatrixMutation_acyclicQuiverMatrix_one {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (acyclicQuiverMatrix p q r).orderedMatrixMutation 1 =
      signedQuiverMatrix (-p) (-q) (p * q + r) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [orderedMatrixMutation_apply, acyclicQuiverMatrix_def, posPart_eq_self.mpr hp,
      posPart_eq_self.mpr hq, negPart_eq_zero.mpr hp, negPart_eq_zero.mpr hq] <;> ring

/-- The cyclic rank-3 Markov quiver with weights `(2, 2, 2)`. -/
def markovQuiver : Matrix (Fin 3) (Fin 3) ℝ := cyclicQuiverMatrix 2 2 2

theorem markovQuiver_def : markovQuiver = cyclicQuiverMatrix 2 2 2 := by rfl

/-- `markovQuiver` equals the real cast of `TauCeti.markovExchangeMatrix`. -/
theorem markovQuiver_eq_map_intCast :
    markovQuiver = TauCeti.markovExchangeMatrix.map Int.cast := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [markovQuiver_def, cyclicQuiverMatrix_def, TauCeti.markovExchangeMatrix_apply]

/-- `IsMarkovQuiver B` holds when `B` is a cyclic rank-3 quiver whose three edge weights are all
equal to `2`. -/
def IsMarkovQuiver (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  B.IsCyclicWeightedQuiver ∧ |B 0 1| = 2 ∧ |B 1 2| = 2 ∧ |B 2 0| = 2

theorem isMarkovQuiver_def (B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsMarkovQuiver B ↔ B.IsCyclicWeightedQuiver ∧ |B 0 1| = 2 ∧ |B 1 2| = 2 ∧ |B 2 0| = 2 := by
  rfl

@[simp, grind =] theorem isMarkovQuiver_iff {B : Matrix (Fin 3) (Fin 3) ℝ} :
    IsMarkovQuiver B ↔ B.IsCyclicWeightedQuiver ∧ |B 0 1| = 2 ∧ |B 1 2| = 2 ∧ |B 2 0| = 2 := by
  rfl

theorem isMarkovQuiver_iff_sorted {B : Matrix (Fin 3) (Fin 3) ℝ} :
    IsMarkovQuiver B ↔
      B.IsCyclicWeightedQuiver ∧ maxWeight B = 2 ∧ midWeight B = 2 ∧ minWeight B = 2 := by
  refine ⟨fun ⟨hcyc, h1, h2, h3⟩ ↦ ⟨hcyc, ?_⟩, fun ⟨hcyc, hmx, hmd, hmn⟩ ↦ ⟨hcyc, ?_⟩⟩
  · simp [maxWeight_def, midWeight_def, minWeight_def, h1, h2, h3]
  · rcases sortedWeights_perm_cases B with
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
      exact ⟨by linarith, by linarith, by linarith⟩

theorem skewSymm_markovQuiver : markovQuiverᵀ = -markovQuiver :=
  skewSymm_cyclicQuiverMatrix 2 2 2

theorem isMarkovQuiver_markovQuiver : IsMarkovQuiver markovQuiver := by
  rw [isMarkovQuiver_iff]
  refine ⟨isCyclicWeightedQuiver_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp [markovQuiver_def]

theorem eq_or_neg_markovQuiver_of_isMarkovQuiver {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hM : IsMarkovQuiver B) : B = markovQuiver ∨ B = -markovQuiver := by
  obtain ⟨hcyc, h1, h2, h3⟩ := hM
  have hBeq := eq_signedQuiverMatrix_of_skewSymm hB
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  rcases (isCyclicWeightedQuiver_fin_three_iff hB).mp hcyc with
    ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
  · left
    rw [abs_of_pos hp] at h1; rw [abs_of_pos hq] at h2; rw [abs_of_pos hr] at h3
    rw [hBeq, h1, h2, h02, h3, markovQuiver_def, cyclicQuiverMatrix_def]
  · right
    rw [abs_of_neg hp] at h1; rw [abs_of_neg hq] at h2; rw [abs_of_neg hr] at h3
    have e1 : B 0 1 = -2 := by linarith
    have e2 : B 1 2 = -2 := by linarith
    have e3 : B 0 2 = 2 := by linarith
    rw [hBeq, e1, e2, e3, markovQuiver_def, cyclicQuiverMatrix_def, neg_signedQuiverMatrix]
    norm_num

theorem orderedMatrixMutation_markovQuiver (k : Fin 3) :
    markovQuiver.orderedMatrixMutation k = -markovQuiver := by
  rw [markovQuiver_eq_map_intCast, orderedMatrixMutation_map_intCast,
    TauCeti.matrixMutation_markovExchangeMatrix]
  ext i j
  simp

/-- Every quiver satisfying `IsMarkovQuiver` has mutation class `{B, -B}`. -/
theorem orderedMutationClass_of_isMarkovQuiver {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hM : IsMarkovQuiver B) : B.orderedMutationClass = {B, -B} := by
  have hmut : ∀ k : Fin 3, B.orderedMatrixMutation k = -B := by
    intro k
    rcases eq_or_neg_markovQuiver_of_isMarkovQuiver hB hM with rfl | rfl
    · exact orderedMatrixMutation_markovQuiver k
    · rw [orderedMatrixMutation_neg, orderedMatrixMutation_markovQuiver]
  have hword : ∀ (w : List (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ k, A.orderedMatrixMutation k = -A) →
        (A.orderedMatrixAtWord w = A ∨ A.orderedMatrixAtWord w = -A) := by
    intro w
    induction w with
    | nil => intro A _; left; exact A.orderedMatrixAtWord_nil
    | cons k w ih =>
      intro A hAm
      have hnegAm : ∀ m : Fin 3, (-A).orderedMatrixMutation m = -(-A) := fun m ↦ by
        rw [orderedMatrixMutation_neg, hAm m]
      rw [orderedMatrixAtWord_cons, hAm k]
      rcases ih (-A) hnegAm with h | h <;> rw [h]
      · right; rfl
      · left; exact neg_neg A
  ext A
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases mem_orderedMutationClass_iff.mp hA with ⟨w, rfl⟩
    exact hword w B hmut
  · rintro (h | h) <;> rw [h]
    · exact B.self_mem_orderedMutationClass
    · rw [← hmut 0]; exact B.orderedMatrixMutation_mem_orderedMutationClass 0

theorem isMarkovQuiver_iff_of_mem {B B' : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hmem : B' ∈ B.orderedMutationClass) : IsMarkovQuiver B' ↔ IsMarkovQuiver B := by
  refine ⟨fun hM' ↦ ?_, fun hM ↦ ?_⟩
  · have hmem' : B ∈ B'.orderedMutationClass := by
      rw [orderedMutationClass_eq_of_mem hmem]
      exact B.self_mem_orderedMutationClass
    have hB' := skewSymm_of_mem_orderedMutationClass hB hmem
    rcases (orderedMutationClass_of_isMarkovQuiver hB' hM' ▸ hmem' : B ∈ {B', -B'}) with
      rfl | rfl
    · exact hM'
    · obtain ⟨hcyc, h1, h2, h3⟩ := hM'
      exact ⟨(isCyclicWeightedQuiver_neg_iff hB').mpr hcyc, by simpa, by simpa, by simpa⟩
  · rcases (orderedMutationClass_of_isMarkovQuiver hB hM ▸ hmem : B' ∈ {B, -B}) with
      rfl | rfl
    · exact hM
    · obtain ⟨hcyc, h1, h2, h3⟩ := hM
      exact ⟨(isCyclicWeightedQuiver_neg_iff hB).mpr hcyc, by simpa, by simpa, by simpa⟩

/-- Every quiver satisfying `IsMarkovQuiver` has `markovConstant B = 4`, is connected,
mutation-finite, mutation-cyclic, and mutation-bounded with `B.mutationClassNorm = 2`. -/
theorem isMutationBounded_of_isMarkovQuiver {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hM : IsMarkovQuiver B) :
    markovConstant B = 4 ∧ B.IsConnectedWeightedQuiver ∧ B.IsMutationFinite ∧
      ¬ B.IsMutationAcyclic ∧ B.IsMutationBounded ∧ B.mutationClassNorm = 2 := by
  obtain ⟨hcyc, h1, h2, h3⟩ := hM
  have hmc : markovConstant B = 4 := by
    rw [markovConstant_of_isCyclic hcyc, h1, h2, h3, cyclicMarkov_def]; norm_num
  have hconn : B.IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hB,
      (isMarkovQuiver_iff_sorted.mp ⟨hcyc, h1, h2, h3⟩).2.2.1]; norm_num
  have hcls := orderedMutationClass_of_isMarkovQuiver hB ⟨hcyc, h1, h2, h3⟩
  have hfin : B.IsMutationFinite := by
    rw [isMutationFinite_iff, hcls]
    exact (Set.finite_singleton (-B)).insert B
  have hnacyc : ¬ B.IsMutationAcyclic := by
    rw [isMutationAcyclic_iff, hcls]
    rintro ⟨B', rfl | rfl, hacyc⟩
    · exact not_isAcyclicWeightedQuiver_iff.mpr hcyc hacyc
    · exact not_isAcyclicWeightedQuiver_iff.mpr ((isCyclicWeightedQuiver_neg_iff hB).mpr hcyc)
        hacyc
  have hnorm : B.quiverNorm = 2 := by
    rw [← maxWeight_eq_quiverNorm hB,
      (isMarkovQuiver_iff_sorted.mp ⟨hcyc, h1, h2, h3⟩).2.1]
  have hmcn : B.mutationClassNorm = 2 := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2]
    refine le_antisymm ?_ (by rw [← hnorm]; exact B.ennreal_ofReal_quiverNorm_le_mutationClassNorm)
    rw [mutationClassNorm_le_ofReal_iff (by norm_num), hcls]
    rintro B' (rfl | rfl) <;> simp [hnorm]
  exact ⟨hmc, hconn, hfin, hnacyc, isMutationBounded_iff.mpr (by rw [hmcn]; norm_num), hmcn⟩

end Papers.arxiv_2505_16955
