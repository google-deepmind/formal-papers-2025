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

public import Papers.arxiv_2505_16955.PreliminaryAndLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Mutation Opposite the Minimal Weight and Exponential Growth Bound

Formalizes the opposite-minimal-weight mutation operator $\mu_*$ and Lemma 2.5
(`\label{lem:mu_*}`, Equation (3) `\label{eq:Markov_inequality}`, `main.tex` lines 558--627) of
`arXiv:2505.16955v3`, together with a concrete counterexample (`lem25_upper_bound_counterexample`)
to the standalone upper-bound clause $p_i \le 2$ and the sharp invariant
$p_i \le 2 \vee q_i > \sqrt{2}$ (`muStar_invariant`) establishing Equation (3) unconditionally
for all $i \ge 0$.

## Main declarations

- `Papers.arxiv_2505_16955.oppEdgeWeight`, `Papers.arxiv_2505_16955.IsOppMinWeightVertex`,
  `Papers.arxiv_2505_16955.oppMinWeightVertex`,
  `Papers.arxiv_2505_16955.iterOppMinWeightMutation`
- `Papers.arxiv_2505_16955.muStarTriple`, `Papers.arxiv_2505_16955.muStarP`,
  `Papers.arxiv_2505_16955.muStarQ`, `Papers.arxiv_2505_16955.muStarR`
- `Papers.arxiv_2505_16955.orderedMatrixMutation_of_isOppMinWeightVertex`,
  `Papers.arxiv_2505_16955.lem25_upper_bound_counterexample`
- `Papers.arxiv_2505_16955.muStar_invariant`, `Papers.arxiv_2505_16955.muStar_sub_le_next_p`,
  `Papers.arxiv_2505_16955.muStar_markov_inequality`,
  `Papers.arxiv_2505_16955.oppMinWeight_seq_markov_inequality`

## Source correspondence

- `main.tex` lines 558--627:
  `oppEdgeWeight`, `IsOppMinWeightVertex`, `oppMinWeightVertex`, `iterOppMinWeightMutation`,
  `muStarTriple`, `lem25_upper_bound_counterexample`, `muStar_invariant`,
  `muStar_markov_inequality`, `oppMinWeight_seq_markov_inequality`.

## Formalization Notes

In `arXiv:2505.16955v3`, Lemma 2.5 (`\label{lem:mu_*}`, `main.tex` lines 558--565) states that
starting from a cyclic quiver $Q = (p_0, q_0, r_0)$ with $0 < r_0 \le q_0 \le p_0 \le 2$ and
$C(Q) > 4$, the iterates $\mu_*^i(Q) = (p_i, q_i, r_i)$ continue to satisfy $p_i \le 2$ for all
$i \ge 1$ (and applies Lemma 2.4 under that condition at lines 609 and 617). For
$Q = (19/10, 19/10, 1/10)$ ($C(Q) = 6869/1000 > 4$), the first step gives $p_1 = 351/100 > 2$
(`lem25_upper_bound_counterexample`). Because $C(Q) < 8$ for $p_0 \le 2$ and the first step
exceeding $2$ forces $q_{i+1} = p_i > \sqrt{2}$, the disjunction $p_i \le 2 \vee q_i > \sqrt{2}$
holds for all $i \ge 0$ (`muStar_invariant`), yielding Equation (3) unconditionally for all
$i \ge 0$ (`muStar_markov_inequality`, `oppMinWeight_seq_markov_inequality`).
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix
open scoped ENNReal

/-! ### 3. Iterative Mutation Opposite Minimal Weight and Growth Bound -/

/-- Weight of the edge opposite to vertex `k : Fin 3` in `B : Matrix (Fin 3) (Fin 3) ℝ`. -/
def oppEdgeWeight (B : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : ℝ :=
  match k with
  | 0 => |B 1 2|
  | 1 => |B 2 0|
  | 2 => |B 0 1|

theorem oppEdgeWeight_def (B : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    oppEdgeWeight B k = match k with | 0 => |B 1 2| | 1 => |B 2 0| | 2 => |B 0 1| := by rfl

@[simp, grind =] theorem oppEdgeWeight_zero (B : Matrix (Fin 3) (Fin 3) ℝ) :
    oppEdgeWeight B 0 = |B 1 2| := by rfl

@[simp, grind =] theorem oppEdgeWeight_one (B : Matrix (Fin 3) (Fin 3) ℝ) :
    oppEdgeWeight B 1 = |B 2 0| := by rfl

@[simp, grind =] theorem oppEdgeWeight_two (B : Matrix (Fin 3) (Fin 3) ℝ) :
    oppEdgeWeight B 2 = |B 0 1| := by rfl

/-- Vertex `k : Fin 3` is opposite to an edge attaining `minWeight B`. -/
def IsOppMinWeightVertex (B : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : Prop :=
  oppEdgeWeight B k = minWeight B

theorem isOppMinWeightVertex_def (B : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    IsOppMinWeightVertex B k ↔ oppEdgeWeight B k = minWeight B := by rfl

@[simp, grind =] theorem isOppMinWeightVertex_iff {B : Matrix (Fin 3) (Fin 3) ℝ} {k : Fin 3} :
    IsOppMinWeightVertex B k ↔ oppEdgeWeight B k = minWeight B := by rfl

/-- Every `3 × 3` real quiver has at least one vertex opposite an edge of minimal weight. -/
theorem exists_isOppMinWeightVertex (B : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ k : Fin 3, IsOppMinWeightVertex B k := by
  rcases sortedWeights_perm_cases B with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨0, h.symm⟩
  · exact ⟨2, h.symm⟩

/-- Canonical vertex opposite to an edge of minimal weight. -/
noncomputable def oppMinWeightVertex (B : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 := by
  classical
  exact if |B 2 0| = minWeight B then 1 else if |B 1 2| = minWeight B then 0 else 2

/-- `oppMinWeightVertex B` always satisfies `IsOppMinWeightVertex B`. -/
theorem isOppMinWeightVertex_oppMinWeightVertex (B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsOppMinWeightVertex B (oppMinWeightVertex B) := by
  classical
  dsimp [oppMinWeightVertex]
  split_ifs with h1 h0
  · exact h1
  · exact h0
  · obtain ⟨k, hk⟩ := exists_isOppMinWeightVertex B
    fin_cases k
    · exact absurd hk h0
    · exact absurd hk h1
    · exact hk

/-- Sequence obtained by starting at `B₀` and iteratively mutating at `oppMinWeightVertex`. -/
noncomputable def iterOppMinWeightMutation (B₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => B₀
  | i + 1 =>
    (iterOppMinWeightMutation B₀ i).orderedMatrixMutation
      (oppMinWeightVertex (iterOppMinWeightMutation B₀ i))

@[simp, grind =] theorem iterOppMinWeightMutation_zero (B₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    iterOppMinWeightMutation B₀ 0 = B₀ := by rfl

@[simp, grind =] theorem iterOppMinWeightMutation_succ (B₀ : Matrix (Fin 3) (Fin 3) ℝ) (i : ℕ) :
    iterOppMinWeightMutation B₀ (i + 1) =
      (iterOppMinWeightMutation B₀ i).orderedMatrixMutation
        (oppMinWeightVertex (iterOppMinWeightMutation B₀ i)) := by rfl

/-- Every iterate `iterOppMinWeightMutation B₀ i` belongs to `B₀.orderedMutationClass`. -/
theorem iterOppMinWeightMutation_mem_orderedMutationClass (B₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (i : ℕ) : iterOppMinWeightMutation B₀ i ∈ B₀.orderedMutationClass := by
  induction i with
  | zero => exact B₀.self_mem_orderedMutationClass
  | succ i ih =>
    exact orderedMatrixMutation_mem_orderedMutationClass_of_mem ih _

/-- Sorted weight triple `(p_i, q_i, r_i)` obtained by iteratively replacing the smallest weight
`r` with `p * q - r` and sorting `(max p (p * q - r), min p (p * q - r), q)`. -/
def muStarTriple (p₀ q₀ r₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (p₀, q₀, r₀)
  | i + 1 =>
    let t := muStarTriple p₀ q₀ r₀ i
    let w := t.1 * t.2.1 - t.2.2
    (max t.1 w, min t.1 w, t.2.1)

/-- Largest sorted weight `p_i` of `muStarTriple p₀ q₀ r₀ i`. -/
def muStarP (p₀ q₀ r₀ : ℝ) (i : ℕ) : ℝ := (muStarTriple p₀ q₀ r₀ i).1

/-- Middle sorted weight `q_i` of `muStarTriple p₀ q₀ r₀ i`. -/
def muStarQ (p₀ q₀ r₀ : ℝ) (i : ℕ) : ℝ := (muStarTriple p₀ q₀ r₀ i).2.1

/-- Smallest sorted weight `r_i` of `muStarTriple p₀ q₀ r₀ i`. -/
def muStarR (p₀ q₀ r₀ : ℝ) (i : ℕ) : ℝ := (muStarTriple p₀ q₀ r₀ i).2.2

theorem muStarP_def (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    muStarP p₀ q₀ r₀ i = (muStarTriple p₀ q₀ r₀ i).1 := by rfl

theorem muStarQ_def (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    muStarQ p₀ q₀ r₀ i = (muStarTriple p₀ q₀ r₀ i).2.1 := by rfl

theorem muStarR_def (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    muStarR p₀ q₀ r₀ i = (muStarTriple p₀ q₀ r₀ i).2.2 := by rfl

@[simp, grind =] theorem muStarP_zero (p₀ q₀ r₀ : ℝ) : muStarP p₀ q₀ r₀ 0 = p₀ := by rfl
@[simp, grind =] theorem muStarQ_zero (p₀ q₀ r₀ : ℝ) : muStarQ p₀ q₀ r₀ 0 = q₀ := by rfl
@[simp, grind =] theorem muStarR_zero (p₀ q₀ r₀ : ℝ) : muStarR p₀ q₀ r₀ 0 = r₀ := by rfl

@[simp, grind =] theorem muStarP_succ (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    muStarP p₀ q₀ r₀ (i + 1) =
      max (muStarP p₀ q₀ r₀ i)
        (muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i) := by rfl

@[simp, grind =] theorem muStarQ_succ (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    muStarQ p₀ q₀ r₀ (i + 1) =
      min (muStarP p₀ q₀ r₀ i)
        (muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i) := by rfl

@[simp, grind =] theorem muStarR_succ (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    muStarR p₀ q₀ r₀ (i + 1) = muStarQ p₀ q₀ r₀ i := by rfl

private lemma orderedMatrixMutation_one_of_pos_cyclic {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (hp0 : 0 < A 0 1) (hq0 : 0 < A 1 2) (hr0 : 0 < A 2 0)
    (hmin1 : |A 2 0| = minWeight A)
    (hw : midWeight A < maxWeight A * midWeight A - minWeight A) :
    (A.orderedMatrixMutation 1).IsCyclicWeightedQuiver ∧
      maxWeight (A.orderedMatrixMutation 1) =
        max (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      midWeight (A.orderedMatrixMutation 1) =
        min (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      minWeight (A.orderedMatrixMutation 1) = midWeight A := by
  set p := maxWeight A
  set q := midWeight A
  set r := minWeight A
  set w := p * q - r
  have hr_eq : A 2 0 = r := by rw [← abs_of_pos hr0, hmin1]
  have h02 : A 0 2 = -r := by
    have h : A 0 2 = -A 2 0 := congr_fun (congr_fun hA 2) 0
    rw [h, hr_eq]
  have hAeq : A = cyclicQuiverMatrix (A 0 1) (A 1 2) r := by
    rw [cyclicQuiverMatrix_def, ← h02]
    exact eq_signedQuiverMatrix_of_skewSymm hA
  have hsum : A 0 1 + A 1 2 = p + q := by
    have hs := sum_sortedWeights A
    rw [abs_of_pos hp0, abs_of_pos hq0, hmin1] at hs
    linarith
  have hprod : A 0 1 * A 1 2 = p * q := by
    have hp := prod_sortedWeights A
    rw [abs_of_pos hp0, abs_of_pos hq0, hmin1] at hp
    exact mul_right_cancel₀ (by linarith : r ≠ 0) hp.symm
  have hmut : A.orderedMatrixMutation 1 = signedQuiverMatrix (-A 0 1) (-A 1 2) w := by
    nth_rw 1 [hAeq]
    rw [orderedMatrixMutation_cyclicQuiverMatrix_one hp0.le hq0.le, hprod]
  have hqp : q ≤ p := midWeight_le_maxWeight A
  have hq_pos : 0 < q := by linarith [minWeight_le_midWeight A]
  have hw_pos : 0 < w := hq_pos.trans hw
  have hab : (A 0 1 = p ∧ A 1 2 = q) ∨ (A 0 1 = q ∧ A 1 2 = p) := by
    have : (A 0 1 - p) * (A 0 1 - q) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hcyc' : (A.orderedMatrixMutation 1).IsCyclicWeightedQuiver := by
    rw [hmut, isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
    exact Or.inr ⟨by simp [hp0], by simp [hq0], by rw [signedQuiverMatrix_two_zero]; linarith⟩
  have hmx : maxWeight (A.orderedMatrixMutation 1) = max p w := by
    rw [hmut, maxWeight_def]
    simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
      signedQuiverMatrix_two_zero, abs_neg, abs_of_pos hp0, abs_of_pos hq0, abs_of_pos hw_pos]
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · rw [← max_assoc, max_eq_left hqp]
    · rw [← max_assoc, max_eq_right hqp]
  have hmn : minWeight (A.orderedMatrixMutation 1) = q := by
    rw [hmut, minWeight_def]
    simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
      signedQuiverMatrix_two_zero, abs_neg, abs_of_pos hp0, abs_of_pos hq0, abs_of_pos hw_pos]
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · rw [min_eq_left hw.le, min_eq_right hqp]
    · rw [min_eq_left (le_min hqp hw.le)]
  refine ⟨hcyc', hmx, ?_, hmn⟩
  rw [midWeight_def, hmx, hmn, hmut]
  simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
    signedQuiverMatrix_two_zero, abs_neg, abs_of_pos hp0, abs_of_pos hq0, abs_of_pos hw_pos]
  have hmax_min : max p w + min p w = p + w := max_add_min p w
  linarith

private lemma orderedMatrixMutation_one_of_isOppMinWeightVertex {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (hcyc : A.IsCyclicWeightedQuiver) (hk : IsOppMinWeightVertex A 1)
    (hw : midWeight A < maxWeight A * midWeight A - minWeight A) :
    (A.orderedMatrixMutation 1).IsCyclicWeightedQuiver ∧
      maxWeight (A.orderedMatrixMutation 1) =
        max (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      midWeight (A.orderedMatrixMutation 1) =
        min (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      minWeight (A.orderedMatrixMutation 1) = midWeight A := by
  rcases (isCyclicWeightedQuiver_fin_three_iff hA).mp hcyc with
    ⟨hp0, hq0, hr0⟩ | ⟨hp0, hq0, hr0⟩
  · exact orderedMatrixMutation_one_of_pos_cyclic hA hp0 hq0 hr0 hk hw
  · have hnegA : (-A)ᵀ = -(-A) := by rw [transpose_neg, hA]
    have hk' : |(-A) 2 0| = minWeight (-A) := by simpa using hk
    have hw' : midWeight (-A) < maxWeight (-A) * midWeight (-A) - minWeight (-A) := by
      simpa using hw
    obtain ⟨hc, hmx, hmd, hmn⟩ := orderedMatrixMutation_one_of_pos_cyclic hnegA
      (by simp [hp0]) (by simp [hq0]) (by simp [hr0]) hk' hw'
    rw [orderedMatrixMutation_neg] at hc hmx hmd hmn
    exact ⟨(isCyclicWeightedQuiver_neg_iff (skewSymm_orderedMatrixMutation hA 1)).mp hc,
      by simpa using hmx, by simpa using hmd, by simpa using hmn⟩

/-- Mutating any cyclic skew-symmetric `3 × 3` real quiver `A` with
`midWeight A < maxWeight A * midWeight A - minWeight A` at any vertex opposite an edge of minimal
weight preserves cyclicity and updates the sorted weights by `muStarTriple`. -/
theorem orderedMatrixMutation_of_isOppMinWeightVertex {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (hcyc : A.IsCyclicWeightedQuiver) {k : Fin 3}
    (hk : IsOppMinWeightVertex A k)
    (hw : midWeight A < maxWeight A * midWeight A - minWeight A) :
    (A.orderedMatrixMutation k).IsCyclicWeightedQuiver ∧
      maxWeight (A.orderedMatrixMutation k) =
        max (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      midWeight (A.orderedMatrixMutation k) =
        min (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
      minWeight (A.orderedMatrixMutation k) = midWeight A := by
  have pull (σ : Fin 3 ≃ Fin 3) (hσ1 : σ 1 = k)
      (h20 : |(A.submatrix σ σ) 2 0| = oppEdgeWeight A k) :
      (A.orderedMatrixMutation k).IsCyclicWeightedQuiver ∧
        maxWeight (A.orderedMatrixMutation k) =
          max (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
        midWeight (A.orderedMatrixMutation k) =
          min (maxWeight A) (maxWeight A * midWeight A - minWeight A) ∧
        minWeight (A.orderedMatrixMutation k) = midWeight A := by
    let B := A.submatrix σ σ
    have hB : Bᵀ = -B := by rw [transpose_submatrix, hA]; rfl
    obtain ⟨hBmx, hBmd, hBmn⟩ := sortedWeights_submatrix_equiv hA σ
    have hkB : IsOppMinWeightVertex B 1 := by
      rw [isOppMinWeightVertex_iff, oppEdgeWeight_one, h20, hBmn]; exact hk
    have hwB : midWeight B < maxWeight B * midWeight B - minWeight B := by
      rwa [hBmx, hBmd, hBmn]
    obtain ⟨hc, hmx, hmd, hmn⟩ := orderedMatrixMutation_one_of_isOppMinWeightVertex hB
      ((isCyclicWeightedQuiver_submatrix_equiv_iff σ A).mpr hcyc) hkB hwB
    rw [orderedMatrixMutation_submatrix_equiv σ A 1, hσ1] at hc hmx hmd hmn
    dsimp [B] at hmx hmd hmn
    rw [hBmx, hBmd, hBmn] at hmx hmd
    rw [hBmd] at hmn
    obtain ⟨hMmx, hMmd, hMmn⟩ :=
      sortedWeights_submatrix_equiv (skewSymm_orderedMatrixMutation hA k) σ
    exact ⟨(isCyclicWeightedQuiver_submatrix_equiv_iff σ _).mp hc,
      hMmx.symm.trans hmx, hMmd.symm.trans hmd, hMmn.symm.trans hmn⟩
  fin_cases k
  · exact pull perm201 rfl rfl
  · exact orderedMatrixMutation_one_of_isOppMinWeightVertex hA hcyc hk hw
  · exact pull perm120 rfl rfl

/-- Concrete cyclic connected rank-3 quiver `cyclicQuiverMatrix (19 / 10) (19 / 10) (1 / 10)`
satisfying `0 < minWeight ≤ midWeight ≤ maxWeight ≤ 2` and `4 < markovConstant`, whose first
mutation opposite the minimal-weight edge already has `maxWeight = 351 / 100 > 2`. -/
theorem lem25_upper_bound_counterexample :
    let B₀ := cyclicQuiverMatrix (19 / 10) (19 / 10) (1 / 10)
    B₀ᵀ = -B₀ ∧ B₀.IsConnectedWeightedQuiver ∧ B₀.IsCyclicWeightedQuiver ∧
      0 < minWeight B₀ ∧ minWeight B₀ ≤ midWeight B₀ ∧ midWeight B₀ ≤ maxWeight B₀ ∧
      maxWeight B₀ ≤ 2 ∧ 4 < markovConstant B₀ ∧
      ∀ k : Fin 3, IsOppMinWeightVertex B₀ k →
        maxWeight (B₀.orderedMatrixMutation k) = 351 / 100 ∧
          2 < maxWeight (B₀.orderedMatrixMutation k) := by
  dsimp only
  set B₀ := cyclicQuiverMatrix (19 / 10) (19 / 10) (1 / 10)
  have hskew : B₀ᵀ = -B₀ := skewSymm_cyclicQuiverMatrix _ _ _
  have hcyc : B₀.IsCyclicWeightedQuiver :=
    isCyclicWeightedQuiver_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hmx, hmd, hmn⟩ :=
    sortedWeights_cyclicQuiverMatrix (p := 19 / 10) (q := 19 / 10) (r := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
  have hconn : B₀.IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hskew, hmd]; norm_num
  have hC : 4 < markovConstant B₀ := by
    rw [markovConstant_eq_sorted_of_isCyclic hcyc, hmx, hmd, hmn, cyclicMarkov_def]; norm_num
  refine ⟨hskew, hconn, hcyc, by linarith, by linarith, by linarith, by linarith, hC, ?_⟩
  intro k hk
  have hw : midWeight B₀ < maxWeight B₀ * midWeight B₀ - minWeight B₀ := by
    rw [hmx, hmd, hmn]; norm_num
  have hmut := (orderedMatrixMutation_of_isOppMinWeightVertex hskew hcyc hk hw).2.1
  rw [hmx, hmd, hmn] at hmut
  have hval : max (19 / 10 : ℝ) (19 / 10 * (19 / 10) - 1 / 10) = 351 / 100 := by norm_num
  rw [hval] at hmut
  exact ⟨hmut, by linarith⟩

/-- Along `muStarTriple p₀ q₀ r₀` starting from `0 < r₀ ≤ q₀ ≤ p₀ ≤ 2` with
`4 < cyclicMarkov p₀ q₀ r₀`, the weights remain positive and sorted, preserve `cyclicMarkov`, and
satisfy `p_i ≤ 2 ∨ Real.sqrt 2 < q_i` at every step `i : ℕ`. -/
theorem muStar_invariant {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀) (hqp₀ : q₀ ≤ p₀)
    (hp₀2 : p₀ ≤ 2) (hC4 : 4 < cyclicMarkov p₀ q₀ r₀) (i : ℕ) :
    0 < muStarR p₀ q₀ r₀ i ∧
      muStarR p₀ q₀ r₀ i ≤ muStarQ p₀ q₀ r₀ i ∧
      muStarQ p₀ q₀ r₀ i ≤ muStarP p₀ q₀ r₀ i ∧
      cyclicMarkov (muStarP p₀ q₀ r₀ i) (muStarQ p₀ q₀ r₀ i) (muStarR p₀ q₀ r₀ i) =
        cyclicMarkov p₀ q₀ r₀ ∧
      (muStarP p₀ q₀ r₀ i ≤ 2 ∨ Real.sqrt 2 < muStarQ p₀ q₀ r₀ i) := by
  have hC8 : cyclicMarkov p₀ q₀ r₀ < 8 :=
    cyclicMarkov_lt_eight_of_le_two hr₀ hrq₀ hqp₀ hp₀2 hC4
  induction i with
  | zero => exact ⟨hr₀, hrq₀, hqp₀, rfl, Or.inl hp₀2⟩
  | succ i ih =>
    obtain ⟨hri, hrqi, hqpi, hCi, hor⟩ := ih
    set pi := muStarP p₀ q₀ r₀ i
    set qi := muStarQ p₀ q₀ r₀ i
    set ri := muStarR p₀ q₀ r₀ i
    set wi := pi * qi - ri
    have hCi4 : 4 < cyclicMarkov pi qi ri := by linarith
    have hCi8 : cyclicMarkov pi qi ri < 8 := by linarith
    have hgrow : (cyclicMarkov pi qi ri / 4) * qi < wi := by
      rcases hor with hpi2 | hqi_sqrt
      · exact markov_quarter_mul_lt_sub_of_le_two hri hrqi hqpi hpi2 hCi4
      · exact markov_quarter_mul_lt_sub_of_sqrt_two_lt_mid hri hrqi hqpi hqi_sqrt hCi4 hCi8
    have hqi_pos : 0 < qi := hri.trans_le hrqi
    have hqi_lt_wi : qi < wi := by nlinarith
    have hr_next : 0 < muStarR p₀ q₀ r₀ (i + 1) := hqi_pos
    have hrq_next : muStarR p₀ q₀ r₀ (i + 1) ≤ muStarQ p₀ q₀ r₀ (i + 1) :=
      le_min hqpi hqi_lt_wi.le
    have hqp_next : muStarQ p₀ q₀ r₀ (i + 1) ≤ muStarP p₀ q₀ r₀ (i + 1) := min_le_max
    have hC_next : cyclicMarkov (muStarP p₀ q₀ r₀ (i + 1)) (muStarQ p₀ q₀ r₀ (i + 1))
        (muStarR p₀ q₀ r₀ (i + 1)) = cyclicMarkov p₀ q₀ r₀ := by
      rw [muStarP_succ, muStarQ_succ, muStarR_succ, ← hCi]
      rcases le_total pi wi with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, cyclicMarkov_def, cyclicMarkov_def]
        dsimp [wi]; ring
      · rw [max_eq_left hle, min_eq_right hle, cyclicMarkov_def, cyclicMarkov_def]
        dsimp [wi]; ring
    refine ⟨hr_next, hrq_next, hqp_next, hC_next, ?_⟩
    rcases le_or_gt (muStarP p₀ q₀ r₀ (i + 1)) 2 with hp1_le | hp1_gt
    · exact Or.inl hp1_le
    · right
      rcases hor with hpi2 | hqi_sqrt
      · have hpi_lt_wi : pi < wi := by
          rw [muStarP_succ] at hp1_gt
          rcases le_or_gt wi pi with hle | hlt
          · rw [max_eq_left hle] at hp1_gt; linarith
          · exact hlt
        rw [muStarQ_succ, min_eq_left hpi_lt_wi.le]
        exact sqrt_two_lt_of_cyclicMarkov_gt_four hri hrqi hqpi hCi4
      · exact hqi_sqrt.trans_le hrq_next

/-- For all `i : ℕ`, `muStarP p₀ q₀ r₀ (i + 1)` is at least
`muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i`. -/
theorem muStar_sub_le_next_p (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i ≤
      muStarP p₀ q₀ r₀ (i + 1) :=
  le_max_right _ _

private lemma muStar_quarter_mul_lt_sub {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀)
    (hqp₀ : q₀ ≤ p₀) (hp₀2 : p₀ ≤ 2) (hC4 : 4 < cyclicMarkov p₀ q₀ r₀) (k : ℕ) :
    (cyclicMarkov p₀ q₀ r₀ / 4) * muStarQ p₀ q₀ r₀ k <
      muStarP p₀ q₀ r₀ k * muStarQ p₀ q₀ r₀ k - muStarR p₀ q₀ r₀ k := by
  have hC8 : cyclicMarkov p₀ q₀ r₀ < 8 :=
    cyclicMarkov_lt_eight_of_le_two hr₀ hrq₀ hqp₀ hp₀2 hC4
  obtain ⟨hrk, hrqk, hqpk, hCk, hork⟩ := muStar_invariant hr₀ hrq₀ hqp₀ hp₀2 hC4 k
  rw [← hCk]
  rcases hork with hpk2 | hqk_sqrt
  · exact markov_quarter_mul_lt_sub_of_le_two hrk hrqk hqpk hpk2 (by linarith)
  · exact markov_quarter_mul_lt_sub_of_sqrt_two_lt_mid hrk hrqk hqpk hqk_sqrt
      (by linarith) (by linarith)

/-- Along `muStarTriple` for `0 < r₀ ≤ q₀ ≤ p₀ ≤ 2` and `4 < cyclicMarkov p₀ q₀ r₀`, the new
mutated weight strictly exceeds `muStarQ` at every step. -/
theorem muStar_q_lt_sub {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀)
    (hqp₀ : q₀ ≤ p₀) (hp₀2 : p₀ ≤ 2) (hC4 : 4 < cyclicMarkov p₀ q₀ r₀) (k : ℕ) :
    muStarQ p₀ q₀ r₀ k <
      muStarP p₀ q₀ r₀ k * muStarQ p₀ q₀ r₀ k - muStarR p₀ q₀ r₀ k := by
  obtain ⟨hrk, hrqk, _, _, _⟩ := muStar_invariant hr₀ hrq₀ hqp₀ hp₀2 hC4 k
  have hqk : 0 < muStarQ p₀ q₀ r₀ k := hrk.trans_le hrqk
  have hstep := muStar_quarter_mul_lt_sub hr₀ hrq₀ hqp₀ hp₀2 hC4 k
  nlinarith

/-- For `0 < r₀ ≤ q₀ ≤ p₀ ≤ 2` and `4 < cyclicMarkov p₀ q₀ r₀`, the iterates of `muStarTriple`
satisfy `(cyclicMarkov p₀ q₀ r₀ / 4) ^ ((i + 2) / 2) * q₀ < p_i * q_i - r_i` for every `i : ℕ`. -/
theorem muStar_markov_inequality {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀)
    (hqp₀ : q₀ ≤ p₀) (hp₀2 : p₀ ≤ 2) (hC4 : 4 < cyclicMarkov p₀ q₀ r₀) (i : ℕ) :
    (cyclicMarkov p₀ q₀ r₀ / 4) ^ ((i + 2) / 2) * q₀ <
      muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i := by
  set C := cyclicMarkov p₀ q₀ r₀
  have hstep := muStar_quarter_mul_lt_sub hr₀ hrq₀ hqp₀ hp₀2 hC4
  have h1lt : 1 < C / 4 := by linarith
  have hq₀ : 0 < q₀ := hr₀.trans_le hrq₀
  induction i using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simpa using hstep 0
    | 1 =>
      have hexp : (1 + 2) / 2 = 1 := rfl
      rw [hexp, pow_one]
      have h0 := hstep 0
      simp only [muStarP_zero, muStarQ_zero, muStarR_zero] at h0
      have hq0_le_q1 : q₀ ≤ muStarQ p₀ q₀ r₀ 1 := by
        rw [muStarQ_succ, muStarP_zero, muStarQ_zero, muStarR_zero]
        exact le_min hqp₀ (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hq0_le_q1 (by linarith)).trans_lt (hstep 1)
    | m + 2 =>
      have ihm := ih m (by omega)
      have ihm1 := ih (m + 1) (by omega)
      have hpm1 : (C / 4) ^ ((m + 2) / 2) * q₀ < muStarP p₀ q₀ r₀ (m + 1) :=
        ihm.trans_le (muStar_sub_le_next_p p₀ q₀ r₀ m)
      have hpow_le : (C / 4) ^ ((m + 2) / 2) ≤ (C / 4) ^ ((m + 1 + 2) / 2) :=
        pow_le_pow_right₀ h1lt.le (by omega)
      have hwm1 : (C / 4) ^ ((m + 2) / 2) * q₀ <
          muStarP p₀ q₀ r₀ (m + 1) * muStarQ p₀ q₀ r₀ (m + 1) - muStarR p₀ q₀ r₀ (m + 1) :=
        (mul_le_mul_of_nonneg_right hpow_le hq₀.le).trans_lt ihm1
      have hqm2 : (C / 4) ^ ((m + 2) / 2) * q₀ < muStarQ p₀ q₀ r₀ (m + 2) := by
        rw [muStarQ_succ]
        exact lt_min hpm1 hwm1
      have hexp : (m + 2 + 2) / 2 = (m + 2) / 2 + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
      exact (mul_lt_mul_of_pos_left hqm2 (by linarith)).trans (hstep (m + 2))

/-- Any matrix sequence mutating at a vertex opposite an edge of minimal weight whose sorted
recurrence satisfies `q_i < p_i * q_i - r_i` stays skew-symmetric and cyclic with sorted weights
given by `muStarTriple`. -/
theorem oppMinWeight_seq_eq_muStar {B₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hB₀ : B₀ᵀ = -B₀) (hcyc₀ : B₀.IsCyclicWeightedQuiver)
    {seq : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (hseq0 : seq 0 = B₀)
    (hseq : ∀ i, ∃ k, IsOppMinWeightVertex (seq i) k ∧
      seq (i + 1) = (seq i).orderedMatrixMutation k)
    (hgrow : ∀ i,
      muStarQ (maxWeight B₀) (midWeight B₀) (minWeight B₀) i <
        muStarP (maxWeight B₀) (midWeight B₀) (minWeight B₀) i *
          muStarQ (maxWeight B₀) (midWeight B₀) (minWeight B₀) i -
          muStarR (maxWeight B₀) (midWeight B₀) (minWeight B₀) i)
    (i : ℕ) :
    (seq i)ᵀ = -seq i ∧ (seq i).IsCyclicWeightedQuiver ∧
      maxWeight (seq i) = muStarP (maxWeight B₀) (midWeight B₀) (minWeight B₀) i ∧
      midWeight (seq i) = muStarQ (maxWeight B₀) (midWeight B₀) (minWeight B₀) i ∧
      minWeight (seq i) = muStarR (maxWeight B₀) (midWeight B₀) (minWeight B₀) i := by
  induction i with
  | zero =>
    rw [hseq0]
    exact ⟨hB₀, hcyc₀, rfl, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨hskew, hcyc, hmx, hmd, hmn⟩ := ih
    obtain ⟨k, hk, hstep⟩ := hseq i
    have hw : midWeight (seq i) < maxWeight (seq i) * midWeight (seq i) - minWeight (seq i) := by
      rw [hmx, hmd, hmn]
      exact hgrow i
    obtain ⟨hcyc', hmx', hmd', hmn'⟩ :=
      orderedMatrixMutation_of_isOppMinWeightVertex hskew hcyc hk hw
    rw [hstep, hmx, hmd, hmn] at *
    exact ⟨skewSymm_orderedMatrixMutation hskew k, hcyc', hmx', hmd', hmn'⟩

/-- Matrix-sequence form of the Markov growth inequality for any sequence starting at a cyclic
skew-symmetric `3 × 3` real quiver `B₀` with `maxWeight B₀ ≤ 2` and `4 < markovConstant B₀` and
mutating opposite an edge of minimal weight at each step. -/
theorem oppMinWeight_seq_markov_inequality {B₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hB₀ : B₀ᵀ = -B₀) (hcyc₀ : B₀.IsCyclicWeightedQuiver) (hp₀2 : maxWeight B₀ ≤ 2)
    (hC4 : 4 < markovConstant B₀) {seq : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (hseq0 : seq 0 = B₀)
    (hseq : ∀ i, ∃ k, IsOppMinWeightVertex (seq i) k ∧
      seq (i + 1) = (seq i).orderedMatrixMutation k)
    (i : ℕ) :
    (seq i).IsCyclicWeightedQuiver ∧
      (markovConstant B₀ / 4) ^ ((i + 2) / 2) * midWeight B₀ <
        maxWeight (seq i) * midWeight (seq i) - minWeight (seq i) ∧
      maxWeight (seq i) * midWeight (seq i) - minWeight (seq i) ≤ (seq (i + 1)).quiverNorm := by
  have hr₀ : 0 < minWeight B₀ := minWeight_pos_of_isCyclic hB₀ hcyc₀
  have hrq₀ : minWeight B₀ ≤ midWeight B₀ := minWeight_le_midWeight B₀
  have hqp₀ : midWeight B₀ ≤ maxWeight B₀ := midWeight_le_maxWeight B₀
  have hC_eq : markovConstant B₀ = cyclicMarkov (maxWeight B₀) (midWeight B₀) (minWeight B₀) :=
    markovConstant_eq_sorted_of_isCyclic hcyc₀
  have hC4' : 4 < cyclicMarkov (maxWeight B₀) (midWeight B₀) (minWeight B₀) := hC_eq ▸ hC4
  have hgrow := muStar_q_lt_sub hr₀ hrq₀ hqp₀ hp₀2 hC4'
  have hstate := oppMinWeight_seq_eq_muStar hB₀ hcyc₀ hseq0 hseq hgrow
  obtain ⟨_, hcyc_i, hmx_i, hmd_i, hmn_i⟩ := hstate i
  obtain ⟨hskew_next, _, hmx_next, _, _⟩ := hstate (i + 1)
  refine ⟨hcyc_i, ?_, ?_⟩
  · rw [hC_eq, hmx_i, hmd_i, hmn_i]
    exact muStar_markov_inequality hr₀ hrq₀ hqp₀ hp₀2 hC4' i
  · rw [← maxWeight_eq_quiverNorm hskew_next, hmx_next, hmx_i, hmd_i, hmn_i]
    exact muStar_sub_le_next_p _ _ _ i


end Papers.arxiv_2505_16955
