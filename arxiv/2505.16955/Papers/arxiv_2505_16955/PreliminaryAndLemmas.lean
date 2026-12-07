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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2505_16955.MarkovConstant

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Boundedness Characterization and Cyclic Weight Inequalities

Formalizes Sections 2.1 and 2.2 of `arXiv:2505.16955v3`:
1. Existence of a cyclic quiver of non-decreasing quiver norm in the mutation class of every
   connected skew-symmetric rank-3 real quiver (`exists_isCyclicWeightedQuiver_of_isConnected`,
   `exists_isCyclicWeightedQuiver_quiverNorm_ge_of_isConnected`).
2. The alternating two-vertex mutation sequence (`altWeightQR`, `altWeightQ`, `altWeightR`,
   `altMutationPairWord`, `altMutationWord`), its strict monotonicity and exponential lower bound,
   divergence to $+\infty$, and the characterization of unbounded rank-3 mutation classes via cyclic
   quivers of norm strictly exceeding $2$ (`not_isMutationBounded_iff_exists_cyclic_gt_two`).
3. Cyclic Markov inequalities when $C(Q) > 4$: the lower bound $p > \sqrt{2}$
   (`sqrt_two_lt_of_cyclicMarkov_gt_four`), the upper bound $C(Q) < 8$ for $p \le 2$
   (`cyclicMarkov_lt_eight_of_le_two`), and the growth inequality $pq - r > \frac{C(Q)}{4} q$ for
   $p \le 2$ (`markov_quarter_mul_lt_sub_of_le_two`, `markov_quarter_mul_lt_sub_of_lt_two`) as well
   as along the regime $q > \sqrt{2}$ and $C(Q) < 8$
   (`markov_quarter_mul_lt_sub_of_sqrt_two_lt_mid`).

## Main declarations

- `Papers.arxiv_2505_16955.exists_isCyclicWeightedQuiver_quiverNorm_ge_of_isConnected`,
  `Papers.arxiv_2505_16955.exists_isCyclicWeightedQuiver_of_isConnected`
- `Papers.arxiv_2505_16955.altWeightQR`, `Papers.arxiv_2505_16955.altWeightQ`,
  `Papers.arxiv_2505_16955.altWeightR`, `Papers.arxiv_2505_16955.altMutationPairWord`,
  `Papers.arxiv_2505_16955.altMutationWord`
- `Papers.arxiv_2505_16955.altWeight_inequality1`,
  `Papers.arxiv_2505_16955.orderedMatrixAtWord_altMutationPairWord`,
  `Papers.arxiv_2505_16955.altWeightQ_ge_pow_mul`,
  `Papers.arxiv_2505_16955.tendsto_altWeightQ_atTop`
- `Papers.arxiv_2505_16955.not_isMutationBounded_iff_exists_cyclic_gt_two`,
  `Papers.arxiv_2505_16955.isMutationBounded_iff_forall_cyclic_le_two`
- `Papers.arxiv_2505_16955.sqrt_two_lt_of_cyclicMarkov_gt_four`,
  `Papers.arxiv_2505_16955.sqrt_two_lt_maxWeight_of_isCyclic_of_four_lt_markovConstant`
- `Papers.arxiv_2505_16955.cyclicMarkov_lt_eight_of_le_two`,
  `Papers.arxiv_2505_16955.markov_quarter_mul_lt_sub_of_le_two`,
  `Papers.arxiv_2505_16955.markov_quarter_mul_lt_sub_of_lt_two`,
  `Papers.arxiv_2505_16955.markov_quarter_mul_midWeight_lt_of_isCyclic`,
  `Papers.arxiv_2505_16955.markov_quarter_mul_lt_sub_of_sqrt_two_lt_mid`,
  `Papers.arxiv_2505_16955.lem24_proof_step_counterexample`

## Source correspondence

- `main.tex` lines 308--368:
  `exists_isCyclicWeightedQuiver_quiverNorm_ge_of_isConnected`,
  `exists_isCyclicWeightedQuiver_of_isConnected`.
- `main.tex` lines 372--476:
  `altWeightQR`, `altWeightQ`, `altWeightR`, `altMutationPairWord`, `altMutationWord`,
  `altWeight_inequality1`, `orderedMatrixAtWord_altMutationPairWord`,
  `orderedMatrixAtWord_altMutationPairWord_append_one`, `altWeightQ_ge_pow_mul`,
  `tendsto_altWeightQ_atTop`, `not_isMutationBounded_iff_exists_cyclic_gt_two`,
  `isMutationBounded_iff_forall_cyclic_le_two`.
- `main.tex` lines 483--500:
  `sqrt_two_lt_of_cyclicMarkov_gt_four`,
  `sqrt_two_lt_maxWeight_of_isCyclic_of_four_lt_markovConstant`.
- `main.tex` lines 504--520:
  `cyclicMarkov_lt_eight_of_le_two`, `markov_quarter_mul_lt_sub_of_le_two`,
  `markov_quarter_mul_lt_sub_of_lt_two`, `markov_quarter_mul_midWeight_lt_of_isCyclic`,
  `markov_quarter_mul_lt_sub_of_sqrt_two_lt_mid`, `lem24_proof_step_counterexample`.

## Formalization Notes

Documents Item 4 of `README.md#formalization-notes`: in `arXiv:2505.16955v3`, the proof of
Lemma 2.4 (`\label{lem:C(Q)/4q}`, `main.tex` lines 512--519) claims that it suffices to prove
$f(\sqrt{2}, q, r) > 0$ and restricts to $q \le \sqrt{2}$ and $C(\sqrt{2}, q, r) = 4$, whereas under
all standing hypotheses $0 < r \le q \le p < 2$ and $C(p, q, r) > 4$ one can have
$f(\sqrt{2}, q, r) < 0$ and $C(\sqrt{2}, q, r) < 4$ (e.g., at $(199/100, 1, 4/5)$) as well as
$q > \sqrt{2}$ (e.g., at $(19/10, 19/10, 1/10)$); see `lem24_proof_step_counterexample`. The
statement of Lemma 2.4 itself holds unconditionally (and extends to $p \le 2$); we prove it
directly by partitioning on whether $q \le 1 + r / q$ or $1 + r / q < q$.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix Filter
open scoped Topology ENNReal

/-! ### 1. Cyclic Representatives in Connected Rank-3 Mutation Classes -/

private lemma two_pos_of_acyclicQuiverMatrix_midWeight_pos {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hmid : 0 < midWeight (acyclicQuiverMatrix p q r)) :
    (0 < p ∧ 0 < q) ∨ (p = 0 ∧ 0 < q ∧ 0 < r) ∨ (0 < p ∧ q = 0 ∧ 0 < r) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · have hz : midWeight (acyclicQuiverMatrix 0 0 r) = 0 := by
        simp [midWeight_def, maxWeight_def, minWeight_def, abs_of_nonneg hr, max_eq_right hr,
          min_eq_left hr]
      linarith
    · rcases eq_or_lt_of_le hr with rfl | hr'
      · have hz : midWeight (acyclicQuiverMatrix 0 q 0) = 0 := by
          simp [midWeight_def, maxWeight_def, minWeight_def, abs_of_nonneg hq, max_eq_left hq,
            max_eq_right hq, min_eq_right hq]
        linarith
      · exact Or.inr (Or.inl ⟨rfl, hq', hr'⟩)
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · rcases eq_or_lt_of_le hr with rfl | hr'
      · linarith [(sortedWeights_acyclicQuiverMatrix le_rfl le_rfl hp).2.1]
      · exact Or.inr (Or.inr ⟨hp', rfl, hr'⟩)
    · exact Or.inl ⟨hp', hq'⟩

private lemma orderedMatrixMutation_signedQuiverMatrix_zero_neg_two {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (signedQuiverMatrix 0 (-q) r).orderedMatrixMutation 2 = cyclicQuiverMatrix (q * r) q r := by
  have hneg : signedQuiverMatrix 0 (-q) r = -cyclicQuiverMatrix 0 q r := by
    simp [cyclicQuiverMatrix_def]
  rw [hneg, orderedMatrixMutation_neg, orderedMatrixMutation_cyclicQuiverMatrix_two hq hr,
    neg_signedQuiverMatrix, cyclicQuiverMatrix_def]
  rw [zero_sub, neg_neg, neg_neg]

private lemma orderedMatrixMutation_signedQuiverMatrix_neg_zero_zero {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (signedQuiverMatrix (-p) 0 r).orderedMatrixMutation 0 = cyclicQuiverMatrix p (p * r) r := by
  have hneg : signedQuiverMatrix (-p) 0 r = -cyclicQuiverMatrix p 0 r := by
    simp [cyclicQuiverMatrix_def]
  rw [hneg, orderedMatrixMutation_neg, orderedMatrixMutation_cyclicQuiverMatrix_zero hp hr,
    neg_signedQuiverMatrix, cyclicQuiverMatrix_def]
  rw [zero_sub, neg_neg, neg_neg]

private lemma exists_cyclic_acyclicQuiverMatrix {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hmid : 0 < midWeight (acyclicQuiverMatrix p q r)) :
    ∃ A' ∈ (acyclicQuiverMatrix p q r).orderedMutationClass,
      A'.IsCyclicWeightedQuiver ∧ (acyclicQuiverMatrix p q r).quiverNorm ≤ A'.quiverNorm := by
  have hAnorm : (acyclicQuiverMatrix p q r).quiverNorm = max p (max q r) := by
    rw [← maxWeight_eq_quiverNorm (skewSymm_acyclicQuiverMatrix p q r), maxWeight_def]
    simp [abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hr]
  rcases two_pos_of_acyclicQuiverMatrix_midWeight_pos hp hq hr hmid with
    ⟨hp', hq'⟩ | ⟨rfl, hq', hr'⟩ | ⟨hp', rfl, hr'⟩
  · let A' := (acyclicQuiverMatrix p q r).orderedMatrixMutation 1
    have hA'eq : A' = signedQuiverMatrix (-p) (-q) (p * q + r) :=
      orderedMatrixMutation_acyclicQuiverMatrix_one hp hq
    have hpqr : 0 < p * q + r := by positivity
    refine ⟨A', (acyclicQuiverMatrix p q r).orderedMatrixMutation_mem_orderedMutationClass 1, ?_,
      ?_⟩
    · rw [hA'eq, isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
      exact Or.inr ⟨by simp [hp'], by simp [hq'], by rw [signedQuiverMatrix_two_zero]; linarith⟩
    · rw [hAnorm, hA'eq, ← maxWeight_eq_quiverNorm (skewSymm_signedQuiverMatrix _ _ _),
        maxWeight_def]
      simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
        signedQuiverMatrix_two_zero, abs_neg, abs_of_nonneg hp, abs_of_nonneg hq,
        abs_of_nonneg hpqr.le]
      exact max_le_max_left p (max_le_max_left q (by nlinarith))
  · let A' := (acyclicQuiverMatrix 0 q r).orderedMatrixAtWord [1, 2]
    have hA'eq : A' = cyclicQuiverMatrix (q * r) q r := by
      simp only [A', orderedMatrixAtWord_cons, orderedMatrixAtWord_nil,
        orderedMatrixMutation_acyclicQuiverMatrix_one le_rfl hq, neg_zero, zero_mul, zero_add]
      exact orderedMatrixMutation_signedQuiverMatrix_zero_neg_two hq hr
    refine ⟨A', (acyclicQuiverMatrix 0 q r).orderedMatrixAtWord_mem_orderedMutationClass [1, 2],
      ?_, ?_⟩
    · rw [hA'eq]
      exact isCyclicWeightedQuiver_cyclicQuiverMatrix (mul_pos hq' hr') hq' hr'
    · rw [hAnorm, hA'eq, ← maxWeight_eq_quiverNorm (skewSymm_cyclicQuiverMatrix _ _ _),
        maxWeight_def]
      simp only [cyclicQuiverMatrix_zero_one, cyclicQuiverMatrix_one_two,
        cyclicQuiverMatrix_two_zero, abs_of_nonneg (mul_nonneg hq hr), abs_of_nonneg hq,
        abs_of_nonneg hr]
      exact max_le_max_right _ (mul_nonneg hq hr)
  · let A' := (acyclicQuiverMatrix p 0 r).orderedMatrixAtWord [1, 0]
    have hA'eq : A' = cyclicQuiverMatrix p (p * r) r := by
      simp only [A', orderedMatrixAtWord_cons, orderedMatrixAtWord_nil,
        orderedMatrixMutation_acyclicQuiverMatrix_one hp le_rfl, neg_zero, mul_zero, zero_add]
      exact orderedMatrixMutation_signedQuiverMatrix_neg_zero_zero hp hr
    refine ⟨A', (acyclicQuiverMatrix p 0 r).orderedMatrixAtWord_mem_orderedMutationClass [1, 0],
      ?_, ?_⟩
    · rw [hA'eq]
      exact isCyclicWeightedQuiver_cyclicQuiverMatrix hp' (mul_pos hp' hr') hr'
    · rw [hAnorm, hA'eq, ← maxWeight_eq_quiverNorm (skewSymm_cyclicQuiverMatrix _ _ _),
        maxWeight_def]
      simp only [cyclicQuiverMatrix_zero_one, cyclicQuiverMatrix_one_two,
        cyclicQuiverMatrix_two_zero, abs_of_nonneg hp, abs_of_nonneg (mul_nonneg hp hr),
        abs_of_nonneg hr]
      exact max_le_max_left p (max_le_max_right r (mul_nonneg hp hr))

/-- Every connected skew-symmetric `3 × 3` real quiver admits a cyclic quiver in its mutation class
whose quiver norm is at least the quiver norm of `B`. -/
theorem exists_isCyclicWeightedQuiver_quiverNorm_ge_of_isConnected
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver) :
    ∃ B' ∈ B.orderedMutationClass, B'.IsCyclicWeightedQuiver ∧ B.quiverNorm ≤ B'.quiverNorm := by
  by_cases hcyc : B.IsCyclicWeightedQuiver
  · exact ⟨B, B.self_mem_orderedMutationClass, hcyc, le_rfl⟩
  · have hacyc : B.IsAcyclicWeightedQuiver := not_isCyclicWeightedQuiver_iff.mp hcyc
    obtain ⟨σ, p, q, r, hp, hq, hr, hsub⟩ :=
      exists_submatrix_eq_acyclicQuiverMatrix_of_isAcyclic hB hacyc
    have hconnA : (acyclicQuiverMatrix p q r).IsConnectedWeightedQuiver := by
      rw [← hsub, isConnectedWeightedQuiver_submatrix_equiv_iff]
      exact hconn
    have hmid : 0 < midWeight (acyclicQuiverMatrix p q r) :=
      (isConnectedWeightedQuiver_fin_three_iff (skewSymm_acyclicQuiverMatrix p q r)).mp hconnA
    obtain ⟨A', hA'mem, hA'cyc, hA'norm⟩ := exists_cyclic_acyclicQuiverMatrix hp hq hr hmid
    rw [← hsub] at hA'mem hA'norm
    refine ⟨A'.submatrix σ.symm σ.symm,
      (mem_orderedMutationClass_submatrix_equiv_iff σ).mp hA'mem,
      (isCyclicWeightedQuiver_submatrix_equiv_iff σ.symm A').mpr hA'cyc, ?_⟩
    simpa only [quiverNorm_submatrix_equiv] using hA'norm

/-- Every connected skew-symmetric `3 × 3` real quiver contains a cyclic quiver in its mutation
class. -/
theorem exists_isCyclicWeightedQuiver_of_isConnected {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver) :
    ∃ B' ∈ B.orderedMutationClass, B'.IsCyclicWeightedQuiver := by
  obtain ⟨B', hmem, hcyc, _⟩ := exists_isCyclicWeightedQuiver_quiverNorm_ge_of_isConnected hB hconn
  exact ⟨B', hmem, hcyc⟩

/-! ### 2. Alternating Two-Vertex Mutation Sequence and Unboundedness Criterion -/

/-- Weight pair `(q_i, r_i)` generated by alternating mutations of `cyclicQuiverMatrix p₀ q₀ r₀` at
vertices `1` and `0`, keeping weight `p₀` fixed. -/
def altWeightQR (p₀ q₀ r₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (q₀, r₀)
  | i + 1 =>
    let qr := altWeightQR p₀ q₀ r₀ i
    let r' := p₀ * qr.1 - qr.2
    (p₀ * r' - qr.1, r')

/-- First weight sequence `q_i` of `altWeightQR p₀ q₀ r₀`. -/
def altWeightQ (p₀ q₀ r₀ : ℝ) (i : ℕ) : ℝ := (altWeightQR p₀ q₀ r₀ i).1

/-- Second weight sequence `r_i` of `altWeightQR p₀ q₀ r₀`. -/
def altWeightR (p₀ q₀ r₀ : ℝ) (i : ℕ) : ℝ := (altWeightQR p₀ q₀ r₀ i).2

theorem altWeightQ_def (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    altWeightQ p₀ q₀ r₀ i = (altWeightQR p₀ q₀ r₀ i).1 := by rfl

theorem altWeightR_def (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    altWeightR p₀ q₀ r₀ i = (altWeightQR p₀ q₀ r₀ i).2 := by rfl

@[simp, grind =] theorem altWeightQR_zero (p₀ q₀ r₀ : ℝ) :
    altWeightQR p₀ q₀ r₀ 0 = (q₀, r₀) := by rfl

@[simp, grind =] theorem altWeightQR_succ (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    altWeightQR p₀ q₀ r₀ (i + 1) =
      (p₀ * (p₀ * (altWeightQR p₀ q₀ r₀ i).1 - (altWeightQR p₀ q₀ r₀ i).2) -
        (altWeightQR p₀ q₀ r₀ i).1,
      p₀ * (altWeightQR p₀ q₀ r₀ i).1 - (altWeightQR p₀ q₀ r₀ i).2) := by rfl

@[simp, grind =] theorem altWeightQ_zero (p₀ q₀ r₀ : ℝ) :
    altWeightQ p₀ q₀ r₀ 0 = q₀ := by rfl

@[simp, grind =] theorem altWeightR_zero (p₀ q₀ r₀ : ℝ) :
    altWeightR p₀ q₀ r₀ 0 = r₀ := by rfl

@[simp, grind =] theorem altWeightR_succ (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    altWeightR p₀ q₀ r₀ (i + 1) = p₀ * altWeightQ p₀ q₀ r₀ i - altWeightR p₀ q₀ r₀ i := by rfl

@[simp, grind =] theorem altWeightQ_succ (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    altWeightQ p₀ q₀ r₀ (i + 1) =
      p₀ * (p₀ * altWeightQ p₀ q₀ r₀ i - altWeightR p₀ q₀ r₀ i) - altWeightQ p₀ q₀ r₀ i := by rfl

theorem altWeightQ_succ_eq_sub (p₀ q₀ r₀ : ℝ) (i : ℕ) :
    altWeightQ p₀ q₀ r₀ (i + 1) =
      p₀ * altWeightR p₀ q₀ r₀ (i + 1) - altWeightQ p₀ q₀ r₀ i := by rfl

/-- Mutation word `[1, 0, 1, 0, ...]` of `i` alternating pairs `[1, 0]` on `Fin 3`. -/
def altMutationPairWord : ℕ → List (Fin 3)
  | 0 => []
  | i + 1 => altMutationPairWord i ++ [1, 0]

@[simp, grind =] theorem altMutationPairWord_zero : altMutationPairWord 0 = [] := by rfl

@[simp, grind =] theorem altMutationPairWord_succ (i : ℕ) :
    altMutationPairWord (i + 1) = altMutationPairWord i ++ [1, 0] := by rfl

/-- Single-step alternating mutation word `[1, 0, 1, 0, ...]` of length `n` on `Fin 3`. -/
def altMutationWord : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => altMutationWord n ++ [if Even n then 1 else 0]

@[simp, grind =] theorem altMutationWord_zero : altMutationWord 0 = [] := by rfl

@[simp, grind =] theorem altMutationWord_succ (n : ℕ) :
    altMutationWord (n + 1) = altMutationWord n ++ [if Even n then 1 else 0] := by rfl

theorem altMutationWord_two_mul (i : ℕ) :
    altMutationWord (2 * i) = altMutationPairWord i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
    rw [h1, altMutationWord_succ, altMutationWord_succ, ih, altMutationPairWord_succ,
      List.append_assoc]
    simp

theorem altMutationWord_two_mul_add_one (i : ℕ) :
    altMutationWord (2 * i + 1) = altMutationPairWord i ++ [1] := by
  rw [altMutationWord_succ, altMutationWord_two_mul]
  simp

/-- For `0 < r₀ ≤ q₀` and `2 < p₀`, the alternating weights satisfy
`0 < q_i < r_{i + 1} < q_{i + 1}` for every `i : ℕ`. -/
theorem altWeight_inequality1 {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀) (hp₀ : 2 < p₀)
    (i : ℕ) :
    0 < altWeightQ p₀ q₀ r₀ i ∧
      altWeightQ p₀ q₀ r₀ i < altWeightR p₀ q₀ r₀ (i + 1) ∧
      altWeightR p₀ q₀ r₀ (i + 1) < altWeightQ p₀ q₀ r₀ (i + 1) := by
  induction i with
  | zero =>
    have hq₀ : 0 < q₀ := hr₀.trans_le hrq₀
    have hr₁ : q₀ < altWeightR p₀ q₀ r₀ 1 := by
      rw [altWeightR_succ, altWeightQ_zero, altWeightR_zero]
      nlinarith
    have hq₁ : altWeightR p₀ q₀ r₀ 1 < altWeightQ p₀ q₀ r₀ 1 := by
      rw [altWeightQ_succ_eq_sub, altWeightQ_zero]
      nlinarith
    exact ⟨hq₀, hr₁, hq₁⟩
  | succ i ih =>
    obtain ⟨hqi, hri1, hqi1⟩ := ih
    have hq_pos : 0 < altWeightQ p₀ q₀ r₀ (i + 1) := (hqi.trans hri1).trans hqi1
    have hr₂ : altWeightQ p₀ q₀ r₀ (i + 1) < altWeightR p₀ q₀ r₀ (i + 2) := by
      rw [altWeightR_succ]
      nlinarith
    have hq₂ : altWeightR p₀ q₀ r₀ (i + 2) < altWeightQ p₀ q₀ r₀ (i + 2) := by
      rw [altWeightQ_succ_eq_sub]
      nlinarith
    exact ⟨hq_pos, hr₂, hq₂⟩

private lemma altWeightR_pos_and_le_altWeightQ {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀)
    (hp₀ : 2 < p₀) (i : ℕ) :
    0 < altWeightR p₀ q₀ r₀ i ∧ altWeightR p₀ q₀ r₀ i ≤ altWeightQ p₀ q₀ r₀ i := by
  cases i with
  | zero => exact ⟨hr₀, hrq₀⟩
  | succ i =>
    obtain ⟨hqi, hri1, hqi1⟩ := altWeight_inequality1 hr₀ hrq₀ hp₀ i
    exact ⟨hqi.trans hri1, hqi1.le⟩

/-- Iterating `altMutationPairWord i` on `cyclicQuiverMatrix p₀ q₀ r₀` (`0 < r₀ ≤ q₀`, `2 < p₀`)
produces `cyclicQuiverMatrix p₀ (altWeightQ p₀ q₀ r₀ i) (altWeightR p₀ q₀ r₀ i)`. -/
theorem orderedMatrixAtWord_altMutationPairWord {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀)
    (hp₀ : 2 < p₀) (i : ℕ) :
    (cyclicQuiverMatrix p₀ q₀ r₀).orderedMatrixAtWord (altMutationPairWord i) =
      cyclicQuiverMatrix p₀ (altWeightQ p₀ q₀ r₀ i) (altWeightR p₀ q₀ r₀ i) := by
  have hp₀_nonneg : 0 ≤ p₀ := by linarith
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hqi_pos, hri1_lt, _⟩ := altWeight_inequality1 hr₀ hrq₀ hp₀ i
    have hr1_nonneg : 0 ≤ altWeightR p₀ q₀ r₀ (i + 1) := (hqi_pos.trans hri1_lt).le
    rw [altMutationPairWord_succ, orderedMatrixAtWord_append, ih, orderedMatrixAtWord_cons,
      orderedMatrixAtWord_cons, orderedMatrixAtWord_nil,
      orderedMatrixMutation_cyclicQuiverMatrix_one hp₀_nonneg hqi_pos.le, ← altWeightR_succ]
    have hneg : signedQuiverMatrix (-p₀) (-altWeightQ p₀ q₀ r₀ i) (altWeightR p₀ q₀ r₀ (i + 1)) =
        -cyclicQuiverMatrix p₀ (altWeightQ p₀ q₀ r₀ i) (altWeightR p₀ q₀ r₀ (i + 1)) := by
      simp [cyclicQuiverMatrix_def]
    rw [hneg, orderedMatrixMutation_neg,
      orderedMatrixMutation_cyclicQuiverMatrix_zero hp₀_nonneg hr1_nonneg,
      neg_signedQuiverMatrix, altWeightQ_succ_eq_sub, cyclicQuiverMatrix_def, neg_neg, neg_sub]

/-- At the odd step `altMutationPairWord i ++ [1]`, `cyclicQuiverMatrix p₀ q₀ r₀` mutates to
`signedQuiverMatrix (-p₀) (-altWeightQ p₀ q₀ r₀ i) (altWeightR p₀ q₀ r₀ (i + 1))`. -/
theorem orderedMatrixAtWord_altMutationPairWord_append_one {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀)
    (hrq₀ : r₀ ≤ q₀) (hp₀ : 2 < p₀) (i : ℕ) :
    (cyclicQuiverMatrix p₀ q₀ r₀).orderedMatrixAtWord (altMutationPairWord i ++ [1]) =
      signedQuiverMatrix (-p₀) (-altWeightQ p₀ q₀ r₀ i) (altWeightR p₀ q₀ r₀ (i + 1)) := by
  have hp₀_nonneg : 0 ≤ p₀ := by linarith
  have hqi_pos : 0 < altWeightQ p₀ q₀ r₀ i := (altWeight_inequality1 hr₀ hrq₀ hp₀ i).1
  rw [orderedMatrixAtWord_append, orderedMatrixAtWord_altMutationPairWord hr₀ hrq₀ hp₀ i,
    orderedMatrixAtWord_cons, orderedMatrixAtWord_nil,
    orderedMatrixMutation_cyclicQuiverMatrix_one hp₀_nonneg hqi_pos.le, altWeightR_succ]

/-- For `0 < r₀ ≤ q₀` and `2 < p₀`, `1 < p₀ ^ 2 - p₀ - 1` and the weights `altWeightQ p₀ q₀ r₀ i`
grow at least geometrically as `(p₀ ^ 2 - p₀ - 1) ^ i * q₀`. -/
theorem altWeightQ_ge_pow_mul {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀) (hp₀ : 2 < p₀) :
    1 < p₀ ^ 2 - p₀ - 1 ∧
      ∀ i : ℕ, (p₀ ^ 2 - p₀ - 1) ^ i * q₀ ≤ altWeightQ p₀ q₀ r₀ i := by
  have hbase : 1 < p₀ ^ 2 - p₀ - 1 := by nlinarith
  refine ⟨hbase, fun i ↦ ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have hbp : 0 < p₀ ^ 2 - p₀ - 1 := by linarith
    have hp₀_pos : 0 < p₀ := by linarith
    have hri_le : altWeightR p₀ q₀ r₀ i ≤ altWeightQ p₀ q₀ r₀ i :=
      (altWeightR_pos_and_le_altWeightQ hr₀ hrq₀ hp₀ i).2
    have hstep1 : (p₀ ^ 2 - p₀ - 1) * altWeightQ p₀ q₀ r₀ i ≤ altWeightQ p₀ q₀ r₀ (i + 1) := by
      rw [altWeightQ_succ]
      nlinarith
    have hstep2 : (p₀ ^ 2 - p₀ - 1) ^ (i + 1) * q₀ ≤
        (p₀ ^ 2 - p₀ - 1) * altWeightQ p₀ q₀ r₀ i := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hbp.le
    exact hstep2.trans hstep1

/-- For `0 < r₀ ≤ q₀` and `2 < p₀`, the alternating weight sequence `altWeightQ p₀ q₀ r₀` diverges
to `+∞`. -/
theorem tendsto_altWeightQ_atTop {p₀ q₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀) (hp₀ : 2 < p₀) :
    Tendsto (altWeightQ p₀ q₀ r₀) atTop atTop := by
  obtain ⟨hbase, hge⟩ := altWeightQ_ge_pow_mul hr₀ hrq₀ hp₀
  have hq₀ : 0 < q₀ := hr₀.trans_le hrq₀
  exact tendsto_atTop_mono hge
    ((tendsto_pow_atTop_atTop_of_one_lt hbase).atTop_mul_const hq₀)

/-- A skew-symmetric `3 × 3` real quiver is mutation-unbounded if and only if its mutation class
contains a cyclic quiver of quiver norm strictly greater than `2`. -/
theorem not_isMutationBounded_iff_exists_cyclic_gt_two {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) :
    ¬ B.IsMutationBounded ↔
      ∃ B' ∈ B.orderedMutationClass, B'.IsCyclicWeightedQuiver ∧ 2 < B'.quiverNorm := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hconn : B.IsConnectedWeightedQuiver := by
      by_contra hdis
      exact hnot (isMutationBounded_of_not_isConnected hB hdis).2.1
    obtain ⟨B₁, hB₁_mem, hB₁_gt⟩ := not_isMutationBounded_iff.mp hnot 2
    have hB₁_skew : B₁ᵀ = -B₁ := skewSymm_of_mem_orderedMutationClass hB hB₁_mem
    have hB₁_conn : B₁.IsConnectedWeightedQuiver :=
      isConnectedWeightedQuiver_of_mem_orderedMutationClass hconn hB₁_mem
    obtain ⟨B', hB'_mem, hB'_cyc, hB'_le⟩ :=
      exists_isCyclicWeightedQuiver_quiverNorm_ge_of_isConnected hB₁_skew hB₁_conn
    rw [orderedMutationClass_eq_of_mem hB₁_mem] at hB'_mem
    exact ⟨B', hB'_mem, hB'_cyc, hB₁_gt.trans_le hB'_le⟩
  · rintro ⟨B', hB'_mem, hcyc, hgt⟩
    rw [← isMutationBounded_iff_of_mem hB'_mem]
    have hB'_skew : B'ᵀ = -B' := skewSymm_of_mem_orderedMutationClass hB hB'_mem
    obtain ⟨σ, s, hsub⟩ := exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic hB'_skew hcyc
    set p₀ := maxWeight B'
    set q₀ := midWeight B'
    set r₀ := minWeight B'
    have hr₀ : 0 < r₀ := minWeight_pos_of_isCyclic hB'_skew hcyc
    have hrq₀ : r₀ ≤ q₀ := minWeight_le_midWeight B'
    have hp₀ : 2 < p₀ := by dsimp [p₀]; rwa [maxWeight_eq_quiverNorm hB'_skew]
    have hequiv : B'.IsMutationBounded ↔ (cyclicQuiverMatrix p₀ q₀ r₀).IsMutationBounded := by
      rw [← hsub, isMutationBounded_submatrix_equiv_iff]
      cases s <;> simp
    rw [hequiv, not_isMutationBounded_iff]
    intro M
    obtain ⟨i, hi⟩ := (tendsto_atTop.mp (tendsto_altWeightQ_atTop hr₀ hrq₀ hp₀) (M + 1)).exists
    refine ⟨(cyclicQuiverMatrix p₀ q₀ r₀).orderedMatrixAtWord (altMutationPairWord i),
      (cyclicQuiverMatrix p₀ q₀ r₀).orderedMatrixAtWord_mem_orderedMutationClass _, ?_⟩
    rw [orderedMatrixAtWord_altMutationPairWord hr₀ hrq₀ hp₀ i]
    have hle : altWeightQ p₀ q₀ r₀ i ≤
        (cyclicQuiverMatrix p₀ (altWeightQ p₀ q₀ r₀ i) (altWeightR p₀ q₀ r₀ i)).quiverNorm := by
      have h12 := (cyclicQuiverMatrix p₀ (altWeightQ p₀ q₀ r₀ i)
        (altWeightR p₀ q₀ r₀ i)).abs_apply_le_quiverNorm 1 2
      rw [cyclicQuiverMatrix_one_two] at h12
      exact (le_abs_self _).trans h12
    linarith

/-- A skew-symmetric `3 × 3` real quiver is mutation-bounded if and only if every cyclic quiver in
its mutation class has quiver norm at most `2`. -/
theorem isMutationBounded_iff_forall_cyclic_le_two {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    B.IsMutationBounded ↔
      ∀ B' ∈ B.orderedMutationClass, B'.IsCyclicWeightedQuiver → B'.quiverNorm ≤ 2 := by
  have h := not_isMutationBounded_iff_exists_cyclic_gt_two hB
  rw [← not_iff_not]
  push Not
  exact h

/-! ### 3. Cyclic Markov Inequalities above Threshold 4 -/

/-- Any sorted positive triple `0 < r ≤ q ≤ p` with `4 < cyclicMarkov p q r` satisfies
`Real.sqrt 2 < p`. -/
theorem sqrt_two_lt_of_cyclicMarkov_gt_four {p q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p)
    (hC : 4 < cyclicMarkov p q r) : Real.sqrt 2 < p := by
  by_contra hp
  push Not at hp
  set s := Real.sqrt 2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lt_two : s < 2 := by nlinarith
  have hq_pos : 0 < q := hr.trans_le hrq
  have hp_pos : 0 < p := hq_pos.trans_le hqp
  have hqs : q ≤ s := hqp.trans hp
  have hrs : r < 2 := (hrq.trans hqs).trans_lt hs_lt_two
  have hstep1 : cyclicMarkov p q r ≤ cyclicMarkov s q r := by
    have hdiff : cyclicMarkov s q r - cyclicMarkov p q r =
        (s - p) * ((s - p) + p * (2 - r) + (p - q) * r) := by
      rw [cyclicMarkov_def, cyclicMarkov_def]; ring
    have hfac : 0 ≤ (s - p) + p * (2 - r) + (p - q) * r := by nlinarith
    have hprod : 0 ≤ (s - p) * ((s - p) + p * (2 - r) + (p - q) * r) :=
      mul_nonneg (by linarith) hfac
    linarith
  have hstep2 : cyclicMarkov s q r ≤ cyclicMarkov s s r := by
    have hdiff : cyclicMarkov s s r - cyclicMarkov s q r =
        (s - q) * ((s - q) + (2 - s) * q + s * (q - r)) := by
      rw [cyclicMarkov_def, cyclicMarkov_def]; ring
    have hfac : 0 ≤ (s - q) + (2 - s) * q + s * (q - r) := by nlinarith
    have hprod : 0 ≤ (s - q) * ((s - q) + (2 - s) * q + s * (q - r)) :=
      mul_nonneg (by linarith) hfac
    linarith
  have hstep3 : cyclicMarkov s s r < 4 := by
    have heval : cyclicMarkov s s r = 4 - r * (2 - r) := by
      rw [cyclicMarkov_def]
      nlinarith [hs_sq]
    nlinarith
  linarith

/-- Every cyclic skew-symmetric `3 × 3` real quiver `B` with `4 < markovConstant B` satisfies
`Real.sqrt 2 < maxWeight B`. -/
theorem sqrt_two_lt_maxWeight_of_isCyclic_of_four_lt_markovConstant
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hcyc : B.IsCyclicWeightedQuiver) (hB : Bᵀ = -B)
    (hC : 4 < markovConstant B) : Real.sqrt 2 < maxWeight B := by
  rw [markovConstant_eq_sorted_of_isCyclic hcyc] at hC
  exact sqrt_two_lt_of_cyclicMarkov_gt_four (minWeight_pos_of_isCyclic hB hcyc)
    (minWeight_le_midWeight B) (midWeight_le_maxWeight B) hC

/-- Every sorted positive triple `0 < r ≤ q ≤ p ≤ 2` with `4 < cyclicMarkov p q r` satisfies
`cyclicMarkov p q r < 8`. -/
theorem cyclicMarkov_lt_eight_of_le_two {p q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p)
    (hp2 : p ≤ 2) (hC : 4 < cyclicMarkov p q r) : cyclicMarkov p q r < 8 := by
  have hp_sqrt : Real.sqrt 2 < p := sqrt_two_lt_of_cyclicMarkov_gt_four hr hrq hqp hC
  have hs_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp1 : 1 < p := by nlinarith [Real.sqrt_nonneg 2]
  have hq0 : 0 < q := hr.trans_le hrq
  have hsub : 0 < p * q - r := by nlinarith
  rw [cyclicMarkov_def]
  nlinarith

/-- For every sorted positive triple `0 < r ≤ q ≤ p ≤ 2` with `4 < cyclicMarkov p q r`, the mutated
weight `p * q - r` strictly exceeds `(cyclicMarkov p q r / 4) * q`. -/
theorem markov_quarter_mul_lt_sub_of_le_two {p q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p)
    (hp2 : p ≤ 2) (hC : 4 < cyclicMarkov p q r) :
    (cyclicMarkov p q r / 4) * q < p * q - r := by
  have hq : 0 < q := hr.trans_le hrq
  have hq2 : q ≤ 2 := hqp.trans hp2
  let F : ℝ → ℝ := fun x ↦ 4 * (x * q - r) - cyclicMarkov x q r * q
  suffices 0 < F p by dsimp [F] at this; linarith
  have hF_diff : ∀ x₁ x₂ : ℝ, F x₂ - F x₁ = q * (x₂ - x₁) * (4 - x₁ - x₂ + q * r) := by
    intro x₁ x₂; simp only [F, cyclicMarkov_def]; ring
  have hF_lt : ∀ {x₁ x₂ : ℝ}, x₁ < x₂ → x₂ ≤ 2 → F x₁ < F x₂ := by
    intro x₁ x₂ hx hx₂
    have hpos : 0 < q * (x₂ - x₁) * (4 - x₁ - x₂ + q * r) :=
      mul_pos (mul_pos hq (by linarith)) (by nlinarith)
    linarith [hF_diff x₁ x₂]
  have hF_le : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → x₂ ≤ 2 → F x₁ ≤ F x₂ := by
    intro x₁ x₂ hx hx₂
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_rfl
    · exact (hF_lt hlt hx₂).le
  set t := r / q
  have ht0 : 0 < t := div_pos hr hq
  have ht1 : t ≤ 1 := (div_le_one hq).mpr hrq
  have hr_eq : r = t * q := (div_mul_cancel₀ r hq.ne').symm
  rcases le_or_gt q (1 + t) with hq_le | hq_gt
  · set pstar := 1 + t
    have hpstar2 : pstar ≤ 2 := by linarith
    have hC_pstar : cyclicMarkov pstar q r ≤ 4 := by
      have hid1 : cyclicMarkov (1 + t) q (t * q) = (1 + t) ^ 2 + (1 - t) * q ^ 2 := by
        rw [cyclicMarkov_def]; ring
      have hle1 : (1 - t) * q ^ 2 ≤ (1 - t) * (1 + t) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have hid2 : 4 - ((1 + t) ^ 2 + (1 - t) * (1 + t) ^ 2) = (1 - t) ^ 2 * (2 + t) := by ring
      have hnonneg : 0 ≤ (1 - t) ^ 2 * (2 + t) := by positivity
      rw [hr_eq]
      linarith
    have hpstar_lt : pstar < p := by
      by_contra hple
      push Not at hple
      have hC_diff : cyclicMarkov pstar q r - cyclicMarkov p q r =
          (pstar - p) * (pstar + p - q * r) := by
        rw [cyclicMarkov_def, cyclicMarkov_def]; ring
      have hsum_nonneg : 0 ≤ pstar + p - q * r := by
        rcases le_or_gt r 1 with hr1 | hr1
        · have : pstar + p - q * r = (1 + t) + (p - q) + q * (1 - r) := by ring
          rw [this]; positivity
        · have hid : pstar + p - q * (t * q) = (p - q) + (1 + t) * (1 - t) * (2 + t) +
              (1 + t - q) * (t * (1 + t) + t * q - 1) := by
            dsimp [pstar]; ring
          rw [hr_eq, hid]
          have h1 : 0 ≤ (1 + t) * (1 - t) * (2 + t) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          have h2 : 0 ≤ (1 + t - q) * (t * (1 + t) + t * q - 1) :=
            mul_nonneg (by linarith) (by nlinarith)
          linarith
      have hge0 : 0 ≤ cyclicMarkov pstar q r - cyclicMarkov p q r := by
        rw [hC_diff]; exact mul_nonneg (by linarith) hsum_nonneg
      linarith
    have hFpstar : 0 ≤ F pstar := by
      have hsub_eq : pstar * q - r = q := by rw [hr_eq]; dsimp [pstar]; ring
      have hFeq : F pstar = q * (4 - cyclicMarkov pstar q r) := by
        dsimp [F]; rw [hsub_eq]; ring
      rw [hFeq]
      exact mul_nonneg hq.le (by linarith)
    exact hFpstar.trans_lt (hF_lt hpstar_lt hp2)
  · have hr_lt : r < q ^ 2 - q := by nlinarith [hr_eq]
    set s := Real.sqrt 2
    have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
    have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rcases le_or_gt q s with hqs | hqs
    · have hsp : s < p := sqrt_two_lt_of_cyclicMarkov_gt_four hr hrq hqp hC
      have hCs : cyclicMarkov s q r ≤ 4 := by
        by_contra hgt
        push Not at hgt
        exact lt_irrefl s (sqrt_two_lt_of_cyclicMarkov_gt_four hr hrq hqs hgt)
      have hsq_gt : q < s * q - r := by nlinarith
      have hFs : 0 < F s := by
        dsimp [F]
        nlinarith
      exact hFs.trans (hF_lt hsp hp2)
    · suffices 0 < F q from this.trans_le (hF_le hqp hp2)
      let g : ℝ → ℝ := fun y ↦ 4 * (q ^ 2 - y) - cyclicMarkov q q y * q
      have hFq : F q = g r := by dsimp [F, g]; ring
      rw [hFq]
      set L := q ^ 2 - q
      have hL : 0 < L := by linarith
      set u := r / L
      have hu0 : 0 < u := div_pos hr hL
      have hu1 : u < 1 := (div_lt_one hL).mpr hr_lt
      have hr_uL : r = u * L := (div_mul_cancel₀ r hL.ne').symm
      have hconc : g (u * L) = (1 - u) * g 0 + u * g L + q * u * (1 - u) * L ^ 2 := by
        simp only [g, cyclicMarkov_def]; ring
      have hg0 : 0 ≤ g 0 := by
        have : g 0 = 2 * q ^ 2 * (2 - q) := by simp only [g, cyclicMarkov_def]; ring
        rw [this]; exact mul_nonneg (by positivity) (by linarith)
      have hgL : 0 ≤ g L := by
        have : g L = q * (q + 1) * (q - 2) ^ 2 := by simp only [g, L, cyclicMarkov_def]; ring
        rw [this]; positivity
      have hstrict : 0 < q * u * (1 - u) * L ^ 2 :=
        mul_pos (mul_pos (mul_pos hq hu0) (by linarith)) (sq_pos_of_pos hL)
      rw [hr_uL, hconc]
      nlinarith [mul_nonneg (show 0 ≤ 1 - u by linarith) hg0, mul_nonneg hu0.le hgL]

/-- For every sorted positive triple `0 < r ≤ q ≤ p < 2` with `4 < cyclicMarkov p q r`, the mutated
weight `p * q - r` strictly exceeds `(cyclicMarkov p q r / 4) * q`. -/
theorem markov_quarter_mul_lt_sub_of_lt_two {p q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p)
    (hp2 : p < 2) (hC : 4 < cyclicMarkov p q r) :
    (cyclicMarkov p q r / 4) * q < p * q - r :=
  markov_quarter_mul_lt_sub_of_le_two hr hrq hqp hp2.le hC

/-- Matrix form of the cyclic Markov growth inequality for cyclic skew-symmetric `3 × 3` real
quivers with `maxWeight B ≤ 2` and `4 < markovConstant B`. -/
theorem markov_quarter_mul_midWeight_lt_of_isCyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hcyc : B.IsCyclicWeightedQuiver) (hB : Bᵀ = -B) (hp2 : maxWeight B ≤ 2)
    (hC : 4 < markovConstant B) :
    (markovConstant B / 4) * midWeight B < maxWeight B * midWeight B - minWeight B := by
  rw [markovConstant_eq_sorted_of_isCyclic hcyc] at hC ⊢
  exact markov_quarter_mul_lt_sub_of_le_two (minWeight_pos_of_isCyclic hB hcyc)
    (minWeight_le_midWeight B) (midWeight_le_maxWeight B) hp2 hC

/-- For every sorted positive triple `0 < r ≤ q ≤ p` with `Real.sqrt 2 < q` and
`4 < cyclicMarkov p q r < 8`, the mutated weight `p * q - r` strictly exceeds
`(cyclicMarkov p q r / 4) * q`. -/
theorem markov_quarter_mul_lt_sub_of_sqrt_two_lt_mid {p q r : ℝ} (hr : 0 < r) (hrq : r ≤ q)
    (hqp : q ≤ p) (hq2 : Real.sqrt 2 < q) (hC4 : 4 < cyclicMarkov p q r)
    (hC8 : cyclicMarkov p q r < 8) :
    (cyclicMarkov p q r / 4) * q < p * q - r := by
  have hq : 0 < q := hr.trans_le hrq
  have hq_sq : 2 < q ^ 2 := by
    have hs_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  rcases le_or_gt p 2 with hp2 | hp2
  · exact markov_quarter_mul_lt_sub_of_le_two hr hrq hqp hp2 hC4
  rcases le_or_gt 3 p with hp3 | hp3
  · nlinarith
  rcases le_or_gt r ((p - 2) * q) with hr_le | hr_gt
  · nlinarith
  · let H : ℝ → ℝ := fun y ↦ 4 * (p * q - y) - cyclicMarkov p q y * q
    suffices 0 < H r by dsimp [H] at this; linarith
    set a := (p - 2) * q
    set b := q
    have hba : 0 < b - a := by linarith
    set u := (r - a) / (b - a)
    have hu0 : 0 < u := div_pos (by linarith) hba
    have hu1 : u ≤ 1 := (div_le_one hba).mpr (by linarith)
    have hr_conv : r = (1 - u) * a + u * b := by
      have : u * (b - a) = r - a := div_mul_cancel₀ (r - a) hba.ne'
      linarith
    have hconc : H ((1 - u) * a + u * b) =
        (1 - u) * H a + u * H b + q * u * (1 - u) * (b - a) ^ 2 := by
      simp only [H, cyclicMarkov_def]; ring
    have hHb : 0 < H b := by
      have hid : H b = q * (p - 2) * (q ^ 2 - (p - 2)) := by
        simp only [H, b, cyclicMarkov_def]; ring
      rw [hid]
      exact mul_pos (mul_pos hq (by linarith)) (by linarith)
    have hHa : 0 < H a := by
      have hid : H a = q * (8 - p ^ 2 - (5 - 2 * p) * q ^ 2) := by
        simp only [H, a, cyclicMarkov_def]; ring
      rw [hid]
      refine mul_pos hq ?_
      rcases le_or_gt p (5 / 2) with hp52 | hp52
      · have hle : (5 - 2 * p) * q ^ 2 ≤ (5 - 2 * p) * p ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        have hfac : 8 - p ^ 2 - (5 - 2 * p) * p ^ 2 = 2 * (p - 2) ^ 2 * (p + 1) := by ring
        have hpos : 0 < 2 * (p - 2) ^ 2 * (p + 1) :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (by linarith)
        linarith
      · have hgt : (2 * p - 5) * 2 < (2 * p - 5) * q ^ 2 :=
          mul_lt_mul_of_pos_left hq_sq (by linarith)
        have hfac : 8 - p ^ 2 + (2 * p - 5) * 2 = 2 - (p - 2) ^ 2 := by ring
        have hpos : 0 < 2 - (p - 2) ^ 2 := by nlinarith
        linarith
    have hcurv : 0 ≤ q * u * (1 - u) * (b - a) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hq.le hu0.le) (by linarith)) (sq_nonneg _)
    rw [hr_conv, hconc]
    nlinarith [mul_nonneg (show 0 ≤ 1 - u by linarith) hHa.le, mul_pos hu0 hHb]

/-- Concrete cyclic connected rank-3 quivers satisfying all hypotheses of Lemma 2.4
(`0 < r ≤ q ≤ p < 2` and `4 < C`) that refute the intermediate proof reductions at `main.tex`
lines 512--519: `B₁ = cyclicQuiverMatrix (199 / 100) 1 (4 / 5)` satisfies `f(√2, 1, 4/5) < 0`
and `C(√2, 1, 4/5) < 4`, while `B₂ = cyclicQuiverMatrix (19 / 10) (19 / 10) (1 / 10)` satisfies
`√2 < midWeight B₂`. -/
theorem lem24_proof_step_counterexample :
    let B₁ := cyclicQuiverMatrix (199 / 100) 1 (4 / 5)
    let B₂ := cyclicQuiverMatrix (19 / 10) (19 / 10) (1 / 10)
    (B₁ᵀ = -B₁ ∧ B₁.IsConnectedWeightedQuiver ∧ B₁.IsCyclicWeightedQuiver ∧
      0 < minWeight B₁ ∧ minWeight B₁ ≤ midWeight B₁ ∧ midWeight B₁ ≤ maxWeight B₁ ∧
      maxWeight B₁ < 2 ∧ 4 < markovConstant B₁ ∧
      (Real.sqrt 2 * midWeight B₁ - minWeight B₁) -
        (cyclicMarkov (Real.sqrt 2) (midWeight B₁) (minWeight B₁) / 4) * midWeight B₁ < 0 ∧
      cyclicMarkov (Real.sqrt 2) (midWeight B₁) (minWeight B₁) < 4) ∧
    (B₂ᵀ = -B₂ ∧ B₂.IsConnectedWeightedQuiver ∧ B₂.IsCyclicWeightedQuiver ∧
      0 < minWeight B₂ ∧ minWeight B₂ ≤ midWeight B₂ ∧ midWeight B₂ ≤ maxWeight B₂ ∧
      maxWeight B₂ < 2 ∧ 4 < markovConstant B₂ ∧
      Real.sqrt 2 < midWeight B₂) := by
  dsimp only
  set B₁ := cyclicQuiverMatrix (199 / 100) 1 (4 / 5)
  set B₂ := cyclicQuiverMatrix (19 / 10) (19 / 10) (1 / 10)
  have hskew₁ : B₁ᵀ = -B₁ := skewSymm_cyclicQuiverMatrix _ _ _
  have hcyc₁ : B₁.IsCyclicWeightedQuiver :=
    isCyclicWeightedQuiver_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hmx₁, hmd₁, hmn₁⟩ :=
    sortedWeights_cyclicQuiverMatrix (p := 199 / 100) (q := 1) (r := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num)
  have hconn₁ : B₁.IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hskew₁, hmd₁]; norm_num
  have hC₁ : 4 < markovConstant B₁ := by
    rw [markovConstant_eq_sorted_of_isCyclic hcyc₁, hmx₁, hmd₁, hmn₁, cyclicMarkov_def]; norm_num
  have hskew₂ : B₂ᵀ = -B₂ := skewSymm_cyclicQuiverMatrix _ _ _
  have hcyc₂ : B₂.IsCyclicWeightedQuiver :=
    isCyclicWeightedQuiver_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hmx₂, hmd₂, hmn₂⟩ :=
    sortedWeights_cyclicQuiverMatrix (p := 19 / 10) (q := 19 / 10) (r := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
  have hconn₂ : B₂.IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hskew₂, hmd₂]; norm_num
  have hC₂ : 4 < markovConstant B₂ := by
    rw [markovConstant_eq_sorted_of_isCyclic hcyc₂, hmx₂, hmd₂, hmn₂, cyclicMarkov_def]; norm_num
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨⟨hskew₁, hconn₁, hcyc₁, by linarith, by linarith, by linarith, by linarith, hC₁, ?_,
    ?_⟩, hskew₂, hconn₂, hcyc₂, by linarith, by linarith, by linarith, by linarith, hC₂, ?_⟩
  · rw [hmd₁, hmn₁, cyclicMarkov_def]
    nlinarith
  · rw [hmd₁, hmn₁, cyclicMarkov_def]
    nlinarith
  · rw [hmd₂]
    nlinarith

end Papers.arxiv_2505_16955
