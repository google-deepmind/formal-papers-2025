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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2505_16955.TopologicalBoundedness

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Final Remarks, Bounded-Yet-Infinite Rank-Three Quiver, and Figure Examples

Formalizes Remarks (1), (3), and (4) in Section 4 (`main.tex` lines 730, 746--832), the existence
of a connected rank-3 real quiver whose mutation class is bounded yet infinite (`main.tex` lines
206, 249--261), and the boundedness of all four example quivers from Figures 1--2 and Section 5.2
(`main.tex` lines 214--249, 955--1021) of `arXiv:2505.16955v3` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_16955.markovConstant_cyclicQuiverMatrix_three`,
  `Papers.arxiv_2505_16955.not_isMutationAcyclic_cyclicQuiverMatrix_three`,
  `Papers.arxiv_2505_16955.not_isMutationBounded_cyclicQuiverMatrix_three`
- `Papers.arxiv_2505_16955.two_mul_cos_arcsin_sqrt_four_sub`,
  `Papers.arxiv_2505_16955.abs_two_mul_cos_le_sqrt_of_mem_Icc`
- `Papers.arxiv_2505_16955.exists_acyclic_of_isCyclic_keep_edge_of_quiverNorm_lt_two`,
  `Papers.arxiv_2505_16955.remark4_sum_sq_identity`,
  `Papers.arxiv_2505_16955.remark4_sum_sq_lt`
- `Papers.arxiv_2505_16955.boundedInfiniteExample`,
  `Papers.arxiv_2505_16955.isMutationBounded_boundedInfiniteExample`,
  `Papers.arxiv_2505_16955.not_isMutationFinite_boundedInfiniteExample`,
  `Papers.arxiv_2505_16955.exists_connected_isMutationBounded_not_isMutationFinite`
- `Papers.arxiv_2505_16955.fig1LeftQuiver`, `Papers.arxiv_2505_16955.fig1CenterQuiver`,
  `Papers.arxiv_2505_16955.fig1RightQuiver`, `Papers.arxiv_2505_16955.fig2Quiver`,
  `Papers.arxiv_2505_16955.isMutationBounded_fig1LeftQuiver`,
  `Papers.arxiv_2505_16955.isMutationBounded_fig1CenterQuiver`,
  `Papers.arxiv_2505_16955.isMutationBounded_fig1RightQuiver`,
  `Papers.arxiv_2505_16955.isMutationBounded_fig2Quiver`

## Source correspondence

- `main.tex` line 730 (Remark 1, cyclic quiver $(3, 3, 3)$ with $C = 0 \le 4$):
  `markovConstant_cyclicQuiverMatrix_three`, `not_isMutationAcyclic_cyclicQuiverMatrix_three`,
  `not_isMutationBounded_cyclicQuiverMatrix_three`.
- `main.tex` lines 746--766 (Remark 3, right-triangle cosine bound $2 \cos \theta = \sqrt{C(Q)}$):
  `two_mul_cos_arcsin_sqrt_four_sub`, `abs_two_mul_cos_le_sqrt_of_mem_Icc`.
- `main.tex` lines 206, 249--261, 768--832 (Remark 4, `[FT2017, Lemma 6.1]`, sum-of-squares
  identity, and existence of bounded-yet-infinite real quiver mutation classes):
  `exists_acyclic_of_isCyclic_keep_edge_of_quiverNorm_lt_two`, `remark4_sum_sq_identity`,
  `remark4_sum_sq_lt`, `boundedInfiniteExample`, `isMutationBounded_boundedInfiniteExample`,
  `not_isMutationFinite_boundedInfiniteExample`,
  `exists_connected_isMutationBounded_not_isMutationFinite`.
- `main.tex` lines 214--249, 955--1021 (Figures 1--2 and Section 5.2 example quivers):
  `fig1LeftQuiver`, `fig1CenterQuiver`, `fig1RightQuiver`, `fig2Quiver`,
  `isMutationBounded_fig1LeftQuiver`, `isMutationBounded_fig1CenterQuiver`,
  `isMutationBounded_fig1RightQuiver`, `isMutationBounded_fig2Quiver`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix Set
open scoped ENNReal Topology

noncomputable section

/-! ### 1. Cyclic Quiver `(3, 3, 3)` with `C = 0 ≤ 4`: Mutation-Cyclic and Unbounded -/

/-- The cyclic quiver `cyclicQuiverMatrix 3 3 3` has Markov constant `0`. -/
theorem markovConstant_cyclicQuiverMatrix_three :
    markovConstant (cyclicQuiverMatrix 3 3 3) = 0 := by
  have hcyc : (cyclicQuiverMatrix 3 3 3).IsCyclicWeightedQuiver :=
    isCyclicWeightedQuiver_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num)
  rw [markovConstant_of_isCyclic hcyc, cyclicMarkov_def]
  simp
  norm_num

/-- The cyclic quiver `cyclicQuiverMatrix 3 3 3` satisfies `markovConstant ≤ 4`. -/
theorem markovConstant_cyclicQuiverMatrix_three_le_four :
    markovConstant (cyclicQuiverMatrix 3 3 3) ≤ 4 := by
  rw [markovConstant_cyclicQuiverMatrix_three]
  norm_num

/-- The cyclic quiver `cyclicQuiverMatrix 3 3 3` is not mutation-acyclic. -/
theorem not_isMutationAcyclic_cyclicQuiverMatrix_three :
    ¬ (cyclicQuiverMatrix 3 3 3).IsMutationAcyclic := by
  rw [isMutationAcyclic_iff]
  rintro ⟨B', hmem, hacyc⟩
  have hskew0 : (cyclicQuiverMatrix 3 3 3)ᵀ = -cyclicQuiverMatrix 3 3 3 :=
    skewSymm_cyclicQuiverMatrix 3 3 3
  have hconn0 : (cyclicQuiverMatrix 3 3 3).IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hskew0,
      (sortedWeights_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num)).2.1]
    norm_num
  have hskew' : B'ᵀ = -B' := skewSymm_of_mem_orderedMutationClass hskew0 hmem
  have hconn' : B'.IsConnectedWeightedQuiver :=
    isConnectedWeightedQuiver_of_mem_orderedMutationClass hconn0 hmem
  have hmid : 0 < midWeight B' := (isConnectedWeightedQuiver_fin_three_iff hskew').mp hconn'
  have hmc : markovConstant B' = 0 :=
    (markovConstant_of_mem_orderedMutationClass hskew0 hmem).trans
      markovConstant_cyclicQuiverMatrix_three
  rw [markovConstant_eq_sorted_of_isAcyclic hacyc, acyclicMarkov_def] at hmc
  have hprod : 0 ≤ maxWeight B' * midWeight B' * minWeight B' :=
    mul_nonneg (mul_nonneg (maxWeight_nonneg B') hmid.le) (minWeight_nonneg B')
  nlinarith [sq_nonneg (maxWeight B'), sq_nonneg (minWeight B')]

/-- The cyclic quiver `cyclicQuiverMatrix 3 3 3` is not mutation-bounded. -/
theorem not_isMutationBounded_cyclicQuiverMatrix_three :
    ¬ (cyclicQuiverMatrix 3 3 3).IsMutationBounded := by
  rw [not_isMutationBounded_iff_exists_cyclic_gt_two (skewSymm_cyclicQuiverMatrix 3 3 3)]
  refine ⟨cyclicQuiverMatrix 3 3 3, (cyclicQuiverMatrix 3 3 3).self_mem_orderedMutationClass,
    isCyclicWeightedQuiver_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [← maxWeight_eq_quiverNorm (skewSymm_cyclicQuiverMatrix 3 3 3),
    (sortedWeights_cyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num


/-! ### 2. Spherical Right-Triangle Cosine Bound -/

/-- For `0 ≤ C ≤ 4`, `2 * Real.cos (Real.arcsin (Real.sqrt (4 - C) / 2)) = Real.sqrt C`. -/
theorem two_mul_cos_arcsin_sqrt_four_sub {C : ℝ} (hC0 : 0 ≤ C) (hC4 : C ≤ 4) :
    2 * Real.cos (Real.arcsin (Real.sqrt (4 - C) / 2)) = Real.sqrt C := by
  rw [Real.cos_arcsin]
  have hsq4 : (Real.sqrt (4 - C)) ^ 2 = 4 - C := Real.sq_sqrt (by linarith)
  have hsqC : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC0
  have hid : 1 - (Real.sqrt (4 - C) / 2) ^ 2 = (Real.sqrt C / 2) ^ 2 := by
    nlinarith [hsq4, hsqC]
  rw [hid, Real.sqrt_sq (by positivity)]
  ring

/-- For `0 ≤ C ≤ 4` and `θ` in
`[Real.arcsin (Real.sqrt (4 - C) / 2), Real.pi - Real.arcsin (Real.sqrt (4 - C) / 2)]`,
`|2 * Real.cos θ| ≤ Real.sqrt C`. -/
theorem abs_two_mul_cos_le_sqrt_of_mem_Icc {C θ : ℝ} (hC0 : 0 ≤ C) (hC4 : C ≤ 4)
    (hθ : θ ∈ Icc (Real.arcsin (Real.sqrt (4 - C) / 2))
      (Real.pi - Real.arcsin (Real.sqrt (4 - C) / 2))) :
    |2 * Real.cos θ| ≤ Real.sqrt C := by
  set α := Real.arcsin (Real.sqrt (4 - C) / 2)
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr (by positivity)
  have hα_pi2 : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hθ0 : 0 ≤ θ := hα0.trans hθ.1
  have hθ_pi : θ ≤ Real.pi := hθ.2.trans (by linarith)
  have hupper : Real.cos θ ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi hα0 hθ_pi hθ.1
  have hlower : -Real.cos α ≤ Real.cos θ := by
    rw [← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) hθ.2
  have habs : |Real.cos θ| ≤ Real.cos α := abs_le.mpr ⟨hlower, hupper⟩
  calc |2 * Real.cos θ| = 2 * |Real.cos θ| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2 * Real.cos α := mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = Real.sqrt C := two_mul_cos_arcsin_sqrt_four_sub hC0 hC4

/-! ### 3. Edge-Preserving Cyclic-to-Acyclic Reduction and Bounded-Yet-Infinite Quiver -/

private lemma exists_acyclic_keep_edge_step_zero {p a b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hle : p * b ≤ a) :
    ∃ B' ∈ (cyclicQuiverMatrix p a b).orderedMutationClass,
      B'.IsAcyclicWeightedQuiver ∧ |B' 0 1| = p := by
  let M := (cyclicQuiverMatrix p a b).orderedMatrixMutation 0
  have hM : M = signedQuiverMatrix (-p) (a - p * b) b :=
    orderedMatrixMutation_cyclicQuiverMatrix_zero hp.le hb.le
  refine ⟨M, (cyclicQuiverMatrix p a b).orderedMatrixMutation_mem_orderedMutationClass 0, ?_, ?_⟩
  · rw [hM, ← not_isCyclicWeightedQuiver_iff,
      isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
    simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two, signedQuiverMatrix_two_zero]
    rintro (⟨h1, _, _⟩ | ⟨_, h2, _⟩) <;> linarith
  · rw [hM, signedQuiverMatrix_zero_one, abs_neg, abs_of_pos hp]

private lemma exists_acyclic_keep_edge_step_one {p a b : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hle : p * a ≤ b) :
    ∃ B' ∈ (cyclicQuiverMatrix p a b).orderedMutationClass,
      B'.IsAcyclicWeightedQuiver ∧ |B' 0 1| = p := by
  let M := (cyclicQuiverMatrix p a b).orderedMatrixMutation 1
  have hM : M = signedQuiverMatrix (-p) (-a) (p * a - b) :=
    orderedMatrixMutation_cyclicQuiverMatrix_one hp.le ha.le
  refine ⟨M, (cyclicQuiverMatrix p a b).orderedMatrixMutation_mem_orderedMutationClass 1, ?_, ?_⟩
  · rw [hM, ← not_isCyclicWeightedQuiver_iff,
      isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
    simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two, signedQuiverMatrix_two_zero]
    rintro (⟨h1, _, _⟩ | ⟨_, _, h3⟩) <;> linarith
  · rw [hM, signedQuiverMatrix_zero_one, abs_neg, abs_of_pos hp]

private lemma lift_acyclic_keep_edge_of_neg_mem {C N : Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ}
    (hN : Nᵀ = -N) (hmem : -N ∈ C.orderedMutationClass)
    (hex : ∃ B' ∈ N.orderedMutationClass, B'.IsAcyclicWeightedQuiver ∧ |B' 0 1| = p) :
    ∃ B' ∈ C.orderedMutationClass, B'.IsAcyclicWeightedQuiver ∧ |B' 0 1| = p := by
  obtain ⟨B', hB'mem, hB'acyc, hB'abs⟩ := hex
  have hB'skew : B'ᵀ = -B' := skewSymm_of_mem_orderedMutationClass hN hB'mem
  have hneg_mem : -B' ∈ C.orderedMutationClass := by
    rw [← orderedMutationClass_eq_of_mem hmem]
    exact neg_mem_orderedMutationClass_neg_iff.mpr hB'mem
  exact ⟨-B', hneg_mem, (isAcyclicWeightedQuiver_neg_iff hB'skew).mpr hB'acyc, by simpa⟩

private lemma exists_acyclic_keep_edge_of_gap {p d : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hd : 0 < d) :
    ∀ (n : ℕ) {a b : ℝ}, 0 < a → 0 < b → d ≤ |a - b| → max a b ≤ n * d →
      ∃ B' ∈ (cyclicQuiverMatrix p a b).orderedMutationClass,
        B'.IsAcyclicWeightedQuiver ∧ |B' 0 1| = p
  | 0, a, b, ha, _, _, hmax => by
    simp only [Nat.cast_zero, zero_mul] at hmax
    linarith [le_max_left a b]
  | n + 1, a, b, ha, hb, hgap, hmax => by
    rcases le_or_gt b a with hba | hab
    · rcases le_or_gt (p * b) a with hle | hlt
      · exact exists_acyclic_keep_edge_step_zero hp hb hle
      · set a' := p * b - a
        have ha' : 0 < a' := by linarith
        have hdiff : d ≤ a - b := by rwa [abs_of_nonneg (by linarith)] at hgap
        have ha_le : a ≤ ((n : ℝ) + 1) * d := by
          simpa only [max_eq_left hba, Nat.cast_add, Nat.cast_one] using hmax
        have hba' : d ≤ b - a' := by
          have : b - a' = (a - b) + (2 - p) * b := by dsimp [a']; ring
          nlinarith
        have hgap' : d ≤ |a' - b| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hba'
        have hmax' : max a' b ≤ n * d := by
          rw [max_eq_right (by linarith : a' ≤ b)]; linarith
        have hmut : -cyclicQuiverMatrix p a' b ∈
            (cyclicQuiverMatrix p a b).orderedMutationClass := by
          have heq : (cyclicQuiverMatrix p a b).orderedMatrixMutation 0 =
              -cyclicQuiverMatrix p a' b := by
            rw [orderedMatrixMutation_cyclicQuiverMatrix_zero hp.le hb.le,
              cyclicQuiverMatrix_def, neg_signedQuiverMatrix]
            dsimp [a']; congr 1 <;> ring
          rw [← heq]
          exact (cyclicQuiverMatrix p a b).orderedMatrixMutation_mem_orderedMutationClass 0
        exact lift_acyclic_keep_edge_of_neg_mem (skewSymm_cyclicQuiverMatrix p a' b) hmut
          (exists_acyclic_keep_edge_of_gap hp hp2 hd n ha' hb hgap' hmax')
    · rcases le_or_gt (p * a) b with hle | hlt
      · exact exists_acyclic_keep_edge_step_one hp ha hle
      · set b' := p * a - b
        have hb' : 0 < b' := by linarith
        have hdiff : d ≤ b - a := by
          rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hgap
        have hb_le : b ≤ ((n : ℝ) + 1) * d := by
          simpa only [max_eq_right hab.le, Nat.cast_add, Nat.cast_one] using hmax
        have hab' : d ≤ a - b' := by
          have : a - b' = (b - a) + (2 - p) * a := by dsimp [b']; ring
          nlinarith
        have hgap' : d ≤ |a - b'| := by rw [abs_of_nonneg (by linarith)]; exact hab'
        have hmax' : max a b' ≤ n * d := by
          rw [max_eq_left (by linarith : b' ≤ a)]; linarith
        have hmut : -cyclicQuiverMatrix p a b' ∈
            (cyclicQuiverMatrix p a b).orderedMutationClass := by
          have heq : (cyclicQuiverMatrix p a b).orderedMatrixMutation 1 =
              -cyclicQuiverMatrix p a b' := by
            rw [orderedMatrixMutation_cyclicQuiverMatrix_one hp.le ha.le,
              cyclicQuiverMatrix_def, neg_signedQuiverMatrix]
            dsimp [b']; congr 1; ring
          rw [← heq]
          exact (cyclicQuiverMatrix p a b).orderedMatrixMutation_mem_orderedMutationClass 1
        exact lift_acyclic_keep_edge_of_neg_mem (skewSymm_cyclicQuiverMatrix p a b') hmut
          (exists_acyclic_keep_edge_of_gap hp hp2 hd n ha hb' hgap' hmax')

/-- For every cyclic rank-3 quiver `cyclicQuiverMatrix p q₀ r₀` with `0 < p < 2`, `0 < q₀`, and
`0 < r₀`, alternating mutations at vertices `0` and `1` reach an acyclic quiver `B'` in the
mutation class preserving `|B' 0 1| = p`. -/
theorem exists_acyclic_of_isCyclic_keep_edge_of_quiverNorm_lt_two {p q₀ r₀ : ℝ}
    (hp : 0 < p) (hp2 : p < 2) (hq₀ : 0 < q₀) (hr₀ : 0 < r₀) :
    ∃ B' ∈ (cyclicQuiverMatrix p q₀ r₀).orderedMutationClass,
      B'.IsAcyclicWeightedQuiver ∧ |B' 0 1| = p := by
  by_cases hne : q₀ = r₀
  · subst hne
    rcases le_or_gt (p * q₀) q₀ with hle | hlt
    · exact exists_acyclic_keep_edge_step_zero hp hq₀ hle
    · set a' := p * q₀ - q₀
      have ha' : 0 < a' := by linarith
      have hd : 0 < |a' - q₀| := abs_pos.mpr (sub_ne_zero.mpr (by dsimp [a']; nlinarith))
      have hceil : max a' q₀ ≤ ⌈max a' q₀ / |a' - q₀|⌉₊ * |a' - q₀| :=
        (div_le_iff₀ hd).mp (Nat.le_ceil _)
      have hmut : -cyclicQuiverMatrix p a' q₀ ∈
          (cyclicQuiverMatrix p q₀ q₀).orderedMutationClass := by
        have heq : (cyclicQuiverMatrix p q₀ q₀).orderedMatrixMutation 0 =
            -cyclicQuiverMatrix p a' q₀ := by
          rw [orderedMatrixMutation_cyclicQuiverMatrix_zero hp.le hq₀.le,
            cyclicQuiverMatrix_def, neg_signedQuiverMatrix]
          dsimp [a']; congr 1 <;> ring
        rw [← heq]
        exact (cyclicQuiverMatrix p q₀ q₀).orderedMatrixMutation_mem_orderedMutationClass 0
      exact lift_acyclic_keep_edge_of_neg_mem (skewSymm_cyclicQuiverMatrix p a' q₀) hmut
        (exists_acyclic_keep_edge_of_gap hp hp2 hd _ ha' hq₀ le_rfl hceil)
  · have hd : 0 < |q₀ - r₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hceil : max q₀ r₀ ≤ ⌈max q₀ r₀ / |q₀ - r₀|⌉₊ * |q₀ - r₀| :=
      (div_le_iff₀ hd).mp (Nat.le_ceil _)
    exact exists_acyclic_keep_edge_of_gap hp hp2 hd _ hq₀ hr₀ le_rfl hceil

/-- If `(p + q * r, q', r')` and `(p, q, r)` have equal acyclic Markov polynomial, then
`q' ^ 2 + r' ^ 2 + (p + q * r) * q' * r' + (p + q * r) * q * r = q ^ 2 + r ^ 2`. -/
theorem remark4_sum_sq_identity {p q r q' r' : ℝ}
    (h : acyclicMarkov (p + q * r) q' r' = acyclicMarkov p q r) :
    q' ^ 2 + r' ^ 2 + (p + q * r) * q' * r' + (p + q * r) * q * r = q ^ 2 + r ^ 2 := by
  rw [acyclicMarkov_def, acyclicMarkov_def] at h
  linear_combination h

/-- When `0 ≤ p`, `0 < q`, `0 < r`, `0 ≤ q'`, `0 ≤ r'`, and
`acyclicMarkov (p + q * r) q' r' = acyclicMarkov p q r`, the sum of squares strictly decreases:
`q' ^ 2 + r' ^ 2 < q ^ 2 + r ^ 2`. -/
theorem remark4_sum_sq_lt {p q r q' r' : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 < r)
    (hq' : 0 ≤ q') (hr' : 0 ≤ r') (h : acyclicMarkov (p + q * r) q' r' = acyclicMarkov p q r) :
    q' ^ 2 + r' ^ 2 < q ^ 2 + r ^ 2 := by
  have hid := remark4_sum_sq_identity h
  have hp' : 0 < p + q * r := by positivity
  have h1 : 0 ≤ (p + q * r) * q' * r' := by positivity
  have h2 : 0 < (p + q * r) * q * r := by positivity
  linarith

/-- Connected acyclic rank-3 real quiver `acyclicQuiverMatrix 1 1 (1 / 2)` whose mutation class is
bounded (`markovConstant = 11 / 4 < 4`) yet infinite. -/
def boundedInfiniteExample : Matrix (Fin 3) (Fin 3) ℝ :=
  acyclicQuiverMatrix 1 1 (1 / 2)

theorem boundedInfiniteExample_def :
    boundedInfiniteExample = acyclicQuiverMatrix 1 1 (1 / 2) := by rfl

theorem skewSymm_boundedInfiniteExample :
    boundedInfiniteExampleᵀ = -boundedInfiniteExample :=
  skewSymm_acyclicQuiverMatrix 1 1 (1 / 2)

/-- `boundedInfiniteExample` is a connected weighted quiver. -/
theorem isConnectedWeightedQuiver_boundedInfiniteExample :
    boundedInfiniteExample.IsConnectedWeightedQuiver := by
  rw [isConnectedWeightedQuiver_fin_three_iff skewSymm_boundedInfiniteExample,
    boundedInfiniteExample_def,
    (sortedWeights_acyclicQuiverMatrix (by norm_num) (by norm_num) (by norm_num)).2.1]
  norm_num

/-- `boundedInfiniteExample` has Markov constant `11 / 4`. -/
theorem markovConstant_boundedInfiniteExample :
    markovConstant boundedInfiniteExample = 11 / 4 := by
  have hacyc : boundedInfiniteExample.IsAcyclicWeightedQuiver :=
    isAcyclicWeightedQuiver_acyclicQuiverMatrix (by norm_num) (by norm_num) 1
  rw [markovConstant_of_isAcyclic hacyc, boundedInfiniteExample_def, acyclicMarkov_def]
  simp
  norm_num

/-- `boundedInfiniteExample` is mutation-bounded. -/
theorem isMutationBounded_boundedInfiniteExample :
    boundedInfiniteExample.IsMutationBounded := by
  have hacyc : boundedInfiniteExample.IsAcyclicWeightedQuiver :=
    isAcyclicWeightedQuiver_acyclicQuiverMatrix (by norm_num) (by norm_num) 1
  refine isMutationBounded_of_isMutationAcyclic_of_markovConstant_lt_four
    skewSymm_boundedInfiniteExample hacyc.isMutationAcyclic ?_
  rw [markovConstant_boundedInfiniteExample]
  norm_num

private lemma rat_cast_posPart (q : ℚ) : ((q⁺ : ℚ) : ℝ) = (q : ℝ)⁺ := by
  rcases le_total q 0 with h | h
  · rw [posPart_eq_zero.mpr h, Rat.cast_zero, posPart_eq_zero.mpr (by exact_mod_cast h)]
  · rw [posPart_eq_self.mpr h, posPart_eq_self.mpr (by exact_mod_cast h)]

private lemma rat_cast_negPart (q : ℚ) : ((q⁻ : ℚ) : ℝ) = (q : ℝ)⁻ := by
  rcases le_total q 0 with h | h
  · rw [negPart_eq_neg.mpr h, Rat.cast_neg, negPart_eq_neg.mpr (by exact_mod_cast h)]
  · rw [negPart_eq_zero.mpr h, Rat.cast_zero, negPart_eq_zero.mpr (by exact_mod_cast h)]

private lemma orderedMatrixAtWord_map_ratCast (Q : Matrix (Fin 3) (Fin 3) ℚ) (w : List (Fin 3)) :
    (Q.map (Rat.cast : ℚ → ℝ)).orderedMatrixAtWord w =
      (Q.orderedMatrixAtWord w).map Rat.cast := by
  induction w generalizing Q with
  | nil => simp
  | cons k w ih =>
    have hstep : (Q.map (Rat.cast : ℚ → ℝ)).orderedMatrixMutation k =
        (Q.orderedMatrixMutation k).map Rat.cast := by
      ext i j
      by_cases h : i = k ∨ j = k
      · simp [orderedMatrixMutation_apply, h]
      · simp [orderedMatrixMutation_apply, h, rat_cast_posPart, rat_cast_negPart]
    rw [orderedMatrixAtWord_cons, hstep, ih, orderedMatrixAtWord_cons]

private lemma exists_rat_matrix_of_mem_boundedInfiniteExample {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B ∈ boundedInfiniteExample.orderedMutationClass) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℚ, B = Q.map Rat.cast := by
  let Q₀ : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | 0, 2 => 1 / 2 | 2, 0 => -(1 / 2)
      | _, _ => 0
  have hQ₀ : boundedInfiniteExample = Q₀.map Rat.cast := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [boundedInfiniteExample_def, acyclicQuiverMatrix_def, Q₀]
  rcases mem_orderedMutationClass_iff.mp hB with ⟨w, rfl⟩
  exact ⟨Q₀.orderedMatrixAtWord w, by rw [hQ₀, orderedMatrixAtWord_map_ratCast]⟩

private lemma nat_sq_mod_four (n : ℕ) : (n ^ 2) % 4 = if n % 2 = 0 then 0 else 1 := by
  rw [sq, Nat.mul_mod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · have h2 : n % 2 = 0 := by omega
    rw [h, h2]; decide
  · have h2 : n % 2 = 1 := by omega
    rw [h, h2]; decide
  · have h2 : n % 2 = 0 := by omega
    rw [h, h2]; decide
  · have h2 : n % 2 = 1 := by omega
    rw [h, h2]; decide

private lemma nat_sq_add_sq_eq_eleven_mul_sq :
    ∀ c : ℕ, ∀ a b : ℕ, a ^ 2 + b ^ 2 = 11 * c ^ 2 → c = 0 := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro a b hab
    by_contra hc0
    have hmod := congrArg (· % 4) hab
    have ha4 := nat_sq_mod_four a
    have hb4 := nat_sq_mod_four b
    have hc4 := nat_sq_mod_four c
    have heven : a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by split_ifs at ha4 hb4 hc4 <;> omega
    have ha_eq : a = 2 * (a / 2) := by omega
    have hb_eq : b = 2 * (b / 2) := by omega
    have hc_eq : c = 2 * (c / 2) := by omega
    have hdesc : (a / 2) ^ 2 + (b / 2) ^ 2 = 11 * (c / 2) ^ 2 := by
      have h4 : 4 * ((a / 2) ^ 2 + (b / 2) ^ 2) = 4 * (11 * (c / 2) ^ 2) := by
        calc 4 * ((a / 2) ^ 2 + (b / 2) ^ 2) = (2 * (a / 2)) ^ 2 + (2 * (b / 2)) ^ 2 := by ring
          _ = a ^ 2 + b ^ 2 := by rw [← ha_eq, ← hb_eq]
          _ = 11 * c ^ 2 := hab
          _ = 11 * (2 * (c / 2)) ^ 2 := by rw [← hc_eq]
          _ = 4 * (11 * (c / 2) ^ 2) := by ring
      omega
    have := ih (c / 2) (by omega) (a / 2) (b / 2) hdesc
    omega

private lemma rat_scale_two_mul_den (q : ℚ) {m : ℕ} (hm : m ≠ 0) :
    ((2 * q.num * m : ℤ) : ℚ) / (2 * (q.den * m : ℕ)) = q := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  push_cast
  calc 2 * (q.num : ℚ) * m / (2 * (q.den * m)) = (q.num : ℚ) / q.den := by field_simp
    _ = q := Rat.num_div_den q

private lemma minWeight_pos_of_acyclic_mem_boundedInfiniteExample {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hmem : B ∈ boundedInfiniteExample.orderedMutationClass)
    (hacyc : B.IsAcyclicWeightedQuiver) : 0 < minWeight B := by
  refine lt_of_le_of_ne (minWeight_nonneg B) fun hmin0 ↦ ?_
  have hmc : markovConstant B = 11 / 4 :=
    (markovConstant_of_mem_orderedMutationClass skewSymm_boundedInfiniteExample hmem).trans
      markovConstant_boundedInfiniteExample
  rw [markovConstant_eq_sorted_of_isAcyclic hacyc, acyclicMarkov_def, ← hmin0] at hmc
  obtain ⟨Q, rfl⟩ := exists_rat_matrix_of_mem_boundedInfiniteExample hmem
  have hrat_entry (i j : Fin 3) : ∃ q : ℚ, |(Q.map (Rat.cast : ℚ → ℝ)) i j| = (q : ℝ) :=
    ⟨|Q i j|, by simp⟩
  obtain ⟨x, y, hx, hy⟩ : ∃ x y : ℚ, maxWeight (Q.map (Rat.cast : ℚ → ℝ)) = x ∧
      midWeight (Q.map (Rat.cast : ℚ → ℝ)) = y := by
    obtain ⟨q01, h01⟩ := hrat_entry 0 1
    obtain ⟨q12, h12⟩ := hrat_entry 1 2
    obtain ⟨q20, h20⟩ := hrat_entry 2 0
    rcases sortedWeights_perm_cases (Q.map (Rat.cast : ℚ → ℝ)) with
      ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩
    exacts [⟨q01, q12, e1.trans h01, e2.trans h12⟩, ⟨q01, q20, e1.trans h01, e2.trans h20⟩,
      ⟨q12, q01, e1.trans h12, e2.trans h01⟩, ⟨q12, q20, e1.trans h12, e2.trans h20⟩,
      ⟨q20, q01, e1.trans h20, e2.trans h01⟩, ⟨q20, q12, e1.trans h20, e2.trans h12⟩]
  rw [hx, hy] at hmc
  have hrat_eq : x ^ 2 + y ^ 2 = (11 / 4 : ℚ) :=
    Rat.cast_injective (α := ℝ) (by push_cast; linarith)
  have hc_pos : 0 < x.den * y.den := Nat.mul_pos x.pos y.pos
  let a : ℤ := 2 * x.num * y.den
  let b : ℤ := 2 * y.num * x.den
  have hxa : (a : ℚ) / (2 * (x.den * y.den : ℕ)) = x := rat_scale_two_mul_den x y.pos.ne'
  have hyb : (b : ℚ) / (2 * (x.den * y.den : ℕ)) = y := by
    rw [Nat.mul_comm x.den y.den]; exact rat_scale_two_mul_den y x.pos.ne'
  have hrat_ab : ((a : ℚ) / (2 * (x.den * y.den : ℕ))) ^ 2 +
      ((b : ℚ) / (2 * (x.den * y.den : ℕ))) ^ 2 = 11 / 4 := by
    rw [hxa, hyb]; exact hrat_eq
  have hd_ne : (2 * ((x.den * y.den : ℕ) : ℚ)) ≠ 0 := by positivity
  have hq_int : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = 11 * ((x.den * y.den : ℕ) : ℚ) ^ 2 := by
    have hmul := congrArg (fun z : ℚ ↦ z * (2 * ((x.den * y.den : ℕ) : ℚ)) ^ 2) hrat_ab
    field_simp at hmul
    linarith
  have hz_int : a ^ 2 + b ^ 2 = 11 * ((x.den * y.den : ℕ) : ℤ) ^ 2 := by exact_mod_cast hq_int
  have hnat : a.natAbs ^ 2 + b.natAbs ^ 2 = 11 * (x.den * y.den) ^ 2 := by
    have hza : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_pow_two a
    have hzb : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_pow_two b
    exact_mod_cast (by linarith : (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 =
      11 * ((x.den * y.den : ℕ) : ℤ) ^ 2)
  exact hc_pos.ne' (nat_sq_add_sq_eq_eleven_mul_sq _ _ _ hnat)

private lemma exists_cyclic_strict_increase_of_acyclicQuiverMatrix {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ (τ : Fin 3 ≃ Fin 3) (p' q₁ r₁ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      M ∈ (acyclicQuiverMatrix a b c).orderedMutationClass ∧
        maxWeight (acyclicQuiverMatrix a b c) < p' ∧ 0 < q₁ ∧ 0 < r₁ ∧
        M.submatrix τ τ = -cyclicQuiverMatrix p' q₁ r₁ := by
  have hmx : maxWeight (acyclicQuiverMatrix a b c) = max a (max b c) := by
    simp [maxWeight_def, acyclicQuiverMatrix_def, abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
  have hcases : max a (max b c) = a ∨ max a (max b c) = b ∨ max a (max b c) = c := by
    rcases max_choice b c with hbc | hbc <;> rw [hbc]
    · rcases max_choice a b with hab | hab <;> [exact Or.inl hab; exact Or.inr (Or.inl hab)]
    · rcases max_choice a c with hac | hac <;> [exact Or.inl hac; exact Or.inr (Or.inr hac)]
  rcases hcases with hmax_a | hmax_b | hmax_c
  · let M := (acyclicQuiverMatrix a b c).orderedMatrixAtWord [0, 2]
    refine ⟨Equiv.refl _, a + b * c, b, c, M,
      (acyclicQuiverMatrix a b c).orderedMatrixAtWord_mem_orderedMutationClass [0, 2],
      by rw [hmx, hmax_a]; nlinarith, hb, hc, ?_⟩
    have hstep0 : (acyclicQuiverMatrix a b c).orderedMatrixMutation 0 =
        signedQuiverMatrix (-a) b (-c) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [orderedMatrixMutation_apply, acyclicQuiverMatrix_def, posPart_eq_self.mpr ha.le,
          posPart_eq_self.mpr hc.le, negPart_eq_zero.mpr ha.le, negPart_eq_zero.mpr hc.le]
    change M = _
    simp only [M, orderedMatrixAtWord_cons, orderedMatrixAtWord_nil, hstep0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [orderedMatrixMutation_apply, cyclicQuiverMatrix_def, posPart_eq_self.mpr hb.le,
        posPart_eq_self.mpr hc.le, negPart_eq_zero.mpr hb.le, negPart_eq_zero.mpr hc.le]
    ring
  · let M := (acyclicQuiverMatrix a b c).orderedMatrixAtWord [2, 0]
    refine ⟨perm120, b + a * c, c, a, M,
      (acyclicQuiverMatrix a b c).orderedMatrixAtWord_mem_orderedMutationClass [2, 0],
      by rw [hmx, hmax_b]; nlinarith, hc, ha, ?_⟩
    have hstep2 : (acyclicQuiverMatrix a b c).orderedMatrixMutation 2 =
        signedQuiverMatrix a (-b) (-c) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [orderedMatrixMutation_apply, acyclicQuiverMatrix_def, posPart_eq_self.mpr hb.le,
          posPart_eq_self.mpr hc.le, negPart_eq_zero.mpr hb.le, negPart_eq_zero.mpr hc.le]
    have hp120 : perm120 0 = 1 ∧ perm120 1 = 2 ∧ perm120 2 = 0 := ⟨rfl, rfl, rfl⟩
    simp only [M, orderedMatrixAtWord_cons, orderedMatrixAtWord_nil, hstep2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hp120.1, hp120.2.1, hp120.2.2, orderedMatrixMutation_apply, cyclicQuiverMatrix_def,
        posPart_eq_self.mpr ha.le, posPart_eq_self.mpr hc.le,
        negPart_eq_zero.mpr ha.le, negPart_eq_zero.mpr hc.le] <;> ring
  · let M := (acyclicQuiverMatrix a b c).orderedMatrixMutation 1
    refine ⟨perm201, c + a * b, a, b, M,
      (acyclicQuiverMatrix a b c).orderedMatrixMutation_mem_orderedMutationClass 1,
      by rw [hmx, hmax_c]; nlinarith, ha, hb, ?_⟩
    have hp201 : perm201 0 = 2 ∧ perm201 1 = 0 ∧ perm201 2 = 1 := ⟨rfl, rfl, rfl⟩
    simp only [M, orderedMatrixMutation_acyclicQuiverMatrix_one ha.le hb.le]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hp201.1, hp201.2.1, hp201.2.2, cyclicQuiverMatrix_def] <;> ring

/-- `boundedInfiniteExample` is not mutation-finite, establishing that a rank-3 real quiver can be
mutation-bounded while having an infinite mutation class. -/
theorem not_isMutationFinite_boundedInfiniteExample :
    ¬ boundedInfiniteExample.IsMutationFinite := by
  intro hfin
  have hacyc0 : boundedInfiniteExample.IsAcyclicWeightedQuiver :=
    isAcyclicWeightedQuiver_acyclicQuiverMatrix (by norm_num) (by norm_num) 1
  let S : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    {B ∈ boundedInfiniteExample.orderedMutationClass | B.IsAcyclicWeightedQuiver}
  have hS_fin : S.Finite := (isMutationFinite_iff.mp hfin).subset fun _ h ↦ h.1
  have hS_ne : hS_fin.toFinset.Nonempty :=
    ⟨boundedInfiniteExample, hS_fin.mem_toFinset.mpr
      ⟨boundedInfiniteExample.self_mem_orderedMutationClass, hacyc0⟩⟩
  obtain ⟨B, hB_finset, hB_max⟩ := hS_fin.toFinset.exists_max_image maxWeight hS_ne
  obtain ⟨hB_mem, hB_acyc⟩ := hS_fin.mem_toFinset.mp hB_finset
  have hB_skew : Bᵀ = -B :=
    skewSymm_of_mem_orderedMutationClass skewSymm_boundedInfiniteExample hB_mem
  have hB_min_pos : 0 < minWeight B :=
    minWeight_pos_of_acyclic_mem_boundedInfiniteExample hB_mem hB_acyc
  obtain ⟨σ, a, b, c, ha0, hb0, hc0, hsub⟩ :=
    exists_submatrix_eq_acyclicQuiverMatrix_of_isAcyclic hB_skew hB_acyc
  have hmin_abc : min a (min b c) = minWeight B := by
    have := (sortedWeights_submatrix_equiv hB_skew σ).2.2
    rw [hsub] at this
    simpa [minWeight_def, acyclicQuiverMatrix_def, abs_of_nonneg ha0, abs_of_nonneg hb0,
      abs_of_nonneg hc0] using this
  have hpos_abc : 0 < min a (min b c) := hmin_abc.symm ▸ hB_min_pos
  rw [lt_min_iff, lt_min_iff] at hpos_abc
  obtain ⟨τ, p', q₁, r₁, M, hM_mem, hp'_gt, hq₁, hr₁, hM_sub⟩ :=
    exists_cyclic_strict_increase_of_acyclicQuiverMatrix hpos_abc.1 hpos_abc.2.1 hpos_abc.2.2
  have hmx_eq : maxWeight (acyclicQuiverMatrix a b c) = maxWeight B := by
    rw [← hsub]; exact (sortedWeights_submatrix_equiv hB_skew σ).1
  rw [hmx_eq] at hp'_gt
  have hp'_pos : 0 < p' := (maxWeight_nonneg B).trans_lt hp'_gt
  have hM_in_B : M.submatrix σ.symm σ.symm ∈ B.orderedMutationClass := by
    rw [← hsub] at hM_mem
    exact (mem_orderedMutationClass_submatrix_equiv_iff σ).mp hM_mem
  have hM_in_ex : M.submatrix σ.symm σ.symm ∈ boundedInfiniteExample.orderedMutationClass := by
    rwa [orderedMutationClass_eq_of_mem hB_mem] at hM_in_B
  have hlt2_all := quiverNorm_lt_two_of_isMutationAcyclic_of_markovConstant_lt_four
    skewSymm_boundedInfiniteExample hacyc0.isMutationAcyclic
    (by rw [markovConstant_boundedInfiniteExample]; norm_num)
  have hM_lt2 : M.quiverNorm < 2 := by
    simpa only [quiverNorm_submatrix_equiv] using hlt2_all _ hM_in_ex
  have hp'_lt2 : p' < 2 := by
    have hle : p' ≤ (cyclicQuiverMatrix p' q₁ r₁).quiverNorm := by
      have := (cyclicQuiverMatrix p' q₁ r₁).abs_apply_le_quiverNorm 0 1
      simpa [abs_of_pos hp'_pos] using this
    have hnorm_eq : (cyclicQuiverMatrix p' q₁ r₁).quiverNorm = M.quiverNorm := by
      have := congrArg quiverNorm hM_sub
      simpa using this.symm
    exact hle.trans_lt (hnorm_eq ▸ hM_lt2)
  obtain ⟨A', hA'_mem, hA'_acyc, hA'_abs⟩ :=
    exists_acyclic_of_isCyclic_keep_edge_of_quiverNorm_lt_two hp'_pos hp'_lt2 hq₁ hr₁
  have hA'_skew : A'ᵀ = -A' :=
    skewSymm_of_mem_orderedMutationClass (skewSymm_cyclicQuiverMatrix p' q₁ r₁) hA'_mem
  set B' := ((-A').submatrix τ.symm τ.symm).submatrix σ.symm σ.symm
  have hnegA'_mem : B' ∈ B.orderedMutationClass := by
    have h1 : -A' ∈ (-cyclicQuiverMatrix p' q₁ r₁).orderedMutationClass :=
      neg_mem_orderedMutationClass_neg_iff.mpr hA'_mem
    rw [← hM_sub] at h1
    have h2 : (-A').submatrix τ.symm τ.symm ∈ M.orderedMutationClass :=
      (mem_orderedMutationClass_submatrix_equiv_iff τ).mp h1
    rw [orderedMutationClass_eq_of_mem hM_mem, ← hsub] at h2
    exact (mem_orderedMutationClass_submatrix_equiv_iff σ).mp h2
  have hB'_mem : B' ∈ boundedInfiniteExample.orderedMutationClass := by
    rwa [orderedMutationClass_eq_of_mem hB_mem] at hnegA'_mem
  have hB'_acyc : B'.IsAcyclicWeightedQuiver :=
    (isAcyclicWeightedQuiver_submatrix_equiv_iff σ.symm _).mpr
      ((isAcyclicWeightedQuiver_submatrix_equiv_iff τ.symm (-A')).mpr
        ((isAcyclicWeightedQuiver_neg_iff hA'_skew).mpr hA'_acyc))
  have hB'_skew : B'ᵀ = -B' :=
    skewSymm_of_mem_orderedMutationClass skewSymm_boundedInfiniteExample hB'_mem
  have hB'_S : B' ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨hB'_mem, hB'_acyc⟩
  have hB'_le : maxWeight B' ≤ maxWeight B := hB_max B' hB'_S
  have hp'_le_B' : p' ≤ maxWeight B' := by
    rw [maxWeight_eq_quiverNorm hB'_skew]
    have hnorm : B'.quiverNorm = A'.quiverNorm := by
      dsimp only [B']
      rw [quiverNorm_submatrix_equiv, quiverNorm_submatrix_equiv, quiverNorm_neg]
    rw [hnorm, ← hA'_abs]
    exact A'.abs_apply_le_quiverNorm 0 1
  linarith

/-- There exists a skew-symmetric connected rank-3 real quiver whose mutation class is bounded yet
infinite. -/
theorem exists_connected_isMutationBounded_not_isMutationFinite :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
      Bᵀ = -B ∧ B.IsConnectedWeightedQuiver ∧ B.IsMutationBounded ∧ ¬ B.IsMutationFinite :=
  ⟨boundedInfiniteExample, skewSymm_boundedInfiniteExample,
    isConnectedWeightedQuiver_boundedInfiniteExample,
    isMutationBounded_boundedInfiniteExample,
    not_isMutationFinite_boundedInfiniteExample⟩

/-! ### 4. Boundedness of the Four Example Quivers in Figures 1 and 2 -/

/-- Skew-symmetric rank-3 real quiver with coordinates `(-0.02, -0.01, 0.03)`. -/
def fig1LeftQuiver : Matrix (Fin 3) (Fin 3) ℝ :=
  signedQuiverMatrix (-0.02) (-0.01) 0.03

/-- Skew-symmetric rank-3 real quiver with coordinates `(-0.9, -0.22, 0.7106)`. -/
def fig1CenterQuiver : Matrix (Fin 3) (Fin 3) ℝ :=
  signedQuiverMatrix (-0.9) (-0.22) 0.7106

/-- Skew-symmetric rank-3 real quiver with coordinates `(-0.84, -0.26, 0.11)`. -/
def fig1RightQuiver : Matrix (Fin 3) (Fin 3) ℝ :=
  signedQuiverMatrix (-0.84) (-0.26) 0.11

/-- Skew-symmetric rank-3 real quiver with coordinates `(-0.6, -0.43, 0.567)`. -/
def fig2Quiver : Matrix (Fin 3) (Fin 3) ℝ :=
  signedQuiverMatrix (-0.6) (-0.43) 0.567

theorem fig1LeftQuiver_def :
    fig1LeftQuiver = signedQuiverMatrix (-0.02) (-0.01) 0.03 := by rfl

theorem fig1CenterQuiver_def :
    fig1CenterQuiver = signedQuiverMatrix (-0.9) (-0.22) 0.7106 := by rfl

theorem fig1RightQuiver_def :
    fig1RightQuiver = signedQuiverMatrix (-0.84) (-0.26) 0.11 := by rfl

theorem fig2Quiver_def :
    fig2Quiver = signedQuiverMatrix (-0.6) (-0.43) 0.567 := by rfl

private lemma isMutationBounded_signed_neg_neg_of_mut_one {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p * q ≤ r) (hC : acyclicMarkov p q (r - p * q) < 4) :
    (signedQuiverMatrix (-p) (-q) r).IsMutationBounded := by
  let B := signedQuiverMatrix (-p) (-q) r
  have hmut : B.orderedMatrixMutation 1 = acyclicQuiverMatrix p q (r - p * q) := by
    have hneg : B = -cyclicQuiverMatrix p q r := by simp [B, cyclicQuiverMatrix_def]
    rw [hneg, orderedMatrixMutation_neg, orderedMatrixMutation_cyclicQuiverMatrix_one hp hq,
      neg_signedQuiverMatrix, acyclicQuiverMatrix_def]
    congr 1 <;> ring
  have hacyc : (acyclicQuiverMatrix p q (r - p * q)).IsAcyclicWeightedQuiver :=
    isAcyclicWeightedQuiver_acyclicQuiverMatrix hp (by linarith) q
  have hmc : markovConstant (acyclicQuiverMatrix p q (r - p * q)) < 4 := by
    have hrpq : 0 ≤ r - p * q := by linarith
    rw [markovConstant_of_isAcyclic hacyc, acyclicQuiverMatrix_zero_one,
      acyclicQuiverMatrix_one_two, acyclicQuiverMatrix_two_zero, abs_neg, abs_of_nonneg hp,
      abs_of_nonneg hq, abs_of_nonneg hrpq]
    exact hC
  rw [← isMutationBounded_orderedMatrixMutation_iff B 1, hmut]
  exact isMutationBounded_of_isMutationAcyclic_of_markovConstant_lt_four
    (skewSymm_acyclicQuiverMatrix p q (r - p * q)) hacyc.isMutationAcyclic hmc

private lemma isMutationBounded_signed_neg_neg_of_mut_two {p q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hqr : q * r ≤ p) (hC : acyclicMarkov (p - q * r) q r < 4) :
    (signedQuiverMatrix (-p) (-q) r).IsMutationBounded := by
  let B := signedQuiverMatrix (-p) (-q) r
  let A := signedQuiverMatrix (-(p - q * r)) q (-r)
  have hmut : B.orderedMatrixMutation 2 = A := by
    have hneg : B = -cyclicQuiverMatrix p q r := by simp [B, cyclicQuiverMatrix_def]
    rw [hneg, orderedMatrixMutation_neg, orderedMatrixMutation_cyclicQuiverMatrix_two hq hr,
      neg_signedQuiverMatrix]
    dsimp [A]; congr 1; ring
  have hAskew : Aᵀ = -A := skewSymm_signedQuiverMatrix _ _ _
  have hacyc : A.IsAcyclicWeightedQuiver := by
    rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hAskew]
    simp only [A, signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
      signedQuiverMatrix_two_zero]
    rintro (⟨h1, _, _⟩ | ⟨_, h2, _⟩) <;> linarith
  have hmc : markovConstant A < 4 := by
    have hpqr : 0 ≤ p - q * r := by linarith
    rw [markovConstant_of_isAcyclic hacyc]
    dsimp only [A]
    rw [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two, signedQuiverMatrix_two_zero,
      abs_neg, neg_neg, abs_of_nonneg hpqr, abs_of_nonneg hq, abs_of_nonneg hr]
    exact hC
  rw [← isMutationBounded_orderedMatrixMutation_iff B 2, hmut]
  exact isMutationBounded_of_isMutationAcyclic_of_markovConstant_lt_four hAskew
    hacyc.isMutationAcyclic hmc

/-- `fig1LeftQuiver` (`(-0.02, -0.01, 0.03)`) has a bounded mutation class. -/
theorem isMutationBounded_fig1LeftQuiver : fig1LeftQuiver.IsMutationBounded :=
  isMutationBounded_signed_neg_neg_of_mut_one (by norm_num) (by norm_num) (by norm_num)
    (by rw [acyclicMarkov_def]; norm_num)

/-- `fig1CenterQuiver` (`(-0.9, -0.22, 0.7106)`) has a bounded mutation class. -/
theorem isMutationBounded_fig1CenterQuiver : fig1CenterQuiver.IsMutationBounded :=
  isMutationBounded_signed_neg_neg_of_mut_one (by norm_num) (by norm_num) (by norm_num)
    (by rw [acyclicMarkov_def]; norm_num)

/-- `fig1RightQuiver` (`(-0.84, -0.26, 0.11)`) has a bounded mutation class. -/
theorem isMutationBounded_fig1RightQuiver : fig1RightQuiver.IsMutationBounded :=
  isMutationBounded_signed_neg_neg_of_mut_two (by norm_num) (by norm_num) (by norm_num)
    (by rw [acyclicMarkov_def]; norm_num)

/-- `fig2Quiver` (`(-0.6, -0.43, 0.567)`) has a bounded mutation class. -/
theorem isMutationBounded_fig2Quiver : fig2Quiver.IsMutationBounded :=
  isMutationBounded_signed_neg_neg_of_mut_one (by norm_num) (by norm_num) (by norm_num)
    (by rw [acyclicMarkov_def]; norm_num)

end

end Papers.arxiv_2505_16955
