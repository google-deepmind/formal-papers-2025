module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Spectral Properties of the
Gramian of Finite Ultrametric Spaces", arXiv:2504.14840 (v1), https://arxiv.org/abs/2504.14840v1.
Original paper copyright (c) 2025 Gavin Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2504_14840.Gramian

/-!
# Minimum Eigenvalue of the $p$-Gramian of a Finite Ultrametric Space

Formalizes Section 4 and Theorem 5.1 of Gavin Robertson, *Spectral Properties Of The Gramian Of
Finite Ultrametric Spaces* (`arXiv:2504.14840v1`), covering the distance-level coefficients
$c_1, \dots, c_\ell$ of $\gamma(p)$, their expansion and uniqueness, the ultrametric ball-partition
sum-of-squares identity and tail nonnegativity / total sum-of-squares properties, the sharp lower
bound $\gamma(p) \ge \alpha_1^p$ on the Gramian allowable set with its equality characterization,
the formula $\lambda_{\min}(G_p(X)) = \alpha_1^p / 2$ for nondegenerate labellings together with
a three-point degenerate sharpness counterexample, and the characterization of flat weight vectors
satisfying $c_2 = \dots = c_\ell = 0$.

## Main declarations

- **Distance-level coefficients and expansion**: `gammaCoeff`, `gammaCoeff_def`,
  `gammaCoeff_eq_neg_sum_sub`, `gamma_eq_sum_gammaCoeff`,
  `eq_gammaCoeff_of_forall_pos_gamma_eq`.
- **Ultrametric ball partition and coefficient properties**: `ballPartition`,
  `ballPartition_def`, `mem_ballPartition`, `pairwiseDisjoint_ballPartition`,
  `sum_gammaCoeff_tail_eq_sum_ballPartition_sq`, `sum_gammaCoeff_tail_nonneg`,
  `IsAllowableSet.sum_gammaCoeff_tail_nonneg`, `sum_gammaCoeff_eq_sum_sq`,
  `IsAllowableSet.sum_gammaCoeff_eq_sum_sq`.
- **Minimum of $\gamma(p)$ on the Gramian allowable set**: `minPosDist_rpow_le_gamma`,
  `gamma_eq_minPosDist_rpow_iff`, `minPosDist_rpow_le_gamma_and_eq_iff`.
- **Minimum eigenvalue of the $p$-Gramian and sharpness**: `minEigenvalue_gramian_eq`,
  `minEigenvalue_gramian_eq_of_nonneg`, `exists_isDegenerate_minEigenvalue_ne`.
- **Flat-simplex characterization**:
  `forall_gammaCoeff_pos_eq_zero_iff_of_mem_weightVectors`,
  `forall_gammaCoeff_pos_eq_zero_iff`.

## Source correspondence

- `main.tex` (`arXiv:2504.14840v1`):
  - Section 4:
    - Lines 181–185: `gammaCoeff`, `gamma_eq_sum_gammaCoeff`,
      `eq_gammaCoeff_of_forall_pos_gamma_eq`.
    - Theorem 4.1 (lines 188–194):
      `sum_gammaCoeff_tail_eq_sum_ballPartition_sq`, `sum_gammaCoeff_tail_nonneg`,
      `IsAllowableSet.sum_gammaCoeff_tail_nonneg`, `sum_gammaCoeff_eq_sum_sq`,
      `IsAllowableSet.sum_gammaCoeff_eq_sum_sq`.
    - Theorem 4.3 (lines 202–224): `minPosDist_rpow_le_gamma`,
      `gamma_eq_minPosDist_rpow_iff`, `minPosDist_rpow_le_gamma_and_eq_iff`.
    - Corollary 4.6 (lines 236–247) and nondegeneracy sharpness (Definition 4.4):
      `minEigenvalue_gramian_eq`, `minEigenvalue_gramian_eq_of_nonneg`,
      `exists_isDegenerate_minEigenvalue_ne`.
  - Section 5:
    - Theorem 5.1 (lines 257–263):
      `forall_gammaCoeff_pos_eq_zero_iff_of_mem_weightVectors`,
      `forall_gammaCoeff_pos_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open Metric
open scoped Matrix

namespace Papers.arxiv_2504_14840

/-! ### 1. Distance-Level Coefficients and Exponential Expansion of `gamma` -/

section GammaCoeff

variable {X : Type*} [Fintype X] [MetricSpace X] {n : ℕ}

/-- Distance-level coefficient `c_m` of `gamma x w p` corresponding to the `m`-th strictly
positive distance `posDistSeq X m`. -/
noncomputable def gammaCoeff (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (m : Fin (numPosDists X)) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if dist (x i) (x j) = posDistSeq X m then
      2 * w.1 i * w.2 j - (w.1 i * w.1 j + w.2 i * w.2 j)
    else 0

/-- Explicit unfolding of `gammaCoeff`. -/
theorem gammaCoeff_def (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (m : Fin (numPosDists X)) :
    gammaCoeff x w m =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if dist (x i) (x j) = posDistSeq X m then
          2 * w.1 i * w.2 j - (w.1 i * w.1 j + w.2 i * w.2 j)
        else 0 := by
  rfl

/-- Algebraic rewrite of `gammaCoeff x w m` as a negated distance-level quadratic form in
`w.1 - w.2`. -/
theorem gammaCoeff_eq_neg_sum_sub (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (m : Fin (numPosDists X)) :
    gammaCoeff x w m =
      -∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if dist (x i) (x j) = posDistSeq X m then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0 := by
  have hsymm :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if dist (x i) (x j) = posDistSeq X m then w.2 i * w.1 j else 0) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if dist (x i) (x j) = posDistSeq X m then w.1 i * w.2 j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dist_comm (x j) (x i)]
    split_ifs <;> ring
  have hsum_add :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if dist (x i) (x j) = posDistSeq X m then
          2 * w.1 i * w.2 j - (w.1 i * w.1 j + w.2 i * w.2 j) +
            (w.1 i - w.2 i) * (w.1 j - w.2 j)
        else 0) = 0 := by
    have hsplit :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if dist (x i) (x j) = posDistSeq X m then
            2 * w.1 i * w.2 j - (w.1 i * w.1 j + w.2 i * w.2 j) +
              (w.1 i - w.2 i) * (w.1 j - w.2 j)
          else 0) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if dist (x i) (x j) = posDistSeq X m then w.1 i * w.2 j else 0) -
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if dist (x i) (x j) = posDistSeq X m then w.2 i * w.1 j else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, hsymm, sub_self]
  have hadd :
      gammaCoeff x w m +
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if dist (x i) (x j) = posDistSeq X m then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0) =
      0 := by
    rw [gammaCoeff_def, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsum_add
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  exact eq_neg_of_add_eq_zero_left hadd

/-- Exponential expansion of `gamma` in terms of `gammaCoeff` and the positive
distance spectrum `posDistSeq X`, valid for all `p : ℝ`. -/
theorem gamma_eq_sum_gammaCoeff (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (p : ℝ) :
    gamma x w p = ∑ m : Fin (numPosDists X), gammaCoeff x w m * posDistSeq X m ^ p := by
  rw [gamma_eq_neg_sum_sub]
  simp_rw [gammaCoeff_eq_neg_sum_sub, neg_mul, Finset.sum_neg_distrib]
  congr 1
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [distPow_self, dist_self, zero_mul]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : (0 : ℝ) ≠ posDistSeq X m := (posDistSeq_pos X m).ne
    simp [hne]
  · have hxne : x i ≠ x j := x.injective.ne hij
    obtain ⟨m₀, hm₀, hm₀_uniq⟩ := existsUnique_posDistSeq_eq_of_ne hxne
    have hdp : distPow p (x i) (x j) = posDistSeq X m₀ ^ p := by
      have hm₀_ne : posDistSeq X m₀ ≠ 0 := (posDistSeq_pos X m₀).ne'
      rw [distPow_def, hm₀]
      simp only [hm₀_ne, ↓reduceIte]
    rw [hdp]
    have hterm (m : Fin (numPosDists X)) :
        (if dist (x i) (x j) = posDistSeq X m then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0) *
            posDistSeq X m ^ p =
          if m = m₀ then posDistSeq X m₀ ^ p * (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0 := by
      by_cases hmm : m = m₀
      · subst hmm
        simp [hm₀]
        ring
      · have hne : dist (x i) (x j) ≠ posDistSeq X m := fun h ↦ hmm (hm₀_uniq m h)
        simp [hmm, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Uniqueness of the distance-level coefficients `gammaCoeff x w`: any coefficient family
reproducing `gamma x w p` for all `p > 0` equals `gammaCoeff x w`. -/
theorem eq_gammaCoeff_of_forall_pos_gamma_eq {x : Fin (n + 1) ≃ X}
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {c : Fin (numPosDists X) → ℝ}
    (hc : ∀ p : ℝ, 0 < p → gamma x w p = ∑ m : Fin (numPosDists X), c m * posDistSeq X m ^ p) :
    c = gammaCoeff x w := by
  by_contra hne
  let d : Fin (numPosDists X) → ℝ := fun m ↦ c m - gammaCoeff x w m
  have hsum_zero : ∀ p : ℝ, 0 < p → ∑ m : Fin (numPosDists X), d m * posDistSeq X m ^ p = 0 := by
    intro p hp
    have h1 := hc p hp
    have h2 := gamma_eq_sum_gammaCoeff x w p
    have hsub :
        (∑ m : Fin (numPosDists X), c m * posDistSeq X m ^ p) -
          ∑ m : Fin (numPosDists X), gammaCoeff x w m * posDistSeq X m ^ p = 0 := by
      linarith
    rw [← Finset.sum_sub_distrib] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [d]
    ring
  let S : Finset (Fin (numPosDists X)) := Finset.univ.filter fun m ↦ d m ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    apply hne
    ext m
    have hm : m ∉ S := by simp [hS]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not, d, sub_eq_zero] at hm
    exact hm
  let m₀ : Fin (numPosDists X) := S.max' hS_ne
  have hm₀_mem : m₀ ∈ S := Finset.max'_mem S hS_ne
  have hm₀_ne : d m₀ ≠ 0 := (Finset.mem_filter.mp hm₀_mem).2
  have hpos_m₀ : 0 < posDistSeq X m₀ := posDistSeq_pos X m₀
  have htail_eq :
      ∀ k : ℕ, 1 ≤ k →
        d m₀ = -∑ m ∈ S.erase m₀, d m * (posDistSeq X m / posDistSeq X m₀) ^ k := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h0 := hsum_zero (k : ℝ) hk_pos
    have hsubS :
        ∑ m : Fin (numPosDists X), d m * posDistSeq X m ^ (k : ℝ) =
          ∑ m ∈ S, d m * posDistSeq X m ^ k := by
      simp_rw [Real.rpow_natCast]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
      simp [hm]
    rw [hsubS, ← Finset.add_sum_erase S _ hm₀_mem] at h0
    have hpow_pos : 0 < posDistSeq X m₀ ^ k := pow_pos hpos_m₀ k
    have hdiv :
        d m₀ + ∑ m ∈ S.erase m₀, d m * (posDistSeq X m / posDistSeq X m₀) ^ k = 0 := by
      have hmul :
          (d m₀ + ∑ m ∈ S.erase m₀, d m * (posDistSeq X m / posDistSeq X m₀) ^ k) *
              posDistSeq X m₀ ^ k =
            d m₀ * posDistSeq X m₀ ^ k + ∑ m ∈ S.erase m₀, d m * posDistSeq X m ^ k := by
        rw [add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_assoc, div_pow, div_mul_cancel₀ _ hpow_pos.ne']
      exact (mul_eq_zero.mp (hmul.trans h0)).resolve_right hpow_pos.ne'
    linarith
  have htend :
      Filter.Tendsto
        (fun k : ℕ ↦ -∑ m ∈ S.erase m₀, d m * (posDistSeq X m / posDistSeq X m₀) ^ k)
        Filter.atTop (nhds 0) := by
    have hzero : (-∑ _m ∈ S.erase m₀, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun m hm ↦ ?_)
    have hmS : m ∈ S := Finset.mem_of_mem_erase hm
    have hm_ne : m ≠ m₀ := Finset.ne_of_mem_erase hm
    have hm_lt : m < m₀ := lt_of_le_of_ne (Finset.le_max' S m hmS) hm_ne
    have hr_nn : 0 ≤ posDistSeq X m / posDistSeq X m₀ :=
      div_nonneg (posDistSeq_pos X m).le hpos_m₀.le
    have hr_lt : posDistSeq X m / posDistSeq X m₀ < 1 :=
      (div_lt_one hpos_m₀).mpr (posDistSeq_strictMono X hm_lt)
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt)
  have htend_const : Filter.Tendsto (fun _ : ℕ ↦ d m₀) Filter.atTop (nhds 0) := by
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (htail_eq k hk).symm
  exact hm₀_ne (tendsto_const_nhds_iff.mp htend_const)

end GammaCoeff

/-! ### 2. Ultrametric Ball Partition Identity and Coefficient Properties -/

section BallPartition

section TailGeneral

variable {X : Type*} [Fintype X] [MetricSpace X] {n : ℕ}

private lemma sum_gammaCoeff_tail_eq_sum_ite_dist_ge (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (k : Fin (numPosDists X)) :
    ∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m =
      -∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if posDistSeq X k ≤ dist (x i) (x j) then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0 := by
  simp_rw [gammaCoeff_eq_neg_sum_sub, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : posDistSeq X k ≤ dist (x i) (x j)
  · have hpos : 0 < dist (x i) (x j) := (posDistSeq_pos X k).trans_le hle
    have hxne : x i ≠ x j := dist_pos.mp hpos
    obtain ⟨m₀, hm₀, hm₀_uniq⟩ := existsUnique_posDistSeq_eq_of_ne hxne
    have hkm₀ : k ≤ m₀ := (posDistSeq X).le_iff_le.mp (hm₀ ▸ hle)
    have hterm (m : Fin (numPosDists X)) :
        (if dist (x i) (x j) = posDistSeq X m then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0) =
          if m = m₀ then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0 := by
      by_cases hmm : m = m₀
      · subst hmm
        simp [hm₀]
      · have hne : dist (x i) (x j) ≠ posDistSeq X m := fun h ↦ hmm (hm₀_uniq m h)
        simp [hmm, hne]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp [hle, hkm₀]
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hkm : k ≤ m := (Finset.mem_filter.mp hm).2
    have hdist_lt : dist (x i) (x j) < posDistSeq X m :=
      (lt_of_not_ge hle).trans_le ((posDistSeq X).monotone hkm)
    simp [hdist_lt.ne]

private lemma sum_gammaCoeff_tail_eq_sum_ite_dist_lt (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ weightVectors n)
    (k : Fin (numPosDists X)) :
    ∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if dist (x i) (x j) < posDistSeq X k then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0 := by
  rw [sum_gammaCoeff_tail_eq_sum_ite_dist_ge]
  have hzero : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (w.1 i - w.2 i) * (w.1 j - w.2 j) = 0 := by
    rw [← Finset.sum_mul_sum, sum_sub_eq_zero_of_mem_weightVectors hw, zero_mul]
  have hsplit :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (w.1 i - w.2 i) * (w.1 j - w.2 j)) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if posDistSeq X k ≤ dist (x i) (x j) then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0) +
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if dist (x i) (x j) < posDistSeq X k then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_or_ge (dist (x i) (x j)) (posDistSeq X k) with hlt | hle
    · simp [hlt, hlt.not_ge]
    · simp [hle, hle.not_gt]
  linarith

/-- Total sum identity for `gammaCoeff`: for any weight vector `w ∈ weightVectors n`, the sum of
all `gammaCoeff x w m` equals the total Euclidean squared norm
`(∑ i, w.1 i ^ 2) + (∑ i, w.2 i ^ 2)`. -/
theorem sum_gammaCoeff_eq_sum_sq (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ weightVectors n) :
    ∑ m : Fin (numPosDists X), gammaCoeff x w m =
      (∑ i : Fin (n + 1), w.1 i ^ 2) + (∑ i : Fin (n + 1), w.2 i ^ 2) := by
  rcases Nat.eq_zero_or_pos (numPosDists X) with h0 | hpos
  · have hsub : ∀ i j : Fin (n + 1), i = j := by
      intro i j
      by_contra hij
      have hxne : x i ≠ x j := x.injective.ne hij
      obtain ⟨m, _⟩ := existsUnique_posDistSeq_eq_of_ne hxne
      exact absurd m.isLt (by omega)
    have h0_eq : ∀ i : Fin (n + 1), i = 0 := fun i ↦ hsub i 0
    have hn0 : n = 0 := by
      by_contra hn
      have h10 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff]
      exact h10 (h0_eq _)
    subst hn0
    have hsum : w.1 0 = w.2 0 := by simpa using (mem_weightVectors.mp hw).2.2.1
    obtain ⟨hw1, hw2⟩ := eq_zero_of_mem_weightVectors_of_eq hw hsum
    have hsum_zero : ∑ m : Fin (numPosDists X), gammaCoeff x w m = 0 :=
      Finset.sum_eq_zero fun m _ ↦ absurd m.isLt (by omega)
    rw [hsum_zero]
    simp [hw1, hw2]
  · let k₀ : Fin (numPosDists X) := ⟨0, hpos⟩
    have hfilt : Finset.univ.filter (k₀ ≤ ·) = Finset.univ := by
      ext m
      simp [k₀, Fin.le_def]
    rw [← hfilt, sum_gammaCoeff_tail_eq_sum_ite_dist_lt x hw k₀]
    have hdiag (i j : Fin (n + 1)) :
        dist (x i) (x j) < posDistSeq X k₀ ↔ i = j := by
      refine ⟨fun hlt ↦ ?_, fun hij ↦ ?_⟩
      · by_contra hij
        obtain ⟨m, hm, _⟩ := existsUnique_posDistSeq_eq_of_ne (x.injective.ne hij)
        have hkm : posDistSeq X k₀ ≤ posDistSeq X m :=
          (posDistSeq X).monotone (Nat.zero_le m.val)
        linarith
      · subst hij
        simpa [dist_self] using posDistSeq_pos X k₀
    have hsq :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if dist (x i) (x j) < posDistSeq X k₀ then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0) =
        ∑ i : Fin (n + 1), (w.1 i - w.2 i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner (j : Fin (n + 1)) :
          (if dist (x i) (x j) < posDistSeq X k₀ then (w.1 i - w.2 i) * (w.1 j - w.2 j) else 0) =
            if j = i then (w.1 i - w.2 i) ^ 2 else 0 := by
        by_cases hji : j = i
        · subst hji
          simp only [(hdiag j j).mpr rfl, ↓reduceIte, sq]
        · have hnot : ¬ dist (x i) (x j) < posDistSeq X k₀ := by
            rw [hdiag]
            exact Ne.symm hji
          simp only [hnot, hji, ↓reduceIte]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsq]
    simp_rw [sub_sq_of_mem_weightVectors hw, Finset.sum_add_distrib]

/-- Total sum identity for `gammaCoeff` specialized to any allowable set `S`. -/
theorem IsAllowableSet.sum_gammaCoeff_eq_sum_sq
    {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))} (hS : IsAllowableSet n S)
    (x : Fin (n + 1) ≃ X) {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ S) :
    ∑ m : Fin (numPosDists X), gammaCoeff x w m =
      (∑ i : Fin (n + 1), w.1 i ^ 2) + (∑ i : Fin (n + 1), w.2 i ^ 2) :=
  Papers.arxiv_2504_14840.sum_gammaCoeff_eq_sum_sq x (hS.subset_weightVectors hw)

end TailGeneral

section BallPartitionDefs

variable (X : Type*) [Fintype X] [MetricSpace X]

/-- The finite collection of open balls `{Metric.ball z r | z : X}` of radius `r` in `X`. -/
noncomputable def ballPartition (r : ℝ) : Finset (Set X) := by
  classical
  exact Finset.univ.image fun z : X ↦ Metric.ball z r

/-- Explicit unfolding of `ballPartition`. -/
theorem ballPartition_def (r : ℝ) :
    ballPartition X r =
      by
        classical
        exact Finset.univ.image fun z : X ↦ Metric.ball z r := by
  rfl

variable {X} in
/-- Membership characterization of `ballPartition`. -/
@[simp, grind =]
theorem mem_ballPartition {r : ℝ} {C : Set X} :
    C ∈ ballPartition X r ↔ ∃ z : X, Metric.ball z r = C := by
  classical
  simp [ballPartition]

/-- Distinct balls in `ballPartition X r` are pairwise disjoint in an ultrametric space. -/
theorem pairwiseDisjoint_ballPartition [IsUltrametricDist X] (r : ℝ) :
    (ballPartition X r : Set (Set X)).PairwiseDisjoint id := by
  intro C₁ h₁ C₂ h₂ hne
  obtain ⟨z₁, rfl⟩ := mem_ballPartition.mp (Finset.mem_coe.mp h₁)
  obtain ⟨z₂, rfl⟩ := mem_ballPartition.mp (Finset.mem_coe.mp h₂)
  exact (IsUltrametricDist.ball_eq_or_disjoint z₁ z₂ r).resolve_left hne

end BallPartitionDefs

section TailUltra

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] {n : ℕ}

private lemma sum_ballPartition_sq_eq_sum_ite_dist_lt (x : Fin (n + 1) ≃ X)
    {r : ℝ} (hr : 0 < r) (ξ : Fin (n + 1) → ℝ) :
    ∑ C ∈ ballPartition X r, (∑ i ∈ indexSet x C, ξ i) ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if dist (x i) (x j) < r then ξ i * ξ j else 0 := by
  classical
  have hsq (C : Set X) :
      (∑ i ∈ indexSet x C, ξ i) ^ 2 =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i ∈ indexSet x C ∧ j ∈ indexSet x C then ξ i * ξ j else 0 := by
    rw [sq, Finset.sum_mul_sum]
    nth_rw 1 [← Finset.univ_inter (indexSet x C)]
    rw [← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ indexSet x C
    · simp only [hi, true_and, ↓reduceIte]
      nth_rw 1 [← Finset.univ_inter (indexSet x C)]
      rw [← Finset.sum_ite_mem]
    · simp [hi]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : dist (x i) (x j) < r
  · simp only [hlt, ↓reduceIte]
    let C₀ : Set X := Metric.ball (x j) r
    have hC₀_mem : C₀ ∈ ballPartition X r := mem_ballPartition.mpr ⟨x j, rfl⟩
    have hi₀ : i ∈ indexSet x C₀ := mem_indexSet.mpr (Metric.mem_ball.mpr hlt)
    have hj₀ : j ∈ indexSet x C₀ := mem_indexSet.mpr (Metric.mem_ball_self hr)
    have huniq (C : Set X) (hC : C ∈ ballPartition X r) :
        (if i ∈ indexSet x C ∧ j ∈ indexSet x C then ξ i * ξ j else 0) =
          if C = C₀ then ξ i * ξ j else 0 := by
      by_cases hCC₀ : C = C₀
      · subst hCC₀
        simp [hi₀, hj₀]
      · have hdisj : Disjoint C C₀ := pairwiseDisjoint_ballPartition X r hC hC₀_mem hCC₀
        have hnot : ¬ (i ∈ indexSet x C ∧ j ∈ indexSet x C) := fun ⟨_, hjC⟩ ↦
          Set.disjoint_left.mp hdisj (mem_indexSet.mp hjC) (mem_indexSet.mp hj₀)
        simp only [hnot, hCC₀, ↓reduceIte]
    simp only [Finset.sum_congr rfl huniq, Finset.sum_ite_eq', hC₀_mem, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    obtain ⟨z, rfl⟩ := mem_ballPartition.mp hC
    have hnot : ¬ (i ∈ indexSet x (Metric.ball z r) ∧ j ∈ indexSet x (Metric.ball z r)) := by
      rintro ⟨hiC, hjC⟩
      have hiz : dist (x i) z < r := Metric.mem_ball.mp (mem_indexSet.mp hiC)
      have hjz : dist z (x j) < r := by
        rw [dist_comm]
        exact Metric.mem_ball.mp (mem_indexSet.mp hjC)
      exact hlt ((IsUltrametricDist.dist_triangle_max (x i) z (x j)).trans_lt (max_lt hiz hjz))
    simp only [hnot, ↓reduceIte]

/-- Ultrametric ball-partition sum-of-squares identity: for any weight vector `w ∈ weightVectors n`
and index `k`, the tail sum of `gammaCoeff x w m` for `k ≤ m` equals the sum of squares of the
ball-level differences `∑ i ∈ indexSet x C, (w.1 i - w.2 i)` over
`ballPartition X (posDistSeq X k)`. -/
theorem sum_gammaCoeff_tail_eq_sum_ballPartition_sq (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ weightVectors n)
    (k : Fin (numPosDists X)) :
    ∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m =
      ∑ C ∈ ballPartition X (posDistSeq X k), (∑ i ∈ indexSet x C, (w.1 i - w.2 i)) ^ 2 := by
  rw [sum_gammaCoeff_tail_eq_sum_ite_dist_lt x hw k,
    sum_ballPartition_sq_eq_sum_ite_dist_lt x (posDistSeq_pos X k)]

/-- Tail nonnegativity of `gammaCoeff`: in an ultrametric space, for any `w ∈ weightVectors n` and
any threshold index `k`, `0 ≤ ∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m`. -/
theorem sum_gammaCoeff_tail_nonneg (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ weightVectors n)
    (k : Fin (numPosDists X)) :
    0 ≤ ∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m := by
  rw [sum_gammaCoeff_tail_eq_sum_ballPartition_sq x hw k]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Tail nonnegativity of `gammaCoeff` specialized to any allowable set `S`. -/
theorem IsAllowableSet.sum_gammaCoeff_tail_nonneg
    {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))} (hS : IsAllowableSet n S)
    (x : Fin (n + 1) ≃ X) {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ S)
    (k : Fin (numPosDists X)) :
    0 ≤ ∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m :=
  Papers.arxiv_2504_14840.sum_gammaCoeff_tail_nonneg x (hS.subset_weightVectors hw) k

end TailUltra

end BallPartition

/-! ### 3. Sharp Lower Bound on `gamma` over the Gramian Allowable Set -/

section MinimumGamma

private lemma sum_mul_eq_abel {ℓ : ℕ} (hℓ : 0 < ℓ) (c f : Fin ℓ → ℝ) :
    ∑ m : Fin ℓ, c m * f m =
      (∑ m : Fin ℓ, c m) * f ⟨0, hℓ⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin ℓ ↦ 0 < k.val),
          (∑ m ∈ Finset.univ.filter (k ≤ ·), c m) *
            (f k - f ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := by
  let prev : Fin ℓ → Fin ℓ := fun k ↦ ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
  have htel :
      ∀ (t : ℕ) (ht : t < ℓ),
        f ⟨t, ht⟩ = f ⟨0, hℓ⟩ + ∑ k : Fin ℓ, if k.val ≤ t then f k - f (prev k) else 0 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hterm (k : Fin ℓ) :
          (if k.val ≤ 0 then f k - f (prev k) else 0) = 0 := by
        split_ifs with hk
        · have hk0 : k = ⟨0, hℓ⟩ := Fin.ext (Nat.le_zero.mp hk)
          subst hk0
          simp [prev]
        · rfl
      simp_rw [hterm, Finset.sum_const_zero, add_zero]
    | succ t ih =>
      intro ht
      have ht_lt : t < ℓ := Nat.lt_of_succ_lt ht
      have h_ih := ih ht_lt
      let kt : Fin ℓ := ⟨t + 1, ht⟩
      have hdiff (k : Fin ℓ) :
          (if k.val ≤ t + 1 then f k - f (prev k) else 0) -
            (if k.val ≤ t then f k - f (prev k) else 0) =
              if k = kt then f kt - f ⟨t, ht_lt⟩ else 0 := by
        by_cases hkt : k = kt
        · subst k
          have hk_le1 : kt.val ≤ t + 1 := by simp [kt]
          have hk_not : ¬ kt.val ≤ t := by simp [kt]
          simp only [hk_le1, hk_not, ↓reduceIte, sub_zero]
          congr 2
        · have hk_ne : k.val ≠ t + 1 := fun h ↦ hkt (Fin.ext h)
          have hle_iff : k.val ≤ t + 1 ↔ k.val ≤ t := by omega
          simp [hkt, hle_iff]
      have hsum_diff :
          (∑ k : Fin ℓ, if k.val ≤ t + 1 then f k - f (prev k) else 0) -
            (∑ k : Fin ℓ, if k.val ≤ t then f k - f (prev k) else 0) =
              f ⟨t + 1, ht⟩ - f ⟨t, ht_lt⟩ := by
        rw [← Finset.sum_sub_distrib]
        simp only [hdiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      linarith
  have hfm (m : Fin ℓ) :
      f m = f ⟨0, hℓ⟩ + ∑ k : Fin ℓ, if k ≤ m then f k - f (prev k) else 0 := by
    simpa only [Fin.le_def] using htel m.val m.isLt
  calc
    ∑ m : Fin ℓ, c m * f m
      = ∑ m : Fin ℓ,
          (c m * f ⟨0, hℓ⟩ + ∑ k : Fin ℓ, if k ≤ m then c m * (f k - f (prev k)) else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hfm m, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
    _ = (∑ m : Fin ℓ, c m) * f ⟨0, hℓ⟩ +
          ∑ m : Fin ℓ, ∑ k : Fin ℓ, if k ≤ m then c m * (f k - f (prev k)) else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ m : Fin ℓ, c m) * f ⟨0, hℓ⟩ +
          ∑ k : Fin ℓ,
            (∑ m ∈ Finset.univ.filter (k ≤ ·), c m) * (f k - f (prev k)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_filter]
    _ = (∑ m : Fin ℓ, c m) * f ⟨0, hℓ⟩ +
          ∑ k ∈ Finset.univ.filter (fun k : Fin ℓ ↦ 0 < k.val),
            (∑ m ∈ Finset.univ.filter (k ≤ ·), c m) * (f k - f (prev k)) := by
          congr 1
          symm
          refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
          by_contra hkpos
          apply hne
          have hk0 : k.val = 0 := by omega
          have hkeq : k = ⟨0, hℓ⟩ := Fin.ext hk0
          have hprev0 : prev ⟨0, hℓ⟩ = ⟨0, hℓ⟩ := Fin.ext (by simp [prev])
          rw [hkeq, hprev0, sub_self, mul_zero]

private lemma forall_tail_eq_zero_iff {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    (∀ k : Fin ℓ, 0 < k.val → ∑ m ∈ Finset.univ.filter (k ≤ ·), c m = 0) ↔
      (∀ m : Fin ℓ, 0 < m.val → c m = 0) := by
  refine ⟨fun htail m hm ↦ ?_, fun hzero k hk ↦ ?_⟩
  · by_cases htop : m.val + 1 < ℓ
    · let m₁ : Fin ℓ := ⟨m.val + 1, htop⟩
      have hsplit :
          Finset.univ.filter (m ≤ ·) = insert m (Finset.univ.filter (m₁ ≤ ·)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff, m₁]
        omega
      have hnot : m ∉ Finset.univ.filter (m₁ ≤ ·) := by
        simp [Fin.le_def, m₁]
      have hsm := htail m hm
      have hsm₁ := htail m₁ (by simp [m₁])
      rw [hsplit, Finset.sum_insert hnot, hsm₁, add_zero] at hsm
      exact hsm
    · have hfilt : Finset.univ.filter (m ≤ ·) = {m} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff]
        have hj := j.isLt
        omega
      have hsm := htail m hm
      rwa [hfilt, Finset.sum_singleton] at hsm
  · refine Finset.sum_eq_zero fun m hm ↦ hzero m ?_
    have hkm : k ≤ m := (Finset.mem_filter.mp hm).2
    exact lt_of_lt_of_le hk hkm

section AbelIdentity

variable {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X] {n : ℕ}

private lemma gamma_abel_identity (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ gramianAllowableSet n) (p : ℝ) :
    gamma x w p =
      (1 + w.1 0 ^ 2 + w.2 0 ^ 2) * minPosDist X ^ p +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (numPosDists X) ↦ 0 < k.val),
          (∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m) *
            (posDistSeq X k ^ p -
              posDistSeq X ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ^ p) := by
  rcases mem_gramianAllowableSet.mp hw with ⟨hwW, hsq⟩
  rw [gamma_eq_sum_gammaCoeff, sum_mul_eq_abel (numPosDists_pos X) (gammaCoeff x w)
    (fun k ↦ posDistSeq X k ^ p)]
  rw [sum_gammaCoeff_eq_sum_sq x hwW, posDistSeq_zero]
  congr 1
  have hsum_sq :
      (∑ i : Fin (n + 1), w.1 i ^ 2) + (∑ i : Fin (n + 1), w.2 i ^ 2) =
        1 + w.1 0 ^ 2 + w.2 0 ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    linarith [hsq]
  rw [hsum_sq]

end AbelIdentity

section MinimumGammaMain

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X] {n : ℕ}

private lemma posDistSeq_rpow_sub_pos {Y : Type*} [Fintype Y] [MetricSpace Y]
    (k : Fin (numPosDists Y)) (hk : 0 < k.val) {p : ℝ} (hp : 0 < p) :
    0 < posDistSeq Y k ^ p -
      posDistSeq Y ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ^ p := by
  let k' : Fin (numPosDists Y) := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
  have hk'_lt : k' < k := by
    simp only [Fin.lt_def, k']
    omega
  exact sub_pos.mpr (Real.rpow_lt_rpow (posDistSeq_pos Y k').le (posDistSeq_strictMono Y hk'_lt) hp)

/-- Sharp lower bound on `gamma x w p` for `w ∈ gramianAllowableSet n` and `p > 0`:
`minPosDist X ^ p ≤ gamma x w p`. -/
theorem minPosDist_rpow_le_gamma (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ gramianAllowableSet n)
    {p : ℝ} (hp : 0 < p) :
    minPosDist X ^ p ≤ gamma x w p := by
  have hwW : w ∈ weightVectors n := (mem_gramianAllowableSet.mp hw).1
  rw [gamma_abel_identity x hw p]
  have h1 : minPosDist X ^ p ≤ (1 + w.1 0 ^ 2 + w.2 0 ^ 2) * minPosDist X ^ p := by
    have hcoeff : 1 ≤ 1 + w.1 0 ^ 2 + w.2 0 ^ 2 := by
      linarith [sq_nonneg (w.1 0), sq_nonneg (w.2 0)]
    have hpow : 0 ≤ minPosDist X ^ p := (Real.rpow_pos_of_pos (minPosDist_pos X) p).le
    nlinarith
  have h2 :
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (numPosDists X) ↦ 0 < k.val),
        (∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m) *
          (posDistSeq X k ^ p -
            posDistSeq X ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ^ p) :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (sum_gammaCoeff_tail_nonneg x hwW k)
      (posDistSeq_rpow_sub_pos k (Finset.mem_filter.mp hk).2 hp).le
  linarith

/-- Equality characterization in `minPosDist_rpow_le_gamma`: for `w ∈ gramianAllowableSet n` and
`p > 0`, `gamma x w p = minPosDist X ^ p` if and only if all higher distance-level coefficients
`gammaCoeff x w m` (`0 < m.val`) vanish and `w.1 0 = 0 ∧ w.2 0 = 0`. -/
theorem gamma_eq_minPosDist_rpow_iff (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ gramianAllowableSet n)
    {p : ℝ} (hp : 0 < p) :
    gamma x w p = minPosDist X ^ p ↔
      (∀ m : Fin (numPosDists X), 0 < m.val → gammaCoeff x w m = 0) ∧
        w.1 0 = 0 ∧ w.2 0 = 0 := by
  have hwW : w ∈ weightVectors n := (mem_gramianAllowableSet.mp hw).1
  have hpow_pos : 0 < minPosDist X ^ p := Real.rpow_pos_of_pos (minPosDist_pos X) p
  have hterm_nn :
      ∀ k ∈ Finset.univ.filter (fun k : Fin (numPosDists X) ↦ 0 < k.val),
        0 ≤ (∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m) *
          (posDistSeq X k ^ p -
            posDistSeq X ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ^ p) :=
    fun k hk ↦ mul_nonneg (sum_gammaCoeff_tail_nonneg x hwW k)
      (posDistSeq_rpow_sub_pos k (Finset.mem_filter.mp hk).2 hp).le
  refine ⟨fun heq ↦ ?_, fun ⟨hzero, hw10, hw20⟩ ↦ ?_⟩
  · rw [gamma_abel_identity x hw p] at heq
    have hsum_nn :
        0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (numPosDists X) ↦ 0 < k.val),
          (∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m) *
            (posDistSeq X k ^ p -
              posDistSeq X ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ^ p) :=
      Finset.sum_nonneg hterm_nn
    have h0sq_nn : 0 ≤ (w.1 0 ^ 2 + w.2 0 ^ 2) * minPosDist X ^ p :=
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hpow_pos.le
    have hlead : (w.1 0 ^ 2 + w.2 0 ^ 2) * minPosDist X ^ p = 0 := by linarith
    have hsum0 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (numPosDists X) ↦ 0 < k.val),
          (∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m) *
            (posDistSeq X k ^ p -
              posDistSeq X ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ^ p) = 0 := by
      linarith
    have hsq0 : w.1 0 ^ 2 + w.2 0 ^ 2 = 0 := (mul_eq_zero.mp hlead).resolve_right hpow_pos.ne'
    have hw10 : w.1 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w.2 0)])
    have hw20 : w.2 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w.1 0)])
    have htail0 : ∀ k : Fin (numPosDists X), 0 < k.val →
        ∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m = 0 := by
      intro k hk_pos
      have hk_mem : k ∈ Finset.univ.filter (fun k : Fin (numPosDists X) ↦ 0 < k.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k hk_mem
      exact (mul_eq_zero.mp hterm0).resolve_right (posDistSeq_rpow_sub_pos k hk_pos hp).ne'
    exact ⟨(forall_tail_eq_zero_iff (gammaCoeff x w)).mp htail0, hw10, hw20⟩
  · rw [gamma_abel_identity x hw p, hw10, hw20]
    have htail0 := (forall_tail_eq_zero_iff (gammaCoeff x w)).mpr hzero
    have hsum0 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (numPosDists X) ↦ 0 < k.val),
          (∑ m ∈ Finset.univ.filter (k ≤ ·), gammaCoeff x w m) *
            (posDistSeq X k ^ p -
              posDistSeq X ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ^ p) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [htail0 k (Finset.mem_filter.mp hk).2, zero_mul]
    rw [hsum0, add_zero]
    ring

/-- Combined lower bound and equality characterization for `gamma x w p` on
`gramianAllowableSet n`. -/
theorem minPosDist_rpow_le_gamma_and_eq_iff (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ gramianAllowableSet n)
    {p : ℝ} (hp : 0 < p) :
    minPosDist X ^ p ≤ gamma x w p ∧
      (gamma x w p = minPosDist X ^ p ↔
        (∀ m : Fin (numPosDists X), 0 < m.val → gammaCoeff x w m = 0) ∧
          w.1 0 = 0 ∧ w.2 0 = 0) :=
  ⟨minPosDist_rpow_le_gamma x hw hp, gamma_eq_minPosDist_rpow_iff x hw hp⟩

end MinimumGammaMain

end MinimumGamma

/-! ### 4. Minimum Eigenvalue of the $p$-Gramian and Sharpness of Nondegeneracy -/

section MinEigenvalue

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X] {n : ℕ}

/-- For a nondegenerate labelling `x : Fin (n + 1) ≃ X` and `p > 0`, the minimum eigenvalue of
the $p$-Gramian equals `minPosDist X ^ p / 2`. -/
theorem minEigenvalue_gramian_eq {x : Fin (n + 1) ≃ X} (hnd : IsNondegenerate x)
    {p : ℝ} (hp : 0 < p) :
    (gramian x p).minEigenvalue = minPosDist X ^ p / 2 := by
  have : NeZero n := ⟨by have := hnd.two_le; omega⟩
  have hS := isAllowableSet_gramianAllowableSet (n := n)
  apply le_antisymm
  · obtain ⟨i, j, hij, hdist⟩ := hnd.exists_dist_succ_eq_minPosDist
    let c : ℝ := 1 / Real.sqrt 2
    let w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := (Pi.single i.succ c, Pi.single j.succ c)
    have hc_nonneg : 0 ≤ c := by positivity
    have hsucc_ne : i.succ ≠ j.succ := Fin.succ_injective n |>.ne hij
    have hwW : w ∈ weightVectors n := by
      rw [mem_weightVectors]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
      · simp only [w, Pi.single_apply]
        split_ifs <;> linarith
      · simp only [w, Pi.single_apply]
        split_ifs <;> linarith
      · simp [w]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hki : k = i.succ
        · subst hki
          simp [w, Pi.single_eq_of_ne hsucc_ne]
        · simp [w, Pi.single_eq_of_ne hki]
    have hwS : w ∈ gramianAllowableSet n := by
      refine mem_gramianAllowableSet.mpr ⟨hwW, ?_⟩
      have h1 : (∑ k : Fin n, w.1 k.succ ^ 2) = c ^ 2 := by
        have hterm (k : Fin n) : w.1 k.succ ^ 2 = if k = i then c ^ 2 else 0 := by
          by_cases hk : k = i
          · subst hk
            simp [w]
          · simp [w, hk]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ k : Fin n, w.2 k.succ ^ 2) = c ^ 2 := by
        have hterm (k : Fin n) : w.2 k.succ ^ 2 = if k = j then c ^ 2 else 0 := by
          by_cases hk : k = j
          · subst hk
            simp [w]
          · simp [w, hk]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2]
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hgamma : gamma x w p = minPosDist X ^ p := by
      rw [gamma_def]
      have hcross :
          (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), w.1 k * w.2 l * distPow p (x k) (x l)) =
            c * c * minPosDist X ^ p := by
        have hterm (k l : Fin (n + 1)) :
            w.1 k * w.2 l * distPow p (x k) (x l) =
              if k = i.succ ∧ l = j.succ then c * c * minPosDist X ^ p else 0 := by
          by_cases hk : k = i.succ
          · by_cases hl : l = j.succ
            · subst hk hl
              simp [w, distPow_of_pos hp, hdist]
            · simp [w, hk, hl]
          · simp [w, hk]
        simp_rw [hterm]
        have hrow (k : Fin (n + 1)) :
            (∑ l : Fin (n + 1),
              if k = i.succ ∧ l = j.succ then c * c * minPosDist X ^ p else 0) =
                if k = i.succ then c * c * minPosDist X ^ p else 0 := by
          by_cases hk : k = i.succ <;> simp [hk]
        simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdiag :
          (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            (w.1 k * w.1 l + w.2 k * w.2 l) * distPow p (x k) (x l)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        have h1 : w.1 k * w.1 l * distPow p (x k) (x l) = 0 := by
          by_cases hk : k = i.succ
          · by_cases hl : l = i.succ
            · subst hk hl
              simp
            · simp [w, Pi.single_eq_of_ne hl]
          · simp [w, Pi.single_eq_of_ne hk]
        have h2 : w.2 k * w.2 l * distPow p (x k) (x l) = 0 := by
          by_cases hk : k = j.succ
          · by_cases hl : l = j.succ
            · subst hk hl
              simp
            · simp [w, Pi.single_eq_of_ne hl]
          · simp [w, Pi.single_eq_of_ne hk]
        linarith
      rw [hcross, hdiag, sub_zero]
      have hcc : 2 * (c * c * minPosDist X ^ p) = (2 * c ^ 2) * minPosDist X ^ p := by ring
      rw [hcc]
      have hc2 : 2 * c ^ 2 = 1 := by
        dsimp only [c]
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hc2, one_mul]
    have hle := hS.gapFun_le_of_mem x p hwS
    rw [gapFun_gramianAllowableSet_eq_minEigenvalue, hgamma] at hle
    linarith
  · rw [← gapFun_gramianAllowableSet_eq_minEigenvalue x p, hS.le_gapFun_iff]
    intro w hw
    linarith [minPosDist_rpow_le_gamma x hw hp]

/-- Extension of `minEigenvalue_gramian_eq` to all nonnegative exponents `0 ≤ p`. -/
theorem minEigenvalue_gramian_eq_of_nonneg {x : Fin (n + 1) ≃ X} (hnd : IsNondegenerate x)
    {p : ℝ} (hp : 0 ≤ p) :
    (gramian x p).minEigenvalue = minPosDist X ^ p / 2 := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [minEigenvalue_gramian_zero x hnd.two_le, Real.rpow_zero]
  · exact minEigenvalue_gramian_eq hnd hp_pos

end MinEigenvalue

section DegenerateSharpness

private structure DegenerateThree where
  val : Fin 3
  deriving DecidableEq

private def degenerateThreeDist (i j : Fin 3) : ℝ :=
  if i = j then 0 else if i.val < 2 ∧ j.val < 2 then 1 else 2

private lemma degenerateThreeDist_self (i : Fin 3) : degenerateThreeDist i i = 0 := by
  simp [degenerateThreeDist]

private lemma degenerateThreeDist_comm (i j : Fin 3) :
    degenerateThreeDist i j = degenerateThreeDist j i := by
  dsimp [degenerateThreeDist]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, and_comm]

private lemma degenerateThreeDist_eq_zero_iff (i j : Fin 3) :
    degenerateThreeDist i j = 0 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ degenerateThreeDist_self i⟩
  by_contra hij
  dsimp [degenerateThreeDist] at h
  split_ifs at h <;> norm_num at h

private lemma degenerateThreeDist_nonneg (i j : Fin 3) : 0 ≤ degenerateThreeDist i j := by
  dsimp [degenerateThreeDist]
  split_ifs <;> norm_num

private lemma degenerateThreeDist_triangle_max (i j k : Fin 3) :
    degenerateThreeDist i k ≤ max (degenerateThreeDist i j) (degenerateThreeDist j k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [degenerateThreeDist]

private instance : Fintype DegenerateThree :=
  Fintype.ofEquiv (Fin 3) ⟨DegenerateThree.mk, DegenerateThree.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private instance : Nontrivial DegenerateThree :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩

private instance : MetricSpace DegenerateThree where
  dist a b := degenerateThreeDist a.val b.val
  dist_self a := degenerateThreeDist_self a.val
  dist_comm a b := degenerateThreeDist_comm a.val b.val
  dist_triangle a b c :=
    (degenerateThreeDist_triangle_max a.val b.val c.val).trans
      (max_le (le_add_of_nonneg_right (degenerateThreeDist_nonneg b.val c.val))
        (le_add_of_nonneg_left (degenerateThreeDist_nonneg a.val b.val)))
  eq_of_dist_eq_zero {a b} h := by
    have hval := (degenerateThreeDist_eq_zero_iff a.val b.val).mp h
    cases a
    cases b
    congr

private instance : IsUltrametricDist DegenerateThree where
  dist_triangle_max a b c := degenerateThreeDist_triangle_max a.val b.val c.val

private lemma degenerateThree_dist_ge_one {a b : DegenerateThree} (hab : a ≠ b) :
    1 ≤ dist a b := by
  have hval : a.val ≠ b.val := fun hv ↦ hab (by cases a; cases b; cases hv; rfl)
  change 1 ≤ degenerateThreeDist a.val b.val
  dsimp [degenerateThreeDist]
  split_ifs with h0 h1
  · exact absurd h0 hval
  · exact le_rfl
  · norm_num

private lemma minPosDist_degenerateThree : minPosDist DegenerateThree = 1 := by
  apply le_antisymm
  · refine (minPosDist_le_dist_of_ne (x := (⟨0⟩ : DegenerateThree)) (y := ⟨1⟩)
      (fun h ↦ by cases h)).trans_eq ?_
    change degenerateThreeDist 0 1 = 1
    simp [degenerateThreeDist]
  · obtain ⟨a, b, hab, hdist⟩ := exists_ne_dist_eq_minPosDist DegenerateThree
    exact hdist ▸ degenerateThree_dist_ge_one hab

private lemma closedBall_one_degenerateThree (z : DegenerateThree) :
    Metric.closedBall z 1 =
      if z.val = 2 then ({⟨2⟩} : Set DegenerateThree) else {⟨0⟩, ⟨1⟩} := by
  rcases z with ⟨i⟩
  fin_cases i <;>
  · ext ⟨j⟩
    fin_cases j <;>
      simp [Metric.mem_closedBall, dist, degenerateThreeDist]

/-- Sharpness of nondegeneracy: there exists a 3-point finite ultrametric space with a degenerate
labelling `x : Fin 3 ≃ X` for which `(gramian x 1).minEigenvalue ≠ minPosDist X ^ (1 : ℝ) / 2`. -/
theorem exists_isDegenerate_minEigenvalue_ne :
    ∃ (X : Type) (_ : Fintype X) (_ : MetricSpace X) (_ : IsUltrametricDist X)
      (_ : Nontrivial X) (x : Fin 3 ≃ X),
      IsDegenerate x ∧ (gramian x 1).minEigenvalue ≠ minPosDist X ^ (1 : ℝ) / 2 := by
  let x : Fin 3 ≃ DegenerateThree :=
    ⟨DegenerateThree.mk, DegenerateThree.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  let B₀ : Set DegenerateThree := {⟨0⟩, ⟨1⟩}
  have hB₀_cot : IsCoterie B₀ := by
    refine ⟨⟨0⟩, ?_, ?_⟩
    · rw [minPosDist_degenerateThree, closedBall_one_degenerateThree]
      simp [B₀]
    · rw [Set.ncard_pair (fun h ↦ by cases h)]
      norm_num
  have hB₀_uniq : ∀ B' : Set DegenerateThree, IsCoterie B' → B' = B₀ := by
    intro B' hB'
    obtain ⟨z, rfl, hcard⟩ := hB'
    rw [minPosDist_degenerateThree, closedBall_one_degenerateThree] at hcard ⊢
    split_ifs at hcard ⊢
    · simp at hcard
    · rfl
  have hB₀_card : B₀.ncard = 2 := Set.ncard_pair (fun h ↦ by cases h)
  have hx0 : x 0 ∈ B₀ := Set.mem_insert _ _
  have hdeg : IsDegenerate x := (isDegenerate_def x).mpr ⟨B₀, hB₀_cot, hB₀_uniq, hB₀_card, hx0⟩
  refine ⟨DegenerateThree, inferInstance, inferInstance, inferInstance, inferInstance, x, hdeg, ?_⟩
  rw [minPosDist_degenerateThree, Real.rpow_one]
  intro heq
  obtain ⟨v, hv_unit, hv_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (gramian x 1)
  have hgram_val : v ⬝ᵥ (gramian x 1 *ᵥ v) = v 0 ^ 2 + v 0 * v 1 + 2 * v 1 ^ 2 := by
    have hg00 : gramian x 1 0 0 = 1 := by
      rw [gramian_apply_self, distPow_one]
      change degenerateThreeDist 1 0 = 1
      simp [degenerateThreeDist]
    have hg11 : gramian x 1 1 1 = 2 := by
      rw [gramian_apply_self, distPow_one]
      change degenerateThreeDist 2 0 = 2
      simp [degenerateThreeDist]
    have hg01 : gramian x 1 0 1 = 1 / 2 := by
      rw [gramian_apply, distPow_one, distPow_one, distPow_one]
      have hd10 : dist (x 1) (x 0) = 1 := by
        change degenerateThreeDist 1 0 = 1
        simp [degenerateThreeDist]
      have hd20 : dist (x 2) (x 0) = 2 := by
        change degenerateThreeDist 2 0 = 2
        simp [degenerateThreeDist]
      have hd12 : dist (x 1) (x 2) = 2 := by
        change degenerateThreeDist 1 2 = 2
        simp [degenerateThreeDist]
      rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl, hd10, hd20,
        hd12]
      norm_num
    have hg10 : gramian x 1 1 0 = 1 / 2 := by
      rw [← hg01]
      exact ((isSymm_gramian x 1).apply 1 0).symm
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hg00, hg01, hg10, hg11]
    ring
  have hv_norm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hv_unit
  rw [heq, hgram_val] at hv_eq
  nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]

end DegenerateSharpness

/-! ### 5. Characterization of Flat Simplices (`c₂ = ⋯ = c_ℓ = 0`) -/

section FlatSimplices

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X] {n : ℕ}

private lemma coterie_subset_or_disjoint_ball_of_lt {B : Set X} (hB : IsCoterie B)
    {z : X} {r : ℝ} (hr : minPosDist X < r) :
    B ⊆ Metric.ball z r ∨ Disjoint B (Metric.ball z r) := by
  by_cases hdisj : Disjoint B (Metric.ball z r)
  · exact Or.inr hdisj
  · left
    obtain ⟨y, hyB, hyC⟩ := Set.not_disjoint_iff.mp hdisj
    rw [hB.eq_closedBall_of_mem hyB, IsUltrametricDist.ball_eq_of_mem hyC]
    exact Metric.closedBall_subset_ball hr

/-- Characterization of weight vectors `w ∈ weightVectors n` for which all higher distance-level
coefficients `gammaCoeff x w m` (`0 < m.val`) vanish: `w.1` and `w.2` both vanish on all
non-coterie indices and have equal sums on every coterie. -/
theorem forall_gammaCoeff_pos_eq_zero_iff_of_mem_weightVectors (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ weightVectors n) :
    (∀ m : Fin (numPosDists X), 0 < m.val → gammaCoeff x w m = 0) ↔
      (∀ i ∈ indexSet x (nonCoterieSet X), w.1 i = 0 ∧ w.2 i = 0) ∧
        (∀ B ∈ coteries X, ∑ i ∈ indexSet x B, w.1 i = ∑ i ∈ indexSet x B, w.2 i) := by
  classical
  have hpos : 0 < numPosDists X := numPosDists_pos X
  refine ⟨fun hzero ↦ ?_, fun ⟨hnon, hcot⟩ ↦ ?_⟩
  · have hcases : numPosDists X = 1 ∨ 1 < numPosDists X := by omega
    rcases hcases with h1 | h1
    · have hclosed_univ : ∀ z : X, Metric.closedBall z (minPosDist X) = Set.univ := by
        intro z
        ext y
        simp only [Metric.mem_closedBall, Set.mem_univ, iff_true]
        by_cases hyz : y = z
        · subst hyz
          simpa [dist_self] using (minPosDist_pos X).le
        · obtain ⟨m, hm, _⟩ := existsUnique_posDistSeq_eq_of_ne hyz
          have hm0 : m = ⟨0, hpos⟩ := Fin.ext (by have := m.isLt; omega)
          rw [hm, hm0, posDistSeq_zero]
      have huniv_cot : IsCoterie (Set.univ : Set X) := by
        refine ⟨x 0, (hclosed_univ (x 0)).symm, ?_⟩
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card
      have hnon_empty : indexSet x (nonCoterieSet X) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        exact (mem_nonCoterieSet.mp (mem_indexSet.mp hi)) Set.univ huniv_cot (Set.mem_univ _)
      refine ⟨fun i hi ↦ by simp [hnon_empty] at hi, fun B hB ↦ ?_⟩
      obtain ⟨z, rfl, _⟩ := mem_coteries.mp hB
      have hidx_univ : indexSet x (Metric.closedBall z (minPosDist X)) = Finset.univ := by
        rw [hclosed_univ z]
        ext i
        simp
      rw [hidx_univ]
      exact (mem_weightVectors.mp hw).2.2.1
    · let k₁ : Fin (numPosDists X) := ⟨1, h1⟩
      have htail0 : ∑ m ∈ Finset.univ.filter (k₁ ≤ ·), gammaCoeff x w m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ hzero m ?_
        have hkm : k₁ ≤ m := (Finset.mem_filter.mp hm).2
        exact lt_of_lt_of_le (by simp [k₁]) hkm
      rw [sum_gammaCoeff_tail_eq_sum_ballPartition_sq x hw k₁] at htail0
      have hball0 :
          ∀ C ∈ ballPartition X (posDistSeq X k₁),
            ∑ i ∈ indexSet x C, (w.1 i - w.2 i) = 0 := fun C hC ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp htail0 C hC)
      have hball_eq (z : X) :
          Metric.ball z (posDistSeq X k₁) = Metric.closedBall z (minPosDist X) := by
        ext y
        simp only [Metric.mem_ball, Metric.mem_closedBall]
        exact dist_lt_posDistSeq_one_iff h1
      refine ⟨fun i hi ↦ ?_, fun B hB ↦ ?_⟩
      · have hxi : x i ∈ nonCoterieSet X := mem_indexSet.mp hi
        have hball_sing :
            Metric.ball (x i) (posDistSeq X k₁) = ({x i} : Set X) := by
          rw [hball_eq, mem_nonCoterieSet_iff_closedBall_eq_singleton.mp hxi]
        have hsum_ball :=
          hball0 (Metric.ball (x i) (posDistSeq X k₁)) (mem_ballPartition.mpr ⟨x i, rfl⟩)
        have hidx_sing : indexSet x (Metric.ball (x i) (posDistSeq X k₁)) = {i} := by
          rw [hball_sing]
          ext j
          simp [x.injective.eq_iff]
        rw [hidx_sing, Finset.sum_singleton, sub_eq_zero] at hsum_ball
        exact eq_zero_of_mem_weightVectors_of_eq hw hsum_ball
      · obtain ⟨z, rfl, _⟩ := mem_coteries.mp hB
        have hsum_ball :=
          hball0 (Metric.ball z (posDistSeq X k₁)) (mem_ballPartition.mpr ⟨z, rfl⟩)
        rw [hball_eq, Finset.sum_sub_distrib, sub_eq_zero] at hsum_ball
        exact hsum_ball
  · refine (forall_tail_eq_zero_iff (gammaCoeff x w)).mp fun k hk ↦ ?_
    rw [sum_gammaCoeff_tail_eq_sum_ballPartition_sq x hw k]
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    obtain ⟨z, rfl⟩ := mem_ballPartition.mp hC
    have hlt_r : minPosDist X < posDistSeq X k := by
      rw [← posDistSeq_zero]
      exact posDistSeq_strictMono X (by simpa [Fin.lt_def] using hk)
    let cotSub := (coteries X).filter fun B ↦ B ⊆ Metric.ball z (posDistSeq X k)
    have hidx_eq :
        indexSet x (Metric.ball z (posDistSeq X k)) =
          (indexSet x (Metric.ball z (posDistSeq X k)) ∩ indexSet x (nonCoterieSet X)) ∪
            cotSub.biUnion (indexSet x) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
        mem_coteries, mem_indexSet, cotSub]
      refine ⟨fun hiC ↦ ?_, fun h ↦ ?_⟩
      · rcases mem_nonCoterieSet_or_existsUnique_coterie X (x i) with hi0 | ⟨B, ⟨hB, hiB⟩, _⟩
        · exact Or.inl ⟨hiC, hi0⟩
        · right
          refine ⟨B, ⟨hB, ?_⟩, hiB⟩
          exact (coterie_subset_or_disjoint_ball_of_lt hB hlt_r).resolve_right
            (Set.not_disjoint_iff.mpr ⟨x i, hiB, hiC⟩)
      · rcases h with ⟨hiC, _⟩ | ⟨B, ⟨_, hBC⟩, hiB⟩
        · exact hiC
        · exact hBC hiB
    have hdisj_left :
        Disjoint (indexSet x (Metric.ball z (posDistSeq X k)) ∩ indexSet x (nonCoterieSet X))
          (cotSub.biUnion (indexSet x)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_inter, mem_indexSet, mem_indexSet] at hi1
      rw [Finset.mem_biUnion] at hi2
      obtain ⟨B, hB, hiB⟩ := hi2
      have hB_cot : IsCoterie B := mem_coteries.mp (Finset.mem_filter.mp hB).1
      exact (mem_nonCoterieSet.mp hi1.2) B hB_cot (mem_indexSet.mp hiB)
    have hdisj_cot : (cotSub : Set (Set X)).PairwiseDisjoint (indexSet x) := by
      intro B₁ h₁ B₂ h₂ hne
      have hB₁ : B₁ ∈ coteries X := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
      have hB₂ : B₂ ∈ coteries X := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
      exact disjoint_indexSet_of_disjoint x (pairwiseDisjoint_coteries X hB₁ hB₂ hne)
    have hsum_part :
        ∑ i ∈ indexSet x (Metric.ball z (posDistSeq X k)), (w.1 i - w.2 i) =
          (∑ i ∈ indexSet x (Metric.ball z (posDistSeq X k)) ∩ indexSet x (nonCoterieSet X),
              (w.1 i - w.2 i)) +
            ∑ B ∈ cotSub, ∑ i ∈ indexSet x B, (w.1 i - w.2 i) := by
      nth_rw 1 [hidx_eq]
      rw [Finset.sum_union hdisj_left, Finset.sum_biUnion hdisj_cot]
    have hsum_non :
        ∑ i ∈ indexSet x (Metric.ball z (posDistSeq X k)) ∩ indexSet x (nonCoterieSet X),
            (w.1 i - w.2 i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨hw1, hw2⟩ := hnon i (Finset.mem_inter.mp hi).2
      rw [hw1, hw2, sub_self]
    have hsum_cot : ∑ B ∈ cotSub, ∑ i ∈ indexSet x B, (w.1 i - w.2 i) = 0 := by
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact hcot B (Finset.mem_filter.mp hB).1
    rw [hsum_part, hsum_non, hsum_cot, add_zero, zero_pow two_ne_zero]

/-- Characterization of weight vectors `w ∈ gramianAllowableSet n` for which all higher
distance-level coefficients `gammaCoeff x w m` (`0 < m.val`) vanish: `w.1` and `w.2` both
vanish on all non-coterie indices and have equal sums on every coterie. -/
theorem forall_gammaCoeff_pos_eq_zero_iff (x : Fin (n + 1) ≃ X)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ gramianAllowableSet n) :
    (∀ m : Fin (numPosDists X), 0 < m.val → gammaCoeff x w m = 0) ↔
      (∀ i ∈ indexSet x (nonCoterieSet X), w.1 i = 0 ∧ w.2 i = 0) ∧
        (∀ B ∈ coteries X, ∑ i ∈ indexSet x B, w.1 i = ∑ i ∈ indexSet x B, w.2 i) :=
  forall_gammaCoeff_pos_eq_zero_iff_of_mem_weightVectors x (mem_gramianAllowableSet.mp hw).1

end FlatSimplices

end Papers.arxiv_2504_14840
