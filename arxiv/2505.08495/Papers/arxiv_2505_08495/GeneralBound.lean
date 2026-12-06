module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2505_08495.CaseDiffOne
public import Papers.arxiv_2505_08495.GeneralIntersectionSums

/-!
# General Asymptotic Non-Existence Bound for `𝓑(n, 2, k₁, k₂)` Lattice Tilings

This module completes Section 5 and Section 1 Theorem 1.3 and Corollary 1.4 of
`arXiv:2505.08495v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.IsBallTilingSet.sum_inter_idxX_all_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_inter_idxX_zero_le`: combined Section 5
  intersection and diagonal `ψ` upper bounds.
* `Papers.arxiv_2505_08495.generalBoundDenom`,
  `Papers.arxiv_2505_08495.generalBoundNumPaper`,
  `Papers.arxiv_2505_08495.generalBoundNum`,
  `Papers.arxiv_2505_08495.generalBoundNumZero`: denominator `A` and numerators `B` for
  Theorem 1.3.
* `Papers.arxiv_2505_08495.not_hasLatticeTiling_zero_of_composite_interval_literal`,
  `Papers.arxiv_2505_08495.not_hasLatticeTiling_succ_of_composite_interval_literal`:
  literal Theorem 1.3 (`\label{mainthm1}`, `L91–98`) for `k₂ = 0` and `k₁ = k₂ + 1` with
  `generalBoundNumPaper`, floor threshold `⌊B / A⌋ + 1 ≤ n`, and all `M ≥ 1`.
* `Papers.arxiv_2505_08495.not_hasLatticeTiling_of_composite_interval_ratio`,
  `Papers.arxiv_2505_08495.not_hasLatticeTiling_zero_of_composite_interval_ratio`,
  `Papers.arxiv_2505_08495.not_hasLatticeTiling_of_composite_interval`,
  `Papers.arxiv_2505_08495.not_hasLatticeTiling_zero_of_composite_interval`: Section 5
  ratio and repaired integer floor forms of Theorem 1.3.
* `Papers.arxiv_2505_08495.not_hasLatticeTiling_of_composite_succ`,
  `Papers.arxiv_2505_08495.not_hasLatticeTiling_zero_of_composite_succ`: Corollary 1.4
  (`\label{coro1}`, `L101–105`).

## Source correspondence

* Section 5 Eq `(7)` (`\label{x1}`, `L939`), Eq `(8)` (`\label{x3}`, `L946`), Eq `(9)` (`L962`),
  and `L954–984`.
* Section 1, `\label{mainthm1}` (Theorem 1.3, `L91–98`) and `\label{coro1}` (Corollary 1.4,
  `L101–105`).

## Formalization Notes

* Section 1, `\label{mainthm1}` (`L97`) vs Section 5 (`L975`): for `k₂ = 0` and `k₁ = k₂ + 1`,
  Theorem 1.3 holds literally with `generalBoundNumPaper` and `⌊B / A⌋ + 1 ≤ n` for all `M ≥ 1`
  (without `M ≤ k₁ - k₂`). For general `k₁ > k₂ ≥ 0` with `M ≤ k₁ - k₂`, `L975` yields
  `n ≥ B / A + 1` (equivalently `n ≥ ⌊B / A⌋ + 2`) with the repaired Section 5 numerator
  `generalBoundNum`. See `Papers/arxiv_2505_08495/README.md`.
-/

public section

namespace Papers.arxiv_2505_08495

namespace IsBallTilingSet

section CommGroup

variable {k₁ k₂ M : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-! ### 1. Combined intersection and diagonal upper bounds -/

private theorem sum_offDiag_eq_two_mul {α : Type*} [DecidableEq α]
    (S : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hR_asym : ∀ a b, R a b → ¬ R b a)
    (hR_tot : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → R a b ∨ R b a)
    (g : α → α → ℕ) (hg_sym : ∀ a b, g b a = g a b) :
    ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ q ≠ p), g p q =
      2 * ∑ u ∈ (S ×ˢ S).filter (fun u ↦ R u.1 u.2), g u.1 u.2 := by
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']
  have hpart : ∀ u ∈ S ×ˢ S,
      (if u.2 ≠ u.1 then g u.1 u.2 else 0) =
      (if R u.1 u.2 then g u.1 u.2 else 0) + (if R u.2 u.1 then g u.2 u.1 else 0) := by
    intro u hu; obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
    by_cases h1 : R u.1 u.2
    · have h2 := hR_asym _ _ h1
      have hne : u.2 ≠ u.1 := fun heq ↦ h2 (heq ▸ h1)
      simp [h1, h2, hne]
    · by_cases h2 : R u.2 u.1
      · have hne : u.2 ≠ u.1 := fun heq ↦ h1 (heq ▸ h2)
        simp [h1, h2, hne, hg_sym]
      · have heq : u.2 = u.1 := by_contra fun hne ↦ (hR_tot u.1 hu1 u.2 hu2 hne).elim h1 h2
        rw [heq] at h2 ⊢; simp [h2]
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
  have hswap : ∑ u ∈ S ×ˢ S, (if R u.2 u.1 then g u.2 u.1 else 0) =
      ∑ u ∈ S ×ˢ S, (if R u.1 u.2 then g u.1 u.2 else 0) :=
    Finset.sum_bij (fun u _ ↦ (u.2, u.1))
      (fun _ hu ↦ Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun u hu ↦ ⟨(u.2, u.1), Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hswap, ← two_mul]

private theorem sum_filter_rel_le {α : Type*} (S : Finset α)
    (R : α → α → Prop) [DecidableRel R] (Q : α → α → Prop) [DecidableRel Q]
    (hRQ : ∀ a ∈ S, ∀ b ∈ S, R a b → Q a b) (g : α → α → ℕ) :
    ∑ u ∈ (S ×ˢ S).filter (fun u ↦ R u.1 u.2), g u.1 u.2 ≤
      ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ Q p q), g p q := by
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']
  refine Finset.sum_le_sum fun u hu ↦ ?_
  obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
  by_cases h1 : R u.1 u.2
  · have h2 := hRQ u.1 hu1 u.2 hu2 h1; simp [h1, h2]
  · simp [h1]

private theorem sum_filter_rel_add_swap_add_diag_le {α : Type*} (S : Finset α)
    (R : α → α → Prop) [DecidableRel R]
    (hR_asym : ∀ a b, R a b → ¬ R b a) (g : α → α → ℕ) :
    ∑ u ∈ (S ×ˢ S).filter (fun u ↦ R u.1 u.2), (g u.1 u.2 + g u.2 u.1) +
      ∑ p ∈ S, g p p ≤
      ∑ p ∈ S, ∑ q ∈ S, g p q := by
  classical
  rw [Finset.sum_add_distrib]
  have hswap : ∑ u ∈ (S ×ˢ S).filter (fun u ↦ R u.1 u.2), g u.2 u.1 =
      ∑ u ∈ (S ×ˢ S).filter (fun u ↦ R u.2 u.1), g u.1 u.2 :=
    Finset.sum_bij (fun u _ ↦ (u.2, u.1))
      (fun _ hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hu ⊢
        exact ⟨⟨hu.1.2, hu.1.1⟩, hu.2⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hu ⊢
        exact ⟨(u.2, u.1), ⟨⟨hu.1.2, hu.1.1⟩, hu.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hdiag : ∑ p ∈ S, g p p =
      ∑ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 = u.2), g u.1 u.2 :=
    Finset.sum_bij (fun p _ ↦ (p, p))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩)
      (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hu
        exact ⟨u.1, hu.1.1, Prod.ext rfl hu.2⟩)
      (fun _ _ ↦ rfl)
  have hdisj12 : Disjoint ((S ×ˢ S).filter fun u ↦ R u.1 u.2)
      ((S ×ˢ S).filter fun u ↦ R u.2 u.1) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    exact hR_asym _ _ (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
  have hdisj123 : Disjoint
      (((S ×ˢ S).filter fun u ↦ R u.1 u.2) ∪ ((S ×ˢ S).filter fun u ↦ R u.2 u.1))
      ((S ×ˢ S).filter fun u ↦ u.1 = u.2) := by
    rw [Finset.disjoint_left]; intro u hu12 huD
    have heq : u.1 = u.2 := (Finset.mem_filter.mp huD).2
    rcases Finset.mem_union.mp hu12 with hu1 | hu2
    · have hR := (Finset.mem_filter.mp hu1).2
      rw [heq] at hR; exact hR_asym _ _ hR hR
    · have hR := (Finset.mem_filter.mp hu2).2
      rw [heq] at hR; exact hR_asym _ _ hR hR
  rw [hswap, hdiag, add_assoc, add_left_comm, ← add_assoc]
  rw [add_comm (∑ u ∈ (S ×ˢ S).filter (fun u ↦ R u.2 u.1), g u.1 u.2) _,
    ← Finset.sum_union hdisj12, ← Finset.sum_union hdisj123, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset (Finset.union_subset
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (Finset.filter_subset _ _))

private theorem sum_offDiag_add_swap_eq_two_mul {α : Type*} [DecidableEq α]
    (S : Finset α) (g : α → α → ℕ) :
    ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ q ≠ p), (g p q + g q p) =
      2 * ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ q ≠ p), g p q := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_filter]
  rw [← Finset.sum_product']
  have hswap : ∑ u ∈ S ×ˢ S, (if u.2 ≠ u.1 then g u.2 u.1 else 0) =
      ∑ u ∈ S ×ˢ S, (if u.2 ≠ u.1 then g u.1 u.2 else 0) :=
    Finset.sum_bij (fun u _ ↦ (u.2, u.1))
      (fun _ hu ↦ Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun u hu ↦ ⟨(u.2, u.1), Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩, rfl⟩)
      (fun u _ ↦ by
        by_cases hne : u.2 = u.1
        · simp [hne]
        · simp [hne, Ne.symm hne])
  have hprod : ∑ p ∈ S, ∑ q ∈ S, (if q ≠ p then g q p else 0) =
      ∑ u ∈ S ×ˢ S, (if u.2 ≠ u.1 then g u.2 u.1 else 0) :=
    (Finset.sum_product' (f := fun p q ↦ if q ≠ p then g q p else 0) S S).symm
  rw [hprod, hswap, ← two_mul]

private theorem sum_inter_idxX1_idxX1_add_diag_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) :
    (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p),
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
      2 * (∑ p ∈ idxX1 k₁ k₂,
        (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) ≤
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) +
      2 * (∑ p ∈ idxX1 k₁ k₂,
        ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ q.2 - p.1 ≤ p.2 - q.1),
          if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
            psiPow T (p.2 - q.1) (q.2 - p.1) else 0) := by
  let ltX1 : ℤ × ℤ → ℤ × ℤ → Prop :=
    fun p q ↦ q.1 + q.2 < p.1 + p.2 ∨ (q.1 + q.2 = p.1 + p.2 ∧ q.1 < p.1)
  have hasym : ∀ a b, ltX1 a b → ¬ ltX1 b a := fun a b h1 h2 ↦ by dsimp only [ltX1] at h1 h2; omega
  have htot : ∀ a ∈ idxX1 k₁ k₂, ∀ b ∈ idxX1 k₁ k₂, b ≠ a → ltX1 a b ∨ ltX1 b a := by
    intro a _ b _ hne; by_contra hnot; dsimp only [ltX1] at hnot
    exact hne (Prod.ext (by omega) (by omega))
  rw [sum_offDiag_eq_two_mul (idxX1 k₁ k₂) ltX1 hasym htot _
    (fun _ _ ↦ congrArg Set.ncard (Set.inter_comm _ _)), ← Nat.mul_add]
  let Ult := (idxX1 k₁ k₂ ×ˢ idxX1 k₁ k₂).filter fun u : (ℤ × ℤ) × (ℤ × ℤ) ↦ ltX1 u.1 u.2
  have hterm : ∑ u ∈ Ult, (pairPowerSet T u.1.1 u.1.2 ∩ pairPowerSet T u.2.1 u.2.2).ncard ≤
      (∑ u ∈ Ult, ((if -u.1.1 = u.2.2 then 2 else 1) * psi T (u.1.2 - u.2.1) (-u.1.1) u.2.2 +
        (if -u.2.1 = u.1.2 then 2 else 1) * psi T (u.2.2 - u.1.1) (-u.2.1) u.1.2)) +
      ∑ u ∈ Ult, (if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ u.1.2 - u.2.1 then
        psiPow T (u.1.2 - u.2.1) (u.2.2 - u.1.1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    obtain ⟨hu12, hlt⟩ := Finset.mem_filter.mp hu; obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu12
    have hne : u.2 ≠ u.1 := fun heq ↦ hasym _ _ hlt (heq ▸ hlt)
    have hle : u.2.2 - u.1.1 ≤ u.1.2 - u.2.1 := by
      dsimp only [ltX1] at hlt; rcases hlt with h1 | ⟨_, h2⟩ <;> omega
    exact inter_pairPowerSet_idxX1_idxX1_le h hk hu1 hu2 hne hle
  have hmix := sum_filter_rel_add_swap_add_diag_le (idxX1 k₁ k₂) ltX1 hasym
    (fun p q ↦ (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2)
  change (∑ u ∈ Ult, _) + _ ≤ _ at hmix
  have hth := sum_filter_rel_le (idxX1 k₁ k₂) ltX1 (fun p q ↦ q ≠ p ∧ q.2 - p.1 ≤ p.2 - q.1)
    (fun a _ b _ hlt ↦ ⟨fun heq ↦ hasym _ _ hlt (heq ▸ hlt), by
      dsimp only [ltX1] at hlt; rcases hlt with h1 | ⟨_, h2⟩ <;> omega⟩)
    (fun p q ↦ if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
      psiPow T (p.2 - q.1) (q.2 - p.1) else 0)
  change ∑ u ∈ Ult, _ ≤ _ at hth
  have hsub :
      (∑ u ∈ Ult, (pairPowerSet T u.1.1 u.1.2 ∩ pairPowerSet T u.2.1 u.2.2).ncard) +
      (∑ p ∈ idxX1 k₁ k₂, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) ≤
      (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) +
      (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ q.2 - p.1 ≤ p.2 - q.1),
        if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
          psiPow T (p.2 - q.1) (q.2 - p.1) else 0) :=
    (Nat.add_le_add_right hterm _).trans (by omega)
  exact (Nat.mul_le_mul_left 2 hsub).trans_eq (Nat.mul_add 2 _ _)

/-- Strict master upper bound combining all intersection and diagonal `T.ncard` terms when
`T.ncard ≥ 1` and `k₂ < k₁`. -/
private theorem sum_inter_idxX_all_lt_of_pos (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hk3 : 3 ≤ k₁ + k₂) (hM : 1 ≤ M) (hM_hi : M ≤ k₁ - k₂)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + M), ¬ m.Prime)
    (hT_pos : 1 ≤ T.ncard) :
    2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ (idxX k₁ k₂ M).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    2 * (∑ p ∈ idxX1 k₁ k₂, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) <
      ((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
        4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
        2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard := by
  have hdisjX := disjoint_idxX1_idxX2 k₁ k₂ M
  have hXY : ∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
      (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
      (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
        if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) +
      (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 = p.2),
        (psi T (q.2 - p.1) (-p.2) p.2 + (T.ncard - 1) * psiOne T (q.2 - p.1))) +
      (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
      (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
        if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) := by
    rw [idxX_def, Finset.sum_union hdisjX]
    have hX1Y : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
        (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
          ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
           (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
        (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxY k₁ k₂,
          if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
        inter_pairPowerSet_idxX1_idxY_le h hk hp hq
    have hX2Y : ∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxY k₁ k₂,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
        (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 = p.2),
          (psi T (q.2 - p.1) (-p.2) p.2 + (T.ncard - 1) * psiOne T (q.2 - p.1))) +
        (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
          ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
           (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
        (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxY k₁ k₂).filter (fun q ↦ q.1 ≠ p.2),
          if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ q.2 - p.1 then psiPow T (q.2 - p.1) (p.2 - q.1) else 0) := by
      rw [Finset.sum_congr rfl fun p _ ↦
        (Finset.sum_filter_add_sum_filter_not (idxY k₁ k₂) (fun q ↦ q.1 = p.2) _).symm,
        Finset.sum_add_distrib, add_assoc]
      refine Nat.add_le_add (Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_) ?_
      · obtain ⟨hqY, hqeq⟩ := Finset.mem_filter.mp hq
        rw [Set.inter_comm, hqeq]
        obtain ⟨hp1, _, _, _⟩ := mem_idxX_bounds hk.le hM_hi
          (by rw [idxX_def]; exact Finset.mem_union_right _ hp)
        simp only [idxX2_def, idxY_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_puncturedIcc] at hp hqY
        exact ncard_pairPowerSet_inter_pairPowerSet_le_of_eq h
          (mem_puncturedIcc_left k₁ k₂ p.2 (by omega) (by omega) (by omega))
          (mem_puncturedIcc_of_bounds k₁ k₂ q.2 (by omega) (by omega) (by omega))
          hp1 (mem_puncturedIcc_of_bounds k₁ k₂ p.2 (by omega) (by omega) (by omega))
          (fun heq ↦ by have := (Prod.mk.inj heq).1; omega)
      · simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
          inter_pairPowerSet_idxX2_idxY_ne_le h hk hM_hi hp
            (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    omega
  have hXX : ∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ (idxX k₁ k₂ M).filter (fun q ↦ q ≠ p),
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard +
      2 * (∑ p ∈ idxX1 k₁ k₂,
        (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) ≤
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX1 k₁ k₂,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p ∧ q.2 - p.1 ≤ p.2 - q.1),
        if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then psiPow T (p.2 - q.1) (q.2 - p.1) else 0) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
        ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
         (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
      2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
        if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then psiPow T (p.2 - q.1) (q.2 - p.1) else 0) +
      2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p),
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) := by
    rw [idxX_def, Finset.sum_union hdisjX]
    simp_rw [Finset.filter_union,
      Finset.sum_union (hdisjX.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h11 := sum_inter_idxX1_idxX1_add_diag_le h hk
    have h12 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard +
        ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
        2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
          ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
           (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
        2 * (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
          if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
            psiPow T (p.2 - q.1) (q.2 - p.1) else 0) := by
      have hf1 : ∀ p ∈ idxX1 k₁ k₂, (idxX2 k₂ M).filter (fun q ↦ q ≠ p) = idxX2 k₂ M :=
        fun p hp ↦ Finset.filter_true_of_mem fun q hq heq ↦
          Finset.disjoint_left.mp hdisjX (heq ▸ hp) hq
      have hf2 : ∀ p ∈ idxX2 k₂ M, (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p) = idxX1 k₁ k₂ :=
        fun p hp ↦ Finset.filter_true_of_mem fun q hq heq ↦
          Finset.disjoint_left.mp hdisjX hq (heq ▸ hp)
      have hs1 : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p),
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard =
          ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hf1 p hp]
      have hs2 : ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX1 k₁ k₂).filter (fun q ↦ q ≠ p),
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard =
          ∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxX1 k₁ k₂,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hf2 p hp]
      have hswap : ∑ p ∈ idxX2 k₂ M, ∑ q ∈ idxX1 k₁ k₂,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard =
          ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          congrArg Set.ncard (Set.inter_comm _ _))
      rw [hs1, hs2, hswap, ← two_mul]
      have hb : ∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
          (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
            ((if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 +
             (if -q.1 = p.2 then 2 else 1) * psi T (q.2 - p.1) (-q.1) p.2)) +
          (∑ p ∈ idxX1 k₁ k₂, ∑ q ∈ idxX2 k₂ M,
            if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ p.2 - q.1 then
              psiPow T (p.2 - q.1) (q.2 - p.1) else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
          inter_pairPowerSet_idxX1_idxX2_le h hk hM_hi hp hq
      omega
    have h22 : ∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard ≤
        2 * (∑ p ∈ idxX2 k₂ M, ∑ q ∈ (idxX2 k₂ M).filter (fun q ↦ q ≠ p),
          (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2) := by
      rw [← sum_offDiag_add_swap_eq_two_mul (idxX2 k₂ M)
        (fun p q ↦ (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2)]
      exact Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
        inter_pairPowerSet_idxX2_idxX2_le h hk hM_hi hp
          (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    omega
  have hmix_all := sum_mixed_all_le h hk hM_hi
  have hth1 := sum_third_idxX1_le h hk.le hM_hi
  have hth1Y := sum_third_idxX1_idxY_le h hk.le
  -- Eq `(7)` (`\label{x1}`, `L939`) and Eq `(8)` (`\label{x3}`, `L946`)
  have heq2Y := sum_eq_idxX2_idxY_le h hk hM_hi hcomp
  have hth2Y := sum_third_idxX2_idxY_le h hk.le hM_hi
  have h2th1 : 2 * (((k₁ - k₂) * (k₁ - k₂ + 1) / 2) * (k₁ - k₂) * T.ncard) =
      (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) * T.ncard := by
    calc 2 * (((k₁ - k₂) * (k₁ - k₂ + 1) / 2) * (k₁ - k₂) * T.ncard)
        = (2 * ((k₁ - k₂) * (k₁ - k₂ + 1) / 2)) * (k₁ - k₂) * T.ncard := by ring
      _ = (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) * T.ncard := by rw [two_mul_half_mul_succ]; ring
  have hk1_ge2 : 2 ≤ k₁ := by omega
  have h8k1 : 4 * (k₁ - k₂) ^ 2 < 8 * k₁ * (k₁ - k₂) := by
    have hk_le : k₁ - k₂ ≤ k₁ := by omega
    have hk12_pos : 1 ≤ k₁ - k₂ := by omega
    nlinarith only [hk1_ge2, hk_le, hk12_pos]
  have h15M : 6 * M * k₂ ≤ 3 * k₂ * M * (M + 1) := by
    calc 6 * M * k₂ = 3 * k₂ * M * 2 := by ring
      _ ≤ 3 * k₂ * M * (M + 1) := Nat.mul_le_mul_left _ (by omega)
  have hstrict : ((6 * M + 10 * k₂) * (k₁ - k₂) + 4 * (k₁ - k₂) ^ 2 +
        2 * k₂ * (k₂ + 1) + 4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
        2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 12 * k₂ * M * (M + 1) + 6 * M * k₂) * T.ncard <
      ((6 * M + 10 * k₂) * (k₁ - k₂) + 8 * k₁ * (k₁ - k₂) +
        2 * k₂ * (k₂ + 1) + 4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
        2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 12 * k₂ * M * (M + 1) +
        3 * k₂ * M * (M + 1)) * T.ncard :=
    Nat.mul_lt_mul_of_pos_right (by omega) hT_pos
  have hsum_le :
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
            (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
      (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ (idxX k₁ k₂ M).filter (fun q ↦ q ≠ p),
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
      2 * (∑ p ∈ idxX1 k₁ k₂, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) ≤
      ((6 * M + 10 * k₂) * (k₁ - k₂) + 4 * (k₁ - k₂) ^ 2 +
        2 * k₂ * (k₂ + 1) + 4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
        2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 12 * k₂ * M * (M + 1) +
        6 * M * k₂) * T.ncard := by
    calc _ ≤ ((6 * M + 10 * k₂) * (k₁ - k₂) + 4 * (k₁ - k₂) ^ 2 + 2 * k₂ * (k₂ + 1) +
              4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) + 6 * M * k₂) * T.ncard +
            (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) * T.ncard +
            (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) * T.ncard +
            2 * (5 * k₂ * M * (M + 1) * T.ncard) +
            2 * (k₂ * M * (M + 1) * T.ncard) := by omega
      _ = _ := by ring
  refine (hsum_le.trans_lt hstrict).trans_eq ?_
  ring_nf

/-- Master upper bound combining all intersection and diagonal `T.ncard` terms. -/
theorem sum_inter_idxX_all_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ < k₁) (hk3 : 3 ≤ k₁ + k₂) (hM : 1 ≤ M) (hM_hi : M ≤ k₁ - k₂)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + M), ¬ m.Prime) :
    2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ (idxX k₁ k₂ M).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    2 * (∑ p ∈ idxX1 k₁ k₂, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) ≤
      ((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
        4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
        2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard := by
  by_cases hT0 : T.ncard = 0
  · have hTe : T = ∅ := (Set.ncard_eq_zero h.finite_set).mp hT0
    simp [hTe, pairPowerSet_def, powerSet_def, psi_def]
  · exact (sum_inter_idxX_all_lt_of_pos h hk hk3 hM hM_hi hcomp (Nat.pos_of_ne_zero hT0)).le

/-- Tight combined upper bound when `k₂ = 0` and `M ≤ k₁`, independent of `M`. -/
private theorem sum_inter_idxX_zero_base_le (h : IsBallTilingSet k₁ 0 T)
    (hk3 : 3 ≤ k₁) (hM_hi : M ≤ k₁) :
    2 * (∑ p ∈ idxX k₁ 0 M, ∑ u ∈ puncturedIcc 0 (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX k₁ 0 M, ∑ q ∈ idxY k₁ 0,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    (∑ p ∈ idxX k₁ 0 M, ∑ q ∈ (idxX k₁ 0 M).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    2 * (∑ p ∈ idxX1 k₁ 0, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) ≤
      (6 * k₁ ^ 2 + k₁ ^ 2 * (k₁ + 1)) * T.ncard := by
  have hX2_empty : idxX2 0 M = ∅ := by
    ext p; simp only [idxX2_def, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc,
      Finset.notMem_empty, iff_false]; omega
  have hY_empty : idxY k₁ 0 = ∅ := by
    ext p; simp only [idxY_def, Finset.mem_filter, Finset.mem_product, mem_puncturedIcc,
      Finset.notMem_empty, iff_false]; omega
  have hX_eq : idxX k₁ 0 M = idxX1 k₁ 0 := by simp [idxX_def, hX2_empty]
  rw [hX_eq, hY_empty]
  simp only [Finset.sum_empty, Finset.sum_const_zero, mul_zero, add_zero]
  have hp1 := sum_inter_powerSet_idxX_le h (by omega : 0 ≤ k₁) hM_hi
  simp only [Nat.cast_zero, neg_zero, add_zero] at hp1
  rw [hX_eq] at hp1
  have hp1_le : ∑ p ∈ idxX1 k₁ 0, ∑ u ∈ puncturedIcc 0 (k₁ : ℤ),
        (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard ≤ k₁ ^ 2 * T.ncard := by
    let Lhi := Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ))
    refine hp1.trans ?_
    calc ∑ ℓ ∈ Lhi, countC1 k₁ 0 ℓ * ∑ j ∈ puncturedIcc 0 (k₁ : ℤ), psiPow T ℓ j
        ≤ ∑ ℓ ∈ Lhi, countC1 k₁ 0 ℓ * T.ncard := by
          refine Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ ?_
          exact (Nat.le_add_right _ _).trans (sum_psiPow_add_psi_le h ℓ).1
      _ = (∑ ℓ ∈ Lhi, countC1 k₁ 0 ℓ) * T.ncard := (Finset.sum_mul _ _ _).symm
      _ ≤ k₁ ^ 2 * T.ncard := by
          have hc := sum_countC1_le (by omega : 0 ≤ k₁) Lhi; simp only [Nat.sub_zero] at hc
          exact Nat.mul_le_mul_right _ hc
  have h11 := sum_inter_idxX1_idxX1_add_diag_le h (by omega : 0 < k₁)
  have hs2 := sum_mixed_idxX1_idxX1_le h
  have hth1 := sum_third_idxX1_le h (by omega : 0 ≤ k₁) hM_hi
  simp only [Nat.cast_zero, add_zero] at h11
  simp only [Nat.cast_zero, Nat.sub_zero, add_zero, hX2_empty, Finset.sum_empty,
    Finset.sum_const_zero] at hs2 hth1
  have hs2' : ∑ p ∈ idxX1 k₁ 0, ∑ q ∈ idxX1 k₁ 0,
        (if -p.1 = q.2 then 2 else 1) * psi T (p.2 - q.1) (-p.1) q.2 ≤
      2 * k₁ ^ 2 * T.ncard := by
    refine hs2.trans ?_
    let L := Finset.Icc ((k₁ : ℤ) + 1) (2 * (k₁ : ℤ))
    calc ∑ ℓ ∈ L, 2 * countC1 k₁ 0 ℓ * ∑ r ∈ idxZ k₁ 0, psi T ℓ r.1 r.2
        ≤ ∑ ℓ ∈ L, 2 * countC1 k₁ 0 ℓ * T.ncard := by
          refine Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ ?_
          exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans
            ((Nat.le_add_left _ _).trans (sum_psiPow_add_psi_le h ℓ).1)
      _ = 2 * (∑ ℓ ∈ L, countC1 k₁ 0 ℓ) * T.ncard := by rw [Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 2 * k₁ ^ 2 * T.ncard := by
          have hc := sum_countC1_le (by omega : 0 ≤ k₁) L; simp only [Nat.sub_zero] at hc
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hc)
  have h2th1 : 2 * (((k₁ * (k₁ + 1) / 2) * k₁) * T.ncard) = k₁ ^ 2 * (k₁ + 1) * T.ncard := by
    calc 2 * (((k₁ * (k₁ + 1) / 2) * k₁) * T.ncard)
        = (2 * (k₁ * (k₁ + 1) / 2)) * k₁ * T.ncard := by ring
      _ = k₁ ^ 2 * (k₁ + 1) * T.ncard := by rw [two_mul_half_mul_succ]; ring
  calc _ ≤ 2 * (k₁ ^ 2 * T.ncard) +
          (2 * (2 * k₁ ^ 2 * T.ncard) + k₁ ^ 2 * (k₁ + 1) * T.ncard) := by omega
    _ = (6 * k₁ ^ 2 + k₁ ^ 2 * (k₁ + 1)) * T.ncard := by ring

/-- Strict master upper bound when `k₂ = 0`, `𝒳₂ = ∅`, and `T.ncard ≥ 1`. -/
private theorem sum_inter_idxX_zero_lt_of_pos (h : IsBallTilingSet k₁ 0 T)
    (hk3 : 3 ≤ k₁) (hM : 1 ≤ M) (hM_hi : M ≤ k₁) (hT_pos : 1 ≤ T.ncard) :
    2 * (∑ p ∈ idxX k₁ 0 M, ∑ u ∈ puncturedIcc 0 (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX k₁ 0 M, ∑ q ∈ idxY k₁ 0,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    (∑ p ∈ idxX k₁ 0 M, ∑ q ∈ (idxX k₁ 0 M).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    2 * (∑ p ∈ idxX1 k₁ 0, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) <
      ((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) * T.ncard := by
  have hsum_le := sum_inter_idxX_zero_base_le h hk3 hM_hi
  have hk_strict : 6 * k₁ ^ 2 < (4 * M + 8 * k₁) * k₁ := by
    have h68 : 6 * k₁ ^ 2 < 8 * k₁ ^ 2 := by nlinarith only [hk3]
    have h4M : 0 ≤ 4 * M * k₁ := by positivity
    nlinarith only [h68, h4M]
  have hMpos : 0 < 3 * M * (M + 1) := by positivity
  have hsq2 : k₁ ^ 2 * (k₁ + 1) ≤ 2 * k₁ ^ 2 * (k₁ + 1) := by nlinarith only
  have hcoef : 6 * k₁ ^ 2 + k₁ ^ 2 * (k₁ + 1) <
      (4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1) := by omega
  exact hsum_le.trans_lt (Nat.mul_lt_mul_of_pos_right hcoef hT_pos)

/-- Strict tight upper bound when `k₂ = 0`, `M = 1`, and `T.ncard ≥ 1`. -/
private theorem sum_inter_idxX_zero_tight_lt_of_pos (h : IsBallTilingSet k₁ 0 T)
    (hk3 : 3 ≤ k₁) (hT_pos : 1 ≤ T.ncard) :
    2 * (∑ p ∈ idxX k₁ 0 1, ∑ u ∈ puncturedIcc 0 (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX k₁ 0 1, ∑ q ∈ idxY k₁ 0,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    (∑ p ∈ idxX k₁ 0 1, ∑ q ∈ (idxX k₁ 0 1).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    2 * (∑ p ∈ idxX1 k₁ 0, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) <
      (8 * k₁ ^ 2 + 2 * k₁ ^ 2 * (k₁ + 1)) * T.ncard := by
  have hsum_le := sum_inter_idxX_zero_base_le h hk3 (by omega : 1 ≤ k₁)
  have h68 : 6 * k₁ ^ 2 < 8 * k₁ ^ 2 := by nlinarith only [hk3]
  have hsq2 : k₁ ^ 2 * (k₁ + 1) ≤ 2 * k₁ ^ 2 * (k₁ + 1) := by nlinarith only
  exact hsum_le.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hT_pos)

/-- Master upper bound when `k₂ = 0` (`𝒳₂ = ∅`), matching `generalBoundNumZero`. -/
theorem sum_inter_idxX_zero_le (h : IsBallTilingSet k₁ 0 T)
    (hk3 : 3 ≤ k₁) (hM : 1 ≤ M) (hM_hi : M ≤ k₁) :
    2 * (∑ p ∈ idxX k₁ 0 M, ∑ u ∈ puncturedIcc 0 (k₁ : ℤ),
          (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
    2 * (∑ p ∈ idxX k₁ 0 M, ∑ q ∈ idxY k₁ 0,
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    (∑ p ∈ idxX k₁ 0 M, ∑ q ∈ (idxX k₁ 0 M).filter (fun q ↦ q ≠ p),
          (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
    2 * (∑ p ∈ idxX1 k₁ 0, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) ≤
      ((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) * T.ncard := by
  by_cases hT0 : T.ncard = 0
  · have hTe : T = ∅ := (Set.ncard_eq_zero h.finite_set).mp hT0
    simp [hTe, pairPowerSet_def, powerSet_def, psi_def]
  · exact (sum_inter_idxX_zero_lt_of_pos h hk3 hM hM_hi (Nat.pos_of_ne_zero hT0)).le

end CommGroup

end IsBallTilingSet

/-! ### 2. Denominator `A` and numerators `B` for Theorem 1.3 -/

section Bounds

/-- The leading quadratic coefficient `A(k₁, k₂, M) = k₁ + (4M - 1)k₂` in Theorem 1.3
(`\label{mainthm1}`, `L94, 972`). -/
noncomputable def generalBoundDenom (k₁ k₂ M : ℕ) : ℝ :=
  (k₁ : ℝ) + (4 * (M : ℝ) - 1) * (k₂ : ℝ)

theorem generalBoundDenom_def (k₁ k₂ M : ℕ) :
    generalBoundDenom k₁ k₂ M = (k₁ : ℝ) + (4 * (M : ℝ) - 1) * (k₂ : ℝ) := by
  rfl

/-- Exact literal linear coefficient `B(k₁, k₂, M, p)` in Theorem 1.3
(`\label{mainthm1}`, `L95, 973`). -/
noncomputable def generalBoundNumPaper (k₁ k₂ M p : ℕ) : ℝ :=
  (4 * (M : ℝ) + 8 * (k₁ : ℝ) + 3 * Real.sqrt p) * ((k₁ - k₂ : ℕ) : ℝ) +
    2 * (k₂ : ℝ) * ((k₂ : ℝ) + 1) +
    2 * ((k₁ - k₂ : ℕ) : ℝ) ^ 2 * (((k₁ - k₂ : ℕ) : ℝ) + 1) +
    (3 + 2 * (k₂ : ℝ)) * (M : ℝ) * ((M : ℝ) + 1)

theorem generalBoundNumPaper_def (k₁ k₂ M p : ℕ) :
    generalBoundNumPaper k₁ k₂ M p =
      (4 * (M : ℝ) + 8 * (k₁ : ℝ) + 3 * Real.sqrt p) * ((k₁ - k₂ : ℕ) : ℝ) +
        2 * (k₂ : ℝ) * ((k₂ : ℝ) + 1) +
        2 * ((k₁ - k₂ : ℕ) : ℝ) ^ 2 * (((k₁ - k₂ : ℕ) : ℝ) + 1) +
        (3 + 2 * (k₂ : ℝ)) * (M : ℝ) * ((M : ℝ) + 1) := by
  rfl

/-- Repaired linear coefficient `B(k₁, k₂, M, p)` for the general `k₂ ≥ 0` asymptotic non-existence
bound in Theorem 1.3. -/
noncomputable def generalBoundNum (k₁ k₂ M p : ℕ) : ℝ :=
  (6 * (M : ℝ) + 10 * (k₂ : ℝ) + 8 * (k₁ : ℝ) + 3 * Real.sqrt p) * ((k₁ - k₂ : ℕ) : ℝ) +
    2 * (k₂ : ℝ) * ((k₂ : ℝ) + 1) +
    4 * ((k₂ - (k₁ - k₂) : ℕ) : ℝ) * (((k₂ - (k₁ - k₂) : ℕ) : ℝ) + 1) +
    2 * ((k₁ - k₂ : ℕ) : ℝ) ^ 2 * (((k₁ - k₂ : ℕ) : ℝ) + 1) +
    15 * (k₂ : ℝ) * (M : ℝ) * ((M : ℝ) + 1)

theorem generalBoundNum_def (k₁ k₂ M p : ℕ) :
    generalBoundNum k₁ k₂ M p =
      (6 * (M : ℝ) + 10 * (k₂ : ℝ) + 8 * (k₁ : ℝ) + 3 * Real.sqrt p) * ((k₁ - k₂ : ℕ) : ℝ) +
        2 * (k₂ : ℝ) * ((k₂ : ℝ) + 1) +
        4 * ((k₂ - (k₁ - k₂) : ℕ) : ℝ) * (((k₂ - (k₁ - k₂) : ℕ) : ℝ) + 1) +
        2 * ((k₁ - k₂ : ℕ) : ℝ) ^ 2 * (((k₁ - k₂ : ℕ) : ℝ) + 1) +
        15 * (k₂ : ℝ) * (M : ℝ) * ((M : ℝ) + 1) := by
  rfl

/-- Tighter numerator `B₀(k₁, M, p)` matching `generalBoundNumPaper` when `k₂ = 0`. -/
noncomputable def generalBoundNumZero (k₁ M p : ℕ) : ℝ :=
  (4 * (M : ℝ) + 8 * (k₁ : ℝ) + 3 * Real.sqrt p) * (k₁ : ℝ) +
    2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1) + 3 * (M : ℝ) * ((M : ℝ) + 1)

theorem generalBoundNumZero_def (k₁ M p : ℕ) :
    generalBoundNumZero k₁ M p =
      (4 * (M : ℝ) + 8 * (k₁ : ℝ) + 3 * Real.sqrt p) * (k₁ : ℝ) +
        2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1) + 3 * (M : ℝ) * ((M : ℝ) + 1) := by
  rfl

private theorem generalBoundDenom_pos {k₁ k₂ M : ℕ} (hk : k₂ < k₁) (hM : 1 ≤ M) :
    0 < generalBoundDenom k₁ k₂ M := by
  rw [generalBoundDenom_def]
  have hk' : (k₂ : ℝ) < (k₁ : ℝ) := Nat.cast_lt.mpr hk
  have hM' : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hk2_nn : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
  nlinarith only [hk', hM', hk2_nn]

private theorem maxFiberCard_real_le {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁) (hk3 : 3 ≤ k₁ + k₂)
    (hcomp : ¬ (k₁ + k₂ + 1).Prime) :
    (maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) : ℝ) ≤
      3 * Real.sqrt ((k₁ + k₂ + 1).minFac : ℝ) := by
  have hm_cast : ((k₁ : ℤ) + (k₂ : ℤ) + 1) = ((k₁ + k₂ + 1 : ℕ) : ℤ) := by omega
  rw [hm_cast]
  have hfib := IsBallTilingSet.maxFiberCard_le h hk hcomp
  dsimp only at hfib
  set p := (k₁ + k₂ + 1).minFac
  set C := maxFiberCard T ((k₁ + k₂ + 1 : ℕ) : ℤ)
  have h2_le_p : 2 ≤ p := (Nat.minFac_prime (by omega : k₁ + k₂ + 1 ≠ 1)).two_le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2_le_p
  have hsqrt2 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (4 : ℝ) ^ 2 = 16 := by norm_num
      _ ≤ 18 := by norm_num
      _ = (3 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt_p : 3 * Real.sqrt 2 ≤ 3 * Real.sqrt (p : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp_real) (by norm_num)
  rcases eq_or_lt_of_le hk3 with h3 | h4
  · have hC4 : (C : ℝ) ≤ 4 := by exact_mod_cast hfib.1 h3.symm
    exact hC4.trans (hsqrt2.trans hsqrt_p)
  · have hk5 : 5 ≤ k₁ + k₂ := by
      by_contra hlt
      have hk4 : k₁ + k₂ = 4 := by omega
      have hpr5 : (k₁ + k₂ + 1).Prime := by rw [hk4]; decide
      exact hcomp hpr5
    rcases lt_trichotomy p 2 with hp_lt | hp2 | hp_gt
    · omega
    · have hC3 : (C : ℝ) ≤ 3 := by exact_mod_cast hfib.2.1 ⟨hk5, hp2⟩
      exact hC3.trans ((by norm_num : (3 : ℝ) ≤ 4).trans (hsqrt2.trans hsqrt_p))
    · exact (hfib.2.2 ⟨hk5, hp_gt⟩).1

/-! ### 3. General asymptotic non-existence theorem (`Theorem 1.3`) and Corollary 1.4 -/

private theorem sum_pairPowerSet_idxX_upper_nat {k₁ k₂ M : ℕ} {G : Type*} [CommGroup G]
    {T : Set G} (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁) (hM : M ≤ k₁ - k₂) :
    2 * ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard ≤
      (k₁ - k₂) ^ 2 * (T.ncard ^ 2 - T.ncard) +
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
            (pairPowerSet T p.1 p.2 ∩ powerSet T u).ncard) +
      2 * (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ idxY k₁ k₂,
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) +
      (∑ p ∈ idxX k₁ k₂ M, ∑ q ∈ (idxX k₁ k₂ M).filter (fun q ↦ q ≠ p),
            (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) := by
  have hG := h.finite_group
  have hbonf := two_mul_sum_ncard_le_biUnion_add_inter (idxX k₁ k₂ M)
    (fun p : ℤ × ℤ ↦ pairPowerSet T p.1 p.2)
  have hpart := IsBallTilingSet.ncard_biUnion_idxX_le h hk hM
  omega

private theorem two_mul_ncard_idxX_lower_add_diag {k₁ k₂ M : ℕ} {G : Type*} [CommGroup G]
    {T : Set G} (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) (hM : M ≤ k₁ - k₂) :
    ((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂) * (T.ncard ^ 2 - T.ncard) ≤
      2 * ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard +
        (k₁ - k₂) * ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) +
        2 * ∑ p ∈ idxX1 k₁ k₂, (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2 := by
  have hla := IsBallTilingSet.sum_ncard_pairPowerSet_idxX_ge h hk hM
  have hmul := Nat.mul_le_mul_left 2 hla
  have h2_div : 2 * ((k₁ - k₂ + 1) * (k₁ - k₂) / 2) = (k₁ - k₂ + 1) * (k₁ - k₂) := by
    rw [Nat.mul_comm (k₁ - k₂ + 1) (k₁ - k₂), two_mul_half_mul_succ, Nat.mul_comm]
  have h2_fib : 2 * ((k₁ - k₂) * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2)) ≤
      (k₁ - k₂) * ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) := by
    calc 2 * ((k₁ - k₂) * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2))
        = (k₁ - k₂) * (2 * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2)) := by
            ring
      _ ≤ (k₁ - k₂) * ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) :=
          Nat.mul_le_mul_left _ (Nat.mul_div_le _ 2)
  have hLHS : ((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂) * (T.ncard ^ 2 - T.ncard) =
      2 * (((k₁ - k₂ + 1) * (k₁ - k₂) / 2 + 2 * M * k₂) * (T.ncard ^ 2 - T.ncard)) := by
    calc ((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂) * (T.ncard ^ 2 - T.ncard)
        = (2 * ((k₁ - k₂ + 1) * (k₁ - k₂) / 2) + 2 * (2 * M * k₂)) *
            (T.ncard ^ 2 - T.ncard) := by rw [h2_div]; ring
      _ = 2 * (((k₁ - k₂ + 1) * (k₁ - k₂) / 2 + 2 * M * k₂) * (T.ncard ^ 2 - T.ncard)) := by
          ring
  rw [hLHS]
  calc 2 * (((k₁ - k₂ + 1) * (k₁ - k₂) / 2 + 2 * M * k₂) * (T.ncard ^ 2 - T.ncard))
      ≤ 2 * (∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard +
          (k₁ - k₂) * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2) +
          ∑ p ∈ idxX1 k₁ k₂,
            (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2) := hmul
    _ = 2 * ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard +
          2 * ((k₁ - k₂) * (((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2)) +
          2 * ∑ p ∈ idxX1 k₁ k₂,
            (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2 := by ring
    _ ≤ _ := by omega

private theorem sq_sub_nat_cast {n : ℕ} (hn : 1 ≤ n) :
    ((n ^ 2 - n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [sq_sub_self_eq_mul_pred, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

private theorem isBallTilingSet_general_contradiction {k₁ k₂ M : ℕ} {G : Type*} [CommGroup G]
    {T : Set G} (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁) (hk3 : 3 ≤ k₁ + k₂)
    (hM : 1 ≤ M) (hM_hi : M ≤ k₁ - k₂)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + M), ¬ m.Prime)
    (hT_ge : generalBoundNum k₁ k₂ M (k₁ + k₂ + 1).minFac / generalBoundDenom k₁ k₂ M + 1 ≤
      (T.ncard : ℝ)) :
    False := by
  have hcomp0 : ¬ (k₁ + k₂ + 1).Prime :=
    hcomp (k₁ + k₂ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  set p := (k₁ + k₂ + 1).minFac
  set C := maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1)
  have hA_pos : 0 < generalBoundDenom k₁ k₂ M := generalBoundDenom_pos hk hM
  have hB_nn : 0 ≤ generalBoundNum k₁ k₂ M p := by
    rw [generalBoundNum_def]; positivity
  have hT_gt1 : (1 : ℝ) ≤ (T.ncard : ℝ) := by
    have hdiv_nn : 0 ≤ generalBoundNum k₁ k₂ M p / generalBoundDenom k₁ k₂ M :=
      div_nonneg hB_nn hA_pos.le
    linarith only [hT_ge, hdiv_nn]
  have hT_pos : 1 ≤ T.ncard := by exact_mod_cast hT_gt1
  have hlo := two_mul_ncard_idxX_lower_add_diag h hk.le hM_hi
  have hup := sum_pairPowerSet_idxX_upper_nat h hk hM_hi
  have hstrict := IsBallTilingSet.sum_inter_idxX_all_lt_of_pos h hk hk3 hM hM_hi hcomp hT_pos
  have hC_real : (C : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := maxFiberCard_real_le h hk hk3 hcomp0
  have hfib_real :
      (((k₁ - k₂) * ((C - 1) * T.ncard) : ℕ) : ℝ) ≤
        3 * Real.sqrt (p : ℝ) * ((k₁ - k₂ : ℕ) : ℝ) * (T.ncard : ℝ) := by
    have hCm1 : ((C - 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (Nat.sub_le C 1)
    have hC_le : ((C - 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := hCm1.trans hC_real
    push_cast
    have hk_nn : (0 : ℝ) ≤ ((k₁ - k₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hT_nn : (0 : ℝ) ≤ (T.ncard : ℝ) := Nat.cast_nonneg _
    calc ((k₁ - k₂ : ℕ) : ℝ) * (((C - 1 : ℕ) : ℝ) * (T.ncard : ℝ))
        ≤ ((k₁ - k₂ : ℕ) : ℝ) * (3 * Real.sqrt (p : ℝ) * (T.ncard : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le hT_nn) hk_nn
      _ = 3 * Real.sqrt (p : ℝ) * ((k₁ - k₂ : ℕ) : ℝ) * (T.ncard : ℝ) := by ring
  have hquad_nat :
      ((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂ - (k₁ - k₂) ^ 2) * (T.ncard ^ 2 - T.ncard) <
        ((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
          4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
          2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard +
        (k₁ - k₂) * ((C - 1) * T.ncard) := by
    have hcoef_le : (k₁ - k₂) ^ 2 ≤ (k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂ := by nlinarith only
    have hlt_add :
        ((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂) * (T.ncard ^ 2 - T.ncard) <
          (k₁ - k₂) ^ 2 * (T.ncard ^ 2 - T.ncard) +
            (((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
              4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
              2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard +
            (k₁ - k₂) * ((C - 1) * T.ncard)) := by
      have h12 : ((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂) * (T.ncard ^ 2 - T.ncard) ≤
          2 * ∑ p ∈ idxX k₁ k₂ M, (pairPowerSet T p.1 p.2).ncard +
            (k₁ - k₂) * ((C - 1) * T.ncard) +
            2 * ∑ p ∈ idxX1 k₁ k₂,
              (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2 := hlo
      omega
    rw [Nat.sub_mul]
    exact Nat.sub_lt_left_of_lt_add (Nat.mul_le_mul_right _ hcoef_le) hlt_add
  -- Eq `(9)` (`L962`)
  have hquad_real :
      generalBoundDenom k₁ k₂ M * (T.ncard : ℝ) * ((T.ncard : ℝ) - 1) <
        generalBoundNum k₁ k₂ M p * (T.ncard : ℝ) := by
    have hk_sub : ((k₁ - k₂ : ℕ) : ℝ) = (k₁ : ℝ) - (k₂ : ℝ) := Nat.cast_sub hk.le
    have hA_eq :
        ((((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂ - (k₁ - k₂) ^ 2 : ℕ) : ℝ)) =
          generalBoundDenom k₁ k₂ M := by
      have hcoef_le : (k₁ - k₂) ^ 2 ≤ (k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂ := by nlinarith only
      rw [Nat.cast_sub hcoef_le]
      push_cast
      rw [hk_sub, generalBoundDenom_def]
      ring
    have hqr : (((((k₁ - k₂ + 1) * (k₁ - k₂) + 4 * M * k₂ - (k₁ - k₂) ^ 2) *
          (T.ncard ^ 2 - T.ncard) : ℕ) : ℝ)) <
        (((((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
          4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
          2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard +
          (k₁ - k₂) * ((C - 1) * T.ncard) : ℕ) : ℝ)) := by
      exact_mod_cast hquad_nat
    rw [Nat.cast_mul, hA_eq, sq_sub_nat_cast hT_pos] at hqr
    have hrhs_le :
        (((((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
          4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
          2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard +
          (k₁ - k₂) * ((C - 1) * T.ncard) : ℕ) : ℝ)) ≤
        generalBoundNum k₁ k₂ M p * (T.ncard : ℝ) := by
      have hsum_cast :
          (((((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
            4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
            2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard : ℕ) : ℝ)) +
          (((k₁ - k₂) * ((C - 1) * T.ncard) : ℕ) : ℝ) ≤
          generalBoundNum k₁ k₂ M p * (T.ncard : ℝ) := by
        calc _ ≤ (((((6 * M + 10 * k₂ + 8 * k₁) * (k₁ - k₂) + 2 * k₂ * (k₂ + 1) +
                4 * (k₂ - (k₁ - k₂)) * (k₂ - (k₁ - k₂) + 1) +
                2 * (k₁ - k₂) ^ 2 * (k₁ - k₂ + 1) + 15 * k₂ * M * (M + 1)) * T.ncard : ℕ) : ℝ)) +
              3 * Real.sqrt (p : ℝ) * ((k₁ - k₂ : ℕ) : ℝ) * (T.ncard : ℝ) :=
            add_le_add le_rfl hfib_real
          _ = generalBoundNum k₁ k₂ M p * (T.ncard : ℝ) := by
            push_cast
            rw [generalBoundNum_def]
            ring
      simpa [Nat.cast_add] using hsum_cast
    linarith only [hqr, hrhs_le,
      mul_assoc (generalBoundDenom k₁ k₂ M) (T.ncard : ℝ) ((T.ncard : ℝ) - 1)]
  have hT_real_pos : (0 : ℝ) < (T.ncard : ℝ) := by exact_mod_cast hT_pos
  have hdiv_lt : generalBoundDenom k₁ k₂ M * ((T.ncard : ℝ) - 1) < generalBoundNum k₁ k₂ M p := by
    nlinarith only [hquad_real, hT_real_pos]
  have hge_mul : generalBoundNum k₁ k₂ M p ≤ generalBoundDenom k₁ k₂ M * ((T.ncard : ℝ) - 1) := by
    have hsub : generalBoundNum k₁ k₂ M p / generalBoundDenom k₁ k₂ M ≤ (T.ncard : ℝ) - 1 := by
      linarith only [hT_ge]
    exact (div_le_iff₀' hA_pos).mp hsub
  linarith only [hdiv_lt, hge_mul]

private theorem isBallTilingSet_general_zero_tight_contradiction {k₁ : ℕ} {G : Type*}
    [CommGroup G] {T : Set G} (h : IsBallTilingSet k₁ 0 T) (hk3 : 3 ≤ k₁)
    (hcomp : ¬ (k₁ + 1).Prime)
    (hT_ge : ((8 * (k₁ : ℝ) + 3 * Real.sqrt ((k₁ + 1).minFac : ℝ)) * (k₁ : ℝ) +
      2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1)) / (k₁ : ℝ) + 1 ≤ (T.ncard : ℝ)) :
    False := by
  set p := (k₁ + 1).minFac
  set C := maxFiberCard T ((k₁ : ℤ) + 1)
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hnum_nn :
      0 ≤ (8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
        2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1) := by positivity
  have hT_gt1 : (1 : ℝ) ≤ (T.ncard : ℝ) := by
    have hdiv_nn := div_nonneg hnum_nn hk1_pos.le
    linarith only [hT_ge, hdiv_nn]
  have hT_pos : 1 ≤ T.ncard := by exact_mod_cast hT_gt1
  have hlo := two_mul_ncard_idxX_lower_add_diag h (by omega : 0 ≤ k₁) (by omega : 1 ≤ k₁ - 0)
  have hup := sum_pairPowerSet_idxX_upper_nat h (by omega : 0 < k₁) (by omega : 1 ≤ k₁ - 0)
  have hstrict := IsBallTilingSet.sum_inter_idxX_zero_tight_lt_of_pos h hk3 hT_pos
  have hC_real : (C : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    simpa [C, Nat.cast_zero, add_zero] using
      maxFiberCard_real_le h (by omega : 0 < k₁) (by omega) hcomp
  have hfib_real :
      ((k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ) ≤
        3 * Real.sqrt (p : ℝ) * (k₁ : ℝ) * (T.ncard : ℝ) := by
    have hCm1 : ((C - 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (Nat.sub_le C 1)
    have hC_le : ((C - 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := hCm1.trans hC_real
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
    have hT_nn : (0 : ℝ) ≤ (T.ncard : ℝ) := Nat.cast_nonneg T.ncard
    calc (k₁ : ℝ) * (((C - 1 : ℕ) : ℝ) * (T.ncard : ℝ))
        ≤ (k₁ : ℝ) * (3 * Real.sqrt (p : ℝ) * (T.ncard : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le hT_nn) hk_nn
      _ = 3 * Real.sqrt (p : ℝ) * (k₁ : ℝ) * (T.ncard : ℝ) := by ring
  simp only [Nat.sub_zero, Nat.cast_zero, neg_zero, mul_zero, add_zero] at hlo hup
  have hquad_nat :
      ((k₁ + 1) * k₁ - k₁ ^ 2) * (T.ncard ^ 2 - T.ncard) <
        (8 * k₁ ^ 2 + 2 * k₁ ^ 2 * (k₁ + 1)) * T.ncard + k₁ * ((C - 1) * T.ncard) := by
    have hcoef_le : k₁ ^ 2 ≤ (k₁ + 1) * k₁ := by nlinarith only
    have hlt_add :
        ((k₁ + 1) * k₁) * (T.ncard ^ 2 - T.ncard) <
          k₁ ^ 2 * (T.ncard ^ 2 - T.ncard) +
            ((8 * k₁ ^ 2 + 2 * k₁ ^ 2 * (k₁ + 1)) * T.ncard + k₁ * ((C - 1) * T.ncard)) := by
      have h12 : ((k₁ + 1) * k₁) * (T.ncard ^ 2 - T.ncard) ≤
          2 * ∑ p ∈ idxX k₁ 0 1, (pairPowerSet T p.1 p.2).ncard +
            k₁ * ((C - 1) * T.ncard) +
            2 * ∑ p ∈ idxX1 k₁ 0,
              (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2 := hlo
      omega
    rw [Nat.sub_mul]
    exact Nat.sub_lt_left_of_lt_add (Nat.mul_le_mul_right _ hcoef_le) hlt_add
  -- Eq `(9)` (`L962`) in the `k₂ = 0` regime
  have hquad_real :
      (k₁ : ℝ) * (T.ncard : ℝ) * ((T.ncard : ℝ) - 1) <
        ((8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
          2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1)) * (T.ncard : ℝ) := by
    have hA_eq : ((((k₁ + 1) * k₁ - k₁ ^ 2 : ℕ) : ℝ)) = (k₁ : ℝ) := by
      have hcoef_le : k₁ ^ 2 ≤ (k₁ + 1) * k₁ := by nlinarith only
      rw [Nat.cast_sub hcoef_le]
      push_cast
      ring
    have hqr : (((((k₁ + 1) * k₁ - k₁ ^ 2) * (T.ncard ^ 2 - T.ncard) : ℕ) : ℝ)) <
        ((((8 * k₁ ^ 2 + 2 * k₁ ^ 2 * (k₁ + 1)) * T.ncard +
          k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ)) := by
      exact_mod_cast hquad_nat
    rw [Nat.cast_mul, hA_eq, sq_sub_nat_cast hT_pos] at hqr
    have hrhs_le :
        ((((8 * k₁ ^ 2 + 2 * k₁ ^ 2 * (k₁ + 1)) * T.ncard +
          k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ)) ≤
        ((8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
          2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1)) * (T.ncard : ℝ) := by
      have hsum_cast :
          ((((8 * k₁ ^ 2 + 2 * k₁ ^ 2 * (k₁ + 1)) * T.ncard : ℕ) : ℝ)) +
          ((k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ) ≤
          ((8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
            2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1)) * (T.ncard : ℝ) := by
        calc _ ≤ ((((8 * k₁ ^ 2 + 2 * k₁ ^ 2 * (k₁ + 1)) * T.ncard : ℕ) : ℝ)) +
              3 * Real.sqrt (p : ℝ) * (k₁ : ℝ) * (T.ncard : ℝ) :=
            add_le_add le_rfl hfib_real
          _ = ((8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
                2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1)) * (T.ncard : ℝ) := by
            push_cast
            ring
      simpa [Nat.cast_add] using hsum_cast
    linarith only [hqr, hrhs_le, mul_assoc (k₁ : ℝ) (T.ncard : ℝ) ((T.ncard : ℝ) - 1)]
  have hT_real_pos : (0 : ℝ) < (T.ncard : ℝ) := by exact_mod_cast hT_pos
  have hdiv_lt : (k₁ : ℝ) * ((T.ncard : ℝ) - 1) <
      (8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
        2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1) := by
    nlinarith only [hquad_real, hT_real_pos]
  have hge_mul :
      (8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
        2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1) ≤ (k₁ : ℝ) * ((T.ncard : ℝ) - 1) := by
    have hsub :
        ((8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) +
          2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1)) / (k₁ : ℝ) ≤ (T.ncard : ℝ) - 1 := by
      linarith only [hT_ge]
    exact (div_le_iff₀' hk1_pos).mp hsub
  linarith only [hdiv_lt, hge_mul]

private theorem isBallTilingSet_general_zero_contradiction {k₁ M : ℕ} {G : Type*} [CommGroup G]
    {T : Set G} (h : IsBallTilingSet k₁ 0 T) (hk3 : 3 ≤ k₁) (hM : 1 ≤ M) (hM_hi : M ≤ k₁)
    (hcomp : ¬ (k₁ + 1).Prime)
    (hT_ge : generalBoundNumZero k₁ M (k₁ + 1).minFac / generalBoundDenom k₁ 0 M + 1 ≤
      (T.ncard : ℝ)) :
    False := by
  set p := (k₁ + 1).minFac
  set C := maxFiberCard T ((k₁ : ℤ) + 1)
  have hA_pos : 0 < generalBoundDenom k₁ 0 M := generalBoundDenom_pos (by omega) hM
  have hB_nn : 0 ≤ generalBoundNumZero k₁ M p := by
    rw [generalBoundNumZero_def]; positivity
  have hT_gt1 : (1 : ℝ) ≤ (T.ncard : ℝ) := by
    have hdiv_nn : 0 ≤ generalBoundNumZero k₁ M p / generalBoundDenom k₁ 0 M :=
      div_nonneg hB_nn hA_pos.le
    linarith only [hT_ge, hdiv_nn]
  have hT_pos : 1 ≤ T.ncard := by exact_mod_cast hT_gt1
  have hlo := two_mul_ncard_idxX_lower_add_diag h (by omega : 0 ≤ k₁) (by simpa using hM_hi)
  have hup := sum_pairPowerSet_idxX_upper_nat h (by omega : 0 < k₁) (by simpa using hM_hi)
  have hstrict := IsBallTilingSet.sum_inter_idxX_zero_lt_of_pos h hk3 hM hM_hi hT_pos
  have hC_real : (C : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    simpa [C, Nat.cast_zero, add_zero] using
      maxFiberCard_real_le h (by omega : 0 < k₁) (by omega) hcomp
  have hfib_real :
      ((k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ) ≤
        3 * Real.sqrt (p : ℝ) * (k₁ : ℝ) * (T.ncard : ℝ) := by
    have hCm1 : ((C - 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (Nat.sub_le C 1)
    have hC_le : ((C - 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := hCm1.trans hC_real
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
    have hT_nn : (0 : ℝ) ≤ (T.ncard : ℝ) := Nat.cast_nonneg T.ncard
    calc (k₁ : ℝ) * (((C - 1 : ℕ) : ℝ) * (T.ncard : ℝ))
        ≤ (k₁ : ℝ) * (3 * Real.sqrt (p : ℝ) * (T.ncard : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le hT_nn) hk_nn
      _ = 3 * Real.sqrt (p : ℝ) * (k₁ : ℝ) * (T.ncard : ℝ) := by ring
  simp only [Nat.sub_zero, Nat.cast_zero, neg_zero, mul_zero, add_zero] at hlo hup
  have hquad_nat :
      ((k₁ + 1) * k₁ - k₁ ^ 2) * (T.ncard ^ 2 - T.ncard) <
        ((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) * T.ncard +
          k₁ * ((C - 1) * T.ncard) := by
    have hcoef_le : k₁ ^ 2 ≤ (k₁ + 1) * k₁ := by nlinarith only
    have hlt_add :
        ((k₁ + 1) * k₁) * (T.ncard ^ 2 - T.ncard) <
          k₁ ^ 2 * (T.ncard ^ 2 - T.ncard) +
            (((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) * T.ncard +
              k₁ * ((C - 1) * T.ncard)) := by
      have h12 : ((k₁ + 1) * k₁) * (T.ncard ^ 2 - T.ncard) ≤
          2 * ∑ p ∈ idxX k₁ 0 M, (pairPowerSet T p.1 p.2).ncard +
            k₁ * ((C - 1) * T.ncard) +
            2 * ∑ p ∈ idxX1 k₁ 0,
              (if -p.1 = p.2 then 2 else 1) * psi T (p.2 - p.1) (-p.1) p.2 := hlo
      omega
    rw [Nat.sub_mul]
    exact Nat.sub_lt_left_of_lt_add (Nat.mul_le_mul_right _ hcoef_le) hlt_add
  have hquad_real :
      generalBoundDenom k₁ 0 M * (T.ncard : ℝ) * ((T.ncard : ℝ) - 1) <
        generalBoundNumZero k₁ M p * (T.ncard : ℝ) := by
    have hA_eq : ((((k₁ + 1) * k₁ - k₁ ^ 2 : ℕ) : ℝ)) = generalBoundDenom k₁ 0 M := by
      have hcoef_le : k₁ ^ 2 ≤ (k₁ + 1) * k₁ := by nlinarith only
      rw [Nat.cast_sub hcoef_le]
      push_cast
      rw [generalBoundDenom_def]
      ring
    have hqr : (((((k₁ + 1) * k₁ - k₁ ^ 2) * (T.ncard ^ 2 - T.ncard) : ℕ) : ℝ)) <
        (((((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) * T.ncard +
          k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ)) := by
      exact_mod_cast hquad_nat
    rw [Nat.cast_mul, hA_eq, sq_sub_nat_cast hT_pos] at hqr
    have hrhs_le :
        (((((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) * T.ncard +
          k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ)) ≤
        generalBoundNumZero k₁ M p * (T.ncard : ℝ) := by
      have hsum_cast :
          (((((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) *
            T.ncard : ℕ) : ℝ)) +
          ((k₁ * ((C - 1) * T.ncard) : ℕ) : ℝ) ≤
          generalBoundNumZero k₁ M p * (T.ncard : ℝ) := by
        calc _ ≤ (((((4 * M + 8 * k₁) * k₁ + 2 * k₁ ^ 2 * (k₁ + 1) + 3 * M * (M + 1)) *
                T.ncard : ℕ) : ℝ)) +
              3 * Real.sqrt (p : ℝ) * (k₁ : ℝ) * (T.ncard : ℝ) :=
            add_le_add le_rfl hfib_real
          _ = generalBoundNumZero k₁ M p * (T.ncard : ℝ) := by
            push_cast
            rw [generalBoundNumZero_def]
            ring
      simpa [Nat.cast_add] using hsum_cast
    linarith only [hqr, hrhs_le,
      mul_assoc (generalBoundDenom k₁ 0 M) (T.ncard : ℝ) ((T.ncard : ℝ) - 1)]
  have hT_real_pos : (0 : ℝ) < (T.ncard : ℝ) := by exact_mod_cast hT_pos
  have hdiv_lt : generalBoundDenom k₁ 0 M * ((T.ncard : ℝ) - 1) < generalBoundNumZero k₁ M p := by
    nlinarith only [hquad_real, hT_real_pos]
  have hge_mul : generalBoundNumZero k₁ M p ≤ generalBoundDenom k₁ 0 M * ((T.ncard : ℝ) - 1) := by
    have hsub : generalBoundNumZero k₁ M p / generalBoundDenom k₁ 0 M ≤ (T.ncard : ℝ) - 1 := by
      linarith only [hT_ge]
    exact (div_le_iff₀' hA_pos).mp hsub
  linarith only [hdiv_lt, hge_mul]

/-- General asymptotic non-existence theorem (`Theorem 1.3`, Section 5
ratio form at `L975` from Eq `(9)` at `L962`): if `k₁ > k₂ ≥ 0`, `k₁ + k₂ ≥ 3`, `M ≥ 1`
(`M ≤ k₁ - k₂`), all integers in `[k₁ + k₂ + 1, k₁ + k₂ + M]` are composite, `p` is the
smallest prime factor of `k₁ + k₂ + 1`, and `n ≥ B / A + 1`, then no lattice tiling of `ℤⁿ` by
`𝓑(n, 2, k₁, k₂)` exists. -/
theorem not_hasLatticeTiling_of_composite_interval_ratio
    {n k₁ k₂ M : ℕ} (hk : k₂ < k₁) (hk3 : 3 ≤ k₁ + k₂) (hM : 1 ≤ M) (hM_hi : M ≤ k₁ - k₂)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + M), ¬ m.Prime)
    (hn : generalBoundNum k₁ k₂ M (k₁ + k₂ + 1).minFac / generalBoundDenom k₁ k₂ M + 1 ≤
      (n : ℝ)) :
    ¬ HasLatticeTiling (errorBall n 2 k₁ k₂) := by
  intro ht
  rw [hasLatticeTiling_errorBall_two_iff_isBallTilingSet (by omega : 0 < k₁ + k₂)] at ht
  obtain ⟨G, _, _, T, hcard, hT⟩ := ht
  exact isBallTilingSet_general_contradiction hT hk hk3 hM hM_hi hcomp (hcard ▸ hn)

/-- Sharper `k₂ = 0` ratio form of Theorem 1.3 using `generalBoundNumZero`. -/
theorem not_hasLatticeTiling_zero_of_composite_interval_ratio
    {n k₁ M : ℕ} (hk3 : 3 ≤ k₁) (hM : 1 ≤ M) (hM_hi : M ≤ k₁)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + 1) (k₁ + M), ¬ m.Prime)
    (hn : generalBoundNumZero k₁ M (k₁ + 1).minFac / generalBoundDenom k₁ 0 M + 1 ≤ (n : ℝ)) :
    ¬ HasLatticeTiling (errorBall n 2 k₁ 0) := by
  intro ht
  rw [hasLatticeTiling_errorBall_two_iff_isBallTilingSet (by omega : 0 < k₁ + 0)] at ht
  obtain ⟨G, _, _, T, hcard, hT⟩ := ht
  have hcomp0 : ¬ (k₁ + 1).Prime := hcomp (k₁ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  exact isBallTilingSet_general_zero_contradiction hT hk3 hM hM_hi hcomp0 (hcard ▸ hn)

/-- General asymptotic non-existence theorem (`Theorem 1.3`, repaired integer
floor form `n ≥ ⌊B / A⌋ + 2`): implies `n ≥ B / A + 1`. -/
theorem not_hasLatticeTiling_of_composite_interval
    {n k₁ k₂ M : ℕ} (hk : k₂ < k₁) (hk3 : 3 ≤ k₁ + k₂) (hM : 1 ≤ M) (hM_hi : M ≤ k₁ - k₂)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + M), ¬ m.Prime)
    (hn : ⌊generalBoundNum k₁ k₂ M (k₁ + k₂ + 1).minFac / generalBoundDenom k₁ k₂ M⌋ + 2 ≤
      (n : ℤ)) :
    ¬ HasLatticeTiling (errorBall n 2 k₁ k₂) := by
  refine not_hasLatticeTiling_of_composite_interval_ratio hk hk3 hM hM_hi hcomp ?_
  have hfl : generalBoundNum k₁ k₂ M (k₁ + k₂ + 1).minFac / generalBoundDenom k₁ k₂ M <
      (⌊generalBoundNum k₁ k₂ M (k₁ + k₂ + 1).minFac / generalBoundDenom k₁ k₂ M⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hn' : (⌊generalBoundNum k₁ k₂ M (k₁ + k₂ + 1).minFac / generalBoundDenom k₁ k₂ M⌋ : ℝ) +
      2 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith only [hfl, hn']

/-- Sharper `k₂ = 0` integer floor form of Theorem 1.3. -/
theorem not_hasLatticeTiling_zero_of_composite_interval
    {n k₁ M : ℕ} (hk3 : 3 ≤ k₁) (hM : 1 ≤ M) (hM_hi : M ≤ k₁)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + 1) (k₁ + M), ¬ m.Prime)
    (hn : ⌊generalBoundNumZero k₁ M (k₁ + 1).minFac / generalBoundDenom k₁ 0 M⌋ + 2 ≤
      (n : ℤ)) :
    ¬ HasLatticeTiling (errorBall n 2 k₁ 0) := by
  refine not_hasLatticeTiling_zero_of_composite_interval_ratio hk3 hM hM_hi hcomp ?_
  have hfl : generalBoundNumZero k₁ M (k₁ + 1).minFac / generalBoundDenom k₁ 0 M <
      (⌊generalBoundNumZero k₁ M (k₁ + 1).minFac / generalBoundDenom k₁ 0 M⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hn' : (⌊generalBoundNumZero k₁ M (k₁ + 1).minFac / generalBoundDenom k₁ 0 M⌋ : ℝ) +
      2 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith only [hfl, hn']

/-- Literal `k₂ = 0` case of Theorem 1.3 (`\label{mainthm1}`, `L91–98`) with exact numerator
`generalBoundNumPaper`, exact floor threshold `⌊B / A⌋ + 1 ≤ n`, and no `M ≤ k₁` restriction. -/
theorem not_hasLatticeTiling_zero_of_composite_interval_literal
    {n k₁ M : ℕ} (hk3 : 3 ≤ k₁) (hM : 1 ≤ M)
    (hcomp : ∀ m ∈ Finset.Icc (k₁ + 1) (k₁ + M), ¬ m.Prime)
    (hn : ⌊generalBoundNumPaper k₁ 0 M (k₁ + 1).minFac /
      generalBoundDenom k₁ 0 M⌋ + 1 ≤ (n : ℤ)) :
    ¬ HasLatticeTiling (errorBall n 2 k₁ 0) := by
  intro ht
  rw [hasLatticeTiling_errorBall_two_iff_isBallTilingSet (by omega : 0 < k₁ + 0)] at ht
  obtain ⟨G, _, _, T, hcard, hT⟩ := ht
  have hcomp0 : ¬ (k₁ + 1).Prime := hcomp (k₁ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  set p := (k₁ + 1).minFac
  set B_tight : ℝ :=
    (8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * (k₁ : ℝ) + 2 * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + 1)
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hA_eq : generalBoundDenom k₁ 0 M = (k₁ : ℝ) := by
    rw [generalBoundDenom_def]; simp
  have hdiff_eq :
      generalBoundNumPaper k₁ 0 M p - B_tight =
        4 * (M : ℝ) * (k₁ : ℝ) + 3 * (M : ℝ) * ((M : ℝ) + 1) := by
    rw [generalBoundNumPaper_def]; dsimp only [B_tight]; simp; ring
  have hdiff_gt : (k₁ : ℝ) < generalBoundNumPaper k₁ 0 M p - B_tight := by
    have h4M : 4 * (k₁ : ℝ) + 6 ≤ 4 * (M : ℝ) * (k₁ : ℝ) + 3 * (M : ℝ) * ((M : ℝ) + 1) := by
      nlinarith only [hM_real, hk1_pos]
    linarith only [hk1_pos, hdiff_eq, h4M]
  have hdiv_lt : B_tight / (k₁ : ℝ) + 1 <
      generalBoundNumPaper k₁ 0 M p / generalBoundDenom k₁ 0 M := by
    have h1 : B_tight + (k₁ : ℝ) < generalBoundNumPaper k₁ 0 M p := by linarith only [hdiff_gt]
    have h2 := div_lt_div_of_pos_right h1 hk1_pos
    rw [add_div, div_self hk1_pos.ne'] at h2
    rwa [hA_eq]
  have hfl : generalBoundNumPaper k₁ 0 M p / generalBoundDenom k₁ 0 M <
      (⌊generalBoundNumPaper k₁ 0 M p / generalBoundDenom k₁ 0 M⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hn' : (⌊generalBoundNumPaper k₁ 0 M p / generalBoundDenom k₁ 0 M⌋ : ℝ) + 1 ≤
      (n : ℝ) := by exact_mod_cast hn
  have hT_ge : B_tight / (k₁ : ℝ) + 1 ≤ (T.ncard : ℝ) := by
    rw [hcard]; linarith only [hdiv_lt, hfl, hn']
  exact isBallTilingSet_general_zero_tight_contradiction hT hk3 hcomp0 hT_ge

/-- Literal `k₁ = k₂ + 1` case of Theorem 1.3 (`\label{mainthm1}`, `L91–98`) with exact
numerator `generalBoundNumPaper`, exact floor threshold `⌊B / A⌋ + 1 ≤ n`, and no
`M ≤ k₁ - k₂` restriction. -/
theorem not_hasLatticeTiling_succ_of_composite_interval_literal
    {n k₂ M : ℕ} (hk2 : 1 ≤ k₂) (hM : 1 ≤ M)
    (hcomp : ∀ m ∈ Finset.Icc (2 * k₂ + 2) (2 * k₂ + 1 + M), ¬ m.Prime)
    (hn : ⌊generalBoundNumPaper (k₂ + 1) k₂ M (2 * k₂ + 2).minFac /
      generalBoundDenom (k₂ + 1) k₂ M⌋ + 1 ≤ (n : ℤ)) :
    ¬ HasLatticeTiling (errorBall n 2 (k₂ + 1) k₂) := by
  set p := (2 * k₂ + 2).minFac
  have hA_pos : 0 < generalBoundDenom (k₂ + 1) k₂ M :=
    generalBoundDenom_pos (by omega) hM
  have hk2_real : (1 : ℝ) ≤ (k₂ : ℝ) := Nat.one_le_cast.mpr hk2
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hsqrt_nn : 0 ≤ 3 * Real.sqrt (p : ℝ) := by positivity
  have hdiff_eq :
      generalBoundNumPaper (k₂ + 1) k₂ M p - 2 * generalBoundDenom (k₂ + 1) k₂ M =
        2 * (k₂ : ℝ) ^ 2 + 10 * (k₂ : ℝ) + 10 + 3 * Real.sqrt (p : ℝ) +
          3 * (M : ℝ) ^ 2 + 7 * (M : ℝ) +
          2 * (k₂ : ℝ) * (M : ℝ) * ((M : ℝ) - 3) := by
    rw [generalBoundNumPaper_def, generalBoundDenom_def]
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
    ring
  have hdiff_pos :
      0 < 2 * (k₂ : ℝ) ^ 2 + 10 * (k₂ : ℝ) + 10 + 3 * Real.sqrt (p : ℝ) +
        3 * (M : ℝ) ^ 2 + 7 * (M : ℝ) + 2 * (k₂ : ℝ) * (M : ℝ) * ((M : ℝ) - 3) := by
    have hk2_sq : 0 ≤ (k₂ : ℝ) ^ 2 := sq_nonneg _
    rcases (show M = 1 ∨ M = 2 ∨ 3 ≤ M by omega) with rfl | rfl | hM3
    · simp only [Nat.cast_one]
      linarith only [hk2_real, hsqrt_nn, hk2_sq]
    · simp only [Nat.cast_ofNat]
      linarith only [hk2_real, hsqrt_nn, hk2_sq]
    · have hM3_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      have hM_sq : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
      have hprod_nn : 0 ≤ 2 * (k₂ : ℝ) * (M : ℝ) * ((M : ℝ) - 3) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hM3_real)
      linarith only [hk2_real, hM_real, hsqrt_nn, hk2_sq, hM_sq, hprod_nn]
  have h2A_lt_B :
      2 * generalBoundDenom (k₂ + 1) k₂ M < generalBoundNumPaper (k₂ + 1) k₂ M p := by
    linarith only [hdiff_eq, hdiff_pos]
  have h2_lt_div : ((2 : ℤ) : ℝ) <
      generalBoundNumPaper (k₂ + 1) k₂ M p / generalBoundDenom (k₂ + 1) k₂ M := by
    rw [lt_div_iff₀ hA_pos]
    norm_num
    exact h2A_lt_B
  have h2_le_floor : (2 : ℤ) ≤
      ⌊generalBoundNumPaper (k₂ + 1) k₂ M p / generalBoundDenom (k₂ + 1) k₂ M⌋ :=
    Int.le_floor.mpr h2_lt_div.le
  exact not_hasLatticeTiling_errorBall_succ (by omega) (by omega)

/-- Corollary 1.4 (`\label{coro1}`, `L101–105`): if `k₁ > k₂ ≥ 0`, `k₁ + k₂ ≥ 3`, `k₁ + k₂ + 1` is
composite, and `n ≥ 2 (k₁ - k₂)^2 + 12 (k₁ - k₂) + 2 k₂ + 8`, then no lattice tiling of `ℤⁿ` by
`𝓑(n, 2, k₁, k₂)` exists. -/
theorem not_hasLatticeTiling_of_composite_succ
    {n k₁ k₂ : ℕ} (hk : k₂ < k₁) (hk3 : 3 ≤ k₁ + k₂) (hcomp : ¬ (k₁ + k₂ + 1).Prime)
    (hn : 2 * (k₁ - k₂) ^ 2 + 12 * (k₁ - k₂) + 2 * k₂ + 8 ≤ n) :
    ¬ HasLatticeTiling (errorBall n 2 k₁ k₂) := by
  set p := (k₁ + k₂ + 1).minFac
  have hcomp_Icc : ∀ m ∈ Finset.Icc (k₁ + k₂ + 1) (k₁ + k₂ + 1), ¬ m.Prime := by
    intro m hm
    rw [Finset.Icc_self, Finset.mem_singleton] at hm
    exact hm ▸ hcomp
  have hp_sq : p ^ 2 ≤ k₁ + k₂ + 1 :=
    Nat.minFac_sq_le_self (by omega) hcomp
  have hp_le_k1 : p ≤ k₁ := by
    by_contra hgt
    have hp_lo : k₁ + 1 ≤ p := by omega
    have hk2_lt : k₂ + 1 ≤ k₁ := by omega
    have hsq : (k₁ + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo 2
    nlinarith only [hp_sq, hsq, hk2_lt, hk3]
  have hp_real : 3 * Real.sqrt (p : ℝ) ≤ 2 * (k₁ : ℝ) + 1 := by
    have hsq_p : 9 * (p : ℝ) ≤ (2 * (k₁ : ℝ) + 1) ^ 2 := by
      have hp_le' : (p : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr hp_le_k1
      have hk1_ge2 : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₁)
      nlinarith only [hp_le', hk1_ge2]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (3 * Real.sqrt (p : ℝ)) ^ 2 = 9 * (p : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; norm_num
      _ ≤ (2 * (k₁ : ℝ) + 1) ^ 2 := hsq_p
  refine not_hasLatticeTiling_of_composite_interval_ratio hk hk3 le_rfl (by omega) hcomp_Icc ?_
  have hA_pos : 0 < generalBoundDenom k₁ k₂ 1 := generalBoundDenom_pos hk le_rfl
  suffices hmul : generalBoundNum k₁ k₂ 1 p ≤
      generalBoundDenom k₁ k₂ 1 * ((n : ℝ) - 1) by
    have hdiv := (div_le_iff₀' hA_pos).mpr hmul
    linarith only [hdiv]
  have hn_real : 2 * ((k₁ - k₂ : ℕ) : ℝ) ^ 2 + 12 * ((k₁ - k₂ : ℕ) : ℝ) + 2 * (k₂ : ℝ) + 7 ≤
      (n : ℝ) - 1 := by
    have hn' : ((2 * (k₁ - k₂) ^ 2 + 12 * (k₁ - k₂) + 2 * k₂ + 8 : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hn
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hn'
    linarith only [hn']
  have hA_mul :
      generalBoundDenom k₁ k₂ 1 *
          (2 * ((k₁ - k₂ : ℕ) : ℝ) ^ 2 + 12 * ((k₁ - k₂ : ℕ) : ℝ) + 2 * (k₂ : ℝ) + 7) ≤
        generalBoundDenom k₁ k₂ 1 * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hn_real hA_pos.le
  refine le_trans ?_ hA_mul
  set δ : ℝ := ((k₁ - k₂ : ℕ) : ℝ)
  set d : ℝ := ((k₂ - (k₁ - k₂) : ℕ) : ℝ)
  have hk1_eq : (k₁ : ℝ) = (k₂ : ℝ) + δ := by
    dsimp only [δ]; rw [Nat.cast_sub hk.le]; ring
  have hδ1 : (1 : ℝ) ≤ δ := by
    dsimp only [δ]; exact_mod_cast (by omega : 1 ≤ k₁ - k₂)
  have hd_le : d ≤ (k₂ : ℝ) := by
    dsimp only [d]; exact_mod_cast Nat.sub_le k₂ (k₁ - k₂)
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hk2_nn : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
  have hA_eq : generalBoundDenom k₁ k₂ 1 = δ + 4 * (k₂ : ℝ) := by
    rw [generalBoundDenom_def, hk1_eq]; norm_num; ring
  have hd_quad : 4 * d * (d + 1) ≤ 4 * (k₂ : ℝ) * ((k₂ : ℝ) + 1) := by
    nlinarith only [hd_le, hd_nn, hk2_nn]
  have hnum_le : generalBoundNum k₁ k₂ 1 p ≤
      (6 + 10 * (k₂ : ℝ) + 8 * ((k₂ : ℝ) + δ) + (2 * ((k₂ : ℝ) + δ) + 1)) * δ +
        6 * (k₂ : ℝ) ^ 2 + 36 * (k₂ : ℝ) + 2 * δ ^ 2 * (δ + 1) := by
    rw [generalBoundNum_def]
    simp only [Nat.cast_one]
    have h1 : (6 * (1 : ℝ) + 10 * (k₂ : ℝ) + 8 * (k₁ : ℝ) + 3 * Real.sqrt (p : ℝ)) * δ ≤
        (6 + 10 * (k₂ : ℝ) + 8 * ((k₂ : ℝ) + δ) + (2 * ((k₂ : ℝ) + δ) + 1)) * δ := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hδ1])
      rw [hk1_eq] at hp_real ⊢; linarith only [hp_real]
    have h2 : 2 * (k₂ : ℝ) * ((k₂ : ℝ) + 1) + 4 * d * (d + 1) + 2 * δ ^ 2 * (δ + 1) +
        15 * (k₂ : ℝ) * (1 : ℝ) * ((1 : ℝ) + 1) ≤
        6 * (k₂ : ℝ) ^ 2 + 36 * (k₂ : ℝ) + 2 * δ ^ 2 * (δ + 1) := by
      linarith only [hd_quad]
    dsimp only [δ, d] at h1 h2 ⊢
    linarith only [h1, h2]
  refine hnum_le.trans ?_
  rw [hA_eq]
  have hdiff :
      0 ≤ (δ + 4 * (k₂ : ℝ)) * (2 * δ ^ 2 + 12 * δ + 2 * (k₂ : ℝ) + 7) -
        ((6 + 10 * (k₂ : ℝ) + 8 * ((k₂ : ℝ) + δ) + (2 * ((k₂ : ℝ) + δ) + 1)) * δ +
          6 * (k₂ : ℝ) ^ 2 + 36 * (k₂ : ℝ) + 2 * δ ^ 2 * (δ + 1)) := by
    have halg :
        (δ + 4 * (k₂ : ℝ)) * (2 * δ ^ 2 + 12 * δ + 2 * (k₂ : ℝ) + 7) -
          ((6 + 10 * (k₂ : ℝ) + 8 * ((k₂ : ℝ) + δ) + (2 * ((k₂ : ℝ) + δ) + 1)) * δ +
            6 * (k₂ : ℝ) ^ 2 + 36 * (k₂ : ℝ) + 2 * δ ^ 2 * (δ + 1)) =
          8 * (k₂ : ℝ) * δ ^ 2 + 30 * (k₂ : ℝ) * δ + 2 * (k₂ : ℝ) ^ 2 - 8 * (k₂ : ℝ) := by
      ring
    rw [halg]
    have hsq1 : δ ≤ δ ^ 2 := by nlinarith only [hδ1]
    nlinarith only [hδ1, hsq1, hk2_nn]
  linarith only [hdiff]

/-- `k₂ = 0` specialization of Corollary 1.4. -/
theorem not_hasLatticeTiling_zero_of_composite_succ
    {n k₁ : ℕ} (hk3 : 3 ≤ k₁) (hcomp : ¬ (k₁ + 1).Prime)
    (hn : 2 * k₁ ^ 2 + 12 * k₁ + 8 ≤ n) :
    ¬ HasLatticeTiling (errorBall n 2 k₁ 0) :=
  not_hasLatticeTiling_of_composite_succ (Nat.pos_of_ne_zero (by omega)) hk3 hcomp
    (by simpa using hn)

end Bounds

end Papers.arxiv_2505_08495
