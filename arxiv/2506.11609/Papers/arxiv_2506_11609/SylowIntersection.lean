module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Intersections of Sylow
   2-subgroups in symmetric groups", arXiv:2506.11609 (v2), https://arxiv.org/abs/2506.11609v2,
   DOI: https://doi.org/10.1515/jgth-2025-0094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11609.MatchingIntersection
public import Papers.arxiv_2506_11609.SylowReduction

/-!
# Asymptotic Trivial-Intersection Probabilities for Sylow $2$-Subgroups of $S_n$ and $A_n$

This module combines the Sylow $2$-subgroup swap-subgroup reduction (`SylowReduction`) with the
uniform $O(1 / n)$ $\mathrm{Poisson}(1 / 2)$ matching-intersection convergence bounds
(`MatchingIntersection`) to prove the main asymptotic trivial-intersection theorem in both
$\mathfrak{S}_n$ and $\mathfrak{A}_n$, all scoped strictly inside
`namespace Papers.arxiv_2506_11609`:

1. **Symmetric group $\mathfrak{S}_n$
   (`Papers.arxiv_2506_11609.exists_prob_sylow_perm_inter_eq_bot`)**:
   $\Pr_{x \in \mathfrak{S}_n}(P \cap P^x = 1) = e^{-1/2} + O(1 / n)$ uniformly over $n \ge 1$
   and $P \in \mathrm{Syl}_2(\mathfrak{S}_n)$.
2. **Alternating group $\mathfrak{A}_n$ (`Papers.arxiv_2506_11609.alternatingRestriction`,
   `Papers.arxiv_2506_11609.prob_alternatingRestriction_inter_eq_bot`,
   `Papers.arxiv_2506_11609.exists_prob_sylow_alternating_inter_eq_bot`)**:
   Every $P \in \mathrm{Syl}_2(\mathfrak{S}_n)$ restricts to $P \cap \mathfrak{A}_n \in
   \mathrm{Syl}_2(\mathfrak{A}_n)$, every Sylow $2$-subgroup of $\mathfrak{A}_n$ arises this way
   (`Papers.arxiv_2506_11609.exists_alternatingRestriction_eq`), the trivial-intersection
   probability over $x \in \mathfrak{A}_n$ equals the probability in $\mathfrak{S}_n$ that
   $(P \cap P^x) \cap \mathfrak{A}_n = 1$, and consequently
   $\Pr_{x \in \mathfrak{A}_n}(Q \cap Q^x = 1) = (3 / 2) e^{-1/2} + O(1 / n)$.
3. **Bundled main theorems and right-conjugation variants
   (`Papers.arxiv_2506_11609.thm_sylow_inter_eq_bot`,
   `Papers.arxiv_2506_11609.thm_sylow_inter_inv_eq_bot`,
   `Papers.arxiv_2506_11609.exists_prob_sylow_perm_inter_inv_eq_bot`,
   `Papers.arxiv_2506_11609.exists_prob_sylow_alternating_inter_inv_eq_bot`)**:
   Both conjugation conventions ($x P x^{-1}$ and $x^{-1} P x$) and the combined $(\mathfrak{S}_n,
   \mathfrak{A}_n)$ theorems, together with concrete non-abelian intended-domain witnesses in
   $\mathfrak{S}_6$ and $\mathfrak{A}_6$ (`Papers.arxiv_2506_11609.sylowWreath_six_witnesses`).

## Main declarations

- `Papers.arxiv_2506_11609.exists_prob_sylow_perm_inter_eq_bot`,
  `Papers.arxiv_2506_11609.exists_prob_sylow_perm_inter_inv_eq_bot`
- `Papers.arxiv_2506_11609.card_subgroupOf_alternating`,
  `Papers.arxiv_2506_11609.alternatingRestriction`,
  `Papers.arxiv_2506_11609.alternatingRestriction_def`,
  `Papers.arxiv_2506_11609.coe_alternatingRestriction`,
  `Papers.arxiv_2506_11609.mem_alternatingRestriction_iff`,
  `Papers.arxiv_2506_11609.exists_alternatingRestriction_eq`,
  `Papers.arxiv_2506_11609.prob_alternatingRestriction_inter_eq_bot`
- `Papers.arxiv_2506_11609.exists_prob_sylow_alternating_inter_eq_bot`,
  `Papers.arxiv_2506_11609.exists_prob_sylow_alternating_inter_inv_eq_bot`
- `Papers.arxiv_2506_11609.thm_sylow_inter_eq_bot`,
  `Papers.arxiv_2506_11609.thm_sylow_inter_inv_eq_bot`
- `Papers.arxiv_2506_11609.sylowWreath_six_witnesses`

## Source correspondence

Source file: `main.tex` (lines 114–124 and 245–257):

- `\label{thm}` ($\mathfrak{S}_n$ asymptotic probability):
  `Papers.arxiv_2506_11609.exists_prob_sylow_perm_inter_eq_bot`,
  `Papers.arxiv_2506_11609.exists_prob_sylow_perm_inter_inv_eq_bot`,
  `Papers.arxiv_2506_11609.thm_sylow_inter_eq_bot`,
  `Papers.arxiv_2506_11609.thm_sylow_inter_inv_eq_bot`.
- `\label{thm}` ($\mathfrak{A}_n$ asymptotic probability):
  `Papers.arxiv_2506_11609.alternatingRestriction`,
  `Papers.arxiv_2506_11609.exists_alternatingRestriction_eq`,
  `Papers.arxiv_2506_11609.prob_alternatingRestriction_inter_eq_bot`,
  `Papers.arxiv_2506_11609.exists_prob_sylow_alternating_inter_eq_bot`,
  `Papers.arxiv_2506_11609.exists_prob_sylow_alternating_inter_inv_eq_bot`,
  `Papers.arxiv_2506_11609.thm_sylow_inter_eq_bot`,
  `Papers.arxiv_2506_11609.thm_sylow_inter_inv_eq_bot`.
- Proof of `\label{thm}` (reduction of $P \cap P^x$ and $P \cap P^x \cap \mathfrak{A}_n$ to
  $A \cap A^x$ and $W \le 1$, lines 245–257):
  `Papers.arxiv_2506_11609.exists_prob_sylow_perm_inter_eq_bot`,
  `Papers.arxiv_2506_11609.exists_prob_sylow_alternating_inter_eq_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_11609

open PaperLib.PermutationWreathProduct
open scoped Finset Pointwise

/-! ### 1. Symmetric-Difference Probability Comparison and Conjugation Symmetry -/

private lemma abs_prob_event_sub_le {X : Type*} [Fintype X] [Nonempty X]
    (p q : X → Prop) :
    |(Nat.card {x : X // p x} : ℝ) / (Fintype.card X : ℝ) -
        (Nat.card {x : X // q x} : ℝ) / (Fintype.card X : ℝ)| ≤
      (Nat.card {x : X // ¬ (p x ↔ q x)} : ℝ) / (Fintype.card X : ℝ) := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let P : Finset X := Finset.univ.filter p
  let Q : Finset X := Finset.univ.filter q
  let D : Finset X := Finset.univ.filter fun x ↦ ¬ (p x ↔ q x)
  have hPQ : #P ≤ #Q + #D := by
    calc
      #P ≤ #(Q ∪ D) := Finset.card_le_card fun x hx ↦ by
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rw [Finset.mem_filter] at hx
        by_cases hqx : q x
        · exact Or.inl ⟨Finset.mem_univ x, hqx⟩
        · exact Or.inr ⟨Finset.mem_univ x, fun hiff ↦ hqx (hiff.mp hx.2)⟩
      _ ≤ #Q + #D := Finset.card_union_le Q D
  have hQP : #Q ≤ #P + #D := by
    calc
      #Q ≤ #(P ∪ D) := Finset.card_le_card fun x hx ↦ by
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rw [Finset.mem_filter] at hx
        by_cases hpx : p x
        · exact Or.inl ⟨Finset.mem_univ x, hpx⟩
        · exact Or.inr ⟨Finset.mem_univ x, fun hiff ↦ hpx (hiff.mpr hx.2)⟩
      _ ≤ #P + #D := Finset.card_union_le P D
  have hPQ_r : (#P : ℝ) ≤ (#Q : ℝ) + (#D : ℝ) := by exact_mod_cast hPQ
  have hQP_r : (#Q : ℝ) ≤ (#P : ℝ) + (#D : ℝ) := by exact_mod_cast hQP
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, abs_div, abs_of_pos hX_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hX_pos.le

private lemma card_inter_smul_eq_card_inter_inv_smul {G : Type*} [Group G] {p : ℕ}
    (P : Sylow p G) :
    Nat.card {x : G // (P : Subgroup G) ⊓ (↑(x • P) : Subgroup G) = ⊥} =
      Nat.card {x : G // (P : Subgroup G) ⊓ (↑(x⁻¹ • P) : Subgroup G) = ⊥} :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.1⁻¹, by simpa [inv_inv] using x.2⟩
      invFun := fun y ↦ ⟨y.1⁻¹, y.2⟩
      left_inv := fun x ↦ Subtype.ext (inv_inv x.1)
      right_inv := fun y ↦ Subtype.ext (inv_inv y.1) }

private lemma mem_sylow_smul_iff {G : Type*} [Group G] {p : ℕ}
    (x g : G) (P : Sylow p G) :
    g ∈ (↑(x • P) : Subgroup G) ↔ x⁻¹ * g * x ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, ← map_inv, MulAut.conj_apply, inv_inv]

/-! ### 2. Symmetric Group Main Theorem -/

/-- For every `n ≥ 1` and every Sylow `2`-subgroup `P` of `Equiv.Perm (Fin n)`, the probability
over uniformly random `x : Equiv.Perm (Fin n)` that `P ⊓ (x • P) = ⊥` lies within `C / n` of
`exp (-1 / 2)` for a uniform constant `C ≥ 0`. -/
theorem exists_prob_sylow_perm_inter_eq_bot :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
      |(Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) = ⊥} :
          ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hred⟩ := exists_prob_inter_ne_swapSubgroup_inter_le
  obtain ⟨C₂, hC₂, hmatch⟩ := exists_prob_inter_conj_eq_bot_bound
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n hn P ↦ ?_⟩
  obtain ⟨τ, hτ_swap, hτ_disj, hτ_gen⟩ := exists_disjoint_swaps_swapSubgroup P
  let p : Equiv.Perm (Fin n) → Prop := fun x ↦
    (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) = ⊥
  let q : Equiv.Perm (Fin n) → Prop := fun x ↦
    swapSubgroup P ⊓ (MulAut.conj x • swapSubgroup P) = ⊥
  have hdiff_le :
      Nat.card {x : Equiv.Perm (Fin n) // ¬ (p x ↔ q x)} ≤
        Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
            swapSubgroup P ⊓ swapSubgroup (x • P)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ x, fun heq ↦ hx.2 ?_⟩
    dsimp [p, q]
    rw [heq, swapSubgroup_smul]
  have h1 :
      |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        (Nat.card {x : Equiv.Perm (Fin n) // q x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)| ≤ C₁ / (n : ℝ) := by
    refine (abs_prob_event_sub_le p q).trans ?_
    have hcast :
        (Nat.card {x : Equiv.Perm (Fin n) // ¬ (p x ↔ q x)} : ℝ) ≤
          (Nat.card {x : Equiv.Perm (Fin n) //
            (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
              swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) := by
      exact_mod_cast hdiff_le
    exact (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg _)).trans (hred n hn P)
  have h2 := hmatch n hn (swapSubgroup P) τ hτ_swap hτ_disj hτ_gen
  have htri :
      |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        Real.exp (-(1 / 2 : ℝ))| ≤
      |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        (Nat.card {x : Equiv.Perm (Fin n) // q x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)| +
      |(Nat.card {x : Equiv.Perm (Fin n) // q x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        Real.exp (-(1 / 2 : ℝ))| :=
    abs_sub_le _ _ _
  calc
    |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) - Real.exp (-(1 / 2 : ℝ))|
        ≤ C₁ / (n : ℝ) + C₂ / (n : ℝ) := htri.trans (add_le_add h1 h2)
    _ = (C₁ + C₂) / (n : ℝ) := (add_div C₁ C₂ (n : ℝ)).symm

/-- Right-conjugation (`x⁻¹ • P`) version of `exists_prob_sylow_perm_inter_eq_bot`. -/
theorem exists_prob_sylow_perm_inter_inv_eq_bot :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
      |(Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x⁻¹ • P) : Subgroup (Equiv.Perm (Fin n))) = ⊥} :
          ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_prob_sylow_perm_inter_eq_bot
  refine ⟨C, hC, fun n hn P ↦ ?_⟩
  rw [← card_inter_smul_eq_card_inter_inv_smul P]
  exact hbound n hn P

/-! ### 3. Restriction of Sylow `2`-Subgroups to `alternatingGroup (Fin n)` -/

private lemma card_perm_inter_alternating_mul_two {n : ℕ} (hn : 2 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card ↥((P : Subgroup (Equiv.Perm (Fin n))) ⊓ alternatingGroup (Fin n)) * 2 =
      Nat.card P := by
  let φ : P →* ℤˣ := Equiv.Perm.sign.comp (P : Subgroup (Equiv.Perm (Fin n))).subtype
  obtain ⟨τ, hτ_swap, _, hτ_gen⟩ := exists_disjoint_swaps_swapSubgroup P
  have hi0 : 0 < n / 2 := by omega
  let τ₀ : Equiv.Perm (Fin n) := τ ⟨0, hi0⟩
  have hτ₀_swap : τ₀.IsSwap := hτ_swap ⟨0, hi0⟩
  have hτ₀_mem : τ₀ ∈ (P : Subgroup (Equiv.Perm (Fin n))) :=
    swapSubgroup_le P (hτ_gen ▸ Subgroup.subset_closure ⟨⟨0, hi0⟩, rfl⟩)
  have hφ_surj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · refine ⟨⟨τ₀, hτ₀_mem⟩, ?_⟩
      change Equiv.Perm.sign τ₀ = -1
      exact hτ₀_swap.sign_eq
  have hker_card :
      Nat.card φ.ker =
        Nat.card ↥((P : Subgroup (Equiv.Perm (Fin n))) ⊓ alternatingGroup (Fin n)) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, Equiv.Perm.mem_alternatingGroup.mpr x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, Equiv.Perm.mem_alternatingGroup.mp y.2.2⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun y ↦ Subtype.ext rfl }
  have hquot_card : Nat.card (P ⧸ φ.ker) = 2 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    have hrange_top : φ.range = ⊤ := MonoidHom.range_eq_top.mpr hφ_surj
    have eBool : ℤˣ ≃ Bool :=
      { toFun := fun u ↦ u == (1 : ℤˣ)
        invFun := fun b ↦ if b then 1 else -1
        left_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        right_inv := fun b ↦ by cases b <;> decide }
    rw [hrange_top, Nat.card_congr (Subgroup.topEquiv (G := ℤˣ)).toEquiv,
      Nat.card_congr eBool, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [← hker_card, ← Subgroup.card_mul_index φ.ker, Subgroup.index_eq_card, hquot_card]

/-- Cardinality of the restriction of a Sylow `2`-subgroup `P` of `Equiv.Perm (Fin n)` to
`alternatingGroup (Fin n)`, matching the `2`-adic part of `Nat.card (alternatingGroup (Fin n))`. -/
theorem card_subgroupOf_alternating (n : ℕ) (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card ((P : Subgroup (Equiv.Perm (Fin n))).subgroupOf (alternatingGroup (Fin n))) =
      2 ^ (Nat.card (alternatingGroup (Fin n))).factorization 2 := by
  have hequiv :
      ((P : Subgroup (Equiv.Perm (Fin n))).subgroupOf (alternatingGroup (Fin n))) ≃
        ↥((P : Subgroup (Equiv.Perm (Fin n))) ⊓ alternatingGroup (Fin n)) :=
    { toFun := fun g ↦ ⟨g.1.1, g.2, g.1.2⟩
      invFun := fun g ↦ ⟨⟨g.1, g.2.2⟩, g.2.1⟩
      left_inv := fun g ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun g ↦ Subtype.ext rfl }
  rw [Nat.card_congr hequiv]
  by_cases hn : 2 ≤ n
  · let _ : Nontrivial (Fin n) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)⟩⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2card : 2 * Nat.card (alternatingGroup (Fin n)) = Nat.card (Equiv.Perm (Fin n)) :=
      two_mul_nat_card_alternatingGroup
    have hfac :
        (Nat.card (Equiv.Perm (Fin n))).factorization 2 =
          1 + (Nat.card (alternatingGroup (Fin n))).factorization 2 := by
      rw [← h2card, Nat.factorization_mul (by norm_num) Nat.card_pos.ne', Finsupp.coe_add,
        Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two]
    have hPcard : Nat.card P = 2 * 2 ^ (Nat.card (alternatingGroup (Fin n))).factorization 2 := by
      rw [P.card_eq_multiplicity, hfac, pow_add, pow_one]
    have hmul : Nat.card ↥((P : Subgroup (Equiv.Perm (Fin n))) ⊓ alternatingGroup (Fin n)) * 2 =
        2 ^ (Nat.card (alternatingGroup (Fin n))).factorization 2 * 2 := by
      rw [card_perm_inter_alternating_mul_two hn P, hPcard, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  · have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ by omega⟩
    have hcardA : Nat.card (alternatingGroup (Fin n)) = 1 := Nat.card_unique
    have hsubInter :
        Subsingleton ↥((P : Subgroup (Equiv.Perm (Fin n))) ⊓ alternatingGroup (Fin n)) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have huniqInter :
        Unique ↥((P : Subgroup (Equiv.Perm (Fin n))) ⊓ alternatingGroup (Fin n)) :=
      ⟨⟨1⟩, fun a ↦ Subsingleton.elim a 1⟩
    rw [Nat.card_unique, hcardA, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero]

/-- Canonical restriction of a Sylow `2`-subgroup `P` of `Equiv.Perm (Fin n)` to a Sylow
`2`-subgroup of `alternatingGroup (Fin n)` via `P ⊓ alternatingGroup (Fin n)`. -/
@[expose] def alternatingRestriction {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Sylow 2 (alternatingGroup (Fin n)) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Sylow.ofCard ((P : Subgroup (Equiv.Perm (Fin n))).subgroupOf (alternatingGroup (Fin n)))
    (card_subgroupOf_alternating n P)

/-- Definitional subgroup equality for `alternatingRestriction`. -/
theorem alternatingRestriction_def {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) =
      (P : Subgroup (Equiv.Perm (Fin n))).subgroupOf (alternatingGroup (Fin n)) :=
  rfl

/-- Coercion of `alternatingRestriction P` to `Subgroup (alternatingGroup (Fin n))`. -/
@[simp, norm_cast]
theorem coe_alternatingRestriction {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) =
      (P : Subgroup (Equiv.Perm (Fin n))).subgroupOf (alternatingGroup (Fin n)) :=
  rfl

/-- Membership characterization for `alternatingRestriction P`. -/
@[simp, grind =]
theorem mem_alternatingRestriction_iff {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    (g : alternatingGroup (Fin n)) :
    g ∈ alternatingRestriction P ↔
      (g : Equiv.Perm (Fin n)) ∈ (P : Subgroup (Equiv.Perm (Fin n))) :=
  Iff.rfl

/-- Every Sylow `2`-subgroup of `alternatingGroup (Fin n)` arises as `alternatingRestriction P`
for some `P : Sylow 2 (Equiv.Perm (Fin n))`. -/
theorem exists_alternatingRestriction_eq {n : ℕ} (Q : Sylow 2 (alternatingGroup (Fin n))) :
    ∃ P : Sylow 2 (Equiv.Perm (Fin n)), alternatingRestriction P = Q := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₀ : Sylow 2 (Equiv.Perm (Fin n)) := Classical.arbitrary _
  obtain ⟨a, ha⟩ :=
    MulAction.exists_smul_eq (alternatingGroup (Fin n)) (alternatingRestriction P₀) Q
  refine ⟨(a : Equiv.Perm (Fin n)) • P₀, Sylow.ext ?_⟩
  rw [← ha, SetLike.ext_iff]
  intro g
  change g ∈ alternatingRestriction ((a : Equiv.Perm (Fin n)) • P₀) ↔
    g ∈ a • alternatingRestriction P₀
  rw [mem_alternatingRestriction_iff]
  have hL : (g : Equiv.Perm (Fin n)) ∈ (↑((a : Equiv.Perm (Fin n)) • P₀) :
      Subgroup (Equiv.Perm (Fin n))) ↔
      (a : Equiv.Perm (Fin n))⁻¹ * (g : Equiv.Perm (Fin n)) * (a : Equiv.Perm (Fin n)) ∈
        (P₀ : Subgroup (Equiv.Perm (Fin n))) :=
    mem_sylow_smul_iff (a : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin n)) P₀
  have hR : g ∈ (↑(a • alternatingRestriction P₀) : Subgroup (alternatingGroup (Fin n))) ↔
      a⁻¹ * g * a ∈ (alternatingRestriction P₀ : Subgroup (alternatingGroup (Fin n))) :=
    mem_sylow_smul_iff a g (alternatingRestriction P₀)
  change (g : Equiv.Perm (Fin n)) ∈ (↑((a : Equiv.Perm (Fin n)) • P₀) :
      Subgroup (Equiv.Perm (Fin n))) ↔
    g ∈ (↑(a • alternatingRestriction P₀) : Subgroup (alternatingGroup (Fin n)))
  rw [hL, hR]
  change (a : Equiv.Perm (Fin n))⁻¹ * (g : Equiv.Perm (Fin n)) * (a : Equiv.Perm (Fin n)) ∈
      (P₀ : Subgroup (Equiv.Perm (Fin n))) ↔
    ((a⁻¹ * g * a : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) ∈
      (P₀ : Subgroup (Equiv.Perm (Fin n)))
  simp

private lemma alternatingRestriction_inter_eq_bot_iff {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) (x : alternatingGroup (Fin n)) :
    (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
        (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) = ⊥ ↔
      ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
        (↑((x : Equiv.Perm (Fin n)) • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓
        alternatingGroup (Fin n) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall, Subgroup.eq_bot_iff_forall]
  constructor
  · intro h g hg
    obtain ⟨⟨hgP, hgxP⟩, hgA⟩ := hg
    have hg_mem :
        ⟨g, hgA⟩ ∈ (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
          (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) := by
      refine Subgroup.mem_inf.mpr ⟨hgP, ?_⟩
      rw [mem_sylow_smul_iff]
      change (x : Equiv.Perm (Fin n))⁻¹ * g * (x : Equiv.Perm (Fin n)) ∈
        (P : Subgroup (Equiv.Perm (Fin n)))
      exact (mem_sylow_smul_iff (x : Equiv.Perm (Fin n)) g P).mp hgxP
    exact congrArg Subtype.val (h ⟨g, hgA⟩ hg_mem)
  · intro h g hg
    obtain ⟨hgP, hgxP⟩ := Subgroup.mem_inf.mp hg
    have hgP' : (g : Equiv.Perm (Fin n)) ∈ (P : Subgroup (Equiv.Perm (Fin n))) := hgP
    have hgxP' :
        (g : Equiv.Perm (Fin n)) ∈
          (↑((x : Equiv.Perm (Fin n)) • P) : Subgroup (Equiv.Perm (Fin n))) := by
      rw [mem_sylow_smul_iff]
      change (x : Equiv.Perm (Fin n))⁻¹ * (g : Equiv.Perm (Fin n)) * (x : Equiv.Perm (Fin n)) ∈
        (P : Subgroup (Equiv.Perm (Fin n)))
      exact (mem_alternatingRestriction_iff P (x⁻¹ * g * x)).mp
        ((mem_sylow_smul_iff x g (alternatingRestriction P)).mp hgxP)
    exact Subtype.ext (h (g : Equiv.Perm (Fin n)) ⟨⟨hgP', hgxP'⟩, g.2⟩)

/-- Exact identity equating the trivial-intersection probability of `alternatingRestriction P` over
uniformly random `x ∈ alternatingGroup (Fin n)` with the probability in `Equiv.Perm (Fin n)` that
`(P ⊓ x • P) ⊓ alternatingGroup (Fin n) = ⊥`. -/
theorem prob_alternatingRestriction_inter_eq_bot {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    (Nat.card {x : alternatingGroup (Fin n) //
        (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
          (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) = ⊥} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) =
      (Nat.card {x : Equiv.Perm (Fin n) //
          ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
            (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  classical
  by_cases hn : 2 ≤ n
  · obtain ⟨τ, hτ_swap, _, hτ_gen⟩ := exists_disjoint_swaps_swapSubgroup P
    have hi0 : 0 < n / 2 := by omega
    let τ₀ : Equiv.Perm (Fin n) := τ ⟨0, hi0⟩
    have hτ₀_swap : τ₀.IsSwap := hτ_swap ⟨0, hi0⟩
    have hτ₀_mem : τ₀ ∈ (P : Subgroup (Equiv.Perm (Fin n))) :=
      swapSubgroup_le P (hτ_gen ▸ Subgroup.subset_closure ⟨⟨0, hi0⟩, rfl⟩)
    have hτ₀_sign : Equiv.Perm.sign τ₀ = -1 := hτ₀_swap.sign_eq
    have hτ₀_smul : τ₀ • P = P :=
      Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer hτ₀_mem)
    have hτ₀_inv_smul : τ₀⁻¹ • P = P :=
      Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer (P.inv_mem hτ₀_mem))
    have hmul_smul (x : Equiv.Perm (Fin n)) : (x * τ₀) • P = x • P := by
      rw [mul_smul, hτ₀_smul]
    have hmul_inv_smul (x : Equiv.Perm (Fin n)) : (x * τ₀⁻¹) • P = x • P := by
      rw [mul_smul, hτ₀_inv_smul]
    have hsign_mul (x : Equiv.Perm (Fin n)) :
        x * τ₀ ∈ alternatingGroup (Fin n) ↔ x ∉ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.mem_alternatingGroup, map_mul, hτ₀_sign]
      rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hx | hx <;> simp [hx]
    have hsign_mul_inv (x : Equiv.Perm (Fin n)) :
        x * τ₀⁻¹ ∈ alternatingGroup (Fin n) ↔ x ∉ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv,
        hτ₀_sign, inv_neg, inv_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hx | hx <;> simp [hx]
    let e :
        {x : Equiv.Perm (Fin n) //
          ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
            (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥} ≃
          Bool × {x : alternatingGroup (Fin n) //
            (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
              (↑(x • alternatingRestriction P) :
                Subgroup (alternatingGroup (Fin n))) = ⊥} :=
      { toFun := fun x ↦
          if hxA : x.1 ∈ alternatingGroup (Fin n) then
            (true, ⟨⟨x.1, hxA⟩, (alternatingRestriction_inter_eq_bot_iff P ⟨x.1, hxA⟩).mpr x.2⟩)
          else
            let hxA' : x.1 * τ₀ ∈ alternatingGroup (Fin n) := (hsign_mul x.1).mpr hxA
            (false, ⟨⟨x.1 * τ₀, hxA'⟩,
              (alternatingRestriction_inter_eq_bot_iff P ⟨x.1 * τ₀, hxA'⟩).mpr
                (by simpa [hmul_smul] using x.2)⟩)
        invFun := fun p ↦
          match p with
          | (true, x) =>
            ⟨x.1.1, (alternatingRestriction_inter_eq_bot_iff P x.1).mp x.2⟩
          | (false, x) =>
            ⟨x.1.1 * τ₀⁻¹, by
              simpa [hmul_inv_smul] using (alternatingRestriction_inter_eq_bot_iff P x.1).mp x.2⟩
        left_inv := fun x ↦ by
          by_cases hxA : x.1 ∈ alternatingGroup (Fin n)
          · simp [hxA]
          · simp [hxA, mul_assoc]
        right_inv := fun p ↦ by
          rcases p with ⟨b, x⟩
          cases b
          · have hnot : (x.1 : Equiv.Perm (Fin n)) * τ₀⁻¹ ∉ alternatingGroup (Fin n) := by
              rw [hsign_mul_inv]
              exact not_not.mpr x.1.2
            simp only [hnot, ↓reduceDIte, Prod.mk.injEq, true_and]
            exact Subtype.ext (Subtype.ext (by simp [mul_assoc]))
          · simp only [x.1.2, ↓reduceDIte] }
    have hcard_eq :
        Nat.card {x : Equiv.Perm (Fin n) //
            ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
              (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥} =
          2 * Nat.card {x : alternatingGroup (Fin n) //
            (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
              (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) = ⊥} := by
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]
    let _ : Nontrivial (Fin n) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)⟩⟩
    have hcard_total :
        Fintype.card (Equiv.Perm (Fin n)) = 2 * Fintype.card (alternatingGroup (Fin n)) :=
      two_mul_card_alternatingGroup.symm
    have hcard_eq_r :
        (Nat.card {x : Equiv.Perm (Fin n) //
            ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
              (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥} : ℝ) =
          2 * (Nat.card {x : alternatingGroup (Fin n) //
            (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
              (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) = ⊥} :
              ℝ) := by
      exact_mod_cast hcard_eq
    have hcard_total_r :
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
          2 * (Fintype.card (alternatingGroup (Fin n)) : ℝ) := by
      exact_mod_cast hcard_total
    rw [hcard_eq_r, hcard_total_r, mul_div_mul_left _ _ (by norm_num)]
  · have hsubFin : Subsingleton (Fin n) := ⟨fun a b ↦ by omega⟩
    have hsubPerm : Subsingleton (Equiv.Perm (Fin n)) := inferInstance
    have huniqA : Unique (alternatingGroup (Fin n)) := inferInstance
    have huniqPerm : Unique (Equiv.Perm (Fin n)) := ⟨⟨1⟩, fun a ↦ Subsingleton.elim a 1⟩
    have hbotA :
        ∀ x : alternatingGroup (Fin n),
          (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
            (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) = ⊥ :=
      fun _ ↦ Subsingleton.elim _ _
    have hbotS :
        ∀ x : Equiv.Perm (Fin n),
          ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
            (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥ :=
      fun _ ↦ Subsingleton.elim _ _
    have huniqSubA : Unique {x : alternatingGroup (Fin n) //
        (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
          (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) = ⊥} :=
      ⟨⟨⟨default, hbotA default⟩⟩, fun a ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    have huniqSubS : Unique {x : Equiv.Perm (Fin n) //
        ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
          (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥} :=
      ⟨⟨⟨default, hbotS default⟩⟩, fun a ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    have hnumA :
        Nat.card {x : alternatingGroup (Fin n) //
            (alternatingRestriction P : Subgroup (alternatingGroup (Fin n))) ⊓
              (↑(x • alternatingRestriction P) : Subgroup (alternatingGroup (Fin n))) = ⊥} = 1 :=
      Nat.card_unique
    have hnumS :
        Nat.card {x : Equiv.Perm (Fin n) //
            ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
              (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥} = 1 :=
      Nat.card_unique
    have hdenA : Fintype.card (alternatingGroup (Fin n)) = 1 := Fintype.card_unique
    have hdenS : Fintype.card (Equiv.Perm (Fin n)) = 1 := Fintype.card_unique
    rw [hnumA, hnumS, hdenA, hdenS]

/-! ### 4. Alternating Group Main Theorem and Bundled Statements -/

/-- For every `n ≥ 1` and every Sylow `2`-subgroup `Q` of `alternatingGroup (Fin n)`, the
probability over uniformly random `x : alternatingGroup (Fin n)` that `Q ⊓ (x • Q) = ⊥` lies
within `C / n` of `(3 / 2) * exp (-1 / 2)` for a uniform constant `C ≥ 0`. -/
theorem exists_prob_sylow_alternating_inter_eq_bot :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (Q : Sylow 2 (alternatingGroup (Fin n))),
      |(Nat.card {x : alternatingGroup (Fin n) //
          (Q : Subgroup (alternatingGroup (Fin n))) ⊓
            (↑(x • Q) : Subgroup (alternatingGroup (Fin n))) = ⊥} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) -
        (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hred⟩ := exists_prob_inter_ne_swapSubgroup_inter_le
  obtain ⟨C₂, hC₂, hmatch⟩ := exists_prob_inter_conj_alternating_eq_bot_bound
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n hn Q ↦ ?_⟩
  obtain ⟨P, rfl⟩ := exists_alternatingRestriction_eq Q
  rw [prob_alternatingRestriction_inter_eq_bot P]
  obtain ⟨τ, hτ_swap, hτ_disj, hτ_gen⟩ := exists_disjoint_swaps_swapSubgroup P
  let p : Equiv.Perm (Fin n) → Prop := fun x ↦
    ((P : Subgroup (Equiv.Perm (Fin n))) ⊓
      (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))) ⊓ alternatingGroup (Fin n) = ⊥
  let q : Equiv.Perm (Fin n) → Prop := fun x ↦
    (swapSubgroup P ⊓ (MulAut.conj x • swapSubgroup P)) ⊓ alternatingGroup (Fin n) = ⊥
  have hdiff_le :
      Nat.card {x : Equiv.Perm (Fin n) // ¬ (p x ↔ q x)} ≤
        Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
            swapSubgroup P ⊓ swapSubgroup (x • P)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ x, fun heq ↦ hx.2 ?_⟩
    dsimp [p, q]
    rw [heq, swapSubgroup_smul]
  have h1 :
      |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        (Nat.card {x : Equiv.Perm (Fin n) // q x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)| ≤ C₁ / (n : ℝ) := by
    refine (abs_prob_event_sub_le p q).trans ?_
    have hcast :
        (Nat.card {x : Equiv.Perm (Fin n) // ¬ (p x ↔ q x)} : ℝ) ≤
          (Nat.card {x : Equiv.Perm (Fin n) //
            (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
              swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) := by
      exact_mod_cast hdiff_le
    exact (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg _)).trans (hred n hn P)
  have h2 := hmatch n hn (swapSubgroup P) τ hτ_swap hτ_disj hτ_gen
  have htri :
      |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤
      |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        (Nat.card {x : Equiv.Perm (Fin n) // q x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)| +
      |(Nat.card {x : Equiv.Perm (Fin n) // q x} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
        (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| :=
    abs_sub_le _ _ _
  calc
    |(Nat.card {x : Equiv.Perm (Fin n) // p x} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
      (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))|
        ≤ C₁ / (n : ℝ) + C₂ / (n : ℝ) := htri.trans (add_le_add h1 h2)
    _ = (C₁ + C₂) / (n : ℝ) := (add_div C₁ C₂ (n : ℝ)).symm

/-- Right-conjugation (`x⁻¹ • Q`) version of `exists_prob_sylow_alternating_inter_eq_bot`. -/
theorem exists_prob_sylow_alternating_inter_inv_eq_bot :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (Q : Sylow 2 (alternatingGroup (Fin n))),
      |(Nat.card {x : alternatingGroup (Fin n) //
          (Q : Subgroup (alternatingGroup (Fin n))) ⊓
            (↑(x⁻¹ • Q) : Subgroup (alternatingGroup (Fin n))) = ⊥} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) -
        (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_prob_sylow_alternating_inter_eq_bot
  refine ⟨C, hC, fun n hn Q ↦ ?_⟩
  rw [← card_inter_smul_eq_card_inter_inv_smul Q]
  exact hbound n hn Q

/-- Bundled main asymptotic trivial-intersection theorem for Sylow `2`-subgroups in symmetric and
alternating groups: there exists `C ≥ 0` such that for all `n ≥ 1`,
`Pr_{x ∈ S_n}(P ⊓ x • P = ⊥) = exp (-1 / 2) + O(1 / n)` for all `P : Sylow 2 (Equiv.Perm (Fin n))`,
and `Pr_{x ∈ A_n}(Q ⊓ x • Q = ⊥) = (3 / 2) * exp (-1 / 2) + O(1 / n)` for all
`Q : Sylow 2 (alternatingGroup (Fin n))`. -/
theorem thm_sylow_inter_eq_bot :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
        |(Nat.card {x : Equiv.Perm (Fin n) //
            (P : Subgroup (Equiv.Perm (Fin n))) ⊓
              (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) = ⊥} : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
          Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (Q : Sylow 2 (alternatingGroup (Fin n))),
        |(Nat.card {x : alternatingGroup (Fin n) //
            (Q : Subgroup (alternatingGroup (Fin n))) ⊓
              (↑(x • Q) : Subgroup (alternatingGroup (Fin n))) = ⊥} : ℝ) /
            (Fintype.card (alternatingGroup (Fin n)) : ℝ) -
          (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ)) := by
  obtain ⟨C₁, hC₁, hS⟩ := exists_prob_sylow_perm_inter_eq_bot
  obtain ⟨C₂, hC₂, hA⟩ := exists_prob_sylow_alternating_inter_eq_bot
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun n hn P ↦ ?_, fun n hn Q ↦ ?_⟩
  · have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (hS n hn P).trans (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos)
  · have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (hA n hn Q).trans (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos)

/-- Right-conjugation (`x⁻¹ • P` and `x⁻¹ • Q`) companion of `thm_sylow_inter_eq_bot`: there
exists `C ≥ 0` such that for all `n ≥ 1`,
`Pr_{x ∈ S_n}(P ⊓ x⁻¹ • P = ⊥) = exp (-1 / 2) + O(1 / n)` for all
`P : Sylow 2 (Equiv.Perm (Fin n))`, and
`Pr_{x ∈ A_n}(Q ⊓ x⁻¹ • Q = ⊥) = (3 / 2) * exp (-1 / 2) + O(1 / n)` for all
`Q : Sylow 2 (alternatingGroup (Fin n))`. -/
theorem thm_sylow_inter_inv_eq_bot :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
        |(Nat.card {x : Equiv.Perm (Fin n) //
            (P : Subgroup (Equiv.Perm (Fin n))) ⊓
              (↑(x⁻¹ • P) : Subgroup (Equiv.Perm (Fin n))) = ⊥} : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
          Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (Q : Sylow 2 (alternatingGroup (Fin n))),
        |(Nat.card {x : alternatingGroup (Fin n) //
            (Q : Subgroup (alternatingGroup (Fin n))) ⊓
              (↑(x⁻¹ • Q) : Subgroup (alternatingGroup (Fin n))) = ⊥} : ℝ) /
            (Fintype.card (alternatingGroup (Fin n)) : ℝ) -
          (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ)) := by
  obtain ⟨C₁, hC₁, hS⟩ := exists_prob_sylow_perm_inter_inv_eq_bot
  obtain ⟨C₂, hC₂, hA⟩ := exists_prob_sylow_alternating_inter_inv_eq_bot
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun n hn P ↦ ?_, fun n hn Q ↦ ?_⟩
  · have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (hS n hn P).trans (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos)
  · have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (hA n hn Q).trans (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos)

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuous intended-domain witness in $\mathfrak{S}_6$ and $\mathfrak{A}_6$:
for $P = \mathrm{sylowWreath}\ 2\ 6 \in \mathrm{Syl}_2(\mathfrak{S}_6)$ and
$Q = \mathrm{alternatingRestriction}\ P \in \mathrm{Syl}_2(\mathfrak{A}_6)$,
`P` has order `16`, `swapSubgroup P` is a strict subgroup of order `8`, `P` and `Q` are both
genuinely non-abelian (with explicit non-commuting elements), `Q` has order `8`, and the hypotheses
of `thm_sylow_inter_eq_bot` hold jointly on `n = 6`, `P`, and `Q`. -/
theorem sylowWreath_six_witnesses :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let P := sylowWreath 2 6
    let Q := alternatingRestriction P
    Nat.card P = 16 ∧
      Nat.card (swapSubgroup P) = 8 ∧
      swapSubgroup P < (P : Subgroup (Equiv.Perm (Fin 6))) ∧
      (∃ a ∈ (P : Subgroup (Equiv.Perm (Fin 6))),
        ∃ b ∈ (P : Subgroup (Equiv.Perm (Fin 6))), a * b ≠ b * a) ∧
      Nat.card Q = 8 ∧
      (∃ a ∈ (Q : Subgroup (alternatingGroup (Fin 6))),
        ∃ b ∈ (Q : Subgroup (alternatingGroup (Fin 6))), a * b ≠ b * a) ∧
      (∀ C : ℝ, 0 ≤ C →
        ((∀ (n : ℕ), 1 ≤ n → ∀ (P' : Sylow 2 (Equiv.Perm (Fin n))),
          |(Nat.card {x : Equiv.Perm (Fin n) //
              (P' : Subgroup (Equiv.Perm (Fin n))) ⊓
                (↑(x • P') : Subgroup (Equiv.Perm (Fin n))) = ⊥} : ℝ) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
            Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ)) →
          |(Nat.card {x : Equiv.Perm (Fin 6) //
              (P : Subgroup (Equiv.Perm (Fin 6))) ⊓
                (↑(x • P) : Subgroup (Equiv.Perm (Fin 6))) = ⊥} : ℝ) /
              (Fintype.card (Equiv.Perm (Fin 6)) : ℝ) -
            Real.exp (-(1 / 2 : ℝ))| ≤ C / 6) ∧
        ((∀ (n : ℕ), 1 ≤ n → ∀ (Q' : Sylow 2 (alternatingGroup (Fin n))),
          |(Nat.card {x : alternatingGroup (Fin n) //
              (Q' : Subgroup (alternatingGroup (Fin n))) ⊓
                (↑(x • Q') : Subgroup (alternatingGroup (Fin n))) = ⊥} : ℝ) /
              (Fintype.card (alternatingGroup (Fin n)) : ℝ) -
            (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤ C / (n : ℝ)) →
          |(Nat.card {x : alternatingGroup (Fin 6) //
              (Q : Subgroup (alternatingGroup (Fin 6))) ⊓
                (↑(x • Q) : Subgroup (alternatingGroup (Fin 6))) = ⊥} : ℝ) /
              (Fintype.card (alternatingGroup (Fin 6)) : ℝ) -
            (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤ C / 6)) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P := sylowWreath 2 6
  let Q := alternatingRestriction P
  have hPcard : Nat.card P = 16 := by
    change Nat.card (sylowWreathSubgroup 2 6) = 16
    rw [card_sylowWreathSubgroup 2 6]
    have hval := sub_one_mul_padicValNat_factorial_eq 2 6
    have hsum : (Nat.digits 2 6).sum = 2 := by decide
    rw [hsum] at hval
    have hpadic : padicValNat 2 (Nat.factorial 6) = 4 := by omega
    rw [hpadic]
    norm_num
  have hAcard : Nat.card (swapSubgroup P) = 8 := by
    rw [card_swapSubgroup P]
    norm_num
  have hstrict : swapSubgroup P < (P : Subgroup (Equiv.Perm (Fin 6))) := by
    refine lt_of_le_of_ne (swapSubgroup_le P) fun hEq ↦ ?_
    have hcard_eq : Nat.card (swapSubgroup P) = Nat.card P := by rw [hEq]
    omega
  let s₁ : iteratedCyclicWreath 2 1 :=
    (⟨fun _ ↦ 1, Multiplicative.ofAdd 1⟩ :
      TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 0)
        (Multiplicative (ZMod 2)) (ZMod 2))
  let w₁ : iteratedCyclicWreath 2 2 :=
    (⟨fun _ ↦ 1, Multiplicative.ofAdd 1⟩ :
      TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 1)
        (Multiplicative (ZMod 2)) (ZMod 2))
  let w₂ : iteratedCyclicWreath 2 2 :=
    (⟨fun b ↦ if b = 0 then s₁ else 1, 1⟩ :
      TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 1)
        (Multiplicative (ZMod 2)) (ZMod 2))
  let g₁ : SylowWreathCarrier 2 6 := fun r _ ↦
    if h : r.1 = 2 then cast (congrArg (iteratedCyclicWreath 2) h.symm) w₁ else 1
  let g₂ : SylowWreathCarrier 2 6 := fun r _ ↦
    if h : r.1 = 2 then cast (congrArg (iteratedCyclicWreath 2) h.symm) w₂ else 1
  let g₂' : SylowWreathCarrier 2 6 := fun r _ ↦
    if h2 : r.1 = 2 then cast (congrArg (iteratedCyclicWreath 2) h2.symm) w₂
    else if h1 : r.1 = 1 then cast (congrArg (iteratedCyclicWreath 2) h1.symm) s₁
    else 1
  let r2 : Fin (Nat.digits 2 6).length := ⟨2, by decide⟩
  let i0 : Fin (Nat.digits 2 6)[r2.1] := ⟨0, by decide⟩
  let t : BinaryTreeVertex 2 :=
    BinaryTreeVertex.child 0 (BinaryTreeVertex.child 0 BinaryTreeVertex.leaf)
  let u : BinaryForestVertex 6 := BinaryForestVertex.mk r2 i0 t
  have hw₁_0 : w₁ • (BinaryTreeVertex.child (0 : ZMod 2)
      (BinaryTreeVertex.child (0 : ZMod 2) BinaryTreeVertex.leaf)) =
      BinaryTreeVertex.child (1 : ZMod 2)
        (BinaryTreeVertex.child (0 : ZMod 2) BinaryTreeVertex.leaf) := by
    rw [BinaryTreeVertex.smul_child]
    have hr : wreathRight w₁ • (0 : ZMod 2) = 1 := by decide
    have hl : wreathLeft w₁ 1 = 1 := rfl
    rw [hr, hl, one_smul]
  have hw₂_0 : w₂ • (BinaryTreeVertex.child (0 : ZMod 2)
      (BinaryTreeVertex.child (0 : ZMod 2) BinaryTreeVertex.leaf)) =
      BinaryTreeVertex.child (0 : ZMod 2)
        (BinaryTreeVertex.child (1 : ZMod 2) BinaryTreeVertex.leaf) := by
    rw [BinaryTreeVertex.smul_child]
    have hr : wreathRight w₂ • (0 : ZMod 2) = 0 := by decide
    have hl : wreathLeft w₂ 0 = s₁ := rfl
    rw [hr, hl, BinaryTreeVertex.smul_child]
    have hrs : wreathRight s₁ • (0 : ZMod 2) = 1 := by decide
    have hls : wreathLeft s₁ 1 = 1 := rfl
    rw [hrs, hls, one_smul]
  have hw₁_01 : w₁ • (BinaryTreeVertex.child (0 : ZMod 2)
      (BinaryTreeVertex.child (1 : ZMod 2) BinaryTreeVertex.leaf)) =
      BinaryTreeVertex.child (1 : ZMod 2)
        (BinaryTreeVertex.child (1 : ZMod 2) BinaryTreeVertex.leaf) := by
    rw [BinaryTreeVertex.smul_child]
    have hr : wreathRight w₁ • (0 : ZMod 2) = 1 := by decide
    have hl : wreathLeft w₁ 1 = 1 := rfl
    rw [hr, hl, one_smul]
  have hw₂_10 : w₂ • (BinaryTreeVertex.child (1 : ZMod 2)
      (BinaryTreeVertex.child (0 : ZMod 2) BinaryTreeVertex.leaf)) =
      BinaryTreeVertex.child (1 : ZMod 2)
        (BinaryTreeVertex.child (0 : ZMod 2) BinaryTreeVertex.leaf) := by
    rw [BinaryTreeVertex.smul_child]
    have hr : wreathRight w₂ • (1 : ZMod 2) = 1 := by decide
    have hl : wreathLeft w₂ 1 = 1 := by
      change (if (1 : ZMod 2) = 0 then s₁ else 1) = 1
      simp
    rw [hr, hl, one_smul]
  have hg₁_r2 : g₁ r2 i0 = w₁ := by simp [g₁, r2]
  have hg₂_r2 : g₂ r2 i0 = w₂ := by simp [g₂, r2]
  have hg₂'_r2 : g₂' r2 i0 = w₂ := by simp [g₂', r2]
  have hg₁g₂_ne : g₁ * g₂ ≠ g₂ * g₁ := by
    intro h
    have hu := congrArg (fun g : SylowWreathCarrier 2 6 ↦ g • u) h
    simp only [mul_smul, u, BinaryForestVertex.smul_mk, hg₁_r2, hg₂_r2, t,
      hw₂_0, hw₁_01, hw₁_0, hw₂_10] at hu
    have ht : (1 : ZMod 2) = (0 : ZMod 2) := by
      have h1 := Sigma.mk.inj hu
      have h2 := Prod.mk.inj (eq_of_heq h1.2)
      exact BinaryTreeVertex.child.inj (BinaryTreeVertex.child.inj h2.2).2 |>.1
    exact absurd ht (by decide)
  have hg₁g₂'_ne : g₁ * g₂' ≠ g₂' * g₁ := by
    intro h
    have hu := congrArg (fun g : SylowWreathCarrier 2 6 ↦ g • u) h
    simp only [mul_smul, u, BinaryForestVertex.smul_mk, hg₁_r2, hg₂'_r2, t,
      hw₂_0, hw₁_01, hw₁_0, hw₂_10] at hu
    have ht : (1 : ZMod 2) = (0 : ZMod 2) := by
      have h1 := Sigma.mk.inj hu
      have h2 := Prod.mk.inj (eq_of_heq h1.2)
      exact BinaryTreeVertex.child.inj (BinaryTreeVertex.child.inj h2.2).2 |>.1
    exact absurd ht (by decide)
  have hP_noncomm :
      ∃ a ∈ (P : Subgroup (Equiv.Perm (Fin 6))),
        ∃ b ∈ (P : Subgroup (Equiv.Perm (Fin 6))), a * b ≠ b * a := by
    refine ⟨sylowWreathToPerm 2 6 g₁, ?_, sylowWreathToPerm 2 6 g₂, ?_, fun hmul ↦ ?_⟩
    · rw [coe_sylowWreath, mem_sylowWreathSubgroup_iff]
      exact ⟨g₁, rfl⟩
    · rw [coe_sylowWreath, mem_sylowWreathSubgroup_iff]
      exact ⟨g₂, rfl⟩
    · rw [← map_mul, ← map_mul] at hmul
      exact hg₁g₂_ne (sylowWreathToPerm_injective 2 6 hmul)
  have hQcard : Nat.card Q = 8 := by
    have hmul := card_perm_inter_alternating_mul_two (by decide : 2 ≤ 6) P
    have hequiv :
        ((P : Subgroup (Equiv.Perm (Fin 6))).subgroupOf (alternatingGroup (Fin 6))) ≃
          ↥((P : Subgroup (Equiv.Perm (Fin 6))) ⊓ alternatingGroup (Fin 6)) :=
      { toFun := fun g ↦ ⟨g.1.1, g.2, g.1.2⟩
        invFun := fun g ↦ ⟨⟨g.1, g.2.2⟩, g.2.1⟩
        left_inv := fun g ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun g ↦ Subtype.ext rfl }
    have hQeq : Nat.card Q =
        Nat.card ↥((P : Subgroup (Equiv.Perm (Fin 6))) ⊓ alternatingGroup (Fin 6)) :=
      Nat.card_congr hequiv
    omega
  have ha'_even : sylowWreathToPerm 2 6 g₁ ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hb'_even : sylowWreathToPerm 2 6 g₂' ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hQ_noncomm :
      ∃ a ∈ (Q : Subgroup (alternatingGroup (Fin 6))),
        ∃ b ∈ (Q : Subgroup (alternatingGroup (Fin 6))), a * b ≠ b * a := by
    refine ⟨⟨sylowWreathToPerm 2 6 g₁, ha'_even⟩, ?_,
      ⟨sylowWreathToPerm 2 6 g₂', hb'_even⟩, ?_, fun hmul ↦ ?_⟩
    · dsimp [Q]
      rw [Subgroup.mem_subgroupOf, coe_sylowWreath, mem_sylowWreathSubgroup_iff]
      exact ⟨g₁, rfl⟩
    · dsimp [Q]
      rw [Subgroup.mem_subgroupOf, coe_sylowWreath, mem_sylowWreathSubgroup_iff]
      exact ⟨g₂', rfl⟩
    · have hval := congrArg Subtype.val hmul
      change sylowWreathToPerm 2 6 g₁ * sylowWreathToPerm 2 6 g₂' =
        sylowWreathToPerm 2 6 g₂' * sylowWreathToPerm 2 6 g₁ at hval
      rw [← map_mul, ← map_mul] at hval
      exact hg₁g₂'_ne (sylowWreathToPerm_injective 2 6 hval)
  refine ⟨hPcard, hAcard, hstrict, hP_noncomm, hQcard, hQ_noncomm,
    fun C _ ↦ ⟨fun hS ↦ ?_, fun hA ↦ ?_⟩⟩
  · exact hS 6 (by decide) P
  · exact hA 6 (by decide) Q

end Papers.arxiv_2506_11609
