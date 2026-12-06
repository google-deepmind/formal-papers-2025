module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   many normalizers", arXiv:2503.22966, https://arxiv.org/abs/2503.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22966.Basic
public import Papers.arxiv_2503_22966.NonNormalizerCount
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Group
import Papers.arxiv_2503_22966.PrimeOrderGroups

/-!
# Classification of Non-ZM Finite Groups with Four Non-Normalizer Subgroups

This module formalizes Theorem 1.2(d) and Corollary 1.3 of Marius Tărnăuceanu's
*"Finite groups with many normalizers"* (`arXiv:2503.22966`) under standard Lean axioms:

1. **Subgroup and normalizer counts of $A_4$**:
   - `natCard_subgroup_alternatingGroup_fin_four`: $|L(A_4)| = 10$.
   - `natCard_normalizerSet_alternatingGroup_fin_four`: $|N_{A_4}| = 6$.
   - `natCard_nonNormalizerSet_alternatingGroup_fin_four`: $|L(A_4) \setminus N_{A_4}| = 4$.
   - `not_isZMGroup_alternatingGroup_fin_four`: $A_4$ is not a ZM-group.
2. **Classification of non-ZM finite groups with $|N_G| = |L(G)| - 4$**:
   - `natCard_normalizerSet_eq_sub_four_iff_of_not_isZMGroup`: if $G$ is a finite group that is
     not a ZM-group, then $|N_G| = |L(G)| - 4$ if and only if $G \cong \mathbb{Z}_{p^4}$ for some
     prime $p$, $G \cong \mathbb{Z}_2 \times \mathbb{Z}_2$, or $G \cong A_4$.
3. **Characterization of $A_4$**:
   - `mulEquiv_alternatingGroup_fin_four_iff_of_not_isMulCommutative`: $A_4$ is the unique finite
     non-abelian group $G$ satisfying $|N_G| = |L(G)| - 4$ and having at least one non-cyclic
     Sylow subgroup.

## Main declarations

- `Papers.arxiv_2503_22966.natCard_subgroup_alternatingGroup_fin_four`
- `Papers.arxiv_2503_22966.natCard_nonNormalizerSet_alternatingGroup_fin_four`
- `Papers.arxiv_2503_22966.natCard_normalizerSet_alternatingGroup_fin_four`
- `Papers.arxiv_2503_22966.not_isZMGroup_alternatingGroup_fin_four`
- `Papers.arxiv_2503_22966.natCard_normalizerSet_eq_sub_four_iff_of_not_isZMGroup`
- `Papers.arxiv_2503_22966.mulEquiv_alternatingGroup_fin_four_iff_of_not_isMulCommutative`

## Source correspondence

- `main.tex`:
  - Section 1 & Section 2 (`Theorem 1.2(d)`):
    `natCard_normalizerSet_eq_sub_four_iff_of_not_isZMGroup`.
  - Section 1 (`Corollary 1.3`):
    `mulEquiv_alternatingGroup_fin_four_iff_of_not_isMulCommutative`.

## Formalization notes

None.
-/

public section

open scoped IsMulCommutative Pointwise

namespace Papers.arxiv_2503_22966

/-! ### 1. Subgroup Lattice and Normalizer Counts of $A_4$ -/

section AlternatingGroupFinFour

private abbrev A4 := alternatingGroup (Fin 4)

private def s1 : A4 :=
  ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩

private def s2 : A4 :=
  ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 2, by decide, rfl⟩ ⟨1, 3, by decide, rfl⟩⟩

private def s3 : A4 :=
  ⟨Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 3, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩

private def c0 : A4 :=
  ⟨Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 2, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩

private def c1 : A4 :=
  ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 2, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩

private def c2 : A4 :=
  ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩ ⟨1, 3, by decide, rfl⟩⟩

private def c3 : A4 :=
  ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩

private lemma mem_zpowers_iff_of_orderOf_two {G : Type*} [Group G] {x y : G}
    (hx : orderOf x = 2) : y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
  constructor
  · intro hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hmod : x ^ k = x ^ (k % 2) := by rw [← zpow_mod_orderOf, hx]; rfl
    rw [hmod]
    have hnn : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
    have hlt : (k % 2).toNat < 2 := by omega
    rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
    interval_cases (k % 2).toNat
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro (rfl | h)
    · exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.mem_zpowers x

private lemma mem_zpowers_iff_of_orderOf_three {G : Type*} [Group G] {x y : G}
    (hx : orderOf x = 3) : y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x ∨ y = x ^ 2 := by
  constructor
  · intro hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hmod : x ^ k = x ^ (k % 3) := by rw [← zpow_mod_orderOf, hx]; rfl
    rw [hmod]
    have hnn : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
    have hlt : (k % 3).toNat < 3 := by omega
    rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
    interval_cases (k % 3).toNat
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | h | h)
    · exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.mem_zpowers x
    · rw [h]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 2

private lemma natCard_a4 : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private lemma a4_mem_cases (x : A4) :
    x = 1 ∨ x = s1 ∨ x = s2 ∨ x = s3 ∨
      x = c0 ∨ x = c0 ^ 2 ∨ x = c1 ∨ x = c1 ^ 2 ∨
      x = c2 ∨ x = c2 ^ 2 ∨ x = c3 ∨ x = c3 ^ 2 := by
  have huniv :
      ({1, s1, s2, s3, c0, c0 ^ 2, c1, c1 ^ 2, c2, c2 ^ 2, c3, c3 ^ 2} : Finset A4) =
        Finset.univ := by
    apply Finset.eq_univ_of_card
    have hcard : Fintype.card A4 = 12 := by rw [← Nat.card_eq_fintype_card, natCard_a4]
    rw [hcard]
    decide
  have hx : x ∈ ({1, s1, s2, s3, c0, c0 ^ 2, c1, c1 ^ 2, c2, c2 ^ 2, c3, c3 ^ 2} : Finset A4) :=
    huniv ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private def kleinSubgroupA4 : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = s1 ∨ x = s2 ∨ x = s3}
  mul_mem' := by rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  one_mem' := Or.inl rfl
  inv_mem' := by rintro a (rfl | rfl | rfl | rfl) <;> decide

private lemma natCard_kleinSubgroupA4 : Nat.card kleinSubgroupA4 = 4 := by
  have hcard4 : ({1, s1, s2, s3} : Finset A4).card = 4 := by decide
  have hset : (kleinSubgroupA4 : Set A4) = ({1, s1, s2, s3} : Finset A4) := by
    ext x; simp [kleinSubgroupA4]
  change Nat.card (kleinSubgroupA4 : Set A4) = 4
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, hcard4]

private lemma isMulCommutative_kleinSubgroupA4 : IsMulCommutative kleinSubgroupA4 := by
  refine .of_comm fun a b ↦ Subtype.ext ?_
  rcases a.2 with ha | ha | ha | ha <;> rcases b.2 with hb | hb | hb | hb <;>
    simp only [Subgroup.coe_mul, ha, hb] <;> decide

private lemma not_isCyclic_kleinSubgroupA4 : ¬ IsCyclic kleinSubgroupA4 := by
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kleinSubgroupA4)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : orderOf g = 4 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, natCard_kleinSubgroupA4]
  have hsq : g ^ 2 = 1 := by
    apply Subtype.ext
    change (g : A4) ^ 2 = 1
    rcases g.2 with h | h | h | h <;> rw [h] <;> decide
  have hdvd : 4 ∣ 2 := hord ▸ orderOf_dvd_of_pow_eq_one hsq
  omega

private lemma orderOf_involution_a4 {x : A4} (hx : x = s1 ∨ x = s2 ∨ x = s3) :
    orderOf x = 2 := by
  have hsq : x ^ 2 = 1 := by rcases hx with rfl | rfl | rfl <;> decide
  have hne : x ≠ 1 := by rcases hx with rfl | rfl | rfl <;> decide
  exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq)).resolve_left
    (orderOf_eq_one_iff.not.mpr hne)

private lemma orderOf_threeCycle_a4 {x : A4}
    (hx : x = c0 ∨ x = c0 ^ 2 ∨ x = c1 ∨ x = c1 ^ 2 ∨
      x = c2 ∨ x = c2 ^ 2 ∨ x = c3 ∨ x = c3 ^ 2) :
    orderOf x = 3 := by
  have hcub : x ^ 3 = 1 := by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hne : x ≠ 1 := by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hcub)).resolve_left
    (orderOf_eq_one_iff.not.mpr hne)

private lemma no_subgroup_card_six_a4 (H : Subgroup A4) : Nat.card H ≠ 6 := by
  have hS9_card : ({1, c0, c0 ^ 2, c1, c1 ^ 2, c2, c2 ^ 2, c3, c3 ^ 2} : Finset A4).card = 9 := by
    decide
  classical
  intro hcard
  have hidx : H.index = 2 := by
    have hmul := H.card_mul_index
    rw [hcard, natCard_a4] at hmul
    omega
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx
  let _ := Fintype.ofFinite (A4 ⧸ H)
  have hquot_card : Fintype.card (A4 ⧸ H) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  have hsq_mem : ∀ x : A4, x ^ 2 ∈ H := fun x ↦ by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hquot_card]
    exact pow_card_eq_one
  let S9 : Finset A4 := {1, c0, c0 ^ 2, c1, c1 ^ 2, c2, c2 ^ 2, c3, c3 ^ 2}
  have hsub : ∀ x ∈ S9, x ∈ H := by
    intro x hx
    simp only [S9, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact (show (c0 ^ 2) ^ 2 = c0 by decide) ▸ hsq_mem (c0 ^ 2)
    · exact hsq_mem c0
    · exact (show (c1 ^ 2) ^ 2 = c1 by decide) ▸ hsq_mem (c1 ^ 2)
    · exact hsq_mem c1
    · exact (show (c2 ^ 2) ^ 2 = c2 by decide) ▸ hsq_mem (c2 ^ 2)
    · exact hsq_mem c2
    · exact (show (c3 ^ 2) ^ 2 = c3 by decide) ▸ hsq_mem (c3 ^ 2)
    · exact hsq_mem c3
  have hle : S9.card ≤ Nat.card H := by
    rw [← Set.ncard_coe_finset]
    change _ ≤ Nat.card (H : Set A4)
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (fun x hx ↦ hsub x (Finset.mem_coe.mp hx)) (Set.toFinite _)
  have hS9_eq : S9.card = 9 := hS9_card
  omega

private lemma normalizer_zpowers_s1 :
    Subgroup.normalizer (Subgroup.zpowers s1 : Set A4) = kleinSubgroupA4 := by
  have hs1_le : Subgroup.zpowers s1 ≤ kleinSubgroupA4 :=
    Subgroup.zpowers_le.mpr (Or.inr (Or.inl rfl))
  have hle : kleinSubgroupA4 ≤ Subgroup.normalizer (Subgroup.zpowers s1 : Set A4) := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hcomm : ∀ y ∈ kleinSubgroupA4, g * y = y * g := fun y hy ↦
      congrArg Subtype.val (isMulCommutative_kleinSubgroupA4.is_comm.comm ⟨g, hg⟩ ⟨y, hy⟩)
    constructor
    · intro hx; rw [hcomm x (hs1_le hx), mul_inv_cancel_right]; exact hx
    · intro hx
      have h1 : g * x * g⁻¹ = x := by
        have h2 := hcomm (g * x * g⁻¹) (hs1_le hx)
        have h3 : g * (g * x * g⁻¹) * g⁻¹ = (g * x * g⁻¹) * (g * g⁻¹) := by
          rw [h2]; group
        simp only [mul_inv_cancel, mul_one] at h3
        calc g * x * g⁻¹ = g⁻¹ * (g * (g * x * g⁻¹) * g⁻¹) * g := by group
          _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [h3]
          _ = x := by group
      exact h1 ▸ hx
  have hne_top : Subgroup.normalizer (Subgroup.zpowers s1 : Set A4) ≠ ⊤ := by
    intro htop
    have hc0 : c0 ∈ Subgroup.normalizer (Subgroup.zpowers s1 : Set A4) :=
      htop ▸ Subgroup.mem_top c0
    have hmem : c0 * s1 * c0⁻¹ ∈ Subgroup.zpowers s1 :=
      (Subgroup.mem_normalizer_iff.mp hc0 s1).mp (Subgroup.mem_zpowers s1)
    rw [mem_zpowers_iff_of_orderOf_two (orderOf_involution_a4 (Or.inl rfl))] at hmem
    rcases hmem with h | h <;> exact absurd h (by decide)
  have hdvd1 : 4 ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4)) := by
    have h := Subgroup.card_dvd_of_le hle
    rwa [natCard_kleinSubgroupA4] at h
  have hdvd2 : Nat.card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4)) ∣ 12 := by
    have h := Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4))
    rwa [natCard_a4] at h
  have hne12 : Nat.card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4)) ≠ 12 := fun h ↦
    hne_top (Subgroup.eq_top_of_card_eq _ (h.trans natCard_a4.symm))
  have hcard4 : Nat.card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4)) = 4 := by
    have hle12 : Nat.card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4)) ≤ 12 :=
      Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < Nat.card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4)) := Nat.card_pos
    interval_cases h : Nat.card (Subgroup.normalizer (Subgroup.zpowers s1 : Set A4)) <;>
      simp_all
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [natCard_kleinSubgroupA4, hcard4])).symm

private lemma normalizer_zpowers_threeCycle {x : A4} (hx : x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3) :
    Subgroup.normalizer (Subgroup.zpowers x : Set A4) = Subgroup.zpowers x := by
  have hord : orderOf x = 3 :=
    orderOf_threeCycle_a4 (by rcases hx with rfl | rfl | rfl | rfl <;> simp)
  have hne_top : Subgroup.normalizer (Subgroup.zpowers x : Set A4) ≠ ⊤ := by
    intro htop
    have hs1 : s1 ∈ Subgroup.normalizer (Subgroup.zpowers x : Set A4) :=
      htop ▸ Subgroup.mem_top s1
    have hmem : s1 * x * s1⁻¹ ∈ Subgroup.zpowers x :=
      (Subgroup.mem_normalizer_iff.mp hs1 x).mp (Subgroup.mem_zpowers x)
    rw [mem_zpowers_iff_of_orderOf_three hord] at hmem
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hmem with h | h | h <;>
      exact absurd h (by decide)
  have hcard_x : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hord]
  have hdvd1 : 3 ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) := by
    have h := Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := Subgroup.zpowers x))
    rwa [hcard_x] at h
  have hdvd2 : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) ∣ 12 := by
    have h := Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (Subgroup.zpowers x : Set A4))
    rwa [natCard_a4] at h
  have hne6 : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) ≠ 6 :=
    no_subgroup_card_six_a4 _
  have hne12 : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) ≠ 12 := fun h ↦
    hne_top (Subgroup.eq_top_of_card_eq _ (h.trans natCard_a4.symm))
  have hcard3 : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) = 3 := by
    have hle12 : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) ≤ 12 :=
      Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) := Nat.card_pos
    interval_cases h : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set A4)) <;>
      simp_all
  exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [hcard_x, hcard3])).symm

private def a4Subgroup : Fin 10 → Subgroup A4
  | 0 => ⊥
  | 1 => Subgroup.zpowers s1
  | 2 => Subgroup.zpowers s2
  | 3 => Subgroup.zpowers s3
  | 4 => kleinSubgroupA4
  | 5 => Subgroup.zpowers c0
  | 6 => Subgroup.zpowers c1
  | 7 => Subgroup.zpowers c2
  | 8 => Subgroup.zpowers c3
  | 9 => ⊤

private lemma a4Subgroup_card : ∀ i : Fin 10,
    Nat.card (a4Subgroup i) = ![1, 2, 2, 2, 4, 3, 3, 3, 3, 12] i := by
  intro i
  fin_cases i
  · exact Subgroup.card_bot
  · exact (Nat.card_zpowers s1).trans (orderOf_involution_a4 (Or.inl rfl))
  · exact (Nat.card_zpowers s2).trans (orderOf_involution_a4 (Or.inr (Or.inl rfl)))
  · exact (Nat.card_zpowers s3).trans (orderOf_involution_a4 (Or.inr (Or.inr rfl)))
  · exact natCard_kleinSubgroupA4
  · exact (Nat.card_zpowers c0).trans (orderOf_threeCycle_a4 (Or.inl rfl))
  · exact (Nat.card_zpowers c1).trans (orderOf_threeCycle_a4 (Or.inr (Or.inr (Or.inl rfl))))
  · exact (Nat.card_zpowers c2).trans
      (orderOf_threeCycle_a4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact (Nat.card_zpowers c3).trans
      (orderOf_threeCycle_a4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Subgroup.card_top.trans natCard_a4

private lemma a4Subgroup_inj : Function.Injective a4Subgroup := by
  have hne2 : ∀ {x y : A4}, (y = s1 ∨ y = s2 ∨ y = s3) → x ≠ 1 → x ≠ y →
      Subgroup.zpowers x ≠ Subgroup.zpowers y := fun {x y} hy h1 hxy heq ↦ by
    have hmem : x ∈ Subgroup.zpowers y := heq ▸ Subgroup.mem_zpowers x
    rcases (mem_zpowers_iff_of_orderOf_two (orderOf_involution_a4 hy)).mp hmem with h | h
    · exact h1 h
    · exact hxy h
  have hne3 : ∀ {x y : A4}, (y = c0 ∨ y = c1 ∨ y = c2 ∨ y = c3) → x ≠ 1 → x ≠ y → x ≠ y ^ 2 →
      Subgroup.zpowers x ≠ Subgroup.zpowers y := fun {x y} hy h1 hxy hxy2 heq ↦ by
    have hmem : x ∈ Subgroup.zpowers y := heq ▸ Subgroup.mem_zpowers x
    have hord : orderOf y = 3 :=
      orderOf_threeCycle_a4 (by rcases hy with rfl | rfl | rfl | rfl <;> simp)
    rcases (mem_zpowers_iff_of_orderOf_three hord).mp hmem with h | h | h
    · exact h1 h
    · exact hxy h
    · exact hxy2 h
  intro i j hij
  have hc : ![1, 2, 2, 2, 4, 3, 3, 3, 3, 12] i = ![1, 2, 2, 2, 4, 3, 3, 3, 3, 12] j := by
    rw [← a4Subgroup_card i, ← a4Subgroup_card j, hij]
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hc (by decide)
    | exact absurd hij (hne2 (by simp) (by decide) (by decide))
    | exact absurd hij (hne3 (by simp) (by decide) (by decide) (by decide))

private lemma a4Subgroup_surj : Function.Surjective a4Subgroup := by
  have hsq3 : ∀ {x : A4}, (x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3) →
      Subgroup.zpowers (x ^ 2) = Subgroup.zpowers x := fun {x} hx ↦ by
    have h1 : orderOf x = 3 :=
      orderOf_threeCycle_a4 (by rcases hx with rfl | rfl | rfl | rfl <;> simp)
    have h2 : orderOf (x ^ 2) = 3 :=
      orderOf_threeCycle_a4 (by rcases hx with rfl | rfl | rfl | rfl <;> simp)
    exact Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 2))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, h1, h2])
  intro H
  have hdvd : Nat.card H ∣ 12 := natCard_a4 ▸ Subgroup.card_subgroup_dvd_card H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle : Nat.card H ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  have hne6 : Nat.card H ≠ 6 := no_subgroup_card_six_a4 H
  interval_cases hcard : Nat.card H
  · exact ⟨0, (Subgroup.card_eq_one.mp hcard).symm⟩
  · obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      ((Subgroup.one_lt_card_iff_ne_bot H).mp (by omega))
    have hx_ne : (x : A4) ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
    have hx_ord : orderOf (x : A4) = 2 := by
      have hd : orderOf (x : A4) ∣ 2 := by
        have := Subgroup.orderOf_coe x ▸ orderOf_dvd_natCard x
        rwa [hcard] at this
      exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (orderOf_eq_one_iff.not.mpr hx_ne)
    have hHeq : Subgroup.zpowers (x : A4) = H :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.2)
        (by rw [Nat.card_zpowers, hx_ord, hcard])
    rcases a4_mem_cases (x : A4) with h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h hx_ne
    · exact ⟨1, by simpa [a4Subgroup, h] using hHeq⟩
    · exact ⟨2, by simpa [a4Subgroup, h] using hHeq⟩
    · exact ⟨3, by simpa [a4Subgroup, h] using hHeq⟩
    all_goals have := orderOf_threeCycle_a4 (x := (x : A4)) (by rw [h]; simp); omega
  · obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      ((Subgroup.one_lt_card_iff_ne_bot H).mp (by omega))
    have hx_ne : (x : A4) ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
    have hx_ord : orderOf (x : A4) = 3 := by
      have hd : orderOf (x : A4) ∣ 3 := by
        have := Subgroup.orderOf_coe x ▸ orderOf_dvd_natCard x
        rwa [hcard] at this
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left
        (orderOf_eq_one_iff.not.mpr hx_ne)
    have hHeq : Subgroup.zpowers (x : A4) = H :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.2)
        (by rw [Nat.card_zpowers, hx_ord, hcard])
    rcases a4_mem_cases (x : A4) with h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h hx_ne
    · have := orderOf_involution_a4 (Or.inl h); omega
    · have := orderOf_involution_a4 (Or.inr (Or.inl h)); omega
    · have := orderOf_involution_a4 (Or.inr (Or.inr h)); omega
    · exact ⟨5, by simpa [a4Subgroup, h] using hHeq⟩
    · exact ⟨5, by simpa [a4Subgroup, h, hsq3 (Or.inl rfl)] using hHeq⟩
    · exact ⟨6, by simpa [a4Subgroup, h] using hHeq⟩
    · exact ⟨6, by simpa [a4Subgroup, h, hsq3 (Or.inr (Or.inl rfl))] using hHeq⟩
    · exact ⟨7, by simpa [a4Subgroup, h] using hHeq⟩
    · exact ⟨7, by simpa [a4Subgroup, h, hsq3 (Or.inr (Or.inr (Or.inl rfl)))] using hHeq⟩
    · exact ⟨8, by simpa [a4Subgroup, h] using hHeq⟩
    · exact ⟨8, by simpa [a4Subgroup, h, hsq3 (Or.inr (Or.inr (Or.inr rfl)))] using hHeq⟩
  · have hle_V4 : H ≤ kleinSubgroupA4 := by
      intro x hx
      have hord_dvd : orderOf x ∣ 4 := by
        have := Subgroup.orderOf_coe ⟨x, hx⟩ ▸ orderOf_dvd_natCard (⟨x, hx⟩ : H)
        rwa [hcard] at this
      rcases a4_mem_cases x with rfl | rfl | rfl | rfl | h | h | h | h | h | h | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      all_goals
        have h3' : orderOf x = 3 := orderOf_threeCycle_a4 (by rw [h]; simp)
        rw [h3'] at hord_dvd
        exact absurd hord_dvd (by decide)
    exact ⟨4, (Subgroup.eq_of_le_of_card_ge hle_V4 (by rw [natCard_kleinSubgroupA4, hcard])).symm⟩
  all_goals first
    | omega
    | exact ⟨9, (Subgroup.eq_top_of_card_eq H (hcard.trans natCard_a4.symm)).symm⟩

/-- The alternating group $A_4$ has exactly $10$ subgroups. -/
theorem natCard_subgroup_alternatingGroup_fin_four :
    Nat.card (Subgroup (alternatingGroup (Fin 4))) = 10 := by
  rw [← Nat.card_congr (Equiv.ofBijective a4Subgroup ⟨a4Subgroup_inj, a4Subgroup_surj⟩),
    Nat.card_fin]

/-- The alternating group $A_4$ has exactly $4$ non-normalizer subgroups (namely the four proper
subgroups of its normal Klein four-subgroup). -/
theorem natCard_nonNormalizerSet_alternatingGroup_fin_four :
    Nat.card (nonNormalizerSet (alternatingGroup (Fin 4))) = 4 := by
  have hmem_iff : ∀ i : Fin 10, a4Subgroup i ∈ nonNormalizerSet A4 ↔ i.1 < 4 := by
    intro i
    have hlt_klein : ∀ j : Fin 4, a4Subgroup ⟨j.1, by omega⟩ < kleinSubgroupA4 := fun j ↦ by
      refine lt_of_le_of_ne ?_ fun heq ↦ by
        have hc := congrArg (fun K : Subgroup A4 ↦ Nat.card K) heq
        rw [a4Subgroup_card, natCard_kleinSubgroupA4] at hc
        fin_cases j <;> simp at hc
      fin_cases j
      · exact bot_le
      · exact Subgroup.zpowers_le.mpr (Or.inr (Or.inl rfl))
      · exact Subgroup.zpowers_le.mpr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Subgroup.zpowers_le.mpr (Or.inr (Or.inr (Or.inr rfl)))
    constructor
    · intro hi
      rw [mem_nonNormalizerSet_iff] at hi
      by_contra hge
      fin_cases i
      · simp at hge
      · simp at hge
      · simp at hge
      · simp at hge
      · exact hi _ normalizer_zpowers_s1
      · exact hi _ (normalizer_zpowers_threeCycle (Or.inl rfl))
      · exact hi _ (normalizer_zpowers_threeCycle (Or.inr (Or.inl rfl)))
      · exact hi _ (normalizer_zpowers_threeCycle (Or.inr (Or.inr (Or.inl rfl))))
      · exact hi _ (normalizer_zpowers_threeCycle (Or.inr (Or.inr (Or.inr rfl))))
      · obtain ⟨L, hL⟩ := (mem_normalizerSet_iff A4 ⊤).mp (top_mem_normalizerSet A4)
        exact hi L hL
    · intro hi
      exact not_mem_normalizerSet_of_lt_isMulCommutative isMulCommutative_kleinSubgroupA4
        (hlt_klein ⟨i.1, hi⟩)
  let f : Fin 4 → nonNormalizerSet A4 := fun j ↦
    ⟨a4Subgroup ⟨j.1, by omega⟩, (hmem_iff ⟨j.1, by omega⟩).mpr j.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun j₁ j₂ h ↦ Fin.ext ?_, fun ⟨H, hH⟩ ↦ ?_⟩
    · have h10 : (⟨j₁.1, by omega⟩ : Fin 10) = ⟨j₂.1, by omega⟩ :=
        a4Subgroup_inj (congrArg Subtype.val h)
      exact congrArg (fun k : Fin 10 ↦ k.1) h10
    · obtain ⟨i, rfl⟩ := a4Subgroup_surj H
      exact ⟨⟨i.1, (hmem_iff i).mp hH⟩, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- The alternating group $A_4$ has exactly $6$ normalizer subgroups. -/
theorem natCard_normalizerSet_alternatingGroup_fin_four :
    Nat.card (normalizerSet (alternatingGroup (Fin 4))) = 6 := by
  have hadd := natCard_nonNormalizerSet_add_natCard_normalizerSet (G := alternatingGroup (Fin 4))
  rw [natCard_nonNormalizerSet_alternatingGroup_fin_four,
    natCard_subgroup_alternatingGroup_fin_four] at hadd
  omega

/-- The alternating group $A_4$ is not a ZM-group because its Sylow $2$-subgroup is non-cyclic. -/
theorem not_isZMGroup_alternatingGroup_fin_four : ¬ IsZMGroup (alternatingGroup (Fin 4)) := by
  intro hZM
  have : IsZGroup A4 := hZM.isZGroup
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP2 : IsPGroup 2 kleinSubgroupA4 :=
    IsPGroup.of_card (p := 2) (n := 2) (by rw [natCard_kleinSubgroupA4]; rfl)
  exact not_isCyclic_kleinSubgroupA4 (IsPGroup.isCyclic_of_isZGroup hP2)

end AlternatingGroupFinFour

/-! ### 2. Structural Helpers for Groups with Four Non-Normalizer Subgroups -/

section ClassificationHelpers

private lemma natCard_normalizerSet_eq_sub_four_iff {G : Type*} [Group G] [Finite G] :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 4 ↔
      Nat.card (nonNormalizerSet G) = 4 := by
  rw [natCard_normalizerSet_eq_sub_iff 4]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hadd := natCard_nonNormalizerSet_add_natCard_normalizerSet (G := G)
  have h1 := one_le_natCard_normalizerSet G
  omega

private lemma exists_prime_pow_four_of_card_divisors_eq_five {n : ℕ}
    (h : n.divisors.card = 5) : ∃ p : ℕ, p.Prime ∧ n = p ^ 4 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at h
  have hn1 : n ≠ 1 := by rintro rfl; simp at h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  let a := n.factorization p
  have ha_pos : 0 < a := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
  let m := n / p ^ a
  have hmul : p ^ a * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hcop : Nat.Coprime (p ^ a) m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0)).pow_left a
  have hdiv_mul : 5 = (a + 1) * m.divisors.card := by
    rw [← h, ← hmul, hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map,
      Finset.card_range]
  have ha_eq : a = 4 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨m.divisors.card, hdiv_mul⟩ with h1 | h5
    · omega
    · omega
  have hm_div : m.divisors.card = 1 := by rw [ha_eq] at hdiv_mul; omega
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0] at hm_div; simp at hm_div
  have hm1 : m = 1 := by
    by_contra hm_ne1
    have h2 : 2 ≤ m.divisors.card := Finset.one_lt_card.mpr
      ⟨1, Nat.one_mem_divisors.mpr hm0, m, Nat.mem_divisors_self m hm0, Ne.symm hm_ne1⟩
    omega
  exact ⟨p, hp, by rw [← hmul, ha_eq, hm1, mul_one]⟩

private lemma mulEquiv_multiplicative_zmod_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {n : ℕ} (hn : 0 < n) (hcard : Nat.card G = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hg_ord : orderOf g = n := by rw [← Nat.card_zpowers, htop, Subgroup.card_top, hcard]
  have hpow_mod : ∀ k : ℕ, g ^ (k % n) = g ^ k := fun k ↦ by
    rw [← hg_ord, pow_mod_orderOf]
  let f : Multiplicative (ZMod n) →* G :=
    { toFun := fun x ↦ g ^ (Multiplicative.toAdd x).val
      map_one' := by change g ^ (0 : ZMod n).val = 1; rw [ZMod.val_zero, pow_zero]
      map_mul' := fun x y ↦ by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, hpow_mod, pow_add] }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hpow_eq : ∀ a b : ℕ, a < orderOf g → b < orderOf g → g ^ a = g ^ b → a = b := by
      intro a b ha hb hab
      wlog hle : a ≤ b generalizing a b
      · exact (this b a hb ha hab.symm (le_of_not_ge hle)).symm
      have h1 : g ^ (b - a) = 1 := mul_left_cancel
        (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hab])
      have hdvd : orderOf g ∣ b - a := orderOf_dvd_of_pow_eq_one h1
      have hsub : b - a = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        omega
      omega
    exact Multiplicative.toAdd.injective (ZMod.val_injective n
      (hpow_eq _ _ (by rw [hg_ord]; exact ZMod.val_lt _)
        (by rw [hg_ord]; exact ZMod.val_lt _) hxy))
  let _ := Fintype.ofFinite G
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
      rw [Fintype.card_multiplicative, ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  exact ⟨(MulEquiv.ofBijective f hf_bij).symm⟩

private lemma isMulCommutative_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsMulCommutative A) : IsMulCommutative B :=
  .of_comm fun x y ↦ by
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul, h.is_comm.comm a b, map_mul]

private lemma klein_card_and_sq {G : Type*} [Group G] {H : Subgroup G}
    (eH : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* H) :
    Nat.card H = 4 ∧ ∀ x ∈ H, x ^ 2 = 1 := by
  refine ⟨by rw [← Nat.card_congr eH.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card], fun x hx ↦ ?_⟩
  have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have h1 : (eH.symm ⟨x, hx⟩) ^ 2 = 1 := by
    rcases eH.symm ⟨x, hx⟩ with ⟨a, b⟩
    apply Prod.ext
    · exact Multiplicative.toAdd.injective (by simpa [sq] using hz2 (Multiplicative.toAdd a))
    · exact Multiplicative.toAdd.injective (by simpa [sq] using hz2 (Multiplicative.toAdd b))
  have h2 : (⟨x, hx⟩ : H) ^ 2 = 1 := by simpa [map_pow, map_one] using congrArg eH h1
  exact congrArg Subtype.val h2

private lemma isMulCommutative_sup_zpowers {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hH : IsMulCommutative H) (hcomm : ∀ h ∈ H, Commute h x) :
    IsMulCommutative (H ⊔ Subgroup.zpowers x : Subgroup G) := by
  refine .of_comm fun u v ↦ Subtype.ext ?_
  have hu : u.1 ∈ Subgroup.closure ((H : Set G) ∪ (Subgroup.zpowers x : Set G)) :=
    Subgroup.sup_eq_closure H _ ▸ u.2
  have hv : v.1 ∈ Subgroup.closure ((H : Set G) ∪ (Subgroup.zpowers x : Set G)) :=
    Subgroup.sup_eq_closure H _ ▸ v.2
  refine Subgroup.closure_induction₂ (p := fun a b _ _ ↦ Commute a b)
    (fun a b ha hb ↦ ?_) (fun a _ ↦ Commute.one_left a) (fun a _ ↦ Commute.one_right a)
    (fun _ _ _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ _ _ _ _ h1 h2 ↦ h1.mul_right h2)
    (fun _ _ _ _ h ↦ h.inv_left) (fun _ _ _ _ h ↦ h.inv_right) hu hv
  rcases ha with haH | hax <;> rcases hb with hbH | hbx
  · exact congrArg Subtype.val (hH.is_comm.comm ⟨a, haH⟩ ⟨b, hbH⟩)
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hbx; exact (hcomm a haH).zpow_right k
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hax; exact ((hcomm b hbH).zpow_right k).symm
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hax
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hbx
    exact Commute.zpow_zpow_self x k m

private lemma orderOf_pow_div_eq {G : Type*} [Group G] [Finite G] (g : G) {k : ℕ}
    (hk : k ∣ orderOf g) (hk0 : 0 < k) : orderOf (g ^ (orderOf g / k)) = k := by
  have hord : 0 < orderOf g := orderOf_pos g
  rw [orderOf_pow' g (Nat.div_pos (Nat.le_of_dvd hord hk) hk0).ne',
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk), Nat.div_div_self hk hord.ne']

private lemma le_of_isPGroup_of_normal_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hPn : (P : Subgroup G).Normal)
    {C : Subgroup G} (hC : IsPGroup p C) : C ≤ (P : Subgroup G) := by
  obtain ⟨Q, hCQ⟩ := hC.exists_le_sylow
  have := P.unique_of_normal hPn
  exact Subsingleton.elim Q P ▸ hCQ

private lemma eq_of_lt_of_card_four_eight {G : Type*} [Group G] [Finite G] {H M K : Subgroup G}
    (hH : Nat.card H = 4) (hK : Nat.card K = 8) (hHM : H < M) (hMK : M ≤ K) : M = K := by
  have hgt4 : 4 < Nat.card M :=
    Nat.lt_of_le_of_ne (hH ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hHM.le))
      fun hc ↦ hHM.ne (Subgroup.eq_of_le_of_card_ge hHM.le (by rw [hH, ← hc]))
  have hdvd8 : Nat.card M ∣ 8 := hK ▸ Subgroup.card_dvd_of_le hMK
  have hle8 : Nat.card M ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
  have hM8 : Nat.card M = 8 := by interval_cases h : Nat.card M <;> simp_all
  exact Subgroup.eq_of_le_of_card_ge hMK (by rw [hK, hM8])

private lemma mem_four_elem_subgroup {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hcard : Nat.card H = 4) {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (hb2 : b ^ 2 = 1) :
    ∀ x ∈ H, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  classical
  let S : Finset H := {1, ⟨a, ha⟩, ⟨b, hb⟩, ⟨a * b, H.mul_mem ha hb⟩}
  have h1a : (1 : H) ≠ ⟨a, ha⟩ := fun h ↦ ha1 (congrArg Subtype.val h).symm
  have h1b : (1 : H) ≠ ⟨b, hb⟩ := fun h ↦ hb1 (congrArg Subtype.val h).symm
  have h1ab : (1 : H) ≠ ⟨a * b, H.mul_mem ha hb⟩ := fun h ↦ by
    have hval : a * b = 1 := (congrArg Subtype.val h).symm
    exact hab ((mul_eq_one_iff_eq_inv.mp hval).trans
      (inv_eq_of_mul_eq_one_right (by rw [← sq, hb2])))
  have hab' : (⟨a, ha⟩ : H) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
  have ha_ab : (⟨a, ha⟩ : H) ≠ ⟨a * b, H.mul_mem ha hb⟩ := fun h ↦
    hb1 (mul_left_cancel ((mul_one a).trans (congrArg Subtype.val h))).symm
  have hb_ab : (⟨b, hb⟩ : H) ≠ ⟨a * b, H.mul_mem ha hb⟩ := fun h ↦
    ha1 (mul_right_cancel ((one_mul b).trans (congrArg Subtype.val h))).symm
  have hScard : S.card = 4 := by
    simp only [S, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton, not_or,
      h1a, h1b, h1ab, hab', ha_ab, hb_ab, not_false_eq_true, and_self, Finset.card_singleton]
  let _ := Fintype.ofFinite H
  have huniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (by rw [hScard, ← Nat.card_eq_fintype_card, hcard])
  intro x hx
  have hmem : (⟨x, hx⟩ : H) ∈ S := huniv ▸ Finset.mem_univ _
  simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hmem
  rcases hmem with h1 | h2 | h3 | h4
  · exact Or.inl (congrArg Subtype.val h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

private lemma nonNormalizerSet_eq_lt_klein {G : Type*} [Group G] [Finite G]
    (h4 : Nat.card (nonNormalizerSet G) = 4)
    {H : Subgroup G} (eH : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* H) :
    nonNormalizerSet G = {M : Subgroup G | M < H} := by
  classical
  have hH_comm : IsMulCommutative H := isMulCommutative_of_mulEquiv eH inferInstance
  let S : Set (Subgroup G) := {M : Subgroup G | M < H}
  have hsub : S ⊆ nonNormalizerSet G := fun M hM ↦
    not_mem_normalizerSet_of_lt_isMulCommutative hH_comm hM
  let e : {M : Subgroup H // M < ⊤} ≃ S :=
    { toFun := fun M ↦ ⟨M.1.map H.subtype, lt_of_le_of_ne (Subgroup.map_subtype_le M.1) fun heq ↦
        M.2.ne (top_unique fun x _ ↦ by
          have hx : (x : G) ∈ M.1.map H.subtype := by rw [heq]; exact x.2
          obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
          exact H.subtype_injective hyx ▸ hy)⟩
      invFun := fun M ↦ ⟨M.1.subgroupOf H, lt_of_le_of_ne le_top fun htop ↦
        M.2.ne (Subgroup.eq_of_le_of_card_ge M.2.le (by
          have h1 := congrArg (fun K : Subgroup H ↦ Nat.card K) htop
          rw [Subgroup.card_top] at h1
          have h2 : Nat.card ((M.1.subgroupOf H).map H.subtype) = Nat.card (M.1.subgroupOf H) :=
            Subgroup.card_map_of_injective H.subtype_injective
          rw [Subgroup.map_subgroupOf_eq_of_le M.2.le, h1] at h2
          exact h2.symm.le))⟩
      left_inv := fun M ↦
        Subtype.ext (Subgroup.comap_map_eq_self_of_injective H.subtype_injective _)
      right_inv := fun M ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le M.2.le) }
  have hlt_card : Nat.card {M : Subgroup H // M < ⊤} = Nat.card (Subgroup H) - 1 := by
    have hdiff : ({M : Subgroup H | M < ⊤} : Set (Subgroup H)) = Set.univ \ {⊤} := by
      ext M; simp [lt_top_iff_ne_top]
    change Nat.card ({M : Subgroup H | M < ⊤} : Set (Subgroup H)) = Nat.card (Subgroup H) - 1
    rw [Nat.card_coe_set_eq, hdiff, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ]
  have hS_card : S.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, hlt_card,
      natCard_subgroup_eq_of_mulEquiv eH.symm, natCard_subgroup_elemAbelian_sq Nat.prime_two]
  have hN_card : (nonNormalizerSet G).ncard = 4 := by rwa [← Nat.card_coe_set_eq]
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm

private lemma normal_and_eq_sylow_of_nonNormalizerSet_eq_lt {G : Type*} [Group G] [Finite G]
    {P : Sylow 2 G} {H : Subgroup G} (hHP : H ≤ (P : Subgroup G))
    (eH : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* H)
    (heq : nonNormalizerSet G = {M : Subgroup G | M < H}) :
    H.Normal ∧ H = (P : Subgroup G) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH_comm : IsMulCommutative H := isMulCommutative_of_mulEquiv eH inferInstance
  obtain ⟨hH_card, hH_sq⟩ := klein_card_and_sq eH
  have hH_norm : H.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    by_cases hx1 : x = 1
    · simp [hx1, H.one_mem]
    · let y := g * x * g⁻¹
      have hy1 : y ≠ 1 := fun h ↦ hx1 (by
        calc x = g⁻¹ * y * g := by simp only [y]; group
          _ = g⁻¹ * 1 * g := by rw [h]
          _ = 1 := by group)
      have hyord : orderOf y = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp
          (orderOf_dvd_of_pow_eq_one (by simp [y, conj_pow, hH_sq x hx]))).resolve_left
            (orderOf_eq_one_iff.not.mpr hy1)
      let H' : Subgroup G := H.map (MulAut.conj g).toMonoidHom
      have eH' : H ≃* H' := Subgroup.equivMapOfInjective H _ (MulAut.conj g).injective
      have hH'_card : Nat.card H' = 4 := (Nat.card_congr eH'.toEquiv).symm.trans hH_card
      have hzp_lt : Subgroup.zpowers y < H' :=
        lt_of_le_of_ne (Subgroup.zpowers_le.mpr ⟨x, hx, rfl⟩) fun heq' ↦ by
          have hc := congrArg (fun K : Subgroup G ↦ Nat.card K) heq'
          rw [Nat.card_zpowers, hyord, hH'_card] at hc
          omega
      have hmem_nn : Subgroup.zpowers y ∈ nonNormalizerSet G :=
        not_mem_normalizerSet_of_lt_isMulCommutative
          (isMulCommutative_of_mulEquiv eH' hH_comm) hzp_lt
      rw [heq] at hmem_nn
      exact (Set.mem_ofPred_eq.mp hmem_nn).le (Subgroup.mem_zpowers y)
  refine ⟨hH_norm, ?_⟩
  by_contra hne
  have hH_lt_P : H < (P : Subgroup G) := lt_of_le_of_ne hHP hne
  let HP : Subgroup (P : Subgroup G) := H.subgroupOf (P : Subgroup G)
  have : HP.Normal := ⟨fun a ha b ↦ hH_norm.conj_mem a.1 ha b.1⟩
  let Q := ↥(P : Subgroup G) ⧸ HP
  have : Nontrivial Q := QuotientGroup.nontrivial_iff.mpr fun htop ↦
    hH_lt_P.not_ge fun x hx ↦ by
      have : (⟨x, hx⟩ : (P : Subgroup G)) ∈ HP := by rw [htop]; exact Subgroup.mem_top _
      exact this
  obtain ⟨k, hk⟩ := (P.isPGroup.to_quotient HP).exists_card_eq
  have hk0 : k ≠ 0 := fun h0 ↦ (Finite.one_lt_card (α := Q)).ne' (by simpa [h0] using hk)
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' 2 (hk ▸ dvd_pow_self 2 hk0)
  let Lbar : Subgroup Q := Subgroup.zpowers u
  let LP : Subgroup (P : Subgroup G) := Lbar.comap (QuotientGroup.mk' HP)
  let K : Subgroup G := LP.map (P : Subgroup G).subtype
  have hHP_le_LP : HP ≤ LP := fun x hx ↦ by
    change QuotientGroup.mk x ∈ Lbar
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact Lbar.one_mem
  have hH_le_K : H ≤ K := fun x hx ↦ ⟨⟨x, hHP hx⟩, hHP_le_LP hx, rfl⟩
  have hLP_card : Nat.card LP = 8 := by
    let φ : LP →* Lbar :=
      { toFun := fun x ↦ ⟨QuotientGroup.mk' HP x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _) }
    have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective HP q
      exact ⟨⟨x, hq⟩, rfl⟩
    have hker : φ.ker = HP.subgroupOf LP := by
      ext x
      simp only [φ, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, MonoidHom.coe_mk,
        OneHom.coe_mk, QuotientGroup.mk'_apply, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff x.1
    have hq2 : Nat.card (LP ⧸ φ.ker) = 2 := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
        Nat.card_zpowers, hu_ord]
    have hk4 : Nat.card φ.ker = 4 := by
      rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHP_le_LP).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHP).toEquiv, hH_card]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [hq2, hk4] at hmul
    exact hmul
  have hK_card : Nat.card K = 8 := by
    rw [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective, hLP_card]
  have hH_lt_K : H < K := lt_of_le_of_ne hH_le_K fun h ↦ by
    have hc := congrArg (fun M : Subgroup G ↦ Nat.card M) h
    rw [hH_card, hK_card] at hc
    omega
  by_cases hK_comm : IsMulCommutative K
  · have hH_nn : H ∈ nonNormalizerSet G :=
      not_mem_normalizerSet_of_lt_isMulCommutative hK_comm hH_lt_K
    rw [heq] at hH_nn
    exact (Set.mem_ofPred_eq.mp hH_nn).ne rfl
  · have hK_2 : IsPGroup 2 K := IsPGroup.of_card (p := 2) (n := 3) (by rw [hK_card]; rfl)
    have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by rw [hK_card]; omega)
    have : Nontrivial (Subgroup.center K) := hK_2.center_nontrivial
    obtain ⟨c, hc1⟩ := exists_ne (1 : Subgroup.center K)
    obtain ⟨j, hj⟩ := (hK_2.to_subgroup (Subgroup.center K)).exists_orderOf_eq_pow c
    have hj0 : j ≠ 0 := fun h ↦ hc1 (orderOf_eq_one_iff.mp (by rw [hj, h, pow_zero]))
    let zK : K := c.1 ^ (2 ^ (j - 1))
    have hzK_cent : zK ∈ Subgroup.center K := (Subgroup.center K).pow_mem c.2 _
    have hzK_ord : orderOf zK = 2 := by
      rw [orderOf_pow, Subgroup.orderOf_coe, hj, Nat.gcd_eq_right (pow_dvd_pow 2 (by omega)),
        Nat.pow_div (by omega) (by decide), show j - (j - 1) = 1 by omega, pow_one]
    let z : G := zK.1
    have hzK_mem : z ∈ K := zK.2
    have hz_ord : orderOf z = 2 := by
      change orderOf (zK : G) = 2; rw [Subgroup.orderOf_coe, hzK_ord]
    have hz_ne1 : z ≠ 1 := orderOf_eq_one_iff.not.mp (by omega)
    have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
    have hz_comm_K : ∀ w ∈ K, Commute w z := fun w hw ↦
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hzK_cent ⟨w, hw⟩)
    have hz_mem_H : z ∈ H := by
      by_contra hzH
      let M : Subgroup G := H ⊔ Subgroup.zpowers z
      have hM_eq_K : M = K := eq_of_lt_of_card_four_eight hH_card hK_card
        (lt_of_le_of_ne le_sup_left fun h ↦
          hzH (h ▸ (le_sup_right : Subgroup.zpowers z ≤ M) (Subgroup.mem_zpowers z)))
        (sup_le hH_le_K (Subgroup.zpowers_le.mpr hzK_mem))
      exact hK_comm (hM_eq_K ▸ isMulCommutative_sup_zpowers hH_comm
        (fun h hh ↦ hz_comm_K h (hH_le_K hh)))
    obtain ⟨x, hxK, hxH⟩ : ∃ x ∈ K, x ∉ H := by
      by_contra hall; push Not at hall; exact hH_lt_K.not_ge hall
    have hx_sq_H : x ^ 2 ∈ H := by
      let S₁ : Set G := (H : Set G)
      let S₂ : Set G := (fun h ↦ x * h) '' S₁
      have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun a ha1 ⟨b, hb1, hab⟩ ↦
        hxH (by
          have : x = a * b⁻¹ := by rw [← hab]; group
          rw [this]; exact H.mul_mem ha1 (H.inv_mem hb1))
      have hS₁_card : S₁.ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact hH_card
      have hS₂_card : S₂.ncard = 4 := by
        rw [Set.ncard_image_of_injective _ (mul_right_injective x), hS₁_card]
      have hunion_sub : S₁ ∪ S₂ ⊆ (K : Set G) := by
        rintro a (ha | ⟨b, hb, rfl⟩)
        · exact hH_le_K ha
        · exact K.mul_mem hxK (hH_le_K hb)
      have hunion_card : (S₁ ∪ S₂).ncard = 8 := by
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS₁_card, hS₂_card]
      have hK_ncard : (K : Set G).ncard = 8 := by rw [← Nat.card_coe_set_eq]; exact hK_card
      have hunion_eq : S₁ ∪ S₂ = (K : Set G) :=
        Set.eq_of_subset_of_ncard_le hunion_sub (by omega) (Set.toFinite _)
      have hx2_mem : x ^ 2 ∈ S₁ ∪ S₂ := hunion_eq ▸ K.pow_mem hxK 2
      rcases hx2_mem with h1 | ⟨b, hb, hxb⟩
      · exact h1
      · exfalso
        have hbx : b = x := mul_left_cancel (hxb.trans (sq x))
        exact hxH (hbx ▸ hb)
    have hex_u : ∃ u ∈ H, x * u * x⁻¹ ≠ u := by
      by_contra hall
      push Not at hall
      have hcomm_x : ∀ h ∈ H, Commute h x := fun h hh ↦ by
        rw [commute_iff_eq]
        calc h * x = (x * h * x⁻¹) * x := by rw [hall h hh]
          _ = x * h := by group
      let M : Subgroup G := H ⊔ Subgroup.zpowers x
      have hM_eq_K : M = K := eq_of_lt_of_card_four_eight hH_card hK_card
        (lt_of_le_of_ne le_sup_left fun h ↦
          hxH (h ▸ (le_sup_right : Subgroup.zpowers x ≤ M) (Subgroup.mem_zpowers x)))
        (sup_le hH_le_K (Subgroup.zpowers_le.mpr hxK))
      exact hK_comm (hM_eq_K ▸ isMulCommutative_sup_zpowers hH_comm hcomm_x)
    obtain ⟨u, huH, hxu_ne⟩ := hex_u
    have hu_ne1 : u ≠ 1 := fun h ↦ hxu_ne (by simp [h])
    have hu_nez : u ≠ z := fun h ↦ hxu_ne (by rw [h, (hz_comm_K x hxK).eq, mul_inv_cancel_right])
    have hH_cases := mem_four_elem_subgroup hH_card huH hz_mem_H hu_ne1 hz_ne1 hu_nez hz_sq
    have hconj_z : x * z * x⁻¹ = z := by rw [(hz_comm_K x hxK).eq, mul_inv_cancel_right]
    have hconj_u : x * u * x⁻¹ = u * z := by
      rcases hH_cases (x * u * x⁻¹) (hH_norm.conj_mem u huH x) with h1 | h2 | h3 | h4
      · exact absurd (by calc u = x⁻¹ * (x * u * x⁻¹) * x := by group
          _ = x⁻¹ * 1 * x := by rw [h1]
          _ = 1 := by group) hu_ne1
      · exact absurd h2 hxu_ne
      · exact absurd (by calc u = x⁻¹ * (x * u * x⁻¹) * x := by group
          _ = x⁻¹ * (x * z * x⁻¹) * x := by rw [h3, hconj_z]
          _ = z := by group) hu_nez
      · exact h4
    have hx_sq_cases : x ^ 2 = 1 ∨ x ^ 2 = z := by
      have hconj_x2 : x * x ^ 2 * x⁻¹ = x ^ 2 := by group
      rcases hH_cases (x ^ 2) hx_sq_H with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · rw [h2] at hconj_x2; exact absurd hconj_x2 hxu_ne
      · exact Or.inr h3
      · exfalso
        have hconj_uz : x * (u * z) * x⁻¹ = u := by
          calc x * (u * z) * x⁻¹ = (x * u * x⁻¹) * (x * z * x⁻¹) := by group
            _ = (u * z) * z := by rw [hconj_u, hconj_z]
            _ = u * z ^ 2 := by rw [mul_assoc, sq]
            _ = u := by rw [hz_sq, mul_one]
        rw [h4, hconj_uz] at hconj_x2
        exact hz_ne1 (mul_left_cancel ((mul_one u).trans hconj_x2)).symm
    let y : G := if x ^ 2 = 1 then x else x * u
    have hyK : y ∈ K := by
      dsimp only [y]; split_ifs
      · exact hxK
      · exact K.mul_mem hxK (hH_le_K huH)
    have hyH : y ∉ H := by
      dsimp only [y]; split_ifs
      · exact hxH
      · intro hxuH; exact hxH (by simpa using H.mul_mem hxuH (H.inv_mem huH))
    have hy_sq : y ^ 2 = 1 := by
      dsimp only [y]; split_ifs with hx2
      · exact hx2
      · have hx2z : x ^ 2 = z := hx_sq_cases.resolve_left hx2
        calc (x * u) ^ 2 = (x * u * x⁻¹) * x ^ 2 * u := by rw [sq, sq]; group
          _ = (u * z) * z * u := by rw [hconj_u, hx2z]
          _ = u * z ^ 2 * u := by rw [sq]; group
          _ = u ^ 2 := by rw [hz_sq, mul_one, sq]
          _ = 1 := hH_sq u huH
    let A : Subgroup G := Subgroup.zpowers y ⊔ Subgroup.zpowers z
    have hA_comm : IsMulCommutative A := by
      refine isMulCommutative_sup_zpowers inferInstance fun h hh ↦ ?_
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      exact (hz_comm_K y hyK).zpow_left k
    have hy_ord : orderOf y = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hy_sq)).resolve_left
        (orderOf_eq_one_iff.not.mpr fun h1 ↦ hyH (h1 ▸ H.one_mem))
    have hz_not_mem_y : z ∉ Subgroup.zpowers y := by
      rw [mem_zpowers_iff_of_orderOf_two hy_ord]
      rintro (h1 | h2)
      · exact hz_ne1 h1
      · exact hyH (h2 ▸ hz_mem_H)
    have hzp_lt_A : Subgroup.zpowers y < A :=
      lt_of_le_of_ne le_sup_left fun h ↦
        hz_not_mem_y (h ▸ (le_sup_right : Subgroup.zpowers z ≤ A) (Subgroup.mem_zpowers z))
    have hy_nn : Subgroup.zpowers y ∈ nonNormalizerSet G :=
      not_mem_normalizerSet_of_lt_isMulCommutative hA_comm hzp_lt_A
    rw [heq] at hy_nn
    exact hyH ((Set.mem_ofPred_eq.mp hy_nn).le (Subgroup.mem_zpowers y))

private lemma hasPrimeOrderElements_of_nonNormalizerSet_eq_lt {G : Type*} [Group G] [Finite G]
    {P : Sylow 2 G} {H : Subgroup G} (hHP_eq : H = (P : Subgroup G)) (hH_norm : H.Normal)
    (hH_card : Nat.card H = 4) (hH_sq : ∀ x ∈ H, x ^ 2 = 1)
    (heq : nonNormalizerSet G = {M : Subgroup G | M < H}) :
    HasPrimeOrderElements G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP_norm : (P : Subgroup G).Normal := hHP_eq ▸ hH_norm
  rw [hasPrimeOrderElements_iff]
  intro g hg
  by_contra hnotp
  have hg_pos : 0 < orderOf g := orderOf_pos g
  have hg_gt1 : 1 < orderOf g :=
    Nat.lt_of_le_of_ne hg_pos (Ne.symm (orderOf_eq_one_iff.not.mpr hg))
  have hprime_dvd_two : ∀ {q : ℕ}, q.Prime → q ∣ orderOf g → q < orderOf g → q = 2 := by
    intro q hq hqdvd hqlt
    let Q := Subgroup.zpowers (g ^ (orderOf g / q))
    have hQ_card : Nat.card Q = q := by
      rw [Nat.card_zpowers, orderOf_pow_div_eq g hqdvd hq.pos]
    have hQ_lt : Q < Subgroup.zpowers g :=
      lt_of_le_of_ne (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _))
        fun h ↦ by
          have hc := congrArg (fun M : Subgroup G ↦ Nat.card M) h
          rw [hQ_card, Nat.card_zpowers] at hc
          omega
    have hQ_nn : Q ∈ nonNormalizerSet G :=
      not_mem_normalizerSet_of_lt_isMulCommutative inferInstance hQ_lt
    rw [heq] at hQ_nn
    have hq_dvd4 : q ∣ 4 := by
      have := Subgroup.card_dvd_of_le (Set.mem_ofPred_eq.mp hQ_nn).le
      rwa [hQ_card, hH_card] at this
    exact ((Nat.dvd_prime Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (by simpa using hq_dvd4 : q ∣ 2 ^ 2))).resolve_left hq.ne_one
  let r := (orderOf g).minFac
  have hr : r.Prime := Nat.minFac_prime hg_gt1.ne'
  have hr_dvd : r ∣ orderOf g := Nat.minFac_dvd (orderOf g)
  have hr_lt : r < orderOf g :=
    Nat.lt_of_le_of_ne (Nat.le_of_dvd hg_pos hr_dvd) fun h ↦ hnotp (h ▸ hr)
  have hr2 : r = 2 := hprime_dvd_two hr hr_dvd hr_lt
  have h2_dvd : 2 ∣ orderOf g := hr2 ▸ hr_dvd
  have h2_lt : 2 < orderOf g := hr2 ▸ hr_lt
  let m := orderOf g / 2
  have hm_gt1 : 1 < m := by
    obtain ⟨k, hk⟩ := h2_dvd
    have : m = k := by simp [m, hk]
    omega
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm_gt1.ne'
  have h2q_dvd : 2 * q ∣ orderOf g := by
    obtain ⟨t, ht⟩ := Nat.minFac_dvd m
    refine ⟨t, ?_⟩
    have hm2 : 2 * m = orderOf g := Nat.mul_div_cancel' h2_dvd
    calc orderOf g = 2 * m := hm2.symm
      _ = 2 * (q * t) := by rw [ht]
      _ = 2 * q * t := by ring
  by_cases hq2 : q = 2
  · have h4_dvd : 4 ∣ orderOf g := by simpa [hq2] using h2q_dvd
    let x := g ^ (orderOf g / 4)
    have hx_ord : orderOf x = 4 := orderOf_pow_div_eq g h4_dvd (by decide)
    have hC2 : IsPGroup 2 (Subgroup.zpowers x) :=
      IsPGroup.of_card (p := 2) (n := 2) (by rw [Nat.card_zpowers, hx_ord]; rfl)
    have hx_sq : x ^ 2 = 1 :=
      hH_sq x ((hHP_eq.symm ▸ le_of_isPGroup_of_normal_sylow P hP_norm hC2)
        (Subgroup.mem_zpowers x))
    have hdvd : 4 ∣ 2 := hx_ord ▸ orderOf_dvd_of_pow_eq_one hx_sq
    omega
  · have hq_lt : q < orderOf g := by
      have hle := Nat.le_of_dvd hg_pos h2q_dvd
      have := hq.pos
      omega
    exact hq2 (hprime_dvd_two hq (dvd_trans (dvd_mul_left q 2) h2q_dvd) hq_lt)

private lemma mulEquiv_alternatingGroup_fin_four_of_order_twelve {G : Type*} [Group G] [Finite G]
    (hcard12 : Nat.card G = 12) (hPrime : HasPrimeOrderElements G)
    {P : Sylow 2 G} {H : Subgroup G} (hHP_eq : H = (P : Subgroup G)) (hH_norm : H.Normal)
    (hH_card : Nat.card H = 4) (hH_sq : ∀ x ∈ H, x ^ 2 = 1) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP_norm : (P : Subgroup G).Normal := hHP_eq ▸ hH_norm
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have hQ_card : Nat.card (Q : Subgroup G) = 3 := by
    rw [Q.card_eq_multiplicity, hcard12]
    have h12 : (12 : ℕ).factorization 3 = 1 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three]
      simp
    rw [h12, pow_one]
  have hQ_idx : (Q : Subgroup G).index = 4 := by
    have hmul := (Q : Subgroup G).card_mul_index
    rw [hQ_card, hcard12] at hmul
    omega
  have hQ_not_norm : ¬ (Q : Subgroup G).Normal := by
    intro hQ_norm
    obtain ⟨h₀, hh₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      ((Subgroup.one_lt_card_iff_ne_bot H).mp (by omega))
    obtain ⟨q₀, hq₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      ((Subgroup.one_lt_card_iff_ne_bot (Q : Subgroup G)).mp (by omega))
    have hh₀_ne : (h₀ : G) ≠ 1 := fun h ↦ hh₀1 (Subtype.ext h)
    have hq₀_ne : (q₀ : G) ≠ 1 := fun h ↦ hq₀1 (Subtype.ext h)
    have hcomm_memH : (h₀ : G) * (q₀ : G) * (h₀ : G)⁻¹ * (q₀ : G)⁻¹ ∈ H := by
      simpa [mul_assoc] using
        H.mul_mem h₀.2 (hH_norm.conj_mem (h₀ : G)⁻¹ (H.inv_mem h₀.2) (q₀ : G))
    have hcomm_memQ : (h₀ : G) * (q₀ : G) * (h₀ : G)⁻¹ * (q₀ : G)⁻¹ ∈ (Q : Subgroup G) :=
      (Q : Subgroup G).mul_mem (hQ_norm.conj_mem (q₀ : G) q₀.2 (h₀ : G))
        ((Q : Subgroup G).inv_mem q₀.2)
    have hdisj : Disjoint H (Q : Subgroup G) := by
      rw [disjoint_iff]
      have h1 : Nat.card (H ⊓ (Q : Subgroup G) : Subgroup G) ∣ 4 := by
        have h := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ (Q : Subgroup G) ≤ H)
        rwa [hH_card] at h
      have h2 : Nat.card (H ⊓ (Q : Subgroup G) : Subgroup G) ∣ 3 := by
        have h := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ (Q : Subgroup G) ≤ (Q : Subgroup G))
        rwa [hQ_card] at h
      exact Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_one
        (by simpa [show Nat.gcd 4 3 = 1 by decide] using Nat.dvd_gcd h1 h2))
    have hcomm1 : (h₀ : G) * (q₀ : G) * (h₀ : G)⁻¹ * (q₀ : G)⁻¹ = 1 :=
      Subgroup.disjoint_def.mp hdisj hcomm_memH hcomm_memQ
    have hcomm : Commute (h₀ : G) (q₀ : G) := by
      rw [commute_iff_eq]
      calc (h₀ : G) * (q₀ : G) = ((h₀ : G) * (q₀ : G) * (h₀ : G)⁻¹ * (q₀ : G)⁻¹) *
            ((q₀ : G) * (h₀ : G)) := by group
        _ = (q₀ : G) * (h₀ : G) := by rw [hcomm1, one_mul]
    have hord_h : orderOf (h₀ : G) = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one (hH_sq h₀.1 h₀.2))).resolve_left
          (orderOf_eq_one_iff.not.mpr hh₀_ne)
    have hord_q : orderOf (q₀ : G) = 3 := by
      have hd : orderOf (q₀ : G) ∣ 3 := by
        have h := Subgroup.orderOf_coe q₀ ▸ orderOf_dvd_natCard q₀
        rwa [hQ_card] at h
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left
        (orderOf_eq_one_iff.not.mpr hq₀_ne)
    have := hPrime.orderOf_eq_of_commute hh₀_ne hq₀_ne hcomm
    omega
  let ψ : G →* Equiv.Perm (G ⧸ (Q : Subgroup G)) :=
    MulAction.toPermHom G (G ⧸ (Q : Subgroup G))
  have hker_le : ψ.ker ≤ (Q : Subgroup G) := fun g hg ↦ by
    have hfix : ψ g (QuotientGroup.mk 1 : G ⧸ (Q : Subgroup G)) = QuotientGroup.mk 1 := by
      rw [MonoidHom.mem_ker.mp hg, Equiv.Perm.one_apply]
    have hmk : (QuotientGroup.mk g : G ⧸ (Q : Subgroup G)) = QuotientGroup.mk 1 := by
      simpa [ψ, MulAction.toPermHom_apply] using hfix
    have hinv : g⁻¹ * 1 ∈ (Q : Subgroup G) := QuotientGroup.eq.mp hmk
    simpa using (Q : Subgroup G).inv_mem hinv
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have hdvd : Nat.card ψ.ker ∣ 3 := by
      have h := Subgroup.card_dvd_of_le hker_le
      rwa [hQ_card] at h
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact Subgroup.card_eq_one.mp h1
    · exfalso
      have hker_eq : ψ.ker = (Q : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge hker_le (by rw [hQ_card, h3])
      exact hQ_not_norm (hker_eq ▸ ψ.normal_ker)
  let e4 : (G ⧸ (Q : Subgroup G)) ≃ Fin 4 :=
    Finite.equivFinOfCardEq (by rwa [← Subgroup.index_eq_card])
  let ePerm : Equiv.Perm (G ⧸ (Q : Subgroup G)) ≃* Equiv.Perm (Fin 4) :=
    { toEquiv := Equiv.permCongr e4
      map_mul' := fun σ τ ↦ by ext i; simp [Equiv.permCongr_apply] }
  let ι : G →* Equiv.Perm (Fin 4) := ePerm.toMonoidHom.comp ψ
  have hι_inj : Function.Injective ι := ePerm.injective.comp hψ_inj
  have hι_mem : ∀ g : G, ι g ∈ alternatingGroup (Fin 4) := by
    let s : G →* ℤˣ := Equiv.Perm.sign.comp ι
    obtain ⟨q₀, hq₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      ((Subgroup.one_lt_card_iff_ne_bot (Q : Subgroup G)).mp (by omega))
    have hq₀_ne : (q₀ : G) ≠ 1 := fun h ↦ hq₀1 (Subtype.ext h)
    have hq₀_ord : orderOf (q₀ : G) = 3 := by
      have hd : orderOf (q₀ : G) ∣ 3 := by
        have h := Subgroup.orderOf_coe q₀ ▸ orderOf_dvd_natCard q₀
        rwa [hQ_card] at h
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left
        (orderOf_eq_one_iff.not.mpr hq₀_ne)
    intro g
    rw [Equiv.Perm.mem_alternatingGroup]
    change s g = 1
    by_cases hgH : g ∈ H
    · by_cases hg1 : g = 1
      · rw [hg1, map_one]
      · have hg_ord : orderOf g = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp
            (orderOf_dvd_of_pow_eq_one (hH_sq g hgH))).resolve_left
              (orderOf_eq_one_iff.not.mpr hg1)
        let g₁ := (q₀ : G) * g * (q₀ : G)⁻¹
        let g₂ := (q₀ : G) * g₁ * (q₀ : G)⁻¹
        have hg₁H : g₁ ∈ H := hH_norm.conj_mem g hgH (q₀ : G)
        have hg₂H : g₂ ∈ H := hH_norm.conj_mem g₁ hg₁H (q₀ : G)
        have hg₁_ne1 : g₁ ≠ 1 := fun h ↦ hg1 (by
          calc g = (q₀ : G)⁻¹ * g₁ * (q₀ : G) := by simp only [g₁]; group
            _ = (q₀ : G)⁻¹ * 1 * (q₀ : G) := by rw [h]
            _ = 1 := by group)
        have hg₁_neg : g₁ ≠ g := fun h ↦ by
          have hcomm : Commute (q₀ : G) g := by
            rw [commute_iff_eq]
            calc (q₀ : G) * g = g₁ * (q₀ : G) := by simp only [g₁]; group
              _ = g * (q₀ : G) := by rw [h]
          have := hPrime.orderOf_eq_of_commute hq₀_ne hg1 hcomm
          omega
        have hg₂_ne1 : g₂ ≠ 1 := fun h ↦ hg₁_ne1 (by
          calc g₁ = (q₀ : G)⁻¹ * g₂ * (q₀ : G) := by simp only [g₂]; group
            _ = (q₀ : G)⁻¹ * 1 * (q₀ : G) := by rw [h]
            _ = 1 := by group)
        have hg₂_neg₁ : g₂ ≠ g₁ := fun h ↦ hg₁_neg (by
          calc g₁ = (q₀ : G)⁻¹ * g₂ * (q₀ : G) := by simp only [g₂]; group
            _ = (q₀ : G)⁻¹ * g₁ * (q₀ : G) := by rw [h]
            _ = g := by simp only [g₁]; group)
        have hg₂_neg : g₂ ≠ g := fun h ↦ by
          have hq3 : (q₀ : G) ^ 3 = 1 :=
            (congrArg (fun k ↦ (q₀ : G) ^ k) hq₀_ord.symm).trans (pow_orderOf_eq_one (q₀ : G))
          have hqinv : (q₀ : G) ^ 2 = (q₀ : G)⁻¹ :=
            eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hq3)
          have h2 : (q₀ : G)⁻¹ * g * (q₀ : G) = g := by
            calc (q₀ : G)⁻¹ * g * (q₀ : G) = (q₀ : G) ^ 2 * g * ((q₀ : G) ^ 2)⁻¹ := by
                  rw [hqinv, inv_inv]
              _ = g₂ := by simp only [g₂, g₁, sq]; group
              _ = g := h
          exact hg₁_neg (by
            calc g₁ = (q₀ : G) * ((q₀ : G)⁻¹ * g * (q₀ : G)) * (q₀ : G)⁻¹ := by rw [h2]
              _ = g := by group)
        have hg₂_eq : g₂ = g * g₁ := by
          rcases mem_four_elem_subgroup hH_card hgH hg₁H hg1 hg₁_ne1 hg₁_neg.symm
              (hH_sq g₁ hg₁H) g₂ hg₂H with h | h | h | h
          · exact absurd h hg₂_ne1
          · exact absurd h hg₂_neg
          · exact absurd h hg₂_neg₁
          · exact h
        have hs1 : s g₁ = s g := by
          simp only [g₁, map_mul, map_inv]
          rw [mul_comm (s (q₀ : G)) (s g), mul_assoc, mul_inv_cancel, mul_one]
        have hs2 : s g₂ = s g := by
          have h1 : s g₂ = s g₁ := by
            simp only [g₂, map_mul, map_inv]
            rw [mul_comm (s (q₀ : G)) (s g₁), mul_assoc, mul_inv_cancel, mul_one]
          exact h1.trans hs1
        have hsq : s g * 1 = s g * s g := by
          calc s g * 1 = s g₂ := by rw [mul_one, hs2]
            _ = s (g * g₁) := by rw [hg₂_eq]
            _ = s g * s g₁ := map_mul s g g₁
            _ = s g * s g := by rw [hs1]
        exact (mul_left_cancel hsq).symm
    · have hg1 : g ≠ 1 := fun h ↦ hgH (h ▸ H.one_mem)
      have hgp : (orderOf g).Prime := hPrime g hg1
      have hg_ne2 : orderOf g ≠ 2 := fun h2 ↦ by
        have hC2 : IsPGroup 2 (Subgroup.zpowers g) :=
          IsPGroup.of_card (p := 2) (n := 1) (by rw [Nat.card_zpowers, h2, pow_one])
        exact hgH
          ((hHP_eq.symm ▸ le_of_isPGroup_of_normal_sylow P hP_norm hC2) (Subgroup.mem_zpowers g))
      have hg_dvd12 : orderOf g ∣ 12 := hcard12 ▸ orderOf_dvd_natCard g
      have hg_ord3 : orderOf g = 3 := by
        have hle12 : orderOf g ≤ 12 := Nat.le_of_dvd (by decide) hg_dvd12
        have hpos : 0 < orderOf g := orderOf_pos g
        interval_cases h : orderOf g
        all_goals try exact absurd hgp (by decide)
        all_goals try exact absurd hg_dvd12 (by decide)
        · exact absurd rfl hg_ne2
        · rfl
      have hs3 : (s g) ^ 3 = 1 := by
        rw [← map_pow, ← hg_ord3, pow_orderOf_eq_one, map_one]
      rcases Int.units_eq_one_or (s g) with h1 | hm1
      · exact h1
      · rw [hm1] at hs3; exact absurd hs3 (by decide)
  let ι' : G →* alternatingGroup (Fin 4) := ι.codRestrict (alternatingGroup (Fin 4)) hι_mem
  let _ := Fintype.ofFinite G
  have hι'_bij : Function.Bijective ι' :=
    (Fintype.bijective_iff_injective_and_card ι').mpr
      ⟨fun a b hab ↦ hι_inj (congrArg Subtype.val hab), by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard12, natCard_a4]⟩
  exact ⟨MulEquiv.ofBijective ι' hι'_bij⟩

end ClassificationHelpers

/-! ### 3. Main Classification Theorems -/

section MainResults

/-- A finite group $G$ that is not a ZM-group satisfies $|N_G| = |L(G)| - 4$ if and only if
$G \cong \mathbb{Z}_{p^4}$ for some prime $p$, $G \cong \mathbb{Z}_2 \times \mathbb{Z}_2$, or
$G \cong A_4$. -/
theorem natCard_normalizerSet_eq_sub_four_iff_of_not_isZMGroup
    {G : Type*} [Group G] [Finite G] (hZM : ¬ IsZMGroup G) :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 4 ↔
      (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ 4)))) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  rw [natCard_normalizerSet_eq_sub_four_iff]
  constructor
  · intro h4
    by_cases hZ : IsZGroup G
    · have : IsMulCommutative G := by
        by_contra hnc; exact hZM ((isZMGroup_iff G).mpr ⟨‹Finite G›, hnc, hZ⟩)
      have : Group.IsNilpotent G := inferInstance
      have : IsCyclic G := inferInstance
      have hdiv := natCard_nonNormalizerSet_of_isCyclic G
      rw [h4] at hdiv
      have h1_le : 1 ≤ (Nat.card G).divisors.card :=
        Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.card_pos (α := G)).ne'⟩
      have hdiv5 : (Nat.card G).divisors.card = 5 := by omega
      obtain ⟨p, hp, hcard_eq⟩ := exists_prime_pow_four_of_card_divisors_eq_five hdiv5
      exact Or.inl ⟨p, hp,
        mulEquiv_multiplicative_zmod_of_isCyclic (pow_pos hp.pos 4) hcard_eq⟩
    · have hex : ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, ¬ IsCyclic (P : Subgroup G) := by
        by_contra hall; push Not at hall; exact hZ ⟨fun p hp P ↦ hall p hp P⟩
      obtain ⟨p, hp, P, hP_nc⟩ := hex
      have : Fact p.Prime := ⟨hp⟩
      have hex_elem : ∃ K : Subgroup (P : Subgroup G),
          Nonempty (K ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
        by_contra hno
        have hno' : ∀ K : Subgroup (P : Subgroup G),
            ¬ Nonempty (K ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
          fun K h ↦ hno ⟨K, h⟩
        by_cases hp2 : p = 2
        · have hP2 : IsPGroup 2 (P : Subgroup G) := hp2 ▸ P.isPGroup
          have hno2 : ∀ K : Subgroup (P : Subgroup G),
              ¬ Nonempty (K ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := hp2 ▸ hno'
          rcases IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hP2 hno2 with
            hcyc | ⟨k, hk, ⟨e⟩⟩
          · exact hP_nc hcyc
          · have h5 := five_le_natCard_nonNormalizerSet_of_quaternionGroup_two_pow hk
              (P : Subgroup G) e.symm
            omega
        · exact hP_nc (IsPGroup.isCyclic_of_odd_of_no_elemAbelian_sq hp2 P.isPGroup hno')
      obtain ⟨K, ⟨eK⟩⟩ := hex_elem
      let H : Subgroup G := K.map (P : Subgroup G).subtype
      have hHP : H ≤ (P : Subgroup G) := Subgroup.map_subtype_le K
      have eH : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* H :=
        eK.symm.trans (Subgroup.equivMapOfInjective K (P : Subgroup G).subtype
          (P : Subgroup G).subtype_injective)
      have hp_le : p + 2 ≤ 4 :=
        h4 ▸ prime_add_two_le_natCard_nonNormalizerSet_of_elemAbelian_sq hp H eH
      have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      have heq_nn : nonNormalizerSet G = {M : Subgroup G | M < H} :=
        nonNormalizerSet_eq_lt_klein h4 eH
      obtain ⟨hH_norm, hHP_eq⟩ := normal_and_eq_sylow_of_nonNormalizerSet_eq_lt hHP eH heq_nn
      by_cases hH_top : H = ⊤
      · exact Or.inr (Or.inl ⟨(Subgroup.topEquiv.symm.trans
          (MulEquiv.subgroupCongr hH_top.symm)).trans eH.symm⟩)
      · obtain ⟨hH_card, hH_sq⟩ := klein_card_and_sq eH
        have hPrime : HasPrimeOrderElements G :=
          hasPrimeOrderElements_of_nonNormalizerSet_eq_lt hHP_eq hH_norm hH_card hH_sq heq_nn
        have hH_comm : IsMulCommutative H := isMulCommutative_of_mulEquiv eH inferInstance
        let φ : G →* MulAut H := MulAut.conjNormal
        have hker : φ.ker = H := by
          apply le_antisymm
          · obtain ⟨h₀, hh₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
              ((Subgroup.one_lt_card_iff_ne_bot H).mp (by omega))
            have hh₀_ne : (h₀ : G) ≠ 1 := fun h ↦ hh₀1 (Subtype.ext h)
            have hh₀_ord : orderOf (h₀ : G) = 2 :=
              ((Nat.dvd_prime Nat.prime_two).mp
                (orderOf_dvd_of_pow_eq_one (hH_sq h₀.1 h₀.2))).resolve_left
                  (orderOf_eq_one_iff.not.mpr hh₀_ne)
            have hker2 : IsPGroup 2 φ.ker := by
              intro g
              by_cases hg1 : g = 1
              · exact ⟨0, by simp [hg1]⟩
              · have hgG : (g : G) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
                have hconj : (g : G) * (h₀ : G) * (g : G)⁻¹ = (h₀ : G) :=
                  congrArg (fun f : MulAut H ↦ (f h₀ : G)) (MonoidHom.mem_ker.mp g.2)
                have hcomm : Commute (g : G) (h₀ : G) := by
                  rw [commute_iff_eq]
                  calc (g : G) * (h₀ : G) = ((g : G) * (h₀ : G) * (g : G)⁻¹) * (g : G) := by group
                    _ = (h₀ : G) * (g : G) := by rw [hconj]
                have hord_g : orderOf (g : G) = 2 :=
                  (hPrime.orderOf_eq_of_commute hgG hh₀_ne hcomm).trans hh₀_ord
                exact ⟨1, Subtype.ext (by
                  rw [pow_one, Subgroup.coe_pow, ← hord_g, pow_orderOf_eq_one]; rfl)⟩
            have hleP : φ.ker ≤ (P : Subgroup G) :=
              le_of_isPGroup_of_normal_sylow P (hHP_eq ▸ hH_norm) hker2
            rwa [← hHP_eq] at hleP
          · intro x hx
            rw [MonoidHom.mem_ker]
            ext y
            have hcomm : x * (y : G) = (y : G) * x :=
              congrArg Subtype.val (hH_comm.is_comm.comm ⟨x, hx⟩ y)
            change x * (y : G) * x⁻¹ = (y : G)
            rw [hcomm, mul_inv_cancel_right]
        let m := Nat.card (G ⧸ H)
        have hm_gt1 : 1 < m := by
          have : Nontrivial (G ⧸ H) := QuotientGroup.nontrivial_iff.mpr hH_top
          exact Finite.one_lt_card
        have hm_mul : Nat.card G = m * 4 := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
          rwa [hH_card] at hmul
        have hm_odd : ¬ 2 ∣ m := by
          have hP_card : Nat.card (P : Subgroup G) = 4 := hHP_eq ▸ hH_card
          have hidx_eq : (P : Subgroup G).index = m := by
            have h1 := (P : Subgroup G).card_mul_index
            rw [hP_card, hm_mul] at h1
            omega
          exact hidx_eq ▸ P.not_dvd_index
        have hm_dvd_aut : m ∣ Nat.card (MulAut H) := by
          have eQ : (G ⧸ H) ≃* φ.range :=
            (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
              (QuotientGroup.quotientKerEquivRange φ)
          rw [show m = Nat.card φ.range from Nat.card_congr eQ.toEquiv]
          exact Subgroup.card_subgroup_dvd_card φ.range
        let X := {x : H // x ≠ 1}
        let act : MulAut H →* Equiv.Perm X :=
          { toFun := fun σ ↦
              { toFun := fun x ↦ ⟨σ x.1, fun h ↦ x.2 (σ.injective (h.trans (map_one σ).symm))⟩
                invFun := fun x ↦ ⟨σ.symm x.1, fun h ↦ x.2 (σ.symm.injective
                  (h.trans (map_one σ.symm).symm))⟩
                left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
                right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
            map_one' := by ext x; rfl
            map_mul' := fun σ τ ↦ by ext x; rfl }
        have hact_inj : Function.Injective act := fun σ₁ σ₂ heq ↦ by
          apply MulEquiv.ext
          intro x
          by_cases hx1 : x = 1
          · rw [hx1, map_one, map_one]
          · exact congrArg (fun f : Equiv.Perm X ↦ (f ⟨x, hx1⟩).1) heq
        have hX_card : Nat.card X = 3 := by
          have hdiff : ({x : H | x ≠ 1} : Set H) = Set.univ \ {1} := by ext x; simp
          change Nat.card ({x : H | x ≠ 1} : Set H) = 3
          rw [Nat.card_coe_set_eq, hdiff,
            Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
            Set.ncard_univ, hH_card]
        have haut_dvd6 : Nat.card (MulAut H) ∣ 6 := by
          classical
          have h1 : Nat.card (MulAut H) = Nat.card act.range :=
            Nat.card_congr (MulEquiv.ofBijective act.rangeRestrict
              ⟨fun a b h ↦ hact_inj (congrArg Subtype.val h),
                act.rangeRestrict_surjective⟩).toEquiv
          have h2 : Nat.card (Equiv.Perm X) = 6 := by
            let _ := Fintype.ofFinite X
            rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hX_card]
            decide
          rw [h1, ← h2]
          exact Subgroup.card_subgroup_dvd_card act.range
        have hm_dvd6 : m ∣ 6 := hm_dvd_aut.trans haut_dvd6
        have hm3 : m = 3 := by
          have hle6 : m ≤ 6 := Nat.le_of_dvd (by decide) hm_dvd6
          interval_cases m <;> simp_all
        exact Or.inr (Or.inr
          (mulEquiv_alternatingGroup_fin_four_of_order_twelve
            (by rw [hm_mul, hm3]) hPrime hHP_eq hH_norm hH_card hH_sq))
  · rintro (⟨p, hp, ⟨e⟩⟩ | h | h)
    · have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
      rw [natCard_nonNormalizerSet_eq_of_mulEquiv e, natCard_nonNormalizerSet_of_isCyclic,
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
        Nat.divisors_prime_pow hp 4, Finset.card_map, Finset.card_range]
    · obtain ⟨e⟩ := h
      rw [natCard_nonNormalizerSet_eq_of_mulEquiv e, natCard_nonNormalizerSet_kleinFour]
    · obtain ⟨e⟩ := h
      rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_alternatingGroup_fin_four]

/-- The alternating group $A_4$ is the unique finite non-abelian group $G$ satisfying
$|N_G| = |L(G)| - 4$ and having at least one non-cyclic Sylow subgroup. -/
theorem mulEquiv_alternatingGroup_fin_four_iff_of_not_isMulCommutative
    {G : Type*} [Group G] [Finite G] :
    (¬ IsMulCommutative G ∧
      Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 4 ∧
      ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, ¬ IsCyclic (P : Subgroup G)) ↔
      Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  constructor
  · rintro ⟨hnc, h4, p, hp, P, hP⟩
    have hZM : ¬ IsZMGroup G := fun hzm ↦ by
      have : IsZGroup G := hzm.isZGroup
      have : Fact p.Prime := ⟨hp⟩
      exact hP (IsPGroup.isCyclic_of_isZGroup P.isPGroup)
    rcases (natCard_normalizerSet_eq_sub_four_iff_of_not_isZMGroup hZM).mp h4 with
      ⟨q, hq, ⟨e⟩⟩ | h | hA4
    · exact absurd (isMulCommutative_of_mulEquiv e.symm inferInstance) hnc
    · obtain ⟨e⟩ := h
      exact absurd (isMulCommutative_of_mulEquiv e.symm inferInstance) hnc
    · exact hA4
  · rintro ⟨e⟩
    have hncA4 : ¬ IsMulCommutative A4 := by
      rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_fin]
      omega
    have hnc : ¬ IsMulCommutative G := fun hc ↦ hncA4 (isMulCommutative_of_mulEquiv e hc)
    have h4 : Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 4 := by
      rw [natCard_normalizerSet_eq_sub_iff_of_mulEquiv e 4,
        natCard_normalizerSet_alternatingGroup_fin_four,
        natCard_subgroup_alternatingGroup_fin_four]
    have hnotZ : ¬ IsZGroup G := fun hZ ↦
      not_isZMGroup_alternatingGroup_fin_four
        ((MulEquiv.isZMGroup_iff e).mp ((isZMGroup_iff G).mpr ⟨‹Finite G›, hnc, hZ⟩))
    have hex : ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, ¬ IsCyclic (P : Subgroup G) := by
      by_contra hall; push Not at hall; exact hnotZ ⟨fun p hp P ↦ hall p hp P⟩
    exact ⟨hnc, h4, hex⟩

end MainResults

end Papers.arxiv_2503_22966

end
