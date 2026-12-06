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

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2503_22966.PrimeOrderGroups

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.ThompsonClassification
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Solvable

/-!
# Non-Solvable Finite Groups with All Nontrivial Elements of Prime Order

This module formalizes Theorem B(c) of Marius Tărnăuceanu's *"Finite groups with many
normalizers"* (`arXiv:2503.22966`, Section 1): a finite group whose nontrivial elements all have
prime order is non-solvable if and only if it is isomorphic to the alternating group $A_5$.

## Axiom disclosure

- `hasPrimeOrderElements_alternatingGroup_fin_five`,
  `not_hasPrimeOrderElements_alternatingGroup_fin_six`, and
  `hasPrimeOrderElements_and_not_isSolvable_alternatingGroup_fin_five` (together with all
  elementary subgroup, Sylow $2$-normalizer arithmetic, Suzuki, and $\mathrm{PSL}_2(\mathbb{F}_q)$
  exclusion lemmas) are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- `not_isSolvable_iff_mulEquiv_alternatingGroup_fin_five` additionally uses two
  `PaperLib` finite-simple-group classification pillars:
  `PaperLib.Group.isThompsonNGroupFamily_of_isNGroup` (Thompson's $N$-group classification) and
  `TauCeti.CFSGIndex.natCard_group_eq_expectedOrder` (exact CFSG carrier orders).

## Main declarations

- `Papers.arxiv_2503_22966.hasPrimeOrderElements_alternatingGroup_fin_five`
- `Papers.arxiv_2503_22966.not_hasPrimeOrderElements_alternatingGroup_fin_six`
- `Papers.arxiv_2503_22966.hasPrimeOrderElements_and_not_isSolvable_alternatingGroup_fin_five`
- `Papers.arxiv_2503_22966.not_isSolvable_iff_mulEquiv_alternatingGroup_fin_five`

## Source correspondence

- `main.tex` (Section 1, Theorem B(c)):
  `not_isSolvable_iff_mulEquiv_alternatingGroup_fin_five`, together with witnesses
  `hasPrimeOrderElements_alternatingGroup_fin_five`,
  `hasPrimeOrderElements_and_not_isSolvable_alternatingGroup_fin_five`, and
  `not_hasPrimeOrderElements_alternatingGroup_fin_six`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_22966

/-! ### 1. Concrete Prime-Order Witnesses on Alternating Groups -/

section AlternatingWitnesses

/-- Every nontrivial element of $A_5$ has prime order ($2$, $3$, or $5$). -/
theorem hasPrimeOrderElements_alternatingGroup_fin_five :
    HasPrimeOrderElements (alternatingGroup (Fin 5)) := by
  rw [hasPrimeOrderElements_iff]
  intro g hg
  have hσ1 : (g : Equiv.Perm (Fin 5)) ≠ 1 := fun h ↦ hg (Subtype.ext h)
  have hsign : Equiv.Perm.sign (g : Equiv.Perm (Fin 5)) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp g.2
  rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType]
  set c := (g : Equiv.Perm (Fin 5)).cycleType
  have hsum : c.sum ≤ 5 := by
    simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le (g : Equiv.Perm (Fin 5))
  have hge2 : ∀ m ∈ c, 2 ≤ m := fun m hm ↦ Equiv.Perm.two_le_of_mem_cycleType hm
  have hsign_c : ((-1 : ℤˣ) ^ (c.sum + c.card)) = 1 := by
    rw [← Equiv.Perm.sign_of_cycleType (g : Equiv.Perm (Fin 5)), hsign]
  have hzero : ∀ s : Multiset ℕ, (∀ r ∈ s, 2 ≤ r) → s.sum ≤ 1 → s = 0 := fun s hs hle ↦ by
    by_contra hne
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    have := Multiset.le_sum_of_mem hr
    have := hs r hr
    omega
  obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero fun h0 ↦
    hσ1 (Equiv.Perm.cycleType_eq_zero.mp h0)
  have hm_ge2 : 2 ≤ m := hge2 m hm
  have hm_le5 : m ≤ 5 := (Multiset.le_sum_of_mem hm).trans hsum
  have hc_eq : c = m ::ₘ c.erase m := (Multiset.cons_erase hm).symm
  have hsum_er : m + (c.erase m).sum ≤ 5 := by rw [hc_eq, Multiset.sum_cons] at hsum; exact hsum
  have hge2_er : ∀ r ∈ c.erase m, 2 ≤ r := fun r hr ↦ hge2 r (Multiset.mem_of_mem_erase hr)
  interval_cases m
  · by_cases h2 : ∀ k ∈ c, k = 2
    · have hlcm : c.lcm = 2 :=
        Nat.dvd_antisymm (Multiset.lcm_dvd.mpr fun k hk ↦ by rw [h2 k hk]) (Multiset.dvd_lcm hm)
      rw [hlcm]; exact Nat.prime_two
    · push Not at h2
      obtain ⟨k, hk, hk2⟩ := h2
      have hk_er : k ∈ c.erase 2 := (Multiset.mem_erase_of_ne hk2).mpr hk
      have hk3 : k = 3 := by
        have := hge2 k hk; have := Multiset.le_sum_of_mem hk_er; omega
      subst hk3
      have h1 : c.erase 2 = 3 ::ₘ (c.erase 2).erase 3 := (Multiset.cons_erase hk_er).symm
      have hrem0 : (c.erase 2).erase 3 = 0 :=
        hzero _ (fun r hr ↦ hge2_er r (Multiset.mem_of_mem_erase hr))
          (by rw [h1, Multiset.sum_cons] at hsum_er; omega)
      have hc23 : c = {2, 3} := by rw [hc_eq, h1, hrem0]; rfl
      rw [hc23] at hsign_c; exact absurd hsign_c (by decide)
  · by_cases her0 : c.erase 3 = 0
    · have hc3 : c = {3} := by simpa [her0] using hc_eq
      rw [hc3, Multiset.lcm_singleton, normalize_eq]; exact Nat.prime_three
    · obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero her0
      have hk2 : k = 2 := by
        have := hge2_er k hk; have := Multiset.le_sum_of_mem hk; omega
      subst hk2
      have h1 : c.erase 3 = 2 ::ₘ (c.erase 3).erase 2 := (Multiset.cons_erase hk).symm
      have hrem0 : (c.erase 3).erase 2 = 0 :=
        hzero _ (fun r hr ↦ hge2_er r (Multiset.mem_of_mem_erase hr))
          (by rw [h1, Multiset.sum_cons] at hsum_er; omega)
      have hc32 : c = {3, 2} := by rw [hc_eq, h1, hrem0]; rfl
      rw [hc32] at hsign_c; exact absurd hsign_c (by decide)
  · have hc4 : c = {4} := by
      simpa [hzero _ hge2_er (by omega)] using hc_eq
    rw [hc4] at hsign_c; exact absurd hsign_c (by decide)
  · have hc5 : c = {5} := by
      simpa [hzero _ hge2_er (by omega)] using hc_eq
    rw [hc5, Multiset.lcm_singleton, normalize_eq]; decide

private lemma not_hasPrimeOrderElements_of_pow_four {G : Type*} [Group G] (g : G)
    (h2 : g ^ 2 ≠ 1) (h4 : g ^ 4 = 1) : ¬ HasPrimeOrderElements G := by
  intro hG
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hord : orderOf g = 4 := by
    interval_cases ho : orderOf g
    · exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by decide)
    · exact absurd (by rw [orderOf_eq_one_iff.mp ho, one_pow]) h2
    · exact absurd (ho ▸ pow_orderOf_eq_one g) h2
    · exact absurd hdvd (by decide)
    · rfl
  have hprime := (hasPrimeOrderElements_iff.mp hG) g (fun h1 ↦ h2 (by rw [h1, one_pow]))
  rw [hord] at hprime; exact absurd hprime (by decide)

/-- The alternating group $A_6$ does not have all nontrivial elements of prime order (witnessed by
$(0\,1\,2\,3)(4\,5)$ of order $4$). -/
theorem not_hasPrimeOrderElements_alternatingGroup_fin_six :
    ¬ HasPrimeOrderElements (alternatingGroup (Fin 6)) :=
  not_hasPrimeOrderElements_of_pow_four
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5, by
      rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    (by decide) (by decide)

private lemma not_hasPrimeOrderElements_alternatingGroup_fin_seven :
    ¬ HasPrimeOrderElements (alternatingGroup (Fin 7)) :=
  not_hasPrimeOrderElements_of_pow_four
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5, by
      rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    (by decide) (by decide)

private lemma not_hasPrimeOrderElements_perm_fin_five :
    ¬ HasPrimeOrderElements (Equiv.Perm (Fin 5)) :=
  not_hasPrimeOrderElements_of_pow_four
    (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) (by decide) (by decide)

/-- Concrete witness: $A_5$ is a non-solvable finite group whose nontrivial elements all have prime
order. -/
theorem hasPrimeOrderElements_and_not_isSolvable_alternatingGroup_fin_five :
    HasPrimeOrderElements (alternatingGroup (Fin 5)) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) :=
  ⟨hasPrimeOrderElements_alternatingGroup_fin_five,
    alternatingGroup.natCard_eq_sixty_and_not_isSolvable_fin_five.2⟩

end AlternatingWitnesses

/-! ### 2. Subgroups of $A_5$ and Sylow $2$-Subgroup Count -/

section AlternatingFiveSubgroups

private def a5InvA : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def a5InvB : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def a5ThreeC : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def a5InvD : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 3 4, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private lemma a5InvA_ord : orderOf a5InvA = 2 :=
  ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one (by decide))).resolve_left
    (orderOf_eq_one_iff.not.mpr (by decide))

private lemma a5ThreeC_ord : orderOf a5ThreeC = 3 :=
  ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one (by decide))).resolve_left
    (orderOf_eq_one_iff.not.mpr (by decide))

private def a5V4 : Subgroup (alternatingGroup (Fin 5)) where
  carrier := {1, a5InvA, a5InvB, a5InvA * a5InvB}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  inv_mem' := by
    rintro _ (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

private lemma natCard_a5V4 : Nat.card a5V4 = 4 := by
  let e : Fin 4 ≃ a5V4 :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨1, Or.inl rfl⟩
        | 1 => ⟨a5InvA, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨a5InvB, Or.inr (Or.inr (Or.inl rfl))⟩
        | 3 => ⟨a5InvA * a5InvB, Or.inr (Or.inr (Or.inr rfl))⟩
      invFun := fun x ↦
        if x.1 = 1 then 0 else if x.1 = a5InvA then 1 else if x.1 = a5InvB then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases hx with rfl | rfl | rfl | rfl <;> exact Subtype.ext (by decide) }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma a5ThreeC_mem_normalizer_a5V4 :
    a5ThreeC ∈ Subgroup.normalizer (a5V4 : Set (alternatingGroup (Fin 5))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;>
      change _ ∈ ({1, a5InvA, a5InvB, a5InvA * a5InvB} : Set _) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · intro h
    have hconj : a5ThreeC⁻¹ * (a5ThreeC * x * a5ThreeC⁻¹) * a5ThreeC = x := by group
    rw [← hconj]
    rcases h with h | h | h | h <;> rw [h] <;>
      change _ ∈ ({1, a5InvA, a5InvB, a5InvA * a5InvB} : Set _) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

private def a5A4 : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.normalizer (a5V4 : Set (alternatingGroup (Fin 5)))

private lemma natCard_sylow_two_and_a5A4 :
    Nat.card (Sylow 2 (alternatingGroup (Fin 5))) = 5 ∧ Nat.card a5A4 = 12 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hV4_p : IsPGroup 2 a5V4 := IsPGroup.of_card (n := 2) (by rw [natCard_a5V4]; norm_num)
  have hV4_idx : a5V4.index = 15 := by
    have hm := a5V4.card_mul_index
    rw [natCard_a5V4, alternatingGroup.natCard_fin_five] at hm; omega
  let S : Sylow 2 (alternatingGroup (Fin 5)) := hV4_p.toSylow (by rw [hV4_idx]; decide)
  have h4 : 4 ∣ Nat.card a5A4 := by
    rw [← natCard_a5V4]; exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
  have h3 : 3 ∣ Nat.card a5A4 := by
    have hord : orderOf (⟨a5ThreeC, a5ThreeC_mem_normalizer_a5V4⟩ : a5A4) = 3 := by
      rw [← Subgroup.orderOf_coe, a5ThreeC_ord]
    exact hord ▸ orderOf_dvd_natCard _
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h3
  have hmul : Nat.card a5A4 * a5A4.index = 60 :=
    a5A4.card_mul_index.trans alternatingGroup.natCard_fin_five
  have hne_top : a5A4 ≠ ⊤ := by
    intro htop
    have : a5V4.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal a5V4 with hbot | htopV
    · have : Nat.card a5V4 = 1 := by rw [hbot, Subgroup.card_bot]
      rw [natCard_a5V4] at this; omega
    · have : Nat.card a5V4 = 60 := by
        rw [htopV, Subgroup.card_top, alternatingGroup.natCard_fin_five]
      rw [natCard_a5V4] at this; omega
  have hidx_gt1 : 1 < a5A4.index := by
    have := a5A4.index_ne_zero_of_finite
    have : a5A4.index ≠ 1 := fun h1 ↦ hne_top (Subgroup.index_eq_one.mp h1)
    omega
  have hmul5 : k * a5A4.index = 5 :=
    Nat.mul_left_cancel (by decide : 0 < 12) (by
      rw [hk] at hmul
      calc 12 * (k * a5A4.index) = 4 * 3 * k * a5A4.index := by ring
        _ = 12 * 5 := hmul)
  have hidx5 : a5A4.index = 5 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨k, by linarith⟩).resolve_left (by omega)
  refine ⟨?_, by rw [hidx5] at hmul; omega⟩
  rw [S.card_eq_index_normalizer]
  exact hidx5

private def a5S3 : Subgroup (alternatingGroup (Fin 5)) where
  carrier := {1, a5ThreeC, a5ThreeC ^ 2, a5InvD, a5ThreeC * a5InvD, a5ThreeC ^ 2 * a5InvD}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  inv_mem' := by
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

private lemma natCard_a5S3 : Nat.card a5S3 = 6 := by
  let e : Fin 6 ≃ a5S3 :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨1, Or.inl rfl⟩
        | 1 => ⟨a5ThreeC, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨a5ThreeC ^ 2, Or.inr (Or.inr (Or.inl rfl))⟩
        | 3 => ⟨a5InvD, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        | 4 => ⟨a5ThreeC * a5InvD, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
        | 5 => ⟨a5ThreeC ^ 2 * a5InvD, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      invFun := fun x ↦
        if x.1 = 1 then 0 else if x.1 = a5ThreeC then 1 else if x.1 = a5ThreeC ^ 2 then 2 else
          if x.1 = a5InvD then 3 else if x.1 = a5ThreeC * a5InvD then 4 else 5
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Subtype.ext (by decide) }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma not_isNilpotent_of_six_dvd {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) (h2 : 2 ∣ Nat.card G) (h3 : 3 ∣ Nat.card G) :
    ¬ Group.IsNilpotent G := by
  intro hnil
  have hnt : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp
      (lt_of_lt_of_le (by decide) (Nat.le_of_dvd Nat.card_pos h2))
  obtain ⟨p, hp, hPp, _⟩ := (isNilpotent_iff_of_hasPrimeOrderElements hG).mp hnil
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hPp.exists_card_eq
  rw [hk] at h2 h3
  have hp2 : p = 2 :=
    ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left (by decide) |>.symm
  have hp3 : p = 3 :=
    ((Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)).resolve_left (by decide) |>.symm
  omega

end AlternatingFiveSubgroups

/-! ### 3. Sylow $2$-Normalizer Arithmetic for Simple $N$-Groups -/

section SylowTwoArithmetic

private lemma sylow2_normalizer_arithmetic_of_simple_primeOrder
    {H : Type*} [Group H] [Finite H] [hNH : Group.IsNGroup H]
    (hH : HasPrimeOrderElements H) {a m : ℕ} (ha : 1 ≤ a) (hm : Odd m)
    (hcard : Nat.card H = 2 ^ a * m) :
    m % 2 ^ a = 1 ∨ ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ a - 1 ∧ r ∣ m ∧ (m / r) % 2 ^ a = 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
  have h2_not_dvd_m : ¬ 2 ∣ m := by obtain ⟨k, rfl⟩ := hm; omega
  have hfact : (Nat.card H).factorization 2 = a := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero a (by decide)) hm_pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2_not_dvd_m, add_zero]
  have hS_card : ∀ T : Sylow 2 H, Nat.card (T : Subgroup H) = 2 ^ a := fun T ↦ by
    simpa [hfact] using T.card_eq_multiplicity
  have hS_sq : ∀ (T : Sylow 2 H) (x : H), x ∈ (T : Subgroup H) → x ^ 2 = 1 := by
    intro T x hx
    by_cases hx1 : x = 1
    · rw [hx1, one_pow]
    · have hp : (orderOf x).Prime := (hasPrimeOrderElements_iff.mp hH) x hx1
      have hdvd : orderOf x ∣ 2 ^ a := by
        rw [← hS_card T, Subgroup.orderOf_coe (⟨x, hx⟩ : T)]
        exact orderOf_dvd_natCard _
      have hord2 : orderOf x = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
      rw [← hord2, pow_orderOf_eq_one]
  have hS_comm : ∀ (T : Sylow 2 H) {x y : H}, x ∈ (T : Subgroup H) → y ∈ (T : Subgroup H) →
      Commute x y := by
    intro T x y hx hy
    have hinv : ∀ z : H, z ∈ (T : Subgroup H) → z⁻¹ = z := fun z hz ↦
      inv_eq_of_mul_eq_one_right (sq z ▸ hS_sq T z hz)
    rw [commute_iff_eq]
    calc x * y = (x * y)⁻¹ := (hinv (x * y) (T.mul_mem hx hy)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y hy, hinv x hx]
  have h2_le_pow : ∀ K : Subgroup H, IsPGroup 2 K → Nat.card K ≤ 2 ^ a := by
    intro K hK
    obtain ⟨k, hk⟩ := hK.exists_card_eq
    have hdvd_H : 2 ^ k ∣ 2 ^ a * m := hk ▸ hcard ▸ Subgroup.card_subgroup_dvd_card K
    have hcop : Nat.Coprime (2 ^ k) m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_dvd_m).pow_left k
    rw [hk]; exact Nat.le_of_dvd (pow_pos (by decide) a) (hcop.dvd_of_dvd_mul_right hdvd_H)
  have hS_centralizer : ∀ (T : Sylow 2 H) {x : H}, x ∈ (T : Subgroup H) → x ≠ 1 →
      Subgroup.centralizer ({x} : Set H) = T := by
    intro T x hx hx1
    have hT_le : (T : Subgroup H) ≤ Subgroup.centralizer ({x} : Set H) := fun y hy ↦
      Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ (hS_comm T hx hy).eq
    have hx_ord : orderOf x = 2 := by
      have hp := (hasPrimeOrderElements_iff.mp hH) x hx1
      exact ((Nat.dvd_prime Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one (hS_sq T x hx))).resolve_left hp.ne_one
    have hC_p : IsPGroup 2 (Subgroup.centralizer ({x} : Set H)) := fun y ↦ by
      by_cases hy1 : (y : H) = 1
      · exact ⟨0, Subtype.ext (by simp [hy1])⟩
      · have hcomm : Commute x (y : H) := Subgroup.mem_centralizer_iff.mp y.2 x rfl
        have hy_ord : orderOf (y : H) = 2 :=
          (hH.orderOf_eq_of_commute hx1 hy1 hcomm).symm.trans hx_ord
        exact ⟨1, Subtype.ext (by simp [← hy_ord])⟩
    exact (Subgroup.eq_of_le_of_card_ge hT_le ((h2_le_pow _ hC_p).trans (hS_card T).ge)).symm
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 2 H))
  have hS_ne_bot : (S : Subgroup H) ≠ ⊥ := by
    intro hbot
    have h1 : 2 ^ a = 1 := by rw [← hS_card S, hbot, Subgroup.card_bot]
    have : 2 ≤ 2 ^ a := le_trans (le_refl 2) (Nat.le_self_pow (by omega) 2)
    omega
  have hS_disj : ∀ T : Sylow 2 H, T ≠ S → (S : Subgroup H) ⊓ (T : Subgroup H) = ⊥ := by
    intro T hTS
    rw [eq_bot_iff]
    intro x ⟨hxS, hxT⟩
    by_contra hx1
    have hST : (S : Subgroup H) = (T : Subgroup H) :=
      (hS_centralizer S hxS hx1).symm.trans (hS_centralizer T hxT hx1)
    exact hTS (Sylow.ext hST.symm)
  -- Free action of `S` on `X = {T : Sylow 2 H // T ≠ S}`
  let X := {T : Sylow 2 H // T ≠ S}
  have hS_fix : ∀ s : (S : Subgroup H), (s : H) • S = S := fun s ↦ by
    apply Sylow.ext
    ext y
    rw [Sylow.coe_subgroup_smul]
    change y ∈ (S : Subgroup H).map (MulAut.conj (s : H)).toMonoidHom ↔ y ∈ (S : Subgroup H)
    rw [Subgroup.mem_map]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ S.mul_mem (S.mul_mem s.2 hz) (S.inv_mem s.2),
      fun hy ↦ ⟨s.1⁻¹ * y * s.1, S.mul_mem (S.mul_mem (S.inv_mem s.2) hy) s.2, by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩⟩
  let act : MulAction (S : Subgroup H) X :=
    { smul := fun s x ↦ ⟨s.1 • x.1, fun h ↦ x.2 <| by
        have h1 := congrArg (s.1⁻¹ • ·) h
        rw [inv_smul_smul] at h1
        exact h1.trans (hS_fix s⁻¹)⟩
      one_smul := fun x ↦ Subtype.ext (one_smul H x.1)
      mul_smul := fun s₁ s₂ x ↦ Subtype.ext (mul_smul s₁.1 s₂.1 x.1) }
  have hstab_bot : ∀ x : X, @MulAction.stabilizer (S : Subgroup H) X _ act x = ⊥ := by
    intro ⟨T, hTS⟩
    rw [eq_bot_iff]
    intro s hs
    by_contra hs1
    have hs1H : (s : H) ≠ 1 := fun h ↦ hs1 (Subtype.ext h)
    have hs_norm : (s : H) ∈ Subgroup.normalizer ((T : Subgroup H) : Set H) := by
      have heq : (T : Subgroup H).map (MulAut.conj (s : H)).toMonoidHom = (T : Subgroup H) := by
        have h1 : (((s : H) • T : Sylow 2 H) : Subgroup H) = (T : Subgroup H) :=
          congrArg (·.toSubgroup) (congrArg Subtype.val hs)
        rw [Sylow.coe_subgroup_smul] at h1
        exact h1
      rw [Subgroup.mem_normalizer_iff]
      intro y
      have hiff : (s : H) * y * (s : H)⁻¹ ∈ (T : Subgroup H) ↔
          (s : H) * y * (s : H)⁻¹ ∈ (T : Subgroup H).map (MulAut.conj (s : H)).toMonoidHom := by
        rw [heq]
      rw [hiff, Subgroup.mem_map]
      exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ by
        have : z = y := by simpa [mul_assoc] using congrArg (fun u ↦ (s : H)⁻¹ * u * (s : H)) hzy
        exact this ▸ hz⟩
    let K : Subgroup H := (T : Subgroup H) ⊔ Subgroup.zpowers (s : H)
    have hT_le_K : (T : Subgroup H) ≤ K := le_sup_left
    have hs_le_K : Subgroup.zpowers (s : H) ≤ K := le_sup_right
    have hT_norm_K : ((T : Subgroup H).subgroupOf K).Normal := by
      have hle : K ≤ Subgroup.normalizer ((T : Subgroup H) : Set H) :=
        sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hs_norm)
      exact ⟨fun ⟨t, _⟩ ht ⟨k, hkK⟩ ↦ (Subgroup.mem_normalizer_iff.mp (hle hkK) t).mp ht⟩
    let φ : ↥(Subgroup.zpowers (s : H)) →* ↥K ⧸ (T : Subgroup H).subgroupOf K :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion hs_le_K)
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨k, hk⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
      have hz_norm : ∀ u ∈ Subgroup.zpowers (s : H),
          u ∈ Subgroup.normalizer ((T : Subgroup H) : Set H) :=
        fun u hu ↦ (Subgroup.zpowers_le.mpr hs_norm) hu
      let M : Subgroup H :=
        { carrier := {z : H | ∃ t ∈ (T : Subgroup H), ∃ u ∈ Subgroup.zpowers (s : H), t * u = z}
          one_mem' := ⟨1, T.one_mem, 1, Subgroup.one_mem _, one_mul 1⟩
          mul_mem' := by
            rintro _ _ ⟨t₁, ht₁, u₁, hu₁, rfl⟩ ⟨t₂, ht₂, u₂, hu₂, rfl⟩
            have hconj : u₁ * t₂ * u₁⁻¹ ∈ (T : Subgroup H) :=
              (Subgroup.mem_normalizer_iff.mp (hz_norm u₁ hu₁) t₂).mp ht₂
            exact ⟨t₁ * (u₁ * t₂ * u₁⁻¹), T.mul_mem ht₁ hconj, u₁ * u₂,
              Subgroup.mul_mem _ hu₁ hu₂, by group⟩
          inv_mem' := by
            rintro _ ⟨t, ht, u, hu, rfl⟩
            have hconj : u⁻¹ * t⁻¹ * (u⁻¹)⁻¹ ∈ (T : Subgroup H) :=
              (Subgroup.mem_normalizer_iff.mp (hz_norm u⁻¹ (Subgroup.inv_mem _ hu)) t⁻¹).mp
                (T.inv_mem ht)
            exact ⟨u⁻¹ * t⁻¹ * (u⁻¹)⁻¹, hconj, u⁻¹, Subgroup.inv_mem _ hu, by group⟩ }
      have hK_le_M : K ≤ M :=
        sup_le (fun t ht ↦ ⟨t, ht, 1, Subgroup.one_mem _, mul_one t⟩)
          (fun u hu ↦ ⟨1, T.one_mem, u, hu, one_mul u⟩)
      obtain ⟨u, hu, v, hv, rfl⟩ := hK_le_M hk
      refine ⟨⟨v, hv⟩, ?_⟩
      have h1 : (⟨u * v, hk⟩ : K) = ⟨u, hT_le_K hu⟩ * ⟨v, hs_le_K hv⟩ := rfl
      have hu1 : QuotientGroup.mk' ((T : Subgroup H).subgroupOf K) ⟨u, hT_le_K hu⟩ = 1 :=
        (QuotientGroup.eq_one_iff (⟨u, hT_le_K hu⟩ : K)).mpr hu
      rw [h1, map_mul, hu1, one_mul]; rfl
    have hzs_card : Nat.card (Subgroup.zpowers (s : H)) = 2 := by
      rw [Nat.card_zpowers]
      have hp := (hasPrimeOrderElements_iff.mp hH) (s : H) hs1H
      exact ((Nat.dvd_prime Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one (hS_sq S s.1 s.2))).resolve_left hp.ne_one
    have hquot_dvd : Nat.card (↥K ⧸ (T : Subgroup H).subgroupOf K) ∣ 2 := by
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      rw [hzs_card, heq] at hmul
      exact ⟨Nat.card φ.ker, hmul⟩
    have hK_dvd : Nat.card K ∣ 2 ^ (a + 1) := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ((T : Subgroup H).subgroupOf K)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hT_le_K).toEquiv, hS_card T] at hmul
      rw [hmul, mul_comm, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ a) hquot_dvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hK_dvd
    have hKT : K = T :=
      (Subgroup.eq_of_le_of_card_ge hT_le_K ((h2_le_pow K (IsPGroup.of_card hk)).trans
        (hS_card T).ge)).symm
    have hs_bot : (s : H) ∈ (⊥ : Subgroup H) :=
      hS_disj T hTS ▸ ⟨s.2, hKT ▸ hs_le_K (Subgroup.mem_zpowers (s : H))⟩
    exact hs1H (Subgroup.mem_bot.mp hs_bot)
  have h2a_dvd_X : 2 ^ a ∣ Nat.card X := by
    let _ : MulAction (S : Subgroup H) X := act
    have hcard_orb : ∀ x : X, Nat.card (MulAction.orbit (S : Subgroup H) x) = 2 ^ a := fun x ↦ by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (S : Subgroup H) x)]
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (MulAction.stabilizer (S : Subgroup H) x)
      have hst : Nat.card ↥(MulAction.stabilizer (S : Subgroup H) x) = 1 := by
        rw [hstab_bot x, Subgroup.card_bot]
      rw [hst, mul_one, hS_card S] at hmul; exact hmul.symm
    let Q := MulAction.orbitRel.Quotient (S : Subgroup H) X
    have : Finite Q := Quotient.finite _
    let _ := Fintype.ofFinite Q
    let eSigma : X ≃ Sigma fun q : Q ↦ {x : X // Quotient.mk'' x = q} :=
      (Equiv.sigmaFiberEquiv (Quotient.mk'')).symm
    have hfib : ∀ q : Q, Nat.card {x : X // Quotient.mk'' x = q} = 2 ^ a := fun q ↦ by
      induction q using Quotient.inductionOn' with
      | h x₀ =>
        let e_orb : {x : X // Quotient.mk'' x = (Quotient.mk'' x₀ : Q)} ≃
            MulAction.orbit (S : Subgroup H) x₀ :=
          ⟨fun ⟨x, hx⟩ ↦ ⟨x, Quotient.eq''.mp hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, Quotient.eq''.mpr hx⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr e_orb, hcard_orb x₀]
    rw [Nat.card_congr eSigma, Nat.card_sigma]
    simp_rw [hfib]
    rw [Finset.sum_const, smul_eq_mul]
    exact dvd_mul_left _ _
  let N := Subgroup.normalizer ((S : Subgroup H) : Set H)
  have hidx_mod : N.index % 2 ^ a = 1 := by
    let eX : Sylow 2 H ≃ Option X :=
      ⟨fun T ↦ if h : T = S then none else some ⟨T, h⟩,
        fun o ↦ match o with | none => S | some x => x.1,
        fun T ↦ by by_cases h : T = S <;> simp [h],
        fun o ↦ by cases o with | none => simp | some x => simp [x.2]⟩
    have hidx_eq : N.index = Nat.card X + 1 := by
      let _ := Fintype.ofFinite X
      have hc := S.card_eq_index_normalizer
      rw [Nat.card_congr eX, Nat.card_eq_fintype_card, Fintype.card_option,
        ← Nat.card_eq_fintype_card] at hc
      exact hc.symm
    obtain ⟨t, ht⟩ := h2a_dvd_X
    rw [hidx_eq, ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]
  have hS_solv : Group.IsSolvable (S : Subgroup H) := by
    have := S.isPGroup.isNilpotent; infer_instance
  have hN_solv : Group.IsSolvable N := (Group.isNGroup_iff.mp hNH).2 hS_ne_bot hS_solv
  by_cases hN_nil : Group.IsNilpotent N
  · have hN_nt : Nontrivial N :=
      (Subgroup.nontrivial_iff_ne_bot N).mpr (ne_bot_of_le_ne_bot hS_ne_bot Subgroup.le_normalizer)
    obtain ⟨p, hp, hNp, _⟩ := (isNilpotent_iff_of_hasPrimeOrderElements (hH.subgroup N)).mp hN_nil
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := hNp.exists_card_eq
    have hp2 : p = 2 := by
      have h2d : 2 ∣ p ^ k := (dvd_pow_self 2 (by omega)).trans
        (hk ▸ hS_card S ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer)
      exact ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2d)).resolve_left (by decide)
        |>.symm
    subst hp2
    have hNS : N = S :=
      (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
        ((h2_le_pow N hNp).trans (hS_card S).ge)).symm
    have hidx_m : N.index = m := by
      have hm := N.card_mul_index
      have hNcard : Nat.card N = 2 ^ a := hNS ▸ hS_card S
      rw [hNcard, hcard] at hm
      exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) a) hm
    exact Or.inl (hidx_m ▸ hidx_mod)
  · obtain ⟨p, r, P, Q, hQ, hp, hr, _, ⟨SP, hSP⟩, hPp, _, ⟨SQ, hSQ⟩, hQ_card, hP_ker⟩ :=
      (isSolvable_and_not_isNilpotent_iff_frobenius (hH.subgroup N)).mp ⟨hN_solv, hN_nil⟩
    have hSsub_norm : ((S : Subgroup H).subgroupOf N).Normal := Subgroup.normal_in_normalizer
    have hSsub_card : Nat.card ((S : Subgroup H).subgroupOf N) = 2 ^ a := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv, hS_card S]
    have hSsub_not_dvd : ¬ 2 ∣ ((S : Subgroup H).subgroupOf N).index := fun h2d ↦ by
      have hm1 := ((S : Subgroup H).subgroupOf N).card_mul_index
      rw [hSsub_card] at hm1
      have hm2 := N.card_mul_index
      rw [← hm1, hcard] at hm2
      have hmul : ((S : Subgroup H).subgroupOf N).index * N.index = m :=
        Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) a) (mul_assoc (2 ^ a) _ _ ▸ hm2)
      exact h2_not_dvd_m (hmul ▸ dvd_mul_of_dvd_left h2d _)
    let SN : Sylow 2 N := (IsPGroup.of_card hSsub_card).toSylow hSsub_not_dvd
    have h_unique_syl2 : ∀ R : Sylow 2 N, (R : Subgroup N) = (S : Subgroup H).subgroupOf N := by
      intro R
      obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N SN R
      rw [← hn, Sylow.coe_subgroup_smul]
      change (SN : Subgroup N).map (MulAut.conj n).toMonoidHom = (S : Subgroup H).subgroupOf N
      ext y
      simp only [Subgroup.mem_map]
      change (∃ z ∈ (S : Subgroup H).subgroupOf N, n * z * n⁻¹ = y) ↔
        y ∈ (S : Subgroup H).subgroupOf N
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hSsub_norm.conj_mem z hz n,
        fun hy ↦ ⟨n⁻¹ * y * n, by simpa using hSsub_norm.conj_mem y hy n⁻¹, by group⟩⟩
    have hr_ne2 : r ≠ 2 := by
      rintro rfl
      exact hQ.not_normal ((hSQ.symm.trans (h_unique_syl2 SQ)) ▸ hSsub_norm)
    have hPQ_comp : P.IsComplement' Q :=
      hP_ker ▸ TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup
    have hN_card_PQ : Nat.card N = Nat.card P * r := by
      have hm := hPQ_comp.card_mul_card; rw [hQ_card] at hm; exact hm.symm
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨b, hb⟩ := hPp.exists_card_eq
    have hp2 : p = 2 := by
      have h2_dvd_N : 2 ∣ Nat.card P * r := hN_card_PQ ▸ (dvd_pow_self 2 (by omega)).trans
        (hS_card S ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer)
      rcases Nat.prime_two.dvd_mul.mp h2_dvd_N with h2P | h2r
      · rw [hb] at h2P
        exact ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2P)).resolve_left (by decide)
          |>.symm
      · exact absurd (((Nat.dvd_prime hr).mp h2r).resolve_left (by decide)).symm hr_ne2
    subst hp2
    have hP_card : Nat.card P = 2 ^ a := by rw [← hSP, h_unique_syl2 SP, hSsub_card]
    have hr_dvd_sub : r ∣ 2 ^ a - 1 := by
      have h1 := TauCeti.card_dvd_card_frobeniusKernelSubgroup_sub_one hQ.isTISubgroup
      rwa [hQ_card, ← hP_ker, hP_card] at h1
    have hrm : r * N.index = m := by
      have hm := N.card_mul_index
      rw [hN_card_PQ, hP_card, hcard] at hm
      exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) a) (mul_assoc (2 ^ a) _ _ ▸ hm)
    exact Or.inr ⟨r, hr, hr_dvd_sub, ⟨N.index, hrm.symm⟩,
      (by rw [← hrm, Nat.mul_div_cancel_left _ hr.pos] : m / r = N.index) ▸ hidx_mod⟩

private lemma not_hasPrimeOrderElements_of_natCard_eq
    {H : Type*} [Group H] [Finite H] [Group.IsNGroup H]
    {a m : ℕ} (ha : 1 ≤ a) (hm : Odd m) (hcard : Nat.card H = 2 ^ a * m)
    (h1 : m % 2 ^ a ≠ 1)
    (h2 : ∀ r : ℕ, r.Prime → r ∣ Nat.gcd (2 ^ a - 1) m → (m / r) % 2 ^ a ≠ 1) :
    ¬ HasPrimeOrderElements H := fun hH ↦
  (sylow2_normalizer_arithmetic_of_simple_primeOrder hH ha hm hcard).elim h1
    fun ⟨r, hr, hd1, hd2, hrmod⟩ ↦ h2 r hr (Nat.dvd_gcd hd1 hd2) hrmod

end SylowTwoArithmetic

/-! ### 4. Ruling Out Suzuki and $\mathrm{PSL}_2(\mathbb{F}_q)$ Families -/

section SuzukiAndPSL2Exclusion

private lemma not_hasPrimeOrderElements_suzukiGroup (m : ℕ) :
    ¬ HasPrimeOrderElements (TauCeti.suzukiGroup m) := by
  let u : TauCeti.suzukiGroup m :=
    ⟨TauCeti.Suzuki.unipotent m 1 0, TauCeti.Suzuki.unipotent_mem_suzukiGroup 1 0⟩
  have hu2 : u ^ 2 = ⟨TauCeti.Suzuki.unipotent m 0 1,
      TauCeti.Suzuki.unipotent_mem_suzukiGroup 0 1⟩ := by
    apply Subtype.ext
    rw [sq]
    change TauCeti.Suzuki.unipotent m 1 0 * TauCeti.Suzuki.unipotent m 1 0 =
      TauCeti.Suzuki.unipotent m 0 1
    rw [TauCeti.Suzuki.unipotent_mul_unipotent, CharTwo.add_self_eq_zero, one_pow, mul_one,
      zero_add, zero_add]
  have hu2_ne : u ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    rw [hu2] at hv
    exact one_ne_zero ((TauCeti.Suzuki.unipotent_eq_one_iff (n := m)).mp hv).2
  exact not_hasPrimeOrderElements_of_pow_four u hu2_ne
    (Subtype.ext (TauCeti.Suzuki.unipotent_pow_four m 1 0))

private lemma sl2_mem_center_iff {F : Type*} [Field F]
    (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔
      ∃ c : F, M.1 = c • (1 : Matrix (Fin 2) (Fin 2) F) ∧ c ^ 2 = 1 := by
  constructor
  · intro hM
    let U : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let L : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have hU : U.1 * M.1 = M.1 * U.1 := congrArg Subtype.val (Subgroup.mem_center_iff.mp hM U)
    have hL : L.1 * M.1 = M.1 * L.1 := congrArg Subtype.val (Subgroup.mem_center_iff.mp hM L)
    have hU00 : M.1 0 0 + M.1 1 0 = M.1 0 0 := by
      simpa [U, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A 0 0) hU
    have hU01 : M.1 0 1 + M.1 1 1 = M.1 0 0 + M.1 0 1 := by
      simpa [U, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A 0 1) hU
    have hL00 : M.1 0 0 = M.1 0 0 + M.1 0 1 := by
      simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A 0 0) hL
    have h10 : M.1 1 0 = 0 := add_left_cancel (hU00.trans (add_zero _).symm)
    have h01 : M.1 0 1 = 0 := (add_left_cancel ((add_zero _).trans hL00)).symm
    have h11 : M.1 1 1 = M.1 0 0 := by rw [h01, zero_add, add_zero] at hU01; exact hU01
    refine ⟨M.1 0 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h01, h11], ?_⟩
    have hdet := M.2
    rw [Matrix.det_fin_two, h10, h01, h11, mul_zero, sub_zero, ← sq] at hdet; exact hdet
  · rintro ⟨c, hc, _⟩
    rw [Subgroup.mem_center_iff]
    intro A
    apply Subtype.ext
    change A.1 * M.1 = M.1 * A.1
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma orderOf_eq_div_gcd_two {G : Type*} [Group G] {g : G} {N : ℕ}
    (hiff : ∀ k : ℕ, g ^ k = 1 ↔ N ∣ 2 * k) :
    orderOf g = N / Nat.gcd 2 N := by
  let d := N / Nat.gcd 2 N
  have hg_pos : 0 < Nat.gcd 2 N := Nat.gcd_pos_of_pos_left N (by decide)
  have hd_dvd : ∀ k : ℕ, N ∣ 2 * k ↔ d ∣ k := fun k ↦ by
    have hcop : Nat.Coprime (2 / Nat.gcd 2 N) d := Nat.coprime_div_gcd_div_gcd hg_pos
    have hN_eq : N = Nat.gcd 2 N * d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 N)).symm
    have h2_eq : 2 = Nat.gcd 2 N * (2 / Nat.gcd 2 N) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left 2 N)).symm
    refine ⟨fun hdvd ↦ hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp ?_),
      fun hdvd ↦ ?_⟩
    · calc Nat.gcd 2 N * d = N := hN_eq.symm
        _ ∣ 2 * k := hdvd
        _ = Nat.gcd 2 N * ((2 / Nat.gcd 2 N) * k) := by rw [← mul_assoc, ← h2_eq]
    · calc N = Nat.gcd 2 N * d := hN_eq
        _ ∣ Nat.gcd 2 N * ((2 / Nat.gcd 2 N) * k) :=
            Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hdvd _)
        _ = 2 * k := by rw [← mul_assoc, ← h2_eq]
  exact Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((hiff d).mpr ((hd_dvd d).mpr dvd_rfl)))
    ((hd_dvd (orderOf g)).mp ((hiff (orderOf g)).mp (pow_orderOf_eq_one g)))

private lemma exists_orderOf_splitTorus_psl2 (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p e),
      orderOf g = (p ^ e - 1) / Nat.gcd 2 (p ^ e - 1) := by
  let F := GaloisField p e
  have hFu_card : Nat.card Fˣ = p ^ e - 1 := by rw [Nat.card_units, GaloisField.card p e he.ne']
  obtain ⟨u, hu_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hu_ord : orderOf u = p ^ e - 1 := by
    have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun x _ ↦ hu_gen x
    rw [← hFu_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers]
  let D : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨!![(u : F), 0; 0, (u⁻¹ : F)], by simp [Matrix.det_fin_two]⟩
  have hD_pow : ∀ k : ℕ, (D ^ k).1 = !![(u : F) ^ k, 0; 0, (u⁻¹ : F) ^ k] := fun k ↦ by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      ext i j; change ((D ^ k).1 * D.1) i j = _; rw [ih]
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  refine ⟨QuotientGroup.mk D, orderOf_eq_div_gcd_two fun k ↦ ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, sl2_mem_center_iff]
  constructor
  · rintro ⟨c, hc, _⟩
    rw [hD_pow k] at hc
    have h00 : (u : F) ^ k = c := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) hc
    have h11 : (u⁻¹ : F) ^ k = c := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 1) hc
    have h2k : (u : F) ^ (2 * k) = 1 := by
      calc (u : F) ^ (2 * k) = (u : F) ^ k * (u⁻¹ : F) ^ k := by rw [two_mul, pow_add, h00, h11]
        _ = ((u : F) * (u⁻¹ : F)) ^ k := (mul_pow _ _ k).symm
        _ = 1 := by simp
    exact hu_ord ▸ orderOf_dvd_of_pow_eq_one
      (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h2k))
  · intro hdvd
    have hu2k : u ^ (2 * k) = 1 := by rw [← orderOf_dvd_iff_pow_eq_one, hu_ord]; exact hdvd
    have h2k : ((u : F) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu2k
    have hinv : (u⁻¹ : F) ^ k = (u : F) ^ k := by
      have hmul : (u : F) ^ k * (u⁻¹ : F) ^ k = 1 := by rw [← mul_pow]; simp
      calc (u⁻¹ : F) ^ k = ((u : F) ^ k) ^ 2 * (u⁻¹ : F) ^ k := by rw [h2k, one_mul]
        _ = (u : F) ^ k * ((u : F) ^ k * (u⁻¹ : F) ^ k) := by ring
        _ = (u : F) ^ k := by rw [hmul, mul_one]
    exact ⟨(u : F) ^ k, by rw [hD_pow k, hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp, h2k⟩

private lemma exists_orderOf_nonsplitTorus_psl2 (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p e),
      orderOf g = (p ^ e + 1) / Nat.gcd 2 (p ^ e + 1) := by
  classical
  let F := GaloisField p e
  let E := GaloisField p (2 * e)
  have hp : p.Prime := Fact.out
  have h2e : 0 < 2 * e := by omega
  have hF_card : Nat.card F = p ^ e := GaloisField.card p e he.ne'
  have hE_card : Nat.card E = p ^ (2 * e) := GaloisField.card p (2 * e) h2e.ne'
  have hq_ge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  have hfin_dvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) E := by
    rw [GaloisField.finrank p he.ne', GaloisField.finrank p h2e.ne']; exact dvd_mul_left e 2
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E) hfin_dvd
  have hf_inj : Function.Injective f := f.toRingHom.injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  have hEu_card : Nat.card Eˣ = p ^ (2 * e) - 1 := by rw [Nat.card_units, hE_card]
  obtain ⟨w, hw_gen⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hw_ord : orderOf w = p ^ (2 * e) - 1 := by
    have htop : Subgroup.zpowers w = ⊤ := eq_top_iff.mpr fun x _ ↦ hw_gen x
    rw [← hEu_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers]
  let z : Eˣ := w ^ (p ^ e - 1)
  have hfac : p ^ (2 * e) - 1 = (p ^ e - 1) * (p ^ e + 1) := by
    rw [show p ^ (2 * e) = (p ^ e) ^ 2 by rw [mul_comm, pow_mul]]
    simpa [mul_comm] using Nat.sq_sub_sq (p ^ e) 1
  have hz_ord : orderOf z = p ^ e + 1 := by
    rw [orderOf_pow, hw_ord, hfac, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by omega)]
  have hz_pow : (z : E) ^ (p ^ e + 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hz_ord, pow_orderOf_eq_one, Units.val_one]
  have hz_not_mem : ∀ x : F, f x ≠ (z : E) := fun x hfx ↦ by
    let xu : Fˣ := Units.mk0 x (fun h0 ↦ z.ne_zero (hfx.symm.trans (by rw [h0, map_zero])))
    have hxu : xu ^ (p ^ e - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp <| by
      have hc : Nat.card Fˣ = p ^ e - 1 := by rw [Nat.card_units, hF_card]
      exact hc ▸ orderOf_dvd_natCard xu
    have hz_q1 : z ^ (p ^ e - 1) = 1 := Units.ext <| by
      calc ((z ^ (p ^ e - 1) : Eˣ) : E) = (z : E) ^ (p ^ e - 1) := Units.val_pow_eq_pow_val _ _
        _ = f (x ^ (p ^ e - 1)) := by rw [← hfx, map_pow]
        _ = f 1 := by
          have hxpow : x ^ (p ^ e - 1) = ((xu ^ (p ^ e - 1) : Fˣ) : F) :=
            (Units.val_pow_eq_pow_val xu (p ^ e - 1)).symm
          rw [hxpow, hxu, Units.val_one]
        _ = 1 := map_one f
    have hle := Nat.le_of_dvd (by omega) (hz_ord ▸ orderOf_dvd_of_pow_eq_one hz_q1)
    omega
  let t : E := (z : E) + (z : E) ^ (p ^ e)
  have ht_frob : t ^ (p ^ e) = t := by
    dsimp only [t]
    rw [add_pow_char_pow, ← pow_mul, ← pow_add, show e + e = 2 * e by omega]
    have hzE : (z : E) ^ p ^ (2 * e) = (z : E) := by
      rw [← (Nat.card_eq_fintype_card.symm.trans hE_card : Fintype.card E = p ^ (2 * e)),
        FiniteField.pow_card]
    rw [hzE, add_comm]
  have ht_mem : ∃ t₀ : F, f t₀ = t := by
    let P : Polynomial E := Polynomial.X ^ (p ^ e) - Polynomial.X
    have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < p ^ e)
    have hP_deg : P.natDegree = p ^ e := Polynomial.natDegree_X_pow_sub_X (by omega : 1 < p ^ e)
    let S : Finset E := Finset.univ.image f
    have hS_sub : S ⊆ P.roots.toFinset := fun y hy ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        ← map_sub]
      have hxF : x ^ (p ^ e) = x := by
        rw [← (Nat.card_eq_fintype_card.symm.trans hF_card : Fintype.card F = p ^ e),
          FiniteField.pow_card]
      rw [hxF, sub_self, map_zero]
    have hS_card : S.card = p ^ e := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ← Nat.card_eq_fintype_card,
        hF_card]
    have hroots_le : P.roots.toFinset.card ≤ p ^ e :=
      (Multiset.toFinset_card_le _).trans (hP_deg ▸ Polynomial.card_roots' P)
    have ht_root : t ∈ S := by
      rw [Finset.eq_of_subset_of_card_le hS_sub (by omega)]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, ht_frob]
    obtain ⟨t₀, _, ht₀⟩ := Finset.mem_image.mp ht_root
    exact ⟨t₀, ht₀⟩
  obtain ⟨t₀, ht₀⟩ := ht_mem
  let B : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![0, 1; -1, t₀], by simp [Matrix.det_fin_two]⟩
  let v : Fin 2 → E := ![1, (z : E)]
  have hBv : (B.1.map f).mulVec v = (z : E) • v := by
    ext i
    match i with
    | 0 => simp [B, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | 1 =>
      have h1 : (B.1.map f).mulVec v 1 = (-1 : E) + f t₀ * (z : E) := by
        simp [B, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h2 : ((z : E) • v) 1 = (z : E) * (z : E) := by simp [v]
      rw [h1, h2, ht₀]
      calc (-1 : E) + ((z : E) + (z : E) ^ p ^ e) * (z : E)
          = -1 + (z : E) * (z : E) + (z : E) ^ (p ^ e + 1) := by rw [pow_succ]; ring
        _ = (z : E) * (z : E) := by rw [hz_pow]; ring
  have hBpow_v : ∀ k : ℕ, ((B ^ k).1.map f).mulVec v = (z : E) ^ k • v := fun k ↦ by
    induction k with
    | zero =>
      ext i
      have h1 : ((B ^ 0).1.map f) = (1 : Matrix (Fin 2) (Fin 2) E) := by
        ext r s; fin_cases r <;> fin_cases s <;> simp
      rw [h1, Matrix.one_mulVec, pow_zero, one_smul]
    | succ k ih =>
      have hmap_mul : ((B ^ (k + 1)).1.map f) = ((B ^ k).1.map f) * (B.1.map f) := by
        rw [pow_succ]; exact f.toRingHom.mapMatrix.map_mul (B ^ k).1 B.1
      rw [hmap_mul, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
  refine ⟨QuotientGroup.mk B, orderOf_eq_div_gcd_two fun k ↦ ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, sl2_mem_center_iff]
  constructor
  · rintro ⟨c, hc, hc2⟩
    have hmap : (B ^ k).1.map f = f c • (1 : Matrix (Fin 2) (Fin 2) E) := by
      rw [hc]; ext r s; fin_cases r <;> fin_cases s <;> simp
    have hv := hBpow_v k
    rw [hmap, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hv0 : f c = (z : E) ^ k := by simpa [v] using congrArg (fun w : Fin 2 → E ↦ w 0) hv
    have hz2k : (z : E) ^ (2 * k) = 1 := by
      rw [mul_comm 2 k, pow_mul, ← hv0, ← map_pow, hc2, map_one]
    exact hz_ord ▸ orderOf_dvd_of_pow_eq_one
      (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hz2k))
  · intro hdvd
    have hz2k : z ^ (2 * k) = 1 := by rw [← orderOf_dvd_iff_pow_eq_one, hz_ord]; exact hdvd
    have hsq : ((z : E) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz2k
    let ε : F := if (z : E) ^ k = 1 then 1 else -1
    have hε2 : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> ring
    have hfε : f ε = (z : E) ^ k := by
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · simp [ε, h1]
      · dsimp only [ε]; split_ifs with h1 <;> simp [h1, hm1]
    let M : Matrix (Fin 2) (Fin 2) F := (B ^ k).1 - ε • (1 : Matrix (Fin 2) (Fin 2) F)
    have hMv : (M.map f).mulVec v = 0 := by
      have hM_map : M.map f = (B ^ k).1.map f - f ε • (1 : Matrix (Fin 2) (Fin 2) E) := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [M]
      rw [hM_map, Matrix.sub_mulVec, hBpow_v k, Matrix.smul_mulVec, Matrix.one_mulVec, hfε,
        sub_self]
    have hrow : ∀ i : Fin 2, M i 0 = 0 ∧ M i 1 = 0 := fun i ↦ by
      have hi := congrArg (fun w : Fin 2 → E ↦ w i) hMv
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
        Pi.zero_apply] at hi
      have h1 : M i 1 = 0 := by
        by_contra hne
        have hfne : f (M i 1) ≠ 0 := fun h0 ↦ hne (hf_inj (h0.trans (map_zero f).symm))
        exact hz_not_mem (-(M i 0) / M i 1)
          (by rw [map_div₀, map_neg]; exact div_eq_of_eq_mul hfne (by linear_combination -hi))
      have h0 : M i 0 = 0 := by
        rw [h1, map_zero, zero_mul, add_zero] at hi
        exact hf_inj (hi.trans (map_zero f).symm)
      exact ⟨h0, h1⟩
    refine ⟨ε, ?_, hε2⟩
    ext i j
    exact sub_eq_zero.mp (by fin_cases j <;> [exact (hrow i).1; exact (hrow i).2])

private lemma three_dvd_two_pow_odd_add_one : ∀ k : ℕ, 3 ∣ 2 ^ (2 * k + 1) + 1
  | 0 => by decide
  | k + 1 => by
    obtain ⟨t, ht⟩ := three_dvd_two_pow_odd_add_one k
    have : 0 < 2 ^ (2 * k + 1) + 1 := Nat.succ_pos _
    have hstep : 2 ^ (2 * (k + 1) + 1) + 1 + 3 = 4 * (2 ^ (2 * k + 1) + 1) := by ring
    exact ⟨4 * t - 1, by omega⟩

private lemma not_hasPrimeOrderElements_psl_two_galoisField (p e : ℕ) [Fact p.Prime]
    (he : 0 < e) (hq7 : 7 ≤ p ^ e) :
    ¬ HasPrimeOrderElements (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p e)) := by
  intro hG
  have hp : p.Prime := Fact.out
  obtain ⟨g₁, hg₁⟩ := exists_orderOf_splitTorus_psl2 p e he
  obtain ⟨g₂, hg₂⟩ := exists_orderOf_nonsplitTorus_psl2 p e he
  have hprime_of_gt1 : ∀ {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p e)},
      1 < orderOf g → (orderOf g).Prime := fun {g} hgt ↦
    (hasPrimeOrderElements_iff.mp hG) g (orderOf_eq_one_iff.not.mp (by omega))
  by_cases hp2 : p = 2
  · subst hp2
    have he3 : 3 ≤ e := by by_contra hlt; interval_cases e <;> omega
    have h2e_even : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
    have hgcd1 : Nat.gcd 2 (2 ^ e - 1) = 1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one
    have hgcd2 : Nat.gcd 2 (2 ^ e + 1) = 1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one
    rw [hgcd1, Nat.div_one] at hg₁; rw [hgcd2, Nat.div_one] at hg₂
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : 4 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ k by omega)
      have hfac : 2 ^ (k + k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
        rw [← two_mul, mul_comm, pow_mul]; simpa [mul_comm] using Nat.sq_sub_sq (2 ^ k) 1
      have hpr := hprime_of_gt1 (by rw [hg₁]; omega)
      rw [hg₁, hfac, Nat.prime_mul_iff] at hpr; omega
    · have hpr := hprime_of_gt1 (by rw [hg₂]; omega)
      rw [hg₂] at hpr
      rcases (Nat.dvd_prime hpr).mp (three_dvd_two_pow_odd_add_one k) with h31 | h3eq <;> omega
  · obtain ⟨s, hs⟩ := (hp.odd_of_ne_two hp2).pow (n := e)
    have hgcd1 : Nat.gcd 2 (p ^ e - 1) = 2 := Nat.gcd_eq_left ⟨s, by omega⟩
    have hgcd2 : Nat.gcd 2 (p ^ e + 1) = 2 := Nat.gcd_eq_left ⟨s + 1, by omega⟩
    have ho1 : orderOf g₁ = s := by rw [hg₁, hgcd1]; omega
    have ho2 : orderOf g₂ = s + 1 := by rw [hg₂, hgcd2]; omega
    have hp1 : s.Prime := ho1 ▸ hprime_of_gt1 (by omega)
    have hp2' : (s + 1).Prime := ho2 ▸ hprime_of_gt1 (by omega)
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rcases (Nat.dvd_prime hp1).mp (show 2 ∣ t + t from ⟨t, by omega⟩) with h21 | h2eq <;> omega
    · rcases (Nat.dvd_prime hp2').mp (show 2 ∣ 2 * t + 1 + 1 from ⟨t + 1, by omega⟩) with
        h21 | h2eq <;> omega

private lemma not_hasPrimeOrderElements_psl_congr {n : ℕ} (hn : n = 2) (p e : ℕ) [Fact p.Prime]
    (he : 0 < e) (hq7 : 7 ≤ p ^ e) :
    ¬ HasPrimeOrderElements (Matrix.ProjectiveSpecialLinearGroup (Fin n) (GaloisField p e)) := by
  subst hn; exact not_hasPrimeOrderElements_psl_two_galoisField p e he hq7

end SuzukiAndPSL2Exclusion

/-! ### 5. Classification of Non-Solvable Prime-Order-Element Groups (Theorem B(c)) -/

section NonSolvableClassification

universe u

private lemma card_lt_of_ne_top {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : H ≠ ⊤) :
    Nat.card H < Nat.card G := by
  have hm := H.card_mul_index
  have hne0 : H.index ≠ 0 := H.index_ne_zero_of_finite
  have hne1 : H.index ≠ 1 := fun h1 ↦ hH (Subgroup.index_eq_one.mp h1)
  have hge2 : 2 ≤ H.index := by omega
  have hpos : 0 < Nat.card H := Nat.card_pos
  nlinarith

private lemma card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) (hN : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hgt1 : 1 < Nat.card N :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot N).mpr hN)
  have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  nlinarith

private lemma card_sylow_two_of_mulEquiv_a5 {N : Type*} [Group N] [Finite N]
    (e : N ≃* alternatingGroup (Fin 5)) :
    Nat.card (Sylow 2 N) = 5 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 2 N))
  let S' : Subgroup (alternatingGroup (Fin 5)) := (S : Subgroup N).map e.toMonoidHom
  have hS'_card : Nat.card S' = Nat.card (S : Subgroup N) :=
    (Nat.card_congr (e.subgroupMap (S : Subgroup N)).toEquiv).symm
  have hS'_p : IsPGroup 2 S' := S.isPGroup.of_equiv (e.subgroupMap (S : Subgroup N))
  have hS'_idx : S'.index = (S : Subgroup N).index := by
    have hm1 := (S : Subgroup N).card_mul_index
    have hm2 := S'.card_mul_index
    rw [Nat.card_congr e.toEquiv] at hm1
    rw [hS'_card] at hm2
    exact Nat.mul_left_cancel Nat.card_pos (hm2.trans hm1.symm)
  have hS'_not_dvd : ¬ 2 ∣ S'.index := by
    rw [hS'_idx]
    have hm := (S : Subgroup N).card_mul_index
    have h60 : Nat.card N = 60 :=
      (Nat.card_congr e.toEquiv).trans alternatingGroup.natCard_fin_five
    have hfact : (Nat.card N).factorization 2 = 2 := by
      rw [h60, show (60 : ℕ) = 2 ^ 2 * 15 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15), add_zero]
    have hSc : Nat.card (S : Subgroup N) = 4 := by simpa [hfact] using S.card_eq_multiplicity
    rw [hSc, h60] at hm; omega
  let T : Sylow 2 (alternatingGroup (Fin 5)) := hS'_p.toSylow hS'_not_dvd
  have hmap_norm : (Subgroup.normalizer ((S : Subgroup N) : Set N)).map e.toMonoidHom =
      Subgroup.normalizer (S' : Set (alternatingGroup (Fin 5))) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, Subgroup.mem_normalizer_iff]
    refine ⟨fun hx z ↦ ?_, fun hx w ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := e.surjective z
      simpa only [S', SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, ← map_inv,
        ← map_mul, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx w
    · simpa only [S', SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, ← map_inv,
        ← map_mul, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx (e w)
  have hidx_eq : (Subgroup.normalizer ((S : Subgroup N) : Set N)).index =
      (Subgroup.normalizer (S' : Set (alternatingGroup (Fin 5)))).index := by
    have hm1 := (Subgroup.normalizer ((S : Subgroup N) : Set N)).card_mul_index
    have hm2 := (Subgroup.normalizer (S' : Set (alternatingGroup (Fin 5)))).card_mul_index
    have hN_eq : Nat.card (Subgroup.normalizer (S' : Set (alternatingGroup (Fin 5)))) =
        Nat.card (Subgroup.normalizer ((S : Subgroup N) : Set N)) := by
      rw [← hmap_norm]
      exact (Nat.card_congr
        (e.subgroupMap (Subgroup.normalizer ((S : Subgroup N) : Set N))).toEquiv).symm
    rw [Nat.card_congr e.toEquiv] at hm1
    rw [hN_eq] at hm2
    exact Nat.mul_left_cancel Nat.card_pos (hm1.trans hm2.symm)
  have hS_eq : Nat.card (Sylow 2 N) = (Subgroup.normalizer ((S : Subgroup N) : Set N)).index :=
    S.card_eq_index_normalizer
  have hT_eq : Nat.card (Sylow 2 (alternatingGroup (Fin 5))) =
      (Subgroup.normalizer (S' : Set (alternatingGroup (Fin 5)))).index :=
    T.card_eq_index_normalizer
  exact hS_eq.trans (hidx_eq.trans (hT_eq.symm.trans natCard_sylow_two_and_a5A4.1))

private lemma exists_mulEquiv_alternatingGroup_fin_five_of_not_isSolvable :
    ∀ n : ℕ, ∀ {G : Type u} [Group G] [Finite G], Nat.card G = n →
      HasPrimeOrderElements G → ¬ Group.IsSolvable G →
      Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hG hnsolv
    classical
    have hG_nt : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnsolv inferInstance
    -- Step 1: `G` has no proper nontrivial normal subgroup, hence `IsSimpleGroup G`
    have hG_simple : IsSimpleGroup G := by
      refine ⟨fun N hN ↦ ?_⟩
      by_contra hne
      push Not at hne
      obtain ⟨hN_bot, hN_top⟩ := hne
      by_cases hN_solv : Group.IsSolvable N
      · -- Case 1b: `N` solvable ⇒ `G / N ≃* A₅`, contradict Frobenius structure on pullbacks
        have hquot_nsolv : ¬ Group.IsSolvable (G ⧸ N) := fun _ ↦
          hnsolv (Group.isSolvable_of_subgroup_quotient N)
        obtain ⟨e⟩ := ih (Nat.card (G ⧸ N)) (hcard ▸ card_quotient_lt_of_ne_bot N hN_bot) rfl
          (hG.quotient N) hquot_nsolv
        let π : G →* alternatingGroup (Fin 5) := e.toMonoidHom.comp (QuotientGroup.mk' N)
        have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective N)
        have hπ_ker : π.ker = N := by
          ext g
          simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            map_eq_one_iff _ e.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        have hpull : ∀ U : Subgroup (alternatingGroup (Fin 5)),
            let H := U.comap π
            let φ : ↥H →* ↥U := (π.comp H.subtype).codRestrict U fun ⟨_, hx⟩ ↦ hx
            Function.Surjective φ ∧ Nat.card H = Nat.card N * Nat.card U ∧
              (Group.IsSolvable U → Group.IsSolvable H) := fun U ↦ by
          let H := U.comap π
          let φ : ↥H →* ↥U := (π.comp H.subtype).codRestrict U fun ⟨_, hx⟩ ↦ hx
          have hφ_surj : Function.Surjective φ := fun ⟨u, hu⟩ ↦ by
            obtain ⟨g, rfl⟩ := hπ_surj u; exact ⟨⟨g, hu⟩, rfl⟩
          have hN_le_H : N ≤ H := fun x hx ↦ by
            change π x ∈ U; rw [MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hx)]; exact U.one_mem
          have hφ_ker : φ.ker = N.subgroupOf H := by
            ext ⟨x, hx⟩
            simp only [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
              MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
              Subgroup.coe_one, ← hπ_ker]
          have eHU : (↥H ⧸ N.subgroupOf H) ≃* ↥U :=
            (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
          have hcardH : Nat.card H = Nat.card N * Nat.card U := by
            have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf H)
            rw [Nat.card_congr eHU.toEquiv,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_H).toEquiv, mul_comm] at hm
            exact hm
          refine ⟨hφ_surj, hcardH, fun hUs ↦ ?_⟩
          have : Group.IsSolvable (N.subgroupOf H) :=
            (Subgroup.subgroupOfEquivOfLe hN_le_H).isSolvable_congr.mpr hN_solv
          have : Group.IsSolvable (↥H ⧸ N.subgroupOf H) := eHU.isSolvable_congr.mpr hUs
          exact Group.isSolvable_of_subgroup_quotient (N.subgroupOf H)
        -- Pull back `a5S3` to force `3 ∣ Nat.card N`
        obtain ⟨hφS_surj, hH_card, hH_solv_of⟩ := hpull a5S3
        let H := a5S3.comap π
        let φS : ↥H →* ↥a5S3 := (π.comp H.subtype).codRestrict a5S3 fun ⟨_, hx⟩ ↦ hx
        have hS3_solv : Group.IsSolvable a5S3 :=
          Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_three natCard_a5S3
        have hH_nnil : ¬ Group.IsNilpotent H :=
          not_isNilpotent_of_six_dvd (hG.subgroup H)
            (hH_card ▸ natCard_a5S3 ▸ ⟨Nat.card N * 3, by ring⟩)
            (hH_card ▸ natCard_a5S3 ▸ ⟨Nat.card N * 2, by ring⟩)
        obtain ⟨p, q, P, Q, hQ, hp, hq, _, _, hPp, _, _, hQ_card, hP_ker⟩ :=
          (isSolvable_and_not_isNilpotent_iff_frobenius (hG.subgroup H)).mp
            ⟨hH_solv_of hS3_solv, hH_nnil⟩
        have hPQ_comp : P.IsComplement' Q :=
          hP_ker ▸ TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨a, ha⟩ := hPp.exists_card_eq
        have hH_pq : Nat.card H = p ^ a * q := by
          have hm := hPQ_comp.card_mul_card; rw [ha, hQ_card] at hm; exact hm.symm
        have hH_6 : Nat.card N * 6 = p ^ a * q := by rw [← hH_pq, hH_card, natCard_a5S3]
        have h2_pq : 2 ∣ p ^ a * q := ⟨Nat.card N * 3, by omega⟩
        have h3_pq : 3 ∣ p ^ a * q := ⟨Nat.card N * 2, by omega⟩
        have hp_or_q_2 : p = 2 ∨ q = 2 := by
          rcases Nat.prime_two.dvd_mul.mp h2_pq with h2p | h2q
          · exact Or.inl (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2p)).resolve_left
              (by decide)).symm
          · exact Or.inr (((Nat.dvd_prime hq).mp h2q).resolve_left (by decide)).symm
        have hp_or_q_3 : p = 3 ∨ q = 3 := by
          rcases Nat.prime_three.dvd_mul.mp h3_pq with h3p | h3q
          · exact Or.inl (((Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow h3p)).resolve_left
              (by decide)).symm
          · exact Or.inr (((Nat.dvd_prime hq).mp h3q).resolve_left (by decide)).symm
        have h3_dvd_N : 3 ∣ Nat.card N := by
          rcases hp_or_q_2 with rfl | rfl
          · have hq3 : q = 3 := hp_or_q_3.resolve_left (by decide)
            subst hq3; exfalso
            let Pbar : Subgroup a5S3 := P.map φS
            have hP_norm : P.Normal :=
              hP_ker ▸ TauCeti.frobeniusKernelSubgroup_normal hQ.isTISubgroup
            have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            obtain ⟨b, hb⟩ := (hPp.map φS).exists_card_eq
            have hPbar_dvd6 : 2 ^ b ∣ 6 := by
              rw [← hb, ← natCard_a5S3]; exact Subgroup.card_subgroup_dvd_card Pbar
            have hPbar_le2 : Nat.card Pbar ≤ 2 := by
              rw [hb]
              have hlt : b ≤ 1 := by
                by_contra hgt
                have h4 : 4 ∣ 2 ^ b := by
                  simpa using Nat.pow_dvd_pow 2 (show 2 ≤ b by omega)
                exact absurd (h4.trans hPbar_dvd6) (by decide)
              interval_cases b <;> decide
            have hmem_of_sq : ∀ x : a5S3, x ^ 2 = 1 → x ∈ Pbar := fun x hx2 ↦ by
              obtain ⟨y, rfl⟩ := hφS_surj x
              have hquot_card : Nat.card (↥H ⧸ P) = 3 := by
                have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup P
                rw [hH_pq, ha] at hm
                exact Nat.mul_right_cancel (pow_pos (by decide) a) (hm.symm.trans (mul_comm _ _))
              have hmk3 : (QuotientGroup.mk y : ↥H ⧸ P) ^ 3 = 1 :=
                orderOf_dvd_iff_pow_eq_one.mp (hquot_card ▸ orderOf_dvd_natCard _)
              have hy3_mem : y ^ 3 ∈ P := by
                rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hmk3
              have hφy3 : (φS y) ^ 3 ∈ Pbar := by
                rw [← map_pow]; exact Subgroup.mem_map_of_mem φS hy3_mem
              have hφy_eq : (φS y) ^ 3 = φS y := by
                rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hx2, one_mul]
              exact hφy_eq ▸ hφy3
            let d1 : a5S3 := ⟨a5InvD, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
            let d2 : a5S3 := ⟨a5ThreeC * a5InvD, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
            let f3 : Fin 3 → Pbar := fun i ↦ match i with
              | 0 => ⟨1, Pbar.one_mem⟩
              | 1 => ⟨d1, hmem_of_sq d1 (Subtype.ext (by decide))⟩
              | 2 => ⟨d2, hmem_of_sq d2 (Subtype.ext (by decide))⟩
            have hf3_inj : Function.Injective f3 := fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;> first | rfl |
                (have hval := congrArg (fun z : Pbar ↦ z.1.1) hij
                 simp only [f3, d1, d2, Subgroup.coe_one] at hval
                 exact absurd hval (by decide))
            have h3_le : 3 ≤ Nat.card Pbar := by
              simpa [Nat.card_fin] using Nat.card_le_card_of_injective f3 hf3_inj
            omega
          · have hp3 : p = 3 := hp_or_q_3.resolve_right (by decide)
            subst hp3
            have hN_gt1 : 1 < Nat.card N :=
              Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot N).mpr hN_bot)
            obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
              (show Nat.card N ∣ 3 ^ a from ⟨3, by omega⟩)
            rcases c with _ | c
            · rw [pow_zero] at hc; omega
            · rw [hc]; exact dvd_pow_self 3 (Nat.succ_ne_zero c)
        -- Pull back `a5A4` to get `4 ∣ |K|` and `9 ∣ |K|`, contradicting `|K| = p'^b * q'`
        obtain ⟨_, hK_card, hK_solv_of⟩ := hpull a5A4
        let K := a5A4.comap π
        have hA4_solv : Group.IsSolvable a5A4 :=
          Group.isSolvable_of_natCard_eq_prime_sq_mul_prime Nat.prime_two Nat.prime_three
            natCard_sylow_two_and_a5A4.2
        have hK_nnil : ¬ Group.IsNilpotent K :=
          not_isNilpotent_of_six_dvd (hG.subgroup K)
            (hK_card ▸ natCard_sylow_two_and_a5A4.2 ▸ ⟨Nat.card N * 6, by ring⟩)
            (hK_card ▸ natCard_sylow_two_and_a5A4.2 ▸ ⟨Nat.card N * 4, by ring⟩)
        obtain ⟨p', q', P', Q', hQ', hp', hq', _, _, hP'p, _, _, hQ'_card, hP'_ker⟩ :=
          (isSolvable_and_not_isNilpotent_iff_frobenius (hG.subgroup K)).mp
            ⟨hK_solv_of hA4_solv, hK_nnil⟩
        have hPQ'_comp : P'.IsComplement' Q' :=
          hP'_ker ▸ TauCeti.frobeniusKernel_isComplement' hQ'.isTISubgroup
        have : Fact p'.Prime := ⟨hp'⟩
        obtain ⟨b, hb⟩ := hP'p.exists_card_eq
        have hK_pq : Nat.card K = p' ^ b * q' := by
          have hm := hPQ'_comp.card_mul_card; rw [hb, hQ'_card] at hm; exact hm.symm
        obtain ⟨t, ht⟩ := h3_dvd_N
        have hK_eq : p' ^ b * q' = 36 * t := by
          rw [← hK_pq, hK_card, natCard_sylow_two_and_a5A4.2, ht]; ring
        have h4K : 4 ∣ p' ^ b * q' := ⟨9 * t, by omega⟩
        have h9K : 9 ∣ p' ^ b * q' := ⟨4 * t, by omega⟩
        have hp'2 : p' = 2 := by
          by_contra hne2
          have h4q : 4 ∣ q' :=
            (((Nat.coprime_primes Nat.prime_two hp').mpr (Ne.symm hne2)).pow 2 b
              |>.dvd_of_dvd_mul_left) h4K
          rcases (Nat.dvd_prime hq').mp h4q with h41 | h4eq
          · omega
          · exact absurd (h4eq ▸ hq') (by decide)
        have hp'3 : p' = 3 := by
          by_contra hne3
          have h9q : 9 ∣ q' :=
            (((Nat.coprime_primes Nat.prime_three hp').mpr (Ne.symm hne3)).pow 2 b
              |>.dvd_of_dvd_mul_left) h9K
          rcases (Nat.dvd_prime hq').mp h9q with h91 | h9eq
          · omega
          · exact absurd (h9eq ▸ hq') (by decide)
        omega
      · -- Case 1a: `N` non-solvable ⇒ `N ≃* A₅`, conjugation on `Sylow 2 N` gives `G ≃* S₅`
        obtain ⟨e⟩ := ih (Nat.card N) (hcard ▸ card_lt_of_ne_top hN_top) rfl
          (hG.subgroup N) hN_solv
        have hN_card : Nat.card N = 60 :=
          (Nat.card_congr e.toEquiv).trans alternatingGroup.natCard_fin_five
        have hSyl_card : Nat.card (Sylow 2 N) = 5 := card_sylow_two_of_mulEquiv_a5 e
        let ψ : G →* Equiv.Perm (Sylow 2 N) :=
          (MulAction.toPermHom (MulAut N) (Sylow 2 N)).comp (MulAut.conjNormal : G →* MulAut N)
        have hker_inf : ψ.ker ⊓ N = ⊥ := by
          have : ((ψ.ker ⊓ N).subgroupOf N).Normal :=
            (Subgroup.normal_inf_normal ψ.ker N).subgroupOf N
          have : IsSimpleGroup N := e.isSimpleGroup
          rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((ψ.ker ⊓ N).subgroupOf N) with
            hbot | htop
          · rw [eq_bot_iff]
            intro x hx
            have hxN : (⟨x, hx.2⟩ : N) ∈ (⊥ : Subgroup N) := hbot ▸ hx
            exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hxN))
          · exfalso
            have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 2 N))
            have hS_norm : (S : Subgroup N).Normal := ⟨fun s hs x ↦ by
              have hx_mem : (x : G) ∈ ψ.ker :=
                (show x ∈ (ψ.ker ⊓ N).subgroupOf N from htop ▸ Subgroup.mem_top x).1
              have hfix : (MulAut.conjNormal (x : G) : MulAut N) • S = S :=
                congrArg (fun p : Equiv.Perm (Sylow 2 N) ↦ p S) (MonoidHom.mem_ker.mp hx_mem)
              have hconj_eq : (MulAut.conjNormal (x : G) : MulAut N) = MulAut.conj x := by
                ext y; rfl
              rw [hconj_eq] at hfix
              have heq : (S : Subgroup N).map (MulAut.conj x).toMonoidHom = (S : Subgroup N) := by
                have h1 : ((x • S : Sylow 2 N) : Subgroup N) = (S : Subgroup N) :=
                  congrArg (·.toSubgroup) hfix
                rw [Sylow.coe_subgroup_smul] at h1
                exact h1
              exact heq ▸ Subgroup.mem_map_of_mem _ hs⟩
            have hidx1 : (Subgroup.normalizer ((S : Subgroup N) : Set N)).index = 1 := by
              rw [Subgroup.normalizer_eq_top_iff.mpr hS_norm, Subgroup.index_top]
            have hS_eq : Nat.card (Sylow 2 N) =
                (Subgroup.normalizer ((S : Subgroup N) : Set N)).index :=
              S.card_eq_index_normalizer
            rw [hidx1, hSyl_card] at hS_eq; omega
        have hker_bot : ψ.ker = ⊥ := by
          rw [eq_bot_iff]
          intro g hg
          have hcomm_N : ∀ x : N, Commute g (x : G) := fun x ↦ by
            have h1 : g * (x : G) * g⁻¹ * (x : G)⁻¹ ∈ ψ.ker := by
              have hginv := ψ.normal_ker.conj_mem g⁻¹ (ψ.ker.inv_mem hg) (x : G)
              simpa [mul_assoc] using ψ.ker.mul_mem hg hginv
            have h2 : g * (x : G) * g⁻¹ * (x : G)⁻¹ ∈ N :=
              N.mul_mem (hN.conj_mem (x : G) x.2 g) (N.inv_mem x.2)
            have hone : g * (x : G) * g⁻¹ * (x : G)⁻¹ = 1 :=
              Subgroup.mem_bot.mp (hker_inf ▸ ⟨h1, h2⟩)
            rw [commute_iff_eq]
            calc g * (x : G) = (g * (x : G) * g⁻¹ * (x : G)⁻¹) * ((x : G) * g) := by group
              _ = (x : G) * g := by rw [hone, one_mul]
          by_contra hg1
          let a' : N := e.symm a5InvA
          let c' : N := e.symm a5ThreeC
          have ha'_ord : orderOf (a' : G) = 2 := by
            rw [Subgroup.orderOf_coe, e.symm.orderOf_eq, a5InvA_ord]
          have hc'_ord : orderOf (c' : G) = 3 := by
            rw [Subgroup.orderOf_coe, e.symm.orderOf_eq, a5ThreeC_ord]
          have h2 := hG.orderOf_eq_of_commute hg1
            (fun h1 ↦ by rw [h1, orderOf_one] at ha'_ord; omega) (hcomm_N a')
          have h3 := hG.orderOf_eq_of_commute hg1
            (fun h1 ↦ by rw [h1, orderOf_one] at hc'_ord; omega) (hcomm_N c')
          rw [ha'_ord] at h2; rw [hc'_ord] at h3; omega
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
        let _ := Fintype.ofFinite G
        let _ := Fintype.ofFinite (Sylow 2 N)
        have hperm_card : Nat.card (Equiv.Perm (Sylow 2 N)) = 120 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hSyl_card]
          decide
        have hdvd120 : Nat.card G ∣ 120 := hperm_card ▸ Subgroup.card_dvd_of_injective ψ hψ_inj
        obtain ⟨k, hk⟩ := hN_card ▸ Subgroup.card_subgroup_dvd_card N
        have h60_lt : 60 < Nat.card G := hN_card ▸ card_lt_of_ne_top hN_top
        have hG120 : Nat.card G = 120 := by
          rw [hk] at hdvd120 h60_lt
          have hk_dvd : k ∣ 2 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 60)).mp hdvd120
          have := Nat.le_of_dvd (by decide) hk_dvd
          rw [hk]; omega
        have hψ_bij : Function.Bijective ψ :=
          (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG120, hperm_card]⟩
        let e5 : Sylow 2 N ≃ Fin 5 :=
          Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hSyl_card)
        let ePerm5 : Equiv.Perm (Sylow 2 N) ≃* Equiv.Perm (Fin 5) :=
          { toEquiv := Equiv.permCongr e5
            map_mul' := fun a b ↦ by ext x; simp [Equiv.permCongr_apply] }
        exact not_hasPrimeOrderElements_perm_fin_five
          (hG.of_mulEquiv ((MulEquiv.ofBijective ψ hψ_bij).trans ePerm5))
    -- Step 2: `G` is a nonabelian simple $N$-group
    have hG_ns : Group.IsNonabelianSimple G :=
      Group.isNonabelianSimple_iff.mpr ⟨hG_simple, fun _ ↦ hnsolv inferInstance⟩
    have hG_NGroup : Group.IsNGroup G := by
      refine Group.isNGroup_iff.mpr ⟨inferInstance, fun S hS_ne hS_solv ↦ ?_⟩
      let L := Subgroup.normalizer (S : Set G)
      have hL_ne_top : L ≠ ⊤ := fun htop ↦ by
        have : S.Normal := Subgroup.normalizer_eq_top_iff.mp htop
        have hS_top : S = ⊤ := (hG_simple.eq_bot_or_eq_top_of_normal S).resolve_left hS_ne
        exact hnsolv (((MulEquiv.subgroupCongr hS_top).trans Subgroup.topEquiv).isSolvable_congr.mp
          hS_solv)
      by_contra hL_nsolv
      obtain ⟨eL⟩ := ih (Nat.card L) (hcard ▸ card_lt_of_ne_top hL_ne_top) rfl
        (hG.subgroup L) hL_nsolv
      have : (S.subgroupOf L).Normal := Subgroup.normal_in_normalizer
      have : IsSimpleGroup L := eL.isSimpleGroup
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (S.subgroupOf L) with hbot | htop
      · exact hS_ne (eq_bot_iff.mpr fun x hx ↦ by
          have hxL : (⟨x, Subgroup.le_normalizer hx⟩ : L) ∈ (⊥ : Subgroup L) := hbot ▸ hx
          exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hxL)))
      · have hSL_solv : Group.IsSolvable (S.subgroupOf L) :=
          (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).isSolvable_congr.mpr hS_solv
        exact hL_nsolv (((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).isSolvable_congr.mp
          hSL_solv)
    -- Step 3: Apply Thompson's $N$-group classification and eliminate all non-$A_5$ families
    obtain ⟨i, hi, ⟨e⟩⟩ :=
      Group.isThompsonNGroupFamily_iff.mp
        (PaperLib.Group.isThompsonNGroupFamily_of_isNGroup (G := G))
    have hi_prime : HasPrimeOrderElements i.Group := hG.of_mulEquiv e
    have hi_fin : Finite i.Group := Finite.of_equiv G e.toEquiv
    have hi_ng : Group.IsNGroup i.Group := Group.IsNGroup.of_mulEquiv e
    rcases (TauCeti.CFSGIndex.isThompsonNGroupIndex_iff i).mp hi with h6 | rfl
    · rw [TauCeti.CFSGIndex.isThompsonNGroupLiteralSixIndex_iff] at h6
      match i, h6, e, hi_prime, hi_fin, hi_ng with
      | .alternating _ _, Or.inl rfl, e, _, _, _ => exact ⟨e⟩
      | .alternating _ _, Or.inr (Or.inl rfl), _, hi_prime, _, _ =>
        exact False.elim (not_hasPrimeOrderElements_alternatingGroup_fin_six hi_prime)
      | .alternating _ _, Or.inr (Or.inr rfl), _, hi_prime, _, _ =>
        exact False.elim (not_hasPrimeOrderElements_alternatingGroup_fin_seven hi_prime)
      | .lie ⟨.A 1 q, hv⟩, _, _, hi_prime, _, _ =>
        exfalso
        have hv' := (TauCeti.LieTypeIndex.valid_iff _).mp hv
        have hq4 : 4 ≤ q.card := ((TauCeti.LieTypeIndex.inStandardRange_iff _).mp hv'.1).2 rfl
        have hndup := hv'.2
        simp only [TauCeti.LieTypeIndex.isDuplicateRepresentative_iff, true_and] at hndup
        have hq_ne6 : q.card ≠ 6 := fun h6 ↦ by
          have h2 : 2 ∣ q.p ^ q.exponent := by rw [← TauCeti.PrimePower.card_def, h6]; decide
          have h3 : 3 ∣ q.p ^ q.exponent := by rw [← TauCeti.PrimePower.card_def, h6]; decide
          have hp2 : q.p = 2 :=
            ((Nat.dvd_prime q.prime_p).mp (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left
              (by decide) |>.symm
          have hp3 : q.p = 3 :=
            ((Nat.dvd_prime q.prime_p).mp (Nat.prime_three.dvd_of_dvd_pow h3)).resolve_left
              (by decide) |>.symm
          omega
        have hq7 : 7 ≤ q.card := by
          have : q.card ≠ 4 := fun h4 ↦ hndup (Or.inl (Or.inl h4))
          have : q.card ≠ 5 := fun h5 ↦ hndup (Or.inl (Or.inr (Or.inl h5)))
          omega
        let d := TauCeti.TypeALieIndex.ofA 1 q hv
        have ePSL := TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA 1 q hv
        have hrank : d.1.rank + 1 = 2 := by
          simp [d, TauCeti.ValidLieTypeIndex.rank, TauCeti.ValidLieTypeIndex.dynkinType]
        have hchar : d.1.characteristic = q.p := by
          simp [d, TauCeti.ValidLieTypeIndex.characteristic]
        have hexp : d.1.fieldExponent = q.exponent := by
          simp [d, TauCeti.ValidLieTypeIndex.fieldExponent]
        have : Fact d.1.characteristic.Prime := ⟨d.1.characteristic_prime⟩
        have hpow7 : 7 ≤ d.1.characteristic ^ d.1.fieldExponent := by
          rw [hchar, hexp, ← TauCeti.PrimePower.card_def]; exact hq7
        exact not_hasPrimeOrderElements_psl_congr hrank d.1.characteristic d.1.fieldExponent
          (hexp ▸ q.exponent_pos) hpow7 (hi_prime.of_mulEquiv ePSL.symm)
      | .lie ⟨.suzuki m, hv⟩, _, _, hi_prime, _, _ =>
        exact False.elim (not_hasPrimeOrderElements_suzukiGroup m
          (hi_prime.of_mulEquiv (TauCeti.ValidLieTypeIndex.suzukiGroupEquivGroupSuzuki m hv).symm))
      | .lie ⟨.A 2 q, hv⟩, hq3, _, hi_prime, _, _ =>
        exfalso
        have hq : q.card = 3 := hq3
        have hord : Nat.card (TauCeti.CFSGIndex.lie ⟨.A 2 q, hv⟩).Group = 2 ^ 4 * 351 := by
          rw [TauCeti.CFSGIndex.natCard_group_eq_expectedOrder]
          simp only [TauCeti.CFSGIndex.expectedOrder_lie,
            TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_A,
            TauCeti.LieTypeIndex.centerOrder_A, hq, show Finset.Icc 2 (2 + 1) = {2, 3} by decide,
            Finset.prod_pair (by decide : 2 ≠ 3)]
          decide
        exact not_hasPrimeOrderElements_of_natCard_eq (by decide) (by decide) hord (by decide)
          (fun r hr hdvd ↦ by
            have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
            interval_cases r <;> first | exact absurd hr (by decide) | decide) hi_prime
      | .lie ⟨.twistedA 2 q, hv⟩, hq3, _, hi_prime, _, _ =>
        exfalso
        have hq : q.card = 3 := hq3
        have hord : Nat.card (TauCeti.CFSGIndex.lie ⟨.twistedA 2 q, hv⟩).Group = 2 ^ 5 * 189 := by
          rw [TauCeti.CFSGIndex.natCard_group_eq_expectedOrder]
          simp only [TauCeti.CFSGIndex.expectedOrder_lie,
            TauCeti.ValidLieTypeIndex.expectedOrder_mk,
            TauCeti.LieTypeIndex.chevalleyOrder_twistedA,
            TauCeti.LieTypeIndex.centerOrder_twistedA, hq,
            show Finset.Icc 2 (2 + 1) = {2, 3} by decide, Finset.prod_pair (by decide : 2 ≠ 3),
            show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte]
          decide
        exact not_hasPrimeOrderElements_of_natCard_eq (by decide) (by decide) hord (by decide)
          (fun r hr hdvd ↦ absurd (Nat.eq_one_of_dvd_one hdvd) hr.ne_one) hi_prime
      | .lie ⟨.tits, hv⟩, _, _, hi_prime, _, _ =>
        exfalso
        have hord : Nat.card (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group = 2 ^ 11 * 8775 := by
          rw [TauCeti.CFSGIndex.natCard_group_eq_expectedOrder]
          simp only [TauCeti.CFSGIndex.expectedOrder_lie,
            TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_tits,
            TauCeti.LieTypeIndex.centerOrder_tits]
          decide
        exact not_hasPrimeOrderElements_of_natCard_eq (by decide) (by decide) hord (by decide)
          (fun r hr hdvd ↦ absurd (Nat.eq_one_of_dvd_one hdvd) hr.ne_one) hi_prime
    · exfalso
      have hord : Nat.card (TauCeti.CFSGIndex.sporadic .M11).Group = 2 ^ 4 * 495 := by
        rw [TauCeti.CFSGIndex.natCard_group_eq_expectedOrder,
          TauCeti.CFSGIndex.expectedOrder_sporadic, TauCeti.SporadicName.expectedOrder_M11]
        decide
      exact not_hasPrimeOrderElements_of_natCard_eq (by decide) (by decide) hord (by decide)
        (fun r hr hdvd ↦ by
          have hle : r ≤ 15 := Nat.le_of_dvd (by decide) hdvd
          interval_cases r <;> first | exact absurd hr (by decide) | exact absurd hdvd (by decide) |
            decide) hi_prime

/-- A finite group whose nontrivial elements all have prime order is non-solvable if and only if
it is isomorphic to the alternating group $A_5$. -/
theorem not_isSolvable_iff_mulEquiv_alternatingGroup_fin_five
    {G : Type*} [Group G] [Finite G] (hG : HasPrimeOrderElements G) :
    ¬ Group.IsSolvable G ↔ Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  constructor
  · exact exists_mulEquiv_alternatingGroup_fin_five_of_not_isSolvable (Nat.card G) rfl hG
  · rintro ⟨e⟩ hsolv
    exact alternatingGroup.natCard_eq_sixty_and_not_isSolvable_fin_five.2
      (e.isSolvable_congr.mp hsolv)

end NonSolvableClassification

end Papers.arxiv_2503_22966
