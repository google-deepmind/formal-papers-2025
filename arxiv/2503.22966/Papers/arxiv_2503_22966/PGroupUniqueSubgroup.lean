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

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PGroup
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup

/-!
# Characterization of Finite $p$-Groups with a Unique Subgroup of Order $p$

This module formalizes under standard Lean axioms the equivalence of the three classical
conditions on a nontrivial finite $p$-group $G$:

1. Every abelian subgroup of $G$ is cyclic.
2. $G$ possesses a unique subgroup of order $p$.
3. $G$ is either cyclic or a generalized quaternion $2$-group $Q_{2^n}$ ($n \ge 3$).

## Main declarations

- `Papers.arxiv_2503_22966.pgroup_unique_subgroup_tfae`: the full `List.TFAE` equivalence for
  any nontrivial finite $p$-group.
- `Papers.arxiv_2503_22966.forall_isMulCommutative_isCyclic_iff_existsUnique_card_eq_prime`,
  `Papers.arxiv_2503_22966.existsUnique_card_eq_prime_iff_isCyclic_or_quaternion`, and
  `Papers.arxiv_2503_22966.forall_isMulCommutative_isCyclic_iff_isCyclic_or_quaternion`:
  pairwise equivalences extracted from the TFAE characterization.
- Concrete witnesses on `QuaternionGroup 2` ($Q_8$, a non-cyclic $2$-group whose abelian
  subgroups are all cyclic) and `Multiplicative (ZMod 3) × Multiplicative (ZMod 3)` (a
  non-cyclic abelian $3$-group failing all three conditions).

## Source correspondence

- `main.tex` (Section 1, Theorem A and the presentation of
  $Q_{2^n}$ for $n \ge 3$): `Papers.arxiv_2503_22966.pgroup_unique_subgroup_tfae` and its
  pairwise equivalences.
- Underlying infrastructure:
  - `PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup`
    (`IsPGroup.existsUnique_subgroup_card_eq_prime_iff`),
  - `PaperLib.GroupTheory.SpecificGroups.Quaternion`
    (`QuaternionGroup.commutative_iff`, `QuaternionGroup.isCyclic_iff`),
  - `PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup`
    (`QuaternionGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_22966

/-! ### 1. Auxiliary Commutativity and Central-Element Helpers -/

private lemma isMulCommutative_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsMulCommutative A) : IsMulCommutative B :=
  .of_comm fun x y ↦ by
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul, h.is_comm.comm a b, map_mul]

private lemma exists_mem_center_orderOf_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    ∃ z : G, z ∈ Subgroup.center G ∧ orderOf z = p := by
  have hp : p.Prime := Fact.out
  have : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  obtain ⟨c, hc1⟩ := exists_ne (1 : Subgroup.center G)
  obtain ⟨k, hk⟩ := (hG.to_subgroup (Subgroup.center G)).exists_orderOf_eq_pow c
  have hk0 : k ≠ 0 := fun h ↦ hc1 (orderOf_eq_one_iff.mp (by rw [hk, h, pow_zero]))
  refine ⟨c.1 ^ (p ^ (k - 1)), (Subgroup.center G).pow_mem c.2 _, ?_⟩
  rw [orderOf_pow, Subgroup.orderOf_coe, hk, Nat.gcd_eq_right (pow_dvd_pow p (by omega)),
    Nat.pow_div (by omega) hp.pos, show k - (k - 1) = 1 by omega, pow_one]

private lemma isMulCommutative_sup_of_le_center {G : Type*} [Group G] {H₀ H : Subgroup G}
    (hle : H₀ ≤ Subgroup.center G) (hH : IsMulCommutative H) :
    IsMulCommutative (H₀ ⊔ H : Subgroup G) := by
  refine .of_comm fun u v ↦ Subtype.ext ?_
  have hu : u.1 ∈ Subgroup.closure ((H₀ : Set G) ∪ (H : Set G)) := by
    rw [← Subgroup.sup_eq_closure]; exact u.2
  have hv : v.1 ∈ Subgroup.closure ((H₀ : Set G) ∪ (H : Set G)) := by
    rw [← Subgroup.sup_eq_closure]; exact v.2
  refine Subgroup.closure_induction₂ (p := fun x y _ _ ↦ Commute x y)
    (fun x y hx hy ↦ ?_) (fun x _ ↦ Commute.one_left x) (fun x _ ↦ Commute.one_right x)
    (fun _ _ _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ _ _ _ _ h1 h2 ↦ h1.mul_right h2)
    (fun _ _ _ _ h ↦ h.inv_left) (fun _ _ _ _ h ↦ h.inv_right) hu hv
  rcases hx with hx₀ | hxH <;> rcases hy with hy₀ | hyH
  · exact (Subgroup.mem_center_iff.mp (hle hx₀) y).symm
  · exact (Subgroup.mem_center_iff.mp (hle hx₀) y).symm
  · exact Subgroup.mem_center_iff.mp (hle hy₀) x
  · exact congrArg Subtype.val (hH.is_comm.comm ⟨x, hxH⟩ ⟨y, hyH⟩)

/-! ### 2. Main Equivalence for Nontrivial Finite $p$-Groups -/

/-- For a nontrivial finite $p$-group $G$, the following are equivalent:
1. Every abelian subgroup of $G$ is cyclic.
2. $G$ has a unique subgroup of order $p$.
3. $G$ is either cyclic or isomorphic to a generalized quaternion $2$-group $Q_{2^n}$
   (`QuaternionGroup (2 ^ (n - 2))`) of order $2^n$ for some $n \ge 3$. -/
theorem pgroup_unique_subgroup_tfae {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hG : IsPGroup p G) :
    List.TFAE
      [ ∀ H : Subgroup G, IsMulCommutative H → IsCyclic H,
        ∃! H : Subgroup G, Nat.card H = p,
        IsCyclic G ∨
          (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ] := by
  have hab : (∀ H : Subgroup G, IsMulCommutative H → IsCyclic H) →
      ∃! H : Subgroup G, Nat.card H = p := by
    intro ha
    obtain ⟨z, hz_cent, hz_ord⟩ := exists_mem_center_orderOf_eq_prime hG
    let H₀ : Subgroup G := Subgroup.zpowers z
    have hcard₀ : Nat.card H₀ = p := by rw [Nat.card_zpowers, hz_ord]
    have hle₀ : H₀ ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz_cent
    refine ⟨H₀, hcard₀, fun H hH ↦ ?_⟩
    have hHcyc : IsCyclic H := isCyclic_of_prime_card hH
    have hHcomm : IsMulCommutative H := inferInstance
    have hsup_comm : IsMulCommutative (H₀ ⊔ H : Subgroup G) :=
      isMulCommutative_sup_of_le_center hle₀ hHcomm
    have hsup_cyc : IsCyclic (H₀ ⊔ H : Subgroup G) := ha (H₀ ⊔ H) hsup_comm
    have hle1 : H₀ ≤ H₀ ⊔ H := le_sup_left
    have hle2 : H ≤ H₀ ⊔ H := le_sup_right
    have hcard1 : Nat.card (H₀.subgroupOf (H₀ ⊔ H)) = p :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle1).toEquiv).trans hcard₀
    have hcard2 : Nat.card (H.subgroupOf (H₀ ⊔ H)) = p :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle2).toEquiv).trans hH
    have hsub_eq : H.subgroupOf (H₀ ⊔ H) = H₀.subgroupOf (H₀ ⊔ H) :=
      IsCyclic.subgroup_eq_iff_card_eq.mpr (hcard2.trans hcard1.symm)
    calc
      H = (H.subgroupOf (H₀ ⊔ H)).map (H₀ ⊔ H).subtype :=
        (Subgroup.map_subgroupOf_eq_of_le hle2).symm
      _ = (H₀.subgroupOf (H₀ ⊔ H)).map (H₀ ⊔ H).subtype :=
        congrArg (Subgroup.map (H₀ ⊔ H).subtype) hsub_eq
      _ = H₀ := Subgroup.map_subgroupOf_eq_of_le hle1
  have hbc : (∃! H : Subgroup G, Nat.card H = p) ↔
      IsCyclic G ∨
        (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) := by
    rw [IsPGroup.existsUnique_subgroup_card_eq_prime_iff hG]
    refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
    · rintro ⟨k, hk, he⟩
      exact ⟨k + 2, by omega, he⟩
    · rintro ⟨n, hn, he⟩
      exact ⟨n - 2, by omega, he⟩
  have hca : IsCyclic G ∨
      (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) →
      ∀ H : Subgroup G, IsMulCommutative H → IsCyclic H := by
    rintro (hcyc | ⟨_, n, _, ⟨e⟩⟩) H hHcomm
    · exact Subgroup.isCyclic H
    · let H' : Subgroup (QuaternionGroup (2 ^ (n - 2))) := H.map e.toMonoidHom
      let eH : H ≃* H' := e.subgroupMap H
      have hH'comm : IsMulCommutative H' := isMulCommutative_of_mulEquiv eH hHcomm
      rcases QuaternionGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup (2 ^ (n - 2)) H' with
        hH'cyc | ⟨d, ⟨eQ⟩⟩
      · exact isCyclic_of_surjective eH.symm eH.symm.surjective
      · have hQcomm : IsMulCommutative (QuaternionGroup d) :=
          isMulCommutative_of_mulEquiv eQ hH'comm
        have hd : d = 1 := QuaternionGroup.commutative_iff.mp hQcomm
        subst hd
        have hQcyc : IsCyclic (QuaternionGroup 1) := QuaternionGroup.isCyclic_iff.mpr rfl
        exact isCyclic_of_surjective (eH.trans eQ).symm (eH.trans eQ).symm.surjective
  refine List.tfae_of_forall (b := IsCyclic G ∨
      (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))))) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact ⟨fun a ↦ hbc.mp (hab a), hca⟩
  · exact hbc
  · exact Iff.rfl

/-! ### 3. Standalone Pairwise Equivalences -/

/-- In a nontrivial finite $p$-group $G$, every abelian subgroup is cyclic if and only if $G$ has
a unique subgroup of order $p$. -/
theorem forall_isMulCommutative_isCyclic_iff_existsUnique_card_eq_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    (∀ H : Subgroup G, IsMulCommutative H → IsCyclic H) ↔
      (∃! H : Subgroup G, Nat.card H = p) :=
  (pgroup_unique_subgroup_tfae hG).out 1 2

/-- A nontrivial finite $p$-group $G$ has a unique subgroup of order $p$ if and only if $G$ is
either cyclic or a generalized quaternion $2$-group of order $2^n$ ($n \ge 3$). -/
theorem existsUnique_card_eq_prime_iff_isCyclic_or_quaternion {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    (∃! H : Subgroup G, Nat.card H = p) ↔
      IsCyclic G ∨
        (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) :=
  (pgroup_unique_subgroup_tfae hG).out 2 3

/-- In a nontrivial finite $p$-group $G$, every abelian subgroup is cyclic if and only if $G$ is
either cyclic or a generalized quaternion $2$-group of order $2^n$ ($n \ge 3$). -/
theorem forall_isMulCommutative_isCyclic_iff_isCyclic_or_quaternion {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    (∀ H : Subgroup G, IsMulCommutative H → IsCyclic H) ↔
      IsCyclic G ∨
        (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) :=
  (pgroup_unique_subgroup_tfae hG).out 1 3

/-! ### 4. Concrete Witnesses -/

private lemma isPGroup_and_nontrivial_quaternionGroup_two :
    IsPGroup 2 (QuaternionGroup 2) ∧ Nontrivial (QuaternionGroup 2) := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by rw [QuaternionGroup.nat_card]; decide
  exact ⟨IsPGroup.of_card hcard, Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)⟩

private lemma isPGroup_and_nontrivial_zmod_three_prod :
    IsPGroup 3 (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∧
      Nontrivial (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
  have hcard : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 3 ^ 2 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  exact ⟨IsPGroup.of_card hcard, Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)⟩

/-- The classical quaternion group `QuaternionGroup 2` ($Q_8$) is not cyclic. -/
theorem not_isCyclic_quaternionGroup_two : ¬ IsCyclic (QuaternionGroup 2) :=
  mt QuaternionGroup.isCyclic_iff.mp (by decide)

/-- Every abelian subgroup of `QuaternionGroup 2` ($Q_8$) is cyclic. -/
theorem forall_isMulCommutative_isCyclic_quaternionGroup_two :
    ∀ H : Subgroup (QuaternionGroup 2), IsMulCommutative H → IsCyclic H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hP, _⟩ := isPGroup_and_nontrivial_quaternionGroup_two
  exact (forall_isMulCommutative_isCyclic_iff_isCyclic_or_quaternion hP).mpr
    (Or.inr ⟨rfl, 3, le_rfl, ⟨MulEquiv.refl _⟩⟩)

/-- The classical quaternion group `QuaternionGroup 2` ($Q_8$) has a unique subgroup of order
$2$. -/
theorem existsUnique_card_eq_two_quaternionGroup_two :
    ∃! H : Subgroup (QuaternionGroup 2), Nat.card H = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hP, _⟩ := isPGroup_and_nontrivial_quaternionGroup_two
  exact (forall_isMulCommutative_isCyclic_iff_existsUnique_card_eq_prime hP).mp
    forall_isMulCommutative_isCyclic_quaternionGroup_two

/-- The elementary abelian $3$-group `Multiplicative (ZMod 3) × Multiplicative (ZMod 3)` is
not cyclic. -/
theorem not_isCyclic_zmod_three_prod :
    ¬ IsCyclic (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
  intro hcyc
  have hcop := (Group.isCyclic_prod_iff.mp hcyc).2.2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcop
  exact absurd hcop (by decide)

/-- The non-cyclic abelian $3$-group `Multiplicative (ZMod 3) × Multiplicative (ZMod 3)`
contains a non-cyclic abelian subgroup (namely itself). -/
theorem not_forall_isMulCommutative_isCyclic_zmod_three_prod :
    ¬ ∀ H : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)),
      IsMulCommutative H → IsCyclic H := by
  intro h
  have htop : IsCyclic (⊤ : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) :=
    h ⊤ inferInstance
  exact not_isCyclic_zmod_three_prod
    (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)

/-- The non-cyclic abelian $3$-group `Multiplicative (ZMod 3) × Multiplicative (ZMod 3)` does
not have a unique subgroup of order $3$. -/
theorem not_existsUnique_card_eq_three_zmod_three_prod :
    ¬ ∃! H : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)), Nat.card H = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hP, _⟩ := isPGroup_and_nontrivial_zmod_three_prod
  exact mt (forall_isMulCommutative_isCyclic_iff_existsUnique_card_eq_prime hP).mpr
    not_forall_isMulCommutative_isCyclic_zmod_three_prod

/-- The non-cyclic abelian $3$-group `Multiplicative (ZMod 3) × Multiplicative (ZMod 3)` is
neither cyclic nor isomorphic to a generalized quaternion $2$-group. -/
theorem not_isCyclic_or_quaternion_zmod_three_prod :
    ¬ (IsCyclic (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∨
      (3 = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧
        Nonempty ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ≃*
          QuaternionGroup (2 ^ (n - 2))))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hP, _⟩ := isPGroup_and_nontrivial_zmod_three_prod
  exact mt (forall_isMulCommutative_isCyclic_iff_isCyclic_or_quaternion hP).mpr
    not_forall_isMulCommutative_isCyclic_zmod_three_prod

end Papers.arxiv_2503_22966

end
