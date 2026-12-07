module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki, "Groups with 5 nontrivial
   conjugacy classes of non self-normalizing subgroups are solvable", arXiv:2502.14480v2,
   https://arxiv.org/abs/2502.14480v2, DOI: https://doi.org/10.1007/s00025-025-02560-w. Original
   paper copyright (c) 2025 Maria Loukaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import PaperLib.GroupTheory.FiniteSimpleGroup.ThreePrimeClassification
import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2502_14480.Basic
import Papers.arxiv_2502_14480.ConcretePSL
import Papers.arxiv_2502_14480.ConcreteSmall
import Papers.arxiv_2502_14480.SmallD4Solvable
import Papers.arxiv_2502_14480.SmallSolvable
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Classification of Groups in $\mathcal{D}_0$ through $\mathcal{D}_4$

This module completes the formalization of Proposition 1 from Maria Loukaki's paper
*"Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups are solvable"*.
It proves that the alternating group $A_5$ is, up to isomorphism, the unique finite non-solvable
group with $|\mathcal{D}(G)| = 4$, and combines all four bullets of Proposition 1, proved under
standard Lean axioms together with the registered `PaperLib` Classification of Finite Simple
Groups megatheorem (from which the Odd Order Theorem is derived in `PaperLib`).

## Main declarations

- `prop_D_eq_four_not_isSolvable_equiv_alternating_five`: any finite non-solvable group `G` with
  `Group.nonSelfNormalizingClassCount G = 4` is isomorphic to `alternatingGroup (Fin 5)`.
- `prop_D_eq_four_not_isSolvable_iff_equiv_alternating_five`: characterization of
  `Group.nonSelfNormalizingClassCount G = 4 ∧ ¬ Group.IsSolvable G` as
  `Nonempty (G ≃* alternatingGroup (Fin 5))`.
- `prop_D_0_4`: full four-bullet statement of Proposition 1 (`main.tex`, lines 122–130).

## Source correspondence

- `main.tex` (lines 122–130):
  Proposition 1 (collecting Propositions 3.1, 3.3 and Theorems 8.2, 8.3 of Bianchi et al.).

## Formalization Notes

See `README.md#formalization-notes` for the `[Nontrivial G]` guard in bullet 1 of
Proposition 1 (`prop_D_0_4`).
-/

public section

namespace Papers.arxiv_2502_14480

/-! ### 1. Arithmetic, Solvability, and Simplicity Helpers -/

private lemma padicValNat_eq_factorization {n p : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

private lemma one_le_padicValNat_of_mem_primeFactors {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) : 1 ≤ padicValNat p n := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [padicValNat_eq_factorization hp_prime]
  exact hp_prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)

private lemma isSolvable_of_primeFactors_card_le_two {H : Type*} [Group H] [Finite H]
    (h : (Nat.card H).primeFactors.card ≤ 2) : Group.IsSolvable H := by
  have hp := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := H)).ne'
  interval_cases hc : (Nat.card H).primeFactors.card
  · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp
      (by simpa [Finset.card_eq_zero.mp hc] using hp.le)
    infer_instance
  · obtain ⟨p, e⟩ := Finset.card_eq_one.mp hc
    rw [e, Finset.prod_singleton] at hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (e ▸ Finset.mem_singleton_self p)
    exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp' hp' (b := 0)
      (by simpa using hp)
  · obtain ⟨p, q, hpq, e⟩ := Finset.card_eq_two.mp hc
    rw [e, Finset.prod_pair hpq] at hp
    exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow
      (Nat.prime_of_mem_primeFactors (e ▸ Finset.mem_insert_self p {q}))
      (Nat.prime_of_mem_primeFactors (by rw [e]; simp)) hp

private lemma isSolvable_of_forall_padicValNat_le_one {N : Type*} [Group N] [Finite N]
    (hsq : ∀ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) ≤ 1) :
    Group.IsSolvable N := by
  have hne : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have hsf : Squarefree (Nat.card N) := by
    rw [Nat.squarefree_iff_factorization_le_one hne]
    intro p
    by_cases hp : p ∈ (Nat.card N).primeFactors
    · rw [← padicValNat_eq_factorization (Nat.prime_of_mem_primeFactors hp)]
      exact hsq p hp
    · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization (Nat.card N) ▸ hp)]
      exact Nat.zero_le 1
  have : IsZGroup N := IsZGroup.of_squarefree hsf
  infer_instance

private lemma isSimpleGroup_of_D_eq_four_not_isSolvable {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 4) (hns : ¬ Group.IsSolvable G) :
    IsSimpleGroup G := by
  have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ hns inferInstance
  refine (isSimpleGroup_iff G).mpr ⟨hnt, fun N hN ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hbot, htop⟩ := hnot
  have hadd := lemma_D_quotient_add hbot htop
  have hQ_solv : Group.IsSolvable (G ⧸ N) := prop_D_le_three_isSolvable (by omega)
  have hIn_le : Group.nonSelfNormalizingClassCountIn N ≤ 3 := by omega
  have hN_solv : Group.IsSolvable N := by
    by_cases hpf : (Nat.card N).primeFactors.card ≤ 2
    · exact isSolvable_of_primeFactors_card_le_two hpf
    · have h3 : 3 ≤ (Nat.card N).primeFactors.card := by omega
      have hsum : ∑ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) ≤ 3 :=
        (Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal
          htop (by omega)).trans hIn_le
      refine isSolvable_of_forall_padicValNat_le_one fun p hp ↦ ?_
      have hone : ∀ q ∈ (Nat.card N).primeFactors, 1 ≤ padicValNat q (Nat.card N) :=
        fun q hq ↦ one_le_padicValNat_of_mem_primeFactors Nat.card_pos.ne' hq
      have hsplit := Finset.add_sum_erase (Nat.card N).primeFactors
        (fun q ↦ padicValNat q (Nat.card N)) hp
      have herase : ((Nat.card N).primeFactors.erase p).card ≤
          ∑ q ∈ (Nat.card N).primeFactors.erase p, padicValNat q (Nat.card N) := by
        simpa using Finset.sum_le_sum fun q hq ↦ hone q (Finset.mem_of_mem_erase hq)
      have hcard_er := Finset.card_erase_of_mem hp
      omega
  exact hns (Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
    (by rw [QuotientGroup.ker_mk' N, Subgroup.range_subtype]))

private lemma primeFactors_card_eq_three_of_D_eq_four_isNonabelianSimple
    {G : Type*} [Group G] [Finite G] [Group.IsNonabelianSimple G]
    (hD : Group.nonSelfNormalizingClassCount G = 4) :
    (Nat.card G).primeFactors.card = 3 := by
  have h3pf : 3 ≤ (Nat.card G).primeFactors.card := by_contra fun hlt ↦
    Group.IsNonabelianSimple.not_isSolvable
      (isSolvable_of_primeFactors_card_le_two (H := G) (by omega))
  have h2d : 2 ∣ Nat.card G := Group.IsNonabelianSimple.two_dvd_natCard G
  have h2mem : 2 ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, Nat.card_pos.ne'⟩
  have h2ge : 2 ≤ padicValNat 2 (Nat.card G) := by
    by_contra hlt
    have h1 := one_le_padicValNat_of_mem_primeFactors Nat.card_pos.ne' h2mem
    have hval1 : (Nat.card G).factorization 2 = 1 := by
      rw [← padicValNat_eq_factorization Nat.prime_two]
      omega
    obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
    have hP2 : Nat.card P = 2 := by rw [P.card_eq_multiplicity, hval1, pow_one]
    have hPcyc : IsCyclic P := isCyclic_of_prime_card hP2
    obtain ⟨K, _, hKpi, hKc⟩ := (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow
      Nat.prime_two).mp (Group.isPNilpotent_two_of_isCyclic_sylow ⟨P, hPcyc⟩)
    rcases ((isSimpleGroup_iff G).mp inferInstance).2 K with rfl | rfl
    · have hm := (hKc P).card_mul_card
      rw [Subgroup.card_bot, one_mul, hP2] at hm
      exact Group.IsNonabelianSimple.not_isMulCommutative
        (isCyclic_of_prime_card hm.symm).isMulCommutative
    · exact (isPiGroup_iff_prime_dvd_card.mp hKpi) 2 Nat.prime_two (by simpa using h2d) rfl
  let f : ℕ → ℕ := fun a ↦ if a ≤ 2 then a else a - 1
  have hsylow := isNonabelianSimple_sum_sylow_bounds_le_nonSelfNormalizingClassCount (G := G)
  change ∑ p ∈ (Nat.card G).primeFactors, f (padicValNat p (Nat.card G)) ≤ _ at hsylow
  rw [hD] at hsylow
  have hf2 : 2 ≤ f (padicValNat 2 (Nat.card G)) := by
    dsimp [f]
    split_ifs <;> omega
  have hfone : ∀ p ∈ (Nat.card G).primeFactors, 1 ≤ f (padicValNat p (Nat.card G)) := by
    intro p hp
    have h1 := one_le_padicValNat_of_mem_primeFactors Nat.card_pos.ne' hp
    dsimp [f]
    split_ifs <;> omega
  have hsplit := Finset.add_sum_erase (Nat.card G).primeFactors
    (fun p ↦ f (padicValNat p (Nat.card G))) h2mem
  have herase : ((Nat.card G).primeFactors.erase 2).card ≤
      ∑ p ∈ (Nat.card G).primeFactors.erase 2, f (padicValNat p (Nat.card G)) := by
    simpa using Finset.sum_le_sum fun p hp ↦ hfone p (Finset.mem_of_mem_erase hp)
  have hcard_er := Finset.card_erase_of_mem h2mem
  omega

/-! ### 2. Classification of Non-Solvable Groups in $\mathcal{D}_4$ and Proposition 1 -/

/-- The alternating group `alternatingGroup (Fin 5)` is, up to isomorphism, the unique finite
non-solvable group with `Group.nonSelfNormalizingClassCount G = 4`. -/
theorem prop_D_eq_four_not_isSolvable_equiv_alternating_five
    {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 4)
    (hns : ¬ Group.IsSolvable G) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hsimp : IsSimpleGroup G := isSimpleGroup_of_D_eq_four_not_isSolvable hD hns
  have hnc : ¬ IsMulCommutative G := fun _ ↦ hns inferInstance
  have : Group.IsNonabelianSimple G := Group.isNonabelianSimple_iff.mpr ⟨hsimp, hnc⟩
  have hpf3 : (Nat.card G).primeFactors.card = 3 :=
    primeFactors_card_eq_three_of_D_eq_four_isNonabelianSimple hD
  rcases Group.IsNonabelianSimple.eq_three_prime_of_primeFactors_card_eq_three hpf3 with
    h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact h
  · have hc := (Group.nonSelfNormalizingClassCount_congr e).symm.trans hD
    have h6 := alternatingGroup_fin_six_six_le_nonSelfNormalizingClassCount
    omega
  · have hc := (Group.nonSelfNormalizingClassCount_congr e).symm.trans hD
    have h6 := six_le_nonSelfNormalizingClassCount_psl2_zmod_seven
    omega
  · have hc := (Group.nonSelfNormalizingClassCount_congr e).symm.trans hD
    have h6 := six_le_nonSelfNormalizingClassCount_psl2_gf8
    omega
  · have : Fact (Nat.Prime 17) := ⟨by decide⟩
    have hc : Nat.card G = 2448 := (Nat.card_congr e.toEquiv).trans
      (by rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod 17]; decide)
    have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
      (G := G) (by simp [hc])
    omega
  · have hc : Nat.card G = 5616 := (Nat.card_congr e.toEquiv).trans
      Matrix.ProjectiveSpecialLinearGroup.natCard_fin_three_zmod_three
    have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
      (G := G) (by simp [hc])
    omega
  · have hc : Nat.card G = 6048 := (Nat.card_congr e.toEquiv).trans
      Group.IsNonabelianSimple.natCard_twistedA_two_three
    have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
      (G := G) (by simp [hc])
    omega
  · have hc : Nat.card G = 25920 := (Nat.card_congr e.toEquiv).trans
      Group.IsNonabelianSimple.natCard_twistedA_three_two
    have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
      (G := G) (by simp [hc])
    omega

/-- A finite group `G` is non-solvable with `Group.nonSelfNormalizingClassCount G = 4` if and only
if `G` is isomorphic to `alternatingGroup (Fin 5)`. -/
theorem prop_D_eq_four_not_isSolvable_iff_equiv_alternating_five
    {G : Type*} [Group G] [Finite G] :
    (Group.nonSelfNormalizingClassCount G = 4 ∧ ¬ Group.IsSolvable G) ↔
      Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  constructor
  · rintro ⟨hD, hns⟩
    exact prop_D_eq_four_not_isSolvable_equiv_alternating_five hD hns
  · rintro ⟨e⟩
    refine ⟨?_, ?_⟩
    · rw [Group.nonSelfNormalizingClassCount_congr e]
      exact alternatingGroup_fin_five_nonSelfNormalizingClassCount
    · intro hsolv
      have : Group.IsNonabelianSimple G := Group.IsNonabelianSimple.of_mulEquiv e.symm
      exact Group.IsNonabelianSimple.not_isSolvable (T := G) hsolv

/-- Full summary of Proposition 1 for a finite group `G`:
characterization of $\mathcal{D}_0$ (on nontrivial groups), solvability and derived length $\le 2$
for $\mathcal{D}_{\le 3}$, uniqueness of $A_5$ among non-solvable groups in $\mathcal{D}_4$, and
the $\mathrm{SL}_2(\mathbb{F}_3)$ dichotomy for solvable groups in $\mathcal{D}_4$. -/
theorem prop_D_0_4 {G : Type*} [Group G] [Finite G] :
    (Nontrivial G → (Group.nonSelfNormalizingClassCount G = 0 ↔
      IsCyclic G ∧ (Nat.card G).Prime)) ∧
    (Group.nonSelfNormalizingClassCount G ≤ 3 →
      Group.IsSolvable G ∧ Group.derivedLength G ≤ 2) ∧
    ((Group.nonSelfNormalizingClassCount G = 4 ∧ ¬ Group.IsSolvable G) ↔
      Nonempty (G ≃* alternatingGroup (Fin 5))) ∧
    (Group.nonSelfNormalizingClassCount G = 4 → Group.IsSolvable G →
      Group.derivedLength G ≤ 2 ∨
        Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :=
  ⟨fun hnt ↦ @prop_D0_iff_isCyclic_and_prime G _ _ hnt,
    prop_D_le_three_isSolvable_and_derivedLength_le_two,
    prop_D_eq_four_not_isSolvable_iff_equiv_alternating_five,
    fun hD _ ↦ prop_D_eq_four_isSolvable_derivedLength_or_sl2 hD⟩

end Papers.arxiv_2502_14480
