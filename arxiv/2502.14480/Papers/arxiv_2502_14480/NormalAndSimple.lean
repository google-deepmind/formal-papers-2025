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

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import PaperLib.GroupTheory.FiniteSimpleGroup.ThreePrimeClassification
import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import PaperLib.GroupTheory.Solvable.DerivedLength
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2502_14480.Basic
import Papers.arxiv_2502_14480.ConcretePSL
import Papers.arxiv_2502_14480.ConcreteSmall
import Papers.arxiv_2502_14480.SubgroupOrbitBounds
import TauCeti.GroupTheory.Solvable
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Proper Normal Subgroups in $\mathcal{D}_5$ and Nonexistence of Simple Groups in $\mathcal{D}_5$

This module formalizes the two core group-theoretic steps of Maria Loukaki's paper *"Groups with 5
nontrivial conjugacy classes of non self-normalizing subgroups are solvable"*, proved under
standard Lean axioms (with `lemma_N_nonsolv` and `lemma_Simple` using the registered `PaperLib`
Classification of Finite Simple Groups megatheorem, from which the Feit--Thompson Odd Order
Theorem is derived in `PaperLib`):

1. Every proper normal subgroup of a finite group `G` with $|\mathcal{D}(G)| = 5$ is solvable.
2. Every finite nonabelian simple group `G` not isomorphic to $A_5$ satisfies
   $6 \le |\mathcal{D}(G)|$.

## Main declarations

- `mulAut_alternatingGroup_fin_five_toPerm_injective`: injective embedding of $\mathrm{Aut}(A_5)$
  into $\mathrm{Sym}(5)$ via conjugation on the five Klein four subgroups of $A_5$.
- `lemma_N_nonsolv`: solvability of every proper normal subgroup $N \trianglelefteq G$ when
  $|\mathcal{D}(G)| = 5$.
- `lemma_Simple`: lower bound $6 \le |\mathcal{D}(G)|$ for every finite nonabelian simple group
  $G \not\cong A_5$.

## Source correspondence

- `main.tex`:
  - Lemma 3 (lines 158–178): `lemma_N_nonsolv`.
  - Proposition 2 (lines 182–229): `lemma_Simple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped MatrixGroups Pointwise

/-! ### 1. Shared Arithmetic and Sylow Helpers -/

private lemma padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

private lemma sylow_card_of_eq_mul_prime {G : Type*} [Group G] [Finite G]
    {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hG : Nat.card G = p ^ a * m) :
    let _ : Fact p.Prime := ⟨hp⟩
    ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p ^ a := fun P ↦ by
  have _ : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero p)
  rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hm0,
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

private lemma isSimpleGroup_not_exists_normal_proper {G : Type*} [Group G] [Nontrivial G]
    (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ → False) : IsSimpleGroup G where
  eq_bot_or_eq_top_of_normal N hN := by
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · by_cases htop : N = ⊤
      · exact Or.inr htop
      · exact False.elim (h N hN hbot htop)

/-! ### 2. Embedding $\mathrm{Aut}(A_5)$ into $\mathrm{Sym}(5)$ -/

section AutA5

private abbrev A5 := alternatingGroup (Fin 5)

private def mkA5 (p : Equiv.Perm (Fin 5)) (hp : p.sign = 1 := by decide) : A5 :=
  ⟨p, Equiv.Perm.mem_alternatingGroup.mpr hp⟩

private lemma natCard_A5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private lemma a5_involution_cycleType {σ : A5} (hsq : σ ^ 2 = 1) (hne : σ ≠ 1) :
    σ.1.cycleType = {2, 2} := by
  have hord : orderOf σ = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hsq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h2
  have hσ : orderOf σ.1 = 2 := by simpa [Subgroup.orderOf_coe] using hord
  have hrep := Multiset.eq_replicate.mpr ⟨rfl, fun n hn ↦ le_antisymm
    (Nat.le_of_dvd (by decide) ((Equiv.Perm.dvd_of_mem_cycleType hn).trans hσ.dvd))
    (Equiv.Perm.two_le_of_mem_cycleType hn)⟩
  have hsum := (Equiv.Perm.sum_cycleType σ.1) ▸ σ.1.support.card_le_univ
  have hsign := Equiv.Perm.mem_alternatingGroup.mp σ.2
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hsum
  rw [Equiv.Perm.sign_of_cycleType, hrep, Multiset.sum_replicate, Multiset.card_replicate,
    smul_eq_mul] at hsign
  have hle : σ.1.cycleType.card ≤ 2 := by omega
  interval_cases hc : σ.1.cycleType.card
  exacts [by rw [Equiv.Perm.card_cycleType_eq_zero.mp hc, orderOf_one] at hσ; omega,
    absurd hsign (by decide), by simpa [hc] using hrep]

private lemma a5_involution_support_eq_erase {σ : A5} {i : Fin 5} (hsq : σ ^ 2 = 1)
    (hne : σ ≠ 1) (hfix : σ.1 i = i) : σ.1.support = Finset.univ.erase i := by
  have hct := a5_involution_cycleType hsq hne
  have hcard : σ.1.support.card = 4 := by
    rw [← Equiv.Perm.sum_cycleType, hct]
    decide
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun hxi ↦ (Equiv.Perm.mem_support.mp hx) (hxi ▸ hfix), Finset.mem_univ x⟩) ?_
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma a5_involution_fix_iff {σ : A5} {i : Fin 5} (hsq : σ ^ 2 = 1) (hne : σ ≠ 1)
    (hfix : σ.1 i = i) (x : Fin 5) : σ.1 x = x ↔ x = i := by
  have hsup := a5_involution_support_eq_erase hsq hne hfix
  rw [← Equiv.Perm.notMem_support, hsup, Finset.mem_erase, not_and_or, not_ne_iff]
  simp

private def a5_v4_zero_finset : Finset A5 :=
  {1, mkA5 (c[1, 2] * c[3, 4]), mkA5 (c[1, 3] * c[2, 4]), mkA5 (c[1, 4] * c[2, 3])}

private def a5_v4_zero : Subgroup A5 where
  carrier := (a5_v4_zero_finset : Set A5)
  one_mem' := by decide
  mul_mem' ha hb :=
    (by decide : ∀ x y : a5_v4_zero_finset, x.1 * y.1 ∈ a5_v4_zero_finset) ⟨_, ha⟩ ⟨_, hb⟩
  inv_mem' hx :=
    (by decide : ∀ x : a5_v4_zero_finset, x.1⁻¹ ∈ a5_v4_zero_finset) ⟨_, hx⟩

private lemma natCard_a5_v4_zero : Nat.card a5_v4_zero = 4 := by
  change Nat.card a5_v4_zero_finset = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

private lemma mem_a5_v4_zero_iff (σ : A5) : σ ∈ a5_v4_zero ↔ σ ^ 2 = 1 ∧ σ.1 0 = 0 := by
  constructor
  · intro hσ
    change σ ∈ a5_v4_zero_finset at hσ
    exact (by decide : ∀ x : a5_v4_zero_finset, x.1 ^ 2 = 1 ∧ x.1.1 0 = 0) ⟨σ, hσ⟩
  · rintro ⟨hsq, h0⟩
    by_cases h1 : σ = 1
    · subst h1; exact a5_v4_zero.one_mem
    · have hfix := a5_involution_fix_iff hsq h1 h0
      have hsq1 : ∀ x : Fin 5, σ.1 (σ.1 x) = x := fun x ↦ by
        have h := congrArg (fun u : A5 ↦ u.1 x) hsq
        simpa [pow_two] using h
      have h1_ne0 : σ.1 1 ≠ 0 := fun h ↦ absurd (σ.1.injective (h.trans h0.symm)) (by decide)
      have h1_ne1 : σ.1 1 ≠ 1 := fun h ↦ absurd ((hfix 1).mp h) (by decide)
      have h3_ne0 : σ.1 3 ≠ 0 := fun h ↦ absurd (σ.1.injective (h.trans h0.symm)) (by decide)
      have h3_ne3 : σ.1 3 ≠ 3 := fun h ↦ absurd ((hfix 3).mp h) (by decide)
      have h2_ne0 : σ.1 2 ≠ 0 := fun h ↦ absurd (σ.1.injective (h.trans h0.symm)) (by decide)
      have h2_ne2 : σ.1 2 ≠ 2 := fun h ↦ absurd ((hfix 2).mp h) (by decide)
      have hcases : σ.1 1 = 2 ∨ σ.1 1 = 3 ∨ σ.1 1 = 4 := by omega
      change σ ∈ a5_v4_zero_finset
      rcases hcases with h12 | h13 | h14
      · have h21 : σ.1 2 = 1 := h12 ▸ hsq1 1
        have h3_ne1 : σ.1 3 ≠ 1 := fun h ↦ absurd (σ.1.injective (h.trans h21.symm)) (by decide)
        have h3_ne2 : σ.1 3 ≠ 2 := fun h ↦ absurd (σ.1.injective (h.trans h12.symm)) (by decide)
        have h34 : σ.1 3 = 4 := by omega
        have h43 : σ.1 4 = 3 := h34 ▸ hsq1 3
        have heq : σ = mkA5 (c[1, 2] * c[3, 4]) := Subtype.ext <| Equiv.Perm.ext fun x ↦ by
          fin_cases x <;> first | exact h0 | exact h12 | exact h21 | exact h34 | exact h43
        rw [heq]; decide
      · have h31 : σ.1 3 = 1 := h13 ▸ hsq1 1
        have h2_ne1 : σ.1 2 ≠ 1 := fun h ↦ absurd (σ.1.injective (h.trans h31.symm)) (by decide)
        have h2_ne3 : σ.1 2 ≠ 3 := fun h ↦ absurd (σ.1.injective (h.trans h13.symm)) (by decide)
        have h24 : σ.1 2 = 4 := by omega
        have h42 : σ.1 4 = 2 := h24 ▸ hsq1 2
        have heq : σ = mkA5 (c[1, 3] * c[2, 4]) := Subtype.ext <| Equiv.Perm.ext fun x ↦ by
          fin_cases x <;> first | exact h0 | exact h13 | exact h24 | exact h31 | exact h42
        rw [heq]; decide
      · have h41 : σ.1 4 = 1 := h14 ▸ hsq1 1
        have h2_ne1 : σ.1 2 ≠ 1 := fun h ↦ absurd (σ.1.injective (h.trans h41.symm)) (by decide)
        have h2_ne4 : σ.1 2 ≠ 4 := fun h ↦ absurd (σ.1.injective (h.trans h14.symm)) (by decide)
        have h23 : σ.1 2 = 3 := by omega
        have h32 : σ.1 3 = 2 := h23 ▸ hsq1 2
        have heq : σ = mkA5 (c[1, 4] * c[2, 3]) := Subtype.ext <| Equiv.Perm.ext fun x ↦ by
          fin_cases x <;> first | exact h0 | exact h14 | exact h23 | exact h32 | exact h41
        rw [heq]; decide

private def cycle5 : A5 := mkA5 c[0, 1, 2, 3, 4]

private lemma cycle5_pow_zero (k : Fin 5) : (cycle5 ^ k.val).1 0 = k := by
  fin_cases k <;> decide

private def a5_v4 (k : Fin 5) : Subgroup A5 :=
  MulAut.conj (cycle5 ^ k.val) • a5_v4_zero

private lemma mem_a5_v4_iff (k : Fin 5) (σ : A5) :
    σ ∈ a5_v4 k ↔ σ ^ 2 = 1 ∧ σ.1 k = k := by
  rw [a5_v4, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
    MulAut.conj_apply, inv_inv, mem_a5_v4_zero_iff]
  have hc : (cycle5 ^ k.val).1 0 = k := cycle5_pow_zero k
  have h1 : (cycle5 ^ k.val)⁻¹ * σ * cycle5 ^ k.val = MulAut.conj (cycle5 ^ k.val)⁻¹ σ := by
    rw [MulAut.conj_apply, inv_inv]
  have hsq : ((cycle5 ^ k.val)⁻¹ * σ * cycle5 ^ k.val) ^ 2 = 1 ↔ σ ^ 2 = 1 := by
    rw [h1, ← map_pow, (MulAut.conj (cycle5 ^ k.val)⁻¹).map_eq_one_iff]
  have hpt : ((cycle5 ^ k.val)⁻¹ * σ * cycle5 ^ k.val).1 0 = 0 ↔ σ.1 k = k := by
    change (cycle5 ^ k.val).1⁻¹ (σ.1 ((cycle5 ^ k.val).1 0)) = 0 ↔ σ.1 k = k
    rw [hc, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hc]
  exact and_congr hsq hpt

private lemma natCard_a5_v4 (k : Fin 5) : Nat.card (a5_v4 k) = 4 := by
  rw [a5_v4]
  change Nat.card (a5_v4_zero.map (MulAut.conj (cycle5 ^ k.val)).toMonoidHom) = 4
  rw [Subgroup.card_map_of_injective (MulAut.conj _).injective, natCard_a5_v4_zero]

private lemma conj_smul_a5_v4 (c : A5) (k : Fin 5) :
    MulAut.conj c • a5_v4 k = a5_v4 (c.1 k) := by
  ext σ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
    MulAut.conj_apply, inv_inv, mem_a5_v4_iff, mem_a5_v4_iff]
  have h1 : c⁻¹ * σ * c = MulAut.conj c⁻¹ σ := by rw [MulAut.conj_apply, inv_inv]
  have hsq : (c⁻¹ * σ * c) ^ 2 = 1 ↔ σ ^ 2 = 1 := by
    rw [h1, ← map_pow, (MulAut.conj c⁻¹).map_eq_one_iff]
  have hpt : (c⁻¹ * σ * c).1 k = k ↔ σ.1 (c.1 k) = c.1 k := by
    change c.1⁻¹ (σ.1 (c.1 k)) = k ↔ σ.1 (c.1 k) = c.1 k
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  exact and_congr hsq hpt

private lemma a5_v4_injective : Function.Injective a5_v4 := by
  intro i j hij
  by_contra hne
  let τ : A5 := MulAut.conj (cycle5 ^ i.val) (mkA5 (c[1, 2] * c[3, 4]))
  have hτ_mem0 : mkA5 (c[1, 2] * c[3, 4]) ∈ a5_v4_zero := by
    rw [mem_a5_v4_zero_iff]; decide
  have hτ_memi : τ ∈ a5_v4 i := Subgroup.mem_map.mpr ⟨_, hτ_mem0, rfl⟩
  have hτ_ne1 : τ ≠ 1 := fun h1 ↦
    (by decide : mkA5 (c[1, 2] * c[3, 4]) ≠ 1)
      ((MulAut.conj (cycle5 ^ i.val)).map_eq_one_iff.mp h1)
  have hτ_memj : τ ∈ a5_v4 j := hij ▸ hτ_memi
  rw [mem_a5_v4_iff] at hτ_memi hτ_memj
  exact hne ((a5_involution_fix_iff hτ_memi.1 hτ_ne1 hτ_memi.2 j).mp hτ_memj.2).symm

private lemma a5_existsUnique_v4_of_card_four {H : Subgroup A5} (hH : Nat.card H = 4) :
    ∃! k : Fin 5, H = a5_v4 k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card A5).factorization 2 = 2 := by
    rw [natCard_A5, show (60 : ℕ) = 2 ^ 2 * 15 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  have hH_sy : Nat.card H = 2 ^ (Nat.card A5).factorization 2 := by
    rw [hH, hfac]; norm_num
  have h0_sy : Nat.card (a5_v4 0) = 2 ^ (Nat.card A5).factorization 2 := by
    rw [natCard_a5_v4, hfac]; norm_num
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq A5 (Sylow.ofCard (a5_v4 0) h0_sy)
    (Sylow.ofCard H hH_sy)
  have hHc : MulAut.conj c • a5_v4 0 = H := by
    apply SetLike.coe_injective
    have hsub : (↑(c • Sylow.ofCard (a5_v4 0) h0_sy) : Set A5) = (H : Set A5) :=
      congrArg (fun P : Sylow 2 A5 ↦ (P : Set A5)) hc
    rwa [Sylow.coe_smul] at hsub
  refine ⟨c.1 0, ?_, fun k hk ↦ a5_v4_injective ?_⟩
  · dsimp only; rw [← conj_smul_a5_v4, hHc]
  · dsimp only at hk; rw [← hk, ← hHc, conj_smul_a5_v4]

private noncomputable def mulAutA5ToPermFun (φ : MulAut A5) (k : Fin 5) : Fin 5 :=
  Classical.choose (a5_existsUnique_v4_of_card_four (H := (a5_v4 k).map φ.toMonoidHom)
    (by rw [Subgroup.card_map_of_injective φ.injective, natCard_a5_v4]))

private lemma a5_v4_mulAutA5ToPermFun (φ : MulAut A5) (k : Fin 5) :
    a5_v4 (mulAutA5ToPermFun φ k) = (a5_v4 k).map φ.toMonoidHom :=
  (Classical.choose_spec (a5_existsUnique_v4_of_card_four (H := (a5_v4 k).map φ.toMonoidHom)
    (by rw [Subgroup.card_map_of_injective φ.injective, natCard_a5_v4]))).1.symm

private lemma mulAutA5ToPermFun_one (k : Fin 5) : mulAutA5ToPermFun 1 k = k :=
  a5_v4_injective (by
    rw [a5_v4_mulAutA5ToPermFun]
    exact Subgroup.map_id (a5_v4 k))

private lemma mulAutA5ToPermFun_mul (φ ψ : MulAut A5) (k : Fin 5) :
    mulAutA5ToPermFun (φ * ψ) k = mulAutA5ToPermFun φ (mulAutA5ToPermFun ψ k) := by
  apply a5_v4_injective
  rw [a5_v4_mulAutA5ToPermFun, a5_v4_mulAutA5ToPermFun]
  change (a5_v4 k).map (φ.toMonoidHom.comp ψ.toMonoidHom) =
    (a5_v4 (mulAutA5ToPermFun ψ k)).map φ.toMonoidHom
  rw [← Subgroup.map_map, a5_v4_mulAutA5ToPermFun]

private noncomputable def mulAutA5ToPermHom : MulAut A5 →* Equiv.Perm (Fin 5) where
  toFun φ :=
    { toFun := mulAutA5ToPermFun φ
      invFun := mulAutA5ToPermFun φ⁻¹
      left_inv := fun k ↦ by
        rw [← mulAutA5ToPermFun_mul, inv_mul_cancel, mulAutA5ToPermFun_one]
      right_inv := fun k ↦ by
        rw [← mulAutA5ToPermFun_mul, mul_inv_cancel, mulAutA5ToPermFun_one] }
  map_one' := Equiv.Perm.ext mulAutA5ToPermFun_one
  map_mul' φ ψ := Equiv.Perm.ext (mulAutA5ToPermFun_mul φ ψ)

private def a5_stab (j : Fin 5) : Subgroup A5 where
  carrier := {x : A5 | x.1 j = j}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.1 j = j at ha
    change b.1 j = j at hb
    change (a * b).1 j = j
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' {x} hx := by
    change x.1 j = j at hx
    change (x⁻¹).1 j = j
    rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact hx.symm

private lemma normalizer_a5_v4_eq_stab (j : Fin 5) :
    Subgroup.normalizer (a5_v4 j : Set A5) = a5_stab j := by
  ext x
  rw [Subgroup.mem_normalizer_iff]
  change (∀ g : A5, g ∈ a5_v4 j ↔ x * g * x⁻¹ ∈ a5_v4 j) ↔ x.1 j = j
  constructor
  · intro h
    have hsmul : MulAut.conj x • a5_v4 j = a5_v4 j := by
      ext y
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
        MulAut.conj_apply, inv_inv]
      have hx := h (x⁻¹ * y * x)
      simpa [mul_assoc] using hx
    rw [conj_smul_a5_v4] at hsmul
    exact a5_v4_injective hsmul
  · intro hxj g
    have hsmul : MulAut.conj x • a5_v4 j = a5_v4 j := by rw [conj_smul_a5_v4, hxj]
    have hy : x * g * x⁻¹ ∈ MulAut.conj x • a5_v4 j ↔ g ∈ a5_v4 j := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
        MulAut.conj_apply, inv_inv]
      simp [mul_assoc]
    rw [hsmul] at hy
    exact hy.symm

private lemma a5_orderOf_three_isThreeCycle {y : A5} (hy : orderOf y = 3) :
    y.1.IsThreeCycle := by
  have hy1 : orderOf y.1 = 3 := by simpa [Subgroup.orderOf_coe] using hy
  have hrep := Multiset.eq_replicate.mpr ⟨rfl, fun n hn ↦ by
    have hd := (Equiv.Perm.dvd_of_mem_cycleType hn).trans hy1.dvd
    have hge := Equiv.Perm.two_le_of_mem_cycleType hn
    exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left (by omega)⟩
  have hsum := (Equiv.Perm.sum_cycleType y.1) ▸ y.1.support.card_le_univ
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hsum
  have hle : y.1.cycleType.card ≤ 1 := by omega
  interval_cases hc : y.1.cycleType.card
  · rw [Equiv.Perm.card_cycleType_eq_zero.mp hc, orderOf_one] at hy1
    omega
  · simpa [Equiv.Perm.IsThreeCycle, hc] using hrep

private lemma a5_v4_unique_of_apply_eq {i j : Fin 5} (hij : j ≠ i) {σ τ : A5}
    (hσ : σ ∈ a5_v4 i) (hσ1 : σ ≠ 1) (hτ : τ ∈ a5_v4 i) (hτ1 : τ ≠ 1)
    (heq : σ.1 j = τ.1 j) : σ = τ := by
  rw [mem_a5_v4_iff] at hσ hτ
  have hσ_fix := a5_involution_fix_iff hσ.1 hσ1 hσ.2
  have hτ_fix := a5_involution_fix_iff hτ.1 hτ1 hτ.2
  have hσ_sq : ∀ x, σ.1 (σ.1 x) = x := fun x ↦ by
    simpa [pow_two] using congrArg (fun u : A5 ↦ u.1 x) hσ.1
  have hτ_sq : ∀ x, τ.1 (τ.1 x) = x := fun x ↦ by
    simpa [pow_two] using congrArg (fun u : A5 ↦ u.1 x) hτ.1
  let k := τ.1 j
  have hkj : k ≠ j := fun h ↦ hij ((hτ_fix j).mp h)
  have hki : k ≠ i := fun h ↦ hij (τ.1.injective (h.trans hτ.2.symm))
  have hσk : σ.1 k = j := by dsimp only [k]; rw [← heq, hσ_sq j]
  have hτk : τ.1 k = j := hτ_sq j
  let s : Finset (Fin 5) := ((Finset.univ.erase i).erase j).erase k
  have hs_card : s.card = 2 := by
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
    have hk_in : k ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    rw [Finset.card_erase_of_mem hk_in, Finset.card_erase_of_mem hj_in,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hs_card
  have mem_s {u : Fin 5} : u ∈ s ↔ u ≠ i ∧ u ≠ j ∧ u ≠ k := by
    simp [s, Finset.mem_erase, and_comm, and_assoc]
  have ha_ne : a ≠ i ∧ a ≠ j ∧ a ≠ k := mem_s.mp (hs_eq ▸ Finset.mem_insert_self a {b})
  have hb_ne : b ≠ i ∧ b ≠ j ∧ b ≠ k := mem_s.mp (hs_eq ▸ by simp)
  have hs_mem (u : Fin 5) (hu : u ≠ i ∧ u ≠ j ∧ u ≠ k) : u = a ∨ u = b := by
    have := hs_eq ▸ mem_s.mpr hu
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hσa : σ.1 a = b := by
    have h_ne : σ.1 a ≠ i ∧ σ.1 a ≠ j ∧ σ.1 a ≠ k :=
      ⟨fun h ↦ ha_ne.1 (σ.1.injective (h.trans hσ.2.symm)),
       fun h ↦ ha_ne.2.2 (σ.1.injective (h.trans hσk.symm)),
       fun h ↦ ha_ne.2.1 (σ.1.injective (h.trans heq.symm))⟩
    exact (hs_mem _ h_ne).resolve_left fun h ↦ ha_ne.1 ((hσ_fix a).mp h)
  have hτa : τ.1 a = b := by
    have h_ne : τ.1 a ≠ i ∧ τ.1 a ≠ j ∧ τ.1 a ≠ k :=
      ⟨fun h ↦ ha_ne.1 (τ.1.injective (h.trans hτ.2.symm)),
       fun h ↦ ha_ne.2.2 (τ.1.injective (h.trans hτk.symm)),
       fun h ↦ ha_ne.2.1 (τ.1.injective h)⟩
    exact (hs_mem _ h_ne).resolve_left fun h ↦ ha_ne.1 ((hτ_fix a).mp h)
  have hσb : σ.1 b = a := hσa ▸ hσ_sq a
  have hτb : τ.1 b = a := hτa ▸ hτ_sq a
  refine Subtype.ext (Equiv.Perm.ext fun x ↦ ?_)
  by_cases hxi : x = i
  · rw [hxi, hσ.2, hτ.2]
  by_cases hxj : x = j
  · rw [hxj, heq]
  by_cases hxk : x = k
  · rw [hxk, hσk, hτk]
  rcases hs_mem x ⟨hxi, hxj, hxk⟩ with rfl | rfl
  · rw [hσa, hτa]
  · rw [hσb, hτb]

/-- The conjugation action of $\mathrm{Aut}(A_5)$ on the five Klein four subgroups of $A_5$ gives
an injective group homomorphism $\mathrm{Aut}(A_5) \hookrightarrow \mathrm{Sym}(5)$. -/
theorem mulAut_alternatingGroup_fin_five_toPerm_injective :
    ∃ Φ : MulAut (alternatingGroup (Fin 5)) →* Equiv.Perm (Fin 5),
      Function.Injective Φ := by
  refine ⟨mulAutA5ToPermHom, (MonoidHom.ker_eq_bot_iff mulAutA5ToPermHom).mp ?_⟩
  rw [eq_bot_iff]
  intro φ hφ_ker
  have hφ_perm : mulAutA5ToPermHom φ = 1 := MonoidHom.mem_ker.mp hφ_ker
  have hv4_fix : ∀ i : Fin 5, (a5_v4 i).map φ.toMonoidHom = a5_v4 i := fun i ↦ by
    have := congrArg (fun π : Equiv.Perm (Fin 5) ↦ a5_v4 (π i)) hφ_perm
    dsimp [mulAutA5ToPermHom] at this
    rwa [a5_v4_mulAutA5ToPermFun] at this
  have hstab_fix : ∀ (j : Fin 5) {x : A5}, x ∈ a5_stab j → φ x ∈ a5_stab j := by
    intro j x hx
    rw [← normalizer_a5_v4_eq_stab j, Subgroup.mem_normalizer_iff] at hx ⊢
    intro g
    obtain ⟨y, rfl⟩ := φ.surjective g
    have hx' := hx y
    constructor
    · intro h
      rw [← hv4_fix j] at h
      obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.mp h
      have hze : z = y := φ.injective hzy
      have hmem : φ (x * y * x⁻¹) ∈ (a5_v4 j).map φ.toMonoidHom :=
        Subgroup.mem_map.mpr ⟨x * y * x⁻¹, hx'.mp (hze ▸ hz), rfl⟩
      rw [hv4_fix j] at hmem
      simpa [map_mul, map_inv] using hmem
    · intro h
      have hmem : φ (x * y * x⁻¹) ∈ a5_v4 j := by
        simpa [map_mul, map_inv] using h
      rw [← hv4_fix j] at hmem
      obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.mp hmem
      have hze : z = x * y * x⁻¹ := φ.injective hzy
      have hmem2 : φ y ∈ (a5_v4 j).map φ.toMonoidHom :=
        Subgroup.mem_map.mpr ⟨y, hx'.mpr (hze ▸ hz), rfl⟩
      rwa [hv4_fix j] at hmem2
  have hinv_fix : ∀ τ : A5, τ ^ 2 = 1 → τ ≠ 1 → φ τ = τ := by
    intro τ hτ2 hτ1
    have hsup : τ.1.support.card = 4 := by
      rw [← Equiv.Perm.sum_cycleType, a5_involution_cycleType hτ2 hτ1]
      decide
    have hdiff : (Finset.univ \ τ.1.support).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hsup]
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hdiff
    have hi_not : i ∉ τ.1.support :=
      (Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self i)).2
    have hτi : τ.1 i = i := Equiv.Perm.notMem_support.mp hi_not
    have hτ_v4 : τ ∈ a5_v4 i := (mem_a5_v4_iff i τ).mpr ⟨hτ2, hτi⟩
    let j : Fin 5 := if i = 0 then 1 else 0
    have hji : j ≠ i := by fin_cases i <;> decide
    let k : Fin 5 := τ.1 j
    have hkj : k ≠ j := fun h ↦ hji ((a5_involution_fix_iff hτ2 hτ1 hτi j).mp h)
    have hs_card : ((Finset.univ.erase j).erase k).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs_card
    have hx_three : (Equiv.swap a b * Equiv.swap a c).IsThreeCycle :=
      Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
    let x : A5 := ⟨Equiv.swap a b * Equiv.swap a c, hx_three.mem_alternatingGroup⟩
    have hnot_mem : ∀ u : Fin 5, u = j ∨ u = k → u ≠ a ∧ u ≠ b ∧ u ≠ c := by
      intro u hu
      have hu_not : u ∉ ((Finset.univ.erase j).erase k) := by
        rcases hu with rfl | rfl <;> simp [Finset.mem_erase]
      rw [hs_eq] at hu_not
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hu_not
    have hxj : x ∈ a5_stab j := by
      change x.1 j = j
      have hn := hnot_mem j (Or.inl rfl)
      simp [x, Equiv.swap_apply_of_ne_of_ne, hn.1, hn.2.1, hn.2.2]
    have hxk : x ∈ a5_stab k := by
      change x.1 k = k
      have hn := hnot_mem k (Or.inr rfl)
      simp [x, Equiv.swap_apply_of_ne_of_ne, hn.1, hn.2.1, hn.2.2]
    have hτk : τ.1 k = j := by
      have h := congrArg (fun u : A5 ↦ u.1 j) hτ2
      simpa [pow_two, k] using h
    have hconj_j : τ * x * τ⁻¹ ∈ a5_stab j := by
      change (τ * x * τ⁻¹).1 j = j
      change τ.1 (x.1 (τ.1⁻¹ j)) = j
      have hsymm : τ.1⁻¹ j = k := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact hτk.symm
      rw [hsymm]
      change τ.1 (x.1 k) = j
      have hxk' : x.1 k = k := hxk
      rw [hxk', hτk]
    have hφx_ord : orderOf (φ x) = 3 := by
      rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]
      exact hx_three.orderOf
    have hφx_three : (φ x).1.IsThreeCycle := a5_orderOf_three_isThreeCycle hφx_ord
    have hφx_j : φ x ∈ a5_stab j := hstab_fix j hxj
    have hφx_k : φ x ∈ a5_stab k := hstab_fix k hxk
    have hφx_fix_sub : {u : Fin 5 | (φ x).1 u = u} = {j, k} := by
      have hsub : (φ x).1.support ⊆ (Finset.univ.erase j).erase k := fun u hu ↦ by
        refine Finset.mem_erase.mpr ⟨fun huk ↦ (Equiv.Perm.mem_support.mp hu) (huk ▸ hφx_k),
          Finset.mem_erase.mpr ⟨fun huj ↦ (Equiv.Perm.mem_support.mp hu) (huj ▸ hφx_j),
          Finset.mem_univ u⟩⟩
      have hsup_eq : (φ x).1.support = (Finset.univ.erase j).erase k :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hs_card, hφx_three.card_support])
      ext u
      rw [Set.mem_ofPred_eq, ← Equiv.Perm.notMem_support, hsup_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_and, not_not]
      tauto
    have hφτ_v4 : φ τ ∈ a5_v4 i := by
      rw [← hv4_fix i]
      exact Subgroup.mem_map_of_mem _ hτ_v4
    have hφτ_ne1 : φ τ ≠ 1 := fun h ↦ hτ1 (φ.injective (h.trans (map_one φ).symm))
    have hφτ_mem := hφτ_v4
    rw [mem_a5_v4_iff] at hφτ_mem
    have hφ_conj_j : φ τ * φ x * (φ τ)⁻¹ ∈ a5_stab j := by
      have h := hstab_fix j hconj_j
      simpa [map_mul, map_inv] using h
    have hinv_j_fix : (φ x).1 ((φ τ).1⁻¹ j) = (φ τ).1⁻¹ j := by
      have h : (φ τ).1 ((φ x).1 ((φ τ).1⁻¹ j)) = j := hφ_conj_j
      have h1 : (φ τ).1 ((φ x).1 ((φ τ).1⁻¹ j)) = (φ τ).1 ((φ τ).1⁻¹ j) := by
        simpa using h
      exact (φ τ).1.injective h1
    have hmem_jk : (φ τ).1⁻¹ j ∈ ({j, k} : Set (Fin 5)) := by
      rw [← hφx_fix_sub]
      exact hinv_j_fix
    have hφτ_sq : (φ τ).1⁻¹ = (φ τ).1 := by
      have h := congrArg (fun u : A5 ↦ u.1) (inv_eq_of_mul_eq_one_right
        (by simpa [pow_two] using hφτ_mem.1))
      simpa using h
    rw [hφτ_sq] at hmem_jk
    have hφτj_ne : (φ τ).1 j ≠ j := fun h ↦
      hji ((a5_involution_fix_iff hφτ_mem.1 hφτ_ne1 hφτ_mem.2 j).mp h)
    have hφτj_eq : (φ τ).1 j = k :=
      (Set.mem_insert_iff.mp hmem_jk).elim (fun h ↦ absurd h hφτj_ne) id
    exact a5_v4_unique_of_apply_eq hji hφτ_v4 hφτ_ne1 hτ_v4 hτ1 hφτj_eq
  have hthree_fix : ∀ g ∈ {g : A5 | g.1.IsThreeCycle}, φ g = g := by
    rintro g (hg : g.1.IsThreeCycle)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hg.card_support]; decide)
    let b := g.1 a
    let c := g.1 (g.1 a)
    have hnodup : [a, b, c].Nodup := hg.nodup_iff_mem_support.mpr ha
    have hab : a ≠ b := by grind
    have hbc : b ≠ c := by grind
    have hsup : g.1.support = {a, b, c} := hg.support_eq_iff_mem_support.mpr ha
    have hg_eq : g.1 = Equiv.swap a b * Equiv.swap b c :=
      hg.eq_swap_mul_swap_iff_mem_support.mpr ha
    have hdiff : (Finset.univ \ g.1.support).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hg.card_support]
    obtain ⟨d, e, hde, hs_eq⟩ := Finset.card_eq_two.mp hdiff
    have hd_mem : d ∈ ({d, e} : Finset (Fin 5)) := Finset.mem_insert_self d {e}
    have he_mem : e ∈ ({d, e} : Finset (Fin 5)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
    rw [← hs_eq] at hd_mem he_mem
    have hd_not : d ∉ g.1.support := (Finset.mem_sdiff.mp hd_mem).2
    have he_not : e ∉ g.1.support := (Finset.mem_sdiff.mp he_mem).2
    rw [hsup] at hd_not he_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not he_not
    have hnodup1 : [a, b, d, e].Nodup := by grind
    have hnodup2 : [b, c, d, e].Nodup := by grind
    let τ₁ : A5 := ⟨Equiv.swap a b * Equiv.swap d e, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
        Equiv.Perm.sign_swap hde]; decide⟩
    let τ₂ : A5 := ⟨Equiv.swap b c * Equiv.swap d e, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hbc,
        Equiv.Perm.sign_swap hde]; decide⟩
    have hτ₁2 : τ₁ ^ 2 = 1 := Subtype.ext <| by
      change (Equiv.swap a b * Equiv.swap d e) ^ 2 = 1
      have hcomm := (Equiv.Perm.disjoint_swap_swap hnodup1).commute
      rw [pow_two, hcomm.symm.mul_mul_mul_comm, Equiv.swap_mul_self,
        Equiv.swap_mul_self, mul_one]
    have hτ₂2 : τ₂ ^ 2 = 1 := Subtype.ext <| by
      change (Equiv.swap b c * Equiv.swap d e) ^ 2 = 1
      have hcomm := (Equiv.Perm.disjoint_swap_swap hnodup2).commute
      rw [pow_two, hcomm.symm.mul_mul_mul_comm, Equiv.swap_mul_self,
        Equiv.swap_mul_self, mul_one]
    have hτ₁1 : τ₁ ≠ 1 := fun h ↦ by
      have ha_eq : (Equiv.swap a b * Equiv.swap d e) a = (1 : Equiv.Perm (Fin 5)) a :=
        congrArg (fun u : A5 ↦ u.1 a) h
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hd_not.1) (Ne.symm he_not.1),
        Equiv.swap_apply_left, Equiv.Perm.one_apply] at ha_eq
      exact hab ha_eq.symm
    have hτ₂1 : τ₂ ≠ 1 := fun h ↦ by
      have hb_eq : (Equiv.swap b c * Equiv.swap d e) b = (1 : Equiv.Perm (Fin 5)) b :=
        congrArg (fun u : A5 ↦ u.1 b) h
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hd_not.2.1) (Ne.symm he_not.2.1),
        Equiv.swap_apply_left, Equiv.Perm.one_apply] at hb_eq
      exact hbc hb_eq.symm
    have hmul : τ₁ * τ₂ = g := Subtype.ext <| by
      change (Equiv.swap a b * Equiv.swap d e) * (Equiv.swap b c * Equiv.swap d e) = g.1
      have hcomm := (Equiv.Perm.disjoint_swap_swap hnodup2).commute
      rw [mul_assoc, ← mul_assoc (Equiv.swap d e), ← hcomm.eq, mul_assoc (Equiv.swap b c),
        Equiv.swap_mul_self, mul_one, ← hg_eq]
    rw [← hmul, map_mul, hinv_fix τ₁ hτ₁2 hτ₁1, hinv_fix τ₂ hτ₂2 hτ₂1]
  rw [Subgroup.mem_bot]
  refine MulEquiv.ext fun x ↦ ?_
  have hx_mem : x ∈ Subgroup.closure {g : A5 | g.1.IsThreeCycle} := by
    rw [alternatingGroup.closure_isThreeCycles_eq_top]
    exact Subgroup.mem_top x
  induction hx_mem using Subgroup.closure_induction with
  | mem y hy => exact hthree_fix y hy
  | one => exact map_one φ
  | mul u v _ _ hu hv => rw [map_mul, hu, hv]; rfl
  | inv u _ hu => rw [map_inv, hu]; rfl

end AutA5

/-! ### 3. Solvability of Proper Normal Subgroups in $\mathcal{D}_5$ -/

private lemma prime_sq_ne_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p ^ 2 ≠ q := fun e ↦
  hpq (((Nat.dvd_prime hq).mp (e ▸ dvd_pow_self p (by decide))).resolve_left hp.ne_one)

private lemma le_nsnIn_of_four {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    {A B C D : Subgroup G}
    (hA : A ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hB : B ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hC : C ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hD : D ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hAB : Nat.card A ≠ Nat.card B) (hAC : Nat.card A ≠ Nat.card C)
    (hAD : Nat.card A ≠ Nat.card D) (hBC : Nat.card B ≠ Nat.card C)
    (hBD : Nat.card B ≠ Nat.card D) (hCD : Nat.card C ≠ Nat.card D) :
    4 ≤ Group.nonSelfNormalizingClassCountIn N :=
  le_nsnIn_of_fin ![A, B, C, D] (fun i ↦ by fin_cases i <;> assumption) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
      | exact absurd hij (by decide) | exact not_orb_card hAB | exact not_orb_card hAC
      | exact not_orb_card hAD | exact not_orb_card hBC | exact not_orb_card hBD
      | exact not_orb_card hCD)

private lemma le_nsn_of_six {G : Type*} [Group G] [Finite G] {A B C D E F : Subgroup G}
    (hA : A ∈ Group.nonSelfNormalizingSubgroups G)
    (hB : B ∈ Group.nonSelfNormalizingSubgroups G)
    (hC : C ∈ Group.nonSelfNormalizingSubgroups G)
    (hD : D ∈ Group.nonSelfNormalizingSubgroups G)
    (hE : E ∈ Group.nonSelfNormalizingSubgroups G)
    (hF : F ∈ Group.nonSelfNormalizingSubgroups G)
    (hAB : B ∉ MulAction.orbit (ConjAct G) A) (hAC : C ∉ MulAction.orbit (ConjAct G) A)
    (hAD : D ∉ MulAction.orbit (ConjAct G) A) (hAE : E ∉ MulAction.orbit (ConjAct G) A)
    (hAF : F ∉ MulAction.orbit (ConjAct G) A) (hBC : C ∉ MulAction.orbit (ConjAct G) B)
    (hBD : D ∉ MulAction.orbit (ConjAct G) B) (hBE : E ∉ MulAction.orbit (ConjAct G) B)
    (hBF : F ∉ MulAction.orbit (ConjAct G) B) (hCD : D ∉ MulAction.orbit (ConjAct G) C)
    (hCE : E ∉ MulAction.orbit (ConjAct G) C) (hCF : F ∉ MulAction.orbit (ConjAct G) C)
    (hDE : E ∉ MulAction.orbit (ConjAct G) D) (hDF : F ∉ MulAction.orbit (ConjAct G) D)
    (hEF : F ∉ MulAction.orbit (ConjAct G) E) :
    6 ≤ Group.nonSelfNormalizingClassCount G :=
  le_nsn_of_fin ![A, B, C, D, E, F] (fun i ↦ by fin_cases i <;> assumption) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
      | exact absurd hij (by decide) | exact hAB | exact hAC | exact hAD | exact hAE | exact hAF
      | exact hBC | exact hBD | exact hBE | exact hBF | exact hCD | exact hCE | exact hCF
      | exact hDE | exact hDF | exact hEF)

private lemma four_classes_in_normal_of_card_sq_mul_mul {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hNtop : N ≠ ⊤) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hNcard : Nat.card N = p ^ 2 * q * r) :
    ∃ P₁ PG QG RG : Subgroup G,
      P₁ ∈ Group.nonSelfNormalizingSubgroupsIn N ∧
      PG ∈ Group.nonSelfNormalizingSubgroupsIn N ∧
      QG ∈ Group.nonSelfNormalizingSubgroupsIn N ∧
      RG ∈ Group.nonSelfNormalizingSubgroupsIn N ∧
      P₁ ≤ N ∧ PG ≤ N ∧ QG ≤ N ∧ RG ≤ N ∧
      Nat.card P₁ = p ∧ Nat.card PG = p ^ 2 ∧ Nat.card QG = q ∧ Nat.card RG = r := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p N) := inferInstance
  obtain ⟨Q₀⟩ : Nonempty (Sylow q N) := inferInstance
  obtain ⟨R₀⟩ : Nonempty (Sylow r N) := inferInstance
  have hP_ndvd : ¬ p ∣ q * r := fun h ↦ by
    rcases hp.dvd_mul.mp h with h1 | h1
    · exact hpq ((Nat.dvd_prime hq).mp h1 |>.resolve_left hp.ne_one)
    · exact hpr ((Nat.dvd_prime hr).mp h1 |>.resolve_left hp.ne_one)
  have hQ_ndvd : ¬ q ∣ p ^ 2 * r := fun h ↦ by
    rcases hq.dvd_mul.mp h with h1 | h1
    · exact hpq.symm ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h1) |>.resolve_left hq.ne_one)
    · exact hqr ((Nat.dvd_prime hr).mp h1 |>.resolve_left hq.ne_one)
  have hR_ndvd : ¬ r ∣ p ^ 2 * q := fun h ↦ by
    rcases hr.dvd_mul.mp h with h1 | h1
    · exact hpr.symm ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h1) |>.resolve_left hr.ne_one)
    · exact hqr.symm ((Nat.dvd_prime hq).mp h1 |>.resolve_left hr.ne_one)
  have hP₀_card : Nat.card (P₀ : Subgroup N) = p ^ 2 :=
    sylow_card_of_eq_mul_prime hp hP_ndvd (by simpa [mul_assoc] using hNcard) P₀
  have hQ₀_card : Nat.card (Q₀ : Subgroup N) = q := by
    simpa [pow_one] using
      sylow_card_of_eq_mul_prime (a := 1) hq hQ_ndvd (by rw [hNcard]; ring) Q₀
  have hR₀_card : Nat.card (R₀ : Subgroup N) = r := by
    simpa [pow_one] using
      sylow_card_of_eq_mul_prime (a := 1) hr hR_ndvd (by rw [hNcard]; ring) R₀
  let PG : Subgroup G := (P₀ : Subgroup N).map N.subtype
  let QG : Subgroup G := (Q₀ : Subgroup N).map N.subtype
  let RG : Subgroup G := (R₀ : Subgroup N).map N.subtype
  have hPG_card : Nat.card PG = p ^ 2 := by rw [Subgroup.card_subtype, hP₀_card]
  have hQG_card : Nat.card QG = q := by rw [Subgroup.card_subtype, hQ₀_card]
  have hRG_card : Nat.card RG = r := by rw [Subgroup.card_subtype, hR₀_card]
  obtain ⟨K₀, hK₀_norm, hK₀_card⟩ :=
    exists_pgroup_sub_card (H := ↥(P₀ : Subgroup N)) (p := p) (a := 2) (k := 1) hP₀_card
      (by decide)
  let eP := (P₀ : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective
  let K₁ : Subgroup PG := K₀.map eP.toMonoidHom
  have hK₁_norm : K₁.Normal := hK₀_norm.map eP.toMonoidHom eP.surjective
  let P₁ : Subgroup G := K₁.map PG.subtype
  have hP₁_card : Nat.card P₁ = p := by
    rw [Subgroup.card_subtype, Subgroup.card_map_of_injective eP.injective, hK₀_card, pow_one]
  have hP₁_le_PG : P₁ ≤ PG := Subgroup.map_subtype_le K₁
  have hPG_le : PG ≤ N := Subgroup.map_subtype_le _
  have hQG_le : QG ≤ N := Subgroup.map_subtype_le _
  have hRG_le : RG ≤ N := Subgroup.map_subtype_le _
  have hP₁_le : P₁ ≤ N := hP₁_le_PG.trans hPG_le
  have hPG_norm_P₁ : PG ≤ Subgroup.normalizer (P₁ : Set G) :=
    @normalizer_map_subtype_of_normal _ _ _ K₁ hK₁_norm
  have hP₁_nsn : ¬ P₁.IsSelfNormalizing := fun hsn ↦ by
    have hcard := Subgroup.card_le_of_le (hsn.normalizer_eq ▸ hPG_norm_P₁)
    rw [hPG_card, hP₁_card] at hcard
    have : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
    omega
  have hPG_nsn : ¬ PG.IsSelfNormalizing :=
    Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop P₀
  have hQG_nsn : ¬ QG.IsSelfNormalizing :=
    Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop Q₀
  have hRG_nsn : ¬ RG.IsSelfNormalizing :=
    Subgroup.not_isSelfNormalizing_sylow_map_of_normal hNtop R₀
  have hp_lt_p2 : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  have hp2_gt1 : 1 < p ^ 2 := hp.one_lt.trans hp_lt_p2
  have hqr_gt1 : 1 < q * r := one_lt_mul_of_lt_of_le hq.one_lt hr.pos
  have hp2_lt : Nat.card PG < Nat.card N := by
    rw [hPG_card, hNcard, mul_assoc]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos 2) hqr_gt1
  have hP₁_lt : Nat.card P₁ < Nat.card N := by
    rw [hP₁_card]
    exact hp_lt_p2.trans (hPG_card ▸ hp2_lt)
  have hQG_lt : Nat.card QG < Nat.card N := by
    rw [hQG_card, hNcard]
    calc q < p ^ 2 * q := lt_mul_of_one_lt_left hq.pos hp2_gt1
      _ < p ^ 2 * q * r := lt_mul_of_one_lt_right (mul_pos (pow_pos hp.pos 2) hq.pos) hr.one_lt
  have hRG_lt : Nat.card RG < Nat.card N := by
    rw [hRG_card, hNcard]
    exact lt_mul_of_one_lt_left hr.pos (one_lt_mul_of_lt_of_le hp2_gt1 hq.pos)
  exact ⟨P₁, PG, QG, RG,
    mem_nsnIn hP₁_le (by rw [hP₁_card]; exact hp.one_lt) hP₁_lt hP₁_nsn,
    mem_nsnIn hPG_le (by rw [hPG_card]; exact hp2_gt1) hp2_lt hPG_nsn,
    mem_nsnIn hQG_le (by rw [hQG_card]; exact hq.one_lt) hQG_lt hQG_nsn,
    mem_nsnIn hRG_le (by rw [hRG_card]; exact hr.one_lt) hRG_lt hRG_nsn,
    hP₁_le, hPG_le, hQG_le, hRG_le, hP₁_card, hPG_card, hQG_card, hRG_card⟩

private lemma isSolvable_of_card_dvd_four_mul_prime_mul_prime {H : Type*} [Group H] [Finite H]
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hdvd : Nat.card H ∣ 4 * q * r) (hlt : Nat.card H < 4 * q * r) : Group.IsSolvable H := by
  let d := Nat.card H
  by_cases h4 : 4 ∣ d
  · obtain ⟨m, hm⟩ := h4
    have hm_dvd : m ∣ q * r := by
      have h' : 4 * m ∣ 4 * (q * r) := by simpa [d, ← hm, mul_assoc] using hdvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp h'
    have hm_lt : m < q * r := by
      have : 4 * m < 4 * (q * r) := by simpa [d, ← hm, mul_assoc] using hlt
      omega
    by_cases hqm : q ∣ m
    · obtain ⟨k, hk⟩ := hqm
      have hk_dvd : k ∣ r := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa [hk] using hm_dvd)
      rcases (Nat.dvd_prime hr).mp hk_dvd with rfl | rfl
      · have hdeq : d = 2 ^ 2 * q ^ 1 := by rw [hm, hk]; ring
        exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two hq hdeq
      · simp [hk] at hm_lt
    · have hcop : q.Coprime m := hq.coprime_iff_not_dvd.mpr hqm
      have hm_dvd_r : m ∣ r := hcop.symm.dvd_of_dvd_mul_left hm_dvd
      rcases (Nat.dvd_prime hr).mp hm_dvd_r with hm1 | hmr
      · have hdeq : d = 2 ^ 2 * 2 ^ 0 := by rw [hm, hm1]; ring
        exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_two hdeq
      · have hdeq : d = 2 ^ 2 * r ^ 1 := by rw [hm, hmr]; ring
        exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two hr hdeq
  · have hsf : Squarefree d := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro t ht htt
      have htd : t ∣ d := (dvd_mul_left t t).trans htt
      have ht4 : t ∣ 4 * q * r := htd.trans hdvd
      have ht_cases : t = 2 ∨ t = q ∨ t = r := by
        rcases ht.dvd_mul.mp ht4 with ht4q | htr
        · rcases ht.dvd_mul.mp ht4q with ht22 | htq
          · have h2 : t ∣ 2 := ht.dvd_of_dvd_pow (show t ∣ 2 ^ 2 by simpa using ht22)
            exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left ht.ne_one)
          · exact Or.inr (Or.inl ((Nat.dvd_prime hq).mp htq |>.resolve_left ht.ne_one))
        · exact Or.inr (Or.inr ((Nat.dvd_prime hr).mp htr |>.resolve_left ht.ne_one))
      rcases ht_cases with rfl | hq_eq | hr_eq
      · exact h4 htt
      · rw [hq_eq] at htt
        have hq4r : q * q ∣ q * (4 * r) := by
          have := htt.trans hdvd
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hq4r' := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq4r
        rcases hq.dvd_mul.mp hq4r' with hq4 | hqr'
        · have hq2' : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by simpa using hq4)
          exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hq2' |>.resolve_left hq.ne_one)
        · exact hqr ((Nat.dvd_prime hr).mp hqr' |>.resolve_left hq.ne_one)
      · rw [hr_eq] at htt
        have hr4q : r * r ∣ r * (4 * q) := by
          have := htt.trans hdvd
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hr4q' := (Nat.mul_dvd_mul_iff_left hr.pos).mp hr4q
        rcases hr.dvd_mul.mp hr4q' with hr4 | hrq
        · have hr2' : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
          exact hr2 ((Nat.dvd_prime Nat.prime_two).mp hr2' |>.resolve_left hr.ne_one)
        · exact hqr.symm ((Nat.dvd_prime hq).mp hrq |>.resolve_left hr.ne_one)
    have : IsZGroup H := IsZGroup.of_squarefree hsf
    infer_instance

/-- Every proper normal subgroup of a finite group `G` with
`Group.nonSelfNormalizingClassCount G = 5` is solvable. -/
theorem lemma_N_nonsolv {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 5)
    {N : Subgroup G} [N.Normal] (hNtop : N ≠ ⊤) :
    Group.IsSolvable N := by
  by_contra hN_nsolv
  rcases remark_normal_cases hD hNtop with
    hZ | ⟨_, hnil, _⟩ | ⟨_, hsolv2, _⟩ | ⟨hpf3, p, q, r, hp, hq, hr, hpq, hpr, hqr, hNcard⟩
  · exact hN_nsolv hZ.2.1
  · exact hN_nsolv inferInstance
  · exact hN_nsolv hsolv2
  · have hN_gt1 : 1 < Nat.card N := by
      rw [hNcard]
      exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (one_lt_pow₀ hp.one_lt (by decide))
        hq.pos) hr.pos
    have hNbot : N ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot N).mp hN_gt1
    obtain ⟨P₁, PG, QG, RG, hP₁_in, hPG_in, hQG_in, hRG_in,
        hP₁_le, hPG_le, hQG_le, hRG_le, hP₁_c, hPG_c, hQG_c, hRG_c⟩ :=
      four_classes_in_normal_of_card_sq_mul_mul hNtop hp hq hr hpq hpr hqr hNcard
    have h4_in : 4 ≤ Group.nonSelfNormalizingClassCountIn N :=
      le_nsnIn_of_four hP₁_in hPG_in hQG_in hRG_in
        (by rw [hP₁_c, hPG_c]
            simpa using (Nat.pow_right_injective hp.one_lt).ne (by decide : 1 ≠ 2))
        (by rw [hP₁_c, hQG_c]; exact hpq) (by rw [hP₁_c, hRG_c]; exact hpr)
        (by rw [hPG_c, hQG_c]; exact prime_sq_ne_prime hp hq hpq)
        (by rw [hPG_c, hRG_c]; exact prime_sq_ne_prime hp hr hpr)
        (by rw [hQG_c, hRG_c]; exact hqr)
    have h2_dvd_N : 2 ∣ Nat.card N := by
      by_contra hndvd
      have hodd : Odd (Nat.card N) := Nat.odd_iff.mpr (by omega)
      exact hN_nsolv (Group.isSolvable_of_odd_natCard hodd)
    have h2_cases : p = 2 ∨ q = 2 ∨ r = 2 := by
      rw [hNcard] at h2_dvd_N
      rcases Nat.prime_two.dvd_mul.mp h2_dvd_N with h2pq | h2r
      · rcases Nat.prime_two.dvd_mul.mp h2pq with h2p | h2q
        · have h2p' : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2p
          exact Or.inl ((Nat.dvd_prime hp).mp h2p' |>.resolve_left Nat.prime_two.ne_one).symm
        · exact Or.inr (Or.inl
            ((Nat.dvd_prime hq).mp h2q |>.resolve_left Nat.prime_two.ne_one).symm)
      · exact Or.inr (Or.inr
          ((Nat.dvd_prime hr).mp h2r |>.resolve_left Nat.prime_two.ne_one).symm)
    have subcase_odd_p : ∀ {p' q' r' : ℕ} {A B C D : Subgroup G},
        p'.Prime → r'.Prime → p' ≠ 2 → r' ≠ 2 → p' ≠ r' → q' = 2 →
        Nat.card N = p' ^ 2 * q' * r' →
        A ∈ Group.nonSelfNormalizingSubgroupsIn N →
        B ∈ Group.nonSelfNormalizingSubgroupsIn N →
        C ∈ Group.nonSelfNormalizingSubgroupsIn N →
        D ∈ Group.nonSelfNormalizingSubgroupsIn N →
        Nat.card A = p' → Nat.card B = p' ^ 2 → Nat.card C = q' → Nat.card D = r' →
        False := by
      intro p' q' r' A B C D hp' hr' hp'2 hr'2 hp'r' hq'2 hNcard' hA hB hC hD' hAc hBc hCc hDc
      subst hq'2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨Q₀⟩ : Nonempty (Sylow 2 N) := inferInstance
      have hQ_ndvd : ¬ 2 ∣ p' ^ 2 * r' := fun h ↦ by
        rcases Nat.prime_two.dvd_mul.mp h with h1 | h1
        · exact hp'2 ((Nat.dvd_prime hp').mp (Nat.prime_two.dvd_of_dvd_pow h1) |>.resolve_left
            Nat.prime_two.ne_one).symm
        · exact hr'2 ((Nat.dvd_prime hr').mp h1 |>.resolve_left Nat.prime_two.ne_one).symm
      have hQ₀_card : Nat.card (Q₀ : Subgroup N) = 2 := by
        simpa [pow_one] using
          sylow_card_of_eq_mul_prime (a := 1) Nat.prime_two hQ_ndvd (by rw [hNcard']; ring) Q₀
      have hQ₀_cyc : IsCyclic Q₀ := isCyclic_of_prime_card (by simpa using hQ₀_card)
      have hpNil : Group.IsPNilpotent 2 N :=
        Group.isPNilpotent_two_of_isCyclic_sylow ⟨Q₀, hQ₀_cyc⟩
      obtain ⟨S₀, hS₀_norm, _, hS₀_comp⟩ :=
        (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow Nat.prime_two).mp hpNil
      have hS₀_mul := (hS₀_comp Q₀).card_mul_card
      rw [hQ₀_card, hNcard'] at hS₀_mul
      have hS₀_card : Nat.card S₀ = p' ^ 2 * r' := by
        have : Nat.card S₀ * 2 = (p' ^ 2 * r') * 2 := by rw [hS₀_mul]; ring
        omega
      let S : Subgroup G := S₀.map N.subtype
      have hS_card : Nat.card S = p' ^ 2 * r' := by rw [Subgroup.card_subtype, hS₀_card]
      have hS_gt1 : 1 < Nat.card S := by
        rw [hS_card]
        exact one_lt_mul_of_lt_of_le (one_lt_pow₀ hp'.one_lt (by decide)) hr'.pos
      have hS_bot : S ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot S).mp hS_gt1
      have hN_norm_S : N ≤ Subgroup.normalizer (S : Set G) :=
        @normalizer_map_subtype_of_normal _ _ _ S₀ hS₀_norm
      have hS_nsn : ¬ S.IsSelfNormalizing := fun hsn ↦ by
        have hcard := Subgroup.card_le_of_le (hsn.normalizer_eq ▸ hN_norm_S)
        rw [hNcard', hS_card] at hcard
        have hlt : p' ^ 2 * r' < p' ^ 2 * 2 * r' := by
          rw [mul_assoc, mul_comm 2 r', ← mul_assoc]
          exact lt_mul_of_one_lt_right (mul_pos (pow_pos hp'.pos 2) hr'.pos) (by decide)
        omega
      have hN_nsn : ¬ N.IsSelfNormalizing := Subgroup.normal_not_isSelfNormalizing_of_ne_top hNtop
      have hp_lt_p2 : p' < p' ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp'.pos hp'.one_lt
      have hp2_gt2 : 2 < p' ^ 2 := lt_of_le_of_lt hp'.two_le hp_lt_p2
      have hp2_lt_S : p' ^ 2 < p' ^ 2 * r' := lt_mul_of_one_lt_right (pow_pos hp'.pos 2) hr'.one_lt
      have hS_lt_N : p' ^ 2 * r' < p' ^ 2 * 2 * r' := by
        rw [mul_assoc, mul_comm 2 r', ← mul_assoc]
        exact lt_mul_of_one_lt_right (mul_pos (pow_pos hp'.pos 2) hr'.pos) (by decide)
      have hr_lt_S : r' < p' ^ 2 * r' := lt_mul_of_one_lt_left hr'.pos (by omega)
      have h6 : 6 ≤ Group.nonSelfNormalizingClassCount G :=
        le_nsn_of_six (mem_nsn_of_in hA) (mem_nsn_of_in hB) (mem_nsn_of_in hC) (mem_nsn_of_in hD')
          (mem_nsn hNbot hN_nsn) (mem_nsn hS_bot hS_nsn)
          (not_orb_card (by rw [hAc, hBc]; exact hp_lt_p2.ne))
          (not_orb_card (by rw [hAc, hCc]; exact hp'2))
          (not_orb_card (by rw [hAc, hDc]; exact hp'r'))
          (not_orb_card (by rw [hAc, hNcard']; exact (hp_lt_p2.trans (hp2_lt_S.trans hS_lt_N)).ne))
          (not_orb_card (by rw [hAc, hS_card]; exact (hp_lt_p2.trans hp2_lt_S).ne))
          (not_orb_card (by rw [hBc, hCc]; exact hp2_gt2.ne'))
          (not_orb_card (by rw [hBc, hDc]; exact prime_sq_ne_prime hp' hr' hp'r'))
          (not_orb_card (by rw [hBc, hNcard']; exact (hp2_lt_S.trans hS_lt_N).ne))
          (not_orb_card (by rw [hBc, hS_card]; exact hp2_lt_S.ne))
          (not_orb_card (by rw [hCc, hDc]; exact hr'2.symm))
          (not_orb_card (by rw [hCc, hNcard']; exact (hp2_gt2.trans (hp2_lt_S.trans hS_lt_N)).ne))
          (not_orb_card (by rw [hCc, hS_card]; exact (hp2_gt2.trans hp2_lt_S).ne))
          (not_orb_card (by rw [hDc, hNcard']; exact (hr_lt_S.trans hS_lt_N).ne))
          (not_orb_card (by rw [hDc, hS_card]; exact hr_lt_S.ne))
          (not_orb_card (by rw [hNcard', hS_card]; exact hS_lt_N.ne'))
      omega
    rcases h2_cases with rfl | rfl | rfl
    · have hq_ne2 : q ≠ 2 := hpq.symm
      have hr_ne2 : r ≠ 2 := hpr.symm
      have hNcard' : Nat.card N = 4 * q * r := by simpa using hNcard
      have : IsSimpleGroup N := by
        have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
        refine isSimpleGroup_not_exists_normal_proper fun M hM hMbot hMtop ↦ ?_
        have hM_lt : Nat.card M < 4 * q * r := by
          have hlt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hMtop)
          rw [Nat.card_congr Subgroup.topEquiv.toEquiv] at hlt
          exact hNcard' ▸ hlt
        have hM_dvd : Nat.card M ∣ 4 * q * r :=
          hNcard' ▸ Subgroup.card_subgroup_dvd_card M
        have hM_solv : Group.IsSolvable M :=
          isSolvable_of_card_dvd_four_mul_prime_mul_prime hq hr hq_ne2 hr_ne2 hqr hM_dvd hM_lt
        have hM_gt1 : 1 < Nat.card M := (Subgroup.one_lt_card_iff_ne_bot M).mpr hMbot
        have hmul : Nat.card (N ⧸ M) * Nat.card M = 4 * q * r :=
          (Subgroup.card_eq_card_quotient_mul_card_subgroup M).symm.trans hNcard'
        have hQ_dvd : Nat.card (N ⧸ M) ∣ 4 * q * r := ⟨Nat.card M, hmul.symm⟩
        have hQ_lt : Nat.card (N ⧸ M) < 4 * q * r := by
          have hpos : 0 < Nat.card (N ⧸ M) := Nat.card_pos
          have : Nat.card (N ⧸ M) < Nat.card (N ⧸ M) * Nat.card M :=
            lt_mul_of_one_lt_right hpos hM_gt1
          omega
        have hQ_solv : Group.IsSolvable (N ⧸ M) :=
          isSolvable_of_card_dvd_four_mul_prime_mul_prime hq hr hq_ne2 hr_ne2 hqr hQ_dvd hQ_lt
        exact hN_nsolv (@Group.isSolvable_of_subgroup_quotient _ _ M hM hM_solv hQ_solv)
      have : Group.IsNonabelianSimple N := ⟨fun _ ↦ hN_nsolv inferInstance⟩
      have hn8 : ¬ 8 ∣ Nat.card N := by
        rw [hNcard']
        intro h8
        have h2qr : 2 ∣ q * r := by
          have h' : 4 * 2 ∣ 4 * (q * r) := by simpa [mul_assoc] using h8
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp h'
        rcases Nat.prime_two.dvd_mul.mp h2qr with h2q | h2r
        · exact hq_ne2 ((Nat.dvd_prime hq).mp h2q |>.resolve_left Nat.prime_two.ne_one).symm
        · exact hr_ne2 ((Nat.dvd_prime hr).mp h2r |>.resolve_left Nat.prime_two.ne_one).symm
      obtain ⟨e⟩ : Nonempty (N ≃* alternatingGroup (Fin 5)) := by
        rcases Group.IsNonabelianSimple.eq_three_prime_of_primeFactors_card_eq_three hpf3 with
          h | h | h | h | h | h | h | h
        · exact h
        · obtain ⟨e⟩ := h
          have hc : Nat.card N = 360 := by
            rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]; decide
          exact absurd (hc ▸ by decide : 8 ∣ Nat.card N) hn8
        · obtain ⟨e⟩ := h
          have : Fact (Nat.Prime 7) := ⟨by decide⟩
          have hc : Nat.card N = 168 := by
            rw [Nat.card_congr e.toEquiv,
              Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod 7]; decide
          exact absurd (hc ▸ by decide : 8 ∣ Nat.card N) hn8
        · obtain ⟨e⟩ := h
          have hc : Nat.card N = 504 := by
            rw [Nat.card_congr e.toEquiv,
              Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_galoisField_two_three]
          exact absurd (hc ▸ by decide : 8 ∣ Nat.card N) hn8
        · obtain ⟨e⟩ := h
          have : Fact (Nat.Prime 17) := ⟨by decide⟩
          have hc : Nat.card N = 2448 := by
            rw [Nat.card_congr e.toEquiv,
              Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod 17]; decide
          exact absurd (hc ▸ by decide : 8 ∣ Nat.card N) hn8
        · obtain ⟨e⟩ := h
          have hc : Nat.card N = 5616 := by
            rw [Nat.card_congr e.toEquiv,
              Matrix.ProjectiveSpecialLinearGroup.natCard_fin_three_zmod_three]
          exact absurd (hc ▸ by decide : 8 ∣ Nat.card N) hn8
        · obtain ⟨e⟩ := h
          have hc : Nat.card N = 6048 := by
            rw [Nat.card_congr e.toEquiv, Group.IsNonabelianSimple.natCard_twistedA_two_three]
          exact absurd (hc ▸ by decide : 8 ∣ Nat.card N) hn8
        · obtain ⟨e⟩ := h
          have hc : Nat.card N = 25920 := by
            rw [Nat.card_congr e.toEquiv, Group.IsNonabelianSimple.natCard_twistedA_three_two]
          exact absurd (hc ▸ by decide : 8 ∣ Nat.card N) hn8
      have hN60 : Nat.card N = 60 := (Nat.card_congr e.toEquiv).trans natCard_A5
      have hq_count0 : Group.nonSelfNormalizingClassCount (G ⧸ N) = 0 := by
        have hadd := lemma_D_quotient_add hNbot hNtop
        omega
      have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNtop
      have hq_prime : (Nat.card (G ⧸ N)).Prime := prop_D0_iff.mp hq_count0
      have hcent_bot : Subgroup.centralizer (N : Set G) = ⊥ := by
        by_contra hCbot
        have : Nontrivial (Subgroup.centralizer (N : Set G)) :=
          (Subgroup.nontrivial_iff_ne_bot _).mpr hCbot
        obtain ⟨⟨x, hxC⟩, hx1⟩ := exists_ne (1 : Subgroup.centralizer (N : Set G))
        have hx_ne1 : x ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
        have hx_notN : x ∉ N := fun hxN ↦ by
          have hxZ : (⟨x, hxN⟩ : N) ∈ Subgroup.center N :=
            Subgroup.mem_center_iff.mpr fun y ↦
              Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC y.1 y.2)
          rw [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at hxZ
          exact hx_ne1 (congrArg Subtype.val hxZ)
        let X : Subgroup G := Subgroup.zpowers x
        have hX_bot : X ≠ ⊥ := fun h ↦ hx_ne1 (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers x))
        have hN_le_normX : N ≤ Subgroup.normalizer (X : Set G) := by
          refine le_trans (fun n hn ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_)
            (Subgroup.centralizer_le_normalizer (X : Set G))
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
          exact (Commute.zpow_right (Subgroup.mem_centralizer_iff.mp hxC n hn) m).eq.symm
        have hX_nsn : ¬ X.IsSelfNormalizing := fun hsn ↦ by
          have hNX : N ≤ X := hsn.normalizer_eq ▸ hN_le_normX
          have : IsCyclic N := isCyclic_of_injective (Subgroup.inclusion hNX)
            (Subgroup.inclusion_injective hNX)
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := N) inferInstance
        have hX_not_sub : ¬ X ≤ N := fun hle ↦ hx_notN (hle (Subgroup.mem_zpowers x))
        have hX_ne_N : X ≠ N := fun h ↦ hX_not_sub h.le
        have hnot_orb_le : ∀ H : Subgroup G, H ≤ N → X ∉ MulAction.orbit (ConjAct G) H := by
          intro H hHN ho
          obtain ⟨c, hc⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp ho
          exact hX_not_sub (hc ▸ conj_smul_le_normal hHN c)
        have hq_lt60 : q < 60 := by
          have : q < 4 * q * r := by
            have := lt_mul_of_one_lt_left hq.pos (by decide : 1 < 4)
            have := lt_mul_of_one_lt_right (mul_pos (by decide : 0 < 4) hq.pos) hr.one_lt
            linarith
          omega
        have hr_lt60 : r < 60 := by
          have : r < 4 * q * r := by
            exact lt_mul_of_one_lt_left hr.pos (by have := hq.two_le; omega)
          omega
        have h6 : 6 ≤ Group.nonSelfNormalizingClassCount G :=
          le_nsn_of_six (mem_nsn_of_in hP₁_in) (mem_nsn_of_in hPG_in) (mem_nsn_of_in hQG_in)
            (mem_nsn_of_in hRG_in)
            (mem_nsn hNbot (Subgroup.normal_not_isSelfNormalizing_of_ne_top hNtop))
            (mem_nsn hX_bot hX_nsn)
            (not_orb_card (by rw [hP₁_c, hPG_c]; decide))
            (not_orb_card (by rw [hP₁_c, hQG_c]; exact hq_ne2.symm))
            (not_orb_card (by rw [hP₁_c, hRG_c]; exact hr_ne2.symm))
            (not_orb_card (by rw [hP₁_c, hN60]; decide))
            (hnot_orb_le P₁ hP₁_le)
            (not_orb_card (by
              rw [hPG_c, hQG_c]; exact prime_sq_ne_prime Nat.prime_two hq hq_ne2.symm))
            (not_orb_card (by
              rw [hPG_c, hRG_c]; exact prime_sq_ne_prime Nat.prime_two hr hr_ne2.symm))
            (not_orb_card (by rw [hPG_c, hN60]; decide))
            (hnot_orb_le PG hPG_le)
            (not_orb_card (by rw [hQG_c, hRG_c]; exact hqr))
            (not_orb_card (by rw [hQG_c, hN60]; exact hq_lt60.ne))
            (hnot_orb_le QG hQG_le)
            (not_orb_card (by rw [hRG_c, hN60]; exact hr_lt60.ne))
            (hnot_orb_le RG hRG_le)
            (not_orb_norm hX_ne_N)
        omega
      obtain ⟨Φ, hΦ_inj⟩ := mulAut_alternatingGroup_fin_five_toPerm_injective
      let ψ : G →* Equiv.Perm (Fin 5) :=
        (Φ.comp (MulAut.congr e).toMonoidHom).comp (MulAut.conjNormal (H := N))
      have hconj_inj : Function.Injective (MulAut.conjNormal (H := N)) := by
        rw [← MonoidHom.ker_eq_bot_iff, MulAut.ker_conjNormal N, hcent_bot]
      have hψ_inj : Function.Injective ψ :=
        hΦ_inj.comp ((MulAut.congr e).injective.comp hconj_inj)
      have hG_dvd : Nat.card G ∣ 120 := by
        have h := Subgroup.card_dvd_of_injective ψ hψ_inj
        rwa [Nat.card_perm, Nat.card_fin] at h
      have hG_eq : Nat.card G = Nat.card (G ⧸ N) * 60 := by
        rw [← hN60]
        exact Subgroup.card_eq_card_quotient_mul_card_subgroup N
      have hq_dvd2 : Nat.card (G ⧸ N) ∣ 2 := by
        rw [hG_eq] at hG_dvd
        exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 60)).mp hG_dvd
      have hq_eq2 : Nat.card (G ⧸ N) = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp hq_dvd2).resolve_left hq_prime.ne_one
      have hG_120 : Nat.card G = 120 := by rw [hG_eq, hq_eq2]
      have _ := Fintype.ofFinite G
      have hbij : Function.Bijective ψ :=
        (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG_120,
            Nat.card_perm, Nat.card_fin]; decide⟩
      let eS5 : G ≃* Equiv.Perm (Fin 5) := MulEquiv.ofBijective ψ hbij
      have h6 := Group.nonSelfNormalizingClassCount_congr eS5 ▸
        perm_fin_five_six_le_nonSelfNormalizingClassCount
      omega
    · exact subcase_odd_p hp hr hpq hqr.symm hpr rfl hNcard hP₁_in hPG_in hQG_in hRG_in
        hP₁_c hPG_c hQG_c hRG_c
    · exact subcase_odd_p hp hq hpr hqr hpq rfl (by rw [hNcard]; ring)
        hP₁_in hPG_in hRG_in hQG_in hP₁_c hPG_c hRG_c hQG_c

/-! ### 4. Finite Nonabelian Simple Groups outside $\mathcal{D}_5$ -/

private lemma two_le_padicValNat_two_of_isNonabelianSimple {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] : 2 ≤ padicValNat 2 (Nat.card G) := by
  have hdvd : 2 ∣ Nat.card G := Group.IsNonabelianSimple.two_dvd_natCard G
  have hne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hge1 : 1 ≤ padicValNat 2 (Nat.card G) := by
    rw [padicValNat_eq_factorization Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hne hdvd
  by_contra hlt
  have hv1 : padicValNat 2 (Nat.card G) = 1 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hPc : Nat.card (P : Subgroup G) = 2 := by
    rw [P.card_eq_multiplicity, ← padicValNat_eq_factorization Nat.prime_two, hv1, pow_one]
  have hPcyc : IsCyclic P := isCyclic_of_prime_card (by simpa using hPc)
  have hpNil : Group.IsPNilpotent 2 G :=
    Group.isPNilpotent_two_of_isCyclic_sylow ⟨P, hPcyc⟩
  obtain ⟨K, hK_norm, hK_pi, hK_comp⟩ :=
    (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow Nat.prime_two).mp hpNil
  rcases Subgroup.Normal.eq_bot_or_eq_top K with hbot | htop
  · have hmul := (hK_comp P).card_mul_card
    rw [hbot, Subgroup.card_bot, one_mul, hPc] at hmul
    have : Fact (Nat.card G).Prime := ⟨hmul ▸ Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card rfl
    exact Group.IsNonabelianSimple.not_isMulCommutative (G := G) inferInstance
  · rw [htop] at hK_pi
    have hG_pi : IsPiGroup ({2}ᶜ : Set ℕ) G := hK_pi.of_equiv Subgroup.topEquiv
    exact (isPiGroup_iff_prime_dvd_card.mp hG_pi) 2 Nat.prime_two hdvd rfl

/-- Every finite nonabelian simple group `G` not isomorphic to `alternatingGroup (Fin 5)` has
at least `6` conjugacy classes of nontrivial non-self-normalizing subgroups. -/
theorem lemma_Simple {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G]
    (hA5 : ¬ Nonempty (G ≃* alternatingGroup (Fin 5))) :
    6 ≤ Group.nonSelfNormalizingClassCount G := by
  by_contra hlt
  have hD : Group.nonSelfNormalizingClassCount G ≤ 5 := by omega
  have hsylow := isNonabelianSimple_sum_sylow_bounds_le_nonSelfNormalizingClassCount (G := G)
  let S := (Nat.card G).primeFactors
  let f : ℕ → ℕ := fun a ↦ if a ≤ 2 then a else a - 1
  let g : ℕ → ℕ := fun p ↦ f (padicValNat p (Nat.card G))
  have hsum_le5 : ∑ x ∈ S, g x ≤ 5 := hsylow.trans hD
  have hGne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h2_mem : 2 ∈ S :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Group.IsNonabelianSimple.two_dvd_natCard G, hGne⟩
  have h2_val : 2 ≤ padicValNat 2 (Nat.card G) := two_le_padicValNat_two_of_isNonabelianSimple
  have h2_term : 2 ≤ g 2 := by
    dsimp [g, f]; split_ifs <;> omega
  have h_pos_term : ∀ p ∈ S, 1 ≤ g p := fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hv : 1 ≤ padicValNat p (Nat.card G) := by
      rw [padicValNat_eq_factorization hp_prime]
      exact hp_prime.factorization_pos_of_dvd hGne (Nat.dvd_of_mem_primeFactors hp)
    dsimp [g, f]; split_ifs <;> omega
  have hsplit := Finset.add_sum_erase S g h2_mem
  have herase_le : (S.erase 2).card ≤ ∑ x ∈ S.erase 2, g x := by
    calc (S.erase 2).card = ∑ _ ∈ S.erase 2, 1 := by simp
      _ ≤ ∑ x ∈ S.erase 2, g x :=
        Finset.sum_le_sum fun p hp ↦ h_pos_term p (Finset.mem_of_mem_erase hp)
  have hS_le4 : S.card ≤ 4 := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨2, h2_mem⟩
    have hcard_er : (S.erase 2).card + 1 = S.card := by
      rw [Finset.card_erase_of_mem h2_mem]
      omega
    omega
  have hS_ge3 : 3 ≤ S.card := by
    by_contra hle2
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨2, h2_mem⟩
    have h12 : S.card = 1 ∨ S.card = 2 := by omega
    rcases h12 with h1 | h2
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ S := hp_eq ▸ Finset.mem_singleton_self p
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have : Fact p.Prime := ⟨hp_prime⟩
      have hprod : Nat.card G = ∏ ℓ ∈ S, ℓ ^ (Nat.card G).factorization ℓ :=
        Nat.prod_primeFactors_pow_factorization hGne
      have hG_pow : Nat.card G = p ^ (Nat.card G).factorization p := by
        simpa [hp_eq] using hprod
      have : Group.IsNilpotent G := (IsPGroup.of_card hG_pow).isNilpotent
      exact Group.IsNonabelianSimple.not_isSolvable (T := G) inferInstance
    · obtain ⟨p, q, hpq, hp_eq⟩ := Finset.card_eq_two.mp h2
      have hp_mem : p ∈ S := hp_eq ▸ by simp
      have hq_mem : q ∈ S := hp_eq ▸ by simp
      have hG_pq : Nat.card G =
          p ^ (Nat.card G).factorization p * q ^ (Nat.card G).factorization q := by
        have hprod : Nat.card G = ∏ ℓ ∈ S, ℓ ^ (Nat.card G).factorization ℓ :=
          Nat.prod_primeFactors_pow_factorization hGne
        rwa [hp_eq, Finset.prod_pair hpq] at hprod
      exact Group.IsNonabelianSimple.not_isSolvable (T := G)
        (TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow
          (Nat.prime_of_mem_primeFactors hp_mem) (Nat.prime_of_mem_primeFactors hq_mem) hG_pq)
  have h34 : S.card = 3 ∨ S.card = 4 := by omega
  rcases h34 with h3 | h4
  · rcases Group.IsNonabelianSimple.eq_three_prime_of_primeFactors_card_eq_three h3 with
      h | h | h | h | h | h | h | h
    · exact hA5 h
    · obtain ⟨e⟩ := h
      have h6 := Group.nonSelfNormalizingClassCount_congr e ▸
        alternatingGroup_fin_six_six_le_nonSelfNormalizingClassCount
      omega
    · obtain ⟨e⟩ := h
      have h6 := Group.nonSelfNormalizingClassCount_congr e ▸
        six_le_nonSelfNormalizingClassCount_psl2_zmod_seven
      omega
    · obtain ⟨e⟩ := h
      have h6 := Group.nonSelfNormalizingClassCount_congr e ▸
        six_le_nonSelfNormalizingClassCount_psl2_gf8
      omega
    · obtain ⟨e⟩ := h
      have : Fact (Nat.Prime 17) := ⟨by decide⟩
      have hc : Nat.card G = 2448 := by
        rw [Nat.card_congr e.toEquiv,
          Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod 17]; decide
      have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
        (G := G) (by simp [hc])
      omega
    · obtain ⟨e⟩ := h
      have hc : Nat.card G = 5616 := by
        rw [Nat.card_congr e.toEquiv,
          Matrix.ProjectiveSpecialLinearGroup.natCard_fin_three_zmod_three]
      have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
        (G := G) (by simp [hc])
      omega
    · obtain ⟨e⟩ := h
      have hc : Nat.card G = 6048 := by
        rw [Nat.card_congr e.toEquiv, Group.IsNonabelianSimple.natCard_twistedA_two_three]
      have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
        (G := G) (by simp [hc])
      omega
    · obtain ⟨e⟩ := h
      have hc : Nat.card G = 25920 := by
        rw [Nat.card_congr e.toEquiv, Group.IsNonabelianSimple.natCard_twistedA_three_two]
      have h6 := six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
        (G := G) (by simp [hc])
      omega
  · have hcard_er : (S.erase 2).card = 3 := by
      rw [Finset.card_erase_of_mem h2_mem, h4]
    have h2_term_eq : g 2 = 2 := by omega
    have h2_val_cases : padicValNat 2 (Nat.card G) = 2 ∨ padicValNat 2 (Nat.card G) = 3 := by
      dsimp [g, f] at h2_term_eq
      split_ifs at h2_term_eq <;> omega
    have hn16 : ¬ 16 ∣ Nat.card G := by
      intro h16
      have h4_le : 4 ≤ padicValNat 2 (Nat.card G) := by
        have h' : 2 ^ 4 ∣ Nat.card G := by simpa using h16
        rw [padicValNat_eq_factorization Nat.prime_two]
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hGne).mp h'
      omega
    have hodd_term_eq : ∀ ℓ ∈ S.erase 2, g ℓ = 1 := by
      intro ℓ hℓ
      have hsum_er : ∑ x ∈ S.erase 2, g x = 3 := by omega
      by_contra hne
      have hge2 : 2 ≤ g ℓ := by
        have := h_pos_term ℓ (Finset.mem_of_mem_erase hℓ)
        omega
      have hsplit2 := Finset.add_sum_erase (S.erase 2) g hℓ
      have her2 : ((S.erase 2).erase ℓ).card ≤ ∑ x ∈ (S.erase 2).erase ℓ, g x := by
        calc ((S.erase 2).erase ℓ).card = ∑ _ ∈ (S.erase 2).erase ℓ, 1 := by simp
          _ ≤ ∑ x ∈ (S.erase 2).erase ℓ, g x :=
            Finset.sum_le_sum fun p hp ↦
              h_pos_term p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      have hcard_er2 : ((S.erase 2).erase ℓ).card = 2 := by
        rw [Finset.card_erase_of_mem hℓ, hcard_er]
      omega
    have hodd_val_eq : ∀ ℓ ∈ S.erase 2, padicValNat ℓ (Nat.card G) = 1 := fun ℓ hℓ ↦ by
      have ht := hodd_term_eq ℓ hℓ
      dsimp [g, f] at ht
      split_ifs at ht <;> omega
    have hodd_sq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ Nat.card G := fun ℓ hℓ hℓ2 hd ↦ by
      have hℓ_dvd : ℓ ∣ Nat.card G := (dvd_pow_self ℓ (by decide)).trans hd
      have hℓ_mem : ℓ ∈ S.erase 2 :=
        Finset.mem_erase.mpr ⟨hℓ2, Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_dvd, hGne⟩⟩
      have h2le : 2 ≤ padicValNat ℓ (Nat.card G) := by
        rw [padicValNat_eq_factorization hℓ]
        exact (hℓ.pow_dvd_iff_le_factorization hGne).mp hd
      have hv1 := hodd_val_eq ℓ hℓ_mem
      omega
    obtain ⟨p, hp_fact, hp11, ⟨e⟩⟩ :=
      Group.IsNonabelianSimple.exists_psl2_prime_of_primeFactors_card_eq_four_of_not_sixteen_dvd
        h4 hn16 hodd_sq
    have : Fact (Nat.Prime p) := hp_fact
    have hp_prime : p.Prime := hp_fact.out
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
    let u : ℕ := (p - 1) / 2
    have hp_eq : p = 2 * u + 1 := by omega
    have hu5 : 5 ≤ u := by omega
    have hgcd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left ⟨u, by omega⟩
    have hsq : p ^ 2 - 1 = 2 * (2 * u * (u + 1)) := by rw [hp_eq]; ring_nf; omega
    have hG_psl : Nat.card G = p * (2 * u * (u + 1)) := by
      rw [Nat.card_congr e.toEquiv,
        Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod p, hgcd, hsq, ← mul_assoc,
        mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have hp_mem : p ∈ S :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, by rw [hG_psl]; exact dvd_mul_right _ _, hGne⟩
    have h3_dvd : 3 ∣ Nat.card G := by
      rw [hG_psl]
      have hp_mod3 : p % 3 ≠ 0 := fun h ↦ by
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
        have := (Nat.dvd_prime hp_prime).mp h3p |>.resolve_left (by decide)
        omega
      have hu_mod3 : u % 3 = 0 ∨ u % 3 = 2 := by omega
      rcases hu_mod3 with h0 | h2'
      · have h3u : 3 ∣ u := Nat.dvd_of_mod_eq_zero h0
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3u 2) (u + 1)) p
      · have h3u1 : 3 ∣ u + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3u1 _) p
    have h3_mem : 3 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hGne⟩
    let T : Finset ℕ := ((S.erase 2).erase 3).erase p
    have h3_in1 : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
    have hp_in2 : p ∈ (S.erase 2).erase 3 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hp_mem⟩⟩
    have hT_card : T.card = 1 := by
      rw [Finset.card_erase_of_mem hp_in2, Finset.card_erase_of_mem h3_in1, hcard_er]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hT_card
    have hq_mem_T : q ∈ T := hq_eq ▸ Finset.mem_singleton_self q
    have hqp : q ≠ p := (Finset.mem_erase.mp hq_mem_T).1
    have hq_in2 : q ∈ (S.erase 2).erase 3 := (Finset.mem_erase.mp hq_mem_T).2
    have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq_in2).1
    have hq_in1 : q ∈ S.erase 2 := (Finset.mem_erase.mp hq_in2).2
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq_in1).1
    have hq_mem : q ∈ S := (Finset.mem_erase.mp hq_in1).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hS_eq : S = {2, 3, p, q} := by
      have h1 : (S.erase 2).erase 3 = insert p {q} := by
        rw [← hq_eq]
        exact (Finset.insert_erase hp_in2).symm
      have h2 : S.erase 2 = insert 3 (insert p {q}) := by
        rw [← h1]
        exact (Finset.insert_erase h3_in1).symm
      rw [← Finset.insert_erase h2_mem, h2]
    have hprod_eq : Nat.card G = 2 ^ padicValNat 2 (Nat.card G) * 3 * p * q := by
      have hprod := Nat.prod_primeFactors_pow_factorization hGne
      change Nat.card G = ∏ ℓ ∈ S, ℓ ^ (Nat.card G).factorization ℓ at hprod
      have hv3 := hodd_val_eq 3 h3_in1
      have hvp := hodd_val_eq p (Finset.mem_erase.mpr ⟨by omega, hp_mem⟩)
      have hvq := hodd_val_eq q hq_in1
      rw [hS_eq, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hprod
      rw [← padicValNat_eq_factorization Nat.prime_two] at hprod
      rw [← padicValNat_eq_factorization Nat.prime_three, hv3, pow_one] at hprod
      rw [← padicValNat_eq_factorization hp_prime, hvp, pow_one] at hprod
      rw [← padicValNat_eq_factorization hq_prime, hvq, pow_one] at hprod
      simpa only [← mul_assoc] using hprod
    have hG_12_24 : Nat.card G = 12 * p * q ∨ Nat.card G = 24 * p * q := by
      rcases h2_val_cases with h2a | h2a
      · left; rw [hprod_eq, h2a]; ring
      · right; rw [hprod_eq, h2a]; ring
    have hu_eq : u * (u + 1) = 6 * q ∨ u * (u + 1) = 12 * q := by
      rcases hG_12_24 with h12 | h24
      · left
        have h' : p * (2 * (u * (u + 1))) = p * (2 * (6 * q)) := by
          calc p * (2 * (u * (u + 1))) = p * (2 * u * (u + 1)) := by ring
            _ = Nat.card G := hG_psl.symm
            _ = 12 * p * q := h12
            _ = p * (2 * (6 * q)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          (Nat.eq_of_mul_eq_mul_left hp_prime.pos h')
      · right
        have h' : p * (2 * (u * (u + 1))) = p * (2 * (12 * q)) := by
          calc p * (2 * (u * (u + 1))) = p * (2 * u * (u + 1)) := by ring
            _ = Nat.card G := hG_psl.symm
            _ = 24 * p * q := h24
            _ = p * (2 * (12 * q)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          (Nat.eq_of_mul_eq_mul_left hp_prime.pos h')
    have hq_dvd_u : q ∣ u * (u + 1) := by
      rcases hu_eq with h6 | h12 <;> [exact ⟨6, by linarith⟩; exact ⟨12, by linarith⟩]
    have hq_le : q ≤ u + 1 := by
      rcases hq_prime.dvd_mul.mp hq_dvd_u with hqu | hqu1
      · exact (Nat.le_of_dvd (by omega) hqu).trans (Nat.le_succ u)
      · exact Nat.le_of_dvd (by omega) hqu1
    have hu_le : u ≤ 12 := by
      have hmul_le : u * (u + 1) ≤ 12 * (u + 1) := by
        rcases hu_eq with h6 | h12
        · have : 6 * q ≤ 12 * (u + 1) := by nlinarith
          linarith
        · exact h12 ▸ Nat.mul_le_mul_left 12 hq_le
      exact Nat.le_of_mul_le_mul_right hmul_le (Nat.succ_pos u)
    interval_cases u
    · have hp11' : p = 11 := by omega
      subst hp11'
      have h6 := Group.nonSelfNormalizingClassCount_congr e ▸
        six_le_nonSelfNormalizingClassCount_psl2_zmod_eleven
      omega
    · have hp13' : p = 13 := by omega
      subst hp13'
      have h6 := Group.nonSelfNormalizingClassCount_congr e ▸
        six_le_nonSelfNormalizingClassCount_psl2_zmod_thirteen
      omega
    · rw [show 2 * 7 + 1 = 15 by decide] at hp_eq
      exact absurd (hp_eq ▸ hp_prime) (by decide)
    · rcases hu_eq with h6 | h12
      · have hq12 : q = 12 := by omega
        exact absurd (hq12 ▸ hq_prime) (by decide)
      · have hq6 : q = 6 := by omega
        exact absurd (hq6 ▸ hq_prime) (by decide)
    · rcases hu_eq with h6 | h12
      · have hq15 : q = 15 := by omega
        exact absurd (hq15 ▸ hq_prime) (by decide)
      · omega
    · rw [show 2 * 10 + 1 = 21 by decide] at hp_eq
      exact absurd (hp_eq ▸ hp_prime) (by decide)
    · have hp23' : p = 23 := by omega
      subst hp23'
      have h6 := Group.nonSelfNormalizingClassCount_congr e ▸
        six_le_nonSelfNormalizingClassCount_psl2_zmod_twentythree
      omega
    · rw [show 2 * 12 + 1 = 25 by decide] at hp_eq
      exact absurd (hp_eq ▸ hp_prime) (by decide)

end Papers.arxiv_2502_14480
