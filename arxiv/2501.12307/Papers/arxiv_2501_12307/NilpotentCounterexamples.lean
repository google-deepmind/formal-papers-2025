module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, Papi Ray,
   "Characterizing finite groups whose order supergraphs satisfy a connectivity condition",
   arXiv:2501.12307, https://arxiv.org/abs/2501.12307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity
public import PaperLib.GroupTheory.PowerGraph.OrderSupergraph
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Papers.arxiv_2501_12307.Nilpotent
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Counterexamples, Equivalences, and Witnesses for Theorem 2.5 and Theorem 2.6

This module provides compiling genuine-carrier counterexamples, structural equivalences, and
contrast benchmarks documenting the discrepancies in Theorem 2.5 and the proof of Theorem 2.6 of
Ramesh Prasad Panda and Papi Ray (`arXiv:2501.12307`):

1. **Cyclic order-`4` subgroup equivalence**: for any finite nilpotent group `G` and Sylow
   `2`-subgroup `P : Sylow 2 G`, the repaired condition (v) requiring two distinct cyclic
   subgroups of order `4` in `P` is equivalent to `4 ≤ {g : G | orderOf g = 4}.encard` and to
   `3 ≤ {g : G | orderOf g = 4}.encard`. When `Monoid.exponent P = 4`, uniqueness of a cyclic
   order-`4` subgroup in `P` is equivalent to `{g : G | orderOf g = 4}.encard = 2`.
2. **Counterexamples to the literal Theorem 2.5**: defines `LiteralThm25Condition`, capturing the
   literal wording of `main.tex` lines 277–288 (where condition (v) asks for a non-normal Sylow
   `2`-subgroup of exponent at least `4`), and exhibits both an abelian finite nilpotent
   counterexample `(Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)`
   (`|X_4| = 4`) and a non-abelian finite nilpotent counterexample
   `QuaternionGroup 2 × Multiplicative (ZMod 3)` (`|X_4| = 6`). Both satisfy
   `(Group.orderSupergraph G).IsCyclicallySeparable` while failing `LiteralThm25Condition G`.
3. **Contrast non-separable witness and three-prime witness**: shows that
   `DihedralGroup 4 × Multiplicative (ZMod 3)` (order `24`, `exp P_2 = 4`, unique cyclic subgroup
   of order `4`) has `¬ (Group.orderSupergraph _).IsCyclicallySeparable` while having `|X_2| = 5`
   and `|X_6| = 10` (refuting the `main.tex` line 373 claim `|X_2| = 1, |X_6| = 2`), and
   verifies cyclic separability for `Multiplicative (ZMod 30)`.
4. **Proof-step counterexamples**: records the order-formula errors in `main.tex` lines 295
   (`C_{25} × C_2`, `orderOf (a ^ 2 * b) = 50`), 303 (`C_9 × C_2`, `orderOf (a ^ 2 * b) = 18`
   adjacent to `a`), and 385 (`Equiv.Perm (Fin 4)` has `6` `4`-cycles rather than `4 - 1 = 3`).

## Main declarations

* `Papers.arxiv_2501_12307.LiteralThm25Condition`: literal statement of the seven-condition
  disjunction from `main.tex` lines 277–288.
* `Papers.arxiv_2501_12307.two_cyclic_four_subgroups_iff_four_le_encard_orderOf_four`,
  `Papers.arxiv_2501_12307.two_cyclic_four_subgroups_iff_three_le_encard_orderOf_four`,
  `Papers.arxiv_2501_12307.existsUnique_cyclic_four_subgroup_iff_encard_orderOf_four_eq_two`:
  equivalence between multiple cyclic order-`4` subgroups and `|X_4|` cardinality bounds.
* `Papers.arxiv_2501_12307.not_literalThm25_iff_zmod_four_prod_two_prod_three` and
  `Papers.arxiv_2501_12307.not_literalThm25_iff_quaternionTwo_prod_zmodThree`: abelian and
  non-abelian counterexamples refuting literal Theorem 2.5.
* `Papers.arxiv_2501_12307.not_isCyclicallySeparable_dihedralFour_prod_zmodThree`: non-separable
  contrast witness `D_8 × C_3` with `|X_2| = 5`, `|X_6| = 10`, `|X_4| = 2`.
* `Papers.arxiv_2501_12307.orderOf_a_sq_mul_b_zmod25_prod_zmod2`,
  `Papers.arxiv_2501_12307.orderOf_a_sq_mul_b_zmod9_prod_zmod2`,
  `Papers.arxiv_2501_12307.encard_four_cycles_perm_fin_four`: proof-step counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2501.12307v2`, Theorem 2.5 condition (v) at
  line 284, Subcase 2 size claim at line 373, proof steps at lines 295 and 303, and Theorem 2.6
  cycle-count formula at line 385): all counterexamples and benchmarks in this module.

## Formalization notes

* Formalizes the compiling witnesses supporting the notes in `README.md`
  (`## Formalization Notes`), `Papers/arxiv_2501_12307/Nilpotent.lean`, and
  `Papers/arxiv_2501_12307/PrimePowerAndSymmetric.lean`.
-/

public section

namespace Papers.arxiv_2501_12307

/-! ### 1. Literal Statement of Theorem 2.5 and General Obstruction Helpers -/

/-- Literal form of the arithmetic/Sylow condition of Theorem 2.5 (`main.tex`, lines 277–288),
including the unedited condition (v) requiring a non-normal Sylow `2`-subgroup of exponent at
least `4`. -/
def LiteralThm25Condition (G : Type*) [Group G] : Prop :=
  3 ≤ (Nat.card G).primeFactors.card ∨
    ((Nat.card G).primeFactors.card = 2 ∧
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ q ∧ q < p ∧ p * q ∣ Nat.card G) ∨
        (∃ p q : ℕ, p.Prime ∧ 5 ≤ p ∧ (q = 2 ∨ q = 3) ∧
          (∃ P : Sylow p G, (P : Subgroup G) ≠ ⊥ ∧ p ^ 2 ≤ Monoid.exponent P) ∧
          (∃ Q : Sylow q G, (Q : Subgroup G) ≠ ⊥)) ∨
        (∃ p q : ℕ, p.Prime ∧ 5 ≤ p ∧ (q = 2 ∨ q = 3) ∧
          (∃ P : Sylow p G, (P : Subgroup G) ≠ ⊥ ∧ Monoid.exponent P = p) ∧
          (∃ Q : Sylow q G,
            (Q : Subgroup G) ≠ ⊥ ∧ (Nat.card Q ≠ q ∨ ¬ (Q : Subgroup G).Normal))) ∨
        ((∃ P : Sylow 2 G,
            (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 2 ∨ ¬ (P : Subgroup G).Normal)) ∧
          (∃ Q : Sylow 3 G,
            (Q : Subgroup G) ≠ ⊥ ∧ (Nat.card Q ≠ 3 ∨ ¬ (Q : Subgroup G).Normal))) ∨
        ((∃ P : Sylow 2 G,
            (P : Subgroup G) ≠ ⊥ ∧ 4 ≤ Monoid.exponent P ∧ ¬ (P : Subgroup G).Normal) ∧
          (∃ Q : Sylow 3 G, (Q : Subgroup G) ≠ ⊥)) ∨
        ((∃ P : Sylow 2 G, (P : Subgroup G) ≠ ⊥ ∧ 8 ≤ Monoid.exponent P) ∧
          (∃ Q : Sylow 3 G, (Q : Subgroup G) ≠ ⊥)) ∨
        ((∃ P : Sylow 3 G, (P : Subgroup G) ≠ ⊥ ∧ 9 ≤ Monoid.exponent P) ∧
          (∃ Q : Sylow 2 G, (Q : Subgroup G) ≠ ⊥))))

/-- Definitional unfolding of `LiteralThm25Condition`. -/
theorem literalThm25Condition_def {G : Type*} [Group G] :
    LiteralThm25Condition G ↔
      3 ≤ (Nat.card G).primeFactors.card ∨
        ((Nat.card G).primeFactors.card = 2 ∧
          ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ q ∧ q < p ∧ p * q ∣ Nat.card G) ∨
            (∃ p q : ℕ, p.Prime ∧ 5 ≤ p ∧ (q = 2 ∨ q = 3) ∧
              (∃ P : Sylow p G, (P : Subgroup G) ≠ ⊥ ∧ p ^ 2 ≤ Monoid.exponent P) ∧
              (∃ Q : Sylow q G, (Q : Subgroup G) ≠ ⊥)) ∨
            (∃ p q : ℕ, p.Prime ∧ 5 ≤ p ∧ (q = 2 ∨ q = 3) ∧
              (∃ P : Sylow p G, (P : Subgroup G) ≠ ⊥ ∧ Monoid.exponent P = p) ∧
              (∃ Q : Sylow q G,
                (Q : Subgroup G) ≠ ⊥ ∧ (Nat.card Q ≠ q ∨ ¬ (Q : Subgroup G).Normal))) ∨
            ((∃ P : Sylow 2 G,
                (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ 2 ∨ ¬ (P : Subgroup G).Normal)) ∧
              (∃ Q : Sylow 3 G,
                (Q : Subgroup G) ≠ ⊥ ∧ (Nat.card Q ≠ 3 ∨ ¬ (Q : Subgroup G).Normal))) ∨
            ((∃ P : Sylow 2 G,
                (P : Subgroup G) ≠ ⊥ ∧ 4 ≤ Monoid.exponent P ∧ ¬ (P : Subgroup G).Normal) ∧
              (∃ Q : Sylow 3 G, (Q : Subgroup G) ≠ ⊥)) ∨
            ((∃ P : Sylow 2 G, (P : Subgroup G) ≠ ⊥ ∧ 8 ≤ Monoid.exponent P) ∧
              (∃ Q : Sylow 3 G, (Q : Subgroup G) ≠ ⊥)) ∨
            ((∃ P : Sylow 3 G, (P : Subgroup G) ≠ ⊥ ∧ 9 ≤ Monoid.exponent P) ∧
              (∃ Q : Sylow 2 G, (Q : Subgroup G) ≠ ⊥)))) :=
  Iff.rfl

private lemma normal_sylow_of_nilpotent {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  exact inferInstance

private lemma primeFactors_twentyFour : (24 : ℕ).primeFactors = {2, 3} := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors]
  rfl

private lemma sylow_three_card_of_card_twentyFour {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 24) (Q : Sylow 3 G) : Nat.card Q = 3 := by
  have hfac : (24 : ℕ).factorization 3 = 1 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 from rfl,
      Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  rw [Q.card_eq_multiplicity, hcard, hfac, pow_one]

private lemma not_literalThm25Condition_of_card_24_exp_le_four
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (hcard : Nat.card G = 24) (hexp : ∀ P : Sylow 2 G, Monoid.exponent P ≤ 4) :
    ¬ LiteralThm25Condition G := by
  have hpf : (Nat.card G).primeFactors = {2, 3} := hcard ▸ primeFactors_twentyFour
  rintro (h3 | ⟨-, h1 | h2 | h3' | h4 | h5 | h6 | h7⟩)
  · rw [hpf] at h3; revert h3; decide
  · obtain ⟨p, q, hp, -, hq5, hqp, hpq⟩ := h1
    have hmem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p q).trans hpq, by omega⟩
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · obtain ⟨p, _, hp, hp5, -, ⟨P, hPbot, -⟩, -⟩ := h2
    have hpdvd : p ∣ Nat.card G := by
      have : Fact p.Prime := ⟨hp⟩
      by_contra hnd
      have h1 : Nat.card P = 1 := by
        rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      exact hPbot (Subgroup.eq_bot_of_card_eq _ h1)
    have hmem : p ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · obtain ⟨p, _, hp, hp5, -, ⟨P, hPbot, -⟩, -⟩ := h3'
    have hpdvd : p ∣ Nat.card G := by
      have : Fact p.Prime := ⟨hp⟩
      by_contra hnd
      have h1 : Nat.card P = 1 := by
        rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      exact hPbot (Subgroup.eq_bot_of_card_eq _ h1)
    have hmem : p ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · obtain ⟨-, Q, -, hQ⟩ := h4
    exact hQ.elim (fun hne ↦ hne (sylow_three_card_of_card_twentyFour hcard Q))
      fun hnn ↦ hnn (normal_sylow_of_nilpotent Nat.prime_three Q)
  · obtain ⟨⟨P, -, -, hnn⟩, -⟩ := h5
    exact hnn (normal_sylow_of_nilpotent Nat.prime_two P)
  · obtain ⟨⟨P, -, h8⟩, -⟩ := h6
    have := hexp P
    omega
  · obtain ⟨⟨Q, -, h9⟩, -⟩ := h7
    have hQcard : Nat.card Q = 3 := sylow_three_card_of_card_twentyFour hcard Q
    have hexp_dvd : Monoid.exponent Q ∣ Nat.card Q :=
      Monoid.exponent_dvd.mpr fun x ↦ orderOf_dvd_natCard x
    rw [hQcard] at hexp_dvd
    have hle : Monoid.exponent Q ≤ 3 := Nat.le_of_dvd (by decide) hexp_dvd
    omega

private lemma exponent_sylow_two_le_four_of_pow_four {H : Type*} [Group H]
    (hpow : ∀ y : H, y ^ 4 = 1) (P : Sylow 2 (H × Multiplicative (ZMod 3))) :
    Monoid.exponent P ≤ 4 := by
  have hdvd : Monoid.exponent P ∣ 4 := by
    refine Monoid.exponent_dvd.mpr fun x ↦ ?_
    rcases x with ⟨⟨y, c⟩, hxP⟩
    obtain ⟨k, hk⟩ := P.isPGroup.exists_orderOf_eq_pow ⟨(y, c), hxP⟩
    rw [← Subgroup.orderOf_coe, Prod.orderOf] at hk
    have hc_dvd1 : orderOf c ∣ 2 ^ k := (Nat.dvd_lcm_right (orderOf y) (orderOf c)).trans hk.dvd
    have hc_dvd2 : orderOf c ∣ 3 := (orderOf_dvd_natCard c).trans
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    have hcop : Nat.Coprime (2 ^ k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
    have hc1 : c = 1 :=
      orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hc_dvd1 hc_dvd2))
    rw [← Subgroup.orderOf_coe, Subgroup.coe_mk, hc1, Prod.orderOf, orderOf_one, Nat.lcm_one_right]
    exact orderOf_dvd_iff_pow_eq_one.mpr (hpow y)
  exact Nat.le_of_dvd (by decide) hdvd

/-! ### 2. Equivalence of Multiple Cyclic Order-`4` Subgroups and `|X_4|` Thresholds -/

private lemma mem_sylow_two_of_orderOf_eq_four {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (P : Sylow 2 G) {g : G} (hg : orderOf g = 4) :
    g ∈ (P : Subgroup G) := by
  let _ : Unique (Sylow 2 G) :=
    P.unique_of_normal (normal_sylow_of_nilpotent Nat.prime_two P)
  obtain ⟨P', hle⟩ := (IsPGroup.of_card (p := 2) (n := 2) (G := Subgroup.zpowers g)
    (by rw [Nat.card_zpowers, hg]; rfl)).exists_le_sylow
  exact Subsingleton.elim P' P ▸ hle (Subgroup.mem_zpowers g)

private lemma encard_orderOf_four_in_cyclic_four {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hc : Nat.card H = 4) :
    {x : H | orderOf x = 4}.encard = 2 := by
  classical
  let _ := Fintype.ofFinite H
  let T : Finset H := Finset.univ.filter fun x : H ↦ orderOf x = 4
  have hTcard : T.card = 2 :=
    (IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, hc])).trans (by decide)
  have hset : {x : H | orderOf x = 4} = (T : Set H) := by
    ext x; simp [T]
  rw [hset, Set.encard_coe_eq_coe_finsetCard, hTcard]
  rfl

/-- In a finite nilpotent group `G` with Sylow `2`-subgroup `P`, the existence of two distinct
cyclic subgroups of order `4` in `P` is equivalent to `4 ≤ {g : G | orderOf g = 4}.encard`. -/
theorem two_cyclic_four_subgroups_iff_four_le_encard_orderOf_four
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] (P : Sylow 2 G) :
    (∃ C₁ C₂ : Subgroup P,
        C₁ ≠ C₂ ∧ IsCyclic C₁ ∧ IsCyclic C₂ ∧ Nat.card C₁ = 4 ∧ Nat.card C₂ = 4) ↔
      4 ≤ {g : G | orderOf g = 4}.encard := by
  classical
  constructor
  · rintro ⟨C₁, C₂, hne, hc₁, hc₂, hn₁, hn₂⟩
    let _ := Fintype.ofFinite C₁
    let _ := Fintype.ofFinite C₂
    let T₁ : Finset C₁ := Finset.univ.filter fun u : C₁ ↦ orderOf u = 4
    let T₂ : Finset C₂ := Finset.univ.filter fun v : C₂ ↦ orderOf v = 4
    have hT₁_card : T₁.card = 2 :=
      (@IsCyclic.card_orderOf_eq_totient C₁ _ hc₁ _ 4
        (by rw [← Nat.card_eq_fintype_card, hn₁])).trans (by decide)
    have hT₂_card : T₂.card = 2 :=
      (@IsCyclic.card_orderOf_eq_totient C₂ _ hc₂ _ 4
        (by rw [← Nat.card_eq_fintype_card, hn₂])).trans (by decide)
    let f₁ : C₁ → G := fun u ↦ u.1.1
    let f₂ : C₂ → G := fun v ↦ v.1.1
    have hf₁ : Function.Injective f₁ := Subtype.val_injective.comp Subtype.val_injective
    have hf₂ : Function.Injective f₂ := Subtype.val_injective.comp Subtype.val_injective
    let A₁ : Set G := f₁ '' (T₁ : Set C₁)
    let A₂ : Set G := f₂ '' (T₂ : Set C₂)
    have hsub4 : A₁ ∪ A₂ ⊆ {g : G | orderOf g = 4} := by
      rintro _ (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact (Subgroup.orderOf_coe u.1).trans ((Subgroup.orderOf_coe u).trans
          (Finset.mem_filter.mp hu).2)
      · exact (Subgroup.orderOf_coe v.1).trans ((Subgroup.orderOf_coe v).trans
          (Finset.mem_filter.mp hv).2)
    have hdisj12 : Disjoint A₁ A₂ := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨u, hu, hu_eq⟩ ⟨v, _, hv_eq⟩
      have huvP : u.1 = v.1 := Subtype.val_injective (hu_eq.trans hv_eq.symm)
      have hx_ord : orderOf u.1 = 4 := (Subgroup.orderOf_coe u).trans (Finset.mem_filter.mp hu).2
      have heq₁ : Subgroup.zpowers u.1 = C₁ := Subgroup.eq_of_le_of_card_ge
        (Subgroup.zpowers_le.mpr u.2) (by rw [Nat.card_zpowers, hx_ord, hn₁])
      have heq₂ : Subgroup.zpowers u.1 = C₂ := Subgroup.eq_of_le_of_card_ge
        (Subgroup.zpowers_le.mpr (huvP ▸ v.2)) (by rw [Nat.card_zpowers, hx_ord, hn₂])
      exact hne (heq₁.symm.trans heq₂)
    have h4 : (A₁ ∪ A₂).encard = 4 := by
      rw [Set.encard_union_eq hdisj12, hf₁.encard_image, hf₂.encard_image,
        Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, hT₁_card, hT₂_card]
      rfl
    exact h4 ▸ Set.encard_le_encard hsub4
  · intro h4
    have hne1 : {g : G | orderOf g = 4}.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.encard_empty] at h4
      exact absurd h4 (by decide)
    obtain ⟨g₁, hg₁⟩ := hne1
    let x₁ : P := ⟨g₁, mem_sylow_two_of_orderOf_eq_four P hg₁⟩
    have hx₁ : orderOf x₁ = 4 := (Subgroup.orderOf_coe x₁).symm.trans hg₁
    let C₁ : Subgroup P := Subgroup.zpowers x₁
    have hC₁ : Nat.card C₁ = 4 := by rw [Nat.card_zpowers, hx₁]
    let f₁ : C₁ → G := fun u ↦ u.1.1
    have hf₁ : Function.Injective f₁ := Subtype.val_injective.comp Subtype.val_injective
    let A₁ : Set G := f₁ '' {u : C₁ | orderOf u = 4}
    have hA₁_card : A₁.encard = 2 := by
      rw [hf₁.encard_image, encard_orderOf_four_in_cyclic_four hC₁]
    have hex_not : ∃ g₂ : G, orderOf g₂ = 4 ∧ g₂ ∉ A₁ := by
      by_contra! hsub
      have hle : {g : G | orderOf g = 4}.encard ≤ A₁.encard := Set.encard_le_encard hsub
      rw [hA₁_card] at hle
      exact absurd (h4.trans hle) (by decide)
    obtain ⟨g₂, hg₂, hg₂A⟩ := hex_not
    let x₂ : P := ⟨g₂, mem_sylow_two_of_orderOf_eq_four P hg₂⟩
    have hx₂ : orderOf x₂ = 4 := (Subgroup.orderOf_coe x₂).symm.trans hg₂
    let C₂ : Subgroup P := Subgroup.zpowers x₂
    have hC₂ : Nat.card C₂ = 4 := by rw [Nat.card_zpowers, hx₂]
    refine ⟨C₁, C₂, fun heq ↦ hg₂A ?_, inferInstance, inferInstance, hC₁, hC₂⟩
    have hx₂C₁ : x₂ ∈ C₁ := heq ▸ Subgroup.mem_zpowers x₂
    exact ⟨⟨x₂, hx₂C₁⟩, (Subgroup.orderOf_coe ⟨x₂, hx₂C₁⟩).symm.trans hx₂, rfl⟩

/-- In a finite nilpotent group `G` with Sylow `2`-subgroup `P`, having two distinct cyclic
subgroups of order `4` in `P` is also equivalent to `3 ≤ {g : G | orderOf g = 4}.encard`. -/
theorem two_cyclic_four_subgroups_iff_three_le_encard_orderOf_four
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] (P : Sylow 2 G) :
    (∃ C₁ C₂ : Subgroup P,
        C₁ ≠ C₂ ∧ IsCyclic C₁ ∧ IsCyclic C₂ ∧ Nat.card C₁ = 4 ∧ Nat.card C₂ = 4) ↔
      3 ≤ {g : G | orderOf g = 4}.encard := by
  refine ⟨fun h ↦ (by decide : (3 : ℕ∞) ≤ 4).trans
      ((two_cyclic_four_subgroups_iff_four_le_encard_orderOf_four P).mp h), fun h3 ↦ ?_⟩
  have hne1 : {g : G | orderOf g = 4}.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.encard_empty] at h3
    exact absurd h3 (by decide)
  obtain ⟨g₁, hg₁⟩ := hne1
  let x₁ : P := ⟨g₁, mem_sylow_two_of_orderOf_eq_four P hg₁⟩
  have hx₁ : orderOf x₁ = 4 := (Subgroup.orderOf_coe x₁).symm.trans hg₁
  let C₁ : Subgroup P := Subgroup.zpowers x₁
  have hC₁ : Nat.card C₁ = 4 := by rw [Nat.card_zpowers, hx₁]
  let f₁ : C₁ → G := fun u ↦ u.1.1
  have hf₁ : Function.Injective f₁ := Subtype.val_injective.comp Subtype.val_injective
  let A₁ : Set G := f₁ '' {u : C₁ | orderOf u = 4}
  have hA₁_card : A₁.encard = 2 := by
    rw [hf₁.encard_image, encard_orderOf_four_in_cyclic_four hC₁]
  have hex_not : ∃ g₂ : G, orderOf g₂ = 4 ∧ g₂ ∉ A₁ := by
    by_contra! hsub
    have hle : {g : G | orderOf g = 4}.encard ≤ A₁.encard := Set.encard_le_encard hsub
    rw [hA₁_card] at hle
    exact absurd (h3.trans hle) (by decide)
  obtain ⟨g₂, hg₂, hg₂A⟩ := hex_not
  let x₂ : P := ⟨g₂, mem_sylow_two_of_orderOf_eq_four P hg₂⟩
  have hx₂ : orderOf x₂ = 4 := (Subgroup.orderOf_coe x₂).symm.trans hg₂
  let C₂ : Subgroup P := Subgroup.zpowers x₂
  have hC₂ : Nat.card C₂ = 4 := by rw [Nat.card_zpowers, hx₂]
  refine ⟨C₁, C₂, fun heq ↦ hg₂A ?_, inferInstance, inferInstance, hC₁, hC₂⟩
  have hx₂C₁ : x₂ ∈ C₁ := heq ▸ Subgroup.mem_zpowers x₂
  exact ⟨⟨x₂, hx₂C₁⟩, (Subgroup.orderOf_coe ⟨x₂, hx₂C₁⟩).symm.trans hx₂, rfl⟩

/-- When a Sylow `2`-subgroup `P` of a finite nilpotent group `G` has exponent `4`, `P` possesses a
unique cyclic subgroup of order `4` if and only if `G` has exactly two elements of order `4`. -/
theorem existsUnique_cyclic_four_subgroup_iff_encard_orderOf_four_eq_two
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] {P : Sylow 2 G}
    (hexp : Monoid.exponent P = 4) :
    (∃! C : Subgroup P, IsCyclic C ∧ Nat.card C = 4) ↔
      {g : G | orderOf g = 4}.encard = 2 := by
  classical
  have hex_elem : ∃ x₀ : P, orderOf x₀ = 4 := by
    by_contra! hno
    have hord2 : ∀ x : P, orderOf x ∣ 2 := fun x ↦ by
      obtain ⟨k, hk⟩ := P.isPGroup.exists_orderOf_eq_pow x
      have hxdvd : orderOf x ∣ 4 := hexp ▸ Monoid.order_dvd_exponent x
      have hk4 : 2 ^ k ∣ 2 ^ 2 := hk ▸ hxdvd
      have hk2 : k ≤ 2 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hk4
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [hk]; decide
      · rw [hk]; decide
      · exact (hno x (by simpa using hk)).elim
    have hexp2 : Monoid.exponent P ∣ 2 := Monoid.exponent_dvd.mpr hord2
    rw [hexp] at hexp2
    exact absurd hexp2 (by decide)
  obtain ⟨x₀, hx₀⟩ := hex_elem
  let C₀ : Subgroup P := Subgroup.zpowers x₀
  have hC₀ : IsCyclic C₀ ∧ Nat.card C₀ = 4 := ⟨inferInstance, by rw [Nat.card_zpowers, hx₀]⟩
  let f₀ : C₀ → G := fun u ↦ u.1.1
  have hf₀ : Function.Injective f₀ := Subtype.val_injective.comp Subtype.val_injective
  let A₀ : Set G := f₀ '' {u : C₀ | orderOf u = 4}
  have hA₀_sub : A₀ ⊆ {g : G | orderOf g = 4} := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Subgroup.orderOf_coe u.1).trans ((Subgroup.orderOf_coe u).trans hu)
  have hA₀_card : A₀.encard = 2 := by
    rw [hf₀.encard_image, encard_orderOf_four_in_cyclic_four hC₀.2]
  have htwo_le : 2 ≤ {g : G | orderOf g = 4}.encard := hA₀_card ▸ Set.encard_le_encard hA₀_sub
  constructor
  · rintro ⟨C, _, huniq⟩
    have hnot3 : ¬ (3 ≤ {g : G | orderOf g = 4}.encard) := by
      intro h3
      obtain ⟨C₁, C₂, hne, hc₁, hc₂, hn₁, hn₂⟩ :=
        (two_cyclic_four_subgroups_iff_three_le_encard_orderOf_four P).mpr h3
      exact hne ((huniq C₁ ⟨hc₁, hn₁⟩).trans (huniq C₂ ⟨hc₂, hn₂⟩).symm)
    rw [← (Set.toFinite {g : G | orderOf g = 4}).cast_ncard_eq] at htwo_le hnot3 ⊢
    have h2n : 2 ≤ {g : G | orderOf g = 4}.ncard := by exact_mod_cast htwo_le
    have hlt3 : {g : G | orderOf g = 4}.ncard < 3 := by
      by_contra! hge; exact hnot3 (by exact_mod_cast hge)
    have heq2 : {g : G | orderOf g = 4}.ncard = 2 := by omega
    rw [heq2]; rfl
  · intro heq2
    refine ⟨C₀, hC₀, fun C ⟨hcyc, hcard⟩ ↦ ?_⟩
    by_contra hne
    have h4 : 4 ≤ {g : G | orderOf g = 4}.encard :=
      (two_cyclic_four_subgroups_iff_four_le_encard_orderOf_four P).mp
        ⟨C, C₀, hne, hcyc, hC₀.1, hcard, hC₀.2⟩
    rw [heq2] at h4
    exact absurd h4 (by decide)

/-! ### 3. Counterexamples to Literal Theorem 2.5 (`C_4 × C_2 × C_3` and `Q_8 × C_3`) -/

private lemma card_abelian24 :
    Nat.card ((Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)) =
      24 := by
  rw [Nat.card_prod, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]

private lemma zmod2_eq_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod3_eq_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private lemma zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;>
    first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))

private lemma orderOf_zmod_four (x : Multiplicative (ZMod 4)) :
    orderOf x =
      if Multiplicative.toAdd x = 0 then 1
      else if Multiplicative.toAdd x = 2 then 2 else 4 := by
  rcases zmod4_eq_cases (Multiplicative.toAdd x) with hx | hx | hx | hx <;>
    have h : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  · rw [h, hx]; simp
  · rw [h, hx, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]; decide
  · have h2 : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1 := by
      change Multiplicative.ofAdd ((2 : ℕ) • (2 : ZMod 4)) = Multiplicative.ofAdd 0; decide
    have hne : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 :=
      fun h1 ↦ absurd (Multiplicative.ofAdd.injective h1) (by decide)
    rw [h, hx, orderOf_eq_prime (p := 2) h2 hne]; decide
  · have h3 : Multiplicative.ofAdd (3 : ZMod 4) = (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ := by
      change Multiplicative.ofAdd (3 : ZMod 4) = Multiplicative.ofAdd (-(1 : ZMod 4)); decide
    rw [h, hx, h3, orderOf_inv, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]; decide

private lemma orderOf_zmod_two (x : Multiplicative (ZMod 2)) :
    orderOf x = if Multiplicative.toAdd x = 0 then 1 else 2 := by
  rcases zmod2_eq_cases (Multiplicative.toAdd x) with hx | hx <;>
    have h : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  · rw [h, hx]; simp
  · rw [h, hx, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]; decide

private lemma orderOf_zmod_three (x : Multiplicative (ZMod 3)) :
    orderOf x = if Multiplicative.toAdd x = 0 then 1 else 3 := by
  rcases zmod3_eq_cases (Multiplicative.toAdd x) with hx | hx | hx <;>
    have h : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  · rw [h, hx]; simp
  · rw [h, hx, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]; decide
  · have h2 : (Multiplicative.ofAdd (2 : ZMod 3)) ^ 3 = 1 := by
      change Multiplicative.ofAdd ((3 : ℕ) • (2 : ZMod 3)) = Multiplicative.ofAdd 0; decide
    have hne : Multiplicative.ofAdd (2 : ZMod 3) ≠ 1 :=
      fun h1 ↦ absurd (Multiplicative.ofAdd.injective h1) (by decide)
    rw [h, hx, orderOf_eq_prime (p := 3) h2 hne]; decide

private lemma mult_eq_ofAdd_iff {α : Type*} (x : Multiplicative α) (y : α) :
    x = Multiplicative.ofAdd y ↔ Multiplicative.toAdd x = y :=
  Iff.rfl

private lemma orderOf_abelian24_eq_four_iff
    (g : (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)) :
    orderOf g = 4 ↔
      g = ((Multiplicative.ofAdd 1, 1), 1) ∨
      g = ((Multiplicative.ofAdd 3, 1), 1) ∨
      g = ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), 1) ∨
      g = ((Multiplicative.ofAdd 3, Multiplicative.ofAdd 1), 1) := by
  rcases g with ⟨⟨a, b⟩, c⟩
  rw [Prod.orderOf, Prod.orderOf]
  dsimp only
  rw [orderOf_zmod_four a, orderOf_zmod_two b, orderOf_zmod_three c]
  have ha : a = Multiplicative.ofAdd (Multiplicative.toAdd a) := rfl
  have hb : b = Multiplicative.ofAdd (Multiplicative.toAdd b) := rfl
  have hc : c = Multiplicative.ofAdd (Multiplicative.toAdd c) := rfl
  rcases zmod4_eq_cases (Multiplicative.toAdd a) with ha' | ha' | ha' | ha' <;>
    rcases zmod2_eq_cases (Multiplicative.toAdd b) with hb' | hb' <;>
    rcases zmod3_eq_cases (Multiplicative.toAdd c) with hc' | hc' | hc' <;>
    · rw [ha, hb, hc, ha', hb', hc']
      simp only [ofAdd_zero, toAdd_one, toAdd_ofAdd, Prod.mk.injEq,
        EmbeddingLike.apply_eq_iff_eq, ofAdd_eq_one]
      decide

/-- In `(C_4 × C_2) × C_3` (order `24`), there are exactly `4` elements of order `4`. -/
theorem encard_orderOf_four_zmod_four_prod_two_prod_three :
    {g : (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3) |
      orderOf g = 4}.encard = 4 := by
  let G := (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)
  let S : Finset G :=
    {((Multiplicative.ofAdd 1, 1), 1), ((Multiplicative.ofAdd 3, 1), 1),
      ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), 1),
      ((Multiplicative.ofAdd 3, Multiplicative.ofAdd 1), 1)}
  have hset : {g : G | orderOf g = 4} = (S : Set G) := by
    ext g
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    exact orderOf_abelian24_eq_four_iff g
  have hcard : S.card = 4 := by decide
  rw [hset, Set.encard_coe_eq_coe_finsetCard, hcard]
  rfl

/-- `(C_4 × C_2) × C_3` has a cyclically separable order supergraph. -/
theorem isCyclicallySeparable_zmod_four_prod_two_prod_three :
    (Group.orderSupergraph
      ((Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ×
        Multiplicative (ZMod 3))).IsCyclicallySeparable := by
  let G := (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)
  rw [isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff]
  refine Or.inr ⟨by rw [card_abelian24, primeFactors_twentyFour]; decide, ?_⟩
  right; right; right; right; left
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have h3_le : 3 ≤ {g : G | orderOf g = 4}.encard := by
    rw [encard_orderOf_four_zmod_four_prod_two_prod_three]; decide
  have hQ : (Q : Subgroup G) ≠ ⊥ := by
    intro hbot
    have hc : Nat.card Q = 1 := by rw [hbot, Subgroup.card_bot]
    rw [sylow_three_card_of_card_twentyFour card_abelian24 Q] at hc
    exact absurd hc (by decide)
  exact ⟨⟨P, (two_cyclic_four_subgroups_iff_three_le_encard_orderOf_four P).mpr h3_le⟩, ⟨Q, hQ⟩⟩

/-- `(C_4 × C_2) × C_3` fails `LiteralThm25Condition`. -/
theorem not_literalThm25Condition_zmod_four_prod_two_prod_three :
    ¬ LiteralThm25Condition
      ((Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)) := by
  refine not_literalThm25Condition_of_card_24_exp_le_four card_abelian24
    (exponent_sylow_two_le_four_of_pow_four fun ⟨a, b⟩ ↦ ?_)
  have ha : a = Multiplicative.ofAdd (Multiplicative.toAdd a) := rfl
  have hb : b = Multiplicative.ofAdd (Multiplicative.toAdd b) := rfl
  ext
  · change Multiplicative.ofAdd ((4 : ℕ) • Multiplicative.toAdd a) = Multiplicative.ofAdd 0
    rcases zmod4_eq_cases (Multiplicative.toAdd a) with h | h | h | h <;> rw [h] <;> decide
  · change Multiplicative.ofAdd ((4 : ℕ) • Multiplicative.toAdd b) = Multiplicative.ofAdd 0
    rcases zmod2_eq_cases (Multiplicative.toAdd b) with h | h <;> rw [h] <;> decide

/-- Abelian finite nilpotent counterexample (`(C_4 × C_2) × C_3`, order `24`) refuting the literal
equivalence of Theorem 2.5 (`main.tex`, line 284). -/
theorem not_literalThm25_iff_zmod_four_prod_two_prod_three :
    ¬ ((Group.orderSupergraph
          ((Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ×
            Multiplicative (ZMod 3))).IsCyclicallySeparable ↔
        LiteralThm25Condition
          ((Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3))) :=
  fun h ↦ not_literalThm25Condition_zmod_four_prod_two_prod_three
    (h.mp isCyclicallySeparable_zmod_four_prod_two_prod_three)

private lemma card_quat24 :
    Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 3)) = 24 := by
  rw [Nat.card_prod, QuaternionGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma isNilpotent_quat24 :
    Group.IsNilpotent (QuaternionGroup 2 × Multiplicative (ZMod 3)) := by
  have : Group.IsNilpotent (QuaternionGroup 2) :=
    (QuaternionGroup.isNilpotent_iff 2).mpr ⟨1, by decide⟩
  exact inferInstance

private lemma orderOf_quaternionTwo (q : QuaternionGroup 2) :
    orderOf q = match q with
      | .a 0 => 1
      | .a 1 => 4
      | .a 2 => 2
      | .a 3 => 4
      | .xa _ => 4 := by
  cases q with
  | xa i => simp [QuaternionGroup.orderOf_xa]
  | a i =>
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact (QuaternionGroup.orderOf_eq_two_iff (n := 2) (by decide)).mpr rfl
    · have h3 : QuaternionGroup.a (n := 2) 3 = (QuaternionGroup.a (n := 2) 1) ^ 3 := by
        rw [pow_three, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]
        rfl
      have ha1 : orderOf (QuaternionGroup.a (n := 2) 1) = 4 := by simp
      rw [h3, orderOf_pow, ha1]
      decide

private lemma orderOf_quat24_eq_four_iff (g : QuaternionGroup 2 × Multiplicative (ZMod 3)) :
    orderOf g = 4 ↔
      g = (QuaternionGroup.a 1, 1) ∨
      g = (QuaternionGroup.a 3, 1) ∨
      g = (QuaternionGroup.xa 0, 1) ∨
      g = (QuaternionGroup.xa 1, 1) ∨
      g = (QuaternionGroup.xa 2, 1) ∨
      g = (QuaternionGroup.xa 3, 1) := by
  rcases g with ⟨q, c⟩
  rw [Prod.orderOf]
  dsimp only
  rw [orderOf_quaternionTwo, orderOf_zmod_three c]
  have hc : c = Multiplicative.ofAdd (Multiplicative.toAdd c) := rfl
  cases q with
  | a i =>
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases zmod3_eq_cases (Multiplicative.toAdd c) with hc' | hc' | hc' <;>
      · rw [hc, hc']
        simp only [toAdd_ofAdd, ofAdd_zero, toAdd_one, Prod.mk.injEq, ofAdd_eq_one,
          QuaternionGroup.a.injEq, reduceCtorEq]
        decide
  | xa i =>
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases zmod3_eq_cases (Multiplicative.toAdd c) with hc' | hc' | hc' <;>
      · rw [hc, hc']
        simp only [toAdd_ofAdd, ofAdd_zero, toAdd_one, Prod.mk.injEq, ofAdd_eq_one,
          QuaternionGroup.xa.injEq, reduceCtorEq]
        decide

/-- In `QuaternionGroup 2 × Multiplicative (ZMod 3)` (order `24`), there are `6` elements of
order `4`. -/
theorem encard_orderOf_four_quaternionTwo_prod_zmodThree :
    {g : QuaternionGroup 2 × Multiplicative (ZMod 3) | orderOf g = 4}.encard = 6 := by
  let G := QuaternionGroup 2 × Multiplicative (ZMod 3)
  let S : Finset G :=
    {(QuaternionGroup.a 1, 1), (QuaternionGroup.a 3, 1), (QuaternionGroup.xa 0, 1),
      (QuaternionGroup.xa 1, 1), (QuaternionGroup.xa 2, 1), (QuaternionGroup.xa 3, 1)}
  have hset : {g : G | orderOf g = 4} = (S : Set G) := by
    ext g
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    exact orderOf_quat24_eq_four_iff g
  have hcard : S.card = 6 := by decide
  rw [hset, Set.encard_coe_eq_coe_finsetCard, hcard]
  rfl

/-- `QuaternionGroup 2 × Multiplicative (ZMod 3)` has a cyclically separable order supergraph. -/
theorem isCyclicallySeparable_quaternionTwo_prod_zmodThree :
    (Group.orderSupergraph
      (QuaternionGroup 2 × Multiplicative (ZMod 3))).IsCyclicallySeparable := by
  let G := QuaternionGroup 2 × Multiplicative (ZMod 3)
  have : Group.IsNilpotent G := isNilpotent_quat24
  rw [isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff]
  refine Or.inr ⟨by rw [card_quat24, primeFactors_twentyFour]; decide, ?_⟩
  right; right; right; right; left
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have h3_le : 3 ≤ {g : G | orderOf g = 4}.encard := by
    rw [encard_orderOf_four_quaternionTwo_prod_zmodThree]; decide
  have hQ : (Q : Subgroup G) ≠ ⊥ := by
    intro hbot
    have hc : Nat.card Q = 1 := by rw [hbot, Subgroup.card_bot]
    rw [sylow_three_card_of_card_twentyFour card_quat24 Q] at hc
    exact absurd hc (by decide)
  exact ⟨⟨P, (two_cyclic_four_subgroups_iff_three_le_encard_orderOf_four P).mpr h3_le⟩, ⟨Q, hQ⟩⟩

/-- `QuaternionGroup 2 × Multiplicative (ZMod 3)` fails `LiteralThm25Condition`. -/
theorem not_literalThm25Condition_quaternionTwo_prod_zmodThree :
    ¬ LiteralThm25Condition (QuaternionGroup 2 × Multiplicative (ZMod 3)) := by
  have : Group.IsNilpotent (QuaternionGroup 2 × Multiplicative (ZMod 3)) := isNilpotent_quat24
  refine not_literalThm25Condition_of_card_24_exp_le_four card_quat24
    (exponent_sylow_two_le_four_of_pow_four fun y ↦ ?_)
  rw [← TauCeti.exponent_quaternionGroup_two]
  exact Monoid.pow_exponent_eq_one y

/-- Non-abelian finite nilpotent counterexample (`Q_8 × C_3`, order `24`) refuting the literal
equivalence of Theorem 2.5 (`main.tex`, line 284). -/
theorem not_literalThm25_iff_quaternionTwo_prod_zmodThree :
    ¬ ((Group.orderSupergraph
          (QuaternionGroup 2 × Multiplicative (ZMod 3))).IsCyclicallySeparable ↔
        LiteralThm25Condition (QuaternionGroup 2 × Multiplicative (ZMod 3))) :=
  fun h ↦ not_literalThm25Condition_quaternionTwo_prod_zmodThree
    (h.mp isCyclicallySeparable_quaternionTwo_prod_zmodThree)

/-! ### 4. Contrast Non-Separable Witness (`D_8 × C_3`) and Three-Prime Witness (`C_{30}`) -/

private lemma card_dih24 :
    Nat.card (DihedralGroup 4 × Multiplicative (ZMod 3)) = 24 := by
  rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma isNilpotent_dih24 :
    Group.IsNilpotent (DihedralGroup 4 × Multiplicative (ZMod 3)) := by
  have : Group.IsNilpotent (DihedralGroup 4) :=
    (DihedralGroup.isNilpotent_iff 4).mpr ⟨2, by decide⟩
  exact inferInstance

private lemma orderOf_dihedralFour (d : DihedralGroup 4) :
    orderOf d = match d with
      | .r 0 => 1
      | .r 1 => 4
      | .r 2 => 2
      | .r 3 => 4
      | .sr _ => 2 := by
  cases d with
  | sr i => simp [DihedralGroup.orderOf_sr]
  | r i =>
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl
    · simp
    · have h4 : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := by rw [DihedralGroup.r_pow]; decide
      refine (orderOf_eq_iff (by decide)).mpr ⟨h4, fun m hm hpos ↦ ?_⟩
      interval_cases m <;> rw [DihedralGroup.r_pow, DihedralGroup.one_def] <;>
        intro h <;> exact absurd (DihedralGroup.r.inj h) (by decide)
    · have h2 : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by rw [DihedralGroup.r_pow]; decide
      have hne : DihedralGroup.r (2 : ZMod 4) ≠ 1 :=
        fun h ↦ absurd (DihedralGroup.r.inj h) (by decide)
      exact orderOf_eq_prime (p := 2) h2 hne
    · have h4 : (DihedralGroup.r (3 : ZMod 4)) ^ 4 = 1 := by rw [DihedralGroup.r_pow]; decide
      refine (orderOf_eq_iff (by decide)).mpr ⟨h4, fun m hm hpos ↦ ?_⟩
      interval_cases m <;> rw [DihedralGroup.r_pow, DihedralGroup.one_def] <;>
        intro h <;> exact absurd (DihedralGroup.r.inj h) (by decide)

private lemma orderOf_dih24_slices_iff (g : DihedralGroup 4 × Multiplicative (ZMod 3)) :
    (orderOf g = 4 ↔ g = (DihedralGroup.r 1, 1) ∨ g = (DihedralGroup.r 3, 1)) ∧
    (orderOf g = 2 ↔
      g = (DihedralGroup.r 2, 1) ∨
      g = (DihedralGroup.sr 0, 1) ∨ g = (DihedralGroup.sr 1, 1) ∨
      g = (DihedralGroup.sr 2, 1) ∨ g = (DihedralGroup.sr 3, 1)) ∧
    (orderOf g = 6 ↔
      g = (DihedralGroup.r 2, Multiplicative.ofAdd 1) ∨
      g = (DihedralGroup.r 2, Multiplicative.ofAdd 2) ∨
      g = (DihedralGroup.sr 0, Multiplicative.ofAdd 1) ∨
      g = (DihedralGroup.sr 0, Multiplicative.ofAdd 2) ∨
      g = (DihedralGroup.sr 1, Multiplicative.ofAdd 1) ∨
      g = (DihedralGroup.sr 1, Multiplicative.ofAdd 2) ∨
      g = (DihedralGroup.sr 2, Multiplicative.ofAdd 1) ∨
      g = (DihedralGroup.sr 2, Multiplicative.ofAdd 2) ∨
      g = (DihedralGroup.sr 3, Multiplicative.ofAdd 1) ∨
      g = (DihedralGroup.sr 3, Multiplicative.ofAdd 2)) := by
  rcases g with ⟨d, c⟩
  rw [Prod.orderOf]
  dsimp only
  rw [orderOf_dihedralFour, orderOf_zmod_three c]
  have hc : c = Multiplicative.ofAdd (Multiplicative.toAdd c) := rfl
  cases d with
  | r i =>
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases zmod3_eq_cases (Multiplicative.toAdd c) with hc' | hc' | hc' <;>
      · rw [hc, hc']
        simp only [toAdd_ofAdd, ofAdd_zero, toAdd_one, Prod.mk.injEq, ofAdd_eq_one,
          DihedralGroup.r.injEq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq]
        decide
  | sr i =>
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases zmod3_eq_cases (Multiplicative.toAdd c) with hc' | hc' | hc' <;>
      · rw [hc, hc']
        simp only [toAdd_ofAdd, ofAdd_zero, toAdd_one, Prod.mk.injEq, ofAdd_eq_one,
          DihedralGroup.sr.injEq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq]
        decide

/-- In `DihedralGroup 4 × Multiplicative (ZMod 3)`, there are `2` elements of order `4`, `5`
elements of order `2`, and `10` elements of order `6` (showing `|X_2| = 1, |X_6| = 2` at `main.tex`
line 373 does not hold in general). -/
theorem encard_order_slices_dihedralFour_prod_zmodThree :
    {g : DihedralGroup 4 × Multiplicative (ZMod 3) | orderOf g = 4}.encard = 2 ∧
      {g : DihedralGroup 4 × Multiplicative (ZMod 3) | orderOf g = 2}.encard = 5 ∧
      {g : DihedralGroup 4 × Multiplicative (ZMod 3) | orderOf g = 6}.encard = 10 := by
  let G := DihedralGroup 4 × Multiplicative (ZMod 3)
  let S4 : Finset G := {(DihedralGroup.r 1, 1), (DihedralGroup.r 3, 1)}
  let S2 : Finset G :=
    {(DihedralGroup.r 2, 1), (DihedralGroup.sr 0, 1), (DihedralGroup.sr 1, 1),
      (DihedralGroup.sr 2, 1), (DihedralGroup.sr 3, 1)}
  let S6 : Finset G :=
    {(DihedralGroup.r 2, Multiplicative.ofAdd 1), (DihedralGroup.r 2, Multiplicative.ofAdd 2),
      (DihedralGroup.sr 0, Multiplicative.ofAdd 1), (DihedralGroup.sr 0, Multiplicative.ofAdd 2),
      (DihedralGroup.sr 1, Multiplicative.ofAdd 1), (DihedralGroup.sr 1, Multiplicative.ofAdd 2),
      (DihedralGroup.sr 2, Multiplicative.ofAdd 1), (DihedralGroup.sr 2, Multiplicative.ofAdd 2),
      (DihedralGroup.sr 3, Multiplicative.ofAdd 1), (DihedralGroup.sr 3, Multiplicative.ofAdd 2)}
  have hs4 : {g : G | orderOf g = 4} = (S4 : Set G) := by
    ext g
    simp only [S4, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    exact (orderOf_dih24_slices_iff g).1
  have hs2 : {g : G | orderOf g = 2} = (S2 : Set G) := by
    ext g
    simp only [S2, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    exact (orderOf_dih24_slices_iff g).2.1
  have hs6 : {g : G | orderOf g = 6} = (S6 : Set G) := by
    ext g
    simp only [S6, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    exact (orderOf_dih24_slices_iff g).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hs4, Set.encard_coe_eq_coe_finsetCard, (by decide : S4.card = 2)]; rfl
  · rw [hs2, Set.encard_coe_eq_coe_finsetCard, (by decide : S2.card = 5)]; rfl
  · rw [hs6, Set.encard_coe_eq_coe_finsetCard, (by decide : S6.card = 10)]; rfl

/-- Non-separable contrast witness: `DihedralGroup 4 × Multiplicative (ZMod 3)` (order `24`,
Sylow `2`-exponent `4`, unique cyclic subgroup of order `4`) has a non-cyclically-separable order
supergraph. -/
theorem not_isCyclicallySeparable_dihedralFour_prod_zmodThree :
    ¬ (Group.orderSupergraph
        (DihedralGroup 4 × Multiplicative (ZMod 3))).IsCyclicallySeparable := by
  let G := DihedralGroup 4 × Multiplicative (ZMod 3)
  have : Group.IsNilpotent G := isNilpotent_dih24
  rw [isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff]
  have hpf : (Nat.card G).primeFactors = {2, 3} := card_dih24 ▸ primeFactors_twentyFour
  rintro (h3 | ⟨-, h1 | h2 | h3' | h4 | h5 | h6 | h7⟩)
  · rw [hpf] at h3; revert h3; decide
  · obtain ⟨p, q, hp, -, hq5, hqp, hpq⟩ := h1
    have hmem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p q).trans hpq, by rw [card_dih24]; decide⟩
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  · obtain ⟨p, _, hp, hp5, -, ⟨P, hPbot, -⟩, -⟩ := h2
    have hpdvd : p ∣ Nat.card G := by
      have : Fact p.Prime := ⟨hp⟩
      by_contra hnd
      have h1 : Nat.card P = 1 := by
        rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      exact hPbot (Subgroup.eq_bot_of_card_eq _ h1)
    have hmem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by rw [card_dih24]; decide⟩
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  · obtain ⟨p, _, hp, hp5, -, ⟨P, hPbot, -⟩, -⟩ := h3'
    have hpdvd : p ∣ Nat.card G := by
      have : Fact p.Prime := ⟨hp⟩
      by_contra hnd
      have h1 : Nat.card P = 1 := by
        rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      exact hPbot (Subgroup.eq_bot_of_card_eq _ h1)
    have hmem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by rw [card_dih24]; decide⟩
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  · obtain ⟨-, Q, -, hQ⟩ := h4
    exact hQ.elim (fun hne ↦ hne (sylow_three_card_of_card_twentyFour card_dih24 Q))
      fun hnn ↦ hnn (normal_sylow_of_nilpotent Nat.prime_three Q)
  · obtain ⟨⟨P, hC⟩, -⟩ := h5
    have h3 : 3 ≤ {g : G | orderOf g = 4}.encard :=
      (two_cyclic_four_subgroups_iff_three_le_encard_orderOf_four P).mp hC
    rw [encard_order_slices_dihedralFour_prod_zmodThree.1] at h3
    exact absurd h3 (by decide)
  · obtain ⟨⟨P, -, h8⟩, -⟩ := h6
    have hexp : Monoid.exponent P ≤ 4 :=
      exponent_sylow_two_le_four_of_pow_four (fun y ↦ by
        have h := Monoid.pow_exponent_eq_one y
        rwa [TauCeti.exponent_dihedralGroup_four] at h) P
    omega
  · obtain ⟨⟨Q, -, h9⟩, -⟩ := h7
    have hQcard : Nat.card Q = 3 := sylow_three_card_of_card_twentyFour card_dih24 Q
    have hexp_dvd : Monoid.exponent Q ∣ Nat.card Q :=
      Monoid.exponent_dvd.mpr fun x ↦ orderOf_dvd_natCard x
    rw [hQcard] at hexp_dvd
    have hle : Monoid.exponent Q ≤ 3 := Nat.le_of_dvd (by decide) hexp_dvd
    omega

/-- `DihedralGroup 4 × Multiplicative (ZMod 3)` is a finite nilpotent group with two prime
factors, a nontrivial Sylow `2`-subgroup of exponent `4`, and a nontrivial Sylow `3`-subgroup,
showing that merely dropping `not normal` from condition (v) of Theorem 2.5 fails. -/
theorem sylow_two_exponent_four_dihedralFour_prod_zmodThree :
    let G := DihedralGroup 4 × Multiplicative (ZMod 3)
    Group.IsNilpotent G ∧ (Nat.card G).primeFactors.card = 2 ∧
      (∃ P : Sylow 2 G, (P : Subgroup G) ≠ ⊥ ∧ Monoid.exponent P = 4) ∧
      (∃ Q : Sylow 3 G, (Q : Subgroup G) ≠ ⊥) := by
  intro G
  have hnil : Group.IsNilpotent G := isNilpotent_dih24
  have hpf2 : (Nat.card G).primeFactors.card = 2 := by
    rw [card_dih24, primeFactors_twentyFour]; decide
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have hPbot : (P : Subgroup G) ≠ ⊥ := by
    intro hbot
    have hc : Nat.card P = 1 := by rw [hbot, Subgroup.card_bot]
    have hfac : (24 : ℕ).factorization 2 = 3 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 from rfl,
        Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
        Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
      simp
    rw [P.card_eq_multiplicity, card_dih24, hfac] at hc
    exact absurd hc (by decide)
  have hexp_le : Monoid.exponent P ≤ 4 :=
    exponent_sylow_two_le_four_of_pow_four (fun y ↦ by
      have h := Monoid.pow_exponent_eq_one y
      rwa [TauCeti.exponent_dihedralGroup_four] at h) P
  let x₀ : G := (DihedralGroup.r 1, 1)
  have hx₀_ord : orderOf x₀ = 4 := (orderOf_dih24_slices_iff x₀).1.mpr (Or.inl rfl)
  have hx₀P : x₀ ∈ (P : Subgroup G) := mem_sylow_two_of_orderOf_eq_four P hx₀_ord
  have h4_dvd : 4 ∣ Monoid.exponent P := by
    have hord : orderOf (⟨x₀, hx₀P⟩ : P) = 4 :=
      (Subgroup.orderOf_coe ⟨x₀, hx₀P⟩).symm.trans hx₀_ord
    have hd := orderOf_dvd_iff_pow_eq_one.mpr (Monoid.pow_exponent_eq_one (⟨x₀, hx₀P⟩ : P))
    rwa [hord] at hd
  have hexp_dvd : Monoid.exponent P ∣ Nat.card P :=
    Monoid.exponent_dvd.mpr fun x ↦ orderOf_dvd_natCard x
  have hexp_pos : 0 < Monoid.exponent P := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hexp_dvd
    exact Nat.card_pos.ne' hexp_dvd
  have h4_le : 4 ≤ Monoid.exponent P := Nat.le_of_dvd hexp_pos h4_dvd
  have hQbot : (Q : Subgroup G) ≠ ⊥ := by
    intro hbot
    have hc : Nat.card Q = 1 := by rw [hbot, Subgroup.card_bot]
    rw [sylow_three_card_of_card_twentyFour card_dih24 Q] at hc
    exact absurd hc (by decide)
  exact ⟨hnil, hpf2, ⟨P, hPbot, by omega⟩, ⟨Q, hQbot⟩⟩

/-- Three-prime finite nilpotent witness for Theorem 2.5: `Multiplicative (ZMod 30)` has three
distinct prime divisors (`{2, 3, 5}`), hence its order supergraph is cyclically separable. -/
theorem isCyclicallySeparable_orderSupergraph_zmod_thirty :
    (Group.orderSupergraph (Multiplicative (ZMod 30))).IsCyclicallySeparable := by
  rw [isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff]
  left
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [show (30 : ℕ) = 2 * 3 * 5 from rfl,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  decide

/-! ### 5. Proof-Step Counterexamples (`main.tex`, lines 295, 303, and 385) -/

/-- Counterexample to the proof step at `main.tex` line 295: in `C_{25} × C_2`, `a` has order
`5 ^ 2 = 25` and `b` has order `2`, yet `orderOf (a ^ 2 * b) = 50 ≠ 5 * 2 = 10`, whereas
`orderOf (a ^ 5 * b) = 10`. -/
theorem orderOf_a_sq_mul_b_zmod25_prod_zmod2 :
    let a : Multiplicative (ZMod 25) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
    let b : Multiplicative (ZMod 25) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    orderOf a = 25 ∧ orderOf b = 2 ∧ orderOf (a ^ 2 * b) = 50 ∧ orderOf (a ^ 5 * b) = 10 := by
  intro a b
  have ha : orderOf (Multiplicative.ofAdd (1 : ZMod 25)) = 25 :=
    (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 25)
  have hb : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 :=
    (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 2)
  have ha_prod : orderOf a = 25 := by
    dsimp [a]; rw [Prod.orderOf, ha, orderOf_one, Nat.lcm_one_right]
  have hb_prod : orderOf b = 2 := by
    dsimp [b]; rw [Prod.orderOf, hb, orderOf_one, Nat.lcm_one_left]
  have ha2 : orderOf ((Multiplicative.ofAdd (1 : ZMod 25)) ^ 2) = 25 := by
    rw [orderOf_pow, ha]; decide
  have ha5 : orderOf ((Multiplicative.ofAdd (1 : ZMod 25)) ^ 5) = 5 := by
    rw [orderOf_pow, ha]; decide
  have hmul2 : a ^ 2 * b =
      ((Multiplicative.ofAdd (1 : ZMod 25)) ^ 2, Multiplicative.ofAdd (1 : ZMod 2)) := by
    dsimp [a, b]; ext <;> simp
  have hmul5 : a ^ 5 * b =
      ((Multiplicative.ofAdd (1 : ZMod 25)) ^ 5, Multiplicative.ofAdd (1 : ZMod 2)) := by
    dsimp [a, b]; ext <;> simp
  refine ⟨ha_prod, hb_prod, ?_, ?_⟩
  · rw [hmul2, Prod.orderOf, ha2, hb]; decide
  · rw [hmul5, Prod.orderOf, ha5, hb]; decide

/-- Counterexample to the proof step at `main.tex` line 303: in `C_9 × C_2`, `a` has order `9` and
`b` has order `2`, yet `orderOf (a ^ 2 * b) = 18 ≠ 6` and `a` is adjacent to `a ^ 2 * b` in
`Group.orderSupergraph`, whereas `orderOf (a ^ 3 * b) = 6` and `¬ Adj a (a ^ 3 * b)`. -/
theorem orderOf_a_sq_mul_b_zmod9_prod_zmod2 :
    let G := Group.orderSupergraph (Multiplicative (ZMod 9) × Multiplicative (ZMod 2))
    let a : Multiplicative (ZMod 9) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
    let b : Multiplicative (ZMod 9) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    orderOf a = 9 ∧ orderOf b = 2 ∧
      orderOf (a ^ 2 * b) = 18 ∧ G.Adj a (a ^ 2 * b) ∧
      orderOf (a ^ 3 * b) = 6 ∧ ¬ G.Adj a (a ^ 3 * b) := by
  intro G a b
  have ha : orderOf (Multiplicative.ofAdd (1 : ZMod 9)) = 9 :=
    (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 9)
  have hb : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 :=
    (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 2)
  have ha_prod : orderOf a = 9 := by
    dsimp [a]; rw [Prod.orderOf, ha, orderOf_one, Nat.lcm_one_right]
  have hb_prod : orderOf b = 2 := by
    dsimp [b]; rw [Prod.orderOf, hb, orderOf_one, Nat.lcm_one_left]
  have ha2 : orderOf ((Multiplicative.ofAdd (1 : ZMod 9)) ^ 2) = 9 := by
    rw [orderOf_pow, ha]; decide
  have ha3 : orderOf ((Multiplicative.ofAdd (1 : ZMod 9)) ^ 3) = 3 := by
    rw [orderOf_pow, ha]; decide
  have hmul2 : a ^ 2 * b =
      ((Multiplicative.ofAdd (1 : ZMod 9)) ^ 2, Multiplicative.ofAdd (1 : ZMod 2)) := by
    dsimp [a, b]; ext <;> simp
  have hmul3 : a ^ 3 * b =
      ((Multiplicative.ofAdd (1 : ZMod 9)) ^ 3, Multiplicative.ofAdd (1 : ZMod 2)) := by
    dsimp [a, b]; ext <;> simp
  have h18 : orderOf (a ^ 2 * b) = 18 := by rw [hmul2, Prod.orderOf, ha2, hb]; decide
  have h6 : orderOf (a ^ 3 * b) = 6 := by rw [hmul3, Prod.orderOf, ha3, hb]; decide
  refine ⟨ha_prod, hb_prod, h18, ?_, h6, ?_⟩
  · refine Group.orderSupergraph_adj_of_finite.mpr ⟨fun heq ↦ ?_, Or.inl ?_⟩
    · have hord := congrArg orderOf heq; omega
    · rw [ha_prod, h18]; decide
  · intro hadj
    rcases (Group.orderSupergraph_adj_of_finite.mp hadj).2 with h | h <;> rw [ha_prod, h6] at h <;>
      exact absurd h (by decide)

private lemma isFourCycle_formPerm_of_nodup {l : List (Fin 4)} (hl : l.Nodup)
    (hlen : l.length = 4) :
    l.formPerm.IsCycle ∧ l.formPerm.support.card = 4 := by
  have hne : ∀ x : Fin 4, l ≠ [x] := fun x h ↦ by rw [h, List.length_singleton] at hlen; omega
  refine ⟨List.isCycle_formPerm hl (by omega), ?_⟩
  rw [List.support_formPerm_of_nodup l hl hne, List.card_toFinset, List.dedup_eq_self.mpr hl, hlen]

private lemma eq_formPerm_of_fin_four {σ : Equiv.Perm (Fin 4)} {a b c : Fin 4}
    (h0 : σ 0 = a) (ha : σ a = b) (hb : σ b = c) (hc : σ c = 0)
    (h0a : a ≠ 0) (h0b : b ≠ 0) (h0c : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    σ = [0, a, b, c].formPerm := by
  have hnd : ([0, a, b, c] : List (Fin 4)).Nodup := by
    simp [List.nodup_cons, h0a.symm, h0b.symm, h0c.symm, hab, hac, hbc]
  refine Equiv.ext fun x ↦ ?_
  have hx : x = 0 ∨ x = a ∨ x = b ∨ x = c := by
    fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  rcases hx with hx0 | hxa | hxb | hxc
  · rw [hx0, h0]
    simpa using (List.formPerm_apply_lt_getElem [0, a, b, c] hnd 0 (by simp)).symm
  · rw [hxa, ha]
    simpa using (List.formPerm_apply_lt_getElem [0, a, b, c] hnd 1 (by simp)).symm
  · rw [hxb, hb]
    simpa using (List.formPerm_apply_lt_getElem [0, a, b, c] hnd 2 (by simp)).symm
  · rw [hxc, hc]; simp

private lemma fin_four_fourth_eq_zero {a b c d : Fin 4}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) : d = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin_four_cases_list {a b c : Fin 4}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma four_cycle_fin_four_eq {σ : Equiv.Perm (Fin 4)} (hc : σ.IsCycle)
    (hcard : σ.support.card = 4) :
    σ = [0, 1, 2, 3].formPerm ∨ σ = [0, 1, 3, 2].formPerm ∨
    σ = [0, 2, 1, 3].formPerm ∨ σ = [0, 2, 3, 1].formPerm ∨
    σ = [0, 3, 1, 2].formPerm ∨ σ = [0, 3, 2, 1].formPerm := by
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_card σ.support (by rw [hcard, Fintype.card_fin])
  have hmove : ∀ x : Fin 4, σ x ≠ x := fun x ↦
    Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ x)
  have hpow_stay : ∀ {S : Finset (Fin 4)}, (0 : Fin 4) ∈ S → (∀ x ∈ S, σ x ∈ S) →
      S.card ≤ 3 → False := fun {S} h0 hclosed hS ↦ by
    have hnot : S ≠ Finset.univ := fun hU ↦ by
      have := congrArg Finset.card hU
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨y, hy⟩ : ∃ y : Fin 4, y ∉ S := by
      by_contra! hall
      exact hnot (Finset.eq_univ_iff_forall.mpr hall)
    have hsc : σ.SameCycle 0 y := hc.sameCycle (hmove 0) (hmove y)
    obtain ⟨n, -, hn⟩ := hsc.exists_pow_eq'
    have hin : ∀ k : ℕ, (σ ^ k) 0 ∈ S := fun k ↦ by
      induction k with
      | zero => simpa using h0
      | succ k ih => simpa [pow_succ'] using hclosed _ ih
    exact hy (hn ▸ hin n)
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 4, σ 0 = a := ⟨σ 0, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : Fin 4, σ a = b := ⟨σ a, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ c : Fin 4, σ b = c := ⟨σ b, rfl⟩
  have ha0 : a ≠ 0 := ha_eq ▸ hmove 0
  have hba : b ≠ a := hb_eq ▸ hmove a
  have hb0 : b ≠ 0 := fun hb0' ↦ by
    refine hpow_stay (S := {0, a}) (by simp) (fun x hx ↦ ?_)
      (Finset.card_le_two.trans (by decide))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [ha_eq]
    · simp [hb_eq, hb0']
  have hcb : c ≠ b := hc_eq ▸ hmove b
  have hca : c ≠ a := fun hca' ↦ hb0 (σ.injective (hc_eq.trans (hca'.trans ha_eq.symm)))
  have hc0 : c ≠ 0 := fun hc0' ↦ by
    refine hpow_stay (S := {0, a, b}) (by simp) (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [ha_eq]
      · simp [hb_eq]
      · simp [hc_eq, hc0']
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  obtain ⟨d, hd_eq⟩ : ∃ d : Fin 4, σ c = d := ⟨σ c, rfl⟩
  have h1 : d ≠ a := fun h ↦ hc0 (σ.injective (hd_eq.trans (h.trans ha_eq.symm)))
  have h2 : d ≠ b := fun h ↦ hca (σ.injective (hd_eq.trans (h.trans hb_eq.symm)))
  have h3 : d ≠ c := fun h ↦ hcb (σ.injective (hd_eq.trans (h.trans hc_eq.symm)))
  have hd0 : d = 0 := fin_four_fourth_eq_zero ha0 hb0 hc0 hba hca hcb h1 h2 h3
  have hσc : σ c = 0 := hd_eq.trans hd0
  have hmain : σ = [0, a, b, c].formPerm :=
    eq_formPerm_of_fin_four ha_eq hb_eq hc_eq hσc ha0 hb0 hc0 hba.symm hca.symm hcb.symm
  rcases fin_four_cases_list ha0 hb0 hc0 hba hca hcb with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [hmain]

/-- Counterexample to the proof step at `main.tex` line 385: in `Equiv.Perm (Fin 4)` (`S_4`), the
set of `4`-cycles has cardinality `4! / (4 · 1!) = 6 ≠ 4 - 1 = 3`. -/
theorem encard_four_cycles_perm_fin_four :
    {σ : Equiv.Perm (Fin 4) | σ.IsCycle ∧ σ.support.card = 4}.encard = 6 ∧
      Nat.factorial 4 / (4 * Nat.factorial 1) = 6 ∧ 6 ≠ 4 - 1 := by
  let p₁ : Equiv.Perm (Fin 4) := [0, 1, 2, 3].formPerm
  let p₂ : Equiv.Perm (Fin 4) := [0, 1, 3, 2].formPerm
  let p₃ : Equiv.Perm (Fin 4) := [0, 2, 1, 3].formPerm
  let p₄ : Equiv.Perm (Fin 4) := [0, 2, 3, 1].formPerm
  let p₅ : Equiv.Perm (Fin 4) := [0, 3, 1, 2].formPerm
  let p₆ : Equiv.Perm (Fin 4) := [0, 3, 2, 1].formPerm
  let S : Finset (Equiv.Perm (Fin 4)) := {p₁, p₂, p₃, p₄, p₅, p₆}
  have hset : {σ : Equiv.Perm (Fin 4) | σ.IsCycle ∧ σ.support.card = 4} =
      (S : Set (Equiv.Perm (Fin 4))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hc, hcard⟩ ↦ four_cycle_fin_four_eq hc hcard, fun hmem ↦ ?_⟩
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isFourCycle_formPerm_of_nodup (by decide) rfl
  have hcard : S.card = 6 := by
    have h12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg (· 1) h; revert this; decide
    have h13 : p₁ ≠ p₃ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h14 : p₁ ≠ p₄ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h15 : p₁ ≠ p₅ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h16 : p₁ ≠ p₆ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h23 : p₂ ≠ p₃ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h24 : p₂ ≠ p₄ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h25 : p₂ ≠ p₅ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h26 : p₂ ≠ p₆ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h34 : p₃ ≠ p₄ := fun h ↦ by have := congrArg (· 2) h; revert this; decide
    have h35 : p₃ ≠ p₅ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h36 : p₃ ≠ p₆ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h45 : p₄ ≠ p₅ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h46 : p₄ ≠ p₆ := fun h ↦ by have := congrArg (· 0) h; revert this; decide
    have h56 : p₅ ≠ p₆ := fun h ↦ by have := congrArg (· 3) h; revert this; decide
    simp [S, h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56]
  refine ⟨?_, by decide, by decide⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard, hcard]
  rfl

end Papers.arxiv_2501_12307
