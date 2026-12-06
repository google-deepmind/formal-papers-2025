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

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.Subgroup.ChiefSeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.GroupTheory.PGroup
import TauCeti.GroupTheory.Solvable

/-!
# Finite Groups with All Nontrivial Elements of Prime Order

This module formalizes under standard Lean axioms the classification of nilpotent and solvable
non-nilpotent finite groups in which every nontrivial element has prime order:

1. **Prime-order-element predicate and closure API**: `HasPrimeOrderElements`, definitional and
   `iff` unfoldings, isomorphism invariance, closure under subgroups and quotients, and the
   commuting-element equal-order lemma.
2. **Nilpotent case**: a nontrivial finite group with all nontrivial elements of prime order is
   nilpotent if and only if it is a $p$-group of exponent $p$ for some prime $p$ (together with an
   unrestricted variant covering the trivial group).
3. **Solvable non-nilpotent case (Frobenius structure)**: a finite group with all nontrivial
   elements of prime order is solvable and non-nilpotent if and only if it is a Frobenius group
   whose kernel is a normal Sylow $p$-subgroup of exponent $p$ and whose complement is a Sylow
   $q$-subgroup of prime order $q \neq p$ (see `Papers.arxiv_2503_22966.PrimeOrderChiefSeries`
   for the companion chief-series refinement and factor-order formula).

## Main declarations

- `Papers.arxiv_2503_22966.HasPrimeOrderElements`
- `Papers.arxiv_2503_22966.hasPrimeOrderElements_def`
- `Papers.arxiv_2503_22966.hasPrimeOrderElements_iff`
- `Papers.arxiv_2503_22966.HasPrimeOrderElements.of_mulEquiv`
- `Papers.arxiv_2503_22966.MulEquiv.hasPrimeOrderElements_iff`
- `Papers.arxiv_2503_22966.HasPrimeOrderElements.subgroup`
- `Papers.arxiv_2503_22966.HasPrimeOrderElements.quotient`
- `Papers.arxiv_2503_22966.HasPrimeOrderElements.commute_eq_one_or_orderOf_eq`
- `Papers.arxiv_2503_22966.isNilpotent_iff_of_hasPrimeOrderElements`
- `Papers.arxiv_2503_22966.isNilpotent_iff_of_hasPrimeOrderElements_unrestricted`
- `Papers.arxiv_2503_22966.isSolvable_and_not_isNilpotent_iff_frobenius`

## Source correspondence

* `main.tex` (Section 1, Theorem B(a)–(b)):
  - Theorem B(a): `isNilpotent_iff_of_hasPrimeOrderElements`,
    `isNilpotent_iff_of_hasPrimeOrderElements_unrestricted`.
  - Theorem B(b) (Frobenius structure): `isSolvable_and_not_isNilpotent_iff_frobenius`.

## Formalization notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2503_22966

/-! ### 1. Groups with All Nontrivial Elements of Prime Order -/

section PrimeOrderElementsAPI

/-- A group $G$ has *all nontrivial elements of prime order* if every $g \ne 1$ has prime
multiplicative order. -/
def HasPrimeOrderElements (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → (orderOf g).Prime

/-- Definitional equality unfolding `HasPrimeOrderElements`. -/
theorem hasPrimeOrderElements_def (G : Type*) [Group G] :
    HasPrimeOrderElements G = ∀ g : G, g ≠ 1 → (orderOf g).Prime :=
  rfl

/-- Characterization of `HasPrimeOrderElements G`. -/
@[grind =]
theorem hasPrimeOrderElements_iff {G : Type*} [Group G] :
    HasPrimeOrderElements G ↔ ∀ g : G, g ≠ 1 → (orderOf g).Prime :=
  Iff.rfl

/-- Transport of `HasPrimeOrderElements` along a group isomorphism. -/
theorem HasPrimeOrderElements.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : HasPrimeOrderElements G) : HasPrimeOrderElements H := by
  intro h hh
  have hne : e.symm h ≠ 1 := fun h1 ↦ hh (e.symm.injective (h1.trans (map_one e.symm).symm))
  rw [← e.symm.orderOf_eq h]
  exact hG (e.symm h) hne

/-- Group isomorphisms preserve `HasPrimeOrderElements`. -/
theorem MulEquiv.hasPrimeOrderElements_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : HasPrimeOrderElements G ↔ HasPrimeOrderElements H :=
  ⟨HasPrimeOrderElements.of_mulEquiv e, HasPrimeOrderElements.of_mulEquiv e.symm⟩

/-- Every subgroup of a group whose nontrivial elements have prime order inherits the same
property. -/
theorem HasPrimeOrderElements.subgroup {G : Type*} [Group G]
    (hG : HasPrimeOrderElements G) (H : Subgroup G) : HasPrimeOrderElements H := by
  intro x hx
  rw [← Subgroup.orderOf_coe]
  exact hG (x : G) fun h1 ↦ hx (Subtype.ext h1)

/-- Every quotient of a group whose nontrivial elements have prime order inherits the same
property. -/
theorem HasPrimeOrderElements.quotient {G : Type*} [Group G]
    (hG : HasPrimeOrderElements G) (N : Subgroup G) [N.Normal] :
    HasPrimeOrderElements (G ⧸ N) := by
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
  have hg1 : g ≠ 1 := fun h1 ↦ hx (by rw [h1, map_one])
  have hp : (orderOf g).Prime := hG g hg1
  have hdvd : orderOf (QuotientGroup.mk' N g) ∣ orderOf g :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · exact absurd (orderOf_eq_one_iff.mp h1) hx
  · exact heq ▸ hp

/-- In a group whose nontrivial elements have prime order, any two commuting elements either
contain the identity or have equal orders. -/
theorem HasPrimeOrderElements.commute_eq_one_or_orderOf_eq {G : Type*} [Group G]
    (hG : HasPrimeOrderElements G) {g h : G} (hcomm : Commute g h) :
    g = 1 ∨ h = 1 ∨ orderOf g = orderOf h := by
  rcases eq_or_ne g 1 with rfl | hg
  · exact Or.inl rfl
  rcases eq_or_ne h 1 with rfl | hh
  · exact Or.inr (Or.inl rfl)
  refine Or.inr (Or.inr ?_)
  by_contra hpq
  have hp : (orderOf g).Prime := hG g hg
  have hq : (orderOf h).Prime := hG h hh
  have hcop : Nat.Coprime (orderOf g) (orderOf h) := (Nat.coprime_primes hp hq).mpr hpq
  have hord : orderOf (g * h) = orderOf g * orderOf h :=
    hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop
  have hgh1 : g * h ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord
    have hp2 : 2 ≤ orderOf g := hp.two_le
    have hq2 : 2 ≤ orderOf h := hq.two_le
    nlinarith
  have hprime := hG (g * h) hgh1
  rw [hord, Nat.prime_mul_iff] at hprime
  rcases hprime with ⟨_, hq1⟩ | ⟨_, hp1⟩
  · exact hq.ne_one hq1
  · exact hp.ne_one hp1

/-- In a group whose nontrivial elements have prime order, any two commuting nontrivial elements
have the same order. -/
theorem HasPrimeOrderElements.orderOf_eq_of_commute {G : Type*} [Group G]
    (hG : HasPrimeOrderElements G) {g h : G} (hg : g ≠ 1) (hh : h ≠ 1)
    (hcomm : Commute g h) : orderOf g = orderOf h :=
  ((hG.commute_eq_one_or_orderOf_eq hcomm).resolve_left hg).resolve_left hh

end PrimeOrderElementsAPI

/-! ### 2. Nilpotent Groups with All Nontrivial Elements of Prime Order -/

section NilpotentCase

/-- A nontrivial finite group in which every nontrivial element has prime order is nilpotent if
and only if it is a $p$-group of exponent $p$ for some prime $p$. -/
theorem isNilpotent_iff_of_hasPrimeOrderElements {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hG : HasPrimeOrderElements G) :
    Group.IsNilpotent G ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ Monoid.exponent G = p := by
  constructor
  · intro hnil
    obtain ⟨z, hz1⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp (Group.IsNilpotent.center_ne_bot G)
    have hzG1 : (z : G) ≠ 1 := fun h1 ↦ hz1 (Subtype.ext h1)
    let p := orderOf (z : G)
    have hp : p.Prime := hG (z : G) hzG1
    have hpow : ∀ g : G, g ^ p = 1 := by
      intro g
      rcases hG.commute_eq_one_or_orderOf_eq (Subgroup.mem_center_iff.mp z.2 g).symm with
        hz_eq | hg_eq | hord
      · exact absurd hz_eq hzG1
      · rw [hg_eq, one_pow]
      · change g ^ orderOf (z : G) = 1
        rw [hord, pow_orderOf_eq_one]
    have hP : IsPGroup p G := fun g ↦ ⟨1, by simpa using hpow g⟩
    have hdvd : Monoid.exponent G ∣ p := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
    have hexp : Monoid.exponent G = p := by
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
      · exfalso
        obtain ⟨a, b, hab⟩ := ‹Nontrivial G›
        apply hab
        calc a = a ^ Monoid.exponent G := by rw [h1, pow_one]
          _ = 1 := Monoid.pow_exponent_eq_one a
          _ = b ^ Monoid.exponent G := (Monoid.pow_exponent_eq_one b).symm
          _ = b := by rw [h1, pow_one]
      · exact heq
    exact ⟨p, hp, hP, hexp⟩
  · rintro ⟨p, hp, hP, _⟩
    have : Fact p.Prime := ⟨hp⟩
    exact hP.isNilpotent

/-- Unrestricted form of the nilpotency characterization (including trivial groups): a finite group
in which every nontrivial element has prime order is nilpotent if and only if there exists a prime
$p$ such that $G$ is a $p$-group and $g^p = 1$ for all $g \in G$. -/
theorem isNilpotent_iff_of_hasPrimeOrderElements_unrestricted {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) :
    Group.IsNilpotent G ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ ∀ g : G, g ^ p = 1 := by
  constructor
  · intro hnil
    by_cases hnt : Nontrivial G
    · obtain ⟨p, hp, hP, hexp⟩ := (isNilpotent_iff_of_hasPrimeOrderElements hG).mp hnil
      exact ⟨p, hp, hP, fun g ↦ by rw [← hexp, Monoid.pow_exponent_eq_one]⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨2, Nat.prime_two, fun g ↦ ⟨0, by simp [Subsingleton.elim g 1]⟩,
        fun g ↦ by simp [Subsingleton.elim g 1]⟩
  · rintro ⟨p, hp, hP, _⟩
    have : Fact p.Prime := ⟨hp⟩
    exact hP.isNilpotent

end NilpotentCase

/-! ### 3. Solvable Non-Nilpotent Prime-Order-Element Groups (Frobenius Structure) -/

section SolvableNonNilpotentFrobenius

private noncomputable def quotientSubgroupOfEquivMapQuotient {G : Type*} [Group G]
    (M N : Subgroup G) [M.Normal] :
    (↥N ⧸ M.subgroupOf N) ≃* ↥(N.map (QuotientGroup.mk' M)) := by
  let φ : ↥N →* G ⧸ M := (QuotientGroup.mk' M).comp N.subtype
  have hker : φ.ker = M.subgroupOf N := by
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hran : φ.range = N.map (QuotientGroup.mk' M) := by
    ext q
    simp only [φ, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_map, Subtype.exists, exists_prop]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hran))

private noncomputable def mulEquivSubgroupMapOfInjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (K : Subgroup G) :
    ↥K ≃* ↥(K.map f) :=
  (MonoidHom.ofInjective (f := f.comp K.subtype) (hf.comp K.subtype_injective)).trans
    (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp, Subgroup.range_subtype]))

private noncomputable def complementQuotientMulEquiv {G : Type*} [Group G]
    {N Q : Subgroup G} [N.Normal] (hNQ : N.IsComplement' Q) :
    ↥Q ≃* G ⧸ N := by
  let φ : ↥Q →* G ⧸ N := (QuotientGroup.mk' N).comp Q.subtype
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hx
    exact Subtype.ext (Subgroup.disjoint_def.mp hNQ.disjoint hx x.2)
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Set.mem_mul.mp (Set.eq_univ_iff_forall.mp (Subgroup.isComplement'_def.mp hNQ).mul_eq g)
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [φ, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).mpr ha, one_mul]

private lemma card_eq_prime_of_isPGroup_of_fixedPointFree {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {F H : Subgroup G} [F.Normal] (hF_ne : F ≠ ⊥) (hFp : IsPGroup p F)
    (hHq : IsPGroup q H) (hH_ne : H ≠ ⊥) :
    Nat.card H = q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Nontrivial F := (Subgroup.nontrivial_iff_ne_bot F).mpr hF_ne
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH_ne
  have hordH : ∀ x : H, x ≠ 1 → orderOf (x : G) = q := by
    intro x hx
    have hxG : (x : G) ≠ 1 := fun h1 ↦ hx (Subtype.ext h1)
    have hx_prime : (orderOf (x : G)).Prime := hG (x : G) hxG
    obtain ⟨k, hk⟩ := hHq x
    have hdvd : orderOf (x : G) ∣ q ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    rcases m with _ | m
    · rw [pow_zero] at hm
      exact absurd hm hx_prime.ne_one
    · have : q ∣ orderOf (x : G) := hm ▸ dvd_pow_self q (Nat.succ_ne_zero m)
      exact ((Nat.dvd_prime hx_prime).mp this).resolve_left hq.ne_one |>.symm
  have hordF : ∀ z : F, z ≠ 1 → orderOf (z : G) = p := by
    intro z hz
    have hzG : (z : G) ≠ 1 := fun h1 ↦ hz (Subtype.ext h1)
    have hz_prime : (orderOf (z : G)).Prime := hG (z : G) hzG
    obtain ⟨k, hk⟩ := hFp z
    have hdvd : orderOf (z : G) ∣ p ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases m with _ | m
    · rw [pow_zero] at hm
      exact absurd hm hz_prime.ne_one
    · have : p ∣ orderOf (z : G) := hm ▸ dvd_pow_self p (Nat.succ_ne_zero m)
      exact ((Nat.dvd_prime hz_prime).mp this).resolve_left hp.ne_one |>.symm
  let φ : H →* MulAut F := MulAut.conjNormal.comp H.subtype
  have hfpf : ∀ x : H, x ≠ 1 → ∀ z : F, φ x z = z → z = 1 := by
    intro x hx z hfix
    have hcomm : Commute (x : G) (z : G) := by
      rw [commute_iff_eq]
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hfix)
    rcases hG.commute_eq_one_or_orderOf_eq hcomm with hx1 | hz1 | hord
    · exact absurd (Subtype.ext hx1) hx
    · exact Subtype.ext hz1
    · exfalso
      by_cases hz : z = 1
      · rw [hz, OneMemClass.coe_one, orderOf_one, hordH x hx] at hord
        exact hq.ne_one hord
      · rw [hordH x hx, hordF z hz] at hord
        exact hpq hord.symm
  have hcrit := IsPGroup.satisfiesFrobeniusCriterion_of_fixedPointFree_act hpq.symm hHq hFp φ hfpf
  rcases hcrit with hcyc | ⟨n, hn2, ⟨e⟩⟩ | ⟨n, hn2, ⟨e⟩⟩
  · obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hg1 : g ≠ 1 := by
      rintro rfl
      rw [Subgroup.zpowers_one_eq_bot] at hg
      exact bot_ne_top hg
    rw [← Subgroup.card_top, ← hg, Nat.card_zpowers, ← Subgroup.orderOf_coe, hordH g hg1]
  · exfalso
    have hD : HasPrimeOrderElements (DihedralGroup n) := (hG.subgroup H).of_mulEquiv e
    have hr1_ne : DihedralGroup.r (1 : ZMod n) ≠ 1 := by
      intro h1
      have hord1 : orderOf (DihedralGroup.r (1 : ZMod n)) = 1 := h1 ▸ orderOf_one
      rw [DihedralGroup.orderOf_r_one] at hord1
      omega
    have hn_prime : n.Prime := by
      have hp' := hD (DihedralGroup.r (1 : ZMod n)) hr1_ne
      rwa [DihedralGroup.orderOf_r_one] at hp'
    obtain ⟨k, hk⟩ := hHq.exists_card_eq
    have hcard_eq : 2 * n = q ^ k := by
      rw [← DihedralGroup.nat_card, ← Nat.card_congr e.toEquiv, hk]
    have hk_ne0 : k ≠ 0 := by
      rintro rfl
      simp at hcard_eq
    have hqn : q = 2 ∧ n = 2 := by
      have hqdvd : q ∣ 2 * n := hcard_eq ▸ dvd_pow_self q hk_ne0
      rcases hq.dvd_mul.mp hqdvd with hq2 | hqn'
      · have hq_eq : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp hq2).resolve_left hq.ne_one
        subst hq_eq
        have hndvd : n ∣ 2 ^ k := hcard_eq ▸ dvd_mul_left n 2
        have hn_eq : n = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp (hn_prime.dvd_of_dvd_pow hndvd)).resolve_left
            hn_prime.ne_one
        exact ⟨rfl, hn_eq⟩
      · have hqn_eq : q = n := ((Nat.dvd_prime hn_prime).mp hqn').resolve_left hq.ne_one
        subst hqn_eq
        rcases k with _ | _ | k
        · exact absurd rfl hk_ne0
        · rw [pow_one] at hcard_eq
          omega
        · rw [pow_succ'] at hcard_eq
          rw [mul_comm 2 q] at hcard_eq
          have hmul : 2 = q * q ^ k := (Nat.mul_left_cancel hq.pos hcard_eq).trans (pow_succ' q k)
          have hqdvd2 : q ∣ 2 := ⟨q ^ k, hmul⟩
          have hq2 : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp hqdvd2).resolve_left hq.ne_one
          exact ⟨hq2, hq2⟩
    rcases hqn with ⟨hq2, hn2'⟩
    subst hq2 hn2'
    obtain ⟨z, hz1⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp
        ((Subgroup.nontrivial_iff_ne_bot (Subgroup.center F)).mp hFp.center_nontrivial)
    have ha_ne1 : (DihedralGroup.r (1 : ZMod 2)) ≠ 1 := fun h ↦ by
      rw [DihedralGroup.one_def] at h
      cases h
    have hb_ne1 : (DihedralGroup.sr (0 : ZMod 2)) ≠ 1 := fun h ↦ by
      rw [DihedralGroup.one_def] at h
      cases h
    have hab_ne : (DihedralGroup.r (1 : ZMod 2)) ≠ DihedralGroup.sr (0 : ZMod 2) := fun h ↦ by
      cases h
    have ha_sq : (DihedralGroup.r (1 : ZMod 2)) ^ 2 = 1 := by
      rw [sq, DihedralGroup.r_mul_r, show (1 : ZMod 2) + 1 = 0 from rfl, DihedralGroup.one_def]
    have hb_sq : (DihedralGroup.sr (0 : ZMod 2)) ^ 2 = 1 := by
      rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
    let g₁ : H := e.symm (DihedralGroup.r (1 : ZMod 2))
    let g₂ : H := e.symm (DihedralGroup.sr (0 : ZMod 2))
    have hg₁1 : g₁ ≠ 1 := fun h ↦ ha_ne1 (e.symm.injective (h.trans (map_one e.symm).symm))
    have hg₂1 : g₂ ≠ 1 := fun h ↦ hb_ne1 (e.symm.injective (h.trans (map_one e.symm).symm))
    have hg₁₂ : g₁ ≠ g₂ := fun h ↦ hab_ne (e.symm.injective h)
    have hg₁_sq : g₁ ^ 2 = 1 := by rw [← map_pow, ha_sq, map_one]
    have hg₂_sq : g₂ ^ 2 = 1 := by rw [← map_pow, hb_sq, map_one]
    have hinv_act : ∀ g : H, g ≠ 1 → g ^ 2 = 1 → φ g z.1 = z.1⁻¹ := by
      intro g hg hg2
      have hfix_prod : φ g (φ g z.1 * z.1) = φ g z.1 * z.1 := by
        rw [map_mul, ← MulAut.mul_apply, ← map_mul, ← sq, hg2, map_one, MulAut.one_apply]
        exact (Subgroup.mem_center_iff.mp z.2 (φ g z.1)).symm
      exact eq_inv_of_mul_eq_one_left (hfpf g hg (φ g z.1 * z.1) hfix_prod)
    have h12_fix : φ (g₁ * g₂) z.1 = z.1 := by
      rw [map_mul, MulAut.mul_apply, hinv_act g₂ hg₂1 hg₂_sq, map_inv, hinv_act g₁ hg₁1 hg₁_sq,
        inv_inv]
    have hg₁₂_one : g₁ * g₂ = 1 := by
      by_contra hne
      exact hz1 (Subtype.ext (hfpf (g₁ * g₂) hne z.1 h12_fix))
    have hg₁_eq : g₁ = g₂ := by
      have : g₂⁻¹ = g₂ := inv_eq_of_mul_eq_one_right (sq g₂ ▸ hg₂_sq)
      exact (mul_eq_one_iff_eq_inv.mp hg₁₂_one).trans this
    exact hg₁₂ hg₁_eq
  · exfalso
    have hQ : HasPrimeOrderElements (QuaternionGroup n) := (hG.subgroup H).of_mulEquiv e
    have ha1_ne : QuaternionGroup.a (1 : ZMod (2 * n)) ≠ 1 := by
      intro h1
      have hord1 : orderOf (QuaternionGroup.a (1 : ZMod (2 * n))) = 1 := h1 ▸ orderOf_one
      rw [QuaternionGroup.orderOf_a_one] at hord1
      omega
    have hprime := hQ (QuaternionGroup.a (1 : ZMod (2 * n))) ha1_ne
    rw [QuaternionGroup.orderOf_a_one] at hprime
    have hdvd2 : 2 ∣ 2 * n := dvd_mul_right 2 n
    rcases (Nat.dvd_prime hprime).mp hdvd2 with h21 | h2n
    · exact absurd h21 (by omega)
    · exact absurd h2n (by omega)

private def conjProd {G : Type*} [Group G] (a b : G) : ℕ → G
  | 0 => 1
  | m + 1 => conjProd a b m * (b ^ m * a * b⁻¹ ^ m)

private lemma mul_pow_eq_conjProd {G : Type*} [Group G] (a b : G) :
    ∀ m : ℕ, (a * b) ^ m = conjProd a b m * b ^ m
  | 0 => by simp [conjProd]
  | m + 1 => by
    rw [pow_succ, mul_pow_eq_conjProd a b m, conjProd, pow_succ]
    group

private structure CenterAdd (G : Type*) [Group G] (F : Subgroup G) where
  val : ↥(Subgroup.center F)

private def centerAddZsmul {G : Type*} [Group G] (F : Subgroup G) :
    ℤ → CenterAdd G F → CenterAdd G F
  | Int.ofNat n, x => ⟨x.val ^ n⟩
  | Int.negSucc n, x => ⟨(x.val ^ (n + 1))⁻¹⟩

private instance instAddCommGroupCenterAdd (G : Type*) [Group G] (F : Subgroup G) :
    AddCommGroup (CenterAdd G F) where
  add x y := ⟨x.val * y.val⟩
  zero := ⟨1⟩
  neg x := ⟨x.val⁻¹⟩
  add_assoc x y z := congrArg CenterAdd.mk (mul_assoc x.val y.val z.val)
  zero_add x := congrArg CenterAdd.mk (one_mul x.val)
  add_zero x := congrArg CenterAdd.mk (mul_one x.val)
  neg_add_cancel x := congrArg CenterAdd.mk (inv_mul_cancel x.val)
  add_comm x y := congrArg CenterAdd.mk (IsMulCommutative.is_comm.comm x.val y.val)
  nsmul n x := ⟨x.val ^ n⟩
  zsmul := centerAddZsmul F
  nsmul_zero x := congrArg CenterAdd.mk (pow_zero x.val)
  nsmul_succ n x := congrArg CenterAdd.mk (pow_succ x.val n)
  zsmul_zero' x := congrArg CenterAdd.mk (pow_zero x.val)
  zsmul_succ' n x := congrArg CenterAdd.mk (pow_succ x.val n)
  zsmul_neg' _ _ := rfl

@[instance_reducible]
private def centerAddModule {G : Type*} [Group G] (F : Subgroup G) (p : ℕ) [Fact p.Prime]
    (hZp : ∀ z : ↥(Subgroup.center F), z ^ p = 1) : Module (ZMod p) (CenterAdd G F) where
  smul c v := ⟨v.val ^ c.val⟩
  one_smul v := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    change (⟨v.val ^ (1 : ZMod p).val⟩ : CenterAdd G F) = v
    rw [ZMod.val_one, pow_one]
  mul_smul c₁ c₂ v := by
    change (⟨v.val ^ (c₁ * c₂).val⟩ : CenterAdd G F) = ⟨(v.val ^ c₂.val) ^ c₁.val⟩
    rw [ZMod.val_mul, ← pow_mul, Nat.mul_comm c₁.val c₂.val]
    have hpow : ∀ m : ℕ, v.val ^ (m % p) = v.val ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hZp v.val, one_pow, mul_one]
    exact congrArg CenterAdd.mk (hpow (c₂.val * c₁.val))
  smul_zero c := congrArg CenterAdd.mk (one_pow c.val)
  smul_add c u v :=
    congrArg CenterAdd.mk (Commute.mul_pow (IsMulCommutative.is_comm.comm u.val v.val) c.val)
  add_smul c₁ c₂ v := by
    change (⟨v.val ^ (c₁ + c₂).val⟩ : CenterAdd G F) = ⟨v.val ^ c₁.val * v.val ^ c₂.val⟩
    rw [ZMod.val_add, ← pow_add]
    have hpow : ∀ m : ℕ, v.val ^ (m % p) = v.val ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hZp v.val, one_pow, mul_one]
    exact congrArg CenterAdd.mk (hpow (c₁.val + c₂.val))
  zero_smul v := by
    change (⟨v.val ^ (0 : ZMod p).val⟩ : CenterAdd G F) = ⟨1⟩
    rw [ZMod.val_zero, pow_zero]

private lemma exists_sum_pow_ne_zero {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]
    (Ty Tw : V →ₗ[ZMod p] V) (hTyq : Ty ^ q = 1) (hTwr : Tw ^ r = 1)
    (hTy_inj : Function.Injective (Ty - LinearMap.id : V →ₗ[ZMod p] V))
    (t : ℕ) (ht1 : (t : ZMod q) ≠ 1) (htr : (t : ZMod q) ^ r = 1)
    (hcomm : ∀ j : ℕ, Ty.comp (Tw ^ j) = (Tw ^ j).comp (Ty ^ (t ^ j))) :
    ∃ v₀ : V, (∑ j : Fin r, Tw ^ (j : ℕ)) v₀ ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod p)
  let VK := K ⊗[ZMod p] V
  have hVK_nt : Nontrivial VK := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let b := Module.Basis.ofVectorSpace (ZMod p) V
    have hex : ∃ i, b.coord i v₀ ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hv₀ (b.ext_elem fun i ↦ by simpa using hno i)
    obtain ⟨i, hi⟩ := hex
    let fK : VK →ₗ[K] K := (Algebra.TensorProduct.rid (ZMod p) K K).toLinearMap.comp
      ((b.coord i).baseChange K)
    have hne : fK (1 ⊗ₜ[ZMod p] v₀) ≠ 0 := by
      rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgEquiv.toLinearMap_apply,
        Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
      simpa only [map_zero] using (algebraMap (ZMod p) K).injective.ne hi
    exact ⟨⟨1 ⊗ₜ[ZMod p] v₀, 0, fun h ↦ hne (by rw [h, map_zero])⟩⟩
  let TyK : Module.End K VK := Ty.baseChange K
  let TwK : Module.End K VK := Tw.baseChange K
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue TyK
  obtain ⟨u₀, hu₀_eig⟩ := hlam.exists_hasEigenvector
  have hu₀_ne : u₀ ≠ 0 := hu₀_eig.2
  have hTyqK : TyK ^ q = 1 := by
    change (Ty.baseChange K) ^ q = 1
    rw [← LinearMap.baseChange_pow, hTyq, LinearMap.baseChange_one]
  have hlamq : lam ^ q = 1 := by
    have h1 : (TyK ^ q) u₀ = lam ^ q • u₀ := hu₀_eig.pow_apply q
    rw [hTyqK, one_apply_eq_self] at h1
    have hsub : (lam ^ q - 1) • u₀ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu₀_ne)
  have hlam1 : lam ≠ 1 := by
    rintro rfl
    have heig1 : ((Ty - LinearMap.id).baseChange K) u₀ = 0 := by
      rw [LinearMap.baseChange_sub, show (LinearMap.id : V →ₗ[ZMod p] V) = 1 from rfl,
        LinearMap.baseChange_one, LinearMap.sub_apply, one_apply_eq_self,
        hu₀_eig.apply_eq_smul, one_smul, sub_self]
    let eV : V ≃ₗ[ZMod p] V := LinearEquiv.ofInjectiveEndo (Ty - LinearMap.id) hTy_inj
    have hcomp :
        (eV.symm.toLinearMap.baseChange K).comp ((Ty - LinearMap.id).baseChange K) = 1 := by
      change (eV.symm.toLinearMap.baseChange K).comp (eV.toLinearMap.baseChange K) = 1
      rw [← LinearMap.baseChange_comp, show eV.symm.toLinearMap.comp eV.toLinearMap = 1 from
        LinearMap.ext fun x ↦ eV.symm_apply_apply x, LinearMap.baseChange_one]
    have h0 := congrArg (fun f : VK →ₗ[K] VK ↦ f u₀) hcomp
    rw [LinearMap.comp_apply, heig1, map_zero, one_apply_eq_self] at h0
    exact hu₀_ne h0.symm
  let lamU : Kˣ :=
    Units.mk0 lam (fun h0 ↦ by rw [h0, zero_pow hq.ne_zero] at hlamq; exact zero_ne_one hlamq)
  have hlamU_ord : orderOf lamU = q := by
    have hq1 : lamU ^ q = 1 := Units.ext hlamq
    have hne1 : lamU ≠ 1 := fun h1 ↦ hlam1 (congrArg Units.val h1)
    exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hq1)).resolve_left
      (orderOf_eq_one_iff.not.mpr hne1)
  have hTwrK : TwK ^ r = 1 := by
    change (Tw.baseChange K) ^ r = 1
    rw [← LinearMap.baseChange_pow, hTwr, LinearMap.baseChange_one]
  let u : Fin r → VK := fun j ↦ (TwK ^ (j : ℕ)) u₀
  have hu_eig : ∀ j : Fin r, TyK.HasEigenvector (lam ^ (t ^ (j : ℕ))) (u j) := by
    intro j
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      have hcomm_K :
          TyK.comp (TwK ^ (j : ℕ)) = (TwK ^ (j : ℕ)).comp (TyK ^ (t ^ (j : ℕ))) := by
        change (Ty.baseChange K).comp ((Tw.baseChange K) ^ (j : ℕ)) =
          ((Tw.baseChange K) ^ (j : ℕ)).comp ((Ty.baseChange K) ^ (t ^ (j : ℕ)))
        simp_rw [← LinearMap.baseChange_pow, ← LinearMap.baseChange_comp, hcomm j]
      have happ := congrArg (fun f : Module.End K VK ↦ f u₀) hcomm_K
      dsimp only [LinearMap.comp_apply, u] at happ ⊢
      rw [happ, hu₀_eig.pow_apply, map_smul]
    · intro h0
      have hpow_r : (TwK ^ r) u₀ = 0 := by
        have hsub : (j : ℕ) ≤ r := Nat.le_of_lt j.2
        rw [← Nat.sub_add_cancel hsub, pow_add, mul_apply_eq_comp]
        change (TwK ^ (r - (j : ℕ))) (u j) = 0
        rw [h0, map_zero]
      rw [hTwrK, one_apply_eq_self] at hpow_r
      exact hu₀_ne hpow_r
  have hμ_inj : Function.Injective (fun j : Fin r ↦ lam ^ (t ^ (j : ℕ))) := by
    intro a b hab
    wlog hab_le : (a : ℕ) ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge hab_le)).symm
    have hU : lamU ^ (t ^ (a : ℕ)) = lamU ^ (t ^ (b : ℕ)) := Units.ext hab
    have ht_pos : 1 ≤ t := by
      by_contra ht0
      have ht_eq0 : t = 0 := by omega
      rw [ht_eq0, Nat.cast_zero, zero_pow hr.ne_zero] at htr
      exact zero_ne_one htr
    have hpow_le : t ^ (a : ℕ) ≤ t ^ (b : ℕ) := Nat.pow_le_pow_right ht_pos hab_le
    have hU1 : lamU ^ (t ^ (b : ℕ) - t ^ (a : ℕ)) = 1 := by
      have hmul : lamU ^ (t ^ (a : ℕ)) * lamU ^ (t ^ (b : ℕ) - t ^ (a : ℕ)) =
          lamU ^ (t ^ (a : ℕ)) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hpow_le, mul_one, hU]
      exact mul_left_cancel hmul
    have hdvd : q ∣ t ^ (b : ℕ) - t ^ (a : ℕ) := hlamU_ord ▸ orderOf_dvd_of_pow_eq_one hU1
    have hmod : (t ^ (b : ℕ) : ℕ) ≡ t ^ (a : ℕ) [MOD q] :=
      ((Nat.modEq_iff_dvd' hpow_le).mpr hdvd).symm
    have hzmod : (t : ZMod q) ^ (b : ℕ) = (t : ZMod q) ^ (a : ℕ) := by
      have hcast := (ZMod.natCast_eq_natCast_iff (t ^ (b : ℕ)) (t ^ (a : ℕ)) q).mpr hmod
      push_cast at hcast
      exact hcast
    have hsub_add : (b : ℕ) = (a : ℕ) + ((b : ℕ) - (a : ℕ)) := (Nat.add_sub_of_le hab_le).symm
    rw [hsub_add, pow_add] at hzmod
    have ht_ne0 : (t : ZMod q) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hr.ne_zero] at htr
      exact zero_ne_one htr
    have hdiff1 : (t : ZMod q) ^ ((b : ℕ) - (a : ℕ)) = 1 :=
      mul_left_cancel₀ (pow_ne_zero (a : ℕ) ht_ne0) (hzmod.trans (mul_one _).symm)
    by_contra hab_ne
    have hlt : 0 < (b : ℕ) - (a : ℕ) := Nat.sub_pos_of_lt (lt_of_le_of_ne hab_le
      (fun h ↦ hab_ne (Fin.ext h)))
    have hlt_r : (b : ℕ) - (a : ℕ) < r := by omega
    have hord_dvd1 : orderOf (t : ZMod q) ∣ (b : ℕ) - (a : ℕ) :=
      orderOf_dvd_of_pow_eq_one hdiff1
    have hord_dvd2 : orderOf (t : ZMod q) ∣ r := orderOf_dvd_of_pow_eq_one htr
    have hcop : Nat.Coprime ((b : ℕ) - (a : ℕ)) r :=
      (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hlt hlt_r)).symm
    have hord1 : orderOf (t : ZMod q) = 1 := Nat.eq_one_of_dvd_coprimes hcop hord_dvd1 hord_dvd2
    exact ht1 (orderOf_eq_one_iff.mp hord1)
  have hli : LinearIndependent K u :=
    TyK.eigenvectors_linearIndependent' (fun j : Fin r ↦ lam ^ (t ^ (j : ℕ))) hμ_inj u hu_eig
  have hsum_ne : (∑ j : Fin r, (1 : K) • u j) ≠ 0 := by
    intro hsum
    have h1 := (Fintype.linearIndependent_iff.mp hli) (fun _ ↦ 1) hsum ⟨0, hr.pos⟩
    exact one_ne_zero h1
  let sumTw : V →ₗ[ZMod p] V := ∑ j : Fin r, Tw ^ (j : ℕ)
  have hsumTw_ne : sumTw ≠ 0 := by
    intro h0
    have hsumK : sumTw.baseChange K = ∑ j : Fin r, TwK ^ (j : ℕ) := by
      change (∑ j ∈ (Finset.univ : Finset (Fin r)), Tw ^ (j : ℕ)).baseChange K =
        ∑ j ∈ (Finset.univ : Finset (Fin r)), TwK ^ (j : ℕ)
      induction (Finset.univ : Finset (Fin r)) using Finset.induction with
      | empty => simp [LinearMap.baseChange_zero]
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, LinearMap.baseChange_add,
          LinearMap.baseChange_pow, ih]
    have happ := congrArg (fun f : V →ₗ[ZMod p] V ↦ (f.baseChange K) u₀) h0
    rw [LinearMap.baseChange_zero, LinearMap.zero_apply, hsumK, LinearMap.sum_apply] at happ
    exact hsum_ne (by simpa [u] using happ)
  by_contra hno
  push Not at hno
  exact hsumTw_ne (LinearMap.ext hno)

private lemma normalizer_sylow_complement_eq_self {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {F Q : Subgroup G} [F.Normal] (hF_ne : F ≠ ⊥) (hFp : IsPGroup p F)
    (hFexp : Monoid.exponent F = p) (hQ_card : Nat.card Q = q) (hFQ_disj : Disjoint F Q)
    (hfpf : ∀ y : Q, y ≠ 1 → ∀ x : F, y.1 * x.1 * y.1⁻¹ = x.1 → x = 1) :
    Subgroup.normalizer (Q : Set G) = Q := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card hQ_card
  have hQ_comm : IsMulCommutative Q := inferInstance
  have hC_eq : Subgroup.centralizer (Q : Set G) = Q := by
    apply le_antisymm
    · let C := Subgroup.centralizer (Q : Set G)
      have hQC : Q ≤ C := fun x hx y hy ↦ congrArg Subtype.val
        (hQ_comm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
      have hQ_ne : Q ≠ ⊥ := by
        intro hbot
        rw [hbot, Subgroup.card_bot] at hQ_card
        exact hq.ne_one hQ_card.symm
      have hC_ne : C ≠ ⊥ := ne_bot_of_le_ne_bot hQ_ne hQC
      obtain ⟨y₀, hy₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hQ_ne
      have hy₀_ord : orderOf y₀.1 = q := by
        have hp' := hG y₀.1 fun h1 ↦ hy₀ (Subtype.ext h1)
        have hdvd : orderOf y₀.1 ∣ q :=
          hQ_card ▸ Subgroup.orderOf_coe y₀ ▸ orderOf_dvd_natCard y₀
        exact ((Nat.dvd_prime hq).mp hdvd).resolve_left hp'.ne_one
      have hCq : IsPGroup q C := by
        intro x
        by_cases hx : x = 1
        · exact ⟨0, by simp [hx]⟩
        · have hxG : (x : G) ≠ 1 := fun h1 ↦ hx (Subtype.ext h1)
          have hcomm : Commute y₀.1 x.1 := Subgroup.mem_centralizer_iff.mp x.2 y₀.1 y₀.2
          have hord : orderOf x.1 = q := by
            rcases hG.commute_eq_one_or_orderOf_eq hcomm with hy1 | hx1 | heq
            · exact absurd (Subtype.ext hy1) hy₀
            · exact absurd hx1 hxG
            · exact heq.symm.trans hy₀_ord
          exact ⟨1, Subtype.ext (by simp [← hord, pow_orderOf_eq_one])⟩
      have hC_card : Nat.card C = q :=
        card_eq_prime_of_isPGroup_of_fixedPointFree hG hp hq hpq hF_ne hFp hCq hC_ne
      exact (Subgroup.eq_of_le_of_card_ge hQC (by rw [hC_card, hQ_card])).symm.le
    · exact fun x hx y hy ↦ congrArg Subtype.val (hQ_comm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  by_contra hNQ_ne
  let NGQ := Subgroup.normalizer (Q : Set G)
  have hQ_le_NGQ : Q ≤ NGQ := Subgroup.le_normalizer
  have hQ_lt_NGQ : Q < NGQ := lt_of_le_of_ne hQ_le_NGQ (Ne.symm hNQ_ne)
  let φ : ↥NGQ →* MulAut ↥Q := Q.normalizerMonoidHom
  have hker : φ.ker = Q.subgroupOf NGQ := by
    ext x
    have hmemC : x.1 ∈ Subgroup.centralizer (Q : Set G) ↔ x.1 ∈ Q := by rw [hC_eq]
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← hmemC, Subgroup.mem_centralizer_iff]
    constructor
    · intro hx y hy
      have hev := congrArg (fun ψ : MulAut ↥Q ↦ (ψ ⟨y, hy⟩ : G)) hx
      exact (mul_inv_eq_iff_eq_mul.mp hev).symm
    · intro hx
      ext ⟨y, hy⟩
      exact mul_inv_eq_iff_eq_mul.mpr (hx y hy).symm
  let Qbar := ↥NGQ ⧸ Q.subgroupOf NGQ
  have hQbar_nt : Nontrivial Qbar := by
    rw [QuotientGroup.nontrivial_iff]
    intro htop
    apply hQ_lt_NGQ.not_ge
    intro x hx
    have hmem : (⟨x, hx⟩ : NGQ) ∈ Q.subgroupOf NGQ := htop ▸ Subgroup.mem_top _
    exact hmem
  let eQbar : Qbar ≃* φ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  have hdvd_q1 : Nat.card Qbar ∣ q - 1 := by
    rw [Nat.card_congr eQbar.toEquiv]
    have hdvd1 : Nat.card φ.range ∣ Nat.card (MulAut ↥Q) := Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv ↥Q).toEquiv,
      Nat.card_eq_fintype_card (α := (ZMod (Nat.card ↥Q))ˣ), ZMod.card_units_eq_totient,
      hQ_card, Nat.totient_prime hq] at hdvd1
    exact hdvd1
  have hQbar_gt1 : 1 < Nat.card Qbar := Finite.one_lt_card
  let r := (Nat.card Qbar).minFac
  have hr : r.Prime := Nat.minFac_prime hQbar_gt1.ne'
  have hr_dvd : r ∣ Nat.card Qbar := Nat.minFac_dvd _
  have hr_dvd_q1 : r ∣ q - 1 := hr_dvd.trans hdvd_q1
  have hrq : r ≠ q := by
    intro hr_eq
    rw [hr_eq] at hr_dvd_q1
    have hq_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
    have hle : q ≤ q - 1 := Nat.le_of_dvd hq_pos hr_dvd_q1
    omega
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' r hr_dvd
  obtain ⟨wNG, rfl⟩ := QuotientGroup.mk_surjective u
  let w : G := wNG.1
  have hwQ : w ∉ Q := by
    intro hw
    have hu1 : (QuotientGroup.mk wNG : Qbar) = 1 := (QuotientGroup.eq_one_iff wNG).mpr hw
    rw [hu1, orderOf_one] at hu_ord
    exact hr.ne_one hu_ord.symm
  have hw1 : w ≠ 1 := fun h1 ↦ hwQ (h1 ▸ Q.one_mem)
  have hw_prime : (orderOf w).Prime := hG w hw1
  have hw_ord : orderOf w = r := by
    have hdvd_w : r ∣ orderOf w := by
      rw [← hu_ord]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [← QuotientGroup.mk_pow]
      have hpow1 : wNG ^ orderOf w = 1 := by
        ext1
        rw [Subgroup.coe_pow, Subgroup.coe_one]
        exact pow_orderOf_eq_one w
      rw [hpow1, QuotientGroup.mk_one]
    exact ((Nat.dvd_prime hw_prime).mp hdvd_w).resolve_left hr.ne_one |>.symm
  have hwF : w ∉ F := by
    intro hwF
    have hwC : w ∈ Subgroup.centralizer (Q : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      have hmemF : y * w⁻¹ * y⁻¹ * w ∈ F := by
        have h1 : y * w⁻¹ * y⁻¹ ∈ F := ‹F.Normal›.conj_mem w⁻¹ (F.inv_mem hwF) y
        exact F.mul_mem h1 hwF
      have hmemQ : y * (w⁻¹ * y⁻¹ * w) ∈ Q := by
        have h1 : w⁻¹ * y⁻¹ * w ∈ Q := by
          simpa [w] using (Subgroup.mem_normalizer_iff.mp (NGQ.inv_mem wNG.2) y⁻¹).mp (Q.inv_mem hy)
        exact Q.mul_mem hy h1
      have heq_assoc : y * w⁻¹ * y⁻¹ * w = y * (w⁻¹ * y⁻¹ * w) := by group
      have hone : y * w⁻¹ * y⁻¹ * w = 1 :=
        Subgroup.disjoint_def.mp hFQ_disj hmemF (heq_assoc ▸ hmemQ)
      have hy_eq : y = w⁻¹ * y * w := by
        calc y = (y * w⁻¹ * y⁻¹ * w) * (w⁻¹ * y * w) := by group
          _ = w⁻¹ * y * w := by rw [hone, one_mul]
      calc y * w = w * (w⁻¹ * y * w) := by group
        _ = w * y := by rw [← hy_eq]
    exact hwQ (hC_eq ▸ hwC)
  have : Nontrivial F := (Subgroup.nontrivial_iff_ne_bot F).mpr hF_ne
  have : Nontrivial ↥(Subgroup.center F) := hFp.center_nontrivial
  let V := CenterAdd G F
  let eV : V ≃ ↥(Subgroup.center F) := ⟨CenterAdd.val, CenterAdd.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : Finite V := Finite.of_equiv _ eV.symm
  have : Nontrivial V := ⟨⟨⟨1⟩, ⟨(exists_ne (1 : ↥(Subgroup.center F))).choose⟩,
    fun h ↦ (exists_ne (1 : ↥(Subgroup.center F))).choose_spec
      (congrArg CenterAdd.val h).symm⟩⟩
  have hZ_norm : ((Subgroup.center F).map F.subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  have hZ_conj : ∀ (g : G) (z : ↥(Subgroup.center F)),
      g * z.1.1 * g⁻¹ ∈ (Subgroup.center F).map F.subtype := fun g z ↦
    hZ_norm.conj_mem z.1.1 ⟨z.1, z.2, rfl⟩ g
  let conjZ : G →* MulAut ↥(Subgroup.center F) :=
    { toFun := fun g ↦
        { toFun := fun z ↦
            ⟨⟨g * z.1.1 * g⁻¹, ‹F.Normal›.conj_mem z.1.1 z.1.2 g⟩,
              Subgroup.mem_center_iff.mpr fun x ↦ by
                obtain ⟨z', hz', hz'eq⟩ := Subgroup.mem_map.mp (hZ_conj g z)
                have hzz' : (⟨g * z.1.1 * g⁻¹, ‹F.Normal›.conj_mem z.1.1 z.1.2 g⟩ : F) = z' :=
                  Subtype.ext hz'eq.symm
                rw [hzz']
                exact Subgroup.mem_center_iff.mp hz' x⟩
          invFun := fun z ↦
            ⟨⟨g⁻¹ * z.1.1 * g, by simpa using ‹F.Normal›.conj_mem z.1.1 z.1.2 g⁻¹⟩,
              Subgroup.mem_center_iff.mpr fun x ↦ by
                obtain ⟨z', hz', hz'eq⟩ := Subgroup.mem_map.mp (hZ_conj g⁻¹ z)
                have hzz' : (⟨g⁻¹ * z.1.1 * g,
                    by simpa using ‹F.Normal›.conj_mem z.1.1 z.1.2 g⁻¹⟩ : F) = z' :=
                  Subtype.ext (by simpa using hz'eq.symm)
                rw [hzz']
                exact Subgroup.mem_center_iff.mp hz' x⟩
          left_inv := fun z ↦ Subtype.ext (Subtype.ext (by group))
          right_inv := fun z ↦ Subtype.ext (Subtype.ext (by group))
          map_mul' := fun z₁ z₂ ↦ Subtype.ext (Subtype.ext (by
            change g * (z₁.1.1 * z₂.1.1) * g⁻¹ = (g * z₁.1.1 * g⁻¹) * (g * z₂.1.1 * g⁻¹)
            group)) }
      map_one' := by ext z; simp
      map_mul' := fun g₁ g₂ ↦ by ext z; simp [mul_assoc] }
  have hZ_pow_p : ∀ z : ↥(Subgroup.center F), z ^ p = 1 := fun z ↦ by
    ext1
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← hFexp, Monoid.pow_exponent_eq_one]
  let _ : Module (ZMod p) V := centerAddModule F p hZ_pow_p
  let toEnd (g : G) : V →ₗ[ZMod p] V :=
    { toFun := fun v ↦ ⟨conjZ g v.val⟩
      map_add' := fun u v ↦ congrArg CenterAdd.mk ((conjZ g).map_mul u.val v.val)
      map_smul' := fun c v ↦ congrArg CenterAdd.mk (map_pow (conjZ g) v.val c.val) }
  let T : G →* (V →ₗ[ZMod p] V) :=
    { toFun := toEnd
      map_one' := by
        change toEnd 1 = (LinearMap.id : V →ₗ[ZMod p] V)
        ext v
        change (⟨conjZ 1 v.val⟩ : V) = v
        rw [conjZ.map_one, MulAut.one_apply]
      map_mul' := fun g₁ g₂ ↦ by
        change toEnd (g₁ * g₂) = (toEnd g₁).comp (toEnd g₂)
        ext v
        change (⟨conjZ (g₁ * g₂) v.val⟩ : V) = ⟨conjZ g₁ (conjZ g₂ v.val)⟩
        rw [conjZ.map_mul, MulAut.mul_apply] }
  obtain ⟨y₀, hy₀_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQ_cyc
  have hy₀ : y₀ ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot] at hy₀_gen
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (hQ_card ▸ hq.one_lt)
    exact bot_ne_top hy₀_gen
  have hy₀_ord : orderOf y₀ = q := by
    have hp' := hG y₀.1 fun h1 ↦ hy₀ (Subtype.ext h1)
    rw [Subgroup.orderOf_coe] at hp'
    exact ((Nat.dvd_prime hq).mp (hQ_card ▸ orderOf_dvd_natCard y₀)).resolve_left hp'.ne_one
  have hy₀_pow : y₀.1 ^ q = 1 := by
    rw [← Subgroup.coe_pow, ← hy₀_ord, pow_orderOf_eq_one, Subgroup.coe_one]
  have hwy₀_mem : w⁻¹ * y₀.1 * w ∈ Q := by
    simpa [w] using (Subgroup.mem_normalizer_iff.mp (NGQ.inv_mem wNG.2) y₀.1).mp y₀.2
  obtain ⟨m, hm⟩ :=
    Subgroup.mem_zpowers_iff.mp (hy₀_gen ▸ Subgroup.mem_top (⟨w⁻¹ * y₀.1 * w, hwy₀_mem⟩ : Q))
  have hm_val : y₀.1 ^ m = w⁻¹ * y₀.1 * w := congrArg Subtype.val hm
  let t : ℕ := (m % (q : ℤ)).toNat
  have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
  have hyt : w⁻¹ * y₀.1 * w = y₀.1 ^ t := by
    have hmod : y₀.1 ^ m = y₀.1 ^ (m % (q : ℤ)) := by
      have hzpow := zpow_mod_orderOf y₀.1 m
      rw [Subgroup.orderOf_coe y₀, hy₀_ord] at hzpow
      exact hzpow.symm
    have hnonneg : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m hq_pos.ne'
    have hcoe : (t : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [← hm_val, hmod, ← hcoe, zpow_natCast]
  have ht1 : (t : ZMod q) ≠ 1 := by
    intro ht_eq
    have hmod : ((t : ℤ)) ≡ (1 : ℤ) [ZMOD q] :=
      (ZMod.intCast_eq_intCast_iff t 1 q).mp (by simpa using ht_eq)
    obtain ⟨k, hk⟩ := dvd_sub_comm.mp (Int.modEq_iff_dvd.mp hmod)
    have hyt1 : y₀.1 ^ t = y₀.1 := by
      have hk' : (t : ℤ) = 1 + (q : ℤ) * k := sub_eq_iff_eq_add'.mp hk
      have hz1 : (y₀.1 : G) ^ (t : ℤ) = y₀.1 ^ (1 + (q : ℤ) * k) := by rw [hk']
      rw [← zpow_natCast, hz1, zpow_add, zpow_one, zpow_mul, zpow_natCast, hy₀_pow, one_zpow,
        mul_one]
    have hw_comm_y₀ : w * y₀.1 = y₀.1 * w := by
      rw [hyt1] at hyt
      calc w * y₀.1 = w * (w⁻¹ * y₀.1 * w) := by rw [hyt]
        _ = y₀.1 * w := by group
    have hwC : w ∈ Subgroup.centralizer (Q : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      obtain ⟨k, hk⟩ :=
        Subgroup.mem_zpowers_iff.mp (hy₀_gen ▸ Subgroup.mem_top (⟨y, hy⟩ : Q))
      have hky : y = y₀.1 ^ k := by rw [← Subgroup.coe_zpow, hk]
      rw [hky]
      exact (Commute.zpow_right hw_comm_y₀ k).eq.symm
    exact hwQ (hC_eq ▸ hwC)
  have hyw_conj : ∀ j : ℕ, y₀.1 * w ^ j = w ^ j * y₀.1 ^ (t ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc (w ^ j), pow_succ']
      have hconj_pow : ∀ (a b : G) (n : ℕ), (a⁻¹ * b * a) ^ n = a⁻¹ * b ^ n * a := fun a b n ↦ by
        induction n with
        | zero => simp
        | succ n ih' => rw [pow_succ, pow_succ, ih']; group
      have hpow_conj : y₀.1 ^ (t ^ j) * w = w * (w⁻¹ * y₀.1 * w) ^ (t ^ j) := by
        rw [hconj_pow]
        group
      rw [hpow_conj, hyt, ← pow_mul, ← pow_succ', ← mul_assoc]
  have htr : (t : ZMod q) ^ r = 1 := by
    have hyr := hyw_conj r
    have hwr : w ^ r = 1 := hw_ord ▸ pow_orderOf_eq_one w
    rw [hwr, mul_one, one_mul] at hyr
    have hdvd : orderOf y₀.1 ∣ t ^ r - 1 := by
      rcases Nat.eq_zero_or_pos (t ^ r) with h0 | hpos
      · rw [h0, Nat.zero_sub, orderOf_dvd_iff_pow_eq_one, pow_zero]
      · exact (orderOf_dvd_iff_pow_eq_one).mpr
          (mul_left_cancel (a := y₀.1)
            (by rw [← pow_succ', Nat.sub_add_cancel hpos, ← hyr, mul_one]))
    rw [Subgroup.orderOf_coe y₀, hy₀_ord] at hdvd
    have hpos : 1 ≤ t ^ r := Nat.one_le_pow r t (by
      by_contra ht0
      have ht_eq0 : t = 0 := by omega
      rw [ht_eq0, zero_pow hr.ne_zero, pow_zero] at hyr
      exact hy₀ (Subtype.ext hyr))
    have hmod : (t ^ r : ℕ) ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm
    simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff (t ^ r) 1 q).mpr hmod
  have hTy_inj : Function.Injective (T y₀.1 - (LinearMap.id : V →ₗ[ZMod p] V)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    have hfix : y₀.1 * v.val.1.1 * y₀.1⁻¹ = v.val.1.1 := congrArg (fun z : V ↦ z.val.1.1) hv
    have h1 : v.val.1 = 1 := hfpf y₀ hy₀ v.val.1 hfix
    exact congrArg CenterAdd.mk (Subtype.ext h1)
  have hTyq : (T y₀.1) ^ q = 1 := by
    rw [← map_pow, hy₀_pow, map_one]
  have hTwr : (T w) ^ r = 1 := by
    rw [← map_pow, ← hw_ord, pow_orderOf_eq_one, map_one]
  have hcomm_T : ∀ j : ℕ, (T y₀.1).comp ((T w) ^ j) = ((T w) ^ j).comp ((T y₀.1) ^ (t ^ j)) :=
    fun j ↦ by
      change T y₀.1 * (T w) ^ j = (T w) ^ j * (T y₀.1) ^ (t ^ j)
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hyw_conj j]
  obtain ⟨v, hv₀⟩ :=
    exists_sum_pow_ne_zero hp hq hr (T y₀.1) (T w) hTyq hTwr hTy_inj t ht1 htr hcomm_T
  have hv_prod : conjProd v.val.1.1 w r ≠ 1 := by
    intro hprod1
    apply hv₀
    have hsum_eq : (∑ j : Fin r, (T w) ^ (j : ℕ)) v =
        ∑ j ∈ Finset.range r, (⟨conjZ (w ^ j) v.val⟩ : V) := by
      rw [LinearMap.sum_apply]
      have hpow_T : ∀ (m : ℕ) (x : V), ((T w) ^ m) x = ⟨conjZ (w ^ m) x.val⟩ := fun m x ↦ by
        rw [← map_pow]; rfl
      simp_rw [hpow_T]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ (⟨conjZ (w ^ j) v.val⟩ : V)) r
    have hadd_coe : ∀ a b : V, ((a + b).val.1 : G) = (a.val.1 : G) * (b.val.1 : G) :=
      fun _ _ ↦ rfl
    have hcoe_sum : ∀ m : ℕ,
        ((∑ j ∈ Finset.range m, (⟨conjZ (w ^ j) v.val⟩ : V)).val.1 : G) =
          conjProd v.val.1.1 w m := by
      intro m
      induction m with
      | zero => simp [conjProd]; rfl
      | succ m ih =>
        rw [Finset.sum_range_succ, hadd_coe, ih, conjProd, inv_pow]
        rfl
    rw [hsum_eq]
    exact congrArg CenterAdd.mk (Subtype.ext (Subtype.ext ((hcoe_sum r).trans hprod1)))
  let x : G := v.val.1.1 * w
  have hxr : x ^ r = conjProd v.val.1.1 w r := by
    rw [mul_pow_eq_conjProd v.val.1.1 w r, ← hw_ord, pow_orderOf_eq_one, mul_one]
  have hxr_ne : x ^ r ≠ 1 := hxr ▸ hv_prod
  have hx1 : x ≠ 1 := fun h1 ↦ hxr_ne (by rw [h1, one_pow])
  have hxr_memF : x ^ r ∈ F := by
    rw [hxr]
    have hmem_conj : ∀ m : ℕ, conjProd v.val.1.1 w m ∈ F := by
      intro m
      induction m with
      | zero => exact F.one_mem
      | succ m ih =>
        rw [conjProd]
        refine F.mul_mem ih ?_
        have hconj : w ^ m * v.val.1.1 * (w⁻¹) ^ m = w ^ m * v.val.1.1 * (w ^ m)⁻¹ := by
          rw [inv_pow]
        rw [hconj]
        exact ‹F.Normal›.conj_mem v.val.1.1 v.val.1.2 (w ^ m)
    exact hmem_conj r
  have hxrp : x ^ (r * p) = 1 := by
    rw [pow_mul, ← hFexp]
    exact congrArg Subtype.val (Monoid.pow_exponent_eq_one ⟨x ^ r, hxr_memF⟩)
  have hx_prime : (orderOf x).Prime := hG x hx1
  have hx_dvd : orderOf x ∣ r * p := orderOf_dvd_of_pow_eq_one hxrp
  rcases hx_prime.dvd_mul.mp hx_dvd with hdvd_r | hdvd_p
  · have hord_r : orderOf x = r :=
      ((Nat.dvd_prime hr).mp hdvd_r).resolve_left hx_prime.ne_one
    exact hxr_ne (hord_r ▸ pow_orderOf_eq_one x)
  · have hord_p : orderOf x = p :=
      ((Nat.dvd_prime hp).mp hdvd_p).resolve_left hx_prime.ne_one
    have hxp : x ^ p = 1 := hord_p ▸ pow_orderOf_eq_one x
    by_cases hpr : p = r
    · exact hxr_ne (hpr ▸ hxp)
    · have hmk_w_ne : (QuotientGroup.mk w : G ⧸ F) ≠ 1 :=
        fun h1 ↦ hwF ((QuotientGroup.eq_one_iff w).mp h1)
      have hmk_w_ord : orderOf (QuotientGroup.mk w : G ⧸ F) = r := by
        have hdvd : orderOf (QuotientGroup.mk w : G ⧸ F) ∣ r :=
          orderOf_dvd_of_pow_eq_one (by
            rw [← QuotientGroup.mk_pow, ← hw_ord, pow_orderOf_eq_one, QuotientGroup.mk_one])
        exact ((Nat.dvd_prime hr).mp hdvd).resolve_left
          (orderOf_eq_one_iff.not.mpr hmk_w_ne)
      have hmk_xp : (QuotientGroup.mk w : G ⧸ F) ^ p = 1 := by
        have hmk_x : (QuotientGroup.mk x : G ⧸ F) = QuotientGroup.mk w := by
          change QuotientGroup.mk (v.val.1.1 * w) = QuotientGroup.mk w
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v.val.1.1).mpr v.val.1.2, one_mul]
        rw [← hmk_x, ← QuotientGroup.mk_pow, hxp, QuotientGroup.mk_one]
      have hrdvd_p : r ∣ p := hmk_w_ord ▸ orderOf_dvd_of_pow_eq_one hmk_xp
      exact hpr (((Nat.dvd_prime hp).mp hrdvd_p).resolve_left hr.ne_one).symm

/-- A finite group whose nontrivial elements have prime order is solvable and non-nilpotent if and
only if it is a Frobenius group whose kernel is a normal Sylow $p$-subgroup of exponent $p$ and
whose complement is a Sylow $q$-subgroup of prime order $q \ne p$. -/
theorem isSolvable_and_not_isNilpotent_iff_frobenius {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) :
    (Group.IsSolvable G ∧ ¬ Group.IsNilpotent G) ↔
      ∃ (p q : ℕ) (P Q : Subgroup G) (hQ : TauCeti.IsFrobeniusComplement Q),
        p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∃ S : Sylow p G, (S : Subgroup G) = P) ∧
          IsPGroup p P ∧ Monoid.exponent P = p ∧ (∃ S : Sylow q G, (S : Subgroup G) = Q) ∧
          Nat.card Q = q ∧ P = TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup := by
  classical
  constructor
  · rintro ⟨hsolv, hnilp⟩
    have hnt : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnilp CommGroup.isNilpotent
    let F : Subgroup G := Subgroup.fittingSubgroup G
    have hF_norm : F.Normal := Subgroup.instNormalFittingSubgroup
    have hF_nil : Group.IsNilpotent F := Subgroup.instIsNilpotentFittingSubgroup
    have hF_ne_bot : F ≠ ⊥ := Subgroup.fittingSubgroup_ne_bot_of_isSolvable
    have hF_nt : Nontrivial F := (Subgroup.nontrivial_iff_ne_bot F).mpr hF_ne_bot
    have hF_ne_top : F ≠ ⊤ := fun htop ↦
      hnilp (Subgroup.fittingSubgroup_eq_top_iff.mp htop)
    obtain ⟨p, hp, hFp, hFexp⟩ :=
      (isNilpotent_iff_of_hasPrimeOrderElements (hG.subgroup F)).mp hF_nil
    have : Fact p.Prime := ⟨hp⟩
    have hCF : Subgroup.centralizer (F : Set G) ≤ F :=
      Subgroup.centralizer_fittingSubgroup_le_of_isSolvable
    have hGF_nt : Nontrivial (G ⧸ F) := QuotientGroup.nontrivial_iff.mpr hF_ne_top
    obtain ⟨Nbar, hNbar_atom, -⟩ :=
      (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup (G ⧸ F))).resolve_left top_ne_bot
    have hNbar_min : PaperLib.Subgroup.IsMinimalNormal Nbar.toSubgroup :=
      (PaperLib.NormalSubgroup.isAtom_iff Nbar).mp hNbar_atom
    obtain ⟨_, q, hq, hNbar_q, _⟩ := hNbar_min.exists_prime_isPGroup_exponent_of_isSolvable
    have : Fact q.Prime := ⟨hq⟩
    let N : Subgroup G := Nbar.toSubgroup.comap (QuotientGroup.mk' F)
    have hN_norm : N.Normal := Nbar.isNormal'.comap _
    have hFN : F ≤ N := (QuotientGroup.ker_mk' F).symm.le.trans (MonoidHom.ker_le_comap _ _)
    have hN_map : N.map (QuotientGroup.mk' F) = Nbar.toSubgroup :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective F) _
    let eNF := quotientSubgroupOfEquivMapQuotient F N
    have hNF_q : IsPGroup q (↥N ⧸ F.subgroupOf N) :=
      (hN_map ▸ hNbar_q).of_equiv eNF.symm
    have hpq : p ≠ q := by
      rintro rfl
      have hFsub_p : IsPGroup p (F.subgroupOf N) :=
        hFp.of_equiv (Subgroup.subgroupOfEquivOfLe hFN).symm
      have hNp : IsPGroup p N := IsPGroup.of_subgroup_of_quotient hFsub_p hNF_q
      have hN_nil : Group.IsNilpotent N := hNp.isNilpotent
      have hNF_le : N ≤ F := Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
      have hbot : Nbar.toSubgroup = ⊥ := by
        rw [← hN_map, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
        exact hNF_le
      exact hNbar_min.ne_bot hbot
    have hcop_FN : Nat.Coprime (Nat.card (F.subgroupOf N)) (F.subgroupOf N).index := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hFN).toEquiv]
      obtain ⟨a, ha⟩ := hFp.exists_card_eq
      obtain ⟨b, hb⟩ := hNF_q.exists_card_eq
      rw [ha, hb]
      exact ((Nat.coprime_primes hp hq).mpr hpq).pow a b
    obtain ⟨QN, hQN_comp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_FN
    let Q : Subgroup G := QN.map N.subtype
    have hQN_le : Q ≤ N := Subgroup.map_subtype_le QN
    let eQ : QN ≃* Q := mulEquivSubgroupMapOfInjective N.subtype N.subtype_injective QN
    have hQ_card_eq : Nat.card Q = Nat.card Nbar.toSubgroup := by
      rw [← Nat.card_congr eQ.toEquiv,
        Nat.card_congr (complementQuotientMulEquiv hQN_comp).toEquiv,
        Nat.card_congr eNF.toEquiv, hN_map]
    have hQq : IsPGroup q Q := hNbar_q.of_equiv
      ((MulEquiv.subgroupCongr hN_map.symm).trans
        (eNF.symm.trans ((complementQuotientMulEquiv hQN_comp).symm.trans eQ)))
    have hQ_ne : Q ≠ ⊥ := by
      intro hbot
      have h1 : Nat.card Nbar.toSubgroup = 1 := by
        rw [← hQ_card_eq, hbot, Subgroup.card_bot]
      exact hNbar_min.ne_bot (Subgroup.card_eq_one.mp h1)
    have hQ_card : Nat.card Q = q :=
      card_eq_prime_of_isPGroup_of_fixedPointFree hG hp hq hpq hF_ne_bot hFp hQq hQ_ne
    have hFQ_disj : Disjoint F Q := by
      refine Subgroup.disjoint_def.mpr fun {x} hxF hxQ ↦ ?_
      have hxN : x ∈ N := hQN_le hxQ
      have hmem1 : (⟨x, hxN⟩ : N) ∈ F.subgroupOf N := hxF
      obtain ⟨y, hyQ, hyx⟩ := Subgroup.mem_map.mp hxQ
      have hmem2 : (⟨x, hxN⟩ : N) ∈ QN := (Subtype.ext hyx : y = ⟨x, hxN⟩) ▸ hyQ
      have hone := Subgroup.disjoint_def.mp hQN_comp.disjoint hmem1 hmem2
      exact congrArg Subtype.val hone
    have hfpf : ∀ y : Q, y ≠ 1 → ∀ x : F, y.1 * x.1 * y.1⁻¹ = x.1 → x = 1 := by
      intro y hy x hfix
      have hcomm : Commute y.1 x.1 := by
        rw [commute_iff_eq]
        exact mul_inv_eq_iff_eq_mul.mp hfix
      rcases hG.commute_eq_one_or_orderOf_eq hcomm with hy1 | hx1 | hord
      · exact absurd (Subtype.ext hy1) hy
      · exact Subtype.ext hx1
      · exfalso
        have hy_ord : orderOf y.1 = q := by
          have hp' := hG y.1 fun h1 ↦ hy (Subtype.ext h1)
          have hdvd : orderOf y.1 ∣ q :=
            hQ_card ▸ Subgroup.orderOf_coe y ▸ orderOf_dvd_natCard y
          exact ((Nat.dvd_prime hq).mp hdvd).resolve_left hp'.ne_one
        by_cases hx : x = 1
        · rw [hx, OneMemClass.coe_one, orderOf_one, hy_ord] at hord
          exact hq.ne_one hord
        · have hp' := hG x.1 fun h1 ↦ hx (Subtype.ext h1)
          obtain ⟨k, hk⟩ := hFp x
          have hdvd : orderOf x.1 ∣ p ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
          have hx_ord : orderOf x.1 = p := by
            obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
            rcases m with _ | m
            · rw [pow_zero] at hm
              exact absurd hm hp'.ne_one
            · have : p ∣ orderOf x.1 := hm ▸ dvd_pow_self p (Nat.succ_ne_zero m)
              exact ((Nat.dvd_prime hp').mp this).resolve_left hp.ne_one |>.symm
          rw [hy_ord, hx_ord] at hord
          exact hpq hord.symm
    have hNQ_eq : Subgroup.normalizer (Q : Set G) = Q :=
      normalizer_sylow_complement_eq_self hG hp hq hpq hF_ne_bot hFp hFexp hQ_card hFQ_disj hfpf
    have hq_not_dvd_pow : ∀ a : ℕ, ¬ q ∣ p ^ a := fun a hdvd ↦
      hpq (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one).symm
    have hQN_not_dvd : ¬ q ∣ QN.index := by
      rw [hQN_comp.index_eq_card,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hFN).toEquiv]
      obtain ⟨a, ha⟩ := hFp.exists_card_eq
      rw [ha]
      exact hq_not_dvd_pow a
    let QsylN : Sylow q N := (hQq.of_equiv eQ.symm).toSylow hQN_not_dvd
    have hFrat : Subgroup.normalizer (Q : Set G) ⊔ N = ⊤ :=
      Sylow.normalizer_sup_eq_top QsylN
    have hFQ_sup : F ⊔ Q = ⊤ := by
      have hNFQ : N = F ⊔ Q := by
        apply le_antisymm
        · intro x hx
          have hmem : (⟨x, hx⟩ : N) ∈ F.subgroupOf N ⊔ QN :=
            hQN_comp.sup_eq_top ▸ Subgroup.mem_top _
          rw [← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul] at hmem
          obtain ⟨a, ha, b, hb, hab⟩ := hmem
          have hx_eq : x = a.1 * b.1 := congrArg Subtype.val hab.symm
          rw [hx_eq]
          exact Subgroup.mul_mem_sup ha (Subgroup.mem_map_of_mem N.subtype hb)
        · exact sup_le hFN hQN_le
      rw [hNQ_eq, hNFQ, sup_comm Q (F ⊔ Q), sup_assoc, sup_idem, sup_comm] at hFrat
      rw [sup_comm] at hFrat
      exact hFrat
    have hFQ_comp : F.IsComplement' Q := by
      refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hFQ_disj ?_
      rw [← Subgroup.normal_mul, hFQ_sup, Subgroup.coe_top]
    have hQ_ne_top : Q ≠ ⊤ := fun htop ↦ by
      have hdisj := hFQ_comp.disjoint
      rw [htop, disjoint_top] at hdisj
      exact hF_ne_bot hdisj
    have hQ_frob : TauCeti.IsFrobeniusComplement Q :=
      TauCeti.isFrobeniusComplement_of_isComplement'_of_fixedPointFree
        hFQ_comp hQ_ne hQ_ne_top fun y hy x hfix ↦
          hfpf y hy x ((MulAut.conjNormal_apply y.1 x).symm.trans (congrArg Subtype.val hfix))
    have hF_eq_ker : F = TauCeti.frobeniusKernelSubgroup hQ_frob.isTISubgroup :=
      (TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' hQ_frob.isTISubgroup hFQ_comp).symm
    have hF_not_dvd : ¬ p ∣ F.index := by
      rw [hFQ_comp.symm.index_eq_card, hQ_card]
      exact (Nat.dvd_prime hq).not.mpr fun h ↦
        h.elim (fun h1 ↦ hp.ne_one h1) (fun hpq' ↦ hpq hpq')
    have hQ_not_dvd : ¬ q ∣ Q.index := by
      rw [hFQ_comp.index_eq_card]
      obtain ⟨a, ha⟩ := hFp.exists_card_eq
      rw [ha]
      exact hq_not_dvd_pow a
    exact ⟨p, q, F, Q, hQ_frob, hp, hq, hpq, ⟨hFp.toSylow hF_not_dvd, rfl⟩, hFp, hFexp,
      ⟨hQq.toSylow hQ_not_dvd, rfl⟩, hQ_card, hF_eq_ker⟩
  · rintro ⟨p, q, P, Q, hQ, hp, hq, _, _, hPp, _, ⟨SQ, hSQ⟩, hQ_card, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    have hP_norm : (TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup).Normal :=
      TauCeti.frobeniusKernelSubgroup_normal hQ.isTISubgroup
    have hPQ_comp : (TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup).IsComplement' Q :=
      TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup
    have hP_nil : Group.IsNilpotent (TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup) :=
      hPp.isNilpotent
    have hP_solv : Group.IsSolvable (TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup) :=
      inferInstance
    have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card hQ_card
    have hQ_comm : IsMulCommutative Q := inferInstance
    have hQ_solv : Group.IsSolvable Q := inferInstance
    have hquot_solv : Group.IsSolvable
        (G ⧸ TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup) :=
      (complementQuotientMulEquiv hPQ_comp).isSolvable_congr.mp hQ_solv
    refine ⟨Group.isSolvable_of_subgroup_quotient
      (TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup), fun hnil ↦ ?_⟩
    have hSQ_norm : (SQ : Subgroup G).Normal :=
      Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent SQ
    rw [hSQ] at hSQ_norm
    exact hQ.not_normal hSQ_norm

end SolvableNonNilpotentFrobenius

end Papers.arxiv_2503_22966
