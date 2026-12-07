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

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Group

/-!
# Cyclic Separability of Order Supergraphs of Finite Nilpotent Groups

This module formalizes Theorem 2.5 of Panda and Ray (`arXiv:2501.12307`), characterizing the
finite nilpotent groups `G` whose order supergraph `Group.orderSupergraph G` is cyclically
separable (`SimpleGraph.IsCyclicallySeparable`):

1. **Sylow normality, coprime-order commutation, and `p`-group exponents**: in a finite nilpotent
   group `G`, every Sylow subgroup is normal and unique, elements of prime-power orders for
   distinct primes commute, every finite `p`-group attains its exponent as a power of `p` (so
   `p ^ m ≤ Monoid.exponent P` yields an element of order `p ^ m`), and the `r`-primary part of
   `orderOf g` divides `Monoid.exponent R` for the unique Sylow `r`-subgroup `R` of `G`.
2. **Sufficiency across all prime-factor and Sylow regimes**: constructs disjoint anti-complete
   cliques of size at least `3` in `Group.orderSupergraph G` when `Nat.card G` has at least three
   prime factors or has two prime factors satisfying any of the seven Sylow/exponent conditions.
3. **Structural obstructions and full equivalence**: establishes non-separability in the remaining
   two-prime nilpotent configurations via universal vertex deletion followed by the clique-plus-
   small-set obstruction (Figure 4) or the four-clique chain `X_4 - X_2 - X_6 - X_3` (Figure 5),
   assembling `isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff`.

## Main declarations

* `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff`: sharp
  necessary and sufficient characterization of `(Group.orderSupergraph G).IsCyclicallySeparable`
  for finite nilpotent groups `G` (repaired Theorem 2.5).

## Source correspondence

* `main.tex` (`arXiv:2501.12307v2`, Theorem 2.5, lines 277–375,
  including Figures 4 and 5): `isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff`.

## Formalization notes

* Condition (v) of Theorem 2.5 (`main.tex`, line 284) states that `G` has a Sylow `2`-subgroup
  "of exponent at least `4` and not normal, and a Sylow `3`-subgroup". In a finite nilpotent
  group every Sylow subgroup is normal, making the literal condition vacuously false and omitting
  nilpotent `{2, 3}`-groups such as `C_4 × C_2 × C_3` and `Q_8 × C_3` whose Sylow `2`-subgroup has
  exponent `4` and contains at least two distinct cyclic subgroups of order `4` (counterexamples
  formalized in `Papers/arxiv_2501_12307/NilpotentCounterexamples.lean`). Condition (v) is
  repaired here to require two distinct cyclic subgroups of order `4` in a Sylow `2`-subgroup
  together with a nontrivial Sylow `3`-subgroup.
* In the sufficiency proof of Theorem 2.5, `main.tex` line 295 writes `a^2 b` (instead of
  `a^p b`) for an element of order `p q` when `orderOf a = p^2`, and line 303 writes `a^2 b`
  (instead of `a^3 b`) for an element of order `6` when `orderOf a = 9` and `orderOf b = 2`.
-/

public section

namespace Papers.arxiv_2501_12307

section Helpers

variable {G : Type*} [Group G] [Finite G]

/-! ### 1. Sylow Normality, Coprime-Order Commutation, and `p`-Group Exponents -/

private lemma normal_sylow_of_isNilpotent [Group.IsNilpotent G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) : (P : Subgroup G).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  exact inferInstance

private lemma exists_orderOf_eq_prime {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    ∃ x : G, orderOf x = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact exists_prime_orderOf_dvd_card' p hdvd

private lemma dvd_card_of_sylow_ne_bot {p : ℕ} (hp : p.Prime) {P : Sylow p G}
    (hP : (P : Subgroup G) ≠ ⊥) : p ∣ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnd
  have h1 : Nat.card P = 1 := by
    rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  exact hP (Subgroup.eq_bot_of_card_eq _ h1)

private lemma sylow_ne_bot_of_dvd_card {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (P : Sylow p G) : (P : Subgroup G) ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : 1 ≤ (Nat.card G).factorization p :=
    (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hdvd
  refine (Subgroup.one_lt_card_iff_ne_bot _).mp ?_
  rw [P.card_eq_multiplicity]
  exact one_lt_pow₀ hp.one_lt (by omega)

private lemma commute_of_mem_sylow_of_ne [Group.IsNilpotent G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {P : Sylow p G} {Q : Sylow q G} {x y : G}
    (hx : x ∈ (P : Subgroup G)) (hy : y ∈ (Q : Subgroup G)) : Commute x y := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hPN := normal_sylow_of_isNilpotent hp P
  have hQN := normal_sylow_of_isNilpotent hq Q
  let z : G := x * (y * x⁻¹ * y⁻¹)
  have hzP : z ∈ (P : Subgroup G) := mul_mem hx (hPN.conj_mem x⁻¹ (inv_mem hx) y)
  have hzQ : z ∈ (Q : Subgroup G) := by
    have heq : z = x * y * x⁻¹ * y⁻¹ := by simp [z, mul_assoc]
    exact heq ▸ mul_mem (hQN.conj_mem y hy x) (inv_mem hy)
  obtain ⟨a, ha⟩ := P.isPGroup.exists_orderOf_eq_pow ⟨z, hzP⟩
  obtain ⟨b, hb⟩ := Q.isPGroup.exists_orderOf_eq_pow ⟨z, hzQ⟩
  rw [← Subgroup.orderOf_coe] at ha hb
  have hcop_pq : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  have hcop : (orderOf z).Coprime (orderOf z) := by
    conv_lhs => rw [ha]
    conv_rhs => rw [hb]
    exact hcop_pq.pow a b
  have hz1 : z = 1 := orderOf_eq_one_iff.mp (by simpa [Nat.Coprime] using hcop)
  rw [Commute, SemiconjBy]
  calc x * y = z * (y * x) := by simp [z]; group
    _ = y * x := by rw [hz1, one_mul]

private lemma orderOf_mul_of_primePow_orderOf [Group.IsNilpotent G] {x y : G} {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hx : orderOf x = p ^ a)
    (hy : orderOf y = q ^ b) : orderOf (x * y) = p ^ a * q ^ b := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hP⟩ := (IsPGroup.of_card (G := Subgroup.zpowers x)
    (by rw [Nat.card_zpowers, hx])).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (G := Subgroup.zpowers y)
    (by rw [Nat.card_zpowers, hy])).exists_le_sylow
  have hcomm : Commute x y :=
    commute_of_mem_sylow_of_ne hp hq hpq (hP (Subgroup.mem_zpowers x))
      (hQ (Subgroup.mem_zpowers y))
  have hcop : (orderOf x).Coprime (orderOf y) := by
    rw [hx, hy]
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm).pow a b
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]

private lemma exists_exponent_eq_pow_and_orderOf_eq_of_isPGroup {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hH : IsPGroup p H) :
    ∃ (M : ℕ) (x₀ : H), Monoid.exponent H = p ^ M ∧ orderOf x₀ = p ^ M := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  let _ := Fintype.ofFinite H
  have hord : ∀ x : H, orderOf x = p ^ ((orderOf x).factorization p) := fun x ↦ by
    obtain ⟨k, hk⟩ := hH.exists_orderOf_eq_pow x
    rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
  let f : H → ℕ := fun x ↦ (orderOf x).factorization p
  set M : ℕ := Finset.univ.sup f
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨1, Finset.mem_univ 1⟩ f
  have hx₀_ord : orderOf x₀ = p ^ M := by rw [hord x₀]; exact congrArg (p ^ ·) hx₀.symm
  have hdvd1 : Monoid.exponent H ∣ p ^ M :=
    Monoid.exponent_dvd.mpr fun x ↦
      hord x ▸ Nat.pow_dvd_pow p (Finset.le_sup (f := f) (Finset.mem_univ x))
  exact ⟨M, x₀, Nat.dvd_antisymm hdvd1 (hx₀_ord ▸ Monoid.order_dvd_exponent x₀), hx₀_ord⟩

private lemma exists_orderOf_eq_pow_of_le_exponent_sylow {p m : ℕ} (hp : p.Prime) {P : Sylow p G}
    (hle : p ^ m ≤ Monoid.exponent P) : ∃ a : G, orderOf a = p ^ m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, x₀, hexp, hx₀⟩ := exists_exponent_eq_pow_and_orderOf_eq_of_isPGroup hp P.isPGroup
  have hmM : m ≤ M := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hexp ▸ hle)
  let y : P := x₀ ^ (p ^ (M - m))
  have hy_ord : orderOf y = p ^ m := by
    rw [orderOf_pow, hx₀, Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le M m)),
      Nat.pow_div (Nat.sub_le M m) hp.pos, show M - (M - m) = m by omega]
  exact ⟨y.1, (Subgroup.orderOf_coe y).trans hy_ord⟩

private lemma exists_exponent_eq_pow_of_sylow_ne_bot {p : ℕ} (hp : p.Prime) {P : Sylow p G}
    (hP : (P : Subgroup G) ≠ ⊥) : ∃ M : ℕ, 1 ≤ M ∧ Monoid.exponent P = p ^ M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, -, hexp, -⟩ := exists_exponent_eq_pow_and_orderOf_eq_of_isPGroup hp P.isPGroup
  refine ⟨M, ?_, hexp⟩
  by_contra hM0
  rw [show M = 0 by omega, pow_zero] at hexp
  have hx1 : ∀ x : (P : Subgroup G), x = 1 := fun x ↦ by
    have hxpow := Monoid.pow_exponent_eq_one x
    rwa [hexp, pow_one] at hxpow
  have : Subsingleton P := ⟨fun x y ↦ (hx1 x).trans (hx1 y).symm⟩
  exact hP (Subgroup.eq_bot_of_card_eq _ Nat.card_unique)

private lemma ordProj_orderOf_dvd_exponent_sylow [Group.IsNilpotent G] {r : ℕ} (hr : r.Prime)
    (R : Sylow r G) (g : G) : r ^ ((orderOf g).factorization r) ∣ Monoid.exponent R := by
  have : Fact r.Prime := ⟨hr⟩
  set a := (orderOf g).factorization r
  set m := orderOf g / r ^ a
  have hmul : r ^ a * m = orderOf g := Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf g) r)
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 ↦ (orderOf_pos g).ne' (by rw [← hmul, hm0, mul_zero])
  have hx_ord : orderOf (g ^ m) = r ^ a := by
    rw [orderOf_pow, Nat.gcd_eq_right ⟨r ^ a, by rw [mul_comm, hmul]⟩, ← hmul,
      Nat.mul_div_cancel _ hm_pos]
  obtain ⟨R', hle⟩ := (IsPGroup.of_card (G := Subgroup.zpowers (g ^ m))
    (by rw [Nat.card_zpowers, hx_ord])).exists_le_sylow
  let _ : Unique (Sylow r G) := R.unique_of_normal (normal_sylow_of_isNilpotent hr R)
  have hxR : g ^ m ∈ (R : Subgroup G) :=
    Subsingleton.elim R' R ▸ hle (Subgroup.mem_zpowers (g ^ m))
  have hsub_ord : orderOf (⟨g ^ m, hxR⟩ : R) = r ^ a := by
    rw [← Subgroup.orderOf_coe, hx_ord]
  exact hsub_ord ▸ Monoid.order_dvd_exponent (⟨g ^ m, hxR⟩ : R)

private lemma orderOf_eq_mul_ordProj_of_primeFactors_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpf : (Nat.card G).primeFactors = {p, q}) (g : G) :
    orderOf g = p ^ ((orderOf g).factorization p) * q ^ ((orderOf g).factorization q) := by
  have hd0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hk0 : p ^ ((orderOf g).factorization p) * q ^ ((orderOf g).factorization q) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  refine Nat.eq_of_factorization_eq hd0 hk0 fun r ↦ ?_
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, hq.factorization_pow]
  by_cases hrp : r = p
  · subst hrp; simp [hpq.symm]
  by_cases hrq : r = q
  · subst hrq; simp [hpq]
  have hr0 : (Finsupp.single p ((orderOf g).factorization p)) r +
      (Finsupp.single q ((orderOf g).factorization q)) r = 0 := by simp [hrp, hrq]
  rw [hr0]
  by_contra hne0
  have hmem_d : r ∈ (orderOf g).primeFactors := Finsupp.mem_support_iff.mpr hne0
  have hmem_G : r ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hmem_d,
      (Nat.dvd_of_mem_primeFactors hmem_d).trans (orderOf_dvd_natCard g), Nat.card_pos.ne'⟩
  rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hmem_G
  exact hmem_G.elim hrp hrq

/-! ### 2. Order-Slice Cliques and Sufficiency Criteria -/

private lemma totient_le_encard_setOf_orderOf_eq {z : G} {d : ℕ} (hz : orderOf z = d) :
    (d.totient : ℕ∞) ≤ {g : G | orderOf g = d}.encard := by
  classical
  let H : Subgroup G := Subgroup.zpowers z
  let _ := Fintype.ofFinite H
  let T : Finset H := Finset.univ.filter fun x : H ↦ orderOf x = d
  have hTcard : T.card = d.totient :=
    IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hz])
  have hsub : Subtype.val '' (T : Set H) ⊆ {g : G | orderOf g = d} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Subgroup.orderOf_coe x).trans (Finset.mem_filter.mp hx).2
  calc (d.totient : ℕ∞) = (T.card : ℕ∞) := by rw [hTcard]
    _ = (Subtype.val '' (T : Set H)).encard := by
        rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard]
    _ ≤ {g : G | orderOf g = d}.encard := Set.encard_le_encard hsub

private lemma totient_add_totient_le_encard_setOf_orderOf_eq_or {z₁ z₂ : G} {d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) (hz₁ : orderOf z₁ = d₁) (hz₂ : orderOf z₂ = d₂) :
    (d₁.totient : ℕ∞) + (d₂.totient : ℕ∞) ≤
      {g : G | orderOf g = d₁ ∨ orderOf g = d₂}.encard := by
  have hdisj : Disjoint {g : G | orderOf g = d₁} {g : G | orderOf g = d₂} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  change _ ≤ ({g : G | orderOf g = d₁} ∪ {g : G | orderOf g = d₂}).encard
  rw [Set.encard_union_eq hdisj]
  exact add_le_add (totient_le_encard_setOf_orderOf_eq hz₁)
    (totient_le_encard_setOf_orderOf_eq hz₂)

private lemma isCyclicallySeparable_orderSupergraph_of_cliques {A B : Set G}
    (hclA : (Group.orderSupergraph G).IsClique A) (hclB : (Group.orderSupergraph G).IsClique B)
    (hcardA : 3 ≤ A.encard) (hcardB : 3 ≤ B.encard)
    (hndvd : ∀ a ∈ A, ∀ b ∈ B, ¬ (orderOf a ∣ orderOf b) ∧ ¬ (orderOf b ∣ orderOf a)) :
    (Group.orderSupergraph G).IsCyclicallySeparable :=
  SimpleGraph.isCyclicallySeparable_of_antiComplete_cliques hclA hclB hcardA hcardB
    (Set.disjoint_left.mpr fun x hxA hxB ↦ (hndvd x hxA x hxB).1 dvd_rfl)
    fun a ha b hb hadj ↦
      (Group.orderSupergraph_adj_of_finite.mp hadj).2.elim (hndvd a ha b hb).1 (hndvd a ha b hb).2

private lemma isCyclicallySeparable_of_three_le_primeFactors [Group.IsNilpotent G]
    (h3 : 3 ≤ (Nat.card G).primeFactors.card) :
    (Group.orderSupergraph G).IsCyclicallySeparable := by
  set S := (Nat.card G).primeFactors
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let p₃ := S.min' hne0
  have hp₃_mem : p₃ ∈ S := S.min'_mem hne0
  let S₁ := S.erase p₃
  have hne1 : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp₃_mem]; omega)
  let p₂ := S₁.min' hne1
  have hp₂_mem1 : p₂ ∈ S₁ := S₁.min'_mem hne1
  have hp₂_mem : p₂ ∈ S := Finset.mem_of_mem_erase hp₂_mem1
  have hp₃₂ : p₃ < p₂ :=
    lt_of_le_of_ne (S.min'_le p₂ hp₂_mem) (Finset.ne_of_mem_erase hp₂_mem1).symm
  have hne2 : (S₁.erase p₂).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp₂_mem1, Finset.card_erase_of_mem hp₃_mem]; omega)
  obtain ⟨p₁, hp₁_mem2⟩ := hne2
  have hp₁_mem1 : p₁ ∈ S₁ := Finset.mem_of_mem_erase hp₁_mem2
  have hp₁_mem : p₁ ∈ S := Finset.mem_of_mem_erase hp₁_mem1
  have hp₂₁ : p₂ < p₁ :=
    lt_of_le_of_ne (S₁.min'_le p₁ hp₁_mem1) (Finset.ne_of_mem_erase hp₁_mem2).symm
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
  have hp₃ : p₃.Prime := Nat.prime_of_mem_primeFactors hp₃_mem
  have hp₁_5 : 5 ≤ p₁ := by
    by_contra! hlt
    exact absurd ((by have := hp₃.two_le; omega : p₁ = 4) ▸ hp₁) (by decide)
  obtain ⟨a, ha⟩ := exists_orderOf_eq_prime hp₁ (Nat.dvd_of_mem_primeFactors hp₁_mem)
  obtain ⟨b, hb⟩ := exists_orderOf_eq_prime hp₂ (Nat.dvd_of_mem_primeFactors hp₂_mem)
  obtain ⟨c, hc⟩ := exists_orderOf_eq_prime hp₃ (Nat.dvd_of_mem_primeFactors hp₃_mem)
  have hbc : orderOf (b * c) = p₂ * p₃ := by
    simpa using orderOf_mul_of_primePow_orderOf (a := 1) (b := 1) hp₂ hp₃ (by omega)
      (by simpa using hb) (by simpa using hc)
  have hcardA : 3 ≤ {g : G | orderOf g = p₁}.encard := by
    refine le_trans ?_ (totient_le_encard_setOf_orderOf_eq ha)
    rw [Nat.totient_prime hp₁]
    exact_mod_cast (by omega : 3 ≤ p₁ - 1)
  have hcardB : 3 ≤ {g : G | orderOf g = p₃ ∨ orderOf g = p₂ * p₃}.encard := by
    refine le_trans ?_ (totient_add_totient_le_encard_setOf_orderOf_eq_or
      (by nlinarith [hp₂.two_le, hp₃.two_le]) hc hbc)
    have hcop23 : p₂.Coprime p₃ :=
      hp₂.coprime_iff_not_dvd.mpr fun h ↦ absurd (Nat.le_of_dvd hp₃.pos h) (by omega)
    rw [Nat.totient_mul hcop23, Nat.totient_prime hp₂, Nat.totient_prime hp₃]
    have hsub3 : 1 ≤ p₃ - 1 := by have := hp₃.two_le; omega
    have hsub2 : 2 ≤ p₂ - 1 := by have := hp₃.two_le; omega
    exact_mod_cast (by nlinarith : 3 ≤ (p₃ - 1) + (p₂ - 1) * (p₃ - 1))
  refine isCyclicallySeparable_orderSupergraph_of_cliques
    (Group.isClique_orderSupergraph_setOf_orderOf_eq hp₁.pos)
    (Group.isClique_orderSupergraph_of_dvd hp₃.pos (mul_pos hp₂.pos hp₃.pos) (dvd_mul_left p₃ p₂))
    hcardA hcardB fun x hx y hy ↦ ?_
  change orderOf x = p₁ at hx
  rcases hy with hy | hy
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [hx, hy] at h
    · exact absurd (Nat.le_of_dvd hp₃.pos h) (by omega)
    · exact absurd ((hp₁.dvd_iff_eq hp₃.ne_one).mp h) (by omega)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [hx, hy] at h
    · exact (hp₁.dvd_mul.mp h).elim
        (fun h2 ↦ absurd (Nat.le_of_dvd hp₂.pos h2) (by omega))
        (fun h3 ↦ absurd (Nat.le_of_dvd hp₃.pos h3) (by omega))
    · exact absurd ((hp₁.dvd_iff_eq hp₃.ne_one).mp ((dvd_mul_left p₃ p₂).trans h)) (by omega)

private lemma isCyclicallySeparable_of_two_primes_five_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hqp : q < p) (hdvd : p * q ∣ Nat.card G) :
    (Group.orderSupergraph G).IsCyclicallySeparable := by
  obtain ⟨a, ha⟩ := exists_orderOf_eq_prime hp ((dvd_mul_right p q).trans hdvd)
  obtain ⟨b, hb⟩ := exists_orderOf_eq_prime hq ((dvd_mul_left q p).trans hdvd)
  have hcardA : 3 ≤ {g : G | orderOf g = p}.encard := by
    refine le_trans ?_ (totient_le_encard_setOf_orderOf_eq ha)
    rw [Nat.totient_prime hp]; exact_mod_cast (by omega : 3 ≤ p - 1)
  have hcardB : 3 ≤ {g : G | orderOf g = q}.encard := by
    refine le_trans ?_ (totient_le_encard_setOf_orderOf_eq hb)
    rw [Nat.totient_prime hq]; exact_mod_cast (by omega : 3 ≤ q - 1)
  refine isCyclicallySeparable_orderSupergraph_of_cliques
    (Group.isClique_orderSupergraph_setOf_orderOf_eq hp.pos)
    (Group.isClique_orderSupergraph_setOf_orderOf_eq hq.pos)
    hcardA hcardB fun x hx y hy ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [hx, hy] at h
  · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  · exact absurd ((hp.dvd_iff_eq hq.ne_one).mp h) (by omega)

private lemma isCyclicallySeparable_of_five_le_and_sq_le_exponent [Group.IsNilpotent G] {p q : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hq23 : q = 2 ∨ q = 3) {P : Sylow p G}
    (hexp : p ^ 2 ≤ Monoid.exponent P) {Q : Sylow q G} (hQ : (Q : Subgroup G) ≠ ⊥) :
    (Group.orderSupergraph G).IsCyclicallySeparable := by
  have hq : q.Prime := by rcases hq23 with rfl | rfl <;> decide
  have hqp : q < p := by rcases hq23 with rfl | rfl <;> omega
  obtain ⟨a, ha⟩ := exists_orderOf_eq_pow_of_le_exponent_sylow hp hexp
  obtain ⟨b, hb⟩ := exists_orderOf_eq_prime hq (dvd_card_of_sylow_ne_bot hq hQ)
  have hap : orderOf (a ^ p) = p := by
    rw [orderOf_pow, ha, sq, Nat.gcd_eq_right (dvd_mul_right p p),
      Nat.mul_div_cancel_left p hp.pos]
  have hab : orderOf (a ^ p * b) = p * q := by
    simpa using orderOf_mul_of_primePow_orderOf hp hq hqp.ne' (a := 1) (b := 1)
      (by simpa using hap) (by simpa using hb)
  have hcardA : 3 ≤ {g : G | orderOf g = p ^ 2}.encard := by
    refine le_trans ?_ (totient_le_encard_setOf_orderOf_eq ha)
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
    simp only [Nat.reduceSub, pow_one]
    have hpm1 : 4 ≤ p - 1 := by omega
    exact_mod_cast (by nlinarith : 3 ≤ p * (p - 1))
  have hcardB : 3 ≤ {g : G | orderOf g = p * q}.encard := by
    refine le_trans ?_ (totient_le_encard_setOf_orderOf_eq hab)
    have hcop : p.Coprime q :=
      hp.coprime_iff_not_dvd.mpr fun h ↦ absurd (Nat.le_of_dvd hq.pos h) (by omega)
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
    exact_mod_cast (by rcases hq23 with rfl | rfl <;> omega : 3 ≤ (p - 1) * (q - 1))
  refine isCyclicallySeparable_orderSupergraph_of_cliques
    (Group.isClique_orderSupergraph_setOf_orderOf_eq (pow_pos hp.pos 2))
    (Group.isClique_orderSupergraph_setOf_orderOf_eq (mul_pos hp.pos hq.pos))
    hcardA hcardB fun x hx y hy ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hx, hy, sq] at h
    exact absurd (Nat.le_of_dvd hq.pos ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)) (by omega)
  · rw [hx, hy] at h
    exact absurd ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow ((dvd_mul_left q p).trans h)))
      (by omega)

omit [Finite G] in
private lemma isCyclicallySeparable_of_pElementSets {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp3 : 3 ≤ (Group.pElementSet G p).encard)
    (hq3 : 3 ≤ (Group.pElementSet G q).encard) :
    (Group.orderSupergraph G).IsCyclicallySeparable :=
  SimpleGraph.isCyclicallySeparable_of_antiComplete_cliques
    (Group.isClique_orderSupergraph_pElementSet hp)
    (Group.isClique_orderSupergraph_pElementSet hq) hp3 hq3
    (Group.disjoint_pElementSet hp hq hpq)
    fun _ ha _ hb ↦ Group.not_orderSupergraph_adj_of_mem_pElementSet hp hq hpq ha hb

private lemma isCyclicallySeparable_of_two_cyclic_four_subgroups [Group.IsNilpotent G]
    {P : Sylow 2 G} {C₁ C₂ : Subgroup P} (hne : C₁ ≠ C₂) (hcyc₁ : IsCyclic C₁)
    (hcyc₂ : IsCyclic C₂) (hc₁ : Nat.card C₁ = 4) (hc₂ : Nat.card C₂ = 4) {Q : Sylow 3 G}
    (hQ : (Q : Subgroup G) ≠ ⊥) : (Group.orderSupergraph G).IsCyclicallySeparable := by
  classical
  let _ := Fintype.ofFinite C₁; let _ := Fintype.ofFinite C₂
  let T₁ : Finset C₁ := Finset.univ.filter fun u : C₁ ↦ orderOf u = 4
  let T₂ : Finset C₂ := Finset.univ.filter fun v : C₂ ↦ orderOf v = 4
  have hT₁_card : T₁.card = 2 :=
    (@IsCyclic.card_orderOf_eq_totient C₁ _ hcyc₁ _ 4
      (by rw [← Nat.card_eq_fintype_card, hc₁])).trans (by decide)
  have hT₂_card : T₂.card = 2 :=
    (@IsCyclic.card_orderOf_eq_totient C₂ _ hcyc₂ _ 4
      (by rw [← Nat.card_eq_fintype_card, hc₂])).trans (by decide)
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
    have huv : f₁ u = f₂ v := hu_eq.trans hv_eq.symm
    have huvP : u.1 = v.1 := Subtype.val_injective huv
    have hx_ord : orderOf u.1 = 4 := (Subgroup.orderOf_coe u).trans (Finset.mem_filter.mp hu).2
    have heq₁ : Subgroup.zpowers u.1 = C₁ := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr u.2) (by rw [Nat.card_zpowers, hx_ord, hc₁])
    have heq₂ : Subgroup.zpowers u.1 = C₂ := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (huvP ▸ v.2)) (by rw [Nat.card_zpowers, hx_ord, hc₂])
    exact hne (heq₁.symm.trans heq₂)
  have hcardA : 3 ≤ {g : G | orderOf g = 4}.encard := by
    have h4 : (A₁ ∪ A₂).encard = 4 := by
      rw [Set.encard_union_eq hdisj12, hf₁.encard_image, hf₂.encard_image,
        Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, hT₁_card, hT₂_card]
      rfl
    exact le_trans (by decide : (3 : ℕ∞) ≤ 4) (h4 ▸ Set.encard_le_encard hsub4)
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
  have ha_ord : orderOf (f₁ u₀) = 4 := hsub4 (Or.inl ⟨u₀, hu₀, rfl⟩)
  have ha2_ord : orderOf (f₁ u₀ ^ 2) = 2 := by rw [orderOf_pow, ha_ord]; decide
  obtain ⟨c, hc⟩ := exists_orderOf_eq_prime Nat.prime_three
    (dvd_card_of_sylow_ne_bot Nat.prime_three hQ)
  have hac_ord : orderOf (f₁ u₀ ^ 2 * c) = 6 := by
    simpa using orderOf_mul_of_primePow_orderOf Nat.prime_two Nat.prime_three (by decide)
      (a := 1) (b := 1) (by simpa using ha2_ord) (by simpa using hc)
  have hcardB : 3 ≤ {g : G | orderOf g = 3 ∨ orderOf g = 6}.encard :=
    le_trans (by decide) (totient_add_totient_le_encard_setOf_orderOf_eq_or (by decide) hc hac_ord)
  refine isCyclicallySeparable_orderSupergraph_of_cliques
    (Group.isClique_orderSupergraph_setOf_orderOf_eq (by decide))
    (Group.isClique_orderSupergraph_of_dvd (by decide) (by decide) (by decide))
    hcardA hcardB fun x hx y hy ↦ ?_
  change orderOf x = 4 at hx; rcases hy with hy | hy <;> rw [hx, hy] <;> decide

private lemma isCyclicallySeparable_of_eight_le_exponent_two [Group.IsNilpotent G] {P : Sylow 2 G}
    (hexp : 8 ≤ Monoid.exponent P) {Q : Sylow 3 G} (hQ : (Q : Subgroup G) ≠ ⊥) :
    (Group.orderSupergraph G).IsCyclicallySeparable := by
  obtain ⟨a, ha⟩ := exists_orderOf_eq_pow_of_le_exponent_sylow (m := 3) Nat.prime_two hexp
  obtain ⟨b, hb⟩ := exists_orderOf_eq_prime Nat.prime_three
    (dvd_card_of_sylow_ne_bot Nat.prime_three hQ)
  have ha2 : orderOf (a ^ 2) = 4 := by rw [orderOf_pow, ha]; decide
  have hab : orderOf (a ^ 2 * b) = 12 := by
    simpa using orderOf_mul_of_primePow_orderOf Nat.prime_two Nat.prime_three (by decide)
      (a := 2) (b := 1) (by simpa using ha2) (by simpa using hb)
  refine isCyclicallySeparable_orderSupergraph_of_cliques
    (Group.isClique_orderSupergraph_setOf_orderOf_eq (by decide))
    (Group.isClique_orderSupergraph_setOf_orderOf_eq (by decide))
    (le_trans (by decide) (totient_le_encard_setOf_orderOf_eq ha))
    (le_trans (by decide) (totient_le_encard_setOf_orderOf_eq hab)) fun x hx y hy ↦ ?_
  change orderOf x = 8 at hx; change orderOf y = 12 at hy; rw [hx, hy]; decide

private lemma isCyclicallySeparable_of_nine_le_exponent_three [Group.IsNilpotent G] {P : Sylow 3 G}
    (hexp : 9 ≤ Monoid.exponent P) {Q : Sylow 2 G} (hQ : (Q : Subgroup G) ≠ ⊥) :
    (Group.orderSupergraph G).IsCyclicallySeparable := by
  obtain ⟨a, ha⟩ := exists_orderOf_eq_pow_of_le_exponent_sylow (m := 2) Nat.prime_three hexp
  obtain ⟨b, hb⟩ := exists_orderOf_eq_prime Nat.prime_two
    (dvd_card_of_sylow_ne_bot Nat.prime_two hQ)
  have ha3 : orderOf (a ^ 3) = 3 := by rw [orderOf_pow, ha]; decide
  have hab : orderOf (a ^ 3 * b) = 6 := by
    simpa [mul_comm] using orderOf_mul_of_primePow_orderOf Nat.prime_three Nat.prime_two
      (by decide) (a := 1) (b := 1) (by simpa using ha3) (by simpa using hb)
  refine isCyclicallySeparable_orderSupergraph_of_cliques
    (Group.isClique_orderSupergraph_setOf_orderOf_eq (by decide))
    (Group.isClique_orderSupergraph_of_dvd (by decide) (by decide) (by decide))
    (le_trans (by decide) (totient_le_encard_setOf_orderOf_eq ha))
    (le_trans (by decide)
      (totient_add_totient_le_encard_setOf_orderOf_eq_or (by decide) hb hab)) fun x hx y hy ↦ ?_
  change orderOf x = 9 at hx; rcases hy with hy | hy <;> rw [hx, hy] <;> decide

/-! ### 3. Structural Obstructions and Characterization of Finite Nilpotent Groups -/

private lemma encard_pElementSet_le_two_of_card_prime [Group.IsNilpotent G] {s : ℕ}
    (hs23 : s = 2 ∨ s = 3) {S : Sylow s G} (hcardS : Nat.card S = s) :
    (Group.pElementSet G s).encard ≤ 2 := by
  have hs : s.Prime := by rcases hs23 with rfl | rfl <;> decide
  have : Fact s.Prime := ⟨hs⟩
  have hnot3 : ¬ (3 ≤ (Group.pElementSet G s).encard) := by
    rw [Group.three_le_encard_pElementSet_iff_of_two_or_three hs23]
    rintro ⟨S', -, hcase⟩
    let _ : Unique (Sylow s G) := S.unique_of_normal (normal_sylow_of_isNilpotent hs S)
    rw [Subsingleton.elim S' S] at hcase
    exact hcase.elim (fun hne ↦ hne hcardS) fun hnn ↦ hnn (normal_sylow_of_isNilpotent hs S)
  rw [← (Set.toFinite (Group.pElementSet G s)).cast_ncard_eq] at hnot3 ⊢
  have hlt : (Group.pElementSet G s).ncard < 3 := by
    by_contra hge
    exact hnot3 (by exact_mod_cast (by omega : 3 ≤ (Group.pElementSet G s).ncard))
  exact_mod_cast (by omega : (Group.pElementSet G s).ncard ≤ 2)

private lemma not_isCyclicallySeparable_of_exponent_prime_and_card_prime [Group.IsNilpotent G]
    {r s : ℕ} (hr : r.Prime) (hs23 : s = 2 ∨ s = 3) (hrs : r ≠ s)
    (hpf : (Nat.card G).primeFactors = {r, s}) {R : Sylow r G} (hexpR : Monoid.exponent R = r)
    {S : Sylow s G} (hcardS : Nat.card S = s) :
    ¬ (Group.orderSupergraph G).IsCyclicallySeparable := by
  have hs : s.Prime := by rcases hs23 with rfl | rfl <;> decide
  have hexpS : Monoid.exponent S = s := by
    have hSbot : (S : Subgroup G) ≠ ⊥ :=
      (Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [hcardS]; exact hs.one_lt)
    obtain ⟨M, hM1, hexp⟩ := exists_exponent_eq_pow_of_sylow_ne_bot hs hSbot
    obtain ⟨M', x₀, hexp', hx₀⟩ :=
      exists_exponent_eq_pow_and_orderOf_eq_of_isPGroup hs S.isPGroup
    have hdvd : orderOf x₀ ∣ s := by simpa [hcardS] using orderOf_dvd_natCard x₀
    rw [hx₀, ← hexp', hexp] at hdvd
    have hle1 : M ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp (by simpa using hdvd)
    rw [hexp, show M = 1 by omega, pow_one]
  have hord : ∀ g : G,
      orderOf g = 1 ∨ orderOf g = s ∨ orderOf g = r ∨ orderOf g = r * s := fun g ↦ by
    have heq := orderOf_eq_mul_ordProj_of_primeFactors_pair hr hs hrs hpf g
    have ha_dvd := ordProj_orderOf_dvd_exponent_sylow hr R g; rw [hexpR] at ha_dvd
    have hb_dvd := ordProj_orderOf_dvd_exponent_sylow hs S g; rw [hexpS] at hb_dvd
    have ha : (orderOf g).factorization r ≤ 1 :=
      (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp (by simpa using ha_dvd)
    have hb : (orderOf g).factorization s ≤ 1 :=
      (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp (by simpa using hb_dvd)
    rw [heq]
    rcases (by omega : (orderOf g).factorization r = 0 ∨ (orderOf g).factorization r = 1) with
        ha0 | ha1 <;>
      rcases (by omega : (orderOf g).factorization s = 0 ∨ (orderOf g).factorization s = 1) with
        hb0 | hb1
    · simp [ha0, hb0]
    · simp [ha0, hb1]
    · simp [ha1, hb0]
    · simp [ha1, hb1]
  let U : Set G := {g : G | orderOf g = 1 ∨ orderOf g = r * s}
  have hU : ∀ u ∈ U, ∀ v : G, u ≠ v → (Group.orderSupergraph G).Adj u v := by
    rintro u (hu1 | hurs) v huv <;> refine Group.orderSupergraph_adj_of_finite.mpr ⟨huv, ?_⟩
    · exact Or.inl (hu1 ▸ one_dvd _)
    · rcases hord v with hv | hv | hv | hv
      · exact Or.inr (hv ▸ one_dvd _)
      · exact Or.inr ⟨r, by rw [hurs, hv, mul_comm]⟩
      · exact Or.inr ⟨s, by rw [hurs, hv]⟩
      · exact Or.inl (hurs ▸ hv ▸ dvd_rfl)
  rw [← SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal hU]
  let A : Set ↑Uᶜ := {z : ↑Uᶜ | orderOf z.1 = s}
  let B : Set ↑Uᶜ := {z : ↑Uᶜ | orderOf z.1 = r}
  have hcov : A ∪ B = Set.univ := by
    ext z; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases hord z.1 with h1 | hs' | hr' | hrs'
    · exact (z.2 (Or.inl h1)).elim
    · exact Or.inl hs'
    · exact Or.inr hr'
    · exact (z.2 (Or.inr hrs')).elim
  have hclB : ((Group.orderSupergraph G).induce Uᶜ).IsClique B :=
    fun x hx y hy hne ↦
      Group.isClique_orderSupergraph_setOf_orderOf_eq hr.pos hx hy (Subtype.coe_ne_coe.mpr hne)
  have hsubA : Subtype.val '' A ⊆ Group.pElementSet G s := by
    rintro _ ⟨z, hz, rfl⟩
    change orderOf z.1 = s at hz
    refine ⟨fun h1 ↦ ?_, 1, le_rfl, by simpa using hz⟩
    rw [h1, orderOf_one] at hz; exact hs.ne_one hz.symm
  have hA : A.encard ≤ 2 := by
    rw [← Subtype.val_injective.encard_image A]
    exact (Set.encard_le_encard hsubA).trans (encard_pElementSet_le_two_of_card_prime hs23 hcardS)
  exact SimpleGraph.not_isCyclicallySeparable_of_clique_union_small hcov hclB hA

private lemma not_isCyclicallySeparable_of_exponent_four_unique_cyclic [Group.IsNilpotent G]
    (hpf : (Nat.card G).primeFactors = {3, 2}) {P₂ : Sylow 2 G} (hexp2 : Monoid.exponent P₂ = 4)
    {P₃ : Sylow 3 G} (hcard3 : Nat.card P₃ = 3) (hexp3 : Monoid.exponent P₃ = 3)
    (huniq : ∀ C₁ C₂ : Subgroup P₂,
      IsCyclic C₁ → IsCyclic C₂ → Nat.card C₁ = 4 → Nat.card C₂ = 4 → C₁ = C₂) :
    ¬ (Group.orderSupergraph G).IsCyclicallySeparable := by
  have hord : ∀ g : G,
      orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4 ∨
        orderOf g = 3 ∨ orderOf g = 6 ∨ orderOf g = 12 := fun g ↦ by
    have heq := orderOf_eq_mul_ordProj_of_primeFactors_pair Nat.prime_three Nat.prime_two
      (by decide) hpf g
    have ha_dvd := ordProj_orderOf_dvd_exponent_sylow Nat.prime_three P₃ g; rw [hexp3] at ha_dvd
    have hb_dvd := ordProj_orderOf_dvd_exponent_sylow Nat.prime_two P₂ g; rw [hexp2] at hb_dvd
    have ha : (orderOf g).factorization 3 ≤ 1 :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp (by simpa using ha_dvd)
    have hb : (orderOf g).factorization 2 ≤ 2 :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
        (by simpa only [show (4 : ℕ) = 2 ^ 2 from rfl] using hb_dvd)
    rw [heq]
    rcases (by omega : (orderOf g).factorization 3 = 0 ∨ (orderOf g).factorization 3 = 1) with
        ha0 | ha1 <;>
      rcases (by omega : (orderOf g).factorization 2 = 0 ∨ (orderOf g).factorization 2 = 1 ∨
        (orderOf g).factorization 2 = 2) with hb0 | hb1 | hb2
    · simp [ha0, hb0]
    · simp [ha0, hb1]
    · simp [ha0, hb2]
    · simp [ha1, hb0]
    · simp [ha1, hb1]
    · simp [ha1, hb2]
  let U : Set G := {g : G | orderOf g = 1 ∨ orderOf g = 12}
  have hU : ∀ u ∈ U, ∀ v : G, u ≠ v → (Group.orderSupergraph G).Adj u v := by
    rintro u (hu1 | hu12) v huv <;> refine Group.orderSupergraph_adj_of_finite.mpr ⟨huv, ?_⟩
    · exact Or.inl (hu1 ▸ one_dvd _)
    · refine Or.inr ?_; rcases hord v with hv | hv | hv | hv | hv | hv <;> rw [hu12, hv] <;> decide
  rw [← SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal hU]
  let A₁ : Set ↑Uᶜ := {z : ↑Uᶜ | orderOf z.1 = 4}
  let A₂ : Set ↑Uᶜ := {z : ↑Uᶜ | orderOf z.1 = 2}
  let A₃ : Set ↑Uᶜ := {z : ↑Uᶜ | orderOf z.1 = 6}
  let A₄ : Set ↑Uᶜ := {z : ↑Uᶜ | orderOf z.1 = 3}
  have hcov : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ := by
    ext z; simp only [A₁, A₂, A₃, A₄, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases hord z.1 with h1 | h2 | h4 | h3 | h6 | h12
    · exact (z.2 (Or.inl h1)).elim
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inl (Or.inl h4))
    · exact Or.inr h3
    · exact Or.inl (Or.inr h6)
    · exact (z.2 (Or.inr h12)).elim
  have hcl12 : ((Group.orderSupergraph G).induce Uᶜ).IsClique (A₁ ∪ A₂) :=
    fun x hx y hy hne ↦ Group.isClique_orderSupergraph_of_dvd (d₁ := 2) (d₂ := 4)
      (by decide) (by decide) (by decide) hx.symm hy.symm (Subtype.coe_ne_coe.mpr hne)
  have hcl23 : ((Group.orderSupergraph G).induce Uᶜ).IsClique (A₂ ∪ A₃) :=
    fun x hx y hy hne ↦ Group.isClique_orderSupergraph_of_dvd (d₁ := 2) (d₂ := 6)
      (by decide) (by decide) (by decide) hx hy (Subtype.coe_ne_coe.mpr hne)
  have hcl34 : ((Group.orderSupergraph G).induce Uᶜ).IsClique (A₃ ∪ A₄) :=
    fun x hx y hy hne ↦ Group.isClique_orderSupergraph_of_dvd (d₁ := 3) (d₂ := 6)
      (by decide) (by decide) (by decide) hx.symm hy.symm (Subtype.coe_ne_coe.mpr hne)
  have h4_le : A₄.encard ≤ 2 := by
    have hsub4 : Subtype.val '' A₄ ⊆ Group.pElementSet G 3 := by
      rintro _ ⟨z, hz, rfl⟩
      change orderOf z.1 = 3 at hz
      exact ⟨fun h1 ↦ by rw [h1, orderOf_one] at hz; omega, 1, le_rfl, by simpa using hz⟩
    rw [← Subtype.val_injective.encard_image A₄]
    exact (Set.encard_le_encard hsub4).trans
      (encard_pElementSet_le_two_of_card_prime (Or.inr rfl) hcard3)
  have h1_le : A₁.encard ≤ 2 := by
    rcases A₁.eq_empty_or_nonempty with hA₁ | ⟨z₀, hz₀⟩
    · simp [hA₁]
    · classical
      let _ : Unique (Sylow 2 G) :=
        P₂.unique_of_normal (normal_sylow_of_isNilpotent Nat.prime_two P₂)
      have hmemP₂ : ∀ g : G, orderOf g = 4 → g ∈ (P₂ : Subgroup G) := fun g hg4 ↦ by
        obtain ⟨P', hle⟩ := (IsPGroup.of_card (p := 2) (n := 2) (G := Subgroup.zpowers g)
          (by rw [Nat.card_zpowers, hg4]; rfl)).exists_le_sylow
        exact Subsingleton.elim P' P₂ ▸ hle (Subgroup.mem_zpowers g)
      let x₀ : P₂ := ⟨z₀.1, hmemP₂ z₀.1 hz₀⟩
      have hx₀_ord : orderOf x₀ = 4 := (Subgroup.orderOf_coe x₀).symm.trans hz₀
      let C₀ : Subgroup P₂ := Subgroup.zpowers x₀
      have hC₀_card : Nat.card C₀ = 4 := by rw [Nat.card_zpowers, hx₀_ord]
      let _ := Fintype.ofFinite C₀
      let T : Finset C₀ := Finset.univ.filter fun u : C₀ ↦ orderOf u = 4
      have hT_card : T.card = 2 := (IsCyclic.card_orderOf_eq_totient
        (by rw [← Nat.card_eq_fintype_card, hC₀_card])).trans (by decide)
      let f : C₀ → G := fun u ↦ u.1.1
      have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
      have hsub : Subtype.val '' A₁ ⊆ f '' (T : Set C₀) := by
        rintro _ ⟨z, hz, rfl⟩
        let x : P₂ := ⟨z.1, hmemP₂ z.1 hz⟩
        have hx_ord : orderOf x = 4 := (Subgroup.orderOf_coe x).symm.trans hz
        have hC_eq : Subgroup.zpowers x = C₀ :=
          huniq (Subgroup.zpowers x) C₀ inferInstance inferInstance
            (by rw [Nat.card_zpowers, hx_ord]) hC₀_card
        have hxC₀ : x ∈ C₀ := hC_eq ▸ Subgroup.mem_zpowers x
        exact ⟨⟨x, hxC₀⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Subgroup.orderOf_coe ⟨x, hxC₀⟩).symm.trans hx_ord⟩, rfl⟩
      rw [← Subtype.val_injective.encard_image A₁]
      exact (Set.encard_le_encard hsub).trans_eq
        (by rw [hf.encard_image, Set.encard_coe_eq_coe_finsetCard, hT_card]; rfl)
  exact SimpleGraph.not_isCyclicallySeparable_of_four_clique_chain hcov hcl12 hcl23 hcl34
    h1_le h4_le

end Helpers

/-- **Repaired Theorem 2.5** (Panda–Ray, `arXiv:2501.12307`): for a finite nilpotent group `G`,
the order supergraph `Group.orderSupergraph G` is cyclically separable if and only if either
`Nat.card G` has at least three distinct prime factors or `Nat.card G` has exactly two distinct
prime factors and one of the seven Sylow/exponent conditions holds (with condition (v) repaired to
require two distinct cyclic subgroups of order `4` in a Sylow `2`-subgroup). -/
theorem isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] :
    (Group.orderSupergraph G).IsCyclicallySeparable ↔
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
            ((∃ P : Sylow 2 G, ∃ C₁ C₂ : Subgroup P,
                C₁ ≠ C₂ ∧ IsCyclic C₁ ∧ IsCyclic C₂ ∧ Nat.card C₁ = 4 ∧ Nat.card C₂ = 4) ∧
              (∃ Q : Sylow 3 G, (Q : Subgroup G) ≠ ⊥)) ∨
            ((∃ P : Sylow 2 G, (P : Subgroup G) ≠ ⊥ ∧ 8 ≤ Monoid.exponent P) ∧
              (∃ Q : Sylow 3 G, (Q : Subgroup G) ≠ ⊥)) ∨
            ((∃ P : Sylow 3 G, (P : Subgroup G) ≠ ⊥ ∧ 9 ≤ Monoid.exponent P) ∧
              (∃ Q : Sylow 2 G, (Q : Subgroup G) ≠ ⊥)))) := by
  refine ⟨fun hsep ↦ ?_, fun hcond ↦ ?_⟩
  · by_cases h3 : 3 ≤ (Nat.card G).primeFactors.card
    · exact Or.inl h3
    have hk2 : (Nat.card G).primeFactors.card = 2 := by
      have hcard_ge6 : 6 ≤ Nat.card G := by
        by_contra hlt
        exact SimpleGraph.not_isCyclicallySeparable_of_natCard_lt_six (by omega) hsep
      have hnot_pp : ¬ IsPrimePow (Nat.card G) := fun hpp ↦
        SimpleGraph.not_isCyclicallySeparable_top
          (Group.orderSupergraph_eq_top_iff.mpr (Or.inr hpp) ▸ hsep)
      rcases (by omega : (Nat.card G).primeFactors.card = 0 ∨
          (Nat.card G).primeFactors.card = 1 ∨ (Nat.card G).primeFactors.card = 2) with
        h0 | h1 | h2
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card G ≠ 1)
        have hmem : p ∈ (Nat.card G).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
        rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ (Nat.card G).primeFactors := hp_eq ▸ Finset.mem_singleton_self p
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        set a := (Nat.card G).factorization p
        have ha1 : 1 ≤ a :=
          (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp_mem)
        have hcard_eq : p ^ a = Nat.card G := by
          refine Nat.eq_of_factorization_eq (pow_ne_zero a hp.ne_zero) (by omega) fun r ↦ ?_
          rw [hp.factorization_pow]
          by_cases hrp : r = p
          · subst hrp; simp [a]
          · have hr0 : (Finsupp.single p a) r = 0 := by simp [hrp]
            rw [hr0, eq_comm]
            by_contra hne0
            have hmem : r ∈ (Nat.card G).primeFactors :=
              Nat.support_factorization (Nat.card G) ▸ Finsupp.mem_support_iff.mpr hne0
            rw [hp_eq, Finset.mem_singleton] at hmem; exact hrp hmem
        exact (hnot_pp ((isPrimePow_nat_iff _).mpr ⟨p, a, hp, ha1, hcard_eq⟩)).elim
      · exact h2
    refine Or.inr ⟨hk2, ?_⟩
    obtain ⟨p₀, q₀, hne₀, hpf₀⟩ := Finset.card_eq_two.mp hk2
    obtain ⟨p, q, hqp, hpf⟩ : ∃ p q : ℕ, q < p ∧ (Nat.card G).primeFactors = {p, q} :=
      (lt_or_gt_of_ne hne₀).elim (fun hlt ↦ ⟨q₀, p₀, hlt, by rw [Finset.pair_comm, hpf₀]⟩)
        fun hgt ↦ ⟨p₀, q₀, hgt, hpf₀⟩
    have hp_mem : p ∈ (Nat.card G).primeFactors := hpf ▸ Finset.mem_insert_self p {q}
    have hq_mem : q ∈ (Nat.card G).primeFactors :=
      hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hpdvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
    have hqdvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_mem
    have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
    have hPbot : (P : Subgroup G) ≠ ⊥ := sylow_ne_bot_of_dvd_card hp hpdvd P
    have hQbot : (Q : Subgroup G) ≠ ⊥ := sylow_ne_bot_of_dvd_card hq hqdvd Q
    by_cases hq5 : 5 ≤ q
    · have hcop : p.Coprime q :=
        hp.coprime_iff_not_dvd.mpr fun h ↦ absurd (Nat.le_of_dvd hq.pos h) (by omega)
      exact Or.inl ⟨p, q, hp, hq, hq5, hqp, hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd⟩
    by_cases hp5 : 5 ≤ p
    · have hq23 : q = 2 ∨ q = 3 := by
        have := hq.two_le; have : q ≠ 4 := fun h4 ↦ absurd (h4 ▸ hq) (by decide); omega
      by_cases hexp_sq : p ^ 2 ≤ Monoid.exponent P
      · exact Or.inr (Or.inl ⟨p, q, hp, hp5, hq23, ⟨P, hPbot, hexp_sq⟩, ⟨Q, hQbot⟩⟩)
      · obtain ⟨M, hM1, hexpP⟩ := exists_exponent_eq_pow_of_sylow_ne_bot hp hPbot
        have hMlt : M < 2 := Nat.lt_of_not_ge fun hge ↦
          hexp_sq (hexpP ▸ Nat.pow_le_pow_right hp.pos hge)
        have hexp_eq : Monoid.exponent P = p := by rw [hexpP, show M = 1 by omega, pow_one]
        by_cases hcardQ : Nat.card Q ≠ q
        · exact Or.inr (Or.inr (Or.inl
            ⟨p, q, hp, hp5, hq23, ⟨P, hPbot, hexp_eq⟩, ⟨Q, hQbot, Or.inl hcardQ⟩⟩))
        · push Not at hcardQ
          exact (not_isCyclicallySeparable_of_exponent_prime_and_card_prime hp hq23 hqp.ne'
            hpf hexp_eq hcardQ hsep).elim
    · have hqp_eq : p = 3 ∧ q = 2 := by
        have := hq.two_le; have : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide); omega
      rcases hqp_eq with ⟨rfl, rfl⟩
      by_cases hexp8 : 8 ≤ Monoid.exponent Q
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Q, hQbot, hexp8⟩, ⟨P, hPbot⟩⟩)))))
      by_cases hexp9 : 9 ≤ Monoid.exponent P
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨P, hPbot, hexp9⟩, ⟨Q, hQbot⟩⟩)))))
      by_cases hcardboth : Nat.card Q ≠ 2 ∧ Nat.card P ≠ 3
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨Q, hQbot, Or.inl hcardboth.1⟩, ⟨P, hPbot, Or.inl hcardboth.2⟩⟩)))
      by_cases hcyc2 : ∃ C₁ C₂ : Subgroup Q,
          C₁ ≠ C₂ ∧ IsCyclic C₁ ∧ IsCyclic C₂ ∧ Nat.card C₁ = 4 ∧ Nat.card C₂ = 4
      · obtain ⟨C₁, C₂, hC⟩ := hcyc2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Q, C₁, C₂, hC⟩, ⟨P, hPbot⟩⟩))))
      · obtain ⟨M₃, hM₃1, hexpP⟩ := exists_exponent_eq_pow_of_sylow_ne_bot Nat.prime_three hPbot
        have hM₃lt : M₃ < 2 := Nat.lt_of_not_ge fun hge ↦ hexp9
          (hexpP ▸ (show 9 ≤ 3 ^ 2 from le_rfl).trans (Nat.pow_le_pow_right (by decide) hge))
        have hexp3 : Monoid.exponent P = 3 := by rw [hexpP, show M₃ = 1 by omega, pow_one]
        by_cases hQ2 : Nat.card Q = 2
        · exact (not_isCyclicallySeparable_of_exponent_prime_and_card_prime Nat.prime_three
            (Or.inl rfl) (by decide) hpf hexp3 hQ2 hsep).elim
        · have hP3 : Nat.card P = 3 := by tauto
          obtain ⟨M₂, hM₂1, hexpQ⟩ := exists_exponent_eq_pow_of_sylow_ne_bot Nat.prime_two hQbot
          have hM₂lt : M₂ < 3 := Nat.lt_of_not_ge fun hge ↦ hexp8
            (hexpQ ▸ (show 8 ≤ 2 ^ 3 from le_rfl).trans (Nat.pow_le_pow_right (by decide) hge))
          rcases (by omega : M₂ = 1 ∨ M₂ = 2) with hM₂_1 | hM₂_2
          · have hexp2 : Monoid.exponent Q = 2 := by rw [hexpQ, hM₂_1, pow_one]
            have hpf23 : (Nat.card G).primeFactors = {2, 3} := by rw [Finset.pair_comm, hpf]
            exact (not_isCyclicallySeparable_of_exponent_prime_and_card_prime Nat.prime_two
              (Or.inr rfl) (by decide) hpf23 hexp2 hP3 hsep).elim
          · have hexp4 : Monoid.exponent Q = 4 := by rw [hexpQ, hM₂_2]; rfl
            push Not at hcyc2
            exact (not_isCyclicallySeparable_of_exponent_four_unique_cyclic hpf hexp4 hP3 hexp3
              (fun C₁ C₂ hc1 hc2 hn1 hn2 ↦ by_contra fun hne ↦ hcyc2 C₁ C₂ hne hc1 hc2 hn1 hn2)
              hsep).elim
  · rcases hcond with h3 | ⟨_, h1 | h2 | h3 | h4 | h5 | h6 | h7⟩
    · exact isCyclicallySeparable_of_three_le_primeFactors h3
    · obtain ⟨p, q, hp, hq, hq5, hqp, hdvd⟩ := h1
      exact isCyclicallySeparable_of_two_primes_five_le hp hq hq5 hqp hdvd
    · obtain ⟨p, q, hp, hp5, hq23, ⟨P, -, hexp⟩, ⟨Q, hQ⟩⟩ := h2
      exact isCyclicallySeparable_of_five_le_and_sq_le_exponent hp hp5 hq23 hexp hQ
    · obtain ⟨p, q, hp, hp5, hq23, ⟨P, hP, -⟩, hQ⟩ := h3
      have hq : q.Prime := by rcases hq23 with rfl | rfl <;> decide
      exact isCyclicallySeparable_of_pElementSets hp hq
        (by rcases hq23 with rfl | rfl <;> omega)
        (le_trans (by decide : (3 : ℕ∞) ≤ 4)
          (Group.four_le_encard_pElementSet_of_five_le hp hp5 (dvd_card_of_sylow_ne_bot hp hP)))
        ((Group.three_le_encard_pElementSet_iff_of_two_or_three hq23).mpr hQ)
    · obtain ⟨hP, hQ⟩ := h4
      exact isCyclicallySeparable_of_pElementSets Nat.prime_two Nat.prime_three (by decide)
        ((Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inl rfl)).mpr hP)
        ((Group.three_le_encard_pElementSet_iff_of_two_or_three (Or.inr rfl)).mpr hQ)
    · obtain ⟨⟨P, C₁, C₂, hne, hc1, hc2, hn1, hn2⟩, ⟨Q, hQ⟩⟩ := h5
      exact isCyclicallySeparable_of_two_cyclic_four_subgroups hne hc1 hc2 hn1 hn2 hQ
    · obtain ⟨⟨P, -, hexp⟩, ⟨Q, hQ⟩⟩ := h6
      exact isCyclicallySeparable_of_eight_le_exponent_two hexp hQ
    · obtain ⟨⟨P, -, hexp⟩, ⟨Q, hQ⟩⟩ := h7
      exact isCyclicallySeparable_of_nine_le_exponent_three hexp hQ

end Papers.arxiv_2501_12307
