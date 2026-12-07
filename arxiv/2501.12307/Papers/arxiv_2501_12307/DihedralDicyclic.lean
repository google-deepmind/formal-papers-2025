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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.Nat.Totient
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Cyclic Separability of Order Supergraphs of Dihedral and Dicyclic Groups

This module formalizes Section 2 (Theorems 2.1 and 2.2, including Figure 1) of Ramesh Prasad Panda
and Papi Ray, *"Characterizing finite groups whose order supergraphs satisfy a connectivity
condition"* (`arXiv:2501.12307`):

1. **Theorem 2.1 (`isCyclicallySeparable_orderSupergraph_dihedralGroup_iff`)**: For every integer
   `n ≥ 3`, the order supergraph `Group.orderSupergraph (DihedralGroup n)` of the dihedral group
   of order `2 * n` is cyclically separable if and only if `n` is not a power of `2`, `5 ≤ n`,
   `n ≠ 6`, and `n ≠ 12`. All structural steps of the paper's proof are established:
   - Odd divisor `m ∣ n` with `5 ≤ m` (`p ≥ 5` giving `4 ≤ m.totient`, vs. `9 ∣ m` giving
     `6 ≤ m.totient`): `{g | orderOf g = m}` has cardinality `≥ 4`, the reflection locus
     `{g | ∃ i, g = DihedralGroup.sr i}` has cardinality `n ≥ 5`, and
     `S = (TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ {g | orderOf g = m}` is an
     explicit cyclic vertex cutset.
   - Absence of odd divisors `m ≥ 5` under `(¬ ∃ k, n = 2 ^ k) ∧ 5 ≤ n ∧ n ≠ 6 ∧ n ≠ 12`:
     `n = 3 * 2 ^ k` with `k ≥ 3` (`24 ∣ n`), and `{g | orderOf g = 3 ∨ orderOf g = 6}` and
     `{g | orderOf g = 8}` are disjoint anti-complete cliques of size `4`.
   - Converse obstructions at `n = 3`, `n = 2 ^ k`, `n = 6`, and `n = 12` (Figure 1).
2. **Theorem 2.2 (`isCyclicallySeparable_orderSupergraph_quaternionGroup_iff`)**: For every
   integer `n ≥ 2`, `Group.orderSupergraph (QuaternionGroup n)` is cyclically separable if and
   only if `n` is not a power of `2`.
3. **Concrete non-vacuity witnesses**: `DihedralGroup` at `n ∈ {3, 4, 5, 6, 9, 12, 24}` and
   `QuaternionGroup` at `n ∈ {2, 3, 6}`.

## Main declarations

* `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_dihedralGroup_iff`:
  characterization of cyclic separability of `Group.orderSupergraph (DihedralGroup n)` for `n ≥ 3`
  (Theorem 2.1).
* `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_quaternionGroup_iff`:
  characterization of cyclic separability of `Group.orderSupergraph (QuaternionGroup n)` for
  `n ≥ 2` (Theorem 2.2).

## Source correspondence

* `main.tex` (`arXiv:2501.12307v2`, Theorem 2.1, lines 108–165,
  including Figure 1): `isCyclicallySeparable_orderSupergraph_dihedralGroup_iff` and its forward
  and converse obstruction lemmas.
* `main.tex` (`arXiv:2501.12307v2`, Theorem 2.2, lines 169–177):
  `isCyclicallySeparable_orderSupergraph_quaternionGroup_iff` and
  `exists_isCyclicVertexCutset_quaternionGroup_of_odd_prime_dvd`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_12307

/-! ### 1. Arithmetic Dichotomies for Theorem 2.1 and Theorem 2.2 -/

private lemma exists_two_pow_mul_odd : ∀ {n : ℕ}, n ≠ 0 → ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0; rcases Nat.even_or_odd n with ⟨t, rfl⟩ | hodd
    · obtain ⟨k, m, hm, rfl⟩ := ih t (by omega) (by omega)
      exact ⟨k + 1, m, hm, by ring⟩
    · exact ⟨0, n, hodd, by simp⟩

private lemma not_exists_eq_two_pow_of_odd_prime_dvd {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdvd : p ∣ n) : ¬ ∃ k : ℕ, n = 2 ^ k := by
  rintro ⟨k, rfl⟩; have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hdvd); omega

/-- Case 1 of Theorem 2.1 (`main.tex`, line 124): if `m > 0` has a prime divisor `p ≥ 5`, then
`4 ≤ m.totient`. -/
theorem four_le_totient_of_prime_five_le_dvd {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hdvd : p ∣ m) : 4 ≤ m.totient := by
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hdvd)
  rw [Nat.totient_prime hp] at hle; omega

/-- Case 2 of Theorem 2.1 (`main.tex`, line 128): an odd integer `m ≥ 5` with no prime divisor
`p ≥ 5` is divisible by `9`, hence satisfies `6 ≤ m.totient`. -/
theorem nine_dvd_and_six_le_totient_of_odd {m : ℕ} (hodd : Odd m) (hm5 : 5 ≤ m)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ m) : 9 ∣ m ∧ 6 ≤ m.totient := by
  have hall3 : ∀ {p : ℕ}, p.Prime → p ∣ m → p = 3 := fun {p} hp hpm ↦ by
    have hp2 : p ≠ 2 := fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ hpm)
    have hlt5 : p < 5 := Nat.lt_of_not_ge fun hge ↦ hno ⟨p, hp, hge, hpm⟩
    have := hp.two_le; have : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide); omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain rfl : p = 3 := hall3 hp hpm
  obtain ⟨k, rfl⟩ := hpm
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain rfl : q = 3 := hall3 hq (hqk.trans (dvd_mul_left k 3))
  obtain ⟨t, rfl⟩ := hqk
  have hdvd9 : 9 ∣ 3 * (3 * t) := ⟨t, by ring⟩
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hdvd9)
  have htot9 : (9 : ℕ).totient = 6 := by decide
  exact ⟨hdvd9, by omega⟩

/-- Combining Cases 1 and 2 of Theorem 2.1 (`main.tex`, lines 124–128): every odd integer `m ≥ 5`
satisfies `4 ≤ m.totient`. -/
theorem four_le_totient_of_odd_of_five_le {m : ℕ} (hodd : Odd m) (hm5 : 5 ≤ m) :
    4 ≤ m.totient := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ m
  · obtain ⟨p, hp, hp5, hpm⟩ := h
    exact four_le_totient_of_prime_five_le_dvd (by omega) hp hp5 hpm
  · have h6 := (nine_dvd_and_six_le_totient_of_odd hodd hm5 h).2
    omega

/-- Arithmetic dichotomy in Theorem 2.1 (`main.tex`, line 132): if `n` has no odd divisor `m ≥ 5`,
is not a power of `2`, satisfies `5 ≤ n`, and `n ≠ 6, 12`, then `n = 3 * 2 ^ k` for some `k ≥ 3`. -/
theorem exists_eq_three_mul_two_pow_of_no_odd_divisor {n : ℕ}
    (hno_odd : ¬ ∃ m : ℕ, m ∣ n ∧ Odd m ∧ 5 ≤ m)
    (hnpow : ¬ ∃ k : ℕ, n = 2 ^ k) (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12) :
    ∃ k : ℕ, 3 ≤ k ∧ n = 3 * 2 ^ k := by
  obtain ⟨k, m, hm_odd, hnm⟩ := exists_two_pow_mul_odd (by omega : n ≠ 0)
  have hmn : m ∣ n := ⟨2 ^ k, by rw [hnm, mul_comm]⟩
  have hm_lt5 : m < 5 := Nat.lt_of_not_ge fun hge ↦ hno_odd ⟨m, hmn, hm_odd, hge⟩
  rcases hm_odd with ⟨t, rfl⟩
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · exact (hnpow ⟨k, by simpa using hnm⟩).elim
  · refine ⟨k, ?_, by omega⟩
    by_contra hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> omega

/-! ### 2. Element-Order Slices and Reflection Cliques in Dihedral Groups -/

private lemma orderOf_dihedralGroup_eq_two_or_dvd {n : ℕ} (g : DihedralGroup n) :
    orderOf g = 2 ∨ orderOf g ∣ n := by
  cases g with
  | r i =>
    refine Or.inr (orderOf_dvd_iff_pow_eq_one.mpr ?_)
    rw [DihedralGroup.r_pow, ZMod.natCast_self, mul_zero, DihedralGroup.r_zero]
  | sr i => exact Or.inl (DihedralGroup.orderOf_sr i)

private lemma mem_dihedralRotations_of_orderOf_ne_two {n : ℕ} {g : DihedralGroup n}
    (h : orderOf g ≠ 2) : g ∈ TauCeti.dihedralRotations n := by
  cases g with
  | r i => exact TauCeti.r_mem_dihedralRotations i
  | sr i => exact (h (DihedralGroup.orderOf_sr i)).elim

/-- For `n > 0` and any divisor `d ∣ n` with `d ≠ 2`, the exact-order slice
`{g : DihedralGroup n | orderOf g = d}` lies inside `TauCeti.dihedralRotations n` and has extended
cardinality `d.totient`. -/
theorem encard_setOf_orderOf_eq_dihedralGroup {n d : ℕ} (hn : 0 < n) (hdvd : d ∣ n)
    (hd2 : d ≠ 2) : {g : DihedralGroup n | orderOf g = d}.encard = d.totient := by
  have : NeZero n := ⟨hn.ne'⟩
  let C := TauCeti.dihedralRotations n
  let _ : Fintype C := Fintype.ofFinite C
  let F : Finset C := Finset.univ.filter fun x : C ↦ orderOf x = d
  have hF_card : F.card = d.totient := by
    refine IsCyclic.card_orderOf_eq_totient ?_
    rwa [← Nat.card_eq_fintype_card, TauCeti.card_dihedralRotations]
  have heq : {g : DihedralGroup n | orderOf g = d} = Subtype.val '' (F : Set C) := by
    ext g
    change orderOf g = d ↔ _
    simp only [F, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists]
    refine ⟨fun hg ↦ ?_,
      fun ⟨x, hx, hxg, hgx⟩ ↦ hgx ▸ (Subgroup.orderOf_coe ⟨x, hx⟩).trans hxg⟩
    have hgC : g ∈ C := mem_dihedralRotations_of_orderOf_ne_two (hg.trans_ne hd2)
    exact ⟨g, hgC, (Subgroup.orderOf_coe ⟨g, hgC⟩).symm.trans hg, rfl⟩
  rw [heq, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hF_card]

/-- In `DihedralGroup n` (`n > 0`), the reflection set `{g | ∃ i, g = DihedralGroup.sr i}` is a
clique of extended cardinality `n` in `Group.orderSupergraph (DihedralGroup n)`. -/
theorem isClique_and_encard_dihedralReflections {n : ℕ} (hn : 0 < n) :
    (Group.orderSupergraph (DihedralGroup n)).IsClique
        {g : DihedralGroup n | ∃ i : ZMod n, g = DihedralGroup.sr i} ∧
      {g : DihedralGroup n | ∃ i : ZMod n, g = DihedralGroup.sr i}.encard = n := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨(Group.isClique_orderSupergraph_setOf_orderOf_eq (d := 2) (by decide)).subset
      fun _ ⟨i, h⟩ ↦ h ▸ DihedralGroup.orderOf_sr i, ?_⟩
  have hrange : {g : DihedralGroup n | ∃ i : ZMod n, g = DihedralGroup.sr i} =
      Set.range (DihedralGroup.sr : ZMod n → DihedralGroup n) := by ext g; simp [eq_comm]
  have hinj : Function.Injective (DihedralGroup.sr : ZMod n → DihedralGroup n) :=
    fun _ _ h ↦ DihedralGroup.sr.inj h
  rw [hrange, ← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
    Nat.card_zmod]

/-! ### 3. Forward Direction of Theorem 2.1: Odd Divisors and Multiples of `24` -/

/-- Forward branch 1 of Theorem 2.1 (`main.tex`, lines 120–130): when `m ∣ n` with `Odd m` and
`5 ≤ m`, the set `S = (TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ {g | orderOf g = m}`
is a cyclic vertex cutset of `Group.orderSupergraph (DihedralGroup n)`. -/
theorem isCyclicVertexCutset_dihedralRotations_sdiff_of_odd_dvd {n m : ℕ} (hn : 0 < n)
    (hm_dvd : m ∣ n) (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (Group.orderSupergraph (DihedralGroup n)).IsCyclicVertexCutset
      ((TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ {g | orderOf g = m}) := by
  have hn5 : 5 ≤ n := hm5.trans (Nat.le_of_dvd hn hm_dvd)
  let A : Set (DihedralGroup n) := {g : DihedralGroup n | orderOf g = m}
  let B : Set (DihedralGroup n) := {g : DihedralGroup n | ∃ i : ZMod n, g = DihedralGroup.sr i}
  have hclA : (Group.orderSupergraph (DihedralGroup n)).IsClique A :=
    Group.isClique_orderSupergraph_setOf_orderOf_eq (by omega)
  obtain ⟨hclB, hcardB_eq⟩ := isClique_and_encard_dihedralReflections hn
  have hcardA : 4 ≤ A.encard := by
    rw [encard_setOf_orderOf_eq_dihedralGroup hn hm_dvd (by omega)]
    exact_mod_cast four_le_totient_of_odd_of_five_le hm_odd hm5
  have hcardB : 5 ≤ B.encard := hcardB_eq ▸ by exact_mod_cast hn5
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ ha ⟨i, hbi⟩ ↦ by
    have h2 : m = 2 := ha.symm.trans (hbi ▸ DihedralGroup.orderOf_sr i); omega
  have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ (Group.orderSupergraph (DihedralGroup n)).Adj a b := by
    rintro a ha _ ⟨i, rfl⟩ hadj
    change orderOf a = m at ha
    rcases (Group.orderSupergraph_adj.mp hadj).2.2.2 with hdvd | hdvd <;>
      rw [ha, DihedralGroup.orderOf_sr] at hdvd
    · have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd; omega
    · exact hm_odd.not_two_dvd_nat hdvd
  have hcompl : (A ∪ B)ᶜ =
      (TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ {g | orderOf g = m} := by
    ext g; cases g with
    | r i => simp [A, B, TauCeti.r_mem_dihedralRotations]
    | sr i => simp [B, TauCeti.sr_notMem_dihedralRotations]
  rw [← hcompl]
  exact SimpleGraph.isCyclicVertexCutset_compl_union_of_cliques hclA hclB
    ((by decide : (3 : ℕ∞) ≤ 4).trans hcardA) ((by decide : (3 : ℕ∞) ≤ 5).trans hcardB)
    hdisj hno

/-- Forward branch 2 of Theorem 2.1 (`main.tex`, line 132): when `24 ∣ n` (in particular for
`n = 3 * 2 ^ k` with `k ≥ 3`) and `0 < n`, `{g | orderOf g = 3 ∨ orderOf g = 6}` and
`{g | orderOf g = 8}` are disjoint anti-complete cliques of cardinality `4`, so their union's
complement is a cyclic vertex cutset of `Group.orderSupergraph (DihedralGroup n)`. -/
theorem isCyclicVertexCutset_dihedralGroup_of_twentyFour_dvd {n : ℕ} (hn : 0 < n)
    (hdvd24 : 24 ∣ n) :
    (Group.orderSupergraph (DihedralGroup n)).IsCyclicVertexCutset
      ({g : DihedralGroup n | orderOf g = 3 ∨ orderOf g = 6} ∪
        {g : DihedralGroup n | orderOf g = 8})ᶜ := by
  let A : Set (DihedralGroup n) := {g : DihedralGroup n | orderOf g = 3 ∨ orderOf g = 6}
  let B : Set (DihedralGroup n) := {g : DihedralGroup n | orderOf g = 8}
  have hclA : (Group.orderSupergraph (DihedralGroup n)).IsClique A :=
    Group.isClique_orderSupergraph_of_dvd (by decide) (by decide) (by decide)
  have hclB : (Group.orderSupergraph (DihedralGroup n)).IsClique B :=
    Group.isClique_orderSupergraph_setOf_orderOf_eq (by decide)
  have hA_eq : A.encard = 4 := by
    have hdisj36 : Disjoint {g : DihedralGroup n | orderOf g = 3}
        {g : DihedralGroup n | orderOf g = 6} :=
      Set.disjoint_left.mpr fun _ h3 h6 ↦ absurd (h3.symm.trans h6) (by decide)
    change ({g : DihedralGroup n | orderOf g = 3} ∪
        {g : DihedralGroup n | orderOf g = 6}).encard = 4
    rw [Set.encard_union_eq hdisj36,
      encard_setOf_orderOf_eq_dihedralGroup hn ((by decide : 3 ∣ 24).trans hdvd24) (by decide),
      encard_setOf_orderOf_eq_dihedralGroup hn ((by decide : 6 ∣ 24).trans hdvd24) (by decide)]
    decide
  have hB_eq : B.encard = 4 := by
    rw [encard_setOf_orderOf_eq_dihedralGroup hn ((by decide : 8 ∣ 24).trans hdvd24) (by decide)]
    decide
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x ha hb ↦ by
    change orderOf x = 8 at hb; rcases ha with h3 | h6 <;> omega
  have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ (Group.orderSupergraph (DihedralGroup n)).Adj a b := by
    intro a ha b hb hadj
    change orderOf b = 8 at hb
    rcases (Group.orderSupergraph_adj.mp hadj).2.2.2 with hdvd | hdvd <;>
      rcases ha with ha3 | ha6 <;> rw [hb] at hdvd <;>
      first | (rw [ha3] at hdvd; exact absurd hdvd (by decide))
            | (rw [ha6] at hdvd; exact absurd hdvd (by decide))
  exact SimpleGraph.isCyclicVertexCutset_compl_union_of_cliques hclA hclB
    (by rw [hA_eq]; decide) (by rw [hB_eq]; decide) hdisj hno

/-! ### 4. Converse Obstructions of Theorem 2.1 (`n = 3`, `2 ^ k`, `6`, `12`) -/

/-- Converse case `n = 3` of Theorem 2.1 (`main.tex`, line 134): `DihedralGroup 3` has `6` elements
and a connected order supergraph, so it is not cyclically separable. -/
theorem not_isCyclicallySeparable_orderSupergraph_dihedralGroup_three :
    ¬ (Group.orderSupergraph (DihedralGroup 3)).IsCyclicallySeparable := by
  refine SimpleGraph.not_isCyclicallySeparable_of_preconnected_of_encard_le_six
    Group.connected_orderSupergraph.preconnected ?_
  rw [ENat.card_eq_coe_natCard, DihedralGroup.nat_card]; decide

/-- Converse case `n = 2 ^ k` of Theorem 2.1 (`main.tex`, line 134): `DihedralGroup (2 ^ k)` is a
`2`-group, so its order supergraph is complete. -/
theorem orderSupergraph_dihedralGroup_two_pow_eq_top (k : ℕ) :
    Group.orderSupergraph (DihedralGroup (2 ^ k)) = ⊤ := by
  have hcard : Nat.card (DihedralGroup (2 ^ k)) = 2 ^ (k + 1) := by
    rw [DihedralGroup.nat_card]; ring
  exact Group.orderSupergraph_eq_top_of_isPGroup Nat.prime_two (IsPGroup.of_card hcard)

/-- For every `k : ℕ`, `Group.orderSupergraph (DihedralGroup (2 ^ k))` is not cyclically
separable. -/
theorem not_isCyclicallySeparable_orderSupergraph_dihedralGroup_two_pow (k : ℕ) :
    ¬ (Group.orderSupergraph (DihedralGroup (2 ^ k))).IsCyclicallySeparable := by
  rw [orderSupergraph_dihedralGroup_two_pow_eq_top]
  exact SimpleGraph.not_isCyclicallySeparable_top

private lemma universal_orderOf_one_or_exponent {n : ℕ} [NeZero n] (heven : 2 ∣ n) :
    ∀ u ∈ {g : DihedralGroup n | orderOf g = 1 ∨ orderOf g = n},
      ∀ v : DihedralGroup n, u ≠ v → (Group.orderSupergraph (DihedralGroup n)).Adj u v := by
  rintro u (hu1 | hun) v hne
  · obtain rfl : u = 1 := orderOf_eq_one_iff.mp hu1
    exact Group.orderSupergraph_adj_one_left.mpr hne.symm
  · refine Group.orderSupergraph_adj_of_finite.mpr ⟨hne, Or.inr ?_⟩
    rw [hun]; exact (orderOf_dihedralGroup_eq_two_or_dvd v).elim (fun h2 ↦ h2 ▸ heven) id

private lemma dvd_six_cases {d : ℕ} (hpos : 0 < d) (hdvd : d ∣ 6) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
  have hle : d ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma dvd_twelve_cases {d : ℕ} (hpos : 0 < d) (hdvd : d ∣ 12) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12 := by
  have hle : d ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
      d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- Converse case `n = 6` of Theorem 2.1 (`main.tex`, line 136): deleting the universal vertex set
`{g | orderOf g = 1 ∨ orderOf g = 6}` leaves `{g | orderOf g = 3}` (size `2`) and the clique
`{g | orderOf g = 2}`, so `Group.orderSupergraph (DihedralGroup 6)` is not cyclically separable. -/
theorem not_isCyclicallySeparable_orderSupergraph_dihedralGroup_six :
    ¬ (Group.orderSupergraph (DihedralGroup 6)).IsCyclicallySeparable := by
  let U : Set (DihedralGroup 6) := {g : DihedralGroup 6 | orderOf g = 1 ∨ orderOf g = 6}
  rw [← SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal
    (universal_orderOf_one_or_exponent (n := 6) (by decide))]
  let A : Set ↑Uᶜ := Subtype.val ⁻¹' {g : DihedralGroup 6 | orderOf g = 3}
  let B : Set ↑Uᶜ := Subtype.val ⁻¹' {g : DihedralGroup 6 | orderOf g = 2}
  have hcov : A ∪ B = Set.univ := by
    ext x
    change orderOf x.1 = 3 ∨ orderOf x.1 = 2 ↔ True
    simp only [iff_true]
    have hxU : ¬ (orderOf x.1 = 1 ∨ orderOf x.1 = 6) := x.2
    rcases orderOf_dihedralGroup_eq_two_or_dvd x.1 with h2 | hdvd6
    · exact Or.inr h2
    · rcases dvd_six_cases (orderOf_pos x.1) hdvd6 with h1 | h2 | h3 | h6 <;> omega
  have hclB : ((Group.orderSupergraph (DihedralGroup 6)).induce Uᶜ).IsClique B :=
    fun _ hx _ hy hne ↦ Group.isClique_orderSupergraph_setOf_orderOf_eq (by decide)
      hx hy (Subtype.coe_ne_coe.mpr hne)
  have hA : A.encard ≤ 2 := by
    have hle : A.encard ≤ {g : DihedralGroup 6 | orderOf g = 3}.encard :=
      Set.encard_le_encard_of_injOn (Set.mapsTo_preimage _ _) Subtype.val_injective.injOn
    rw [encard_setOf_orderOf_eq_dihedralGroup (by decide) (by decide) (by decide)] at hle
    exact hle.trans (by decide)
  exact SimpleGraph.not_isCyclicallySeparable_of_clique_union_small hcov hclB hA

/-- Converse case `n = 12` of Theorem 2.1 (`main.tex`, lines 138–164 and Figure 1): deleting the
universal vertex set `{g | orderOf g = 1 ∨ orderOf g = 12}` leaves the four-clique chain
`A₁ = {orderOf = 4}` (`encard = 2`), `A₂ = {orderOf = 2}` (`encard = 13`), `A₃ = {orderOf = 6}`
(`encard = 2`), and `A₄ = {orderOf = 3}` (`encard = 2`), so
`Group.orderSupergraph (DihedralGroup 12)` is not cyclically separable. -/
theorem not_isCyclicallySeparable_orderSupergraph_dihedralGroup_twelve :
    ¬ (Group.orderSupergraph (DihedralGroup 12)).IsCyclicallySeparable := by
  let G := Group.orderSupergraph (DihedralGroup 12)
  let U : Set (DihedralGroup 12) := {g : DihedralGroup 12 | orderOf g = 1 ∨ orderOf g = 12}
  rw [← SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal
    (universal_orderOf_one_or_exponent (n := 12) (by decide))]
  let A₁ : Set ↑Uᶜ := Subtype.val ⁻¹' {g : DihedralGroup 12 | orderOf g = 4}
  let A₂ : Set ↑Uᶜ := Subtype.val ⁻¹' {g : DihedralGroup 12 | orderOf g = 2}
  let A₃ : Set ↑Uᶜ := Subtype.val ⁻¹' {g : DihedralGroup 12 | orderOf g = 6}
  let A₄ : Set ↑Uᶜ := Subtype.val ⁻¹' {g : DihedralGroup 12 | orderOf g = 3}
  have hcov : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ := by
    ext x
    change ((orderOf x.1 = 4 ∨ orderOf x.1 = 2) ∨ orderOf x.1 = 6) ∨ orderOf x.1 = 3 ↔ True
    simp only [iff_true]
    have hxU : ¬ (orderOf x.1 = 1 ∨ orderOf x.1 = 12) := x.2
    rcases orderOf_dihedralGroup_eq_two_or_dvd x.1 with h2 | hdvd12
    · exact Or.inl (Or.inl (Or.inr h2))
    · rcases dvd_twelve_cases (orderOf_pos x.1) hdvd12 with h1 | h2 | h3 | h4 | h6 | h12 <;> omega
  have hcl12 : (G.induce Uᶜ).IsClique (A₁ ∪ A₂) := fun x hx y hy hne ↦
    Group.isClique_orderSupergraph_of_dvd (by decide) (by decide) (by decide)
      hx.symm hy.symm (Subtype.coe_ne_coe.mpr hne)
  have hcl23 : (G.induce Uᶜ).IsClique (A₂ ∪ A₃) := fun _ hx _ hy hne ↦
    Group.isClique_orderSupergraph_of_dvd (by decide) (by decide) (by decide)
      hx hy (Subtype.coe_ne_coe.mpr hne)
  have hcl34 : (G.induce Uᶜ).IsClique (A₃ ∪ A₄) := fun x hx y hy hne ↦
    Group.isClique_orderSupergraph_of_dvd (by decide) (by decide) (by decide)
      hx.symm hy.symm (Subtype.coe_ne_coe.mpr hne)
  have h1 : A₁.encard ≤ 2 := by
    have hle : A₁.encard ≤ {g : DihedralGroup 12 | orderOf g = 4}.encard :=
      Set.encard_le_encard_of_injOn (Set.mapsTo_preimage _ _) Subtype.val_injective.injOn
    rw [encard_setOf_orderOf_eq_dihedralGroup (by decide) (by decide) (by decide)] at hle
    exact hle.trans (by decide)
  have h4 : A₄.encard ≤ 2 := by
    have hle : A₄.encard ≤ {g : DihedralGroup 12 | orderOf g = 3}.encard :=
      Set.encard_le_encard_of_injOn (Set.mapsTo_preimage _ _) Subtype.val_injective.injOn
    rw [encard_setOf_orderOf_eq_dihedralGroup (by decide) (by decide) (by decide)] at hle
    exact hle.trans (by decide)
  exact SimpleGraph.not_isCyclicallySeparable_of_four_clique_chain hcov hcl12 hcl23 hcl34 h1 h4

/-! ### 5. Headline Theorem 2.1: Dihedral Order Supergraph Separability -/

/-- **Theorem 2.1** (`arXiv:2501.12307v2`, `main.tex` lines 108–117): for any integer `n ≥ 3`, the
order supergraph `Group.orderSupergraph (DihedralGroup n)` is cyclically separable if and only if
`n` is not a power of `2`, `5 ≤ n`, `n ≠ 6`, and `n ≠ 12`. -/
theorem isCyclicallySeparable_orderSupergraph_dihedralGroup_iff {n : ℕ} (hn : 3 ≤ n) :
    (Group.orderSupergraph (DihedralGroup n)).IsCyclicallySeparable ↔
      (¬ ∃ k : ℕ, n = 2 ^ k) ∧ 5 ≤ n ∧ n ≠ 6 ∧ n ≠ 12 := by
  constructor
  · intro hsep
    refine ⟨fun ⟨k, hk⟩ ↦ not_isCyclicallySeparable_orderSupergraph_dihedralGroup_two_pow k
        (hk ▸ hsep), ?_,
      fun h6 ↦ not_isCyclicallySeparable_orderSupergraph_dihedralGroup_six (h6 ▸ hsep),
      fun h12 ↦ not_isCyclicallySeparable_orderSupergraph_dihedralGroup_twelve (h12 ▸ hsep)⟩
    by_contra hlt5
    rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    · exact not_isCyclicallySeparable_orderSupergraph_dihedralGroup_three hsep
    · exact not_isCyclicallySeparable_orderSupergraph_dihedralGroup_two_pow 2 hsep
  · rintro ⟨hnpow, hn5, hn6, hn12⟩
    by_cases hodd_div : ∃ m : ℕ, m ∣ n ∧ Odd m ∧ 5 ≤ m
    · obtain ⟨m, hm_dvd, hm_odd, hm5⟩ := hodd_div
      exact ⟨_, isCyclicVertexCutset_dihedralRotations_sdiff_of_odd_dvd (by omega)
        hm_dvd hm_odd hm5⟩
    · obtain ⟨k, hk3, rfl⟩ :=
        exists_eq_three_mul_two_pow_of_no_odd_divisor hodd_div hnpow hn5 hn6 hn12
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk3
      have hdvd24 : 24 ∣ 3 * 2 ^ (3 + t) := ⟨2 ^ t, by rw [pow_add]; ring⟩
      exact ⟨_, isCyclicVertexCutset_dihedralGroup_of_twentyFour_dvd (by positivity) hdvd24⟩

/-! ### 6. Headline Theorem 2.2: Dicyclic (Generalized Quaternion) Groups -/

/-- Converse branch of Theorem 2.2 (`main.tex`, line 174): `QuaternionGroup (2 ^ k)` has order
`2 ^ (k + 2)` and hence complete order supergraph. -/
theorem orderSupergraph_quaternionGroup_two_pow_eq_top (k : ℕ) :
    Group.orderSupergraph (QuaternionGroup (2 ^ k)) = ⊤ :=
  Group.orderSupergraph_eq_top_of_isPGroup Nat.prime_two
    (IsPGroup.of_card (QuaternionGroup.nat_card_two_pow k))

/-- For every `k : ℕ`, `Group.orderSupergraph (QuaternionGroup (2 ^ k))` is not cyclically
separable. -/
theorem not_isCyclicallySeparable_orderSupergraph_quaternionGroup_two_pow (k : ℕ) :
    ¬ (Group.orderSupergraph (QuaternionGroup (2 ^ k))).IsCyclicallySeparable := by
  rw [orderSupergraph_quaternionGroup_two_pow_eq_top]
  exact SimpleGraph.not_isCyclicallySeparable_top

private lemma encard_setOf_orderOf_eq_quaternionGroup {n d : ℕ} (hn : 0 < n) (hdvd : d ∣ 2 * n)
    (hd4 : d ≠ 4) : {g : QuaternionGroup n | orderOf g = d}.encard = d.totient := by
  have : NeZero n := ⟨hn.ne'⟩
  let C := TauCeti.quaternionRotations n
  let _ : Fintype C := Fintype.ofFinite C
  let F : Finset C := Finset.univ.filter fun x : C ↦ orderOf x = d
  have hF_card : F.card = d.totient := by
    refine IsCyclic.card_orderOf_eq_totient ?_
    rwa [← Nat.card_eq_fintype_card, QuaternionGroup.card_quaternionRotations]
  have heq : {g : QuaternionGroup n | orderOf g = d} = Subtype.val '' (F : Set C) := by
    ext g; change orderOf g = d ↔ _
    simp only [F, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists]
    refine ⟨fun hg ↦ ?_,
      fun ⟨x, hx, hxg, hgx⟩ ↦ hgx ▸ (Subgroup.orderOf_coe ⟨x, hx⟩).trans hxg⟩
    cases g with
    | a i =>
      have haC : QuaternionGroup.a i ∈ C := TauCeti.a_mem_quaternionRotations i
      exact ⟨QuaternionGroup.a i, haC, (Subgroup.orderOf_coe ⟨_, haC⟩).symm.trans hg, rfl⟩
    | xa i => exact (hd4 (hg.symm.trans (QuaternionGroup.orderOf_xa i))).elim
  rw [heq, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hF_card]

/-- Forward branch of Theorem 2.2 (`main.tex`, lines 176–177): if `n ≥ 2` is divisible by an odd
prime `p ≥ 3`, then there exists `x : QuaternionGroup n` of order `2 * p` such that
`{x} ∪ {g | orderOf g = p}` (clique of size `p ≥ 3`) and `{g | ∃ i, g = QuaternionGroup.xa i}`
(clique of order-`4` elements of size `2 * n ≥ 4`) are disjoint and anti-complete, making the
complement of their union a cyclic vertex cutset. -/
theorem exists_isCyclicVertexCutset_quaternionGroup_of_odd_prime_dvd {n p : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hdvd : p ∣ n) :
    ∃ x : QuaternionGroup n, orderOf x = 2 * p ∧
      (Group.orderSupergraph (QuaternionGroup n)).IsCyclicVertexCutset
        (({x} ∪ {g : QuaternionGroup n | orderOf g = p}) ∪
          {g : QuaternionGroup n | ∃ i : ZMod (2 * n), g = QuaternionGroup.xa i})ᶜ := by
  have : NeZero n := ⟨by omega⟩
  have ⟨q, hnq⟩ := hdvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by subst hq0; simp at hnq; omega
  let x : QuaternionGroup n := (QuaternionGroup.a 1 : QuaternionGroup n) ^ q
  have hx_ord : orderOf x = 2 * p := by
    rw [orderOf_pow' _ hq_pos.ne', QuaternionGroup.orderOf_a_one]
    have h2n : 2 * n = 2 * p * q := by rw [hnq]; ring
    rw [h2n, Nat.gcd_eq_right (dvd_mul_left q (2 * p)), Nat.mul_div_left _ hq_pos]
  refine ⟨x, hx_ord, ?_⟩
  let C : Set (QuaternionGroup n) := {x} ∪ {g : QuaternionGroup n | orderOf g = p}
  let A : Set (QuaternionGroup n) :=
    {g : QuaternionGroup n | ∃ i : ZMod (2 * n), g = QuaternionGroup.xa i}
  have hclC : (Group.orderSupergraph (QuaternionGroup n)).IsClique C :=
    (Group.isClique_orderSupergraph_of_dvd hp.pos (by omega) (dvd_mul_left p 2)).subset
      fun _ h ↦ h.elim (fun hx ↦ Or.inr (hx ▸ hx_ord)) Or.inl
  have hclA : (Group.orderSupergraph (QuaternionGroup n)).IsClique A :=
    (Group.isClique_orderSupergraph_setOf_orderOf_eq (d := 4) (by decide)).subset
      fun _ ⟨i, hi⟩ ↦ hi ▸ QuaternionGroup.orderOf_xa i
  have hcardC : 3 ≤ C.encard := by
    have hdisj_x : Disjoint ({x} : Set (QuaternionGroup n))
        {g : QuaternionGroup n | orderOf g = p} :=
      Set.disjoint_singleton_left.mpr fun hxp ↦ by change orderOf x = p at hxp; omega
    have hp_encard : {g : QuaternionGroup n | orderOf g = p}.encard = (p - 1 : ℕ) := by
      rw [encard_setOf_orderOf_eq_quaternionGroup (by omega) (hdvd.trans (dvd_mul_left n 2))
        (fun h4 : p = 4 ↦ absurd (h4 ▸ hp) (by decide)), Nat.totient_prime hp]
    rw [Set.encard_union_eq hdisj_x, Set.encard_singleton, hp_encard]
    exact_mod_cast (by omega : 3 ≤ 1 + (p - 1))
  have hcardA : 3 ≤ A.encard := by
    have hrange : A = Set.range (QuaternionGroup.xa : ZMod (2 * n) → QuaternionGroup n) := by
      ext g; simp [A, eq_comm]
    have hinj : Function.Injective (QuaternionGroup.xa : ZMod (2 * n) → QuaternionGroup n) :=
      fun _ _ h ↦ QuaternionGroup.xa.inj h
    rw [hrange, ← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_zmod]
    exact_mod_cast (by omega : 3 ≤ 2 * n)
  have hnp4 : ¬ p ∣ 4 := fun h ↦ by
    have h2 : p ≤ 2 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (p := p) (n := 2) h); omega
  have hn4p : ¬ 4 ∣ p := fun h ↦ ((Nat.dvd_prime hp).mp h).elim (by omega)
    fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hn4_2p : ¬ 4 ∣ 2 * p := fun h ↦ by
    have h2p : 2 ∣ p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (show 2 * 2 ∣ 2 * p from h)
    rcases (Nat.dvd_prime hp).mp h2p with h1 | h2 <;> omega
  have hdisj : Disjoint C A := Set.disjoint_left.mpr fun g hg ⟨i, hgi⟩ ↦ by
    rcases hg with rfl | hgp
    · rw [hgi, QuaternionGroup.orderOf_xa] at hx_ord; omega
    · change orderOf g = p at hgp; rw [hgi, QuaternionGroup.orderOf_xa] at hgp
      exact hn4p (hgp ▸ dvd_rfl)
  have hno : ∀ c ∈ C, ∀ a ∈ A, ¬ (Group.orderSupergraph (QuaternionGroup n)).Adj c a := by
    rintro c (rfl | hcp) _ ⟨i, rfl⟩ hadj
    · rcases (Group.orderSupergraph_adj.mp hadj).2.2.2 with hdvd4 | h4dvd <;>
        rw [hx_ord, QuaternionGroup.orderOf_xa] at *
      · exact hnp4 ((dvd_mul_left p 2).trans hdvd4)
      · exact hn4_2p h4dvd
    · change orderOf c = p at hcp
      rcases (Group.orderSupergraph_adj.mp hadj).2.2.2 with hdvd4 | h4dvd <;>
        rw [hcp, QuaternionGroup.orderOf_xa] at *
      · exact hnp4 hdvd4
      · exact hn4p h4dvd
  exact SimpleGraph.isCyclicVertexCutset_compl_union_of_cliques hclC hclA hcardC hcardA hdisj hno

/-- **Theorem 2.2** (`arXiv:2501.12307v2`, `main.tex` lines 169–171): for any integer `n ≥ 2`, the
order supergraph `Group.orderSupergraph (QuaternionGroup n)` is cyclically separable if and only if
`n` is not a power of `2`. -/
theorem isCyclicallySeparable_orderSupergraph_quaternionGroup_iff {n : ℕ} (hn : 2 ≤ n) :
    (Group.orderSupergraph (QuaternionGroup n)).IsCyclicallySeparable ↔
      ¬ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun hsep ⟨k, hk⟩ ↦
      not_isCyclicallySeparable_orderSupergraph_quaternionGroup_two_pow k (hk ▸ hsep),
    fun hnpow ↦ ?_⟩
  obtain ⟨k, m, hm_odd, hnm⟩ := exists_two_pow_mul_odd (by omega : n ≠ 0)
  have hm1 : m ≠ 1 := fun h1 ↦ hnpow ⟨k, by simpa [h1] using hnm⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hp2 : p ≠ 2 := fun h2 ↦ hm_odd.not_two_dvd_nat (h2 ▸ hpm)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpn : p ∣ n := hpm.trans ⟨2 ^ k, by rw [hnm, mul_comm]⟩
  obtain ⟨_, -, hcut⟩ := exists_isCyclicVertexCutset_quaternionGroup_of_odd_prime_dvd hn hp hp3 hpn
  exact ⟨_, hcut⟩

/-! ### 7. Concrete Non-Vacuity Benchmarks -/

/-- `DihedralGroup 4` (`D_8`, `n = 2 ^ 2`) has a non-cyclically-separable order supergraph. -/
theorem not_isCyclicallySeparable_orderSupergraph_dihedralGroup_four :
    ¬ (Group.orderSupergraph (DihedralGroup 4)).IsCyclicallySeparable :=
  not_isCyclicallySeparable_orderSupergraph_dihedralGroup_two_pow 2

/-- `DihedralGroup 5` (`D_{10}`, prime odd divisor `p = 5`, Case 1 of Theorem 2.1) has a
cyclically separable order supergraph. -/
theorem isCyclicallySeparable_orderSupergraph_dihedralGroup_five :
    (Group.orderSupergraph (DihedralGroup 5)).IsCyclicallySeparable :=
  (isCyclicallySeparable_orderSupergraph_dihedralGroup_iff (by decide)).mpr
    ⟨not_exists_eq_two_pow_of_odd_prime_dvd (p := 5) (by decide) (by decide) dvd_rfl,
      by decide, by decide, by decide⟩

/-- `DihedralGroup 9` (`D_{18}`, odd divisor `9` with no prime divisor `≥ 5`, Case 2 of
Theorem 2.1) has a cyclically separable order supergraph. -/
theorem isCyclicallySeparable_orderSupergraph_dihedralGroup_nine :
    (Group.orderSupergraph (DihedralGroup 9)).IsCyclicallySeparable :=
  (isCyclicallySeparable_orderSupergraph_dihedralGroup_iff (by decide)).mpr
    ⟨not_exists_eq_two_pow_of_odd_prime_dvd (p := 3) (by decide) (by decide) (by decide),
      by decide, by decide, by decide⟩

/-- `DihedralGroup 24` (`D_{48}`, `n = 3 * 2 ^ 3`, smallest even `n` with no odd divisor `≥ 5`)
has a cyclically separable order supergraph. -/
theorem isCyclicallySeparable_orderSupergraph_dihedralGroup_twentyFour :
    (Group.orderSupergraph (DihedralGroup 24)).IsCyclicallySeparable :=
  (isCyclicallySeparable_orderSupergraph_dihedralGroup_iff (by decide)).mpr
    ⟨not_exists_eq_two_pow_of_odd_prime_dvd (p := 3) (by decide) (by decide) (by decide),
      by decide, by decide, by decide⟩

/-- `QuaternionGroup 2` (`Q_8`, `n = 2 ^ 1`) has a non-cyclically-separable order supergraph. -/
theorem not_isCyclicallySeparable_orderSupergraph_quaternionGroup_two :
    ¬ (Group.orderSupergraph (QuaternionGroup 2)).IsCyclicallySeparable :=
  not_isCyclicallySeparable_orderSupergraph_quaternionGroup_two_pow 1

/-- `QuaternionGroup 3` (`Q_{12}`, odd prime `n = 3`) has a cyclically separable order
supergraph. -/
theorem isCyclicallySeparable_orderSupergraph_quaternionGroup_three :
    (Group.orderSupergraph (QuaternionGroup 3)).IsCyclicallySeparable :=
  (isCyclicallySeparable_orderSupergraph_quaternionGroup_iff (by decide)).mpr
    (not_exists_eq_two_pow_of_odd_prime_dvd (p := 3) (by decide) (by decide) dvd_rfl)

/-- `QuaternionGroup 6` (`Q_{24}`, composite non-power-of-two `n = 6`, contrasting with
`DihedralGroup 6`) has a cyclically separable order supergraph. -/
theorem isCyclicallySeparable_orderSupergraph_quaternionGroup_six :
    (Group.orderSupergraph (QuaternionGroup 6)).IsCyclicallySeparable :=
  (isCyclicallySeparable_orderSupergraph_quaternionGroup_iff (by decide)).mpr
    (not_exists_eq_two_pow_of_odd_prime_dvd (p := 3) (by decide) (by decide) (by decide))

end Papers.arxiv_2501_12307
