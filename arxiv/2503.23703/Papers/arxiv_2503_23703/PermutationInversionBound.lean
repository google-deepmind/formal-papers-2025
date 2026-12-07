module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23703.PermutationInversion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Tactic.Positivity

/-!
# Extremal Upper Bound on Inversions of Families of Permutations

This module builds on `Papers.arxiv_2503_23703.PermutationInversion` to prove Lemma 6.4,
Theorem 6.2, and Remark 6.3 (i)–(ii) from Section 6 of Grigoriev and Garay López
(`arXiv:2503.23703v1`):

- Deletion pigeonhole lemma for $n \ge 3$ (Lemma 6.4): every $(n - 1)$-subset of the
  ground set is an inversion of `0` or `2` single-element deletions, giving the double-counting
  inequality `∑ j, familyInvCount (w \ j) ≤ 2 * (Fintype.card α).choose (n - 1)` and an averaging
  index with at most `2 * |α| ^ (n - 1) / n !` inversions.
- Inductive upper bound on family inversions (Theorem 6.2): global-minimum pruning
  when two permutations share a global minimum, erasure reduction at a distinct global minimum,
  and induction on ground-set size establishing the explicit non-asymptotic inequality
  `familyInvCount w ≤ 2 * r ^ n / (n * n !) + (n - 1) * r ^ (n - 1)` for all `n ≥ 2` and `r ≥ 0`,
  together with `Asymptotics.IsBigO` formulations.
- Asymptotic comparison with the binomial bound (Remark 6.3 (i)–(ii)):
  two-sided $n = 2$ asymptotics, the binomial expansion `(r.choose n : ℝ) - r ^ n / n ! =
  O(r ^ (n - 1))`, and eventual strict improvement `maxFamilyInvCount n r < r.choose n` for all
  `n ≥ 3`.
- Concrete non-vacuity and sharpness witnesses for $n = 2, 3$ on `Fin 3` and `Fin 4`.

## Main declarations

* `card_filter_isFamilyInversion_delete_eq_zero_or_two`, `sum_delete_familyInvCount_le`,
  `exists_delete_familyInvCount_le`: deletion pigeonhole dichotomy (`0` or `2` indices) and
  averaging upper bound (Lemma 6.4).
* `familyInvCount_eq_restrictPerm_erase_of_minPreimage_univ_eq`,
  `card_filter_familyInvFinset_mem_disjoint_le`: global-minimum pruning and erasure reduction at
  a distinct global minimum preimage.
* `familyInvCount_fin_le_explicit`, `familyInvCount_le_explicit`, `maxFamilyInvCount_le_explicit`,
  `exists_familyInvCount_le`, `maxFamilyInvCount_sub_posPart_isBigO`,
  `exists_isBigO_maxFamilyInvCount_le`: explicit non-asymptotic upper bound and `IsBigO` forms of
  Theorem 6.2.
* `maxFamilyInvCount_two_sub_isBigO`, `choose_sub_pow_div_factorial_isBigO`,
  `eventually_maxFamilyInvCount_lt_choose`: Remark 6.3 (i)–(ii).
* `familyInvCount_witness_fin2_fin3_fin4`, `familyInvCount_witness_fin3_r3`,
  `familyInvCount_witness_fin3_r4`: concrete witnesses for $n = 2, 3$ on `Fin 3` and `Fin 4`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 6
(Lemma 6.4, Theorem 6.2, and Remark 6.3 (i)–(ii)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23703

open Equiv
open scoped Asymptotics

/-! ### Deletion pigeonhole lemma for $n \ge 3$ -/

section DeletionPigeonhole

/-- Fiber dichotomy for deleted families: for `2 ≤ n` (in particular `3 ≤ n`), every
`(n - 1)`-element subset `s` of `α` is an inversion of `(fun k : {k : Fin n // k ≠ j} ↦ w k.1)`
for either `0` or `2` indices `j : Fin n`. -/
theorem card_filter_isFamilyInversion_delete_eq_zero_or_two {α : Type*} [LinearOrder α]
    {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Perm α) {s : Finset α} (hs_card : s.card = n - 1)
    [DecidablePred (fun j : Fin n ↦
      IsFamilyInversion (fun k : {k : Fin n // k ≠ j} ↦ w k.1) s)] :
    (Finset.univ.filter (fun j : Fin n ↦
      IsFamilyInversion (fun k : {k : Fin n // k ≠ j} ↦ w k.1) s)).card = 0 ∨
    (Finset.univ.filter (fun j : Fin n ↦
      IsFamilyInversion (fun k : {k : Fin n // k ≠ j} ↦ w k.1) s)).card = 2 := by
  set J := Finset.univ.filter (fun j : Fin n ↦
    IsFamilyInversion (fun k : {k : Fin n // k ≠ j} ↦ w k.1) s)
  rcases J.eq_empty_or_nonempty with hJ | ⟨j₁, hj₁⟩
  · exact Or.inl (Finset.card_eq_zero.mpr hJ)
  · right
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let f : Fin n → α := fun k ↦ minPreimage (w k) s hs
    have hj₁_inv : IsFamilyInversion (fun k : {k : Fin n // k ≠ j₁} ↦ w k.1) s :=
      (Finset.mem_filter.mp hj₁).2
    have hfj₁_mem : f j₁ ∈ Finset.univ.image (fun k : {k : Fin n // k ≠ j₁} ↦ f k.1) := by
      rw [hj₁_inv.image_minPreimage_eq hs]
      exact minPreimage_mem (w j₁) s hs
    obtain ⟨⟨j₂, hj₂_ne⟩, -, hfj₂⟩ := Finset.mem_image.mp hfj₁_mem
    have hinj₁ := hj₁_inv.injective_minPreimage hs
    have hcoll : ∀ a b : Fin n, a ≠ b → f a = f b →
        (a = j₁ ∧ b = j₂) ∨ (a = j₂ ∧ b = j₁) := by
      intro a b hab hfab
      by_cases ha : a = j₁
      · subst a
        refine Or.inl ⟨rfl, ?_⟩
        exact congrArg Subtype.val (@hinj₁ ⟨b, hab.symm⟩ ⟨j₂, hj₂_ne⟩ (hfab.symm.trans hfj₂.symm))
      · by_cases hb : b = j₁
        · subst b
          refine Or.inr ⟨?_, rfl⟩
          exact congrArg Subtype.val (@hinj₁ ⟨a, ha⟩ ⟨j₂, hj₂_ne⟩ (hfab.trans hfj₂.symm))
        · exact absurd (congrArg Subtype.val (@hinj₁ ⟨a, ha⟩ ⟨b, hb⟩ hfab)) hab
    have hJ_eq : J = {j₁, j₂} := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, isFamilyInversion_iff_injective_of_nonempty hs]
      have hcard_sub : Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcard_sub]
      simp only [hs_card, true_and]
      refine ⟨fun hinj ↦ ?_, fun hj_mem ⟨a, ha⟩ ⟨b, hb⟩ hfab ↦ ?_⟩
      · by_contra hnot
        push Not at hnot
        have h12 := @hinj ⟨j₁, Ne.symm hnot.1⟩ ⟨j₂, Ne.symm hnot.2⟩ hfj₂.symm
        exact hj₂_ne (congrArg Subtype.val h12).symm
      · apply Subtype.ext
        by_contra hab
        rcases hcoll a b hab hfab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hj_mem with rfl | rfl <;> contradiction
    rw [hJ_eq, Finset.card_pair hj₂_ne.symm]

/-- Helper factorial-choose inequality: `m.factorial * l.choose m ≤ l ^ m`. -/
private lemma factorial_mul_choose_le_pow (l m : ℕ) :
    m.factorial * l.choose m ≤ l ^ m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow l m

/-- Deletion double-counting inequality: for `3 ≤ n` and any `n`-family `w : Fin n → Perm α` on a
finite linearly ordered set `α`, summing the inversion counts of the `n` deleted `(n - 1)`-families
yields at most `2 * (Fintype.card α).choose (n - 1)`. -/
theorem sum_delete_familyInvCount_le {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (hn : 3 ≤ n) (w : Fin n → Perm α) :
    ∑ j : Fin n, familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) ≤
      2 * (Fintype.card α).choose (n - 1) := by
  classical
  let P : Fin n → Finset α → Prop := fun j s ↦
    IsFamilyInversion (fun k : {k : Fin n // k ≠ j} ↦ w k.1) s
  let C : Finset (Finset α) := (Finset.univ : Finset α).powersetCard (n - 1)
  have hterm : ∀ j : Fin n,
      familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) = (C.filter (P j)).card := by
    intro j
    rw [familyInvCount_def]
    congr 1
    ext s
    simp only [mem_familyInvFinset, Finset.mem_filter, C, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    have hcard_sub : Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact ⟨fun h ↦ ⟨h.card_eq.trans hcard_sub, h⟩, fun h ↦ h.2⟩
  simp_rw [hterm, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hfiber : ∀ s ∈ C, (∑ j : Fin n, if P j s then 1 else 0) ≤ 2 := by
    intro s hsC
    have hs_card : s.card = n - 1 := (Finset.mem_powersetCard.mp hsC).2
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    dsimp only [P]
    rcases card_filter_isFamilyInversion_delete_eq_zero_or_two (by omega : 2 ≤ n) w hs_card with
      h0 | h2 <;> omega
  calc ∑ s ∈ C, ∑ j : Fin n, (if P j s then 1 else 0)
      ≤ ∑ _s ∈ C, 2 := Finset.sum_le_sum hfiber
    _ = 2 * (Fintype.card α).choose (n - 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_powersetCard, Finset.card_univ]

/-- Deletion pigeonhole lemma (Lemma 6.4): for `3 ≤ n` and any `w : Fin n → Perm α` on a
finite linearly ordered set `α`, there exists an index `j : Fin n` whose deleted `(n - 1)`-family
has at most `2 * (Fintype.card α).choose (n - 1) / n` (and in `ℝ`, at most
`2 * (Fintype.card α : ℝ) ^ (n - 1) / n.factorial`) inversions. -/
theorem exists_delete_familyInvCount_le {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (hn : 3 ≤ n) (w : Fin n → Perm α) :
    ∃ j : Fin n,
      n * familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) ≤
        2 * (Fintype.card α).choose (n - 1) ∧
      (familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) : ℝ) ≤
        2 * (Fintype.card α : ℝ) ^ (n - 1) / n.factorial := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image Finset.univ
    (fun m : Fin n ↦ familyInvCount (fun k : {k : Fin n // k ≠ m} ↦ w k.1)) hne
  have hmul : n * familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) ≤
      2 * (Fintype.card α).choose (n - 1) := by
    calc n * familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1)
        = ∑ _m : Fin n, familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ m : Fin n, familyInvCount (fun k : {k : Fin n // k ≠ m} ↦ w k.1) :=
          Finset.sum_le_sum fun m hm ↦ hj_min m hm
      _ ≤ 2 * (Fintype.card α).choose (n - 1) := sum_delete_familyInvCount_le hn w
  refine ⟨j, hmul, ?_⟩
  have hfac_eq : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hnat : n.factorial * familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) ≤
      2 * (Fintype.card α) ^ (n - 1) := by
    calc n.factorial * familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1)
        = (n - 1).factorial * (n * familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1)) := by
          rw [hfac_eq]; ring
      _ ≤ (n - 1).factorial * (2 * (Fintype.card α).choose (n - 1)) := Nat.mul_le_mul_left _ hmul
      _ = 2 * ((n - 1).factorial * (Fintype.card α).choose (n - 1)) := by ring
      _ ≤ 2 * (Fintype.card α) ^ (n - 1) :=
          Nat.mul_le_mul_left 2 (factorial_mul_choose_le_pow (Fintype.card α) (n - 1))
  have hreal : (n.factorial : ℝ) * (familyInvCount (fun k : {k : Fin n // k ≠ j} ↦ w k.1) : ℝ) ≤
      2 * (Fintype.card α : ℝ) ^ (n - 1) := by exact_mod_cast hnat
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr (by linarith)

end DeletionPigeonhole

/-! ### Main inductive upper bound and asymptotic consequences -/

section InductiveBound

/-- Global-minimum pruning: if two distinct permutations `w j` and `w k` (`j ≠ k`) share the same
global minimum preimage `x` on `Finset.univ`, then no family inversion contains `x`, so
`familyInvCount w` equals the inversion count of the restriction to `Finset.univ.erase x`. -/
theorem familyInvCount_eq_restrictPerm_erase_of_minPreimage_univ_eq {α : Type*} [Fintype α]
    [LinearOrder α] {n : ℕ} (w : Fin n → Perm α) (hu : (Finset.univ : Finset α).Nonempty)
    {j k : Fin n} (hjk : j ≠ k)
    (heq : minPreimage (w j) Finset.univ hu = minPreimage (w k) Finset.univ hu) :
    familyInvCount w =
      familyInvCount (fun m ↦ restrictPerm (w m) (Finset.univ.erase
        (minPreimage (w j) Finset.univ hu))) := by
  set x := minPreimage (w j) Finset.univ hu
  rw [familyInvCount_restrictPerm_eq, familyInvCount_def]
  congr 1
  ext s
  rw [Finset.mem_filter]
  refine ⟨fun hs ↦ ⟨hs, fun y hy ↦ ?_⟩, fun h ↦ h.1⟩
  have hs' := mem_familyInvFinset.mp hs
  rw [Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ y⟩
  rintro rfl
  have hs_ne : s.Nonempty := ⟨x, hy⟩
  have hmj : minPreimage (w j) s hs_ne = x :=
    minPreimage_subset_of_mem (w j) hs_ne hu (Finset.subset_univ s) hy
  have hmk : minPreimage (w k) s hs_ne = x := by
    have hmemk : minPreimage (w k) Finset.univ hu ∈ s := heq ▸ hy
    exact (minPreimage_subset_of_mem (w k) hs_ne hu (Finset.subset_univ s) hmemk).trans heq.symm
  exact hjk (hs'.injective_minPreimage hs_ne (hmj.trans hmk.symm))

/-- Erasure reduction at a distinct global minimum preimage: when `k ↦ x_k = m_{w_k}(univ)` is
injective on `Fin n` (`3 ≤ n`), the inversions `s` containing `x_{j₀}` and disjoint from
`{x_k : k ≠ j₀}` inject via `s ↦ s.erase x_{j₀}` into the inversions of the deleted restricted
family on `univ \ {x_0, ..., x_{n - 1}}`. -/
theorem card_filter_familyInvFinset_mem_disjoint_le {α : Type*} [Fintype α] [LinearOrder α]
    {n : ℕ} (hn : 3 ≤ n) (w : Fin n → Perm α) (hu : (Finset.univ : Finset α).Nonempty)
    (j₀ : Fin n) :
    let x : Fin n → α := fun k ↦ minPreimage (w k) Finset.univ hu
    let X : Finset α := Finset.univ.image x
    let X' : Finset α := X.erase (x j₀)
    ((familyInvFinset w).filter (fun s : Finset α ↦ x j₀ ∈ s ∧ Disjoint s X')).card ≤
      familyInvCount (fun k : {k : Fin n // k ≠ j₀} ↦ restrictPerm (w k.1) (Finset.univ \ X)) := by
  intro x X X'
  rw [familyInvCount_restrictPerm_eq]
  refine Finset.card_le_card_of_injOn (fun s : Finset α ↦ s.erase (x j₀)) ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, mem_familyInvFinset] at hs ⊢
    rcases hs with ⟨hs_inv, hxj, hdisj⟩
    have hs_card : s.card = n := by simpa using hs_inv.card_eq
    have ht_card : (s.erase (x j₀)).card = n - 1 := by
      rw [Finset.card_erase_of_mem hxj, hs_card]
    have hs_ne : s.Nonempty := ⟨x j₀, hxj⟩
    have ht_ne : (s.erase (x j₀)).Nonempty := Finset.card_pos.mp (by omega)
    have hmj₀ : minPreimage (w j₀) s hs_ne = x j₀ :=
      minPreimage_subset_of_mem (w j₀) hs_ne hu (Finset.subset_univ s) hxj
    have hm_other : ∀ k : {k : Fin n // k ≠ j₀},
        minPreimage (w k.1) (s.erase (x j₀)) ht_ne = minPreimage (w k.1) s hs_ne := by
      intro ⟨k, hk⟩
      apply minPreimage_subset_of_mem (w k) ht_ne hs_ne (Finset.erase_subset _ _)
      rw [Finset.mem_erase]
      exact ⟨fun h_eq ↦ hk (hs_inv.injective_minPreimage hs_ne (h_eq.trans hmj₀.symm)),
        minPreimage_mem (w k) s hs_ne⟩
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [isFamilyInversion_iff_injective_of_nonempty ht_ne]
      have hcard_sub : Fintype.card {k : Fin n // k ≠ j₀} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      refine ⟨ht_card.trans hcard_sub.symm, fun a b hab ↦ ?_⟩
      dsimp only at hab
      rw [hm_other a, hm_other b] at hab
      exact Subtype.ext (hs_inv.injective_minPreimage hs_ne hab)
    · rw [Finset.mem_erase] at hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
        fun hzX ↦ Finset.disjoint_left.mp hdisj hz.2 (Finset.mem_erase.mpr ⟨hz.1, hzX⟩)⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
    rw [← Finset.insert_erase hs₁.2.1, ← Finset.insert_erase hs₂.2.1, heq]

/-- Helper bound on `n`-subsets containing `x₀` and intersecting `X'` (`x₀ ∉ X'`). -/
private lemma card_filter_mem_not_disjoint_le {r n : ℕ} (hr : 3 ≤ r) (hn : 3 ≤ n)
    (F : Finset (Finset (Fin r))) (hcard : ∀ s ∈ F, s.card = n)
    (x₀ : Fin r) (X' : Finset (Fin r)) (hx₀ : x₀ ∉ X') :
    (F.filter (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ ¬ Disjoint s X')).card ≤
      X'.card * (r - 2).choose (n - 2) := by
  have hsub : F.filter (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ ¬ Disjoint s X') ⊆
      X'.biUnion (fun y ↦ ((Finset.univ : Finset (Fin r)).powersetCard n).filter
        (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ y ∈ s)) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.not_disjoint_iff] at hs
    rcases hs with ⟨hsF, hx₀s, y, hys, hyX'⟩
    exact Finset.mem_biUnion.mpr ⟨y, hyX', Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard s hsF⟩, hx₀s, hys⟩⟩
  have hpair_card : ∀ y ∈ X',
      (((Finset.univ : Finset (Fin r)).powersetCard n).filter
        (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ y ∈ s)).card ≤ (r - 2).choose (n - 2) := by
    intro y hyX'
    have hyx : y ≠ x₀ := fun h ↦ hx₀ (h ▸ hyX')
    let U : Finset (Fin r) := (Finset.univ.erase x₀).erase y
    have hU_card : U.card = r - 2 := by
      have hy_mem : y ∈ (Finset.univ : Finset (Fin r)).erase x₀ :=
        Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ, Fintype.card_fin]
      omega
    calc (((Finset.univ : Finset (Fin r)).powersetCard n).filter
            (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ y ∈ s)).card
        ≤ (U.powersetCard (n - 2)).card := by
          refine Finset.card_le_card_of_injOn (fun s ↦ (s.erase x₀).erase y) ?_ ?_
          · intro s hs
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
            have hy_er : y ∈ s.erase x₀ := Finset.mem_erase.mpr ⟨hyx, hs.2.2⟩
            refine ⟨fun z hz ↦ ?_, ?_⟩
            · simp only [Finset.mem_erase] at hz
              exact Finset.mem_erase.mpr ⟨hz.1, Finset.mem_erase.mpr ⟨hz.2.1, Finset.mem_univ z⟩⟩
            · rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hs.2.1, hs.1.2]
              omega
          · intro s₁ hs₁ s₂ hs₂ heq
            dsimp only at heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
            have hy₁ : y ∈ s₁.erase x₀ := Finset.mem_erase.mpr ⟨hyx, hs₁.2.2⟩
            have hy₂ : y ∈ s₂.erase x₀ := Finset.mem_erase.mpr ⟨hyx, hs₂.2.2⟩
            have heq' : s₁.erase x₀ = s₂.erase x₀ := by
              rw [← Finset.insert_erase hy₁, ← Finset.insert_erase hy₂, heq]
            rw [← Finset.insert_erase hs₁.2.1, ← Finset.insert_erase hs₂.2.1, heq']
      _ = (r - 2).choose (n - 2) := by rw [Finset.card_powersetCard, hU_card]
  calc (F.filter (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ ¬ Disjoint s X')).card
      ≤ (X'.biUnion (fun y ↦ ((Finset.univ : Finset (Fin r)).powersetCard n).filter
          (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ y ∈ s))).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ X', (((Finset.univ : Finset (Fin r)).powersetCard n).filter
          (fun s : Finset (Fin r) ↦ x₀ ∈ s ∧ y ∈ s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ X', (r - 2).choose (n - 2) := Finset.sum_le_sum hpair_card
    _ = X'.card * (r - 2).choose (n - 2) := by rw [Finset.sum_const, smul_eq_mul]

/-- Algebraic telescoping helper: `(k : ℝ) * m ^ (k - 1) ≤ (m + 1) ^ k - m ^ k`. -/
private lemma mul_pow_le_succ_pow_sub_pow (m k : ℕ) :
    (k : ℝ) * (m : ℝ) ^ (k - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ k - (m : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · push_cast; ring_nf; linarith
    · simp only [Nat.add_sub_cancel] at ih ⊢
      have hid : ((m + 1 : ℕ) : ℝ) ^ (k + 2) - (m : ℝ) ^ (k + 2) =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) +
            (m : ℝ) ^ (k + 1) := by push_cast; ring
      rw [hid]
      have h1 : (m : ℝ) * (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ k) ≤
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) := by
        calc (m : ℝ) * (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ k)
            ≤ ((m + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (by positivity)
          _ ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
      have h2 : (((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (k + 1)) =
          (m : ℝ) * (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ k) + (m : ℝ) ^ (k + 1) := by push_cast; ring
      linarith

/-- Explicit non-asymptotic upper bound on `Fin r` (Theorem 6.2): for `2 ≤ n` and
any `w : Fin n → Perm (Fin r)`,
`(familyInvCount w : ℝ) ≤ 2 * r ^ n / (n * n !) + (n - 1) * r ^ (n - 1)`. -/
theorem familyInvCount_fin_le_explicit {n r : ℕ} (hn : 2 ≤ n) (w : Fin n → Perm (Fin r)) :
    (familyInvCount w : ℝ) ≤
      2 * (r : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) + ((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hmul : 2 * familyInvCount w ≤ r * r := by
      have h2 := familyInvCount_fin_two_le w
      have hdiv := Nat.mul_div_le (r * (r - 1)) 2
      have hle : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
      omega
    have hreal : 2 * (familyInvCount w : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : ((2 * familyInvCount w : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := Nat.cast_le.mpr hmul
      push_cast at this; linarith
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac]; norm_num; linarith
  · induction r with
    | zero =>
      rw [familyInvCount_eq_zero_of_lt w (by simp; omega), Nat.cast_zero]
      positivity
    | succ m ih =>
      by_cases hlt : m + 1 < n
      · rw [familyInvCount_eq_zero_of_lt w (by simpa using hlt), Nat.cast_zero]
        positivity
      · push Not at hlt
        have hr3 : 3 ≤ m + 1 := le_trans hn3 hlt
        have hu : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
        let x : Fin n → Fin (m + 1) := fun k ↦ minPreimage (w k) Finset.univ hu
        by_cases hinj : Function.Injective x
        · let X : Finset (Fin (m + 1)) := Finset.univ.image x
          have hX_card : X.card = n := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          let B : Finset (Fin (m + 1)) := Finset.univ \ X
          have hB_card : B.card = m + 1 - n := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hX_card]
          obtain ⟨j₀, -, hj₀_raw⟩ := exists_delete_familyInvCount_le hn3
            (fun k : Fin n ↦ restrictPerm (w k) B)
          have hj₀_bound : (familyInvCount (fun k : {k : Fin n // k ≠ j₀} ↦
              restrictPerm (w k.1) B) : ℝ) ≤
              2 * ((m + 1 - n : ℕ) : ℝ) ^ (n - 1) / (n.factorial : ℝ) :=
            hj₀_raw.trans_eq (by rw [Fintype.card_fin, hB_card])
          let A : Finset (Fin (m + 1)) := Finset.univ.erase (x j₀)
          have hA_card : A.card = m := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            rfl
          let X' : Finset (Fin (m + 1)) := X.erase (x j₀)
          have hX'_card : X'.card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ j₀)), hX_card]
          set F := familyInvFinset w
          set F₁ := F.filter (· ⊆ A)
          set F₂ := F.filter (fun s : Finset (Fin (m + 1)) ↦ x j₀ ∈ s ∧ Disjoint s X')
          set F₃ := F.filter (fun s : Finset (Fin (m + 1)) ↦ x j₀ ∈ s ∧ ¬ Disjoint s X')
          have hcov : F ⊆ F₁ ∪ (F₂ ∪ F₃) := by
            intro s hs
            by_cases hmem : x j₀ ∈ s
            · by_cases hd : Disjoint s X'
              · exact Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hmem, hd⟩))
              · exact Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hmem, hd⟩))
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, fun z hz ↦ ?_⟩)
              exact Finset.mem_erase.mpr ⟨fun hzx ↦ hmem (hzx ▸ hz), Finset.mem_univ z⟩
          have hF_le : (familyInvCount w : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) + (F₃.card : ℝ) := by
            have hnat : F.card ≤ F₁.card + F₂.card + F₃.card := by
              calc F.card ≤ (F₁ ∪ (F₂ ∪ F₃)).card := Finset.card_le_card hcov
                _ ≤ F₁.card + (F₂ ∪ F₃).card := Finset.card_union_le _ _
                _ ≤ F₁.card + (F₂.card + F₃.card) :=
                    Nat.add_le_add_left (Finset.card_union_le _ _) _
                _ = F₁.card + F₂.card + F₃.card := by omega
            rw [familyInvCount_def]
            exact_mod_cast hnat
          have hF₁ : (F₁.card : ℝ) ≤
              2 * (m : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
                ((n - 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 1) := by
            let eA : Fin A.card ≃o Fin m := Fin.castOrderIso hA_card
            rw [(familyInvCount_restrictPerm_eq w A).symm,
              ← familyInvCount_permCongr_orderIso eA (fun k ↦ restrictPerm (w k) A)]
            exact ih _
          have hF₂ : (F₂.card : ℝ) ≤
              2 * ((m + 1 - n : ℕ) : ℝ) ^ (n - 1) / (n.factorial : ℝ) :=
            (Nat.cast_le.mpr (card_filter_familyInvFinset_mem_disjoint_le hn3 w hu j₀)).trans
              hj₀_bound
          have hF₃ : (F₃.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 2) := by
            have hle3 := card_filter_mem_not_disjoint_le hr3 hn3 F
              (fun s hs ↦ by simpa using (mem_familyInvFinset.mp hs).card_eq)
              (x j₀) X' (Finset.notMem_erase (x j₀) X)
            rw [hX'_card] at hle3
            have hch : (m + 1 - 2).choose (n - 2) ≤ m ^ (n - 2) :=
              (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (n - 2))).trans
                ((factorial_mul_choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
            exact_mod_cast hle3.trans (Nat.mul_le_mul_left (n - 1) hch)
          have hlead : 2 * (m : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
              2 * ((m + 1 - n : ℕ) : ℝ) ^ (n - 1) / (n.factorial : ℝ) ≤
              2 * ((m + 1 : ℕ) : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) := by
            have hsub_le : ((m + 1 - n : ℕ) : ℝ) ^ (n - 1) ≤ (m : ℝ) ^ (n - 1) := by
              have hle_m : m + 1 - n ≤ m := by omega
              exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle_m) _
            have hgeom : (n : ℝ) * ((m + 1 - n : ℕ) : ℝ) ^ (n - 1) ≤
                ((m + 1 : ℕ) : ℝ) ^ n - (m : ℝ) ^ n :=
              (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans
                (mul_pow_le_succ_pow_sub_pow m n)
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
            have hrew : 2 * ((m + 1 - n : ℕ) : ℝ) ^ (n - 1) / (n.factorial : ℝ) =
                2 * ((n : ℝ) * ((m + 1 - n : ℕ) : ℝ) ^ (n - 1)) /
                  ((n : ℝ) * (n.factorial : ℝ)) := by
              field_simp [hn_pos.ne', hf_pos.ne']
            rw [hrew, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) (mul_pos hn_pos hf_pos).le
          have herr : ((n - 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 1) +
              ((n - 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 2) ≤
              ((n - 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by
            have hpow : (m : ℝ) ^ (n - 1) + (m : ℝ) ^ (n - 2) ≤ ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by
              have hn_split : n - 1 = (n - 2) + 1 := by omega
              calc (m : ℝ) ^ (n - 1) + (m : ℝ) ^ (n - 2)
                  = (m : ℝ) ^ ((n - 2) + 1) + (m : ℝ) ^ (n - 2) := by rw [← hn_split]
                _ = ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 2) := by push_cast; ring
                _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (n - 2) :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ m) _)
                      (by positivity)
                _ = ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by rw [← pow_succ', hn_split]
            exact (by ring : ((n - 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 1) +
              ((n - 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 2) =
              ((n - 1 : ℕ) : ℝ) * ((m : ℝ) ^ (n - 1) + (m : ℝ) ^ (n - 2))).trans_le
              (mul_le_mul_of_nonneg_left hpow (by positivity))
          linarith
        · simp only [Function.Injective, not_forall] at hinj
          obtain ⟨j, k, hxjk, hjk_ne⟩ := hinj
          let A : Finset (Fin (m + 1)) := Finset.univ.erase (x j)
          have hA_card : A.card = m := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            rfl
          let eA : Fin A.card ≃o Fin m := Fin.castOrderIso hA_card
          have hih := ih (fun m' ↦ eA.toEquiv.permCongr (restrictPerm (w m') A))
          rw [familyInvCount_permCongr_orderIso,
            ← familyInvCount_eq_restrictPerm_erase_of_minPreimage_univ_eq w hu hjk_ne hxjk] at hih
          have hmr : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          have hmono1 : 2 * (m : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) ≤
              2 * ((m + 1 : ℕ) : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) := by gcongr
          have hmono2 : ((n - 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 1) ≤
              ((n - 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by gcongr
          linarith

/-- Main explicit non-asymptotic upper bound on family inversions over any finite linearly ordered
ground type `α` (Theorem 6.2): for `2 ≤ n` and `w : Fin n → Equiv.Perm α`,
`(familyInvCount w : ℝ) ≤ 2 * |α| ^ n / (n * n !) + (n - 1) * |α| ^ (n - 1)`. -/
theorem familyInvCount_le_explicit {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (hn : 2 ≤ n) (w : Fin n → Perm α) :
    (familyInvCount w : ℝ) ≤
      2 * (Fintype.card α : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
        ((n - 1 : ℕ) : ℝ) * (Fintype.card α : ℝ) ^ (n - 1) := by
  let eu : ↥(Finset.univ : Finset α) ≃o α :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let φ : α ≃o Fin (Fintype.card α) :=
    eu.symm.trans ((Finset.univ : Finset α).orderIsoOfFin Finset.card_univ).symm
  rw [← familyInvCount_permCongr_orderIso φ w]
  exact familyInvCount_fin_le_explicit hn _

/-- Explicit upper bound on the extremal count `maxFamilyInvCount n r` for `2 ≤ n` and all
`r : ℕ`. -/
theorem maxFamilyInvCount_le_explicit {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    (maxFamilyInvCount n r : ℝ) ≤
      2 * (r : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) + ((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ (n - 1) := by
  obtain ⟨w, hw⟩ := exists_eq_maxFamilyInvCount n r
  rw [← hw]
  exact familyInvCount_fin_le_explicit hn w

/-- Uniform constant upper bound: for every `2 ≤ n`, there exists `C ≥ 0` such that every `n`-family
on `Fin r` has at most `2 * r ^ n / (n * n !) + C * r ^ (n - 1)` inversions. -/
theorem exists_familyInvCount_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C ≥ (0 : ℝ), ∀ (r : ℕ) (w : Fin n → Perm (Fin r)),
      (familyInvCount w : ℝ) ≤
        2 * (r : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) + C * (r : ℝ) ^ (n - 1) :=
  ⟨((n - 1 : ℕ) : ℝ), Nat.cast_nonneg _, fun _ w ↦ familyInvCount_fin_le_explicit hn w⟩

/-- One-sided asymptotic `IsBigO` bound on `maxFamilyInvCount n r` (`2 ≤ n`): the positive excess
of `maxFamilyInvCount n r` above `2 * r ^ n / (n * n !)` is `O(r ^ (n - 1))` as `r → ∞`. -/
theorem maxFamilyInvCount_sub_posPart_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun r : ℕ ↦ max ((maxFamilyInvCount n r : ℝ) -
      2 * (r : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ))) 0) =O[Filter.atTop]
      (fun r : ℕ ↦ (r : ℝ) ^ (n - 1)) := by
  refine Asymptotics.IsBigO.of_bound ((n - 1 : ℕ) : ℝ) (Filter.Eventually.of_forall fun r ↦ ?_)
  have hle := maxFamilyInvCount_le_explicit hn r
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (by positivity)]
  exact max_le (by linarith) (by positivity)

/-- Existential error-term `IsBigO` formulation of Theorem 6.2:
$I_n(r) \le \frac{2 r^n}{n \cdot n!} + O(r^{n - 1})$ as `r → ∞` (`2 ≤ n`). -/
theorem exists_isBigO_maxFamilyInvCount_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ g : ℕ → ℝ, g =O[Filter.atTop] (fun r : ℕ ↦ (r : ℝ) ^ (n - 1)) ∧
      ∀ r : ℕ, (maxFamilyInvCount n r : ℝ) ≤
        2 * (r : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) + g r := by
  refine ⟨fun r ↦ ((n - 1 : ℕ) : ℝ) * (r : ℝ) ^ (n - 1), ?_, maxFamilyInvCount_le_explicit hn⟩
  refine Asymptotics.IsBigO.of_bound ((n - 1 : ℕ) : ℝ) (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Two-sided `IsBigO` asymptotic for pairs ($n = 2$, Remark 6.3(i)):
`(maxFamilyInvCount 2 r : ℝ) - r ^ 2 / 2 = O(r)` as `r → ∞`. -/
theorem maxFamilyInvCount_two_sub_isBigO :
    (fun r : ℕ ↦ (maxFamilyInvCount 2 r : ℝ) -
      2 * (r : ℝ) ^ 2 / ((2 : ℝ) * ((2 : ℕ).factorial : ℝ))) =O[Filter.atTop]
      (fun r : ℕ ↦ (r : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [maxFamilyInvCount_two, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self r
  have hdiv : r * (r - 1) / 2 = k := by rw [hk]; omega
  rw [hdiv]
  rcases r with _ | m
  · have hk0 : k = 0 := by omega
    subst hk0
    norm_num
  · have hk_real : 2 * (k : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      have hk_nat : 2 * k = (m + 1) * m := by
        simpa [Nat.add_sub_cancel, two_mul] using hk.symm
      exact_mod_cast hk_nat
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hdiff : (k : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * 2) =
        -(((m + 1 : ℕ) : ℝ) / 2) := by
      push_cast at hk_real ⊢
      linarith
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]

/-- Helper bound: `r ^ k - r.descFactorial k ≤ k ^ 2 * r ^ (k - 1)` for `k ≤ r`. -/
private lemma pow_sub_descFactorial_le {r k : ℕ} (hkr : k ≤ r) :
    (r : ℝ) ^ k - (r.descFactorial k : ℝ) ≤ (k * k : ℝ) * (r : ℝ) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm_le : m + 1 ≤ r := by omega
      have ih' := ih hm_le
      have hdesc_cast : (r.descFactorial (m + 2) : ℝ) =
          ((r : ℝ) - ((m + 1 : ℕ) : ℝ)) * (r.descFactorial (m + 1) : ℝ) := by
        rw [Nat.descFactorial_succ r (m + 1), Nat.cast_mul, Nat.cast_sub hm_le]
      have hd_le : (r.descFactorial (m + 1) : ℝ) ≤ (r : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.descFactorial_le_pow r (m + 1)
      rw [hdesc_cast]
      have hid : (r : ℝ) ^ (m + 2) -
          ((r : ℝ) - ((m + 1 : ℕ) : ℝ)) * (r.descFactorial (m + 1) : ℝ) =
          (r : ℝ) * ((r : ℝ) ^ (m + 1) - (r.descFactorial (m + 1) : ℝ)) +
            ((m + 1 : ℕ) : ℝ) * (r.descFactorial (m + 1) : ℝ) := by ring
      rw [hid]
      have h1 : (r : ℝ) * ((r : ℝ) ^ (m + 1) - (r.descFactorial (m + 1) : ℝ)) ≤
          ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (m + 1) := by
        simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left ih' (Nat.cast_nonneg r)
      have h2 : ((m + 1 : ℕ) : ℝ) * (r.descFactorial (m + 1) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)
      have hcoef : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤
          ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by push_cast; nlinarith
      change (r : ℝ) * ((r : ℝ) ^ (m + 1) - (r.descFactorial (m + 1) : ℝ)) +
          ((m + 1 : ℕ) : ℝ) * (r.descFactorial (m + 1) : ℝ) ≤
          ((m + 2 : ℕ) * (m + 2 : ℕ) : ℝ) * (r : ℝ) ^ (m + 1)
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) ^ (m + 1) by positivity]

/-- Binomial asymptotic expansion `(r.choose n : ℝ) - r ^ n / n ! = O(r ^ (n - 1))`
(Remark 6.3(ii)). -/
theorem choose_sub_pow_div_factorial_isBigO (n : ℕ) :
    (fun r : ℕ ↦ (r.choose n : ℝ) - (r : ℝ) ^ n / (n.factorial : ℝ)) =O[Filter.atTop]
      (fun r : ℕ ↦ (r : ℝ) ^ (n - 1)) := by
  refine Asymptotics.IsBigO.of_bound ((n * n : ℝ) / (n.factorial : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop n] with r hr
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hchoose_eq : (r.choose n : ℝ) = (r.descFactorial n : ℝ) / (n.factorial : ℝ) := by
    rw [eq_div_iff hf_pos.ne']
    have hcast : (r.descFactorial n : ℝ) = (n.factorial : ℝ) * (r.choose n : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r n
    linarith
  have hd_le : (r.descFactorial n : ℝ) ≤ (r : ℝ) ^ n := by
    exact_mod_cast Nat.descFactorial_le_pow r n
  have hsub_nonneg : 0 ≤ (r : ℝ) ^ n / (n.factorial : ℝ) - (r.choose n : ℝ) := by
    rw [hchoose_eq, ← sub_div]
    exact div_nonneg (by linarith) hf_pos.le
  rw [Real.norm_eq_abs, ← abs_neg, neg_sub, abs_of_nonneg hsub_nonneg,
    Real.norm_of_nonneg (by positivity), hchoose_eq, ← sub_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (pow_sub_descFactorial_le hr) hf_pos.le

/-- Asymptotic strict improvement over the binomial bound for `3 ≤ n` (Remark 6.3(ii)): for all
sufficiently large `r`, `maxFamilyInvCount n r < r.choose n`. -/
theorem eventually_maxFamilyInvCount_lt_choose {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ r : ℕ in Filter.atTop, maxFamilyInvCount n r < r.choose n := by
  let R : ℕ := n * n.factorial * n + n * n * n + n
  filter_upwards [Filter.eventually_gt_atTop R] with r hr
  have hrn : n ≤ r := by omega
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hchoose_ge : (r : ℝ) ^ n / (n.factorial : ℝ) -
      (n * n : ℝ) / (n.factorial : ℝ) * (r : ℝ) ^ (n - 1) ≤ (r.choose n : ℝ) := by
    have hchoose_eq : (r.choose n : ℝ) = (r.descFactorial n : ℝ) / (n.factorial : ℝ) := by
      rw [eq_div_iff hf_pos.ne']
      have hcast : (r.descFactorial n : ℝ) = (n.factorial : ℝ) * (r.choose n : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r n
      linarith
    rw [hchoose_eq, div_mul_eq_mul_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_sub_descFactorial_le hrn]) hf_pos.le
  have hmax_le := maxFamilyInvCount_le_explicit (by omega : 2 ≤ n) r
  suffices hstrict : (maxFamilyInvCount n r : ℝ) < (r.choose n : ℝ) from
    Nat.cast_lt.mp hstrict
  have hr_split : (r : ℝ) ^ n = (r : ℝ) * (r : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ (n - 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcoef_gap : 1 / ((n : ℝ) * (n.factorial : ℝ)) ≤
      1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ)) := by
    have : 1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ)) -
        1 / ((n : ℝ) * (n.factorial : ℝ)) =
        ((n : ℝ) - 3) / ((n : ℝ) * (n.factorial : ℝ)) := by
      field_simp [hn_pos.ne', hf_pos.ne']
      ring
    linarith [div_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 3) (mul_pos hn_pos hf_pos).le]
  have hr_big : (((n - 1 : ℕ) : ℝ) + (n * n : ℝ) / (n.factorial : ℝ)) *
      ((n : ℝ) * (n.factorial : ℝ)) < (r : ℝ) := by
    have hr_cast : (R : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hr
    have hR_val : (R : ℝ) = (n : ℝ) * (n.factorial : ℝ) * (n : ℝ) +
        (n : ℝ) * (n : ℝ) * (n : ℝ) + (n : ℝ) := by simp [R]
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hcalc : (((n - 1 : ℕ) : ℝ) + (n * n : ℝ) / (n.factorial : ℝ)) *
        ((n : ℝ) * (n.factorial : ℝ)) =
        ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * (n.factorial : ℝ)) +
          (n : ℝ) * (n : ℝ) * (n : ℝ) := by
      field_simp [hf_pos.ne']
    have hmul_le : ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * (n.factorial : ℝ)) ≤
        (n : ℝ) * ((n : ℝ) * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hn1_le (by positivity)
    linarith [show (n : ℝ) * ((n : ℝ) * (n.factorial : ℝ)) =
      (n : ℝ) * (n.factorial : ℝ) * (n : ℝ) by ring]
  have hstep1 : (((n - 1 : ℕ) : ℝ) + (n * n : ℝ) / (n.factorial : ℝ)) <
      (r : ℝ) * (1 / ((n : ℝ) * (n.factorial : ℝ))) := by
    rw [mul_one_div, lt_div_iff₀ (mul_pos hn_pos hf_pos)]
    exact hr_big
  have hstep2 : (((n - 1 : ℕ) : ℝ) + (n * n : ℝ) / (n.factorial : ℝ)) * (r : ℝ) ^ (n - 1) <
      (r : ℝ) * (1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ))) *
        (r : ℝ) ^ (n - 1) := by
    have hle_mid : (r : ℝ) * (1 / ((n : ℝ) * (n.factorial : ℝ))) ≤
        (r : ℝ) * (1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left hcoef_gap (Nat.cast_nonneg r)
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hstep1 hle_mid) hr_pos
  have hident : (r : ℝ) * (1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ))) *
      (r : ℝ) ^ (n - 1) =
      (r : ℝ) ^ n / (n.factorial : ℝ) - 2 * (r : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) := by
    rw [hr_split]; ring
  linarith

end InductiveBound

/-! ### Concrete witnesses for $n = 2$ and $n = 3$ on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Concrete $n = 2$ witnesses on `Fin 3` and `Fin 4`: `![1, swap 0 1]` on `Fin 3` has `1`
inversion, while `![1, Fin.revPerm]` attains `3` on `Fin 3` and `6` on `Fin 4`. -/
theorem familyInvCount_witness_fin2_fin3_fin4 :
    familyInvCount (![1, Equiv.swap (0 : Fin 3) 1] : Fin 2 → Perm (Fin 3)) = 1 ∧
    familyInvCount (![1, Fin.revPerm] : Fin 2 → Perm (Fin 3)) = 3 ∧
    familyInvCount (![1, Fin.revPerm] : Fin 2 → Perm (Fin 4)) = 6 := by
  refine ⟨?_, by rw [familyInvCount_pair_one_revPerm], by rw [familyInvCount_pair_one_revPerm]⟩
  rw [familyInvCount_pair_one, PaperLib.Equiv.Perm.invCount_eq_card_filter]
  decide

/-- Concrete $n = 3$ witnesses on `Fin 3`: the constant identity family has `0` inversions, while
`![1, swap 0 2, swap 0 1 * swap 0 2]` achieves `1 = maxFamilyInvCount 3 3`. -/
theorem familyInvCount_witness_fin3_r3 :
    familyInvCount (![1, 1, 1] : Fin 3 → Perm (Fin 3)) = 0 ∧
    familyInvCount (![1, Equiv.swap (0 : Fin 3) 2,
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2] : Fin 3 → Perm (Fin 3)) = 1 ∧
    maxFamilyInvCount 3 3 = 1 := by
  have h0 : familyInvCount (![1, 1, 1] : Fin 3 → Perm (Fin 3)) = 0 := by
    rw [familyInvCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have hs' := mem_familyInvFinset.mp hs
    have h01 : (0 : Fin 3) = 1 := hs'.injective_minPreimage hs'.nonempty rfl
    omega
  let w : Fin 3 → Perm (Fin 3) :=
    ![1, Equiv.swap (0 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2]
  have hle : familyInvCount w ≤ 1 := by simpa using familyInvCount_le_choose w
  have huniv : IsFamilyInversion w Finset.univ := by
    rw [isFamilyInversion_iff_forall_mem_exists_le]
    refine ⟨by simp, fun x _ ↦ ?_⟩
    fin_cases x
    · exact ⟨0, fun y _ ↦ by fin_cases y <;> decide⟩
    · exact ⟨2, fun y _ ↦ by fin_cases y <;> decide⟩
    · exact ⟨1, fun y _ ↦ by fin_cases y <;> decide⟩
  have hge : 1 ≤ familyInvCount w := by
    rw [familyInvCount_def]
    exact Finset.card_pos.mpr ⟨Finset.univ, mem_familyInvFinset.mpr huniv⟩
  have h1 : familyInvCount w = 1 := le_antisymm hle hge
  refine ⟨h0, h1, le_antisymm (maxFamilyInvCount_le_iff.mpr fun u ↦ ?_) ?_⟩
  · simpa using familyInvCount_le_choose u
  · exact h1 ▸ familyInvCount_le_maxFamilyInvCount w

/-- Concrete $n = 3$ witness `w = ![1, swap 0 2, swap 0 3 * swap 0 2]` on `Fin 4`: every
$3$-element subset of `Fin 4` is an inversion (`familyInvCount w = 4 = maxFamilyInvCount 3 4`),
and the deleted $2$-subfamily counts sum to `3 + 4 + 5 = 12 = 2 * Nat.choose 4 2`, witnessing
sharp equality in `sum_delete_familyInvCount_le`. -/
theorem familyInvCount_witness_fin3_r4 :
    let w : Fin 3 → Perm (Fin 4) :=
      ![1, Equiv.swap (0 : Fin 4) 2, Equiv.swap (0 : Fin 4) 3 * Equiv.swap (0 : Fin 4) 2]
    familyInvCount w = 4 ∧
    maxFamilyInvCount 3 4 = 4 ∧
    ∑ j : Fin 3, familyInvCount (fun k : {k : Fin 3 // k ≠ j} ↦ w k.1) = 12 := by
  intro w
  have hw4 : familyInvCount w = 4 := by
    have hle : familyInvCount w ≤ 4 := by simpa using familyInvCount_le_choose w
    let T : Finset (Finset (Fin 4)) := Finset.univ.image (fun z : Fin 4 ↦ Finset.univ.erase z)
    have hT_card : T.card = 4 := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b hab
      by_contra hne
      have ha : a ∈ (Finset.univ : Finset (Fin 4)).erase b :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
      dsimp only at hab
      rw [← hab] at ha
      exact (Finset.mem_erase.mp ha).1 rfl
    have hT_sub : T ⊆ familyInvFinset w := by
      intro s hs
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
      rw [mem_familyInvFinset, isFamilyInversion_iff_forall_mem_exists_le]
      have hcard : ((Finset.univ : Finset (Fin 4)).erase z).card = Fintype.card (Fin 3) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
        rfl
      refine ⟨hcard, ?_⟩
      fin_cases z <;> intro x hx <;> fin_cases x <;> simp at hx
      · exact ⟨0, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨1, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨2, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨0, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨1, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨2, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨0, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨1, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨2, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨0, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨2, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
      · exact ⟨1, fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
    have hT_le : 4 ≤ familyInvCount w := by
      have hc := Finset.card_le_card hT_sub
      rw [hT_card, ← familyInvCount_def] at hc
      exact hc
    exact le_antisymm hle hT_le
  have hmax : maxFamilyInvCount 3 4 = 4 := by
    apply le_antisymm
    · exact maxFamilyInvCount_le_iff.mpr fun u ↦ by simpa using familyInvCount_le_choose u
    · have hle_max := familyInvCount_le_maxFamilyInvCount w
      omega
  refine ⟨hw4, hmax, ?_⟩
  have hdel : ∀ j : Fin 3,
      familyInvCount (fun k : {k : Fin 3 // k ≠ j} ↦ w k.1) =
        familyInvCount (w ∘ j.succAbove) := by
    intro j
    let ej : Fin 2 ≃ {k : Fin 3 // k ≠ j} :=
      Equiv.ofBijective (fun i ↦ ⟨j.succAbove i, j.succAbove_ne i⟩)
        (Fintype.bijective_iff_injective_and_card _ |>.mpr
          ⟨fun _ _ h ↦ j.succAbove_right_injective (Subtype.ext_iff.mp h), by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
              Fintype.card_unique]⟩)
    exact (familyInvCount_comp_equiv ej (fun k : {k : Fin 3 // k ≠ j} ↦ w k.1)).symm
  have hj0 : familyInvCount (fun k : {k : Fin 3 // k ≠ 0} ↦ w k.1) = 5 := by
    have hcomp0 : w ∘ (0 : Fin 3).succAbove = ![w 1, w 2] := by ext i x; fin_cases i <;> rfl
    have hp0 : (![w 1, w 2] : Fin 2 → Perm (Fin 4)) 1 *
        ((![w 1, w 2] : Fin 2 → Perm (Fin 4)) 0)⁻¹ = Equiv.swap 0 3 := by simp [w, mul_assoc]
    rw [hdel 0, hcomp0, familyInvCount_fin_two, hp0, PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  have hj1 : familyInvCount (fun k : {k : Fin 3 // k ≠ 1} ↦ w k.1) = 4 := by
    have hcomp1 : w ∘ (1 : Fin 3).succAbove =
        ![1, Equiv.swap (0 : Fin 4) 3 * Equiv.swap (0 : Fin 4) 2] := by
      ext i x; fin_cases i <;> rfl
    rw [hdel 1, hcomp1, familyInvCount_pair_one, PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  have hj2 : familyInvCount (fun k : {k : Fin 3 // k ≠ 2} ↦ w k.1) = 3 := by
    have hcomp2 : w ∘ (2 : Fin 3).succAbove = ![1, Equiv.swap (0 : Fin 4) 2] := by
      ext i x; fin_cases i <;> rfl
    rw [hdel 2, hcomp2, familyInvCount_pair_one, PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  rw [Fin.sum_univ_three, hj0, hj1, hj2]

end Witnesses

end Papers.arxiv_2503_23703
