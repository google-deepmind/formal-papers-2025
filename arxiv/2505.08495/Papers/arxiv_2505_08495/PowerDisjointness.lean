module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2505_08495.GroupRingBridge

/-!
# Combinatorial Counters and Power-Set Disjointness for `𝓑(n, 2, k₁, k₂)`

This module defines the combinatorial counting functions `psi`, `psiPow`, `psiOne`, and
`maxFiberCard` associated with a subset `T` of a group `G`, and establishes the disjointness
and cardinality bounds from Section 2 of `arXiv:2505.08495v1` (`Lemmas 2.5–2.7`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.psi`, `Papers.arxiv_2505_08495.psiPow`,
  `Papers.arxiv_2505_08495.psiOne`: the counters `ψ(m, i, j)`, `ψ(m, i)`, and `ψ(m, 0)`.
* `Papers.arxiv_2505_08495.maxFiberCard`: maximum fiber cardinality
  `C = max_{g ∈ T} |{h ∈ T | g^m = h^m}|`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.psiPow_eq_zero_of_ne`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.psi_eq_zero_of_mem_puncturedIcc`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.psi_sum_eq`: power-counter identities.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_powerSet_of_mem_puncturedIcc_sum`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.eq_of_zpow_eq_zpow`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.disjoint_powerSet_of_sub_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.sum_psiPow_le`: shifted power-set disjointness and
  row-sum bounds.
* `Papers.arxiv_2505_08495.IsBallTilingSet.psi_eq_zero_of_sub_le`: vanishing of `ψ(m, i, j)` for
  `m ∈ [k₁ + 1, k₁ + k₂]`.

## Source correspondence

* Section 2, Definition (`L179–186`): `psi`, `psiPow`, `psiOne`.
* Section 2, `\label{lem1}` (`L190–199`): `psiPow_eq_zero_of_ne`,
  `psi_eq_zero_of_mem_puncturedIcc`, `psi_sum_eq`.
* Section 2, `\label{lem2}` (`L206–217`): `ncard_powerSet_of_mem_puncturedIcc_sum`,
  `eq_of_zpow_eq_zpow`, `disjoint_powerSet_of_sub_le`, `sum_psiPow_le`.
* Section 2, `\label{lem6}` (`L243–246`): `psi_eq_zero_of_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Combinatorial counters and fiber-cardinality API -/

/-- The counter `ψ(m, i, j) = |{t ∈ T | t^m ∈ S(i, j)}|`. -/
noncomputable def psi {G : Type*} [Group G] (T : Set G) (m i j : ℤ) : ℕ :=
  {t ∈ T | t ^ m ∈ pairPowerSet T i j}.ncard

theorem psi_def {G : Type*} [Group G] (T : Set G) (m i j : ℤ) :
    psi T m i j = {t ∈ T | t ^ m ∈ pairPowerSet T i j}.ncard := rfl

theorem psi_comm {G : Type*} [CommGroup G] (T : Set G) (m i j : ℤ) :
    psi T m i j = psi T m j i := by simp only [psi_def, pairPowerSet_comm]

@[simp] theorem psi_empty {G : Type*} [Group G] (m i j : ℤ) : psi (∅ : Set G) m i j = 0 := by
  simp [psi_def]

theorem psi_le_ncard {G : Type*} [Group G] {T : Set G} (hT : T.Finite) (m i j : ℤ) :
    psi T m i j ≤ T.ncard := Set.ncard_le_ncard (fun _ ht ↦ ht.1) hT

/-- The counter `ψ(m, i) = |{t ∈ T | t^m ∈ T^{(i)}}|`. -/
noncomputable def psiPow {G : Type*} [Group G] (T : Set G) (m i : ℤ) : ℕ :=
  {t ∈ T | t ^ m ∈ powerSet T i}.ncard

theorem psiPow_def {G : Type*} [Group G] (T : Set G) (m i : ℤ) :
    psiPow T m i = {t ∈ T | t ^ m ∈ powerSet T i}.ncard := rfl

@[simp] theorem psiPow_empty {G : Type*} [Group G] (m i : ℤ) : psiPow (∅ : Set G) m i = 0 := by
  simp [psiPow_def]

theorem psiPow_le_ncard {G : Type*} [Group G] {T : Set G} (hT : T.Finite) (m i : ℤ) :
    psiPow T m i ≤ T.ncard := Set.ncard_le_ncard (fun _ ht ↦ ht.1) hT

/-- The counter `ψ(m, 0) = |{t ∈ T | t^m = 1}|`. -/
noncomputable def psiOne {G : Type*} [Group G] (T : Set G) (m : ℤ) : ℕ :=
  {t ∈ T | t ^ m = 1}.ncard

theorem psiOne_def {G : Type*} [Group G] (T : Set G) (m : ℤ) :
    psiOne T m = {t ∈ T | t ^ m = 1}.ncard := rfl

@[simp] theorem psiOne_zero {G : Type*} [Group G] (T : Set G) : psiOne T 0 = T.ncard := by
  simp [psiOne_def]

@[simp] theorem psiOne_empty {G : Type*} [Group G] (m : ℤ) : psiOne (∅ : Set G) m = 0 := by
  simp [psiOne_def]

theorem psiOne_le_ncard {G : Type*} [Group G] {T : Set G} (hT : T.Finite) (m : ℤ) :
    psiOne T m ≤ T.ncard := Set.ncard_le_ncard (fun _ ht ↦ ht.1) hT

/-- Maximum cardinality `max_{g ∈ T} |{h ∈ T | g^m = h^m}|` of an `m`-th power fiber in `T`. -/
noncomputable def maxFiberCard {G : Type*} [Group G] (T : Set G) (m : ℤ) : ℕ :=
  SupSet.sSup (Set.range fun g : T ↦ {h ∈ T | g.1 ^ m = h ^ m}.ncard)

theorem maxFiberCard_def {G : Type*} [Group G] (T : Set G) (m : ℤ) :
    maxFiberCard T m = SupSet.sSup (Set.range fun g : T ↦ {h ∈ T | g.1 ^ m = h ^ m}.ncard) := rfl

@[simp] theorem maxFiberCard_empty {G : Type*} [Group G] (m : ℤ) :
    maxFiberCard (∅ : Set G) m = 0 := by
  have he : (Set.range fun g : (∅ : Set G) ↦ {h ∈ (∅ : Set G) | g.1 ^ m = h ^ m}.ncard) = ∅ := by
    ext x; simp
  rw [maxFiberCard_def, he, csSup_empty]; rfl

theorem fiber_ncard_le_maxFiberCard {G : Type*} [Group G] {T : Set G} (hT : T.Finite) (m : ℤ)
    {g : G} (hg : g ∈ T) : {h ∈ T | g ^ m = h ^ m}.ncard ≤ maxFiberCard T m :=
  le_csSup ⟨T.ncard, by rintro _ ⟨x, rfl⟩; exact Set.ncard_le_ncard (fun _ hh ↦ hh.1) hT⟩
    ⟨⟨g, hg⟩, rfl⟩

theorem exists_fiber_ncard_eq_maxFiberCard {G : Type*} [Group G] {T : Set G} (hT : T.Finite)
    (hne : T.Nonempty) (m : ℤ) : ∃ g ∈ T, {h ∈ T | g ^ m = h ^ m}.ncard = maxFiberCard T m := by
  have : Finite T := hT.to_subtype; have : Nonempty T := hne.to_subtype
  obtain ⟨⟨g, hg⟩, hgeq⟩ := Nat.sSup_mem (Set.range_nonempty _)
    (Set.finite_range (fun g : T ↦ {h ∈ T | g.1 ^ m = h ^ m}.ncard)).bddAbove
  exact ⟨g, hg, hgeq⟩

theorem maxFiberCard_le_ncard {G : Type*} [Group G] {T : Set G} (hT : T.Finite) (m : ℤ) :
    maxFiberCard T m ≤ T.ncard := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨g, _, hgeq⟩ := exists_fiber_ncard_eq_maxFiberCard hT hne m
    rw [← hgeq]; exact Set.ncard_le_ncard (fun _ hh ↦ hh.1) hT

/-! ### 2. Private arithmetic and finite-counting helpers -/

private theorem card_filter_eq_ncard {α : Type*} {s : Set α} (hs : s.Finite)
    (p : α → Prop) [DecidablePred p] : (hs.toFinset.filter p).card = {x ∈ s | p x}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private theorem biUnion_ncard_le_const {α β : Type*} [DecidableEq β]
    {S : Set β} {W : Finset α} {Fg : α → Finset β} {c : ℕ}
    (hsub : S ⊆ (W.biUnion Fg : Set β)) (hcard : ∀ g ∈ W, (Fg g).card ≤ c) :
    S.ncard ≤ c * W.card := by
  calc S.ncard ≤ (W.biUnion Fg : Set β).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (W.biUnion Fg).card := Set.ncard_coe_finset _
    _ ≤ ∑ g ∈ W, (Fg g).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ W, c := Finset.sum_le_sum hcard
    _ = c * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem mem_pair_or_swap_of_set_eq {α : Type*} {a b c d : α}
    (hcd : c ≠ d) (hset : ({c, d} : Set α) = {a, b}) : (c, d) = (a, b) ∨ (c, d) = (b, a) := by
  have hc : c ∈ ({a, b} : Set α) := by rw [← hset]; simp
  have hd : d ∈ ({a, b} : Set α) := by rw [← hset]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd rfl hcd
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl hcd

private theorem neg_mem_puncturedIcc_left {k₁ k₂ : ℕ} {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ)) :
    -i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
  rw [mem_puncturedIcc] at hi ⊢; omega

theorem pairPowerSet_unordered_disjoint {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet k₁ k₂ T) {a b c d : ℤ}
    (ha : a ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hb : b ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hc : c ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hd : d ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : ({a, b} : Set ℤ) ≠ {c, d}) : Disjoint (pairPowerSet T a b) (pairPowerSet T c d) := by
  have norm {x y : ℤ} : pairPowerSet T x y = pairPowerSet T (min x y) (max x y) := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, pairPowerSet_comm]
  have set_eq {x y : ℤ} : ({min x y, max x y} : Set ℤ) = {x, y} := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, Set.pair_comm]
  rw [@norm a b, @norm c d]
  exact h.disjoint_pairPowerSet
    (by rcases min_cases a b with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption)
    (by rcases max_cases a b with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption) min_le_max
    (by rcases min_cases c d with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption)
    (by rcases max_cases c d with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption) min_le_max
    fun hp ↦ hne <| by obtain ⟨h1, h2⟩ := Prod.mk.inj hp; rw [← @set_eq a b, ← @set_eq c d, h1, h2]

theorem zpow_shift_contradiction {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet k₁ k₂ T) {g h' : G} (hg : g ∈ T) (hh' : h' ∈ T) (hne : g ≠ h')
    {a b s : ℤ} (heq : g ^ a = h' ^ b) (hs : s ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (has_lo : -(k₂ : ℤ) ≤ a + s) (has_hi : a + s ≤ (k₁ : ℤ))
    (hbs_lo : -(k₂ : ℤ) ≤ b + s) (hbs_hi : b + s ≤ (k₁ : ℤ))
    (hab : a ≠ b) (ha0 : a ≠ 0) : False := by
  by_cases has0 : a + s = 0
  · have hbsI : b + s ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) :=
      mem_puncturedIcc.mpr ⟨hbs_lo, hbs_hi, by omega⟩
    have ha_eq : a = -s := by omega
    have hmul : h' ^ (b + s) * g ^ s = h' ^ s := by
      rw [zpow_add, ← heq, ha_eq, mul_right_comm, zpow_neg, inv_mul_cancel, one_mul]
    exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hs hbsI hs)
      ⟨h', hh', rfl⟩ ⟨h', hh', g, hg, hne.symm, hmul⟩
  · by_cases hbs0 : b + s = 0
    · have hasI : a + s ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) :=
        mem_puncturedIcc.mpr ⟨has_lo, has_hi, has0⟩
      have hb_eq : b = -s := by omega
      have hmul : g ^ (a + s) * h' ^ s = g ^ s := by
        rw [zpow_add, heq, hb_eq, mul_right_comm, zpow_neg, inv_mul_cancel, one_mul]
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hs hasI hs)
        ⟨g, hg, rfl⟩ ⟨g, hg, h', hh', hne, hmul⟩
    · have hasI := mem_puncturedIcc.mpr ⟨has_lo, has_hi, has0⟩
      have hbsI := mem_puncturedIcc.mpr ⟨hbs_lo, hbs_hi, hbs0⟩
      have hmul : g ^ (a + s) * h' ^ s = h' ^ (b + s) * g ^ s := by
        rw [zpow_add, zpow_add, heq, mul_right_comm]
      have hsetne : ({a + s, s} : Set ℤ) ≠ {b + s, s} := fun hseq ↦ by
        have hm : a + s ∈ ({b + s, s} : Set ℤ) := by rw [← hseq]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
      exact Set.disjoint_left.mp (pairPowerSet_unordered_disjoint h hasI hs hbsI hs hsetne)
        ⟨g, hg, h', hh', hne, rfl⟩ ⟨h', hh', g, hg, hne.symm, hmul.symm⟩

theorem eq_of_zpow_eq_of_coprime {G : Type*} [Group G] [Finite G] {m : ℤ}
    (hcop : Nat.Coprime m.natAbs (Nat.card G)) {g₁ g₂ : G} (heq : g₁ ^ m = g₂ ^ m) : g₁ = g₂ := by
  have : Fintype G := Fintype.ofFinite G
  have hbez := Nat.gcd_eq_gcd_ab m.natAbs (Nat.card G)
  have hgcd : (Nat.gcd m.natAbs (Nat.card G) : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (1 : ℤ) = m * u + (Nat.card G : ℤ) * v := by
    rcases Int.natAbs_eq m with hm | hm
    · exact ⟨Nat.gcdA m.natAbs (Nat.card G), Nat.gcdB m.natAbs (Nat.card G),
        by rw [← hm] at hbez; omega⟩
    · refine ⟨-Nat.gcdA m.natAbs (Nat.card G), Nat.gcdB m.natAbs (Nat.card G), ?_⟩
      have h1 : (m.natAbs : ℤ) = -m := by omega
      have h2 : (-m) * Nat.gcdA m.natAbs (Nat.card G) = m * -Nat.gcdA m.natAbs (Nat.card G) :=
        neg_mul_comm m _
      rw [← hgcd, hbez, h1, h2]
  have hpow : ∀ g : G, g = (g ^ m) ^ u := fun g ↦ by
    calc g = g ^ (1 : ℤ) := (zpow_one g).symm
      _ = (g ^ m) ^ u * (g ^ (Nat.card G : ℤ)) ^ v := by rw [huv, zpow_add, zpow_mul, zpow_mul]
      _ = (g ^ m) ^ u := by
          rw [zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow, mul_one]
  rw [hpow g₁, heq, ← hpow g₂]

theorem sum_div_two_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x / 2) ≤ (∑ x ∈ s, f x) / 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons]; omega

/-! ### 3. Section 2 Lemmas (`Lemmas 2.5–2.7` and `Lemmas 2.10–2.12`) -/

namespace IsBallTilingSet

section CommGroup

attribute [local instance] Classical.propDecidable

variable {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-! #### Lemma 2.5 -/

/-- `ψ(i, j) = 0` for distinct `i, j ∈ [-k₂, k₁]^*`. -/
theorem psiPow_eq_zero_of_ne (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hij : i ≠ j) : psiPow T i j = 0 := by
  have hemp : {t ∈ T | t ^ i ∈ powerSet T j} = ∅ := by
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ht hmem ↦ Set.disjoint_left.mp (h.disjoint_powerSet hi hj hij) ⟨t, ht, rfl⟩ hmem
  rw [psiPow_def, hemp, Set.ncard_empty]

/-- `ψ(m, i, j) = 0` whenever `m, i, j ∈ [-k₂, k₁]^*`. -/
theorem psi_eq_zero_of_mem_puncturedIcc (h : IsBallTilingSet k₁ k₂ T) {m i j : ℤ}
    (hm : m ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) : psi T m i j = 0 := by
  have hemp : {t ∈ T | t ^ m ∈ pairPowerSet T i j} = ∅ := by
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ht hmem ↦
      Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hm hi hj) ⟨t, ht, rfl⟩ hmem
  rw [psi_def, hemp, Set.ncard_empty]

/-- Partition identity `ψ(m, 0) + ∑_{i ∈ I} ψ(m, i) + ∑_{i ≤ j in I} ψ(m, i, j) = |T|`. -/
theorem psi_sum_eq (h : IsBallTilingSet k₁ k₂ T) (m : ℤ) :
    psiOne T m + ∑ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ), psiPow T m i +
      ∑ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ),
        ∑ j ∈ (puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).filter (i ≤ ·), psi T m i j = T.ncard := by
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ); let F := h.finite_set.toFinset
  let F₀ := F.filter (fun t ↦ t ^ m = 1)
  let F₁ : ℤ → Finset G := fun i ↦ F.filter (fun t ↦ t ^ m ∈ powerSet T i)
  let P := I.sigma (fun i ↦ I.filter (i ≤ ·))
  let F₂ : (Σ _ : ℤ, ℤ) → Finset G := fun p ↦ F.filter (fun t ↦ t ^ m ∈ pairPowerSet T p.1 p.2)
  have hFcard : F.card = T.ncard := by rw [← Set.ncard_coe_finset]; simp [F]
  have hdisj₁ : (I : Set ℤ).PairwiseDisjoint F₁ := fun i hi j hj hij ↦
    Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ Set.disjoint_left.mp (h.disjoint_powerSet hi hj hij)
      (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
  have hdisj₂ : (P : Set (Σ _ : ℤ, ℤ)).PairwiseDisjoint F₂ := fun p₁ hp₁ p₂ hp₂ hpne ↦
    Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      obtain ⟨hi₁, hj₁⟩ := Finset.mem_sigma.mp hp₁; obtain ⟨hj₁', hle₁⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨hi₂, hj₂⟩ := Finset.mem_sigma.mp hp₂; obtain ⟨hj₂', hle₂⟩ := Finset.mem_filter.mp hj₂
      exact Set.disjoint_left.mp (h.disjoint_pairPowerSet hi₁ hj₁' hle₁ hi₂ hj₂' hle₂
        fun heq ↦ hpne (by cases p₁; cases p₂; cases heq; rfl))
        (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
  have hdisj01 : Disjoint F₀ (I.biUnion F₁) := Finset.disjoint_left.mpr fun t ht₀ ht₁ ↦ by
    obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.mp ht₁
    have h2 : t ^ m ∈ powerSet T i := (Finset.mem_filter.mp hti).2
    rw [(Finset.mem_filter.mp ht₀).2] at h2; exact h.one_notMem_powerSet hi h2
  have hdisj012 : Disjoint (F₀ ∪ I.biUnion F₁) (P.biUnion F₂) :=
    Finset.disjoint_left.mpr fun t ht01 ht₂ ↦ by
      obtain ⟨p, hp, htp⟩ := Finset.mem_biUnion.mp ht₂; obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
      have h2 : t ^ m ∈ pairPowerSet T p.1 p.2 := (Finset.mem_filter.mp htp).2
      rcases Finset.mem_union.mp ht01 with ht₀ | ht₁
      · rw [(Finset.mem_filter.mp ht₀).2] at h2
        exact h.one_notMem_pairPowerSet hi (Finset.mem_filter.mp hj).1 h2
      · obtain ⟨l, hl, htl⟩ := Finset.mem_biUnion.mp ht₁
        exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hl hi
          (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp htl).2 h2
  have hunion : F₀ ∪ I.biUnion F₁ ∪ P.biUnion F₂ = F := by
    ext t; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_filter,
      F₀, F₁, F₂, P]
    refine ⟨fun h' ↦ by rcases h' with (⟨ht, _⟩ | ⟨_, _, ht, _⟩) | ⟨_, _, ht, _⟩ <;> exact ht,
      fun ht ↦ ?_⟩
    rcases h.mem_partition (t ^ m) with h1 | ⟨i, hi, hxi⟩ | ⟨i, hi, j, hj, hij, hxij⟩
    · exact Or.inl (Or.inl ⟨ht, h1⟩)
    · exact Or.inl (Or.inr ⟨i, hi, ht, hxi⟩)
    · exact Or.inr ⟨⟨i, j⟩, ⟨hi, hj, hij⟩, ht, hxij⟩
  rw [← hFcard, ← hunion, Finset.card_union_of_disjoint hdisj012,
    Finset.card_union_of_disjoint hdisj01, Finset.card_biUnion hdisj₁, Finset.card_biUnion hdisj₂,
    Finset.sum_sigma]
  dsimp only [F₀, F₁, F₂, F]; simp_rw [card_filter_eq_ncard h.finite_set]; rfl

/-! #### Lemma 2.6 -/

theorem injOn_zpow_of_pos_le_sum (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hlo : 1 ≤ i) (hhi : i ≤ (k₁ : ℤ) + (k₂ : ℤ)) : Set.InjOn (fun g : G ↦ g ^ i) T := by
  by_cases hik₁ : i ≤ (k₁ : ℤ)
  · exact h.injOn_zpow (mem_puncturedIcc.mpr ⟨by omega, hik₁, by omega⟩)
  · by_cases hk₁ : k₁ = 0
    · intro g₁ hg₁ g₂ hg₂ heq; dsimp only at heq
      exact h.injOn_zpow (i := -i) (by rw [mem_puncturedIcc]; omega) hg₁ hg₂
        (by dsimp only; rw [zpow_neg, zpow_neg, heq])
    · have hk₁0 : (0 : ℤ) < (k₁ : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₁)
      intro g₁ hg₁ g₂ hg₂ heq; dsimp only at heq; by_contra hne
      let b : ℤ := -(i - (k₁ : ℤ))
      have hmul : g₁ ^ (k₁ : ℤ) * g₂ ^ b = g₂ ^ (k₁ : ℤ) * g₁ ^ b := by
        rw [show (k₁ : ℤ) = i + b by dsimp [b]; omega, zpow_add, mul_assoc,
          mul_comm (g₁ ^ b), ← mul_assoc, heq, ← zpow_add]
      exact hne (h.pairPowerSet_inj_of_ne (i := (k₁ : ℤ)) (j := b) (by rw [mem_puncturedIcc]; omega)
        (by rw [mem_puncturedIcc]; dsimp [b]; omega) (by dsimp [b]; omega)
        hg₁ hg₂ hg₂ hg₁ hne (Ne.symm hne) hmul).1

/-- The power map `g ↦ g^i` is injective on `T` for every `i ∈ [-k₁ - k₂, k₁ + k₂]^*`. -/
theorem injOn_zpow_of_mem_puncturedIcc_sum (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-((k₁ : ℤ) + (k₂ : ℤ))) ((k₁ : ℤ) + (k₂ : ℤ))) :
    Set.InjOn (fun g : G ↦ g ^ i) T := by
  obtain ⟨hlo, hhi, hi0⟩ := mem_puncturedIcc.mp hi
  rcases lt_trichotomy i 0 with hneg | rfl | hpos
  · exact fun g₁ hg₁ g₂ hg₂ heq ↦ injOn_zpow_of_pos_le_sum h (i := -i) (by omega) (by omega) hg₁ hg₂
      (by dsimp only at heq ⊢; rw [zpow_neg, zpow_neg, heq])
  · exact absurd rfl hi0
  · exact injOn_zpow_of_pos_le_sum h (by omega) hhi

/-- `|T^{(i)}| = |T|` for every `i ∈ [-k₁ - k₂, k₁ + k₂]^*`. -/
theorem ncard_powerSet_of_mem_puncturedIcc_sum (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-((k₁ : ℤ) + (k₂ : ℤ))) ((k₁ : ℤ) + (k₂ : ℤ))) :
    (powerSet T i).ncard = T.ncard := (injOn_zpow_of_mem_puncturedIcc_sum h hi).ncard_image

theorem one_notMem_powerSet_of_mem_puncturedIcc_sum (h : IsBallTilingSet k₁ k₂ T) {i : ℤ}
    (hi : i ∈ puncturedIcc (-((k₁ : ℤ) + (k₂ : ℤ))) ((k₁ : ℤ) + (k₂ : ℤ))) :
    (1 : G) ∉ powerSet T i := by
  obtain ⟨hlo, hhi, hi0⟩ := mem_puncturedIcc.mp hi
  by_cases hiI : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  · exact h.one_notMem_powerSet hiI
  · rintro ⟨g, hg, heq⟩; dsimp only at heq
    by_cases hk₁ : k₁ = 0
    · subst hk₁; rw [mem_puncturedIcc] at hiI
      exact h.one_notMem_powerSet (i := -i) (by rw [mem_puncturedIcc]; omega)
        ⟨g, hg, by dsimp only; rw [zpow_neg, heq, inv_one]⟩
    · by_cases hpos : (k₁ : ℤ) < i
      · let b : ℤ := -(i - (k₁ : ℤ))
        exact Set.disjoint_left.mp (h.disjoint_powerSet (i := (k₁ : ℤ)) (j := b)
            (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; dsimp [b]; omega)
            (by dsimp [b]; omega))
          ⟨g, hg, rfl⟩ ⟨g, hg, by
            dsimp only; rw [show (k₁ : ℤ) = i + b by dsimp [b]; omega, zpow_add, heq, one_mul]⟩
      · have hneg : i < -(k₂ : ℤ) := by
          by_contra hge; exact hiI (mem_puncturedIcc.mpr ⟨by omega, by omega, hi0⟩)
        by_cases hk₂ : k₂ = 0
        · exact h.one_notMem_powerSet (i := -i) (by rw [mem_puncturedIcc]; omega)
            ⟨g, hg, by dsimp only; rw [zpow_neg, heq, inv_one]⟩
        · let b : ℤ := -(i + (k₂ : ℤ))
          exact Set.disjoint_left.mp (h.disjoint_powerSet (i := -(k₂ : ℤ)) (j := b)
              (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; dsimp [b]; omega)
              (by dsimp [b]; omega))
            ⟨g, hg, rfl⟩ ⟨g, hg, by
              dsimp only; rw [show -(k₂ : ℤ) = i + b by dsimp [b]; omega, zpow_add, heq, one_mul]⟩

/-- If `-k₂ ≤ i ≤ k₁ + k₂` and `j ∈ [-k₂, k₁]^*`, then `g^i = h^j` for `g, h ∈ T` implies
`g = h`. -/
theorem eq_of_zpow_eq_zpow (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hilo : -(k₂ : ℤ) ≤ i) (hihi : i ≤ (k₁ : ℤ) + (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    {g h' : G} (hg : g ∈ T) (hh' : h' ∈ T) (heq : g ^ i = h' ^ j) : g = h' := by
  have hi0 : i ≠ 0 := fun h0 ↦
    h.one_notMem_powerSet hj ⟨h', hh', by dsimp only; rw [h0, zpow_zero] at heq; exact heq.symm⟩
  by_cases hik₁ : i ≤ (k₁ : ℤ)
  · have hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := mem_puncturedIcc.mpr ⟨hilo, hik₁, hi0⟩
    by_cases hij : i = j
    · subst hij; exact h.injOn_zpow hi hg hh' heq
    · exact absurd ⟨h', hh', heq.symm⟩
        (Set.disjoint_left.mp (h.disjoint_powerSet hi hj hij) ⟨g, hg, rfl⟩)
  · by_contra hne; by_cases hk₁ : k₁ = 0
    · exact h.one_notMem_pairPowerSet (i := -i) (by rw [mem_puncturedIcc]; omega) hj
        ⟨g, hg, h', hh', hne, by rw [zpow_neg, ← heq, inv_mul_cancel]⟩
    · have hk₁0 : (0 : ℤ) < (k₁ : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₁)
      let b : ℤ := -(i - (k₁ : ℤ))
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet (l := (k₁ : ℤ)) (i := b) (j := j)
          (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; dsimp [b]; omega) hj)
        ⟨g, hg, rfl⟩ ⟨g, hg, h', hh', hne, by
          dsimp only; rw [show (k₁ : ℤ) = b + i by dsimp [b]; omega, zpow_add, heq]⟩

private theorem disjoint_powerSet_of_lt_sub_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {a b : ℤ} (halo : -((k₁ : ℤ) + (k₂ : ℤ)) ≤ a) (hbhi : b ≤ (k₁ : ℤ) + (k₂ : ℤ))
    (hab : a < b) (hdiff : b - a ≤ (k₁ : ℤ) + (k₂ : ℤ)) :
    Disjoint (powerSet T a) (powerSet T b) := by
  have hk' : (k₂ : ℤ) ≤ (k₁ : ℤ) := Int.ofNat_le.mpr hk
  rw [Set.disjoint_left]; rintro _ ⟨g, hg, rfl⟩ ⟨h', hh', heq⟩; dsimp only at heq
  have ha0 : a ≠ 0 := fun h0 ↦ one_notMem_powerSet_of_mem_puncturedIcc_sum h
    (mem_puncturedIcc.mpr ⟨by omega, hbhi, by omega⟩)
    ⟨h', hh', by dsimp only; rwa [h0, zpow_zero] at heq⟩
  have hb0 : b ≠ 0 := fun h0 ↦ one_notMem_powerSet_of_mem_puncturedIcc_sum h
    (mem_puncturedIcc.mpr ⟨halo, by omega, ha0⟩)
    ⟨g, hg, by dsimp only; rw [h0, zpow_zero] at heq; exact heq.symm⟩
  have hne : g ≠ h' := fun hgh ↦ one_notMem_powerSet_of_mem_puncturedIcc_sum h
    (mem_puncturedIcc.mpr ⟨by omega, hdiff, by omega⟩)
    ⟨g, hg, by
      dsimp only; rw [zpow_sub]; conv_lhs => arg 1; rw [hgh, heq]
      exact mul_inv_cancel (g ^ a)⟩
  by_cases haI : a ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  · obtain ⟨halo', _, _⟩ := mem_puncturedIcc.mp haI
    exact hne (eq_of_zpow_eq_zpow (i := b) (j := a) h (by omega) (by omega) haI hh' hg heq).symm
  · by_cases hbI : b ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
    · obtain ⟨hblo, hbhi', _⟩ := mem_puncturedIcc.mp hbI
      have ha_lt : a < -(k₂ : ℤ) := by
        by_contra hge; rw [mem_puncturedIcc] at haI; exact haI ⟨Int.not_lt.mp hge, by omega, ha0⟩
      by_cases hbk₂ : b ≤ (k₂ : ℤ)
      · exact hne (eq_of_zpow_eq_zpow h (by omega) (by omega) (i := -a) (j := -b)
          (by rw [mem_puncturedIcc]; omega) hg hh' (by rw [zpow_neg, zpow_neg, heq]))
      · by_cases hk₂ : k₂ = 0
        · exact h.one_notMem_pairPowerSet (i := -a) (by rw [mem_puncturedIcc]; omega) hbI
            ⟨g, hg, h', hh', hne, by rw [zpow_neg, heq, inv_mul_cancel]⟩
        · have hk₂0 : (0 : ℤ) < (k₂ : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₂)
          have hmul : g ^ (-a - (k₂ : ℤ)) * h' ^ (k₁ : ℤ) =
              h' ^ ((k₁ : ℤ) - b) * g ^ (-(k₂ : ℤ)) := by
            calc g ^ (-a - (k₂ : ℤ)) * h' ^ (k₁ : ℤ)
                = g ^ (-a) * g ^ (-(k₂ : ℤ)) * h' ^ (k₁ : ℤ) := by rw [zpow_sub, ← zpow_neg]
              _ = h' ^ (-b) * h' ^ (k₁ : ℤ) * g ^ (-(k₂ : ℤ)) := by
                  rw [zpow_neg, zpow_neg, ← heq, ← zpow_neg, mul_right_comm]
              _ = h' ^ ((k₁ : ℤ) - b) * g ^ (-(k₂ : ℤ)) := by
                  rw [← zpow_add, show -b + (k₁ : ℤ) = (k₁ : ℤ) - b by omega]
          have hak₂I : -a - (k₂ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
            rw [mem_puncturedIcc]; omega
          have hk₁I : (k₁ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
            rw [mem_puncturedIcc]; omega
          have hnk₂I : -(k₂ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
            rw [mem_puncturedIcc]; omega
          by_cases hk₁b : (k₁ : ℤ) - b = 0
          · rw [hk₁b, zpow_zero, one_mul] at hmul
            exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hnk₂I hak₂I hk₁I)
              ⟨g, hg, rfl⟩ ⟨g, hg, h', hh', hne, hmul⟩
          · have hk₁bI : (k₁ : ℤ) - b ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
              rw [mem_puncturedIcc]; omega
            have hsetne : ({-a - (k₂ : ℤ), (k₁ : ℤ)} : Set ℤ) ≠
                {(k₁ : ℤ) - b, -(k₂ : ℤ)} := fun hseq ↦ by
              have hm : -(k₂ : ℤ) ∈ ({-a - (k₂ : ℤ), (k₁ : ℤ)} : Set ℤ) := by rw [hseq]; simp
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
            exact Set.disjoint_left.mp
              (pairPowerSet_unordered_disjoint h hak₂I hk₁I hk₁bI hnk₂I hsetne)
              ⟨g, hg, h', hh', hne, rfl⟩ ⟨h', hh', g, hg, hne.symm, hmul.symm⟩
    · rw [mem_puncturedIcc] at haI hbI
      by_cases ha_lt : a < -(k₂ : ℤ)
      · by_cases hb_lt : b < -(k₂ : ℤ)
        · have hk₁pos : (0 : ℤ) < (k₁ : ℤ) := by omega
          exact zpow_shift_contradiction h hg hh' hne (a := a) (b := b) (s := (k₁ : ℤ)) heq.symm
            (by rw [mem_puncturedIcc]; omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) ha0
        · have hb_gt : (k₁ : ℤ) < b := by
            by_contra hle; exact hbI ⟨Int.not_lt.mp hb_lt, Int.not_lt.mp hle, hb0⟩
          omega
      · have ha_gt : (k₁ : ℤ) < a := by
          by_contra hle; exact haI ⟨Int.not_lt.mp ha_lt, Int.not_lt.mp hle, ha0⟩
        have hk₂pos : (0 : ℤ) < (k₂ : ℤ) := by omega
        exact zpow_shift_contradiction h hg hh' hne (a := a) (b := b) (s := -(k₂ : ℤ)) heq.symm
          (by rw [mem_puncturedIcc]; omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ha0

/-- For `-k₁ - k₂ ≤ i ≤ 0`, the sets `T^{(a)}` for `a ∈ [i, i + k₁ + k₂]` are pairwise disjoint
when `k₂ ≤ k₁`. -/
theorem disjoint_powerSet_of_sub_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) {i a b : ℤ}
    (hilo : -((k₁ : ℤ) + (k₂ : ℤ)) ≤ i) (hihi : i ≤ 0)
    (ha : a ∈ Finset.Icc i (i + (k₁ : ℤ) + (k₂ : ℤ)))
    (hb : b ∈ Finset.Icc i (i + (k₁ : ℤ) + (k₂ : ℤ))) (hab : a ≠ b) :
    Disjoint (powerSet T a) (powerSet T b) := by
  rw [Finset.mem_Icc] at ha hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact disjoint_powerSet_of_lt_sub_le h hk (by omega) (by omega) hlt (by omega)
  · exact absurd rfl hab
  · exact (disjoint_powerSet_of_lt_sub_le h hk (by omega) (by omega) hgt (by omega)).symm

/-- `ψ(l, i) = 0` when `-k₁ - k₂ ≤ i ≤ 0` and `0 < l - i ≤ k₁ + k₂` (with `k₂ ≤ k₁`). -/
theorem psiPow_eq_zero_of_sub_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) {l i : ℤ}
    (hilo : -((k₁ : ℤ) + (k₂ : ℤ)) ≤ i) (hihi : i ≤ 0)
    (hpos : 0 < l - i) (hle : l - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) : psiPow T l i = 0 := by
  have hemp : {t ∈ T | t ^ l ∈ powerSet T i} = ∅ := by
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ht hmem ↦ Set.disjoint_left.mp (h.disjoint_powerSet_of_sub_le hk hilo hihi
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by omega))
      ⟨t, ht, rfl⟩ hmem
  rw [psiPow_def, hemp, Set.ncard_empty]

/-- For any `l : ℤ` and `-k₁ - k₂ ≤ i ≤ 0` (with `k₂ ≤ k₁`),
`∑_{j = i}^{i + k₁ + k₂} ψ(l, j) ≤ |T|`. -/
theorem sum_psiPow_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁) (l : ℤ) {i : ℤ}
    (hilo : -((k₁ : ℤ) + (k₂ : ℤ)) ≤ i) (hihi : i ≤ 0) :
    ∑ j ∈ Finset.Icc i (i + (k₁ : ℤ) + (k₂ : ℤ)), psiPow T l j ≤ T.ncard := by
  let J := Finset.Icc i (i + (k₁ : ℤ) + (k₂ : ℤ))
  let Fj : ℤ → Finset G := fun j ↦ h.finite_set.toFinset.filter (fun t ↦ t ^ l ∈ powerSet T j)
  have hFcard : h.finite_set.toFinset.card = T.ncard := by rw [← Set.ncard_coe_finset]; simp
  have hdisj : (J : Set ℤ).PairwiseDisjoint Fj := fun a ha b hb hab ↦
    Finset.disjoint_left.mpr fun t hta htb ↦
      Set.disjoint_left.mp (h.disjoint_powerSet_of_sub_le hk hilo hihi ha hb hab)
        (Finset.mem_filter.mp hta).2 (Finset.mem_filter.mp htb).2
  have hc : ∀ j, (Fj j).card = psiPow T l j := fun j ↦ card_filter_eq_ncard h.finite_set _
  simp_rw [← hc]; rw [← Finset.card_biUnion hdisj, ← hFcard]
  exact Finset.card_le_card fun t ht ↦
    let ⟨_, _, htj⟩ := Finset.mem_biUnion.mp ht; (Finset.mem_filter.mp htj).1

/-! #### Lemma 2.7 -/

/-- If `k₁ > k₂`, `m ∈ [k₁ + 1, k₁ + k₂]`, `i ∈ [-k₂, k₂]^*`, `j ∈ [-k₂, k₁]^*`,
`m - i ≤ k₁ + k₂`, and `m - j ≤ k₁ + k₂`, then `ψ(m, i, j) = 0`. -/
theorem psi_eq_zero_of_sub_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₁ > k₂) {m i j : ℤ}
    (hm : m ∈ Finset.Icc ((k₁ : ℤ) + 1) ((k₁ : ℤ) + (k₂ : ℤ)))
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hmi : m - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) (hmj : m - j ≤ (k₁ : ℤ) + (k₂ : ℤ)) :
    psi T m i j = 0 := by
  have hemp : {t ∈ T | t ^ m ∈ pairPowerSet T i j} = ∅ := by
    ext g; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hg ⟨g₁, hg₁, g₂, hg₂, hne, heq⟩; rw [Finset.mem_Icc] at hm
    obtain ⟨hilo, hihi, hi0⟩ := mem_puncturedIcc.mp hi
    obtain ⟨hjlo, hjhi, hj0⟩ := mem_puncturedIcc.mp hj
    have hk₁2 : (k₂ : ℤ) < (k₁ : ℤ) := Int.ofNat_lt.mpr hk
    have hk₂0 : (0 : ℤ) ≤ (k₂ : ℤ) := Nat.cast_nonneg k₂
    have hiI : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := mem_puncturedIcc.mpr ⟨hilo, by omega, hi0⟩
    by_cases hgg₁ : g = g₁
    · subst hgg₁; exact hne (eq_of_zpow_eq_zpow h (by omega) hmi hj hg hg₂
        (by rw [zpow_sub, ← heq, mul_comm (g ^ i), mul_inv_cancel_right]))
    · by_cases hgg₂ : g = g₂
      · subst hgg₂; exact hne.symm (eq_of_zpow_eq_zpow h (by omega) hmj hiI hg hg₁
          (by rw [zpow_sub, ← heq, mul_inv_cancel_right]))
      · have hmkI : m - (k₂ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
          rw [mem_puncturedIcc]; omega
        have hniI : -i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by rw [mem_puncturedIcc]; omega
        have hnkI : -(k₂ : ℤ) ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by rw [mem_puncturedIcc]; omega
        have hmul : g ^ (m - (k₂ : ℤ)) * g₁ ^ (-i) = g ^ (-(k₂ : ℤ)) * g₂ ^ j := by
          calc g ^ (m - (k₂ : ℤ)) * g₁ ^ (-i)
              = g ^ (-(k₂ : ℤ)) * (g ^ m * g₁ ^ (-i)) := by
                rw [zpow_sub, ← zpow_neg, mul_comm (g ^ m), mul_assoc]
            _ = g ^ (-(k₂ : ℤ)) * (g₂ ^ j * (g₁ ^ i * g₁ ^ (-i))) := by
                rw [← heq, mul_comm (g₁ ^ i), mul_assoc]
            _ = g ^ (-(k₂ : ℤ)) * g₂ ^ j := by
                conv_lhs => arg 2; arg 2; rw [zpow_neg, mul_inv_cancel]
                rw [mul_one]
        by_cases hpair : ({m - (k₂ : ℤ), -i} : Set ℤ) = {-(k₂ : ℤ), j}
        · have hm1 : m - (k₂ : ℤ) ∈ ({-(k₂ : ℤ), j} : Set ℤ) := by rw [← hpair]; simp
          have hm2 : -i ∈ ({-(k₂ : ℤ), j} : Set ℤ) := by rw [← hpair]; simp
          have hm3 : -(k₂ : ℤ) ∈ ({m - (k₂ : ℤ), -i} : Set ℤ) := by rw [hpair]; simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hm3
          have hmj_eq : m - (k₂ : ℤ) = j := by rcases hm1 with h1 | h1 <;> omega
          have hni_eq : -i = -(k₂ : ℤ) := by
            rcases hm2 with h2 | h2 <;> rcases hm3 with h3 | h3 <;> omega
          rw [hmj_eq, hni_eq, mul_comm (g ^ (-(k₂ : ℤ)))] at hmul
          exact hgg₁ (h.pairPowerSet_inj_of_ne hj hnkI (by omega) hg hg₁ hg₂ hg
            hgg₁ (Ne.symm hgg₂) hmul).2.symm
        · exact Set.disjoint_left.mp (pairPowerSet_unordered_disjoint h hmkI hniI hnkI hj hpair)
            ⟨g, hg, g₁, hg₁, hgg₁, rfl⟩ ⟨g, hg, g₂, hg₂, hgg₂, hmul.symm⟩
  rw [psi_def]; convert Set.ncard_empty G


end CommGroup

end IsBallTilingSet

end Papers.arxiv_2505_08495
