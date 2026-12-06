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


public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2505_08495.PowerDisjointness

/-!
# Cardinality and Intersection Bounds for `S(i, j)` in `𝓑(n, 2, k₁, k₂)`

This module establishes the cardinality bounds for `S(i, j)` and the intersection bounds
between `S(i, j)`, `T^{(ℓ)}`, and `S(i₂, j₂)` from Section 2 of `arXiv:2505.08495v1`
(`Lemmas 2.10–2.12`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.IsBallTilingSet.one_notMem_pairPowerSet_of_neg_mem`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_ge`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_ge_of_ne_neg`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_eq_of_sub_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_eq_of_psi_eq_zero`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_eq_of_coprime`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_eq_of_coprime_ne_neg`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_eq_of_ncard_le_two`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_ge_of_eq_succ`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_ge_of_eq_succ_of_ncard_le_two`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_ge_of_eq_succ_of_even_sum`:
  cardinality identities and lower bounds for `S(i, j)`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_inter_powerSet`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_inter_powerSet_le`: exact
  cardinality and upper bound for `S(i, j) ∩ T^{(ℓ)}` (see `ErrataWitnesses.lean` for
  `counterexample_lemma_2_11`).
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_inter_pairPowerSet_le`,
  `ncard_pairPowerSet_inter_pairPowerSet_le_of_ncard_le_two`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_inter_pairPowerSet_le_of_ne_neg`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_inter_pairPowerSet_le_general`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_inter_pairPowerSet_le_of_eq`:
  piecewise upper bounds on `|S(i₁, j₁) ∩ S(i₂, j₂)|`.

## Source correspondence

* Section 2, `\label{lem4}` (`L351–360`): `one_notMem_pairPowerSet_of_neg_mem`,
  `ncard_pairPowerSet_ge`, `ncard_pairPowerSet_ge_of_ne_neg`, `ncard_pairPowerSet_eq_of_sub_le`,
  `ncard_pairPowerSet_eq_of_psi_eq_zero`, `ncard_pairPowerSet_eq_of_coprime`,
  `ncard_pairPowerSet_eq_of_coprime_ne_neg`, `ncard_pairPowerSet_eq_of_ncard_le_two`,
  `ncard_pairPowerSet_ge_of_eq_succ`, `ncard_pairPowerSet_ge_of_eq_succ_of_ncard_le_two`,
  `ncard_pairPowerSet_ge_of_eq_succ_of_even_sum`.
* Section 2, `\label{lemma-new1}` (`L391–396`): `ncard_pairPowerSet_inter_powerSet`,
  `ncard_pairPowerSet_inter_powerSet_le` (counterexample `counterexample_lemma_2_11` in
  `ErrataWitnesses.lean`).
* Section 2, `\label{lem3}` (`L406–415`): `ncard_pairPowerSet_inter_pairPowerSet_le`,
  `ncard_pairPowerSet_inter_pairPowerSet_le_of_ncard_le_two`,
  `ncard_pairPowerSet_inter_pairPowerSet_le_of_ne_neg`,
  `ncard_pairPowerSet_inter_pairPowerSet_le_general`,
  `ncard_pairPowerSet_inter_pairPowerSet_le_of_eq`.

## Formalization notes

* Lemma 2.11 (`\label{lemma-new1}`, `L391–404`): for `ℓ - i ≥ k₁ + k₂ + 1`, the proof equates
  `g₁^{ℓ - i} = g₂^j` solutions (`g₁ ≠ g₂`) with `ψ(ℓ - i, j)`, omitting diagonal solutions
  `g₁ = g₂` (`g₁^{ℓ - i - j} = 1`). See `ncard_pairPowerSet_inter_powerSet`,
  `ErrataWitnesses.lean`, and `Papers/arxiv_2505_08495/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2505_08495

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

private theorem neg_mem_puncturedIcc_left {k₁ k₂ : ℕ} {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ)) :
    -i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
  rw [mem_puncturedIcc] at hi ⊢; omega

namespace IsBallTilingSet

section CommGroup

attribute [local instance] Classical.propDecidable

variable {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-! #### Lemma 2.10 -/

/-- `1 ∉ S(i, j)` for all `i ∈ [-k₁, k₂]^*` and `j ∈ [-k₂, k₁]^*`. -/
theorem one_notMem_pairPowerSet_of_neg_mem (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) : (1 : G) ∉ pairPowerSet T i j := by
  rintro ⟨g, hg, h', hh', hne, heq⟩
  have hni := neg_mem_puncturedIcc_left hi
  have heq' : g ^ (-i) = h' ^ j := by
    calc g ^ (-i) = (g ^ i)⁻¹ * (g ^ i * h' ^ j) := by rw [heq, mul_one, zpow_neg]
      _ = h' ^ j := inv_mul_cancel_left _ _
  by_cases hnij : -i = j
  · exact hne (h.injOn_zpow hni hg hh' (by dsimp only; rw [← hnij] at heq'; exact heq'))
  · exact Set.disjoint_left.mp (h.disjoint_powerSet hni hj hnij) ⟨g, hg, rfl⟩ ⟨h', hh', heq'.symm⟩

private theorem pairPowerSet_collision_split (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    {a b c d : G} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hab : a ≠ b) (hcd : c ≠ d) (heq : a ^ i * b ^ j = c ^ i * d ^ j) :
    (a = c ∧ b = d) ∨ (c = b ∧ a ≠ d ∧ b ^ (j - i) = a ^ (-i) * d ^ j) ∨
      (a = d ∧ c ≠ b ∧ d ^ (j - i) = c ^ (-i) * b ^ j) ∨
      (c = b ∧ a = d ∧ a ^ (j - i) = b ^ (j - i)) := by
  have hni := neg_mem_puncturedIcc_left hi
  have heq' : c ^ (-i) * b ^ j = a ^ (-i) * d ^ j := by
    calc c ^ (-i) * b ^ j
        = c ^ (-i) * (a ^ (-i) * (a ^ i * b ^ j)) := by congr 1; rw [zpow_neg, inv_mul_cancel_left]
      _ = a ^ (-i) * d ^ j := by rw [heq, mul_left_comm (a ^ (-i)), zpow_neg, inv_mul_cancel_left]
  by_cases hcb : c = b
  · by_cases had : a = d
    · refine Or.inr (Or.inr (Or.inr ⟨hcb, had, ?_⟩))
      subst hcb; subst had
      calc a ^ (j - i) = a ^ (-i) * a ^ j := by rw [zpow_sub, ← zpow_neg, mul_comm]
        _ = c ^ (-i) * c ^ j := heq'.symm
        _ = c ^ (j - i) := by rw [zpow_sub, ← zpow_neg, mul_comm]
    · refine Or.inr (Or.inl ⟨hcb, had, ?_⟩)
      rw [zpow_sub, ← zpow_neg, mul_comm]; subst hcb; exact heq'
  · by_cases had : a = d
    · refine Or.inr (Or.inr (Or.inl ⟨had, hcb, ?_⟩))
      rw [zpow_sub, ← zpow_neg, mul_comm]; subst had; exact heq'.symm
    · left; by_cases hnij : -i = j
      · rcases mem_pair_or_swap_of_set_eq hcb
          (h.pairPowerSet_inj_unordered hj hc hb ha hd hcb had (by simpa [hnij] using heq')) with
          hp | hp
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hp; exact ⟨h1.symm, h2⟩
        · exact absurd (Prod.mk.inj hp).2.symm hab
      · exact (h.pairPowerSet_inj_of_ne hni hj hnij hc hb ha hd hcb had heq').imp Eq.symm id

private theorem edge_finset_card_eq (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    let F := h.finite_set.toFinset
    let E := (F ×ˢ (F ×ˢ F)).filter fun q : G × G × G ↦
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ^ (j - i) = q.1 ^ (-i) * q.2.2 ^ j
    E.card = (if -i = j then 2 else 1) * psi T (j - i) (-i) j := by
  intro F E
  have memT : ∀ {x}, x ∈ F → x ∈ T := (Set.Finite.mem_toFinset h.finite_set).mp
  have toF : ∀ {x}, x ∈ T → x ∈ F := (Set.Finite.mem_toFinset h.finite_set).mpr
  have hni := neg_mem_puncturedIcc_left hi
  let W := F.filter fun g : G ↦ g ^ (j - i) ∈ pairPowerSet T (-i) j
  have hfib : ∀ g ∈ W, (E.filter fun q : G × G × G ↦ q.2.1 = g).card =
      if -i = j then 2 else 1 := by
    intro g hgW; obtain ⟨hgF, hmemW⟩ := Finset.mem_filter.mp hgW
    obtain ⟨a, ha, b, hb, hab, hmul⟩ := mem_pairPowerSet.mp hmemW
    have hga : g ≠ a := by
      rintro rfl; have hmul' := hmul; refine hab (h.injOn_zpow hj ha hb ?_)
      have h1 : g ^ i * (g ^ (-i) * b ^ j) = g ^ i * g ^ (j - i) := congr_arg (g ^ i * ·) hmul'
      rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, ← zpow_add,
        add_sub_cancel] at h1
      dsimp only; exact h1.symm
    have hgb : g ≠ b := by
      rintro rfl; have hmul' := hmul; refine hab (h.injOn_zpow hni hb ha ?_).symm
      have h1 : a ^ (-i) * g ^ j * g ^ (-j) = g ^ (j - i) * g ^ (-j) :=
        congr_arg (· * g ^ (-j)) hmul'
      conv_lhs at h1 => rw [mul_assoc, zpow_neg g j, mul_inv_cancel, mul_one]
      conv_rhs at h1 => rw [← zpow_add, show j - i + -j = -i by omega]
      exact h1.symm
    split_ifs with hnij
    · have hset : E.filter (fun q : G × G × G ↦ q.2.1 = g) = {(a, g, b), (b, g, a)} := by
        ext ⟨x, y, z⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, E]
        refine ⟨fun ⟨⟨⟨hxF, _, hzF⟩, _, _, hxz, heq⟩, hy⟩ ↦ ?_, fun h' ↦ ?_⟩
        · subst hy; rw [← hmul, hnij] at heq
          rcases mem_pair_or_swap_of_set_eq hxz
            (h.pairPowerSet_inj_unordered hj (memT hxF) (memT hzF) ha hb hxz hab heq.symm) with
            hp | hp
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact Or.inl ⟨rfl, rfl, rfl⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact Or.inr ⟨rfl, rfl, rfl⟩
        · rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨⟨⟨toF ha, hgF, toF hb⟩, hga.symm, hgb, hab, hmul.symm⟩, rfl⟩
          · exact ⟨⟨⟨toF hb, hgF, toF ha⟩, hgb.symm, hga, hab.symm,
              by rw [← hmul, hnij, mul_comm]⟩, rfl⟩
      rw [hset, Finset.card_pair (fun heq ↦ hab (Prod.ext_iff.mp heq).1)]
    · have hset : E.filter (fun q : G × G × G ↦ q.2.1 = g) = {(a, g, b)} := by
        ext ⟨x, y, z⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq, E]
        refine ⟨fun ⟨⟨⟨hxF, _, hzF⟩, _, _, hxz, heq⟩, hy⟩ ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦
          ⟨⟨⟨toF ha, hgF, toF hb⟩, hga.symm, hgb, hab, hmul.symm⟩, rfl⟩⟩
        subst hy; rw [← hmul] at heq
        obtain ⟨rfl, rfl⟩ :=
          h.pairPowerSet_inj_of_ne hni hj hnij (memT hxF) (memT hzF) ha hb hxz hab heq.symm
        exact ⟨rfl, rfl, rfl⟩
      rw [hset, Finset.card_singleton]
  have hmaps : ∀ q ∈ E, q.2.1 ∈ W := fun ⟨a, g, b⟩ hq ↦ by
    dsimp only [E] at hq; obtain ⟨hqF, _, _, hab, hmul⟩ := Finset.mem_filter.mp hq
    have haF : a ∈ F := (Finset.mem_product.mp hqF).1
    have hgbF := Finset.mem_product.mp (Finset.mem_product.mp hqF).2
    exact Finset.mem_filter.mpr ⟨hgbF.1, a, memT haF, b, memT hgbF.2, hab, hmul.symm⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm]
  dsimp only [W]; rw [card_filter_eq_ncard h.finite_set, psi_def]

private theorem pairFinset_card_eq (h : IsBallTilingSet k₁ k₂ T) :
    ((h.finite_set.toFinset ×ˢ h.finite_set.toFinset).filter fun p : G × G ↦ p.1 ≠ p.2).card =
      T.ncard ^ 2 - T.ncard := by
  let F := h.finite_set.toFinset
  have hFcard : F.card = T.ncard := by rw [← Set.ncard_coe_finset]; simp [F]
  have hdisj : (F : Set G).PairwiseDisjoint (fun a ↦ (F.erase a).image fun b ↦ (a, b)) := by
    intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro _ ha₁ ha₂
    obtain ⟨_, _, hp₁⟩ := Finset.mem_image.mp ha₁; obtain ⟨_, _, hp₂⟩ := Finset.mem_image.mp ha₂
    exact hne (congr_arg Prod.fst (hp₁.trans hp₂.symm))
  have heq : (F ×ˢ F).filter (fun p : G × G ↦ p.1 ≠ p.2) =
      F.biUnion (fun a ↦ (F.erase a).image fun b ↦ (a, b)) := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, ⟨hab.symm, hb⟩, rfl, rfl⟩,
      fun ⟨_, ha, b', ⟨hb'a, hb'⟩, h1, h2⟩ ↦ ⟨⟨h1 ▸ ha, h2 ▸ hb'⟩, h1 ▸ h2 ▸ hb'a.symm⟩⟩
  rw [heq, Finset.card_biUnion hdisj]
  have himg : ∀ a ∈ F, ((F.erase a).image fun b ↦ (a, b)).card = T.ncard - 1 := fun a ha ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_erase_of_mem ha, hFcard]
  rw [Finset.sum_congr rfl himg, Finset.sum_const, hFcard, smul_eq_mul]
  rcases T.ncard with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]; rw [sq, Nat.mul_succ]; exact (Nat.add_sub_cancel _ _).symm

private theorem pairPowerSet_ncard_eq_image_card (h : IsBallTilingSet k₁ k₂ T) (i j : ℤ) :
    (pairPowerSet T i j).ncard =
      (((h.finite_set.toFinset ×ˢ h.finite_set.toFinset).filter fun p : G × G ↦ p.1 ≠ p.2).image
        fun p : G × G ↦ p.1 ^ i * p.2 ^ j).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_image]; congr 1; ext x
  simp only [mem_pairPowerSet, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Set.Finite.mem_toFinset]
  exact ⟨fun ⟨a, ha, b, hb, hab, hmul⟩ ↦ ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, hmul⟩,
    fun ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, hmul⟩ ↦ ⟨a, ha, b, hb, hab, hmul⟩⟩

private theorem edge_sub_fiber_card_eq (h : IsBallTilingSet k₁ k₂ T) (i j : ℤ) :
    let F := h.finite_set.toFinset
    let P := (F ×ˢ F).filter (fun p : G × G ↦ p.1 ≠ p.2)
    let f : G × G → G := fun p ↦ p.1 ^ i * p.2 ^ j
    let E := (F ×ˢ (F ×ˢ F)).filter fun q : G × G × G ↦
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ^ (j - i) = q.1 ^ (-i) * q.2.2 ^ j
    ∀ y ∈ P.image f,
      (E.filter (fun q ↦ f (q.1, q.2.1) = y)).card =
        (((P.filter (fun p ↦ f p = y)) ×ˢ (P.filter (fun p ↦ f p = y))).filter
          fun pq : (G × G) × (G × G) ↦ pq.1.2 = pq.2.1 ∧ pq.1.1 ≠ pq.2.2).card := by
  intro F P f E y _
  refine Finset.card_bij (fun q _ ↦ ((q.1, q.2.1), (q.2.1, q.2.2))) ?_ ?_ ?_
  · intro ⟨a, g, b⟩ hq
    obtain ⟨hqE, hfy⟩ := Finset.mem_filter.mp hq; dsimp only [E] at hqE
    obtain ⟨hqF, hag, hgb, hab, hmul⟩ := Finset.mem_filter.mp hqE
    obtain ⟨haF, hgbF⟩ := Finset.mem_product.mp hqF
    obtain ⟨hgF, hbF⟩ := Finset.mem_product.mp hgbF
    have hfgb : f (g, b) = y := by
      rw [← hfy]; dsimp [f]
      calc g ^ i * b ^ j = g ^ i * (g ^ (j - i) * a ^ i) := by
            rw [hmul, mul_comm (a ^ (-i)), mul_assoc, zpow_neg, inv_mul_cancel, mul_one]
        _ = a ^ i * g ^ j := by rw [← mul_assoc, ← zpow_add, add_sub_cancel, mul_comm]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haF, hgF⟩, hag⟩, hfy⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hgF, hbF⟩, hgb⟩,
         hfgb⟩⟩, rfl, hab⟩
  · intro ⟨a₁, g₁, b₁⟩ _ ⟨a₂, g₂, b₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩; rfl
  · intro ⟨⟨a, g₁⟩, ⟨g₂, b⟩⟩ hpq
    obtain ⟨hpqP, hg12, hab⟩ := Finset.mem_filter.mp hpq; dsimp only at hg12 hab; subst hg12
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hpqP
    obtain ⟨hp₁P, hfy₁⟩ := Finset.mem_filter.mp hp₁; obtain ⟨hp₂P, hfy₂⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨haF, hgF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁P).1
    obtain ⟨_, hbF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂P).1
    have hmul : g₁ ^ (j - i) = a ^ (-i) * b ^ j := by
      have hfeq : f (a, g₁) = f (g₁, b) := hfy₁.trans hfy₂.symm; dsimp [f] at hfeq
      calc g₁ ^ (j - i) = g₁ ^ (-i) * (a ^ (-i) * (a ^ i * g₁ ^ j)) := by
            rw [zpow_sub, ← zpow_neg, mul_comm]; congr 1; rw [zpow_neg, inv_mul_cancel_left]
        _ = a ^ (-i) * b ^ j := by
            rw [hfeq, mul_left_comm (a ^ (-i)), zpow_neg, inv_mul_cancel_left]
    exact ⟨(a, g₁, b), ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haF, Finset.mem_product.mpr ⟨hgF, hbF⟩⟩,
        (Finset.mem_filter.mp hp₁P).2, (Finset.mem_filter.mp hp₂P).2, hab, hmul⟩, hfy₁⟩, rfl⟩⟩

private theorem fiber_out_in_inj (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (y : G) :
    let F := h.finite_set.toFinset
    let P := (F ×ˢ F).filter (fun p : G × G ↦ p.1 ≠ p.2)
    let f : G × G → G := fun p ↦ p.1 ^ i * p.2 ^ j
    let Py := P.filter (fun p ↦ f p = y)
    let Ey := (Py ×ˢ Py).filter fun pq : (G × G) × (G × G) ↦ pq.1.2 = pq.2.1 ∧ pq.1.1 ≠ pq.2.2
    (∀ pq₁ ∈ Ey, ∀ pq₂ ∈ Ey, pq₁.1 = pq₂.1 → pq₁ = pq₂) ∧
      (∀ pq₁ ∈ Ey, ∀ pq₂ ∈ Ey, pq₁.2 = pq₂.2 → pq₁ = pq₂) := by
  intro F P f Py Ey
  have memT : ∀ {x}, x ∈ F → x ∈ T := (Set.Finite.mem_toFinset h.finite_set).mp
  have hni := neg_mem_puncturedIcc_left hi
  refine ⟨fun pq₁ hpq₁ pq₂ hpq₂ heq1 ↦ ?_, fun pq₁ hpq₁ pq₂ hpq₂ heq2 ↦ ?_⟩
  · dsimp only [Ey] at hpq₁ hpq₂
    obtain ⟨hpq₁', h12, _⟩ := Finset.mem_filter.mp hpq₁
    obtain ⟨hpq₂', h22, _⟩ := Finset.mem_filter.mp hpq₂
    obtain ⟨_, hq₁⟩ := Finset.mem_product.mp hpq₁'; obtain ⟨_, hq₂⟩ := Finset.mem_product.mp hpq₂'
    have hq1_1 : pq₁.2.1 = pq₂.2.1 := by rw [← h12, ← h22, heq1]
    have hfeq : f pq₁.2 = f pq₂.2 :=
      (Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm
    dsimp [f] at hfeq; rw [hq1_1] at hfeq
    exact Prod.ext heq1 (Prod.ext hq1_1 (h.injOn_zpow hj
      (memT (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).2)
      (memT (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).2)
      (mul_left_cancel hfeq)))
  · dsimp only [Ey] at hpq₁ hpq₂
    obtain ⟨hpq₁', h12, _⟩ := Finset.mem_filter.mp hpq₁
    obtain ⟨hpq₂', h22, _⟩ := Finset.mem_filter.mp hpq₂
    obtain ⟨hp₁, _⟩ := Finset.mem_product.mp hpq₁'; obtain ⟨hp₂, _⟩ := Finset.mem_product.mp hpq₂'
    have hp1_2 : pq₁.1.2 = pq₂.1.2 := by rw [h12, h22, heq2]
    have hfeq : f pq₁.1 = f pq₂.1 :=
      (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm
    dsimp [f] at hfeq; rw [hp1_2] at hfeq
    exact Prod.ext (Prod.ext (h.injOn_zpow hni
      (memT (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1)
      (memT (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).1)
      (by dsimp only; rw [zpow_neg, zpow_neg]; exact congr_arg Inv.inv (mul_right_cancel hfeq)))
      hp1_2) heq2

private theorem pairPowerSet_card_bounds (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    ((pairPowerSet T i j).ncard + ((maxFiberCard T (j - i) - 1) * T.ncard) / 2 +
      (if -i = j then 2 else 1) * psi T (j - i) (-i) j ≥ T.ncard ^ 2 - T.ncard) ∧
    ((∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ^ (j - i) ≠ b ^ (j - i)) →
     (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → c ≠ a →
       ¬(a ^ i * b ^ j = b ^ i * c ^ j ∧ b ^ i * c ^ j = c ^ i * a ^ j)) →
     (pairPowerSet T i j).ncard =
       T.ncard ^ 2 - T.ncard - (if -i = j then 2 else 1) * psi T (j - i) (-i) j) := by
  let m : ℤ := j - i; let F := h.finite_set.toFinset
  have hFcard : F.card = T.ncard := by rw [← Set.ncard_coe_finset]; simp [F]
  have memT : ∀ {x}, x ∈ F → x ∈ T := (Set.Finite.mem_toFinset h.finite_set).mp
  let P := (F ×ˢ F).filter (fun p : G × G ↦ p.1 ≠ p.2)
  let f : G × G → G := fun p ↦ p.1 ^ i * p.2 ^ j
  let E := (F ×ˢ (F ×ˢ F)).filter fun q : G × G × G ↦
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ^ m = q.1 ^ (-i) * q.2.2 ^ j
  let Psame := P.filter (fun p : G × G ↦ p.1 ^ m = p.2 ^ m)
  have hE : E.card = (if -i = j then 2 else 1) * psi T m (-i) j := edge_finset_card_eq h hi hj
  have hP : P.card = T.ncard ^ 2 - T.ncard := pairFinset_card_eq h
  have hS : (pairPowerSet T i j).ncard = (P.image f).card := pairPowerSet_ncard_eq_image_card h i j
  have hfib_sum : P.card = ∑ y ∈ P.image f, (P.filter (fun p ↦ f p = y)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp ↦ Finset.mem_image_of_mem f hp)
  have hE_sum : E.card = ∑ y ∈ P.image f, (E.filter (fun q ↦ f (q.1, q.2.1) = y)).card :=
    Finset.card_eq_sum_card_fiberwise fun q hq ↦ by
      dsimp only [E] at hq; obtain ⟨hqF, hag, _⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hqF).1,
          (Finset.mem_product.mp (Finset.mem_product.mp hqF).2).1⟩, hag⟩)
  constructor
  · have hPsame_bound : Psame.card ≤ (maxFiberCard T m - 1) * T.ncard := by
      have hsub : Psame ⊆ F.biUnion fun a ↦
          ((F.erase a).filter (fun b ↦ a ^ m = b ^ m)).image fun b ↦ (a, b) := by
        intro ⟨a, b⟩ hp; obtain ⟨hpP, habm⟩ := Finset.mem_filter.mp hp
        obtain ⟨haF, hbF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpP).1
        exact Finset.mem_biUnion.mpr ⟨a, haF, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hpP).2.symm, hbF⟩, habm⟩, rfl⟩⟩
      calc Psame.card
          ≤ ∑ a ∈ F, (((F.erase a).filter (fun b ↦ a ^ m = b ^ m)).image fun b ↦ (a, b)).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ F, (maxFiberCard T m - 1) := Finset.sum_le_sum fun a haF ↦ by
            rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ (Prod.ext_iff.mp h').2)]
            let S₁ := (F.erase a).filter (fun b ↦ a ^ m = b ^ m)
            have hins : insert a S₁ ⊆ F.filter (fun b ↦ a ^ m = b ^ m) := fun b hb ↦ by
              simp only [S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase] at hb ⊢
              rcases hb with rfl | ⟨⟨_, hbF⟩, hab⟩ <;> [exact ⟨haF, rfl⟩; exact ⟨hbF, hab⟩]
            have hle_max : (F.filter (fun b ↦ a ^ m = b ^ m)).card ≤ maxFiberCard T m := by
              rw [card_filter_eq_ncard h.finite_set]
              exact fiber_ncard_le_maxFiberCard h.finite_set m (memT haF)
            have hci : (insert a S₁).card = S₁.card + 1 :=
              Finset.card_insert_of_notMem (by simp [S₁])
            have hle_ins := Finset.card_le_card hins
            change S₁.card ≤ maxFiberCard T m - 1; omega
        _ = (maxFiberCard T m - 1) * T.ncard := by
            rw [Finset.sum_const, hFcard, smul_eq_mul, mul_comm]
    have hPsame_sum : Psame.card = ∑ y ∈ P.image f, (Psame.filter (fun p ↦ f p = y)).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp ↦
        Finset.mem_image_of_mem f (Finset.mem_filter.mp hp).1
    have hfib_ineq : ∀ y ∈ P.image f, (P.filter (fun p ↦ f p = y)).card ≤
        1 + (E.filter (fun q ↦ f (q.1, q.2.1) = y)).card +
          (Psame.filter (fun p ↦ f p = y)).card / 2 := by
      intro y hy; rw [edge_sub_fiber_card_eq h i j y hy]
      obtain ⟨p₀, hp₀P, rfl⟩ := Finset.mem_image.mp hy
      let Py := P.filter (fun p ↦ f p = f p₀); let Sy := Psame.filter (fun p ↦ f p = f p₀)
      let Ey := (Py ×ˢ Py).filter fun pq : (G × G) × (G × G) ↦ pq.1.2 = pq.2.1 ∧ pq.1.1 ≠ pq.2.2
      change Py.card ≤ 1 + Ey.card + Sy.card / 2
      have hSy_eq : Sy = Py.filter (fun p ↦ p.1 ^ m = p.2 ^ m) := by
        ext p; simp only [Sy, Py, Psame, Finset.mem_filter]; tauto
      have hadj : ∀ p ∈ Py, ∀ q ∈ Py, p ≠ q →
          (p.1 = q.2 ∧ p.2 = q.1) ∨ (p, q) ∈ Ey ∨ (q, p) ∈ Ey := by
        intro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
        obtain ⟨hpP, hfp⟩ := Finset.mem_filter.mp hp; obtain ⟨hqP, hfq⟩ := Finset.mem_filter.mp hq
        obtain ⟨haF, hbF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpP).1
        obtain ⟨hcF, hdF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqP).1
        rcases pairPowerSet_collision_split h hi hj (memT haF) (memT hbF) (memT hcF) (memT hdF)
          (Finset.mem_filter.mp hpP).2 (Finset.mem_filter.mp hqP).2 (hfp.trans hfq.symm) with
          ⟨h1, h2⟩ | ⟨h1, had, _⟩ | ⟨h1, hcb, _⟩ | ⟨h1, h2, _⟩
        · exact absurd (Prod.ext h1 h2) hpq
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1.symm, had⟩))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hq, hp⟩, h1.symm, hcb⟩))
        · exact Or.inl ⟨h2, h1.symm⟩
      have hswap_iff : ∀ p ∈ Py, (p.2, p.1) ∈ Py ↔ p ∈ Sy := by
        intro ⟨a, b⟩ hp; obtain ⟨hpP, hfp⟩ := Finset.mem_filter.mp hp
        obtain ⟨haF, hbF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpP).1
        have hab := (Finset.mem_filter.mp hpP).2
        refine ⟨fun hswap ↦ ?_, fun hmem ↦ ?_⟩
        · rw [hSy_eq]; refine Finset.mem_filter.mpr ⟨hp, ?_⟩
          rcases pairPowerSet_collision_split h hi hj (memT haF) (memT hbF) (memT hbF) (memT haF)
            hab hab.symm (hfp.trans (Finset.mem_filter.mp hswap).2.symm) with
            ⟨h1, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, _, hm⟩
          · exact absurd h1 hab
          · exact absurd rfl hne
          · exact absurd rfl hne
          · exact hm
        · have hmem' : (a, b) ∈ {p ∈ Py | p.1 ^ m = p.2 ^ m} := hSy_eq ▸ hmem
          have habm : a ^ m = b ^ m := (Finset.mem_filter.mp hmem').2
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbF, haF⟩, hab.symm⟩, ?_⟩
          rw [← hfp]; dsimp [f]; have h1 : j = i + m := by dsimp [m]; omega
          calc b ^ i * a ^ j = b ^ i * (a ^ i * b ^ m) := by rw [h1, zpow_add, habm]
            _ = a ^ i * b ^ j := by rw [h1, zpow_add, mul_left_comm]
      let orb : G × G → Finset G := fun p ↦ {p.1, p.2}; let U := Py.image orb
      have hPy_eq : Py.card = U.card + Sy.card / 2 := by
        have hsumP := Finset.card_eq_sum_card_fiberwise (f := orb)
          (s := Py) (t := U) fun p hp ↦ Finset.mem_image_of_mem orb hp
        have hsumS := Finset.card_eq_sum_card_fiberwise (f := orb)
          (s := Sy) (t := U) fun p hp ↦
            Finset.mem_image_of_mem orb (Finset.mem_filter.mp (hSy_eq ▸ hp)).1
        have horb_2 : ∀ u ∈ U, 2 * (Py.filter (fun p ↦ orb p = u)).card =
            2 + (Sy.filter (fun p ↦ orb p = u)).card := by
          intro u hu; obtain ⟨⟨a, b⟩, habPy, rfl⟩ := Finset.mem_image.mp hu
          have hab : a ≠ b := (Finset.mem_filter.mp (Finset.mem_filter.mp habPy).1).2
          have hsub_pair : ∀ Q : Finset (G × G), Q ⊆ Py →
              Q.filter (fun p ↦ orb p = ({a, b} : Finset G)) ⊆ {(a, b), (b, a)} := by
            intro Q hQP ⟨c, d⟩ hcd; obtain ⟨hcdQ, hpair⟩ := Finset.mem_filter.mp hcd
            have hcd : c ≠ d := (Finset.mem_filter.mp (Finset.mem_filter.mp (hQP hcdQ)).1).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact mem_pair_or_swap_of_set_eq hcd
              (by simpa [orb] using congr_arg (fun s : Finset G ↦ (s : Set G)) hpair)
          by_cases hba : (b, a) ∈ Py
          · have hP2 : Py.filter (fun p ↦ orb p = ({a, b} : Finset G)) = {(a, b), (b, a)} :=
              Finset.Subset.antisymm (hsub_pair Py (Finset.Subset.refl _)) (fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨habPy, rfl⟩
                · exact Finset.mem_filter.mpr ⟨hba, Finset.pair_comm b a⟩)
            have hS2 : Sy.filter (fun p ↦ orb p = ({a, b} : Finset G)) = {(a, b), (b, a)} :=
              Finset.Subset.antisymm
                (hsub_pair Sy fun _ hx ↦ (Finset.mem_filter.mp (hSy_eq ▸ hx)).1) (fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨(hswap_iff (a, b) habPy).mp hba, rfl⟩
                · exact Finset.mem_filter.mpr
                    ⟨(hswap_iff (b, a) hba).mp habPy, Finset.pair_comm b a⟩)
            rw [hP2, hS2, Finset.card_pair (fun heq ↦ hab (congr_arg Prod.fst heq))]
          · have hP1 : Py.filter (fun p ↦ orb p = ({a, b} : Finset G)) = {(a, b)} :=
              Finset.Subset.antisymm (fun x hx ↦ by
                have hm := hsub_pair Py (Finset.Subset.refl _) hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                rcases hm with rfl | rfl
                · rfl
                · exact False.elim (hba (Finset.mem_filter.mp hx).1))
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨habPy, rfl⟩))
            have hS0 : Sy.filter (fun p ↦ orb p = ({a, b} : Finset G)) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun x hx ↦ by
                have hxP : x ∈ Py.filter (fun p ↦ orb p = ({a, b} : Finset G)) :=
                  Finset.mem_filter.mpr
                    ⟨(Finset.mem_filter.mp (hSy_eq ▸ (Finset.mem_filter.mp hx).1)).1,
                     (Finset.mem_filter.mp hx).2⟩
                rw [hP1, Finset.mem_singleton] at hxP; subst hxP
                exact hba ((hswap_iff (a, b) habPy).mpr (Finset.mem_filter.mp hx).1)
            rw [hP1, hS0, Finset.card_singleton, Finset.card_empty]
        have h2 : 2 * Py.card = 2 * U.card + Sy.card := by
          rw [hsumP, hsumS, Finset.mul_sum, Finset.sum_congr rfl horb_2, Finset.sum_add_distrib,
            Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      let φ : (G × G) × (G × G) → Finset (Finset G) := fun pq ↦ {orb pq.1, orb pq.2}
      have hK : U.powersetCard 2 ⊆ Ey.image φ := by
        intro e he; obtain ⟨heU, he2⟩ := Finset.mem_powersetCard.mp he
        obtain ⟨u₁, u₂, hu12, rfl⟩ := Finset.card_eq_two.mp he2
        obtain ⟨p, hpPy, hp_orb⟩ := Finset.mem_image.mp (heU (Finset.mem_insert_self _ _))
        obtain ⟨q, hqPy, hq_orb⟩ :=
          Finset.mem_image.mp (heU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rw [← hp_orb, ← hq_orb] at hu12 ⊢
        have hpq : p ≠ q := fun hpq ↦ hu12 (congr_arg orb hpq)
        have hnswap : ¬(p.1 = q.2 ∧ p.2 = q.1) := fun ⟨h1, h2⟩ ↦
          hu12 (by dsimp [orb]; rw [h1, h2, Finset.pair_comm])
        rcases hadj p hpPy q hqPy hpq with hsw | hepq | heqp
        · exact absurd hsw hnswap
        · exact Finset.mem_image.mpr ⟨(p, q), hepq, rfl⟩
        · exact Finset.mem_image.mpr ⟨(q, p), heqp, Finset.pair_comm _ _⟩
      have hchoose : U.card.choose 2 ≤ Ey.card :=
        (Finset.card_powersetCard 2 U).symm ▸ (Finset.card_le_card hK).trans Finset.card_image_le
      have hU_le : U.card ≤ 1 + Ey.card := by
        generalize U.card = k at hchoose ⊢; rcases k with _ | _ | n <;> [omega; omega; skip]
        rw [Nat.choose_two_right] at hchoose
        have : 2 * (n + 1) ≤ (n + 1 + 1) * (n + 1 + 1 - 1) :=
          Nat.mul_le_mul_right (n + 1) (by omega : 2 ≤ n + 1 + 1)
        omega
      omega
    have hsum : P.card ≤ (P.image f).card + E.card + Psame.card / 2 := by
      rw [hfib_sum, hE_sum]
      have h1 := Finset.sum_le_sum fun y hy ↦ hfib_ineq y hy
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        smul_eq_mul, mul_one] at h1
      have hdiv : ∑ y ∈ P.image f, (Psame.filter (fun p ↦ f p = y)).card / 2 ≤ Psame.card / 2 :=
        (sum_div_two_le _ _).trans_eq (by rw [← hPsame_sum])
      omega
    have hdiv2 := Nat.div_le_div_right (c := 2) hPsame_bound
    dsimp only [m] at hE hdiv2; omega
  · intro hself hcyc
    have heq_fib : ∀ y ∈ P.image f,
        (P.filter (fun p ↦ f p = y)).card - 1 = (E.filter (fun q ↦ f (q.1, q.2.1) = y)).card := by
      intro y hy; rw [edge_sub_fiber_card_eq h i j y hy]
      obtain ⟨p₀, hp₀P, rfl⟩ := Finset.mem_image.mp hy
      let Py := P.filter (fun p ↦ f p = f p₀)
      let Ey := (Py ×ˢ Py).filter fun pq : (G × G) × (G × G) ↦ pq.1.2 = pq.2.1 ∧ pq.1.1 ≠ pq.2.2
      change Py.card - 1 = Ey.card
      have hp₀ : p₀ ∈ Py := Finset.mem_filter.mpr ⟨hp₀P, rfl⟩
      have hadj : ∀ p ∈ Py, ∀ q ∈ Py, p ≠ q → (p, q) ∈ Ey ∨ (q, p) ∈ Ey := by
        intro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
        obtain ⟨hpP, hfp⟩ := Finset.mem_filter.mp hp; obtain ⟨hqP, hfq⟩ := Finset.mem_filter.mp hq
        obtain ⟨haF, hbF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpP).1
        obtain ⟨hcF, hdF⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqP).1
        rcases pairPowerSet_collision_split h hi hj (memT haF) (memT hbF) (memT hcF) (memT hdF)
          (Finset.mem_filter.mp hpP).2 (Finset.mem_filter.mp hqP).2 (hfp.trans hfq.symm) with
          ⟨h1, h2⟩ | ⟨h1, had, _⟩ | ⟨h1, hcb, _⟩ | ⟨_, _, hself'⟩
        · exact absurd (Prod.ext h1 h2) hpq
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1.symm, had⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, h1.symm, hcb⟩)
        · exact absurd hself' (hself a (memT haF) b (memT hbF) (Finset.mem_filter.mp hpP).2)
      obtain ⟨he_inj_out, he_inj_in⟩ := fiber_out_in_inj h hi hj (f p₀)
      have hnot3 : Py.card ≤ 2 := by
        by_contra hgt2; push Not at hgt2
        obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < Py.card)
        obtain ⟨p₃, hp₃e, hp32⟩ := Finset.exists_mem_ne
          (by rw [Finset.card_erase_of_mem hp₁]; omega : 2 ≤ (Py.erase p₁).card) p₂
        obtain ⟨hp31, hp₃⟩ := Finset.mem_erase.mp hp₃e
        have hcycle3 : ∀ u v w : G × G, u ∈ Py → v ∈ Py → w ∈ Py →
            (u, v) ∈ Ey → (v, w) ∈ Ey → (w, u) ∈ Ey → False := by
          intro u v w hu hv hw huv hvw hwu
          have h1 : u.2 = v.1 := (Finset.mem_filter.mp huv).2.1
          have h2 : v.2 = w.1 := (Finset.mem_filter.mp hvw).2.1
          have h3 : w.2 = u.1 := (Finset.mem_filter.mp hwu).2.1
          have huP := (Finset.mem_filter.mp hu).1; have hvP := (Finset.mem_filter.mp hv).1
          have hwP := (Finset.mem_filter.mp hw).1
          have hfuv := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
          have hfvw := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
          dsimp [f] at hfuv hfvw; rw [h1, h2] at hfuv; rw [h2, h3] at hfvw
          exact hcyc u.1 (memT (Finset.mem_product.mp (Finset.mem_filter.mp huP).1).1)
            v.1 (memT (Finset.mem_product.mp (Finset.mem_filter.mp hvP).1).1)
            w.1 (memT (Finset.mem_product.mp (Finset.mem_filter.mp hwP).1).1)
            (by rw [← h1]; exact (Finset.mem_filter.mp huP).2)
            (by rw [← h2]; exact (Finset.mem_filter.mp hvP).2)
            (by rw [← h3]; exact (Finset.mem_filter.mp hwP).2) ⟨hfuv, hfvw⟩
        rcases hadj p₁ hp₁ p₂ hp₂ hp12 with he12 | he21
        · rcases hadj p₂ hp₂ p₃ hp₃ hp32.symm with he23 | he32
          · rcases hadj p₃ hp₃ p₁ hp₁ hp31 with he31 | he13
            · exact hcycle3 p₁ p₂ p₃ hp₁ hp₂ hp₃ he12 he23 he31
            · exact hp32 (congr_arg Prod.snd (he_inj_out _ he12 _ he13 rfl)).symm
          · exact hp31 (congr_arg Prod.fst (he_inj_in _ he12 _ he32 rfl)).symm
        · rcases hadj p₁ hp₁ p₃ hp₃ hp31.symm with he13 | he31
          · rcases hadj p₃ hp₃ p₂ hp₂ hp32 with he32 | he23
            · exact hcycle3 p₂ p₁ p₃ hp₂ hp₁ hp₃ he21 he13 he32
            · exact hp31 (congr_arg Prod.snd (he_inj_out _ he21 _ he23 rfl)).symm
          · exact hp32 (congr_arg Prod.fst (he_inj_in _ he21 _ he31 rfl)).symm
      by_cases hc1 : Py.card ≤ 1
      · have hEy0 : Ey.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun pq h ↦ by
            obtain ⟨hpqP, h12, h1122⟩ := Finset.mem_filter.mp h
            obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hpqP
            have heq12 := Finset.card_le_one.mp hc1 pq.1 hp₁ pq.2 hp₂
            exact h1122
              ((congr_arg Prod.fst heq12).trans (h12.symm.trans (congr_arg Prod.snd heq12))))
        omega
      · obtain ⟨q₀, hq₀, hqp₀⟩ := Finset.exists_mem_ne (by omega : 1 < Py.card) p₀
        have hPy2 : Py = {p₀, q₀} := Finset.Subset.antisymm (fun x hx ↦ by
          by_contra hnx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
          have hsub : insert x ({p₀, q₀} : Finset (G × G)) ⊆ Py := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard3 : (insert x ({p₀, q₀} : Finset (G × G))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hnx]), Finset.card_pair hqp₀.symm]
          have := hcard3 ▸ Finset.card_le_card hsub; omega) (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        have hEy_le1 : Ey.card ≤ 1 := by
          have hsub2 : Ey ⊆ {(p₀, q₀), (q₀, p₀)} := fun ⟨u, v⟩ huv ↦ by
            obtain ⟨huvP, h12, h1122⟩ := Finset.mem_filter.mp huv
            obtain ⟨hu, hv⟩ := Finset.mem_product.mp huvP
            rw [hPy2] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
              first | exact absurd h12.symm h1122 | exact Or.inl rfl | exact Or.inr rfl
          by_cases he12 : (p₀, q₀) ∈ Ey
          · exact (Finset.card_le_card fun x hx ↦ by
              rcases Finset.mem_insert.mp (hsub2 hx) with rfl | hm
              · exact Finset.mem_singleton_self _
              · rw [Finset.mem_singleton] at hm; subst hm
                exact absurd (Finset.mem_filter.mp he12).2.1.symm
                  (Finset.mem_filter.mp hx).2.2).trans (le_of_eq (Finset.card_singleton _))
          · exact (Finset.card_le_card fun x hx ↦ by
              rcases Finset.mem_insert.mp (hsub2 hx) with rfl | hm
              · exact absurd hx he12
              · exact hm).trans (le_of_eq (Finset.card_singleton _))
        rcases hadj p₀ hp₀ q₀ hq₀ hqp₀.symm with he | he <;>
          [have := Finset.card_pos.mpr ⟨_, he⟩; have := Finset.card_pos.mpr ⟨_, he⟩] <;> omega
    have hsum : P.card = (P.image f).card + E.card := by
      rw [hfib_sum, hE_sum]
      have h1 : ∑ y ∈ P.image f, (P.filter (fun p ↦ f p = y)).card =
          ∑ y ∈ P.image f, (1 + (E.filter (fun q ↦ f (q.1, q.2.1) = y)).card) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        have hpos : 1 ≤ (P.filter (fun p' ↦ f p' = f p)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        have := heq_fib (f p) hy; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    dsimp only [m] at hE; omega

private theorem zpow_cyclotomic_eq_of_three_cycle {i j : ℤ} {a b c : G}
    (h1 : a ^ i * b ^ j = b ^ i * c ^ j) (h2 : b ^ i * c ^ j = c ^ i * a ^ j) :
    a ^ (i ^ 2 - i * j + j ^ 2) = b ^ (i ^ 2 - i * j + j ^ 2) := by
  let x : G := a * b⁻¹
  let y : G := b * c⁻¹
  have hx : x ^ i = (y ^ j)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    calc x ^ i * y ^ j = (a ^ i * (b ^ i)⁻¹) * (b ^ j * (c ^ j)⁻¹) := by
          simp only [x, y, mul_zpow, inv_zpow]
      _ = (a ^ i * b ^ j) * (b ^ i * c ^ j)⁻¹ := by rw [mul_inv]; ac_rfl
      _ = 1 := by rw [h1, mul_inv_cancel]
  have hy : y ^ (i - j) = x ^ j := mul_inv_eq_one.mp <| by
    rw [zpow_sub]
    calc y ^ i * (y ^ j)⁻¹ * (x ^ j)⁻¹
        = (b ^ i * (c ^ i)⁻¹) * (b ^ j * (c ^ j)⁻¹)⁻¹ * (a ^ j * (b ^ j)⁻¹)⁻¹ := by
          simp only [x, y, mul_zpow, inv_zpow]
      _ = (b ^ i * c ^ j) * (c ^ i * a ^ j)⁻¹ * ((b ^ j)⁻¹ * b ^ j) := by
          simp only [mul_inv, inv_inv]; ac_rfl
      _ = 1 := by rw [h2, mul_inv_cancel, inv_mul_cancel, one_mul]
  have hx1 : x ^ (i ^ 2 - i * j + j ^ 2) = 1 := by
    have hexp : i ^ 2 - i * j + j ^ 2 = i * (i - j) + j * j := by ring
    rw [hexp, zpow_add, zpow_mul, hx, inv_zpow, ← zpow_mul, mul_comm j,
      zpow_mul, hy, ← zpow_mul, inv_mul_cancel]
  have hdiv : a ^ (i ^ 2 - i * j + j ^ 2) * (b ^ (i ^ 2 - i * j + j ^ 2))⁻¹ = 1 := by
    simpa only [x, mul_zpow, inv_zpow] using hx1
  exact mul_inv_eq_one.mp hdiv

/-- Unconditional lower bound `|S(i, j)| + (if -i = j then 2 else 1) * ψ(j - i, -i, j) ≥
|T|^2 - |T|` whenever `i ∈ [-k₁, k₂]^*`, `j ∈ [-k₂, k₁]^*`, and `0 < j - i ≤ k₁ + k₂` or
`gcd(|j - i|, |G|) = 1`. -/
theorem ncard_pairPowerSet_ge (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hcond : (0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) ∨
      Nat.Coprime (j - i).natAbs (Nat.card G)) :
    (pairPowerSet T i j).ncard + (if -i = j then 2 else 1) * psi T (j - i) (-i) j ≥
      T.ncard ^ 2 - T.ncard := by
  have hG : Finite G := h.finite_group
  have hinj : Set.InjOn (fun g : G ↦ g ^ (j - i)) T := fun a ha b hb heq ↦
    hcond.elim (fun ⟨_, hle⟩ ↦ injOn_zpow_of_pos_le_sum h (by omega) hle ha hb heq)
      (fun hcop ↦ eq_of_zpow_eq_of_coprime hcop heq)
  have hmax : maxFiberCard T (j - i) ≤ 1 := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨g, hg, hgeq⟩ := exists_fiber_ncard_eq_maxFiberCard h.finite_set hne (j - i)
      rw [← hgeq]
      calc {h' ∈ T | g ^ (j - i) = h' ^ (j - i)}.ncard
          ≤ ({g} : Set G).ncard :=
            Set.ncard_le_ncard (fun x hx ↦ Set.mem_singleton_iff.mpr (hinj hg hx.1 hx.2).symm)
              (Set.finite_singleton g)
        _ = 1 := Set.ncard_singleton g
  have hge := (pairPowerSet_card_bounds h hi hj).1
  rw [Nat.sub_eq_zero_of_le hmax, zero_mul, Nat.zero_div, add_zero] at hge; exact hge

private lemma zpow_ne_of_cond (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hcond : (0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) ∨
      Nat.Coprime (j - i).natAbs (Nat.card G)) :
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ^ (j - i) ≠ b ^ (j - i) := by
  have hG : Finite G := h.finite_group
  exact fun a ha b hb hab heq ↦
    hab (hcond.elim (fun ⟨_, hle⟩ ↦ injOn_zpow_of_pos_le_sum h (by omega) hle ha hb heq)
      (fun hcop ↦ eq_of_zpow_eq_of_coprime hcop heq))

/-- Exact cardinality `|S(i, j)| = |T|^2 - |T| - (if -i = j then 2 else 1) * ψ(j - i, -i, j)`
when `0 < j - i ≤ k₁ + k₂` or `gcd(|j - i|, |G|) = 1` and `gcd(|i^2 - i j + j^2|, |G|) = 1`. -/
theorem ncard_pairPowerSet_eq_of_coprime (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hcond : (0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) ∨
      Nat.Coprime (j - i).natAbs (Nat.card G))
    (hcop_cyc : Nat.Coprime (i ^ 2 - i * j + j ^ 2).natAbs (Nat.card G)) :
    (pairPowerSet T i j).ncard =
      T.ncard ^ 2 - T.ncard - (if -i = j then 2 else 1) * psi T (j - i) (-i) j := by
  have hG : Finite G := h.finite_group
  have hcyc : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → c ≠ a →
      ¬(a ^ i * b ^ j = b ^ i * c ^ j ∧ b ^ i * c ^ j = c ^ i * a ^ j) :=
    fun a _ b _ c _ hab _ _ ⟨h1, h2⟩ ↦
      hab (eq_of_zpow_eq_of_coprime hcop_cyc (zpow_cyclotomic_eq_of_three_cycle h1 h2))
  exact (pairPowerSet_card_bounds h hi hj).2 (zpow_ne_of_cond h hcond) hcyc

/-- When `ψ(j - i, -i, j) = 0` and either `0 < j - i ≤ k₁ + k₂` or `gcd(|j - i|, |G|) = 1`,
`|S(i, j)| = |T|^2 - |T|`. -/
theorem ncard_pairPowerSet_eq_of_psi_eq_zero (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hcond : (0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) ∨
      Nat.Coprime (j - i).natAbs (Nat.card G))
    (hpsi : psi T (j - i) (-i) j = 0) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard := by
  have hcyc : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → c ≠ a →
      ¬(a ^ i * b ^ j = b ^ i * c ^ j ∧ b ^ i * c ^ j = c ^ i * a ^ j) := by
    intro a ha b hb c hc _ _ hca ⟨h1, _⟩
    have hemp : {t ∈ T | t ^ (j - i) ∈ pairPowerSet T (-i) j} = ∅ :=
      (Set.ncard_eq_zero (h.finite_set.subset fun _ ht ↦ (Set.mem_sep_iff.mp ht).1)).mp hpsi
    have hmem : b ∈ ({t ∈ T | t ^ (j - i) ∈ pairPowerSet T (-i) j} : Set G) := by
      refine ⟨hb, a, ha, c, hc, hca.symm, ?_⟩
      calc a ^ (-i) * c ^ j = a ^ (-i) * (b ^ (-i) * (b ^ i * c ^ j)) := by
            congr 1; rw [zpow_neg, inv_mul_cancel_left]
        _ = b ^ (-i) * b ^ j := by
            rw [← h1, mul_left_comm (b ^ (-i)), zpow_neg, inv_mul_cancel_left]
        _ = b ^ (j - i) := by rw [zpow_sub, ← zpow_neg, mul_comm]
    rw [hemp] at hmem; exact hmem
  rw [(pairPowerSet_card_bounds h hi hj).2 (zpow_ne_of_cond h hcond) hcyc, hpsi, mul_zero,
    Nat.sub_zero]

/-- For `i ∈ [-k₁, k₂]^*` and `j ∈ [-k₂, k₁]^*` with `0 < j - i ≤ k₁`,
`|S(i, j)| = |T|^2 - |T|`. -/
theorem ncard_pairPowerSet_eq_of_sub_le (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hpos : 0 < j - i) (hle : j - i ≤ (k₁ : ℤ)) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard :=
  ncard_pairPowerSet_eq_of_psi_eq_zero h hi hj (Or.inl ⟨hpos, by omega⟩)
    (h.psi_eq_zero_of_mem_puncturedIcc (mem_puncturedIcc.mpr ⟨by omega, hle, by omega⟩)
      (neg_mem_puncturedIcc_left hi) hj)

/-- When `j - i = k₁ + k₂ + 1`, `|S(i, j)| + ⌊(C - 1) |T| / 2⌋ +
(if -i = j then 2 else 1) * ψ(k₁ + k₂ + 1, -i, j) ≥ |T|^2 - |T|`. -/
theorem ncard_pairPowerSet_ge_of_eq_succ (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hji : j - i = (k₁ : ℤ) + (k₂ : ℤ) + 1) :
    (pairPowerSet T i j).ncard +
      ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2 +
      (if -i = j then 2 else 1) * psi T ((k₁ : ℤ) + (k₂ : ℤ) + 1) (-i) j ≥
      T.ncard ^ 2 - T.ncard := by
  rw [← hji]; exact (pairPowerSet_card_bounds h hi hj).1

private theorem psi_two_mul_self_eq_zero_of_ncard_le_two (h : IsBallTilingSet k₁ k₂ T)
    (hT : T.ncard ≤ 2) {j : ℤ}
    (hj : j ∈ puncturedIcc (-((k₁ : ℤ) + (k₂ : ℤ))) ((k₁ : ℤ) + (k₂ : ℤ))) :
    psi T (2 * j) j j = 0 := by
  rcases le_or_gt T.ncard 1 with h1 | h2
  · rw [psi_def,
      (Set.ncard_eq_zero (h.finite_set.subset fun _ ht ↦ (Set.mem_sep_iff.mp ht).1)).mpr ?_]
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ht ⟨g, hg, h', hh', hne, _⟩
    exact hne ((Set.ncard_le_one h.finite_set).mp h1 g hg h' hh')
  · obtain ⟨a, b, hab, hTab⟩ := Set.ncard_eq_two.mp (by omega : T.ncard = 2)
    have hinj := h.injOn_zpow_of_mem_puncturedIcc_sum hj
    rw [psi_def, Set.ncard_eq_zero (h.finite_set.subset fun _ ht ↦ (Set.mem_sep_iff.mp ht).1)]
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ht ⟨g, hg, h', hh', hne, heq⟩; rw [hTab] at hg hh' ht
    have hprod : g ^ j * h' ^ j = a ^ j * b ^ j := by
      rcases hg with rfl | rfl <;> rcases hh' with rfl | rfl <;>
        first | exact absurd rfl hne | rfl | exact mul_comm _ _
    have hpow : t ^ j * t ^ j = a ^ j * b ^ j := by
      rw [← zpow_add, show j + j = 2 * j by omega, ← heq, hprod]
    rcases ht with rfl | rfl
    · exact hab (hinj (hTab ▸ Or.inl rfl) (hTab ▸ Or.inr rfl) (mul_left_cancel hpow))
    · exact hab (hinj (hTab ▸ Or.inr rfl) (hTab ▸ Or.inl rfl) (mul_right_cancel hpow)).symm

/-- Literal Lemma 2.10(b) when `|T| ≤ 2` (exact equality without `hcop_cyc` or factor `2`). -/
theorem ncard_pairPowerSet_eq_of_ncard_le_two (h : IsBallTilingSet k₁ k₂ T) (hT : T.ncard ≤ 2)
    {i j : ℤ} (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hcond : (0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) ∨
      Nat.Coprime (j - i).natAbs (Nat.card G)) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard - psi T (j - i) (-i) j := by
  have hcyc : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → c ≠ a →
      ¬(a ^ i * b ^ j = b ^ i * c ^ j ∧ b ^ i * c ^ j = c ^ i * a ^ j) := by
    intro a ha b hb c hc hab hbc hca _; rcases le_or_gt T.ncard 1 with h1 | h2
    · exact hab ((Set.ncard_le_one h.finite_set).mp h1 a ha b hb)
    · obtain ⟨x, y, _, hTxy⟩ := Set.ncard_eq_two.mp (by omega : T.ncard = 2)
      rw [hTxy] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        first | exact hab rfl | exact hbc rfl | exact hca rfl
  have heq := (pairPowerSet_card_bounds h hi hj).2 (zpow_ne_of_cond h hcond) hcyc
  by_cases hnij : -i = j
  · have hj' := mem_puncturedIcc.mp hj
    have hpsi0 := psi_two_mul_self_eq_zero_of_ncard_le_two h hT
      (mem_puncturedIcc.mpr ⟨by omega, by omega, hj'.2.2⟩)
    rw [hnij, show j - i = 2 * j by omega, hpsi0] at heq ⊢; simpa using heq
  · simpa [hnij] using heq

/-- Literal Lemma 2.10(b) lower bound when `-i ≠ j`. -/
theorem ncard_pairPowerSet_ge_of_ne_neg (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hnij : -i ≠ j)
    (hcond : (0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) ∨
      Nat.Coprime (j - i).natAbs (Nat.card G)) :
    (pairPowerSet T i j).ncard + psi T (j - i) (-i) j ≥ T.ncard ^ 2 - T.ncard := by
  simpa [hnij] using ncard_pairPowerSet_ge h hi hj hcond

/-- Literal Lemma 2.10(b) equality when `-i ≠ j` and `gcd(i^2 - ij + j^2, |G|) = 1`. -/
theorem ncard_pairPowerSet_eq_of_coprime_ne_neg (h : IsBallTilingSet k₁ k₂ T) {i j : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hnij : -i ≠ j)
    (hcond : (0 < j - i ∧ j - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) ∨
      Nat.Coprime (j - i).natAbs (Nat.card G))
    (hcop_cyc : Nat.Coprime (i ^ 2 - i * j + j ^ 2).natAbs (Nat.card G)) :
    (pairPowerSet T i j).ncard = T.ncard ^ 2 - T.ncard - psi T (j - i) (-i) j := by
  simpa [hnij] using ncard_pairPowerSet_eq_of_coprime h hi hj hcond hcop_cyc

/-- Literal Lemma 2.10(c) when `|T| ≤ 2` (factor `1`). -/
theorem ncard_pairPowerSet_ge_of_eq_succ_of_ncard_le_two (h : IsBallTilingSet k₁ k₂ T)
    (hT : T.ncard ≤ 2) {i j : ℤ} (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hji : j - i = (k₁ : ℤ) + (k₂ : ℤ) + 1) :
    (pairPowerSet T i j).ncard +
      ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2 +
      psi T ((k₁ : ℤ) + (k₂ : ℤ) + 1) (-i) j ≥ T.ncard ^ 2 - T.ncard := by
  have hge := ncard_pairPowerSet_ge_of_eq_succ h hi hj hji
  by_cases hnij : -i = j
  · have hj' := mem_puncturedIcc.mp hj
    have hpsi0 := psi_two_mul_self_eq_zero_of_ncard_le_two h hT
      (mem_puncturedIcc.mpr ⟨by omega, by omega, hj'.2.2⟩)
    rw [hnij, show (k₁ : ℤ) + (k₂ : ℤ) + 1 = 2 * j by omega, hpsi0] at hge ⊢; simpa using hge
  · simpa [hnij] using hge

/-- Literal Lemma 2.10(c) when `2 ∣ k₁ + k₂` (since `j - i = k₁ + k₂ + 1` is odd, `-i ≠ j`). -/
theorem ncard_pairPowerSet_ge_of_eq_succ_of_even_sum (h : IsBallTilingSet k₁ k₂ T)
    (heven : 2 ∣ k₁ + k₂) {i j : ℤ} (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hji : j - i = (k₁ : ℤ) + (k₂ : ℤ) + 1) :
    (pairPowerSet T i j).ncard +
      ((maxFiberCard T ((k₁ : ℤ) + (k₂ : ℤ) + 1) - 1) * T.ncard) / 2 +
      psi T ((k₁ : ℤ) + (k₂ : ℤ) + 1) (-i) j ≥ T.ncard ^ 2 - T.ncard := by
  have hnij : -i ≠ j := by intro hEq; obtain ⟨m, hm⟩ := heven; omega
  simpa [hnij] using ncard_pairPowerSet_ge_of_eq_succ h hi hj hji

/-! #### Lemma 2.11 -/

private theorem pairPowerSet_inter_powerSet_sub (h : IsBallTilingSet k₁ k₂ T) {i j l : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hl : l ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    pairPowerSet T i j ∩ powerSet T l ⊆
      (fun g : G ↦ g ^ l) '' {g ∈ T | g ^ (l - i) ∈ powerSet T j} := by
  rintro _ ⟨⟨g₁, hg₁, g₂, hg₂, _, rfl⟩, ⟨g₃, hg₃, heq⟩⟩; dsimp only at heq
  have hni := neg_mem_puncturedIcc_left hi
  by_cases hg13 : g₁ = g₃
  · subst hg13; refine ⟨g₁, ⟨hg₁, g₂, hg₂, ?_⟩, heq⟩
    dsimp only; rw [zpow_sub, heq, mul_comm (g₁ ^ i), mul_inv_cancel_right]
  · exfalso
    have hmem : g₂ ^ j ∈ pairPowerSet T (-i) l := ⟨g₁, hg₁, g₃, hg₃, hg13, by
      calc g₁ ^ (-i) * g₃ ^ l = g₁ ^ (-i) * (g₁ ^ i * g₂ ^ j) := by rw [heq]
        _ = g₂ ^ j := by rw [zpow_neg, ← mul_assoc, inv_mul_cancel, one_mul]⟩
    exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hj hni hl) ⟨g₂, hg₂, rfl⟩ hmem

private theorem pairPowerSet_inter_powerSet_disjoint_of_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) {i j l : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hl : l ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hle : l - i ≤ (k₁ : ℤ) + (k₂ : ℤ)) : Disjoint (pairPowerSet T i j) (powerSet T l) := by
  have hk' : (k₂ : ℤ) ≤ (k₁ : ℤ) := Int.ofNat_le.mpr hk
  rw [Set.disjoint_left]; rintro _ ⟨g₁, hg₁, g₂, hg₂, hne, rfl⟩ ⟨g₃, hg₃, heq⟩; dsimp only at heq
  have hni := neg_mem_puncturedIcc_left hi
  by_cases hg13 : g₁ = g₃
  · subst hg13
    have hpow : g₁ ^ (l - i) = g₂ ^ j := by
      calc g₁ ^ (l - i) = (g₁ ^ i * g₂ ^ j) * (g₁ ^ i)⁻¹ := by rw [zpow_sub, ← heq]
        _ = g₂ ^ j := by rw [mul_comm (g₁ ^ i), mul_inv_cancel_right]
    obtain ⟨hilo, hihi, hi0⟩ := mem_puncturedIcc.mp hi
    obtain ⟨hllo, hlhi, _⟩ := mem_puncturedIcc.mp hl
    by_cases hlow : -(k₂ : ℤ) ≤ l - i
    · exact hne (eq_of_zpow_eq_zpow h hlow hle hj hg₁ hg₂ hpow)
    · exact Set.disjoint_left.mp
        (h.disjoint_powerSet_pairPowerSet hl (by rw [mem_puncturedIcc]; omega) hj)
        ⟨g₁, hg₁, rfl⟩ ⟨g₁, hg₁, g₂, hg₂, hne, heq.symm⟩
  · have hmem : g₂ ^ j ∈ pairPowerSet T (-i) l := ⟨g₁, hg₁, g₃, hg₃, hg13, by
      calc g₁ ^ (-i) * g₃ ^ l = g₁ ^ (-i) * (g₁ ^ i * g₂ ^ j) := by rw [heq]
        _ = g₂ ^ j := by rw [zpow_neg, ← mul_assoc, inv_mul_cancel, one_mul]⟩
    exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hj hni hl) ⟨g₂, hg₂, rfl⟩ hmem

/-- Unconditional upper bound `|S(i, j) ∩ T^{(l)}| ≤
if k₁ + k₂ + 1 ≤ l - i then ψ(l - i, j) else 0` when `k₂ ≤ k₁`. -/
theorem ncard_pairPowerSet_inter_powerSet_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {i j l : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hl : l ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (pairPowerSet T i j ∩ powerSet T l).ncard ≤
      if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ l - i then psiPow T (l - i) j else 0 := by
  split_ifs with hge
  · have hfin : {g ∈ T | g ^ (l - i) ∈ powerSet T j}.Finite :=
      h.finite_set.subset (fun _ hg ↦ (Set.mem_sep_iff.mp hg).1)
    calc (pairPowerSet T i j ∩ powerSet T l).ncard
        ≤ ((fun g : G ↦ g ^ l) '' {g ∈ T | g ^ (l - i) ∈ powerSet T j}).ncard :=
          Set.ncard_le_ncard (pairPowerSet_inter_powerSet_sub h hi hj hl) (hfin.image _)
      _ ≤ {g ∈ T | g ^ (l - i) ∈ powerSet T j}.ncard := Set.ncard_image_le hfin
      _ = psiPow T (l - i) j := rfl
  · rw [Set.disjoint_iff_inter_eq_empty.mp
      (pairPowerSet_inter_powerSet_disjoint_of_le h hk hi hj hl (by omega)), Set.ncard_empty]

/-- Exact cardinality of `S(i, j) ∩ T^{(l)}` for `i ∈ [-k₁, k₂]^*` and `j, l ∈ [-k₂, k₁]^*`
when `k₂ ≤ k₁`: `0` when `l - i ≤ k₁ + k₂`, and `ψ(l - i, j) - ψ(l - i - j, 0)` when
`k₁ + k₂ + 1 ≤ l - i`. -/
theorem ncard_pairPowerSet_inter_powerSet (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {i j l : ℤ}
    (hi : i ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hl : l ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (pairPowerSet T i j ∩ powerSet T l).ncard =
      if (k₁ : ℤ) + (k₂ : ℤ) + 1 ≤ l - i then
        psiPow T (l - i) j - psiOne T (l - i - j)
      else 0 := by
  split_ifs with hge
  · let A : Set G := {g ∈ T | g ^ (l - i) ∈ powerSet T j}
    let B : Set G := {g ∈ T | g ^ (l - i - j) = 1}
    have hAfin : A.Finite := h.finite_set.subset fun _ hg ↦ hg.1
    have hBsub : B ⊆ A := fun g ⟨hgT, hg1⟩ ↦
      ⟨hgT, g, hgT, (mul_inv_eq_one.mp (by rwa [← zpow_sub])).symm⟩
    have heq_set : pairPowerSet T i j ∩ powerSet T l = (fun g : G ↦ g ^ l) '' (A \ B) := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · obtain ⟨⟨g₁, hg₁, g₂, hg₂, hne, rfl⟩, ⟨g₃, hg₃, heq⟩⟩ := hx; dsimp only at heq
        have hni := neg_mem_puncturedIcc_left hi
        by_cases hg13 : g₁ = g₃
        · subst hg13
          have hpow : g₁ ^ (l - i) = g₂ ^ j := by
            rw [zpow_sub, heq, mul_comm (g₁ ^ i), mul_inv_cancel_right]
          refine ⟨g₁, ⟨⟨hg₁, g₂, hg₂, hpow.symm⟩, fun ⟨_, hg1⟩ ↦ hne (h.injOn_zpow hj hg₁ hg₂ ?_)⟩,
            heq⟩
          dsimp only
          exact (mul_inv_eq_one.mp (by rwa [← zpow_sub])).symm.trans hpow
        · exfalso
          exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hj hni hl) ⟨g₂, hg₂, rfl⟩
            ⟨g₁, hg₁, g₃, hg₃, hg13, by
              calc g₁ ^ (-i) * g₃ ^ l = g₁ ^ (-i) * (g₁ ^ i * g₂ ^ j) := by rw [heq]
                _ = g₂ ^ j := by rw [zpow_neg, ← mul_assoc, inv_mul_cancel, one_mul]⟩
      · obtain ⟨g, ⟨⟨hgT, g₂, hg₂, hpow⟩, hgB⟩, rfl⟩ := hx; dsimp only at hpow
        have hne : g ≠ g₂ := fun hgg₂ ↦
          hgB ⟨hgT, by subst hgg₂; rw [zpow_sub, ← hpow, mul_inv_cancel]⟩
        exact ⟨⟨g, hgT, g₂, hg₂, hne, by dsimp only; rw [hpow, ← zpow_add, add_sub_cancel]⟩,
          ⟨g, hgT, rfl⟩⟩
    have hG : Finite G := h.finite_group
    have hsub_T : A \ B ⊆ T := fun x hx ↦ hx.1.1
    rw [heq_set, ((h.injOn_zpow hl).mono hsub_T).ncard_image, Set.ncard_sdiff hBsub]
    rfl
  · rw [Set.disjoint_iff_inter_eq_empty.mp
      (pairPowerSet_inter_powerSet_disjoint_of_le h hk hi hj hl (by omega)), Set.ncard_empty]

/-! #### Lemma 2.12 -/

private def shiftCoverSet (T : Set G) (i₁ j₁ m i' j' : ℤ) : Set G :=
  {x : G | ∃ g ∈ T, g ^ m ∈ pairPowerSet T i' j' ∧
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ g ^ m = a ^ i' * b ^ j' ∧ x = a ^ i₁ * g ^ j₁}

private theorem zpow_eq_zpow_imp_eq_of_le_sum (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {x y : ℤ}
    (hxlo : -((k₁ : ℤ) + (k₂ : ℤ)) ≤ x) (hxhi : x ≤ (k₁ : ℤ) + (k₂ : ℤ)) (hx0 : x ≠ 0)
    (hylo : -((k₁ : ℤ) + (k₂ : ℤ)) ≤ y) (hyhi : y ≤ (k₁ : ℤ) + (k₂ : ℤ)) (hy0 : y ≠ 0)
    {g₁ g₂ : G} (hg₁ : g₁ ∈ T) (hg₂ : g₂ ∈ T) (heq : g₂ ^ x = g₁ ^ y) : g₁ = g₂ := by
  have hk' : (k₂ : ℤ) ≤ (k₁ : ℤ) := Int.ofNat_le.mpr hk
  have hk₁0 : (0 : ℤ) ≤ (k₁ : ℤ) := Nat.cast_nonneg k₁
  have hk₂0 : (0 : ℤ) ≤ (k₂ : ℤ) := Nat.cast_nonneg k₂
  by_contra hne
  have step_pos_neg : ∀ {u v : ℤ} {a b : G}, a ∈ T → b ∈ T → a ≠ b →
      (k₁ : ℤ) < u → u ≤ (k₁ : ℤ) + (k₂ : ℤ) →
      -((k₁ : ℤ) + (k₂ : ℤ)) ≤ v → v < -(k₂ : ℤ) → a ^ u = b ^ v → False := by
    intro u v a b ha hb hab hulo huhi hvlo hvhi huv
    by_cases hvk : v + (k₁ : ℤ) = 0
    · have hmul : b ^ (k₁ : ℤ) * a ^ (u - (k₂ : ℤ)) = a ^ (-(k₂ : ℤ)) := by
        have hv_eq : v = -(k₁ : ℤ) := by omega
        calc b ^ (k₁ : ℤ) * a ^ (u - (k₂ : ℤ))
            = (b ^ (k₁ : ℤ) * (b ^ (k₁ : ℤ))⁻¹) * a ^ (-(k₂ : ℤ)) := by
              rw [zpow_sub, ← zpow_neg, huv, hv_eq, zpow_neg, mul_assoc]
          _ = a ^ (-(k₂ : ℤ)) := by rw [mul_inv_cancel, one_mul]
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet
          (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega)
          (by rw [mem_puncturedIcc]; omega)) ⟨a, ha, rfl⟩ ⟨b, hb, a, ha, hab.symm, hmul⟩
    · have hmul : b ^ (k₁ : ℤ) * a ^ (u - (k₂ : ℤ)) = b ^ (v + (k₁ : ℤ)) * a ^ (-(k₂ : ℤ)) := by
        rw [zpow_sub, ← zpow_neg, huv, ← mul_assoc, mul_comm (b ^ (k₁ : ℤ)), ← zpow_add]
      have hsetne : ({(k₁ : ℤ), u - (k₂ : ℤ)} : Set ℤ) ≠ {v + (k₁ : ℤ), -(k₂ : ℤ)} := fun hseq ↦ by
        have hm : (k₁ : ℤ) ∈ ({v + (k₁ : ℤ), -(k₂ : ℤ)} : Set ℤ) := by rw [← hseq]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
      exact Set.disjoint_left.mp (pairPowerSet_unordered_disjoint h
          (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega)
          (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega) hsetne)
        ⟨b, hb, a, ha, hab.symm, rfl⟩ ⟨b, hb, a, ha, hab.symm, hmul.symm⟩
  have step_mem_left : ∀ {u v : ℤ} {a b : G}, a ∈ T → b ∈ T → a ≠ b →
      u ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) →
      -((k₁ : ℤ) + (k₂ : ℤ)) ≤ v → v ≤ (k₁ : ℤ) + (k₂ : ℤ) → v ≠ 0 →
      a ^ u = b ^ v → False := by
    intro u v a b ha hb hab hu hvlo hvhi hv0 huv
    obtain ⟨hulo, huhi, hu0⟩ := mem_puncturedIcc.mp hu
    by_cases hv_ge : -(k₂ : ℤ) ≤ v
    · exact hab (eq_of_zpow_eq_zpow h hv_ge hvhi hu hb ha huv.symm).symm
    · by_cases huk₂ : u ≤ (k₂ : ℤ)
      · let c : ℤ := -v - (k₁ : ℤ)
        by_cases hc0 : c = 0
        · exact Set.disjoint_left.mp (h.disjoint_powerSet (i := (k₁ : ℤ)) (j := -u)
              (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega) (by omega))
            ⟨b, hb, rfl⟩ ⟨a, ha, by
              have hv_eq : v = -(k₁ : ℤ) := by dsimp [c] at hc0; omega
              rw [hv_eq, zpow_neg] at huv; exact (zpow_neg a u).trans (by rw [huv, inv_inv])⟩
        · have hmul : b ^ (k₁ : ℤ) = a ^ (-u) * b ^ (-c) := by
            have hv_eq : v = -((k₁ : ℤ) + c) := by dsimp [c]; omega
            rw [hv_eq, zpow_neg] at huv
            have hb_eq : b ^ ((k₁ : ℤ) + c) = a ^ (-u) := by
              rw [zpow_neg]; exact inv_inj.mp (by rw [huv, inv_inv])
            calc b ^ (k₁ : ℤ) = b ^ (((k₁ : ℤ) + c) + -c) := by congr 1; omega
              _ = a ^ (-u) * b ^ (-c) := by rw [zpow_add, hb_eq]
          exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet
              (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega)
              (by rw [mem_puncturedIcc]; dsimp [c]; omega))
            ⟨b, hb, rfl⟩ ⟨a, ha, b, hb, hab, hmul.symm⟩
      · by_cases hk₂ : k₂ = 0
        · subst hk₂; simp only [Nat.cast_zero, neg_zero] at *
          exact h.one_notMem_pairPowerSet (i := u) (j := -v)
            (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega)
            ⟨a, ha, b, hb, hab, by rw [zpow_neg, ← huv, mul_inv_cancel]⟩
        · have hk₂pos : (0 : ℤ) < (k₂ : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₂)
          let c : ℤ := -v - (k₂ : ℤ); have hc_eq : c = -v - (k₂ : ℤ) := rfl
          exact Set.disjoint_left.mp
            (h.disjoint_powerSet_pairPowerSet (l := -(k₂ : ℤ)) (i := u) (j := c)
              (by rw [mem_puncturedIcc]; omega) hu (by rw [mem_puncturedIcc]; omega))
            ⟨b, hb, rfl⟩ ⟨a, ha, b, hb, hab, by
              calc a ^ u * b ^ c = b ^ (v + c) := by rw [huv, zpow_add]
                _ = b ^ (-(k₂ : ℤ)) := by congr 1; omega⟩
  by_cases hxI : x ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  · exact step_mem_left hg₂ hg₁ (Ne.symm hne) hxI hylo hyhi hy0 heq
  · by_cases hyI : y ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
    · exact step_mem_left hg₁ hg₂ hne hyI hxlo hxhi hx0 heq.symm
    · rw [mem_puncturedIcc] at hxI hyI
      have step_both_pos : ∀ {u v : ℤ} {a b : G}, a ∈ T → b ∈ T → a ≠ b →
          (k₂ : ℤ) < u → u ≤ (k₁ : ℤ) + (k₂ : ℤ) →
          (k₂ : ℤ) < v → v ≤ (k₁ : ℤ) + (k₂ : ℤ) → a ^ u = b ^ v → False := by
        intro u v a b ha hb hab hulo huhi hvlo hvhi huv
        by_cases hk₂ : k₂ = 0
        · subst hk₂; simp only [Nat.cast_zero, neg_zero] at *
          exact hab (eq_of_zpow_eq_zpow h (by omega) (by omega)
            (by rw [mem_puncturedIcc]; omega) ha hb huv)
        · have hk₂pos : (0 : ℤ) < (k₂ : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₂)
          by_cases huv_eq : u = v
          · subst huv_eq; exact hab (injOn_zpow_of_pos_le_sum h (by omega) huhi ha hb huv)
          · exact zpow_shift_contradiction h ha hb hab huv (s := -(k₂ : ℤ))
              (by rw [mem_puncturedIcc]; omega) (by omega) (by omega) (by omega) (by omega)
              huv_eq (by omega)
      rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
      · have hxlt : x < -(k₂ : ℤ) := by by_contra hge; exact hxI ⟨by omega, by omega, hx0⟩
        rcases lt_or_gt_of_ne hy0 with hyneg | hypos
        · have hylt : y < -(k₂ : ℤ) := by by_contra hge; exact hyI ⟨by omega, by omega, hy0⟩
          exact step_both_pos (u := -x) (v := -y) hg₂ hg₁ (Ne.symm hne)
            (Int.lt_neg_of_lt_neg hxlt) (by omega) (Int.lt_neg_of_lt_neg hylt) (by omega)
            (by rw [zpow_neg, zpow_neg, heq])
        · exact step_pos_neg (u := y) (v := x) hg₁ hg₂ hne (by omega) hyhi hxlo hxlt heq.symm
      · rcases lt_or_gt_of_ne hy0 with hyneg | hypos
        · have hylt : y < -(k₂ : ℤ) := by by_contra hge; exact hyI ⟨by omega, by omega, hy0⟩
          exact step_pos_neg (u := x) (v := y) hg₂ hg₁ (Ne.symm hne) (by omega) hxhi hylo hylt heq
        · exact step_both_pos (u := x) (v := y) hg₂ hg₁ (Ne.symm hne)
            (by omega) hxhi (by omega) hyhi heq

private theorem case_shift_ncard_le (h : IsBallTilingSet k₁ k₂ T) {i₁ j₁ m i' j' : ℤ}
    (hi' : i' ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj' : j' ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    (shiftCoverSet T i₁ j₁ m i' j').ncard ≤ (if i' = j' then 2 else 1) * psi T m i' j' := by
  let F := h.finite_set.toFinset
  have memT : ∀ {x}, x ∈ F → x ∈ T := (Set.Finite.mem_toFinset h.finite_set).mp
  have toF : ∀ {x}, x ∈ T → x ∈ F := (Set.Finite.mem_toFinset h.finite_set).mpr
  let W := F.filter (fun g : G ↦ g ^ m ∈ pairPowerSet T i' j')
  let Fg : G → Finset G := fun g ↦
    ((F ×ˢ F).filter (fun p : G × G ↦ p.1 ≠ p.2 ∧ g ^ m = p.1 ^ i' * p.2 ^ j')).image
      (fun p ↦ p.1 ^ i₁ * g ^ j₁)
  have hsub : shiftCoverSet T i₁ j₁ m i' j' ⊆ (W.biUnion Fg : Set G) := by
    rintro x ⟨g, hg, hgm, a, ha, b, hb, hab, hmul, rfl⟩
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
    exact ⟨g, Finset.mem_filter.mpr ⟨toF hg, hgm⟩, Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨toF ha, toF hb⟩, hab, hmul⟩, rfl⟩⟩
  have hFg_le : ∀ g ∈ W, (Fg g).card ≤ if i' = j' then 2 else 1 := by
    intro g hgW; obtain ⟨_, a, ha, b, hb, hab, hmul⟩ := Finset.mem_filter.mp hgW
    split_ifs with hij'
    · have hpair_sub : (F ×ˢ F).filter (fun p : G × G ↦ p.1 ≠ p.2 ∧ g ^ m = p.1 ^ i' * p.2 ^ j') ⊆
          {(a, b), (b, a)} := by
        intro ⟨c, d⟩ hcd; obtain ⟨hcdF, hne, hmul'⟩ := Finset.mem_filter.mp hcd
        obtain ⟨hcF, hdF⟩ := Finset.mem_product.mp hcdF
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact mem_pair_or_swap_of_set_eq hne (h.pairPowerSet_inj_unordered hj' (memT hcF)
          (memT hdF) ha hb hne hab (by simpa [hij'] using hmul'.symm.trans hmul.symm))
      exact Finset.card_image_le.trans ((Finset.card_le_card hpair_sub).trans Finset.card_le_two)
    · have hpair_sub : (F ×ˢ F).filter (fun p : G × G ↦ p.1 ≠ p.2 ∧ g ^ m = p.1 ^ i' * p.2 ^ j') ⊆
          {(a, b)} := by
        intro ⟨c, d⟩ hcd; obtain ⟨hcdF, hne, hmul'⟩ := Finset.mem_filter.mp hcd
        obtain ⟨hcF, hdF⟩ := Finset.mem_product.mp hcdF
        obtain ⟨rfl, rfl⟩ := h.pairPowerSet_inj_of_ne hi' hj' hij'
          (memT hcF) (memT hdF) ha hb hne hab (hmul'.symm.trans hmul.symm)
        simp
      exact Finset.card_image_le.trans
        ((Finset.card_le_card hpair_sub).trans (le_of_eq (Finset.card_singleton _)))
  calc (shiftCoverSet T i₁ j₁ m i' j').ncard
      ≤ (if i' = j' then 2 else 1) * W.card := biUnion_ncard_le_const hsub hFg_le
    _ = (if i' = j' then 2 else 1) * psi T m i' j' := by
        dsimp only [W]; rw [card_filter_eq_ncard h.finite_set, psi_def]

private theorem inter_pairPowerSet_case1_absurd (h : IsBallTilingSet k₁ k₂ T) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, j₂)) {g₁ g₂ g₃ g₄ : G}
    (hg₁ : g₁ ∈ T) (hg₂ : g₂ ∈ T) (hg₃ : g₃ ∈ T) (hg₄ : g₄ ∈ T)
    (hg12 : g₁ ≠ g₂) (hg32 : g₃ ≠ g₂) (hg14 : g₁ ≠ g₄)
    (heq' : g₃ ^ (-i₂) * g₂ ^ j₁ = g₁ ^ (-i₁) * g₄ ^ j₂) : False := by
  have hni₁ := neg_mem_puncturedIcc_left hi₁
  have hni₂ := neg_mem_puncturedIcc_left hi₂
  by_cases hset : ({-i₂, j₁} : Set ℤ) = {-i₁, j₂}
  · have hm1 : -i₂ ∈ ({-i₁, j₂} : Set ℤ) := by rw [← hset]; simp
    have hm2 : j₁ ∈ ({-i₁, j₂} : Set ℤ) := by rw [← hset]; simp
    have hm3 : -i₁ ∈ ({-i₂, j₁} : Set ℤ) := by rw [hset]; simp
    have hm4 : j₂ ∈ ({-i₂, j₁} : Set ℤ) := by rw [hset]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hm3 hm4
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · rcases hm4 with h4 | h4
      · exact hne (Prod.ext (by omega) (by omega))
      · exact hne (Prod.ext (by omega) (by omega))
    · exact hne (Prod.ext (by omega) (by omega))
    · by_cases hj12 : j₁ = j₂
      · exact hne (Prod.ext (by omega) hj12)
      · have heq'' : g₂ ^ j₁ * g₃ ^ j₂ = g₁ ^ j₁ * g₄ ^ j₂ := by
          rw [h1, ← h2, mul_comm] at heq'; exact heq'
        obtain ⟨rfl, _⟩ := h.pairPowerSet_inj_of_ne hj₁ hj₂ hj12 hg₂ hg₃ hg₁ hg₄
          (Ne.symm hg32) hg14 heq''
        exact hg12 rfl
    · rcases hm3 with h3 | h3
      · exact hne (Prod.ext (by omega) (by omega))
      · exact hne (Prod.ext (by omega) (by omega))
  · exact Set.disjoint_left.mp (pairPowerSet_unordered_disjoint h hni₂ hj₁ hni₁ hj₂ hset)
      ⟨g₃, hg₃, g₂, hg₂, hg32, rfl⟩ ⟨g₁, hg₁, g₄, hg₄, hg14, heq'.symm⟩

private def case4InterSet (T : Set G) (i₁ j₁ i₂ j₂ : ℤ) : Set G :=
  {x : G | ∃ g₁ ∈ T, ∃ g₂ ∈ T, g₁ ≠ g₂ ∧ g₂ ^ (j₁ - i₂) = g₁ ^ (j₂ - i₁) ∧
    x = g₁ ^ i₁ * g₂ ^ j₁}

private theorem inter_pairPowerSet_rearrange {a b c d : G} {i₁ j₁ i₂ j₂ : ℤ}
    (heq : a ^ i₁ * b ^ j₁ = c ^ i₂ * d ^ j₂) :
    c ^ (-i₂) * b ^ j₁ = a ^ (-i₁) * d ^ j₂ := by
  calc c ^ (-i₂) * b ^ j₁
      = c ^ (-i₂) * (a ^ (-i₁) * (a ^ i₁ * b ^ j₁)) := by
        congr 1; rw [zpow_neg, inv_mul_cancel_left]
    _ = a ^ (-i₁) * d ^ j₂ := by
        rw [heq, mul_left_comm (a ^ (-i₁)), zpow_neg, inv_mul_cancel_left]

private theorem inter_pairPowerSet_decomp (h : IsBallTilingSet k₁ k₂ T) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ j₂ ⊆
      shiftCoverSet T i₁ j₁ (j₁ - i₂) (-i₁) j₂ ∪
      (shiftCoverSet T i₂ j₂ (j₂ - i₁) (-i₂) j₁ ∪ case4InterSet T i₁ j₁ i₂ j₂) := by
  rintro _ ⟨⟨g₁, hg₁, g₂, hg₂, hg12, rfl⟩, ⟨g₃, hg₃, g₄, hg₄, _, heq⟩⟩
  have heq' := inter_pairPowerSet_rearrange heq.symm
  by_cases hg32 : g₃ = g₂
  · by_cases hg14 : g₁ = g₄
    · right; right; subst hg32; subst hg14
      refine ⟨g₁, hg₁, g₃, hg₃, hg12, ?_, rfl⟩
      calc g₃ ^ (j₁ - i₂) = g₁ ^ (-i₁) * g₁ ^ j₂ := by rw [zpow_sub, ← zpow_neg, mul_comm, heq']
        _ = g₁ ^ (j₂ - i₁) := by rw [zpow_sub, ← zpow_neg, mul_comm]
    · left; subst hg32
      have hmul : g₃ ^ (j₁ - i₂) = g₁ ^ (-i₁) * g₄ ^ j₂ := by
        rw [zpow_sub, ← zpow_neg, mul_comm]; exact heq'
      exact ⟨g₃, hg₃, ⟨g₁, hg₁, g₄, hg₄, hg14, hmul.symm⟩, g₁, hg₁, g₄, hg₄, hg14, hmul, rfl⟩
  · by_cases hg14 : g₁ = g₄
    · right; left; subst hg14
      have hmul : g₁ ^ (j₂ - i₁) = g₃ ^ (-i₂) * g₂ ^ j₁ := by
        rw [zpow_sub, ← zpow_neg, mul_comm]; exact heq'.symm
      exact ⟨g₁, hg₁, ⟨g₃, hg₃, g₂, hg₂, hg32, hmul.symm⟩, g₃, hg₃, g₂, hg₂, hg32, hmul, heq.symm⟩
    · exact False.elim
        (inter_pairPowerSet_case1_absurd h hi₁ hj₁ hi₂ hj₂ hne hg₁ hg₂ hg₃ hg₄ hg12 hg32 hg14 heq')

private theorem inter_pairPowerSet_ncard_le_S234 (h : IsBallTilingSet k₁ k₂ T) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    (pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ j₂).ncard ≤
      (shiftCoverSet T i₁ j₁ (j₁ - i₂) (-i₁) j₂).ncard +
      ((shiftCoverSet T i₂ j₂ (j₂ - i₁) (-i₂) j₁).ncard + (case4InterSet T i₁ j₁ i₂ j₂).ncard) := by
  have hfin₂ : (shiftCoverSet T i₁ j₁ (j₁ - i₂) (-i₁) j₂).Finite :=
    ((h.finite_set.prod h.finite_set).image fun p : G × G ↦ p.1 ^ i₁ * p.2 ^ j₁).subset
      (by rintro x ⟨g, hg, _, a, ha, _, _, _, _, hx⟩; exact ⟨(a, g), ⟨ha, hg⟩, hx.symm⟩)
  have hfin₃ : (shiftCoverSet T i₂ j₂ (j₂ - i₁) (-i₂) j₁).Finite :=
    ((h.finite_set.prod h.finite_set).image fun p : G × G ↦ p.1 ^ i₂ * p.2 ^ j₂).subset
      (by rintro x ⟨g, hg, _, a, ha, _, _, _, _, hx⟩; exact ⟨(a, g), ⟨ha, hg⟩, hx.symm⟩)
  have hfin₄ : (case4InterSet T i₁ j₁ i₂ j₂).Finite :=
    ((h.finite_set.prod h.finite_set).image fun p : G × G ↦ p.1 ^ i₁ * p.2 ^ j₁).subset
      (by rintro x ⟨g₁, hg₁, g₂, hg₂, _, _, hx⟩; exact ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, hx.symm⟩)
  exact (Set.ncard_le_ncard (inter_pairPowerSet_decomp h hi₁ hj₁ hi₂ hj₂ hne)
    (hfin₂.union (hfin₃.union hfin₄))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))

private theorem ncard_case4InterSet_nonzero_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ ≤ k₁)
    {i₁ j₁ i₂ j₂ : ℤ} (hle : j₂ - i₁ ≤ j₁ - i₂)
    (hmem : j₂ - i₁ ∈ puncturedIcc (-2 * (k₂ : ℤ)) ((k₁ : ℤ) + (k₂ : ℤ))) :
    (case4InterSet T i₁ j₁ i₂ j₂).ncard ≤
      if (k₁ : ℤ) + (k₂ : ℤ) < j₁ - i₂ then psiPow T (j₁ - i₂) (j₂ - i₁) else 0 := by
  obtain ⟨_, hmemhi, hmem0⟩ := mem_puncturedIcc.mp hmem
  have hsum_mem : j₂ - i₁ ∈ puncturedIcc (-((k₁ : ℤ) + (k₂ : ℤ))) ((k₁ : ℤ) + (k₂ : ℤ)) := by
    rw [mem_puncturedIcc]; omega
  split_ifs with hgt
  · let F := h.finite_set.toFinset
    have memT : ∀ {x}, x ∈ F → x ∈ T := (Set.Finite.mem_toFinset h.finite_set).mp
    have toF : ∀ {x}, x ∈ T → x ∈ F := (Set.Finite.mem_toFinset h.finite_set).mpr
    let W₄ := F.filter (fun g₂ : G ↦ g₂ ^ (j₁ - i₂) ∈ powerSet T (j₂ - i₁))
    let Fg : G → Finset G := fun g₂ ↦
      (F.filter (fun g₁ : G ↦ g₁ ^ (j₂ - i₁) = g₂ ^ (j₁ - i₂))).image (fun g₁ ↦ g₁ ^ i₁ * g₂ ^ j₁)
    have hsub₄ : case4InterSet T i₁ j₁ i₂ j₂ ⊆ (W₄.biUnion Fg : Set G) := by
      rintro _ ⟨g₁, hg₁, g₂, hg₂, _, hpow, rfl⟩
      simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
      exact ⟨g₂, Finset.mem_filter.mpr ⟨toF hg₂, g₁, hg₁, hpow.symm⟩,
        Finset.mem_image.mpr ⟨g₁, Finset.mem_filter.mpr ⟨toF hg₁, hpow.symm⟩, rfl⟩⟩
    have hFg_le : ∀ g₂ ∈ W₄, (Fg g₂).card ≤ 1 := fun g₂ _ ↦ Finset.card_image_le.trans
      (Finset.card_le_one.mpr fun a ha b hb ↦ injOn_zpow_of_mem_puncturedIcc_sum h hsum_mem
        (memT (Finset.mem_filter.mp ha).1) (memT (Finset.mem_filter.mp hb).1)
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    calc _ ≤ 1 * W₄.card := biUnion_ncard_le_const hsub₄ hFg_le
      _ = psiPow T (j₁ - i₂) (j₂ - i₁) := by
          rw [one_mul]; dsimp only [W₄]; rw [card_filter_eq_ncard h.finite_set, psiPow_def]
  · have hemp₄ : case4InterSet T i₁ j₁ i₂ j₂ = ∅ := by
      ext x; simp only [case4InterSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨g₁, hg₁, g₂, hg₂, hg12, hpow, _⟩
      have hj1i2_ne : j₁ - i₂ ≠ 0 := fun h0 ↦ by
        rw [h0, zpow_zero] at hpow
        exact one_notMem_powerSet_of_mem_puncturedIcc_sum h hsum_mem ⟨g₁, hg₁, hpow.symm⟩
      exact hg12 (zpow_eq_zpow_imp_eq_of_le_sum h hk (by omega) (by omega) hj1i2_ne
        (by omega) hmemhi hmem0 hg₁ hg₂ hpow)
    rw [hemp₄, Set.ncard_empty]

private theorem ncard_case4InterSet_zero_le (h : IsBallTilingSet k₁ k₂ T) {i₁ j₁ i₂ : ℤ} :
    (case4InterSet T i₁ j₁ i₂ i₁).ncard ≤ (T.ncard - 1) * psiOne T (j₁ - i₂) := by
  let F : Finset G := h.finite_set.toFinset
  have hFcard : F.card = T.ncard := by rw [← Set.ncard_coe_finset]; simp [F]
  have toF : ∀ {x}, x ∈ T → x ∈ F := (Set.Finite.mem_toFinset h.finite_set).mpr
  let W₁ := F.filter (fun g₂ : G ↦ g₂ ^ (j₁ - i₂) = 1)
  let Fg : G → Finset G := fun g₂ ↦ (F.erase g₂).image (fun g₁ ↦ g₁ ^ i₁ * g₂ ^ j₁)
  have hsub₄ : case4InterSet T i₁ j₁ i₂ i₁ ⊆ (W₁.biUnion Fg : Set G) := by
    rintro _ ⟨g₁, hg₁, g₂, hg₂, hg12, hpow, rfl⟩
    rw [sub_self, zpow_zero] at hpow
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
    exact ⟨g₂, Finset.mem_filter.mpr ⟨toF hg₂, hpow⟩,
      Finset.mem_image.mpr ⟨g₁, Finset.mem_erase.mpr ⟨hg12, toF hg₁⟩, rfl⟩⟩
  have hFg_le : ∀ g₂ ∈ W₁, (Fg g₂).card ≤ T.ncard - 1 := fun g₂ hg₂ ↦
    Finset.card_image_le.trans
      (le_of_eq (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hg₂).1, hFcard]))
  calc _ ≤ (T.ncard - 1) * W₁.card := biUnion_ncard_le_const hsub₄ hFg_le
    _ = (T.ncard - 1) * psiOne T (j₁ - i₂) := by
        dsimp only [W₁]; rw [card_filter_eq_ncard h.finite_set, psiOne_def]

/-- For `i₁, i₂ ∈ [-k₁, k₂]^*`, `j₁, j₂ ∈ [-k₂, k₁]^*` with `(i₁, j₁) ≠ (i₂, j₂)`,
`j₂ - i₁ ≤ j₁ - i₂`, and `j₂ - i₁ ∈ [-2k₂, k₁ + k₂]^*` (with `k₂ ≤ k₁`),
`|S(i₁, j₁) ∩ S(i₂, j₂)|` is bounded by the sum of the two mixed `ψ` terms (weighted by `2`
on diagonal exponents) plus `ψ(j₁ - i₂, j₂ - i₁)` when `k₁ + k₂ < j₁ - i₂`. -/
theorem ncard_pairPowerSet_inter_pairPowerSet_le_general (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hle : j₂ - i₁ ≤ j₁ - i₂)
    (hmem : j₂ - i₁ ∈ puncturedIcc (-2 * (k₂ : ℤ)) ((k₁ : ℤ) + (k₂ : ℤ))) :
    (pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ j₂).ncard ≤
      (if -i₁ = j₂ then 2 else 1) * psi T (j₁ - i₂) (-i₁) j₂ +
        (if -i₂ = j₁ then 2 else 1) * psi T (j₂ - i₁) (-i₂) j₁ +
        if (k₁ : ℤ) + (k₂ : ℤ) < j₁ - i₂ then psiPow T (j₁ - i₂) (j₂ - i₁) else 0 := by
  have hS₄ := ncard_case4InterSet_nonzero_le h hk hle hmem
  have h123 := inter_pairPowerSet_ncard_le_S234 h hi₁ hj₁ hi₂ hj₂ hne
  have h2 := case_shift_ncard_le (i₁ := i₁) (j₁ := j₁) (m := j₁ - i₂) h
    (neg_mem_puncturedIcc_left hi₁) hj₂
  have h3 := case_shift_ncard_le (i₁ := i₂) (j₁ := j₂) (m := j₂ - i₁) h
    (neg_mem_puncturedIcc_left hi₂) hj₁
  omega

/-- For `i₁, i₂ ∈ [-k₁, k₂]^*`, `j₁ ∈ [-k₂, k₁]^*`, and `i₁ ∈ [-k₂, k₁]^*` with
`(i₁, j₁) ≠ (i₂, i₁)`, `|S(i₁, j₁) ∩ S(i₂, i₁)| ≤ ψ(j₁ - i₂, -i₁, i₁) + (|T| - 1) * ψ(j₁ - i₂, 0)`.
-/
theorem ncard_pairPowerSet_inter_pairPowerSet_le_of_eq (h : IsBallTilingSet k₁ k₂ T)
    {i₁ j₁ i₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hi₁_mem : i₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, i₁)) :
    (pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ i₁).ncard ≤
      psi T (j₁ - i₂) (-i₁) i₁ + (T.ncard - 1) * psiOne T (j₁ - i₂) := by
  have hni₁ := neg_mem_puncturedIcc_left hi₁
  have hni₂ := neg_mem_puncturedIcc_left hi₂
  have hi₁0 : i₁ ≠ 0 := (mem_puncturedIcc.mp hi₁).2.2
  have hS₂ : (shiftCoverSet T i₁ j₁ (j₁ - i₂) (-i₁) i₁).ncard ≤ psi T (j₁ - i₂) (-i₁) i₁ := by
    have hle := case_shift_ncard_le (i₁ := i₁) (j₁ := j₁) (m := j₁ - i₂) h hni₁ hi₁_mem
    rwa [ite_eq_right_iff.mpr (by omega), one_mul] at hle
  have hS₃ : (shiftCoverSet T i₂ i₁ (i₁ - i₁) (-i₂) j₁).ncard = 0 := by
    have hemp : shiftCoverSet T i₂ i₁ (i₁ - i₁) (-i₂) j₁ = ∅ := by
      ext x; simp only [shiftCoverSet, sub_self, zpow_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, h1, _⟩; exact h.one_notMem_pairPowerSet hni₂ hj₁ h1
    rw [hemp, Set.ncard_empty]
  have hS₄ := ncard_case4InterSet_zero_le (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) h
  have h123 := inter_pairPowerSet_ncard_le_S234 h hi₁ hj₁ hi₂ hi₁_mem hne
  omega

/-- Unified three-branch upper bound on `|S(i₁, j₁) ∩ S(i₂, j₂)|` for
`i₁, i₂ ∈ [-k₁, k₂]^*`, `j₁, j₂ ∈ [-k₂, k₁]^*` with `(i₁, j₁) ≠ (i₂, j₂)`,
`j₂ - i₁ ≤ j₁ - i₂`, and `j₂ - i₁ ∈ [-2k₂, k₁ + k₂]` (with `k₂ ≤ k₁`). -/
theorem ncard_pairPowerSet_inter_pairPowerSet_le (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hle : j₂ - i₁ ≤ j₁ - i₂)
    (hmem : j₂ - i₁ ∈ Finset.Icc (-2 * (k₂ : ℤ)) ((k₁ : ℤ) + (k₂ : ℤ))) :
    (pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ j₂).ncard ≤
      if j₂ - i₁ = 0 then psi T (j₁ - i₂) (-i₁) i₁ + (T.ncard - 1) * psiOne T (j₁ - i₂)
      else if (k₁ : ℤ) + (k₂ : ℤ) < j₁ - i₂ then
        (if -i₁ = j₂ then 2 else 1) * psi T (j₁ - i₂) (-i₁) j₂ +
          (if -i₂ = j₁ then 2 else 1) * psi T (j₂ - i₁) (-i₂) j₁ +
          psiPow T (j₁ - i₂) (j₂ - i₁)
      else
        (if -i₁ = j₂ then 2 else 1) * psi T (j₁ - i₂) (-i₁) j₂ +
          (if -i₂ = j₁ then 2 else 1) * psi T (j₂ - i₁) (-i₂) j₁ := by
  by_cases h0 : j₂ - i₁ = 0
  · simp only [h0, ↓reduceIte]
    have hji : j₂ = i₁ := sub_eq_zero.mp h0
    subst hji; exact ncard_pairPowerSet_inter_pairPowerSet_le_of_eq h hi₁ hj₁ hi₂ hj₂ hne
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    have hgen := ncard_pairPowerSet_inter_pairPowerSet_le_general h hk hi₁ hj₁ hi₂ hj₂ hne hle
      (mem_puncturedIcc.mpr ⟨hlo, hhi, h0⟩)
    by_cases hgt : (k₁ : ℤ) + (k₂ : ℤ) < j₁ - i₂
    · simpa only [h0, hgt, ↓reduceIte] using hgen
    · simpa only [h0, hgt, ↓reduceIte, add_zero] using hgen

/-- Literal Lemma 2.12 upper bound when `|T| ≤ 2` (factor `1` on all mixed `ψ` terms). -/
theorem ncard_pairPowerSet_inter_pairPowerSet_le_of_ncard_le_two (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) (hT : T.ncard ≤ 2) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hle : j₂ - i₁ ≤ j₁ - i₂)
    (hmem : j₂ - i₁ ∈ Finset.Icc (-2 * (k₂ : ℤ)) ((k₁ : ℤ) + (k₂ : ℤ))) :
    (pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ j₂).ncard ≤
      if j₂ - i₁ = 0 then psi T (j₁ - i₂) (-i₁) i₁ + (T.ncard - 1) * psiOne T (j₁ - i₂)
      else if (k₁ : ℤ) + (k₂ : ℤ) < j₁ - i₂ then
        psi T (j₁ - i₂) (-i₁) j₂ + psi T (j₂ - i₁) (-i₂) j₁ + psiPow T (j₁ - i₂) (j₂ - i₁)
      else
        psi T (j₁ - i₂) (-i₁) j₂ + psi T (j₂ - i₁) (-i₂) j₁ := by
  have hsub : pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ j₂ ⊆ case4InterSet T i₁ j₁ i₂ j₂ := by
    rintro _ ⟨⟨g₁, hg₁, g₂, hg₂, hg12, rfl⟩, ⟨g₃, hg₃, g₄, hg₄, hg34, heq⟩⟩
    rcases le_or_gt T.ncard 1 with h1 | _
    · exact absurd ((Set.ncard_le_one h.finite_set).mp h1 g₁ hg₁ g₂ hg₂) hg12
    · obtain ⟨a, b, _, hTab⟩ := Set.ncard_eq_two.mp (by omega : T.ncard = 2)
      have hsame : ∀ x y z w : G, x ∈ ({a, b} : Set G) → y ∈ ({a, b} : Set G) →
          z ∈ ({a, b} : Set G) → w ∈ ({a, b} : Set G) → x ≠ y → z ≠ w →
          (z = y ∧ w = x) ∨ (z ≠ y ∧ x ≠ w) := by
        intro x y z w hx hy hz hw hxy hzw
        rcases eq_or_ne z y with rfl | hzy
        · left; refine ⟨rfl, ?_⟩
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hw with rfl | rfl <;>
            first | rfl | exact absurd rfl hxy | exact absurd rfl hzw
        · right; refine ⟨hzy, ?_⟩; intro hxw; subst hxw
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
            first | exact hzy rfl | exact hxy rfl | exact hzw rfl
      rcases hsame g₁ g₂ g₃ g₄ (hTab ▸ hg₁) (hTab ▸ hg₂) (hTab ▸ hg₃) (hTab ▸ hg₄)
          hg12 hg34 with ⟨h32, h41⟩ | ⟨h32, h14⟩
      · have heq' := inter_pairPowerSet_rearrange heq.symm
        rw [h32, h41] at heq'
        refine ⟨g₁, hg₁, g₂, hg₂, hg12, ?_, rfl⟩
        calc g₂ ^ (j₁ - i₂) = g₁ ^ (-i₁) * g₁ ^ j₂ := by rw [zpow_sub, ← zpow_neg, mul_comm, heq']
          _ = g₁ ^ (j₂ - i₁) := by rw [zpow_sub, ← zpow_neg, mul_comm]
      · exact False.elim (inter_pairPowerSet_case1_absurd h hi₁ hj₁ hi₂ hj₂ hne
          hg₁ hg₂ hg₃ hg₄ hg12 h32 h14 (inter_pairPowerSet_rearrange heq.symm))
  have hfin₄ : (case4InterSet T i₁ j₁ i₂ j₂).Finite :=
    ((h.finite_set.prod h.finite_set).image fun p : G × G ↦ p.1 ^ i₁ * p.2 ^ j₁).subset
      (by rintro x ⟨g₁, hg₁, g₂, hg₂, _, _, hx⟩; exact ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, hx.symm⟩)
  have hnc := Set.ncard_le_ncard hsub hfin₄
  by_cases h0 : j₂ - i₁ = 0
  · simp only [h0, ↓reduceIte]
    have hji : j₂ = i₁ := sub_eq_zero.mp h0; subst hji
    exact hnc.trans ((ncard_case4InterSet_zero_le h).trans (Nat.le_add_left _ _))
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    have hS₄ := hnc.trans
      (ncard_case4InterSet_nonzero_le h hk hle (mem_puncturedIcc.mpr ⟨hlo, hhi, h0⟩))
    by_cases hgt : (k₁ : ℤ) + (k₂ : ℤ) < j₁ - i₂ <;>
      simp only [h0, hgt, ↓reduceIte] at hS₄ ⊢ <;> omega

/-- Literal Lemma 2.12 upper bound when `-i₁ ≠ j₂` and `-i₂ ≠ j₁`
(factor `1` on mixed `ψ` terms). -/
theorem ncard_pairPowerSet_inter_pairPowerSet_le_of_ne_neg (h : IsBallTilingSet k₁ k₂ T)
    (hk : k₂ ≤ k₁) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : i₁ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₁ : j₁ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hi₂ : i₂ ∈ puncturedIcc (-(k₁ : ℤ)) (k₂ : ℤ))
    (hj₂ : j₂ ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hn1 : -i₁ ≠ j₂) (hn2 : -i₂ ≠ j₁)
    (hle : j₂ - i₁ ≤ j₁ - i₂)
    (hmem : j₂ - i₁ ∈ Finset.Icc (-2 * (k₂ : ℤ)) ((k₁ : ℤ) + (k₂ : ℤ))) :
    (pairPowerSet T i₁ j₁ ∩ pairPowerSet T i₂ j₂).ncard ≤
      if j₂ - i₁ = 0 then psi T (j₁ - i₂) (-i₁) i₁ + (T.ncard - 1) * psiOne T (j₁ - i₂)
      else if (k₁ : ℤ) + (k₂ : ℤ) < j₁ - i₂ then
        psi T (j₁ - i₂) (-i₁) j₂ + psi T (j₂ - i₁) (-i₂) j₁ + psiPow T (j₁ - i₂) (j₂ - i₁)
      else
        psi T (j₁ - i₂) (-i₁) j₂ + psi T (j₂ - i₁) (-i₂) j₁ := by
  have hle' := ncard_pairPowerSet_inter_pairPowerSet_le h hk hi₁ hj₁ hi₂ hj₂ hne hle hmem
  simp only [hn1, hn2, ↓reduceIte, one_mul] at hle'
  exact hle'

end CommGroup

end IsBallTilingSet

end Papers.arxiv_2505_08495
