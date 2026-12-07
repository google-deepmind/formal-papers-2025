module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Füredi, András Imolay, Ádám
   Schweitzer, "Clique Number of XOR-Powers of Kneser Graphs", arXiv:2510.01509v1,
   https://arxiv.org/abs/2510.01509, DOI: https://doi.org/10.37236/14969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2510_01509.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Lower Bound for Binary XOR-Powers of Kneser Graphs (`arXiv:2510.01509v1`, Section 2.1)

Formalizes the explicit grid-and-complement semi-intersecting hypergraph construction and the
resulting lower bound
`f_2(n, k) ≥ ⌊n / k⌋ + C(2k, k) * k / 2 - k` for all `k ≥ 1` and
`n ≥ (C(2k, k) - 2) * k^2 / 2` from Füredi, Imolay, and Schweitzer (`arXiv:2510.01509v1`), under
standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- **Central binomial parity and positivity**:
  `even_centralBinom_of_pos`, `two_le_centralBinom_of_pos`,
  `two_mul_le_centralBinom_mul_of_pos`.
- **Explicit semi-intersecting construction and clique lower bounds**:
  `exists_isSemiIntersecting_two_lowerBound`, `kneserXorCliqueNum_two_ge`,
  `kneserXorCliqueNum_two_ge_real`, `kneserXorCliqueNum_two_eight_two_ge`.

## Source correspondence

Corresponds to `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`:
- Section 1.2 (`\label{eq11}`): `kneserXorCliqueNum_two_ge`, `kneserXorCliqueNum_two_ge_real`.
- Section 2.1 (`\label{ss_lowerboundconstruction}`):
  `exists_isSemiIntersecting_two_lowerBound`.
-/

public section

namespace Papers.arxiv_2510_01509

open Finset Function

/-! ### 1. Central Binomial Parity, Positivity, and Monotonicity -/

private lemma centralBinom_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 2 * (1 + j) = (2 * j + 1) + 1 := by omega
  have h2 : 1 + j = j + 1 := by omega
  have h3 : 2 * (1 + j) - 1 = 2 * j + 1 := by omega
  have h4 : 1 + j - 1 = j := by omega
  rw [h3, h4, h1, h2, Nat.choose_succ_succ]
  have hsymm : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
    have hs := Nat.choose_symm (by omega : j + 1 ≤ 2 * j + 1)
    rw [show 2 * j + 1 - (j + 1) = j by omega] at hs
    exact hs.symm
  rw [hsymm]
  ring

/-- For `1 ≤ k`, the central binomial coefficient `C(2k, k)` is even. -/
theorem even_centralBinom_of_pos {k : ℕ} (hk : 1 ≤ k) : Even ((2 * k).choose k) := by
  rw [centralBinom_eq_two_mul_pred hk]
  exact ⟨(2 * k - 1).choose (k - 1), by ring⟩

/-- For `1 ≤ k`, the central binomial coefficient satisfies `2 ≤ C(2k, k)`. -/
theorem two_le_centralBinom_of_pos {k : ℕ} (hk : 1 ≤ k) : 2 ≤ (2 * k).choose k := by
  rw [centralBinom_eq_two_mul_pred hk]
  have hpos : 0 < (2 * k - 1).choose (k - 1) := Nat.choose_pos (by omega)
  omega

/-- For `1 ≤ k`, `2 * k ≤ C(2k, k) * k`. -/
theorem two_mul_le_centralBinom_mul_of_pos {k : ℕ} (hk : 1 ≤ k) :
    2 * k ≤ (2 * k).choose k * k :=
  Nat.mul_le_mul_right k (two_le_centralBinom_of_pos hk)

private lemma centralBinom_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (2 * k₁).choose k₁ ≤ (2 * k₂).choose k₂ := by
  induction k₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hstep : (2 * k).choose k ≤ (2 * (k + 1)).choose (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
      exact (Nat.choose_le_choose k (by omega : 2 * k ≤ 2 * k + 1)).trans (Nat.le_add_right _ _)
    exact ih.trans hstep

private lemma six_le_centralBinom_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    6 ≤ (2 * k).choose k := by
  have hc2 : (2 * 2).choose 2 = 6 := by decide
  exact hc2 ▸ centralBinom_mono hk

/-! ### 2. Explicit Grid-and-Complement Construction -/

private lemma odd_card_filter_fin_two {P : Fin 2 → Prop} [DecidablePred P] :
    Odd (Finset.univ.filter P).card ↔ (P 0 ↔ ¬ P 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

section ExplicitConstruction

private noncomputable def rootElem {k : ℕ} (hk : 2 ≤ k) : Fin (2 * k) :=
  ⟨0, by omega⟩

private noncomputable def rootSlices {k : ℕ} (hk : 2 ≤ k) : Finset (Finset (Fin (2 * k))) :=
  ((Finset.univ.erase (rootElem hk)).powersetCard (k - 1)).image (insert (rootElem hk))

private lemma card_rootSlices {k : ℕ} (hk : 2 ≤ k) :
    (rootSlices hk).card = (2 * k - 1).choose (k - 1) := by
  classical
  unfold rootSlices
  let S0 := (Finset.univ.erase (rootElem hk)).powersetCard (k - 1)
  have hinj : Set.InjOn (insert (rootElem hk)) (S0 : Set (Finset (Fin (2 * k)))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 : rootElem hk ∉ s₁ := fun hm ↦
      (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hs₁)).1 hm)).1 rfl
    have h2 : rootElem hk ∉ s₂ := fun hm ↦
      (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hs₂)).1 hm)).1 rfl
    have he := congrArg (fun t ↦ t.erase (rootElem hk)) heq
    simpa [erase_insert h1, erase_insert h2] using he
  rw [card_image_of_injOn hinj, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

private lemma mem_rootSlices_spec {k : ℕ} (hk : 2 ≤ k) {H : Finset (Fin (2 * k))}
    (hH : H ∈ rootSlices hk) : rootElem hk ∈ H ∧ H.card = k := by
  unfold rootSlices at hH
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hH
  obtain ⟨hsub, hscard⟩ := mem_powersetCard.mp hs
  have hnot : rootElem hk ∉ s := fun hm ↦ (mem_erase.mp (hsub hm)).1 rfl
  refine ⟨mem_insert_self _ _, ?_⟩
  rw [card_insert_of_notMem hnot, hscard]
  omega

private noncomputable def firstSlice {k : ℕ} (hk : 2 ≤ k) : Finset (Fin (2 * k)) :=
  Finset.univ.map (Fin.castLEEmb (by omega : k ≤ 2 * k))

private lemma firstSlice_mem_rootSlices {k : ℕ} (hk : 2 ≤ k) :
    firstSlice hk ∈ rootSlices hk := by
  unfold rootSlices
  refine mem_image.mpr ⟨(firstSlice hk).erase (rootElem hk), ?_, ?_⟩
  · rw [mem_powersetCard]
    refine ⟨fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩, ?_⟩
    have hmem : rootElem hk ∈ firstSlice hk := by
      unfold firstSlice rootElem
      exact mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
    rw [card_erase_of_mem hmem]
    simp [firstSlice]
  · refine insert_erase ?_
    unfold firstSlice rootElem
    exact mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩

private lemma card_remSlices {k : ℕ} (hk : 2 ≤ k) :
    ((rootSlices hk).erase (firstSlice hk)).card = (2 * k - 1).choose (k - 1) - 1 := by
  rw [card_erase_of_mem (firstSlice_mem_rootSlices hk), card_rootSlices hk]

private noncomputable def gridRow (m1 d k : ℕ) (i : Fin m1) (r : Fin k) :
    Finset ((Fin m1 × Fin k × Fin k) ⊕ (Fin d × Fin k)) :=
  Finset.univ.map ⟨fun c : Fin k ↦ Sum.inl (i, r, c),
    fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2⟩

private noncomputable def gridCol (m1 d k : ℕ) (i : Fin m1) (c : Fin k) :
    Finset ((Fin m1 × Fin k × Fin k) ⊕ (Fin d × Fin k)) :=
  Finset.univ.map ⟨fun r : Fin k ↦ Sum.inl (i, r, c),
    fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).1⟩

private noncomputable def extraBlock (m1 d k : ℕ) (j : Fin d) :
    Finset ((Fin m1 × Fin k × Fin k) ⊕ (Fin d × Fin k)) :=
  Finset.univ.map ⟨fun t : Fin k ↦ Sum.inr (j, t),
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩

private lemma exists_isSemiIntersecting_fin_prod_of_two_le {n k : ℕ} (hk : 2 ≤ k)
    (hn : ((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n) :
    ∃ 𝒮 : Finset (Finset (Fin 2 × Fin n)),
      IsSemiIntersecting
        (fun i : Fin 2 ↦ Finset.univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩) k 𝒮 ∧
        𝒮.card = n / k + ((2 * k).choose k * k / 2 - k) := by
  classical
  let m := (2 * k - 1).choose (k - 1)
  have h2m : (2 * k).choose k = 2 * m := centralBinom_eq_two_mul_pred (by omega)
  have hm3 : 3 ≤ m := by
    have h6 := six_le_centralBinom_of_two_le hk
    omega
  let m1 := m - 1
  have hm1_ge : 2 ≤ m1 := by omega
  have hbound_eq : ((2 * k).choose k - 2) * k ^ 2 / 2 = m1 * k ^ 2 := by
    have hsub : (2 * k).choose k - 2 = 2 * m1 := by omega
    rw [hsub, show 2 * m1 * k ^ 2 = 2 * (m1 * k ^ 2) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have hm1k2_le : m1 * k ^ 2 ≤ n := hbound_eq ▸ hn
  have h2k_le_n : 2 * k ≤ n := by
    have h1 : 2 * k ≤ 2 * k ^ 2 := by nlinarith
    have h2 : 2 * k ^ 2 ≤ m1 * k ^ 2 := Nat.mul_le_mul_right _ hm1_ge
    exact h1.trans (h2.trans hm1k2_le)
  have hm1k_le_div : m1 * k ≤ n / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    simpa [pow_two, mul_assoc] using hm1k2_le
  let d := n / k - m1 * k
  have hB_le : m1 * (k * k) + d * k ≤ n := by
    have hd_add : m1 * k + d = n / k := Nat.add_sub_of_le hm1k_le_div
    calc
      m1 * (k * k) + d * k = (m1 * k + d) * k := by ring
      _ = n / k * k := by rw [hd_add]
      _ ≤ n := Nat.div_mul_le_self n k
  -- Index `H_i` and `G_i` inside `Fin (2 * k)`
  let rem := (rootSlices hk).erase (firstSlice hk)
  have hrem_card : Fintype.card rem = m1 := by
    rw [Fintype.card_coe, card_remSlices hk]
  let eH : Fin m1 ≃ rem := (Fintype.equivFinOfCardEq hrem_card).symm
  let H : Fin m1 → Finset (Fin (2 * k)) := fun i ↦ (eH i).1
  let G : Fin m1 → Finset (Fin (2 * k)) := fun i ↦ Finset.univ \ H i
  let H₁ : Finset (Fin (2 * k)) := firstSlice hk
  let a₀ : Fin (2 * k) := rootElem hk
  have hH₁_spec : a₀ ∈ H₁ ∧ H₁.card = k :=
    mem_rootSlices_spec hk (firstSlice_mem_rootSlices hk)
  have hH_spec (i : Fin m1) : a₀ ∈ H i ∧ (H i).card = k ∧ H i ≠ H₁ := by
    have hmem := mem_erase.mp (eH i).2
    exact ⟨(mem_rootSlices_spec hk hmem.2).1, (mem_rootSlices_spec hk hmem.2).2, hmem.1⟩
  have hG_card (i : Fin m1) : (G i).card = k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (hH_spec i).2.1]
    omega
  have ha₀_not_G (i : Fin m1) : a₀ ∉ G i := fun hg ↦ (mem_sdiff.mp hg).2 (hH_spec i).1
  have hH_inj : Injective H := fun i₁ i₂ heq ↦ eH.injective (Subtype.ext heq)
  have hGG_nd (i₁ i₂ : Fin m1) : ¬ Disjoint (G i₁) (G i₂) := by
    intro hdisj
    have hsub : G i₁ ∪ G i₂ ⊆ Finset.univ.erase a₀ := by
      intro x hx
      refine mem_erase.mpr ⟨?_, mem_univ x⟩
      rintro rfl
      rcases mem_union.mp hx with h1 | h2
      · exact ha₀_not_G i₁ h1
      · exact ha₀_not_G i₂ h2
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hG_card i₁, hG_card i₂,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
    omega
  have hHG_disj_iff (i₁ i₂ : Fin m1) : Disjoint (H i₁) (G i₂) ↔ i₁ = i₂ := by
    refine ⟨fun hdisj ↦ hH_inj ?_, fun heq ↦ heq ▸ disjoint_sdiff_self_right⟩
    refine eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [(hH_spec i₁).2.1, (hH_spec i₂).2.1])
    by_contra hx2
    exact disjoint_left.mp hdisj hx (mem_sdiff.mpr ⟨mem_univ x, hx2⟩)
  have hH₁G_nd (i : Fin m1) : ¬ Disjoint H₁ (G i) := by
    intro hdisj
    have heq : H₁ = H i := by
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hH₁_spec.2, (hH_spec i).2.1])
      by_contra hxi
      exact disjoint_left.mp hdisj hx (mem_sdiff.mpr ⟨mem_univ x, hxi⟩)
    exact (hH_spec i).2.2 heq.symm
  -- Embed `Fin (2 * k)` into `A 0` and `β` into `A 1`
  let A : Fin 2 → Finset (Fin 2 × Fin n) :=
    fun t ↦ Finset.univ.map ⟨Prod.mk t, Prod.mk_right_injective t⟩
  let β := (Fin m1 × Fin k × Fin k) ⊕ (Fin d × Fin k)
  have hβ_card : Fintype.card β = m1 * (k * k) + d * k := by
    simp [β]
  let embB : β ↪ Fin n :=
    (Fintype.equivFinOfCardEq hβ_card).toEmbedding.trans (Fin.castLEEmb hB_le)
  let map0 : Fin (2 * k) ↪ Fin 2 × Fin n :=
    (Fin.castLEEmb h2k_le_n).trans ⟨Prod.mk 0, Prod.mk_right_injective 0⟩
  let map1 : β ↪ Fin 2 × Fin n :=
    embB.trans ⟨Prod.mk 1, Prod.mk_right_injective 1⟩
  have hinter0 (X : Finset (Fin (2 * k))) (Y : Finset β) :
      (X.map map0 ∪ Y.map map1) ∩ A 0 = X.map map0 := by
    ext ⟨t, u⟩
    simp only [mem_inter, mem_union, mem_map, mem_univ, true_and, map0, map1, A,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, hx, h1, h2⟩ | ⟨y, _, h1, _⟩, _, rfl, rfl⟩
      · exact ⟨x, hx, h1, h2⟩
      · exact absurd h1 (by decide)
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨Or.inl ⟨x, hx, rfl, rfl⟩, ⟨Fin.castLEEmb h2k_le_n x, rfl, rfl⟩⟩
  have hinter1 (X : Finset (Fin (2 * k))) (Y : Finset β) :
      (X.map map0 ∪ Y.map map1) ∩ A 1 = Y.map map1 := by
    ext ⟨t, u⟩
    simp only [mem_inter, mem_union, mem_map, mem_univ, true_and, map0, map1, A,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, _, h1, _⟩ | ⟨y, hy, h1, h2⟩, _, rfl, rfl⟩
      · exact absurd h1 (by decide)
      · exact ⟨y, hy, h1, h2⟩
    · rintro ⟨y, hy, rfl, rfl⟩
      exact ⟨Or.inr ⟨y, hy, rfl, rfl⟩, ⟨embB y, rfl, rfl⟩⟩
  -- Grid disjointness and injectivity on `β`
  let row := gridRow m1 d k
  let col := gridCol m1 d k
  let blk := extraBlock m1 d k
  have c₀ : Fin k := ⟨0, by omega⟩
  have hrow_disj {p₁ p₂ : Fin m1 × Fin k} (hne : p₁ ≠ p₂) :
      Disjoint (row p₁.1 p₁.2) (row p₂.1 p₂.2) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨c₁, -, rfl⟩ := mem_map.mp hz1
    obtain ⟨c₂, -, heq⟩ := mem_map.mp hz2
    have h := (Sum.inl.inj heq).symm
    exact hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
  have hrow_inj {p₁ p₂ : Fin m1 × Fin k} (heq : row p₁.1 p₁.2 = row p₂.1 p₂.2) : p₁ = p₂ := by
    by_contra hne
    have hmem : Sum.inl (p₁.1, p₁.2, c₀) ∈ row p₁.1 p₁.2 :=
      mem_map.mpr ⟨c₀, mem_univ c₀, rfl⟩
    exact disjoint_left.mp (hrow_disj hne) hmem (heq ▸ hmem)
  have hcol_disj {p₁ p₂ : Fin m1 × Fin k} (hne : p₁ ≠ p₂) :
      Disjoint (col p₁.1 p₁.2) (col p₂.1 p₂.2) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨r₁, -, rfl⟩ := mem_map.mp hz1
    obtain ⟨r₂, -, heq⟩ := mem_map.mp hz2
    have h := (Sum.inl.inj heq).symm
    exact hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
  have hcol_inj {p₁ p₂ : Fin m1 × Fin k} (heq : col p₁.1 p₁.2 = col p₂.1 p₂.2) : p₁ = p₂ := by
    by_contra hne
    have hmem : Sum.inl (p₁.1, c₀, p₁.2) ∈ col p₁.1 p₁.2 :=
      mem_map.mpr ⟨c₀, mem_univ c₀, rfl⟩
    exact disjoint_left.mp (hcol_disj hne) hmem (heq ▸ hmem)
  have hblk_disj {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) : Disjoint (blk j₁) (blk j₂) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨t₁, -, rfl⟩ := mem_map.mp hz1
    obtain ⟨t₂, -, heq⟩ := mem_map.mp hz2
    exact hne (Prod.mk.inj (Sum.inr.inj heq).symm).1
  have hblk_inj {j₁ j₂ : Fin d} (heq : blk j₁ = blk j₂) : j₁ = j₂ := by
    by_contra hne
    have hmem : Sum.inr (j₁, c₀) ∈ blk j₁ := mem_map.mpr ⟨c₀, mem_univ c₀, rfl⟩
    exact disjoint_left.mp (hblk_disj hne) hmem (heq ▸ hmem)
  have hrow_col_nd_iff (i₁ i₂ : Fin m1) (r c : Fin k) :
      ¬ Disjoint (row i₁ r) (col i₂ c) ↔ i₁ = i₂ := by
    constructor
    · intro hnd
      obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp hnd
      obtain ⟨_, -, rfl⟩ := mem_map.mp hz1
      obtain ⟨_, -, heq⟩ := mem_map.mp hz2
      exact (Prod.mk.inj (Sum.inl.inj heq)).1.symm
    · rintro rfl
      refine not_disjoint_iff.mpr ⟨Sum.inl (i₁, r, c), ?_, ?_⟩
      · exact mem_map.mpr ⟨c, mem_univ c, rfl⟩
      · exact mem_map.mpr ⟨r, mem_univ r, rfl⟩
  have hrow_blk_disj (i : Fin m1) (r : Fin k) (j : Fin d) : Disjoint (row i r) (blk j) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, -, rfl⟩ := mem_map.mp hz1
    obtain ⟨_, -, heq⟩ := mem_map.mp hz2
    nomatch heq
  have hcol_blk_disj (i : Fin m1) (c : Fin k) (j : Fin d) : Disjoint (col i c) (blk j) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, -, rfl⟩ := mem_map.mp hz1
    obtain ⟨_, -, heq⟩ := mem_map.mp hz2
    nomatch heq
  -- Assemble the 3-part family indexed by `γ`
  let γ := (Fin m1 × Fin k) ⊕ (Fin m1 × Fin k) ⊕ Fin d
  let part0 : γ → Finset (Fin (2 * k))
    | Sum.inl p => H p.1
    | Sum.inr (Sum.inl p) => G p.1
    | Sum.inr (Sum.inr _) => H₁
  let part1 : γ → Finset β
    | Sum.inl p => row p.1 p.2
    | Sum.inr (Sum.inl p) => col p.1 p.2
    | Sum.inr (Sum.inr j) => blk j
  let mkSet (u : γ) : Finset (Fin 2 × Fin n) := (part0 u).map map0 ∪ (part1 u).map map1
  have hmkSet_inj : Injective mkSet := by
    intro u v huv
    have h0 : part0 u = part0 v := Finset.map_injective map0 (by
      simpa [mkSet, hinter0] using congrArg (· ∩ A 0) huv)
    have h1 : part1 u = part1 v := Finset.map_injective map1 (by
      simpa [mkSet, hinter1] using congrArg (· ∩ A 1) huv)
    rcases u with p₁ | (p₁ | j₁) <;> rcases v with p₂ | (p₂ | j₂) <;>
      dsimp only [part0, part1] at h0 h1
    · exact congrArg Sum.inl (hrow_inj h1)
    · exfalso; exact ha₀_not_G p₂.1 (h0 ▸ (hH_spec p₁.1).1)
    · exfalso; exact (hH_spec p₁.1).2.2 h0
    · exfalso; exact ha₀_not_G p₁.1 (h0.symm ▸ (hH_spec p₂.1).1)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hcol_inj h1)
    · exfalso; exact ha₀_not_G p₁.1 (h0.symm ▸ hH₁_spec.1)
    · exfalso; exact (hH_spec p₂.1).2.2 h0.symm
    · exfalso; exact ha₀_not_G p₂.1 (h0 ▸ hH₁_spec.1)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hblk_inj h1)
  let 𝒮 : Finset (Finset (Fin 2 × Fin n)) := Finset.univ.map ⟨mkSet, hmkSet_inj⟩
  have hdisj_A : Pairwise (Disjoint on A) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    obtain ⟨_, -, rfl⟩ := mem_map.mp hxi
    obtain ⟨_, -, heq⟩ := mem_map.mp hxj
    exact hij (congrArg Prod.fst heq).symm
  refine ⟨𝒮, (isSemiIntersecting_iff A k 𝒮).mpr ⟨hdisj_A, ?_, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨u, -, rfl⟩ := mem_map.mp hS
    dsimp only [Function.Embedding.coeFn_mk]
    refine ⟨?_, fun t ↦ ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx0 | hx1
      · obtain ⟨y, -, rfl⟩ := mem_map.mp hx0
        exact mem_biUnion.mpr ⟨0, mem_univ 0, mem_map.mpr ⟨Fin.castLEEmb h2k_le_n y, mem_univ _,
          rfl⟩⟩
      · obtain ⟨y, -, rfl⟩ := mem_map.mp hx1
        exact mem_biUnion.mpr ⟨1, mem_univ 1, mem_map.mpr ⟨embB y, mem_univ _, rfl⟩⟩
    · fin_cases t
      · simp only [mkSet, Fin.zero_eta, hinter0, card_map]
        rcases u with p | (p | _)
        · exact (hH_spec p.1).2.1
        · exact hG_card p.1
        · exact hH₁_spec.2
      · simp only [mkSet, Fin.mk_one, hinter1, card_map]
        rcases u with p | (p | j) <;> simp [part1, row, col, blk, gridRow, gridCol, extraBlock]
  · intro S hS T hT hST
    obtain ⟨u, -, rfl⟩ := mem_map.mp hS
    obtain ⟨v, -, rfl⟩ := mem_map.mp hT
    dsimp only [Function.Embedding.coeFn_mk] at hST ⊢
    have huv : u ≠ v := fun heq ↦ hST (congrArg mkSet heq)
    rw [odd_card_filter_fin_two]
    simp only [mkSet, hinter0, hinter1, disjoint_map]
    rcases u with p₁ | (p₁ | j₁) <;> rcases v with p₂ | (p₂ | j₂)
    · have hp : p₁ ≠ p₂ := fun h ↦ huv (congrArg Sum.inl h)
      have hnd0 : ¬ Disjoint (H p₁.1) (H p₂.1) :=
        not_disjoint_iff.mpr ⟨a₀, (hH_spec p₁.1).1, (hH_spec p₂.1).1⟩
      have hd1 : Disjoint (row p₁.1 p₁.2) (row p₂.1 p₂.2) := hrow_disj hp
      simp [part0, part1, hnd0, hd1]
    · simp only [part0, part1, hHG_disj_iff, hrow_col_nd_iff]
    · have hnd0 : ¬ Disjoint (H p₁.1) H₁ :=
        not_disjoint_iff.mpr ⟨a₀, (hH_spec p₁.1).1, hH₁_spec.1⟩
      simp [part0, part1, hnd0, hrow_blk_disj]
    · simp only [part0, part1]
      rw [disjoint_comm (a := G p₁.1), hHG_disj_iff, disjoint_comm (a := col p₁.1 p₁.2),
        hrow_col_nd_iff, eq_comm]
    · have hp : p₁ ≠ p₂ := fun h ↦ huv (congrArg (Sum.inr ∘ Sum.inl) h)
      simp [part0, part1, hGG_nd p₁.1 p₂.1, hcol_disj hp]
    · have hnd0 : ¬ Disjoint (G p₁.1) H₁ := fun hd ↦ hH₁G_nd p₁.1 hd.symm
      simp [part0, part1, hnd0, hcol_blk_disj]
    · have hnd0 : ¬ Disjoint H₁ (H p₂.1) :=
        not_disjoint_iff.mpr ⟨a₀, hH₁_spec.1, (hH_spec p₂.1).1⟩
      simp [part0, part1, hnd0, (hrow_blk_disj p₂.1 p₂.2 j₁).symm]
    · simp [part0, part1, hH₁G_nd p₂.1, (hcol_blk_disj p₂.1 p₂.2 j₁).symm]
    · have hj : j₁ ≠ j₂ := fun h ↦ huv (congrArg (Sum.inr ∘ Sum.inr) h)
      have hne0 : H₁ ≠ ∅ := nonempty_iff_ne_empty.mp ⟨a₀, hH₁_spec.1⟩
      simp [part0, part1, hne0, hblk_disj hj]
  · have hγ : Fintype.card γ = m1 * k + (m1 * k + d) := by
      simp [γ]
    have hdiv_eq : (2 * k).choose k * k / 2 = m * k := by
      rw [h2m, show 2 * m * k = 2 * (m * k) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [card_map, card_univ, hγ, hdiv_eq]
    have hd_add : m1 * k + d = n / k := Nat.add_sub_of_le hm1k_le_div
    have hm1_mul : m1 * k = m * k - k := by
      rw [show m1 = m - 1 from rfl, Nat.sub_mul, one_mul]
    omega

end ExplicitConstruction

/-! ### 3. Public Semi-Intersecting Construction and Clique Number Lower Bounds -/

private lemma exists_isSemiIntersecting_fin_prod_lowerBound {n k : ℕ} (hk : 1 ≤ k)
    (hn : ((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n) :
    ∃ 𝒮 : Finset (Finset (Fin 2 × Fin n)),
      IsSemiIntersecting
        (fun i : Fin 2 ↦ Finset.univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩) k 𝒮 ∧
        𝒮.card = n / k + ((2 * k).choose k * k / 2 - k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨𝒮, h𝒮, hcard⟩ := exists_isSemiIntersecting_card_eq_kneserXorCliqueNum 2 n 1
    refine ⟨𝒮, h𝒮, ?_⟩
    have hc1 : (2 * 1).choose 1 = 2 := by decide
    rw [hcard, kneserXorCliqueNum_two_one, hc1]
    simp
  · exact exists_isSemiIntersecting_fin_prod_of_two_le hk2 hn

/-- Explicit semi-intersecting hypergraph lower-bound construction: on any two disjoint `n`-element
base sets `A 0` and `A 1`, if `1 ≤ k` and `((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n`, there exists a
`2`-semi-intersecting family `𝒮` with parameter `k` of cardinality
`n / k + ((2 * k).choose k * k / 2 - k)`. -/
theorem exists_isSemiIntersecting_two_lowerBound {α : Type*} [DecidableEq α]
    {A : Fin 2 → Finset α} {n k : ℕ} (hdisj : Pairwise (Disjoint on A))
    (hcard : ∀ i, (A i).card = n) (hk : 1 ≤ k)
    (hn : ((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n) :
    ∃ 𝒮 : Finset (Finset α),
      IsSemiIntersecting A k 𝒮 ∧ 𝒮.card = n / k + ((2 * k).choose k * k / 2 - k) := by
  obtain ⟨𝒮₀, h𝒮₀, hcard₀⟩ := exists_isSemiIntersecting_fin_prod_lowerBound hk hn
  obtain ⟨C, hC⟩ := exists_isNClique_piXorProd_of_isSemiIntersecting h𝒮₀
    (n := fun _ ↦ n) (fun _ ↦ by simp)
  exact hcard₀ ▸ exists_isSemiIntersecting_of_isNClique_piXorProd hdisj hcard hC

/-- Natural-number lower bound for binary XOR powers of Kneser graphs: for all `1 ≤ k` and
`((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n`,
`n / k + ((2 * k).choose k * k / 2 - k) ≤ kneserXorCliqueNum 2 n k`. -/
theorem kneserXorCliqueNum_two_ge {n k : ℕ} (hk : 1 ≤ k)
    (hn : ((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n) :
    n / k + ((2 * k).choose k * k / 2 - k) ≤ kneserXorCliqueNum 2 n k := by
  obtain ⟨𝒮, h𝒮, hcard⟩ := exists_isSemiIntersecting_fin_prod_lowerBound hk hn
  exact hcard ▸ card_le_kneserXorCliqueNum_of_isSemiIntersecting h𝒮 (Fintype.card_fin 2)
    (fun _ ↦ by simp)

/-- Real-valued lower bound for binary XOR powers of Kneser graphs: for all `1 ≤ k` and
`(1 / 2) * (C(2k, k) - 2) * k ^ 2 ≤ n`,
`⌊n / k⌋ + C(2k, k) * (k / 2) - k ≤ f_2(n, k)`. -/
theorem kneserXorCliqueNum_two_ge_real {n k : ℕ} (hk : 1 ≤ k)
    (hn : (1 / 2 : ℝ) * (((2 * k).choose k : ℝ) - 2) * (k : ℝ) ^ 2 ≤ (n : ℝ)) :
    ((n / k : ℕ) : ℝ) + ((2 * k).choose k : ℝ) * ((k : ℝ) / 2) - (k : ℝ) ≤
      (kneserXorCliqueNum 2 n k : ℝ) := by
  obtain ⟨m, hm⟩ := even_centralBinom_of_pos hk
  have h2m : (2 * k).choose k = 2 * m := by omega
  have hm1 : 1 ≤ m := by
    have h2 := two_le_centralBinom_of_pos hk
    omega
  have hthresh_nat : ((2 * k).choose k - 2) * k ^ 2 / 2 = (m - 1) * k ^ 2 := by
    rw [h2m, show 2 * m - 2 = 2 * (m - 1) by omega,
      show 2 * (m - 1) * k ^ 2 = 2 * ((m - 1) * k ^ 2) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have hthresh_real :
      ((((2 * k).choose k - 2) * k ^ 2 / 2 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * (((2 * k).choose k : ℝ) - 2) * (k : ℝ) ^ 2 := by
    rw [hthresh_nat, h2m]
    push_cast
    rw [Nat.cast_sub hm1]
    push_cast
    ring
  have hn_nat : ((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n := by
    exact_mod_cast hthresh_real.trans_le hn
  have hbound := kneserXorCliqueNum_two_ge hk hn_nat
  have hval_nat : (2 * k).choose k * k / 2 - k = m * k - k := by
    rw [h2m, show 2 * m * k = 2 * (m * k) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hkm : k ≤ m * k := by simpa using Nat.mul_le_mul_right k hm1
  have hlhs_real :
      ((n / k + ((2 * k).choose k * k / 2 - k) : ℕ) : ℝ) =
        ((n / k : ℕ) : ℝ) + ((2 * k).choose k : ℝ) * ((k : ℝ) / 2) - (k : ℝ) := by
    rw [hval_nat, Nat.cast_add, Nat.cast_sub hkm, h2m]
    push_cast
    ring
  exact hlhs_real ▸ (by exact_mod_cast hbound)

/-- Concrete non-vacuity witness at `n = 8, k = 2`: `8 ≤ kneserXorCliqueNum 2 8 2`
(`⌊8 / 2⌋ + C(4, 2) * 2 / 2 - 2 = 4 + 6 - 2 = 8`, at the threshold `(6 - 2) * 4 / 2 = 8`). -/
theorem kneserXorCliqueNum_two_eight_two_ge : 8 ≤ kneserXorCliqueNum 2 8 2 := by
  have h := kneserXorCliqueNum_two_ge (n := 8) (k := 2) (by decide) (by decide)
  have heval : 8 / 2 + ((2 * 2).choose 2 * 2 / 2 - 2) = 8 := by decide
  rwa [heval] at h

end Papers.arxiv_2510_01509
