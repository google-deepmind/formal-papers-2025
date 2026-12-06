module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.EmbeddingFreeGroup
public import Papers.arxiv_2501_14463.EggExistence
public import Papers.arxiv_2501_14463.Examples
public import Papers.arxiv_2501_14463.Ryan
public import PaperLib.GroupTheory.Amenable.TranslationLike
public import PaperLib.GroupTheory.Growth.LinearGrowth

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Embeddings Under Strong TMP: Non-Locally-Finite and Nonamenable Groups

This module formalizes Section 6.2 (lines 1805–1972) and Main Theorem D (lines 246–255) of
Barbieri, Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly irreducible
subshift on a group"* (`arXiv:2501.14463v1`), under standard Lean axioms.

## Main declarations

* Word-metric `$m$-separated` and `$m$-covering` sets (`main.tex:1808–1813`):
  `IsWordSeparated`, `IsWordCovering`, `isWordCovering_of_maximal_isWordSeparated`, and
  `exists_isWordSeparated_and_isWordCovering`.
* Lemma 6.5 (bounded-displacement bijection onto `$m$-covering` sets via Hall's matching theorem
  and relational Schröder–Bernstein):
  `lem_fat_nonamenable` and `lem_fat_nonamenable_of_not_amenable`.
* Theorem 6.6 (Whyte's 1999 characterization of nonamenable finitely generated groups via
  translation-like actions of `FreeGroup (Fin 2)`, proved unconditionally under standard Lean axioms
  in `PaperLib.GroupTheory.Amenable.TranslationLike`):
  `thm_whyte_1999` and `thm_whyte_1999_amenable`.
* Lemma 6.7 (inflated geometric copies of `FreeGroup (Fin k)` in nonamenable finitely generated
  groups): `lem_fat_whyte` and `lem_fat_whyte_of_not_amenable`.
* Theorem 6.8 (finitely generated strong-TMP embedding theorem via egg-model conveyor belts with
  bounded directions):
  `thm_embeddingF2_finitely_gen_part_one`, `thm_embeddingF2_finitely_gen_part_two`, and
  `thm_embeddingF2_finitely_gen`.
* Main Theorem D (general non-locally-finite and nonamenable strong-TMP embedding theorem and
  Section 1 full-shift necessity and universality corollaries):
  `thm_embedding_F2_part_one`, `thm_embedding_F2_part_two`, `thm_embedding_F2_part_two_amenable`,
  `thm_embedding_F2`, `thm_embedding_F2_fullShiftAut`,
  `isOfFinOrder_aut_fullShift_of_isLocallyFinite`,
  `not_exists_int_embed_aut_fullShift_of_isLocallyFinite`,
  `not_exists_aut_fullShift_Z_embed_of_isLocallyFinite`,
  `cor_embed_fullShift_Z_of_not_locallyFinite`, and
  `cor_embed_fullShift_freeGroup_universal`.

## Axiom disclosure

* Every declaration in this module—including `thm_whyte_1999`, `lem_fat_whyte`, and Part (2) of
  `thm_embeddingF2_finitely_gen` / `thm_embedding_F2` via
  `Group.whyte_not_hasFoelnerSets_hasTranslationLike_freeGroup` (K. Whyte, *Duke Math. J.* 99(1),
  1999, 93–112, Theorem 6.1, proved unconditionally in
  `PaperLib.GroupTheory.Amenable.TranslationLike`)—is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms.

## Formalization Notes

* In the proof of Lemma 6.5 (`main.tex:1833–1834`), for an element `x ∈ A * B(C₀ * m)` covered by
  `δ ∈ Δ` with `d_S(δ, x) ≤ m`, the triangle inequality places `δ` in `A * B((C₀ + 1) * m)` rather
  than `A * B(C₀ * m)`; choosing `C = C₀ + 1` leaves the lemma statement unchanged. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise symmDiff

/-! ### 1. Word-separated and word-covering subsets (`main.tex:1808–1813`) -/

section SeparatedCovering

variable {G : Type*} [Group G]

/-- A subset `Δ ⊆ G` is **`m`-separated** with respect to `S ⊆ G` (`main.tex:1810`) if
`m ≤ wordLength S (g⁻¹ * h)` for all distinct `g, h ∈ Δ`. -/
@[nolint defsWithUnderscore]
def IsWordSeparated (S : Set G) (m : ℕ) (Δ : Set G) : Prop :=
  Δ.Pairwise fun g h ↦ m ≤ Group.wordLength S (g⁻¹ * h)

/-- Definitional expansion of `IsWordSeparated`. -/
theorem isWordSeparated_def (S : Set G) (m : ℕ) (Δ : Set G) :
    IsWordSeparated S m Δ = Δ.Pairwise (fun g h ↦ m ≤ Group.wordLength S (g⁻¹ * h)) := (rfl)

/-- Logical characterization of `IsWordSeparated`. -/
@[simp]
theorem isWordSeparated_iff {S : Set G} {m : ℕ} {Δ : Set G} :
    IsWordSeparated S m Δ ↔
      ∀ g ∈ Δ, ∀ h ∈ Δ, g ≠ h → m ≤ Group.wordLength S (g⁻¹ * h) := Iff.rfl

/-- A subset `Δ ⊆ G` is **`m`-covering** with respect to `S ⊆ G` (`main.tex:1811`) if every
`h ∈ G` lies at word distance at most `m` from some `g ∈ Δ`. -/
@[nolint defsWithUnderscore]
def IsWordCovering (S : Set G) (m : ℕ) (Δ : Set G) : Prop :=
  ∀ h : G, ∃ g ∈ Δ, Group.wordLength S (g⁻¹ * h) ≤ m

/-- Definitional expansion of `IsWordCovering`. -/
theorem isWordCovering_def (S : Set G) (m : ℕ) (Δ : Set G) :
    IsWordCovering S m Δ = ∀ h : G, ∃ g ∈ Δ, Group.wordLength S (g⁻¹ * h) ≤ m := (rfl)

/-- Logical characterization of `IsWordCovering`. -/
@[simp]
theorem isWordCovering_iff {S : Set G} {m : ℕ} {Δ : Set G} :
    IsWordCovering S m Δ ↔ ∀ h : G, ∃ g ∈ Δ, Group.wordLength S (g⁻¹ * h) ≤ m := Iff.rfl

/-- Remark (`main.tex:1813`): every maximal `m`-separated subset `Δ ⊆ G` is `m`-covering. -/
theorem isWordCovering_of_maximal_isWordSeparated {S : Set G} {m : ℕ} {Δ : Set G}
    (hmax : Maximal (IsWordSeparated S m) Δ) : IsWordCovering S m Δ := by
  intro h
  by_cases hh : h ∈ Δ
  · exact ⟨h, hh, by simp [Group.wordLength_one]⟩
  · by_contra hno
    push Not at hno
    have hins : IsWordSeparated S m (insert h Δ) := by
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxΔ <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyΔ
      · exact False.elim (hxy rfl)
      · have hsym : Group.wordLength S (x⁻¹ * y) = Group.wordLength S (y⁻¹ * x) := by
          rw [← Group.wordLength_inv, mul_inv_rev, inv_inv]
        rw [hsym]
        exact le_of_lt (hno y hyΔ)
      · exact le_of_lt (hno x hxΔ)
      · exact hmax.prop hxΔ hyΔ hxy
    exact hh (hmax.le_of_ge hins (Set.subset_insert h Δ) (Set.mem_insert h Δ))

/-- Existence of a subset `Δ ⊆ G` that is simultaneously `m`-separated and `m`-covering
(`main.tex:1813, 1858`), proved via Zorn's lemma. -/
theorem exists_isWordSeparated_and_isWordCovering (S : Set G) (m : ℕ) :
    ∃ Δ : Set G, IsWordSeparated S m Δ ∧ IsWordCovering S m Δ := by
  have hzorn : ∃ Δ : Set G, Maximal (IsWordSeparated S m) Δ := by
    refine zorn_subset {A : Set G | IsWordSeparated S m A} fun c hc hchain ↦
      ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro x ⟨A₁, hA₁, hx₁⟩ y ⟨A₂, hA₂, hy₂⟩ hxy
    rcases hchain.total hA₁ hA₂ with h12 | h21
    · exact hc hA₂ (h12 hx₁) hy₂ hxy
    · exact hc hA₁ hx₁ (h21 hy₂) hxy
  obtain ⟨Δ, hmax⟩ := hzorn
  exact ⟨Δ, hmax.prop, isWordCovering_of_maximal_isWordSeparated hmax⟩

end SeparatedCovering

/-! ### 2. Lemma 6.5 (`lem_fat_nonamenable`), Whyte's Theorem, and Lemma 6.7 (`lem_fat_whyte`) -/

section NonamenableGeometry

private theorem card_wordBall_le_pow {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) : ∀ n : ℕ, (Group.wordBall S n).card ≤ (Group.symmUnitFinset S).card ^ n
  | 0 => by simp [Group.wordBall_zero]
  | n + 1 => by
    rw [Group.wordBall_add, Group.wordBall_one, pow_succ]
    exact Finset.card_mul_le.trans
      (Nat.mul_le_mul_right _ (card_wordBall_le_pow S n))

private theorem two_pow_mul_card_le_wordBall_mul {G : Type*} [Group G] [DecidableEq G]
    {S T₀ : Finset G} {t₁ : ℕ} (hT₀_sub : T₀ ⊆ Group.wordBall S t₁)
    (hdouble : ∀ F : Finset G, F.Nonempty → 2 * F.card < (F * T₀).card) :
    ∀ (q : ℕ) (F : Finset G), 2 ^ q * F.card ≤ (F * Group.wordBall S (q * t₁)).card
  | 0, F => by
    simp only [pow_zero, one_mul, zero_mul, Group.wordBall_zero]
    refine Finset.card_le_card fun x hx ↦ Finset.mem_mul.mpr ⟨x, hx, 1, by simp, mul_one x⟩
  | q + 1, F => by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · have ih := two_pow_mul_card_le_wordBall_mul hT₀_sub hdouble q F
      have hne_q : (F * Group.wordBall S (q * t₁)).Nonempty :=
        hne.mul (Group.wordBall_nonempty S _)
      have hstep : 2 * (F * Group.wordBall S (q * t₁)).card ≤
          (F * Group.wordBall S (q * t₁) * Group.wordBall S t₁).card := by
        calc 2 * (F * Group.wordBall S (q * t₁)).card
            ≤ (F * Group.wordBall S (q * t₁) * T₀).card :=
              le_of_lt (hdouble _ hne_q)
          _ ≤ (F * Group.wordBall S (q * t₁) * Group.wordBall S t₁).card :=
              Finset.card_le_card (Finset.mul_subset_mul_left hT₀_sub)
      calc 2 ^ (q + 1) * F.card
          = 2 * (2 ^ q * F.card) := by ring
        _ ≤ 2 * (F * Group.wordBall S (q * t₁)).card := Nat.mul_le_mul_left 2 ih
        _ ≤ (F * Group.wordBall S (q * t₁) * Group.wordBall S t₁).card := hstep
        _ = (F * Group.wordBall S ((q + 1) * t₁)).card := by
            rw [mul_assoc, ← Group.wordBall_add, Nat.succ_mul]

/-- **Lemma 6.5** (Følner-set formulation): for any group `G`
failing to admit Følner sets (`¬ TauCeti.HasFoelnerSets G`) with symmetric finite generating set
`S`, there exists `C ≥ 1` such that for every `m ≥ 1` and every `m`-covering set `Δ ⊆ G`, there
exists a bijection `φ : G ≃ Δ` satisfying `wordLength S (g⁻¹ * (φ g).1) ≤ C * m` for all `g ∈ G`. -/
theorem lem_fat_nonamenable {G : Type*} [Group G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    (hna : ¬ TauCeti.HasFoelnerSets G) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {Δ : Set G}, IsWordCovering (S : Set G) m Δ →
      ∃ φ : G ≃ ↥Δ, ∀ g : G, Group.wordLength (S : Set G) (g⁻¹ * (φ g).1) ≤ C * m := by
  classical
  have hgen : Subgroup.closure (S : Set G) = ⊤ := hS.closure_eq_top
  obtain ⟨T₀, hdouble⟩ := Group.exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets hna
  let t₁ : ℕ := max 1 (T₀.sup (Group.wordLength (S : Set G)))
  have hT₀_sub : T₀ ⊆ Group.wordBall S t₁ := fun x hx ↦
    Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top x,
      (Finset.le_sup (f := Group.wordLength (S : Set G)) hx).trans (le_max_right _ _)⟩
  let sCard : ℕ := (Group.symmUnitFinset S).card
  let C₀ : ℕ := sCard * t₁
  let C : ℕ := C₀ + 1
  refine ⟨C, by omega, fun {m} _ {Δ} hcov ↦ ?_⟩
  let t (g : G) : Finset ↥Δ := (g • Group.wordBall S (C * m)).subtype (· ∈ Δ)
  have hhall : ∀ A : Finset G, A.card ≤ (A.biUnion t).card := by
    intro A
    have hball_le : (Group.wordBall S m).card * A.card ≤
        (A * Group.wordBall S (C₀ * m)).card := by
      have h1 : (Group.wordBall S m).card ≤ 2 ^ (sCard * m) := by
        calc (Group.wordBall S m).card ≤ sCard ^ m := card_wordBall_le_pow S m
          _ ≤ (2 ^ sCard) ^ m := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) m
          _ = 2 ^ (sCard * m) := (pow_mul 2 sCard m).symm
      have h2 := two_pow_mul_card_le_wordBall_mul hT₀_sub hdouble (sCard * m) A
      have hmul_eq : sCard * m * t₁ = C₀ * m := by dsimp [C₀]; ring
      rw [hmul_eq] at h2
      exact (Nat.mul_le_mul_right A.card h1).trans h2
    let N_A : Finset G := (A * Group.wordBall S (C * m)).filter (· ∈ Δ)
    have hcov_sub : A * Group.wordBall S (C₀ * m) ⊆ N_A * Group.wordBall S m := by
      intro x hx
      obtain ⟨a, haA, u, hu, rfl⟩ := Finset.mem_mul.mp hx
      obtain ⟨δ, hδΔ, hδ_len⟩ := isWordCovering_iff.mp hcov (a * u)
      let v : G := δ⁻¹ * (a * u)
      have hv_ball : v ∈ Group.wordBall S m :=
        Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top v, hδ_len⟩
      have hv_inv : v⁻¹ ∈ Group.wordBall S m :=
        Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top v⁻¹, by
          rw [Group.wordLength_inv]; exact hδ_len⟩
      have hδ_eq : δ = a * (u * v⁻¹) := by dsimp [v]; group
      have huv_ball : u * v⁻¹ ∈ Group.wordBall S (C * m) := by
        have hadd : C₀ * m + m = C * m := by dsimp [C]; ring
        rw [← hadd, Group.wordBall_add]
        exact Finset.mul_mem_mul hu hv_inv
      have hδ_mem : δ ∈ N_A := Finset.mem_filter.mpr
        ⟨hδ_eq ▸ Finset.mul_mem_mul haA huv_ball, hδΔ⟩
      have hx_eq : δ * v = a * u := mul_inv_cancel_left δ (a * u)
      exact hx_eq ▸ Finset.mul_mem_mul hδ_mem hv_ball
    have hNA_le_bi : N_A.card ≤ (A.biUnion t).card := by
      let emb : ↥Δ ↪ G := Function.Embedding.subtype _
      have hsub_map : N_A ⊆ (A.biUnion t).map emb := by
        intro δ hδ
        rcases Finset.mem_filter.mp hδ with ⟨hδ_mul, hδΔ⟩
        obtain ⟨a, haA, w, hw, rfl⟩ := Finset.mem_mul.mp hδ_mul
        refine Finset.mem_map.mpr ⟨⟨a * w, hδΔ⟩, Finset.mem_biUnion.mpr ⟨a, haA, ?_⟩, rfl⟩
        exact Finset.mem_subtype.mpr (Finset.mem_smul_finset.mpr ⟨w, hw, smul_eq_mul a w⟩)
      simpa only [Finset.card_map] using Finset.card_le_card hsub_map
    have hbm_pos : 0 < (Group.wordBall S m).card :=
      (Group.wordBall_nonempty S m).card_pos
    have hmul_ineq : (Group.wordBall S m).card * A.card ≤
        (Group.wordBall S m).card * (A.biUnion t).card := by
      calc (Group.wordBall S m).card * A.card
          ≤ (A * Group.wordBall S (C₀ * m)).card := hball_le
        _ ≤ (N_A * Group.wordBall S m).card := Finset.card_le_card hcov_sub
        _ ≤ N_A.card * (Group.wordBall S m).card := Finset.card_mul_le
        _ = (Group.wordBall S m).card * N_A.card := mul_comm _ _
        _ ≤ (Group.wordBall S m).card * (A.biUnion t).card :=
            Nat.mul_le_mul_left _ hNA_le_bi
    exact Nat.le_of_mul_le_mul_left hmul_ineq hbm_pos
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hf_rel : ∀ g : G, Group.wordLength (S : Set G) (g⁻¹ * (f g).1) ≤ C * m := by
    intro g
    have hm : (f g).1 ∈ g • Group.wordBall S (C * m) := Finset.mem_subtype.mp (hf_mem g)
    rcases Finset.mem_smul_finset.mp hm with ⟨w, hw, hgw⟩
    rw [smul_eq_mul] at hgw
    have heq : g⁻¹ * (f g).1 = w := by rw [← hgw, inv_mul_cancel_left]
    rw [heq]
    exact (Group.mem_wordBall_iff.mp hw).2
  have hg_rel : ∀ δ : ↥Δ, Group.wordLength (S : Set G) (δ.1⁻¹ * δ.1) ≤ C * m := by
    intro δ; simp [Group.wordLength_one]
  obtain ⟨φ_fn, hφ_bij, hφ_rel⟩ :=
    Function.Embedding.schroeder_bernstein_of_rel hf_inj Subtype.val_injective
      (fun g (δ : ↥Δ) ↦ Group.wordLength (S : Set G) (g⁻¹ * δ.1) ≤ C * m) hf_rel hg_rel
  exact ⟨Equiv.ofBijective φ_fn hφ_bij, hφ_rel⟩

/-- Topological-amenability wrapper for Lemma 6.5. -/
theorem lem_fat_nonamenable_of_not_amenable {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    (hna : ¬ TauCeti.Amenable G) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {Δ : Set G}, IsWordCovering (S : Set G) m Δ →
      ∃ φ : G ≃ ↥Δ, ∀ g : G, Group.wordLength (S : Set G) (g⁻¹ * (φ g).1) ≤ C * m :=
  lem_fat_nonamenable S hS (mt TauCeti.Amenable.of_hasFoelnerSets hna)

/-- **Theorem 6.6** (K. Whyte 1999, Theorem 6.1): a finitely generated
group `G` with generating set `S` fails to admit Følner sets if and only if `FreeGroup (Fin 2)`
admits a translation-like action on `(Group.WithWordDist (S : Set G))`. -/
theorem thm_whyte_1999 {G : Type*} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ¬ TauCeti.HasFoelnerSets G ↔
      @Group.HasTranslationLikeAction (FreeGroup (Fin 2)) (Group.WithWordDist (S : Set G)) _
        (Group.metricSpaceWithWordDist hS) :=
  Group.not_hasFoelnerSets_iff_hasTranslationLike_freeGroup S hS

/-- Discrete-amenability formulation of Theorem 6.6. -/
theorem thm_whyte_1999_amenable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ¬ TauCeti.Amenable G ↔
      @Group.HasTranslationLikeAction (FreeGroup (Fin 2)) (Group.WithWordDist (S : Set G)) _
        (Group.metricSpaceWithWordDist hS) :=
  Group.not_amenable_iff_hasTranslationLike_freeGroup S hS

/-- **Lemma 6.7**: for any group `G` without Følner sets, symmetric
finite generating set `S`, and `k : ℕ`, there exists `N ≥ 1` such that for every `m ≥ 1`, there is
`γ : FreeGroup (Fin k) → G` whose `m`-balls `(γ u • wordBall S m)` are pairwise disjoint and whose
word distances satisfy `wordLength S ((γ u)⁻¹ * γ v) ≤ (4 * m + 2 + (u⁻¹ * v).norm) * N`. -/
theorem lem_fat_whyte {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    (hna : ¬ TauCeti.HasFoelnerSets G) (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∃ γ : FreeGroup (Fin k) → G,
        Pairwise (fun u v : FreeGroup (Fin k) ↦
          Disjoint (γ u • Group.wordBall S m) (γ v • Group.wordBall S m)) ∧
        ∀ u v : FreeGroup (Fin k),
          Group.wordLength (S : Set G) ((γ u)⁻¹ * γ v) ≤
            (4 * m + 2 + (u⁻¹ * v).norm) * N := by
  classical
  have hgen : Subgroup.closure (S : Set G) = ⊤ := hS.closure_eq_top
  let _ : MetricSpace (Group.WithWordDist (S : Set G)) := Group.metricSpaceWithWordDist hgen
  obtain ⟨instAct, hTL⟩ :=
    Group.hasTranslationLikeAction_iff.mp ((thm_whyte_1999 S hgen).mp hna)
  let _ : MulAction (FreeGroup (Fin 2)) (Group.WithWordDist (S : Set G)) := instAct
  obtain ⟨hfree, hbound⟩ := Group.isTranslationLikeAction_iff.mp hTL
  let gOrb (u : FreeGroup (Fin k)) : G :=
    (freeGroupEmbedFin2 u⁻¹ • Group.WithWordDist.ofGroup (A := (S : Set G)) 1).toGroup
  have hgOrb_inj : Function.Injective gOrb := by
    intro u v heq
    have hpt : freeGroupEmbedFin2 u⁻¹ • Group.WithWordDist.ofGroup (A := (S : Set G)) 1 =
        freeGroupEmbedFin2 v⁻¹ • Group.WithWordDist.ofGroup (A := (S : Set G)) 1 :=
      Group.WithWordDist.ofGroup_toGroup _ ▸
        Group.WithWordDist.ofGroup_toGroup _ ▸ congrArg Group.WithWordDist.ofGroup heq
    have hsmul1 : freeGroupEmbedFin2 (v * u⁻¹) •
        Group.WithWordDist.ofGroup (A := (S : Set G)) 1 =
        Group.WithWordDist.ofGroup (A := (S : Set G)) 1 := by
      rw [map_mul, mul_smul, hpt, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    have h1 : v * u⁻¹ = 1 :=
      freeGroupEmbedFin2_injective (map_one freeGroupEmbedFin2 ▸ hfree _ _ hsmul1)
    exact (mul_inv_eq_one.mp h1).symm
  let stepBound (p : Fin k × Bool) : ℕ :=
    Nat.ceil (max 0 (hbound (freeGroupEmbedFin2 (FreeGroup.mk [(p.1, !p.2)]))).choose)
  let L : ℕ := 1 + (Finset.univ : Finset (Fin k × Bool)).sup stepBound
  have hL1 : 1 ≤ L := by omega
  have hletter_dist : ∀ (u : FreeGroup (Fin k)) (p : Fin k × Bool),
      Group.wordLength (S : Set G) ((gOrb u)⁻¹ * gOrb (u * FreeGroup.mk [p])) ≤ L := by
    intro u ⟨i, sgn⟩
    have hinv_mk : (FreeGroup.mk [(i, sgn)])⁻¹ = FreeGroup.mk [(i, !sgn)] := by
      cases sgn <;> rfl
    have hnext : gOrb (u * FreeGroup.mk [(i, sgn)]) =
        (freeGroupEmbedFin2 (FreeGroup.mk [(i, !sgn)]) •
          Group.WithWordDist.ofGroup (A := (S : Set G)) (gOrb u)).toGroup := by
      dsimp only [gOrb]
      rw [Group.WithWordDist.ofGroup_toGroup, mul_inv_rev, hinv_mk, map_mul, mul_smul]
    have hreal : (Group.wordLength (S : Set G)
        ((gOrb u)⁻¹ * gOrb (u * FreeGroup.mk [(i, sgn)])) : ℝ) ≤
        (stepBound (i, sgn) : ℝ) := by
      rw [hnext, ← Group.wordDist_def]
      have hc := (hbound (freeGroupEmbedFin2 (FreeGroup.mk [(i, !sgn)]))).choose_spec
        (Group.WithWordDist.ofGroup (A := (S : Set G)) (gOrb u))
      exact hc.trans ((le_max_right 0 _).trans (Nat.le_ceil _))
    have hnat : Group.wordLength (S : Set G)
        ((gOrb u)⁻¹ * gOrb (u * FreeGroup.mk [(i, sgn)])) ≤ stepBound (i, sgn) :=
      Nat.cast_le.mp hreal
    exact hnat.trans ((Finset.le_sup (f := stepBound) (Finset.mem_univ (i, sgn))).trans
      (Nat.le_add_left _ 1))
  have hword_dist : ∀ (w : List (Fin k × Bool)) (u : FreeGroup (Fin k)),
      Group.wordLength (S : Set G) ((gOrb u)⁻¹ * gOrb (u * FreeGroup.mk w)) ≤ L * w.length := by
    intro w
    induction w with
    | nil =>
      intro u
      have h1 : FreeGroup.mk ([] : List (Fin k × Bool)) = 1 := rfl
      simp [h1, Group.wordLength_one]
    | cons p tl ih =>
      intro u
      have hmk : FreeGroup.mk (p :: tl) = FreeGroup.mk [p] * FreeGroup.mk tl := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [hmk, ← mul_assoc]
      have hprod : (gOrb u)⁻¹ * gOrb (u * FreeGroup.mk [p] * FreeGroup.mk tl) =
          ((gOrb u)⁻¹ * gOrb (u * FreeGroup.mk [p])) *
            ((gOrb (u * FreeGroup.mk [p]))⁻¹ *
              gOrb (u * FreeGroup.mk [p] * FreeGroup.mk tl)) := by group
      rw [hprod]
      calc Group.wordLength (S : Set G) _
          ≤ Group.wordLength (S : Set G) ((gOrb u)⁻¹ * gOrb (u * FreeGroup.mk [p])) +
              Group.wordLength (S : Set G)
                ((gOrb (u * FreeGroup.mk [p]))⁻¹ *
                  gOrb (u * FreeGroup.mk [p] * FreeGroup.mk tl)) :=
            Group.wordLength_mul_le hgen _ _
        _ ≤ L + L * tl.length := Nat.add_le_add (hletter_dist u p) (ih (u * FreeGroup.mk [p]))
        _ = L * (p :: tl).length := by simp [List.length_cons]; ring
  have hgOrb_dist : ∀ u v : FreeGroup (Fin k),
      Group.wordLength (S : Set G) ((gOrb u)⁻¹ * gOrb v) ≤ L * (u⁻¹ * v).norm := by
    intro u v
    have hv : v = u * FreeGroup.mk (u⁻¹ * v).toWord := by
      rw [FreeGroup.mk_toWord, mul_inv_cancel_left]
    conv_lhs => rw [hv]
    exact hword_dist (u⁻¹ * v).toWord u
  obtain ⟨C, hC1, hC_bij⟩ := lem_fat_nonamenable S hS hna
  let N : ℕ := max C L
  refine ⟨N, le_trans hC1 (le_max_left C L), fun {m} _ ↦ ?_⟩
  obtain ⟨Δ, hsep, hcov⟩ := exists_isWordSeparated_and_isWordCovering (S : Set G) (2 * m + 1)
  obtain ⟨φ, hφ⟩ := hC_bij (show 1 ≤ 2 * m + 1 by omega) hcov
  let γ (u : FreeGroup (Fin k)) : G := (φ (gOrb u)).1
  have hγ_inj : Function.Injective γ :=
    Subtype.val_injective.comp (φ.injective.comp hgOrb_inj)
  refine ⟨γ, fun u v huv ↦ Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_, fun u v ↦ ?_⟩
  · rcases Finset.mem_smul_finset.mp hxu with ⟨b₁, hb₁, hxb₁⟩
    rcases Finset.mem_smul_finset.mp hxv with ⟨b₂, hb₂, hxb₂⟩
    rw [smul_eq_mul] at hxb₁ hxb₂
    have heq : γ u * b₁ = γ v * b₂ := hxb₁.trans hxb₂.symm
    have hprod : (γ u)⁻¹ * γ v = b₁ * b₂⁻¹ := by
      calc (γ u)⁻¹ * γ v = (γ u)⁻¹ * (γ u * b₁ * b₂⁻¹) := by
            rw [eq_mul_inv_of_mul_eq heq.symm]
        _ = b₁ * b₂⁻¹ := by group
    have hle : Group.wordLength (S : Set G) ((γ u)⁻¹ * γ v) ≤ 2 * m := by
      rw [hprod]
      calc Group.wordLength (S : Set G) (b₁ * b₂⁻¹)
          ≤ Group.wordLength (S : Set G) b₁ + Group.wordLength (S : Set G) b₂⁻¹ :=
            Group.wordLength_mul_le hgen _ _
        _ = Group.wordLength (S : Set G) b₁ + Group.wordLength (S : Set G) b₂ := by
            rw [Group.wordLength_inv]
        _ ≤ m + m := Nat.add_le_add (Group.mem_wordBall_iff.mp hb₁).2
            (Group.mem_wordBall_iff.mp hb₂).2
        _ = 2 * m := by ring
    have hge : 2 * m + 1 ≤ Group.wordLength (S : Set G) ((γ u)⁻¹ * γ v) :=
      isWordSeparated_iff.mp hsep (γ u) (φ (gOrb u)).2 (γ v) (φ (gOrb v)).2 (hγ_inj.ne huv)
    omega
  · have htri : (γ u)⁻¹ * γ v =
        ((gOrb u)⁻¹ * γ u)⁻¹ * ((gOrb u)⁻¹ * gOrb v) * ((gOrb v)⁻¹ * γ v) := by group
    rw [htri]
    have h1 : Group.wordLength (S : Set G) (((gOrb u)⁻¹ * γ u)⁻¹) ≤ C * (2 * m + 1) := by
      rw [Group.wordLength_inv]; exact hφ (gOrb u)
    have h2 : Group.wordLength (S : Set G) ((gOrb u)⁻¹ * gOrb v) ≤ L * (u⁻¹ * v).norm :=
      hgOrb_dist u v
    have h3 : Group.wordLength (S : Set G) ((gOrb v)⁻¹ * γ v) ≤ C * (2 * m + 1) :=
      hφ (gOrb v)
    have hCN : C ≤ N := le_max_left C L
    have hLN : L ≤ N := le_max_right C L
    calc Group.wordLength (S : Set G) _
        ≤ Group.wordLength (S : Set G) (((gOrb u)⁻¹ * γ u)⁻¹ * ((gOrb u)⁻¹ * gOrb v)) +
            Group.wordLength (S : Set G) ((gOrb v)⁻¹ * γ v) :=
          Group.wordLength_mul_le hgen _ _
      _ ≤ Group.wordLength (S : Set G) (((gOrb u)⁻¹ * γ u)⁻¹) +
            Group.wordLength (S : Set G) ((gOrb u)⁻¹ * gOrb v) +
            Group.wordLength (S : Set G) ((gOrb v)⁻¹ * γ v) :=
          Nat.add_le_add_right (Group.wordLength_mul_le hgen _ _) _
      _ ≤ C * (2 * m + 1) + L * (u⁻¹ * v).norm + C * (2 * m + 1) :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ ≤ N * (2 * m + 1) + N * (u⁻¹ * v).norm + N * (2 * m + 1) :=
          Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_right _ hCN) (Nat.mul_le_mul_right _ hLN))
            (Nat.mul_le_mul_right _ hCN)
      _ = (4 * m + 2 + (u⁻¹ * v).norm) * N := by ring

/-- Topological-amenability wrapper for Lemma 6.7. -/
theorem lem_fat_whyte_of_not_amenable {G : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    (hna : ¬ TauCeti.Amenable G) (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∃ γ : FreeGroup (Fin k) → G,
        Pairwise (fun u v : FreeGroup (Fin k) ↦
          Disjoint (γ u • Group.wordBall S m) (γ v • Group.wordBall S m)) ∧
        ∀ u v : FreeGroup (Fin k),
          Group.wordLength (S : Set G) ((γ u)⁻¹ * γ v) ≤
            (4 * m + 2 + (u⁻¹ * v).norm) * N :=
  lem_fat_whyte S hS (mt TauCeti.Amenable.of_hasFoelnerSets hna) k

end NonamenableGeometry

/-! ### 3. Theorem 6.8 (`thm_embeddingF2_finitely_gen`) -/

section FinitelyGeneratedStrongTMP

private def freeGroupFin1EquivInt : FreeGroup (Fin 1) ≃* Multiplicative ℤ where
  toFun := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  invFun m := FreeGroup.of 0 ^ Multiplicative.toAdd m
  left_inv u := by
    let f : FreeGroup (Fin 1) →* FreeGroup (Fin 1) :=
      { toFun := fun x ↦
          FreeGroup.of 0 ^ Multiplicative.toAdd
            ((FreeGroup.lift fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ)) x)
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }
    have hf : f = MonoidHom.id _ := by
      apply FreeGroup.ext_hom; intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [f]
    exact congrFun (congrArg DFunLike.coe hf) u
  right_inv m := by
    rw [map_zpow, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
  map_mul' := map_mul _

private theorem symmUnitFinset_isSymmetricGeneratingSet {G : Type*} [Group G] [DecidableEq G]
    {T₀ : Finset G} (hgen : Subgroup.closure (T₀ : Set G) = ⊤) :
    Group.IsSymmetricGeneratingSet (Group.symmUnitFinset T₀ : Set G) := by
  refine Group.isSymmetricGeneratingSet_iff.mpr ⟨?_, ?_⟩
  · ext x
    rw [Group.coe_symmUnitFinset]
    simp only [Set.mem_inv, Group.mem_symmUnit_iff]
    constructor <;> intro hx
    · rcases hx with hx0 | hxinv | h1
      · exact Or.inr (Or.inl (by simpa using hx0))
      · exact Or.inl (by simpa only [inv_inv] using hxinv)
      · exact Or.inr (Or.inr (inv_eq_one.mp h1))
    · rcases hx with hx0 | hxinv | h1
      · exact Or.inr (Or.inl (by simpa using hx0))
      · exact Or.inl (by simpa only [inv_inv] using hxinv)
      · exact Or.inr (Or.inr (by simp [h1]))
  · exact eq_top_iff.mpr (hgen ▸ Subgroup.closure_mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Group.subset_symmUnitFinset T₀ hx)))

private theorem exists_large_radius_of_not_linear_growth {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (hnot_lin : ¬ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Group.wordGrowth S n ≤ C * n)
    (R₀ M : ℕ) :
    ∃ r : ℕ, max 1 R₀ ≤ r ∧ M * r ≤ (Group.wordBall S r).card := by
  push Not at hnot_lin
  let R₁ : ℕ := max 1 R₀
  let C : ℕ := max M ((Finset.Icc 1 R₁).sup fun n ↦ Group.wordGrowth S n)
  obtain ⟨r, hr1, hr_gt⟩ := hnot_lin C
  rw [← Group.card_wordBall] at hr_gt
  have hr_gt_R₁ : R₁ < r := by
    by_contra hle
    push Not at hle
    have hmem : r ∈ Finset.Icc 1 R₁ := Finset.mem_Icc.mpr ⟨hr1, hle⟩
    have hsup : Group.wordGrowth S r ≤ C :=
      (Finset.le_sup (f := fun n ↦ Group.wordGrowth S n) hmem).trans (le_max_right _ _)
    have hle_Cr : (Group.wordBall S r).card ≤ C * r := by
      rw [Group.card_wordBall]
      exact hsup.trans (Nat.le_mul_of_pos_right C hr1)
    omega
  exact ⟨r, le_of_lt hr_gt_R₁,
    (Nat.mul_le_mul_right r (le_max_left _ _)).trans (le_of_lt hr_gt)⟩

private theorem embed_via_bounded_directions {G A₀ A : Type*} [Group G] [Infinite G]
    [DecidableEq G] [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} {K S : Finset G}
    (hnt : IsNonTrivialSubshift X) (hSIK : IsStronglyIrreducibleWith X K)
    (hTMP : HasStrongTMP X) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    (hKS : K ⊆ S) (k N : ℕ)
    (hnot_lin : ¬ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Group.wordGrowth S n ≤ C * n)
    (hwitness : ∀ r : ℕ, 1 ≤ r → ∃ γ : FreeGroup (Fin k) → G,
      Pairwise (fun u v : FreeGroup (Fin k) ↦
        Disjoint (γ u • Group.wordBall S (74 * r + 1))
          (γ v • Group.wordBall S (74 * r + 1))) ∧
      ∀ (u : FreeGroup (Fin k)) (i : Fin k),
        Group.wordLength (S : Set G) ((γ u)⁻¹ * γ (u * FreeGroup.of i)) ≤
          (296 * r + 7) * N ∧
        Group.wordLength (S : Set G) ((γ u)⁻¹ * γ (u * (FreeGroup.of i)⁻¹)) ≤
          (296 * r + 7) * N) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
      Function.Injective Θ := by
  classical
  by_cases hA : Nonempty A
  · have hSI : IsStronglyIrreducible X := isStronglyIrreducible_iff.mpr ⟨K, hSIK⟩
    obtain ⟨R₀, hR₀⟩ := lem_existence_linear_egg_markers S hS X hnt.nonempty hSI hTMP
    let _ : Fintype A := Fintype.ofFinite A
    let sCard : ℕ := (Group.symmUnitFinset S).card
    let aCard : ℕ := Fintype.card A
    let M : ℕ := 2 * K.card * (aCard * 2 ^ k + 2 * k * sCard * 303 * N) + 1
    obtain ⟨r, hr_max, hr_card⟩ := exists_large_radius_of_not_linear_growth hnot_lin R₀ M
    have hr1 : 1 ≤ r := le_trans (le_max_left 1 R₀) hr_max
    have hrR₀ : R₀ ≤ r := le_trans (le_max_right 1 R₀) hr_max
    obtain ⟨hBr_sub, E', hE', hreal'⟩ := hR₀ r hrR₀
    let D : Finset G := Group.wordBall S ((296 * r + 7) * N)
    let B := (Fin k → ↥D × ↥D) × ((Fin k → Bool) → A)
    let bCard : ℕ := Fintype.card B
    have hK_pos : 1 ≤ K.card :=
      Finset.card_pos.mpr ⟨1, one_mem_of_isStronglyIrreducibleWith hnt hSIK⟩
    have hb_le_lang : bCard ≤ (lang X (Group.wordBall S r)).ncard := by
      let E_exp : ℕ := aCard * 2 ^ k + 2 * k * sCard * ((296 * r + 7) * N)
      have hD_pow : D.card ≤ 2 ^ (sCard * ((296 * r + 7) * N)) := by
        calc D.card ≤ sCard ^ ((296 * r + 7) * N) := card_wordBall_le_pow S _
          _ ≤ (2 ^ sCard) ^ ((296 * r + 7) * N) :=
              Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) _
          _ = 2 ^ (sCard * ((296 * r + 7) * N)) := (pow_mul 2 _ _).symm
      have hb_lt_pow : bCard ≤ 2 ^ E_exp := by
        have hcardB : bCard = D.card ^ (2 * k) * aCard ^ (2 ^ k) := by
          simp only [bCard, B, aCard, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, Fintype.card_bool]
          rw [← sq, ← pow_mul]
        rw [hcardB]
        have h1 : D.card ^ (2 * k) ≤ 2 ^ (2 * k * sCard * ((296 * r + 7) * N)) := by
          calc D.card ^ (2 * k)
              ≤ (2 ^ (sCard * ((296 * r + 7) * N))) ^ (2 * k) := Nat.pow_le_pow_left hD_pow _
            _ = 2 ^ (2 * k * sCard * ((296 * r + 7) * N)) := by
                rw [← pow_mul]; congr 1; ring
        have h2 : aCard ^ (2 ^ k) ≤ 2 ^ (aCard * 2 ^ k) := by
          calc aCard ^ (2 ^ k) ≤ (2 ^ aCard) ^ (2 ^ k) :=
                Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) _
            _ = 2 ^ (aCard * 2 ^ k) := (pow_mul 2 _ _).symm
        calc D.card ^ (2 * k) * aCard ^ (2 ^ k)
            ≤ 2 ^ (2 * k * sCard * ((296 * r + 7) * N)) * 2 ^ (aCard * 2 ^ k) :=
              Nat.mul_le_mul h1 h2
          _ = 2 ^ E_exp := by rw [← pow_add]; dsimp [E_exp]; congr 1; ring
      have hexp_le_Mr : 2 * K.card * E_exp ≤ M * r := by
        have h296 : 296 * r + 7 ≤ 303 * r := by omega
        have h1 : aCard * 2 ^ k ≤ aCard * 2 ^ k * r := Nat.le_mul_of_pos_right _ hr1
        have h2 : 2 * k * sCard * ((296 * r + 7) * N) ≤ 2 * k * sCard * 303 * N * r := by
          calc 2 * k * sCard * ((296 * r + 7) * N)
              = 2 * k * sCard * N * (296 * r + 7) := by ring
            _ ≤ 2 * k * sCard * N * (303 * r) := Nat.mul_le_mul_left _ h296
            _ = 2 * k * sCard * 303 * N * r := by ring
        calc 2 * K.card * E_exp
            ≤ 2 * K.card * (aCard * 2 ^ k * r + 2 * k * sCard * 303 * N * r) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
          _ = (2 * K.card * (aCard * 2 ^ k + 2 * k * sCard * 303 * N)) * r := by ring
          _ ≤ M * r := Nat.mul_le_mul_right r (Nat.le_succ _)
      have hball_ge : 2 * K.card * E_exp ≤ (Group.wordBall S r).card :=
        hexp_le_Mr.trans hr_card
      have hpow_real := prop_lang_two_pow hnt hSIK (Group.wordBall S r)
      have hexp_real : (E_exp : ℝ) ≤
          ((Group.wordBall S r).card : ℝ) / (2 * (K.card : ℝ)) := by
        have h2K_pos : (0 : ℝ) < 2 * (K.card : ℝ) := by positivity
        rw [le_div_iff₀ h2K_pos, mul_comm]
        exact_mod_cast hball_ge
      have hrpow : ((2 ^ E_exp : ℕ) : ℝ) ≤
          ((lang X (Group.wordBall S r)).ncard : ℝ) := by
        calc ((2 ^ E_exp : ℕ) : ℝ)
            = (2 : ℝ) ^ (E_exp : ℝ) := by rw [Real.rpow_natCast]; norm_cast
          _ ≤ (2 : ℝ) ^ (((Group.wordBall S r).card : ℝ) / (2 * (K.card : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hexp_real
          _ ≤ ((lang X (Group.wordBall S r)).ncard : ℝ) := hpow_real
      exact hb_lt_pow.trans (Nat.cast_le.mp hrpow)
    have hE'_fin : E'.Finite := Set.toFinite E'
    have hb_le_toFin : bCard ≤ hE'_fin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card E' hE'_fin]
      have himg : (lang X (Group.wordBall S r)).ncard ≤ E'.ncard := by
        rw [isEggMarkerRealizes_iff.mp hreal']
        exact Set.ncard_image_le hE'_fin
      exact hb_le_lang.trans himg
    obtain ⟨E_fin, hE_sub_fin, hE_card⟩ := Finset.exists_subset_card_eq hb_le_toFin
    let W : Finset G := Group.wordBall S (74 * r)
    let E : Set (W → A₀) := (E_fin : Set (W → A₀))
    have hEE' : E ⊆ E' := fun q hq ↦ (hE'_fin.mem_toFinset).mp (hE_sub_fin hq)
    have hE : IsEggMarker X (Group.wordBall S (2 * r)) W E := hE'.mono_subset hEE'
    have hcard_EB : Fintype.card ↥E_fin = Fintype.card B := by
      rw [Fintype.card_coe, hE_card]
    let Φ : E ≃ B := (Equiv.refl E).trans (Fintype.equivOfCardEq hcard_EB)
    let L : EggConveyorLens G E A k :=
      { bwdDir := fun q i ↦ ((Φ q).1 i).1.1
        fwdDir := fun q i ↦ ((Φ q).1 i).2.1
        readTrack := fun q ↦ (Φ q).2
        writeTrack := fun q w ↦ Φ.symm ((Φ q).1, w)
        bwdDir_writeTrack := fun q w ↦ by funext i; simp [Φ.apply_symm_apply]
        fwdDir_writeTrack := fun q w ↦ by funext i; simp [Φ.apply_symm_apply]
        readTrack_writeTrack := fun q w ↦ by simp [Φ.apply_symm_apply]
        writeTrack_readTrack := fun q ↦ by simp [Prod.mk.eta, Φ.symm_apply_apply]
        writeTrack_writeTrack := fun q w₁ w₂ ↦ by simp [Φ.apply_symm_apply] }
    obtain ⟨γ, hγ_disj, hγ_step⟩ := hwitness r hr1
    have hgen : Subgroup.closure (S : Set G) = ⊤ := hS.closure_eq_top
    have hKdisj : ∀ u v : FreeGroup (Fin k), u ≠ v →
        ∀ a ∈ W, ∀ s ∈ K, (γ u * a) * s ∉ ({g | ∃ b ∈ W, γ v * b = g} : Set G) := by
      intro u v huv a haW s hsK ⟨b, hbW, hb_eq⟩
      have hs1 : s ∈ Group.wordBall S 1 := by
        rw [Group.wordBall_one]
        exact Group.subset_symmUnitFinset S (hKS hsK)
      have has_mem : a * s ∈ Group.wordBall S (74 * r + 1) := by
        rw [Group.wordBall_add]
        exact Finset.mul_mem_mul haW hs1
      have hgu : (γ u * a) * s ∈ γ u • Group.wordBall S (74 * r + 1) :=
        Finset.mem_smul_finset.mpr ⟨a * s, has_mem, by simp [smul_eq_mul, mul_assoc]⟩
      have hgv : (γ u * a) * s ∈ γ v • Group.wordBall S (74 * r + 1) :=
        Finset.mem_smul_finset.mpr ⟨b, Group.wordBall_mono (by omega) hbW,
          by simpa [smul_eq_mul] using hb_eq⟩
      exact Finset.disjoint_left.mp (hγ_disj huv) hgu hgv
    have hencode : ∀ (u : FreeGroup (Fin k)) (w : (Fin k → Bool) → A),
        ∃ q : E, (∀ i : Fin k, L.fwdDir q i = (γ u)⁻¹ * γ (u * FreeGroup.of i)) ∧
          (∀ i : Fin k, L.bwdDir q i = (γ u)⁻¹ * γ (u * (FreeGroup.of i)⁻¹)) ∧
          L.readTrack q = w := by
      intro u w
      let dVec : Fin k → ↥D × ↥D := fun i ↦
        (⟨(γ u)⁻¹ * γ (u * (FreeGroup.of i)⁻¹),
            Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top _, (hγ_step u i).2⟩⟩,
         ⟨(γ u)⁻¹ * γ (u * FreeGroup.of i),
            Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top _, (hγ_step u i).1⟩⟩)
      refine ⟨Φ.symm (dVec, w), fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · simp [L, Φ.apply_symm_apply, dVec]
      · simp [L, Φ.apply_symm_apply, dVec]
      · simp [L, Φ.apply_symm_apply]
    have hinj_conv := eggConveyorHom_injective_of_witness hE L hnt.nonempty hSIK γ hKdisj hencode
    have hinj_psi := (lem_master_replacement hE).1
    exact ⟨(eggAutPsi hE).comp (eggConveyorHom hE L), hinj_psi.comp hinj_conv⟩
  · refine ⟨1, fun φ₁ φ₂ _ ↦ ?_⟩
    have hE_top : IsEmpty (⊤ : MulSubshift A (FreeGroup (Fin k))) := ⟨fun x ↦ hA ⟨x.1 1⟩⟩
    exact AutSubshift.ext fun x ↦ False.elim (hE_top.false x)

/-- **Theorem 6.8, Part (1)**: if `G` is finitely
generated and infinite, and `X` is a non-trivial strongly irreducible `G`-subshift with the strong
TMP, then `Aut(A^ℤ)` embeds into `Aut(X)` for every finite discrete alphabet `A`. -/
theorem thm_embeddingF2_finitely_gen_part_one {G A₀ A : Type*} [Group G] [Group.FG G] [Infinite G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift X,
      Function.Injective Θ := by
  classical
  obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
  obtain ⟨S₀_set, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let T₀ : Finset G := hS₀_fin.toFinset ∪ K
  let S : Finset G := Group.symmUnitFinset T₀
  have hT₀_gen : Subgroup.closure (T₀ : Set G) = ⊤ := eq_top_iff.mpr (hS₀_gen ▸
    Subgroup.closure_mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hS₀_fin.mem_toFinset.mpr hx))))
  have hS : Group.IsSymmetricGeneratingSet (S : Set G) :=
    symmUnitFinset_isSymmetricGeneratingSet hT₀_gen
  have hKS : K ⊆ S := Finset.subset_union_right.trans (Group.subset_symmUnitFinset T₀)
  by_cases hlin : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Group.wordGrowth S n ≤ C * n
  · obtain ⟨C, hC⟩ := hlin
    have htf := Group.exists_not_isOfFinOrder_of_linear_wordGrowth S hS.closure_eq_top C hC
    exact thm_embedding_Z_part_one hnt hSI htf
  · obtain ⟨g_geo, _, hg_geo⟩ := Group.exists_biInfinite_geodesic_of_infinite S hS.closure_eq_top
    have hwitness : ∀ r : ℕ, 1 ≤ r → ∃ γ : FreeGroup (Fin 1) → G,
        Pairwise (fun u v : FreeGroup (Fin 1) ↦
          Disjoint (γ u • Group.wordBall S (74 * r + 1))
            (γ v • Group.wordBall S (74 * r + 1))) ∧
        ∀ (u : FreeGroup (Fin 1)) (i : Fin 1),
          Group.wordLength (S : Set G) ((γ u)⁻¹ * γ (u * FreeGroup.of i)) ≤
            (296 * r + 7) * 1 ∧
          Group.wordLength (S : Set G) ((γ u)⁻¹ * γ (u * (FreeGroup.of i)⁻¹)) ≤
            (296 * r + 7) * 1 := by
      intro r _
      let step : ℕ := 148 * r + 3
      let idx (u : FreeGroup (Fin 1)) : ℤ := Multiplicative.toAdd (freeGroupFin1EquivInt u)
      let γ (u : FreeGroup (Fin 1)) : G := g_geo ((step : ℤ) * idx u)
      refine ⟨γ, fun u v huv ↦ Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_, fun u i ↦ ?_⟩
      · rcases Finset.mem_smul_finset.mp hxu with ⟨b₁, hb₁, hxb₁⟩
        rcases Finset.mem_smul_finset.mp hxv with ⟨b₂, hb₂, hxb₂⟩
        rw [smul_eq_mul] at hxb₁ hxb₂
        have heq : γ u * b₁ = γ v * b₂ := hxb₁.trans hxb₂.symm
        have hprod : (γ u)⁻¹ * γ v = b₁ * b₂⁻¹ := by
          calc (γ u)⁻¹ * γ v = (γ u)⁻¹ * (γ u * b₁ * b₂⁻¹) := by
                rw [eq_mul_inv_of_mul_eq heq.symm]
            _ = b₁ * b₂⁻¹ := by group
        have hle : Group.wordLength (S : Set G) ((γ u)⁻¹ * γ v) ≤ 148 * r + 2 := by
          rw [hprod]
          calc Group.wordLength (S : Set G) (b₁ * b₂⁻¹)
              ≤ Group.wordLength (S : Set G) b₁ + Group.wordLength (S : Set G) b₂⁻¹ :=
                Group.wordLength_mul_le hS.closure_eq_top _ _
            _ = Group.wordLength (S : Set G) b₁ + Group.wordLength (S : Set G) b₂ := by
                rw [Group.wordLength_inv]
            _ ≤ (74 * r + 1) + (74 * r + 1) := Nat.add_le_add
                (Group.mem_wordBall_iff.mp hb₁).2 (Group.mem_wordBall_iff.mp hb₂).2
            _ = 148 * r + 2 := by omega
        have hidx_ne : idx u ≠ idx v := fun h ↦
          huv (freeGroupFin1EquivInt.injective (Multiplicative.toAdd.injective h))
        have habs_pos : 1 ≤ (idx u - idx v).natAbs :=
          Int.natAbs_pos.mpr (sub_ne_zero.mpr hidx_ne)
        have hge : step ≤ Group.wordLength (S : Set G) ((γ u)⁻¹ * γ v) := by
          dsimp only [γ]
          rw [hg_geo, show (step : ℤ) * idx u - (step : ℤ) * idx v =
            (step : ℤ) * (idx u - idx v) by ring, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.le_mul_of_pos_right step habs_pos
        dsimp only [step] at hge
        omega
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        have hidx_of : idx (u * FreeGroup.of 0) = idx u + 1 := by
          dsimp [idx, freeGroupFin1EquivInt]
          rw [map_mul, FreeGroup.lift_apply_of, toAdd_mul, toAdd_ofAdd]
        have hidx_inv : idx (u * (FreeGroup.of 0)⁻¹) = idx u - 1 := by
          dsimp [idx, freeGroupFin1EquivInt]
          rw [map_mul, map_inv, FreeGroup.lift_apply_of, toAdd_mul, toAdd_inv, toAdd_ofAdd]
          ring
        refine ⟨?_, ?_⟩
        · dsimp only [γ]
          rw [hg_geo, hidx_of, show (step : ℤ) * idx u - (step : ℤ) * (idx u + 1) =
            -(step : ℤ) by ring, Int.natAbs_neg, Int.natAbs_natCast]
          dsimp only [step]; omega
        · dsimp only [γ]
          rw [hg_geo, hidx_inv, show (step : ℤ) * idx u - (step : ℤ) * (idx u - 1) =
            (step : ℤ) by ring, Int.natAbs_natCast]
          dsimp only [step]; omega
    obtain ⟨Θ₁, hΘ₁⟩ := embed_via_bounded_directions (A := A) hnt hSIK hTMP hS hKS 1 1
      hlin hwitness
    let ιAut := embedFullShiftAutOfGroupInj (A := A) freeGroupFin1EquivInt.symm.toMonoidHom
    have hιAut := embedFullShiftAutOfGroupInj_injective (A := A)
      freeGroupFin1EquivInt.symm.toMonoidHom freeGroupFin1EquivInt.symm.injective
    exact ⟨Θ₁.comp ιAut, hΘ₁.comp hιAut⟩

private theorem infinite_of_not_hasFoelnerSets {G : Type*} [Group G]
    (hna : ¬ TauCeti.HasFoelnerSets G) : Infinite G := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨T₀, hdouble⟩ := Group.exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets hna
  have hlt := hdouble Finset.univ Finset.univ_nonempty
  have hle : (Finset.univ * T₀).card ≤ (Finset.univ : Finset G).card :=
    Finset.card_le_univ _
  have hpos : 1 ≤ (Finset.univ : Finset G).card := Finset.univ_nonempty.card_pos
  omega

private theorem not_linear_wordGrowth_of_not_hasFoelnerSets {G : Type*} [Group G]
    {S : Finset G} (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hna : ¬ TauCeti.HasFoelnerSets G) :
    ¬ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Group.wordGrowth S n ≤ C * n := by
  classical
  rintro ⟨C, hC⟩
  obtain ⟨T₀, hdouble⟩ := Group.exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets hna
  let t₁ : ℕ := max 1 (T₀.sup (Group.wordLength (S : Set G)))
  have ht₁_pos : 1 ≤ t₁ := le_max_left _ _
  have hT₀_sub : T₀ ⊆ Group.wordBall S t₁ := fun x hx ↦
    Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top x,
      (Finset.le_sup (f := Group.wordLength (S : Set G)) hx).trans (le_max_right _ _)⟩
  let c : ℕ := C * t₁
  let E : ℕ := c + 2 ^ (c + 1)
  let q : ℕ := 2 ^ E
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hqt1 : 1 ≤ q * t₁ := Nat.mul_pos hq1 ht₁_pos
  have hexp_lb : 2 ^ q ≤ Group.wordGrowth S (q * t₁) := by
    have h := two_pow_mul_card_le_wordBall_mul hT₀_sub hdouble q {1}
    simp only [Finset.card_singleton, mul_one] at h
    have hmul1 : ({1} : Finset G) * Group.wordBall S (q * t₁) = Group.wordBall S (q * t₁) := by
      ext x
      simp [Finset.mem_mul]
    rw [hmul1, Group.card_wordBall] at h
    exact h
  have hlin_ub : Group.wordGrowth S (q * t₁) ≤ c * q := by
    calc Group.wordGrowth S (q * t₁) ≤ C * (q * t₁) := hC (q * t₁) hqt1
      _ = c * q := by dsimp [c]; ring
  have hcE_le_q : c + E ≤ q := by
    have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
    have hc2_le_E : c + 2 ≤ E := by
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have h2 : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [pow_succ]; ring
      dsimp [E]; omega
    have hsum_le : c + E ≤ 2 ^ (c + 2) := by
      dsimp [E]
      have h2 : 2 ^ (c + 2) = 2 ^ c + 2 ^ c + 2 ^ (c + 1) := by
        rw [show c + 2 = (c + 1) + 1 by omega, pow_succ, pow_succ]
        ring
      omega
    exact hsum_le.trans (Nat.pow_le_pow_right (by omega) hc2_le_E)
  have hcq_lt : c * q < 2 ^ q := by
    calc c * q < 2 ^ c * 2 ^ E := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self hq1
      _ = 2 ^ (c + E) := (pow_add 2 c E).symm
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hcE_le_q
  omega

/-- **Theorem 6.8, Part (2)** (finitely generated nonamenable strong-TMP embedding): if `G` is
finitely generated and fails to admit Følner sets (`¬ TauCeti.HasFoelnerSets G`), and `X` is a
non-trivial strongly irreducible `G`-subshift with the strong TMP, then `Aut(A^{F_k})` embeds into
`Aut(X)` for every finite discrete alphabet `A` and every `k : ℕ`. -/
theorem thm_embeddingF2_finitely_gen_part_two {G A₀ A : Type*} [Group G] [Group.FG G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X)
    (hna : ¬ TauCeti.HasFoelnerSets G) {k : ℕ} :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
      Function.Injective Θ := by
  classical
  have _ : Infinite G := infinite_of_not_hasFoelnerSets hna
  obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
  obtain ⟨S₀_set, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let T₀ : Finset G := hS₀_fin.toFinset ∪ K
  let S : Finset G := Group.symmUnitFinset T₀
  have hT₀_gen : Subgroup.closure (T₀ : Set G) = ⊤ := eq_top_iff.mpr (hS₀_gen ▸
    Subgroup.closure_mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hS₀_fin.mem_toFinset.mpr hx))))
  have hS : Group.IsSymmetricGeneratingSet (S : Set G) :=
    symmUnitFinset_isSymmetricGeneratingSet hT₀_gen
  have hKS : K ⊆ S := Finset.subset_union_right.trans (Group.subset_symmUnitFinset T₀)
  have hnot_lin := not_linear_wordGrowth_of_not_hasFoelnerSets hS.closure_eq_top hna
  obtain ⟨N, _, hwhyte⟩ := lem_fat_whyte S hS hna k
  refine embed_via_bounded_directions hnt hSIK hTMP hS hKS k N hnot_lin fun r _ ↦ ?_
  obtain ⟨γ, hγ_disj, hγ_dist⟩ := hwhyte (m := 74 * r + 1) (by omega)
  refine ⟨γ, hγ_disj, fun u i ↦ ⟨?_, ?_⟩⟩
  · have hnorm : (u⁻¹ * (u * FreeGroup.of i)).norm = 1 := by
      rw [inv_mul_cancel_left]; exact FreeGroup.norm_of i
    have hd := hγ_dist u (u * FreeGroup.of i)
    rw [hnorm, show 4 * (74 * r + 1) + 2 + 1 = 296 * r + 7 by omega] at hd
    exact hd
  · have hnorm : (u⁻¹ * (u * (FreeGroup.of i)⁻¹)).norm = 1 := by
      rw [inv_mul_cancel_left]
      rfl
    have hd := hγ_dist u (u * (FreeGroup.of i)⁻¹)
    rw [hnorm, show 4 * (74 * r + 1) + 2 + 1 = 296 * r + 7 by omega] at hd
    exact hd

/-- **Theorem 6.8**: combined finitely generated
strong-TMP embedding theorem. -/
theorem thm_embeddingF2_finitely_gen {G A₀ A : Type*} [Group G] [Group.FG G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X) :
    (Infinite G →
      ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift X,
        Function.Injective Θ) ∧
    (¬ TauCeti.HasFoelnerSets G → ∀ k : ℕ, 1 ≤ k →
      ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
        Function.Injective Θ) :=
  ⟨fun hinf ↦ @thm_embeddingF2_finitely_gen_part_one _ _ _ _ _ hinf _ _ _ _ _ _ _ hnt hSI hTMP,
   fun hna k _ ↦ thm_embeddingF2_finitely_gen_part_two (k := k) hnt hSI hTMP hna⟩

end FinitelyGeneratedStrongTMP

/-! ### 4. Main Theorem D (`thm_embedding_F2`) and Section 1 full-shift corollaries -/

section MainTheoremEmbeddingF2

private theorem not_hasFoelnerSets_subgroup_of_doubling {G : Type*} [Group G] [DecidableEq G]
    {H : Subgroup G} {T₀ : Finset G} (hT₀H : (T₀ : Set G) ⊆ H)
    (hdouble : ∀ F : Finset G, F.Nonempty → 2 * F.card < (F * T₀).card) :
    ¬ TauCeti.HasFoelnerSets ↥H := by
  intro hFoel
  let emb : ↥H ↪ G := ⟨H.subtype, H.subtype_injective⟩
  let TH : Finset ↥H := liftFinsetSubgroup H T₀
  have hdoubleH : ∀ F : Finset ↥H, F.Nonempty → 2 * F.card < (F * TH).card := by
    intro F hF
    have hmap : (F * TH).map emb = F.map emb * T₀ := by
      ext g
      simp only [Finset.mem_map, Finset.mem_mul, emb, Subgroup.coe_subtype, TH,
        mem_liftFinsetSubgroup_iff]
      constructor
      · rintro ⟨_, ⟨f, hf, t, ht, rfl⟩, rfl⟩
        exact ⟨f.1, ⟨f, hf, rfl⟩, t.1, ht, rfl⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, t, ht, rfl⟩
        exact ⟨f * ⟨t, hT₀H ht⟩, ⟨f, hf, ⟨t, hT₀H ht⟩, ht, rfl⟩, rfl⟩
    have hlt := hdouble (F.map emb) (hF.map)
    rw [← hmap, Finset.card_map, Finset.card_map] at hlt
    exact hlt
  let K_test : Finset ↥H := TH⁻¹
  rcases K_test.eq_empty_or_nonempty with hemp | hKne
  · have hTH_emp : TH = ∅ := Finset.inv_eq_empty.mp hemp
    have hlt := hdoubleH {1} (Finset.singleton_nonempty 1)
    simp [hTH_emp] at hlt
  · have hK_pos : (0 : ℝ) < (K_test.card : ℝ) := by exact_mod_cast hKne.card_pos
    obtain ⟨E, hEne, hE⟩ :=
      (TauCeti.hasFoelnerSets_iff.mp hFoel) K_test (1 / (K_test.card : ℝ)) (by positivity)
    have hKE_gt : 2 * E.card < (K_test * E).card := by
      have himg : (E⁻¹ * TH).image Inv.inv = K_test * E := by
        ext x
        simp only [K_test, Finset.mem_image, Finset.mem_mul, Finset.mem_inv']
        constructor
        · rintro ⟨_, ⟨e, he, t, ht, rfl⟩, rfl⟩
          exact ⟨t⁻¹, by simpa using ht, e⁻¹, by simpa using he, (mul_inv_rev e t).symm⟩
        · rintro ⟨t, ht, e, he, rfl⟩
          exact ⟨e⁻¹ * t⁻¹, ⟨e⁻¹, by simpa using he, t⁻¹, by simpa using ht, rfl⟩,
            by simp [mul_inv_rev]⟩
      rw [← himg, Finset.card_image_of_injective _ inv_injective]
      simpa only [Finset.card_inv] using hdoubleH E⁻¹ hEne.inv
    have hKE_sub : K_test * E ⊆ E ∪ K_test.biUnion (fun g ↦ (g • E) \ E) := by
      intro y hy
      obtain ⟨g, hg, e, he, rfl⟩ := Finset.mem_mul.mp hy
      by_cases hyE : g * e ∈ E
      · exact Finset.mem_union_left _ hyE
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg,
          Finset.mem_sdiff.mpr ⟨Finset.mem_smul_finset.mpr ⟨e, he, rfl⟩, hyE⟩⟩)
    have hKE_ub : (K_test * E).card ≤ E.card + ∑ g ∈ K_test, ((g • E) \ E).card :=
      (Finset.card_le_card hKE_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_lt : (∑ g ∈ K_test, (((g • E) \ E).card : ℝ)) < (E.card : ℝ) := by
      have hlt_each : ∀ g ∈ K_test,
          (((g • E) \ E).card : ℝ) < (1 / (K_test.card : ℝ)) * (E.card : ℝ) := fun g hg ↦ by
        have hg' := hE g hg
        have hsd : ((g • E) ∆ E).card = 2 * ((g • E) \ E).card := by
          rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
            ← Finset.card_sdiff_comm (Finset.card_smul_finset g E), Nat.two_mul]
        have hsd_r : (((g • E) ∆ E).card : ℝ) = 2 * (((g • E) \ E).card : ℝ) := by
          exact_mod_cast hsd
        have hnn : (0 : ℝ) ≤ (((g • E) \ E).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hsum := Finset.sum_lt_sum_of_nonempty hKne hlt_each
      simpa only [Finset.sum_const, nsmul_eq_mul, one_div, ← mul_assoc,
        mul_inv_cancel₀ hK_pos.ne', one_mul] using hsum
    have hboth : (2 : ℝ) * (E.card : ℝ) <
        (E.card : ℝ) + ∑ g ∈ K_test, (((g • E) \ E).card : ℝ) := by
      exact_mod_cast hKE_gt.trans_le hKE_ub
    linarith

private theorem isNonTrivialSubshift_restrict_of_one_mem {G A₀ : Type*} [Group G]
    [TopologicalSpace A₀] [CompactSpace A₀] [T2Space A₀]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X) (H : Subgroup G) :
    IsNonTrivialSubshift (restrictSubshift X H) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := isNonTrivialSubshift_iff.mp hnt
  have hex_g : ∃ g : G, x₁ g ≠ x₂ g := by
    by_contra hall; push Not at hall; exact hne12 (funext hall)
  obtain ⟨g, hg⟩ := hex_g
  let y₁ : H → A₀ := resH H (leftShift g⁻¹ x₁)
  let y₂ : H → A₀ := resH H (leftShift g⁻¹ x₂)
  refine isNonTrivialSubshift_iff.mpr ⟨y₁,
    mem_restrictSubshift_iff.mpr ⟨_, mem_mulSubshift_leftShift_iff.mpr hx₁, rfl⟩,
    y₂, mem_restrictSubshift_iff.mpr ⟨_, mem_mulSubshift_leftShift_iff.mpr hx₂, rfl⟩,
    fun heq ↦ hg ?_⟩
  have h1 := congrFun heq 1
  simpa [y₁, y₂] using h1

private theorem fg_subgroup_of_closure_finset {G : Type*} [Group G] (T : Finset G) :
    Group.FG ↥(Subgroup.closure (T : Set G)) := by
  let H := Subgroup.closure (T : Set G)
  let ST : Finset ↥H := liftFinsetSubgroup H T
  refine Group.fg_iff.mpr ⟨(ST : Set ↥H), eq_top_iff.mpr fun z _ ↦ ?_, ST.finite_toSet⟩
  exact @Subgroup.closure_induction G _ (T : Set G)
    (fun g hg ↦ (⟨g, hg⟩ : ↥H) ∈ Subgroup.closure (ST : Set ↥H))
    (fun x hx ↦ Subgroup.subset_closure (Finset.mem_coe.mpr (mem_liftFinsetSubgroup_iff.mpr hx)))
    (Subgroup.one_mem _)
    (fun a b ha hb iha ihb ↦ Subgroup.mul_mem _ iha ihb)
    (fun a ha iha ↦ Subgroup.inv_mem _ iha) z.1 z.2

/-- **Main Theorem D, Part (1)**: if `G` is not locally finite
(`¬ TauCeti.Group.IsLocallyFinite G`) and `X` is a non-trivial strongly irreducible `G`-subshift
over a finite discrete alphabet satisfying the strong TMP, then `Aut(A^ℤ)` embeds into `Aut(X)`
for every finite discrete alphabet `A`. -/
theorem thm_embedding_F2_part_one {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X)
    (hnotLF : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift X,
      Function.Injective Θ := by
  classical
  obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
  rw [TauCeti.Group.isLocallyFinite_iff_forall_fg] at hnotLF
  push Not at hnotLF
  obtain ⟨H₀, hH₀_fg, hH₀_inf⟩ := hnotLF
  have _ : Infinite ↥H₀ := hH₀_inf
  obtain ⟨S₀_set, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp hH₀_fg
  let emb₀ : ↥H₀ ↪ G := ⟨H₀.subtype, H₀.subtype_injective⟩
  let T : Finset G := hS₀_fin.toFinset.map emb₀ ∪ K
  let H : Subgroup G := Subgroup.closure (T : Set G)
  have _ : Group.FG ↥H := fg_subgroup_of_closure_finset T
  have hH₀_le : H₀ ≤ H := by
    intro g hg
    let z₀ : ↥H₀ := ⟨g, hg⟩
    have hz₀_top : z₀ ∈ Subgroup.closure S₀_set := hS₀_gen ▸ Subgroup.mem_top z₀
    exact @Subgroup.closure_induction ↥H₀ _ S₀_set (fun z _ ↦ z.1 ∈ H)
      (fun x hx ↦ Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_map_of_mem emb₀ (hS₀_fin.mem_toFinset.mpr hx)))))
      H.one_mem (fun _ _ _ _ ih1 ih2 ↦ H.mul_mem ih1 ih2)
      (fun _ _ ih ↦ H.inv_mem ih) z₀ hz₀_top
  have _ : Infinite ↥H := Infinite.of_injective (Subgroup.inclusion hH₀_le)
    (Subgroup.inclusion_injective hH₀_le)
  have hKH : (K : Set G) ⊆ H := fun u hu ↦
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ hu))
  have hnt_H : IsNonTrivialSubshift (restrictSubshift X H) :=
    isNonTrivialSubshift_restrict_of_one_mem hnt H
  have hSI_H : IsStronglyIrreducible (restrictSubshift X H) :=
    isStronglyIrreducible_iff.mpr ⟨liftFinsetSubgroup H K, prop_basic_SI_one hSIK hKH⟩
  have hTMP_H : HasStrongTMP (restrictSubshift X H) :=
    (prop_basic_SI_five hnt.nonempty hSIK hKH).mp hTMP
  obtain ⟨Θ_H, hΘ_H⟩ := thm_embeddingF2_finitely_gen_part_one (A := A) hnt_H hSI_H hTMP_H
  exact ⟨(extendAutHom hnt.nonempty hSIK hKH).comp Θ_H,
    (prop_basic_SI_six hnt.nonempty hSIK hKH).comp hΘ_H⟩

/-- **Main Theorem D, Part (2)** (Følner-set formulation): if `G` fails to admit Følner sets
(`¬ TauCeti.HasFoelnerSets G`) and `X` is a non-trivial strongly irreducible `G`-subshift over a
finite discrete alphabet satisfying the strong TMP, then `Aut(A^{F_k})` embeds into `Aut(X)` for
every finite discrete alphabet `A` and every `k ≥ 1`. -/
theorem thm_embedding_F2_part_two {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X)
    (hna : ¬ TauCeti.HasFoelnerSets G) {k : ℕ} :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
      Function.Injective Θ := by
  classical
  obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
  obtain ⟨T₀, hdouble⟩ := Group.exists_finset_two_mul_lt_card_mul_of_not_hasFoelnerSets hna
  let T : Finset G := T₀ ∪ K
  let H : Subgroup G := Subgroup.closure (T : Set G)
  have _ : Group.FG ↥H := fg_subgroup_of_closure_finset T
  have hT₀H : (T₀ : Set G) ⊆ H := fun u hu ↦
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ hu))
  have hKH : (K : Set G) ⊆ H := fun u hu ↦
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ hu))
  have hna_H : ¬ TauCeti.HasFoelnerSets ↥H :=
    not_hasFoelnerSets_subgroup_of_doubling hT₀H hdouble
  have hnt_H : IsNonTrivialSubshift (restrictSubshift X H) :=
    isNonTrivialSubshift_restrict_of_one_mem hnt H
  have hSI_H : IsStronglyIrreducible (restrictSubshift X H) :=
    isStronglyIrreducible_iff.mpr ⟨liftFinsetSubgroup H K, prop_basic_SI_one hSIK hKH⟩
  have hTMP_H : HasStrongTMP (restrictSubshift X H) :=
    (prop_basic_SI_five hnt.nonempty hSIK hKH).mp hTMP
  obtain ⟨Θ_H, hΘ_H⟩ := thm_embeddingF2_finitely_gen_part_two (A := A) (k := k)
    hnt_H hSI_H hTMP_H hna_H
  exact ⟨(extendAutHom hnt.nonempty hSIK hKH).comp Θ_H,
    (prop_basic_SI_six hnt.nonempty hSIK hKH).comp hΘ_H⟩

/-- Topological-amenability formulation of Main Theorem D, Part (2). -/
theorem thm_embedding_F2_part_two_amenable {G A₀ A : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X)
    (hna : ¬ TauCeti.Amenable G) {k : ℕ} :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
      Function.Injective Θ :=
  thm_embedding_F2_part_two hnt hSI hTMP (mt TauCeti.Amenable.of_hasFoelnerSets hna)

/-- **Main Theorem D**: combined statement of Parts (1) and (2) for any
non-trivial strongly irreducible `G`-subshift `X` satisfying the strong TMP. -/
theorem thm_embedding_F2 {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X) :
    (¬ TauCeti.Group.IsLocallyFinite G →
      ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift X,
        Function.Injective Θ) ∧
    (¬ TauCeti.HasFoelnerSets G → ∀ k : ℕ, 1 ≤ k →
      ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
        Function.Injective Θ) :=
  ⟨thm_embedding_F2_part_one hnt hSI hTMP,
   fun hna k _ ↦ thm_embedding_F2_part_two (k := k) hnt hSI hTMP hna⟩

/-- Additive-`ℤ` formulation of Main Theorem D(1): `FullShiftAut A ℤ` embeds into `AutSubshift X`
whenever `G` is not locally finite and `X` has the strong TMP. -/
theorem thm_embedding_F2_fullShiftAut {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X)
    (hnotLF : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ Θ : FullShiftAut A ℤ →* AutSubshift X, Function.Injective Θ := by
  obtain ⟨Θ₀, hΘ₀⟩ := thm_embedding_F2_part_one (A := A) hnt hSI hTMP hnotLF
  exact ⟨Θ₀.comp fullShiftAutMulEquiv.toMonoidHom, hΘ₀.comp fullShiftAutMulEquiv.injective⟩

/-! #### Section 1 full-shift necessity and universality remarks (`main.tex:252–255`) -/

/-- Necessity remark (`main.tex:252`): if `G` is locally finite and `A` is finite discrete, every
automorphism of the full shift `A^G` has finite order (via Curtis–Hedlund–Lyndon). -/
theorem isOfFinOrder_aut_fullShift_of_isLocallyFinite {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (hLF : TauCeti.Group.IsLocallyFinite G)
    (φ : AutSubshift (⊤ : MulSubshift A G)) :
    IsOfFinOrder φ := by
  classical
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    let raw (ψ : AutSubshift (⊤ : MulSubshift A G)) (x : G → A) : G → A :=
      (ψ.1 ⟨x, MulSubshift.mem_top x⟩).1
    have hraw_chl : ∀ ψ : AutSubshift (⊤ : MulSubshift A G),
        ∃ (F : Finset G) (Φ : (F → A) → A), ∀ (x : G → A) (g : G),
          raw ψ x g = Φ (res F (leftShift g⁻¹ x)) := fun ψ ↦ by
      refine (thm_curtis_lyndon_hedlund (raw ψ)).mp ⟨?_, fun g x ↦ ?_⟩
      · exact continuous_subtype_val.comp (ψ.1.continuous.comp
          (continuous_id.subtype_mk fun _ ↦ MulSubshift.mem_top _))
      · have hsh := ψ.map_restrictLeftShift g ⟨x, MulSubshift.mem_top x⟩
        have hcoe : (restrictLeftShift (⊤ : MulSubshift A G) g ⟨x, MulSubshift.mem_top x⟩) =
            ⟨leftShift g x, MulSubshift.mem_top _⟩ := Subtype.ext (coe_restrictLeftShift _ _ _)
        rw [hcoe] at hsh
        simpa [raw] using congrArg Subtype.val hsh
    obtain ⟨F₁, Φ₁, hΦ₁⟩ := hraw_chl φ
    obtain ⟨F₂, Φ₂, hΦ₂⟩ := hraw_chl φ⁻¹
    let F : Finset G := F₁ ∪ F₂
    let H : Subgroup G := Subgroup.closure (F : Set G)
    have hH_fg : Group.FG ↥H := fg_subgroup_of_closure_finset F
    have _ : Finite ↥H := (TauCeti.Group.isLocallyFinite_iff_forall_fg.mp hLF) H hH_fg
    let inc₁ (u : F₁) : ↥H := ⟨u.1, Subgroup.subset_closure (Finset.mem_union_left _ u.2)⟩
    let inc₂ (u : F₂) : ↥H := ⟨u.1, Subgroup.subset_closure (Finset.mem_union_right _ u.2)⟩
    let step₁ (y : ↥H → A) : ↥H → A := fun h ↦ Φ₁ (fun u ↦ y (h * inc₁ u))
    let step₂ (y : ↥H → A) : ↥H → A := fun h ↦ Φ₂ (fun u ↦ y (h * inc₂ u))
    have hres_φ : ∀ (x : G → A) (g : G),
        resH H (leftShift g⁻¹ (raw φ x)) = step₁ (resH H (leftShift g⁻¹ x)) := by
      intro x g; funext h
      simp only [resH_apply, leftShift_apply, inv_inv, hΦ₁, step₁]
      congr 1; funext u; simp [res_apply, inc₁, mul_assoc]
    have hres_inv : ∀ (x : G → A) (g : G),
        resH H (leftShift g⁻¹ (raw φ⁻¹ x)) = step₂ (resH H (leftShift g⁻¹ x)) := by
      intro x g; funext h
      simp only [resH_apply, leftShift_apply, inv_inv, hΦ₂, step₂]
      congr 1; funext u; simp [res_apply, inc₂, mul_assoc]
    have hraw_mul : ∀ (ψ₁ ψ₂ : AutSubshift (⊤ : MulSubshift A G)) (x : G → A),
        raw (ψ₁ * ψ₂) x = raw ψ₁ (raw ψ₂ x) := fun _ _ _ ↦ rfl
    let pad (y : ↥H → A) : G → A := spliceH H (fun _ ↦ a₀) y
    have hpad : ∀ y : ↥H → A, resH H (leftShift (1 : G)⁻¹ (pad y)) = y := by
      intro y; simp [pad]
    let ePerm : Equiv.Perm (↥H → A) :=
      { toFun := step₁
        invFun := step₂
        left_inv := fun y ↦ by
          have h := hres_inv (raw φ (pad y)) 1
          rw [← hraw_mul, inv_mul_cancel, hres_φ, hpad] at h
          change resH H (leftShift (1 : G)⁻¹ (pad y)) = step₂ (step₁ y) at h
          rw [hpad] at h
          exact h.symm
        right_inv := fun y ↦ by
          have h := hres_φ (raw φ⁻¹ (pad y)) 1
          rw [← hraw_mul, mul_inv_cancel, hres_inv, hpad] at h
          change resH H (leftShift (1 : G)⁻¹ (pad y)) = step₁ (step₂ y) at h
          rw [hpad] at h
          exact h.symm }
    obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite ePerm)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, ?_⟩
    have hpow_res : ∀ (m : ℕ) (x : G → A) (g : G),
        resH H (leftShift g⁻¹ (raw (φ ^ m) x)) = (ePerm ^ m) (resH H (leftShift g⁻¹ x)) := by
      intro m
      induction m with
      | zero => intro x g; rfl
      | succ m ih =>
        intro x g
        rw [pow_succ', hraw_mul, hres_φ, ih, pow_succ', Equiv.Perm.mul_apply]
        rfl
    refine AutSubshift.ext fun x ↦ Subtype.ext (funext fun g ↦ ?_)
    have h1 := congrFun (hpow_res n x.1 g) 1
    rw [hn_pow, Equiv.Perm.one_apply] at h1
    simpa [raw] using h1
  · have hsub : Subsingleton (AutSubshift (⊤ : MulSubshift A G)) :=
      ⟨fun _ _ ↦ AutSubshift.ext fun x ↦ False.elim (hA ⟨x.1 1⟩)⟩
    exact isOfFinOrder_of_finite φ

/-- Necessity remark (`main.tex:252`): if `G` is locally finite and `A` is finite discrete, then
`Multiplicative ℤ` does not embed into `AutSubshift (⊤ : MulSubshift A G)`. -/
theorem not_exists_int_embed_aut_fullShift_of_isLocallyFinite {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (hLF : TauCeti.Group.IsLocallyFinite G) :
    ¬ ∃ Θ : Multiplicative ℤ →* AutSubshift (⊤ : MulSubshift A G), Function.Injective Θ := by
  rintro ⟨Θ, hΘ⟩
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_aut_fullShift_of_isLocallyFinite hLF (Θ g₁))
  rw [← map_pow] at hn_pow
  have hg1 : g₁ ^ n = 1 := hΘ (hn_pow.trans (map_one Θ).symm)
  have h0 : Multiplicative.toAdd (g₁ ^ n) = 0 := by rw [hg1]; rfl
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h0
  omega

/-- Necessity remark (`main.tex:252`): if `G` is locally finite and `A` is finite discrete with
`|A| ≥ 2`, then `Aut(A^ℤ)` does not embed into `Aut(A^G)`. -/
theorem not_exists_aut_fullShift_Z_embed_of_isLocallyFinite {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nontrivial A]
    (hLF : TauCeti.Group.IsLocallyFinite G) :
    ¬ ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →*
        AutSubshift (⊤ : MulSubshift A G), Function.Injective Θ :=
  fun ⟨Θ, hΘ⟩ ↦ not_exists_int_embed_aut_fullShift_of_isLocallyFinite hLF
    ⟨Θ.comp rightShiftHom, hΘ.comp prop_G_embeds_in_aut_fullShift⟩

/-- First full-shift special case (`main.tex:254`): for any non-locally-finite group `G`, any
finite discrete alphabet `A`, and any finite discrete alphabet `B` with `|B| ≥ 2`, `Aut(A^ℤ)`
embeds into `Aut(B^G)`. -/
theorem cor_embed_fullShift_Z_of_not_locallyFinite {G A B : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nontrivial B]
    (hnotLF : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →*
      AutSubshift (⊤ : MulSubshift B G), Function.Injective Θ := by
  obtain ⟨b₀, b₁, hne⟩ := exists_pair_ne B
  let _ : Inhabited B := ⟨b₀⟩
  have hnt : IsNonTrivialSubshift (⊤ : MulSubshift B G) :=
    isNonTrivialSubshift_iff.mpr ⟨fun _ ↦ b₀, MulSubshift.mem_top _,
      fun _ ↦ b₁, MulSubshift.mem_top _, fun h ↦ hne (congrFun h 1)⟩
  have hSI : IsStronglyIrreducible (⊤ : MulSubshift B G) := isStronglyIrreducible_fullShift
  have hTMP : HasStrongTMP (⊤ : MulSubshift B G) :=
    hasStrongTMP_iff.mpr ⟨∅,
      (hasStrongTMPWith_def (⊤ : MulSubshift B G) ∅) ▸ fun _ _ _ _ _ _ ↦ MulSubshift.mem_top _⟩
  exact thm_embedding_F2_part_one hnt hSI hTMP hnotLF

/-- Second full-shift special case (`main.tex:254`, subgroup universality of `Aut(B^{F_d})`): for
every `d ≥ 2`, every `k ≥ 1`, any finite discrete alphabet `A`, and any finite discrete alphabet
`B` with `|B| ≥ 2`, `Aut(A^{F_k})` embeds into `Aut(B^{F_d})` (proved directly under standard Lean
axioms via `thm_embedding_Z_part_two`). -/
theorem cor_embed_fullShift_freeGroup_universal {A B : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nontrivial B]
    {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →*
      AutSubshift (⊤ : MulSubshift B (FreeGroup (Fin d))), Function.Injective Θ := by
  obtain ⟨b₀, b₁, hne⟩ := exists_pair_ne B
  let _ : Inhabited B := ⟨b₀⟩
  have hnt : IsNonTrivialSubshift (⊤ : MulSubshift B (FreeGroup (Fin d))) :=
    isNonTrivialSubshift_iff.mpr ⟨fun _ ↦ b₀, MulSubshift.mem_top _,
      fun _ ↦ b₁, MulSubshift.mem_top _, fun h ↦ hne (congrFun h 1)⟩
  have hSI : IsStronglyIrreducible (⊤ : MulSubshift B (FreeGroup (Fin d))) :=
    isStronglyIrreducible_fullShift
  let inc : FreeGroup (Fin 2) →* FreeGroup (Fin d) :=
    FreeGroup.lift fun i : Fin 2 ↦ FreeGroup.of ⟨i.1, by have := i.2; omega⟩
  let ret : FreeGroup (Fin d) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun j : Fin d ↦ if h : j.1 < 2 then FreeGroup.of ⟨j.1, h⟩ else 1
  have hret_inc : ret.comp inc = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i
    dsimp [inc, ret]
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, dite_eq_left i.2]
  have hinc_inj : Function.Injective inc := fun u v huv ↦ by
    have h := congrArg ret huv
    simpa using (congrFun (congrArg DFunLike.coe hret_inc) u).symm.trans
      (h.trans (congrFun (congrArg DFunLike.coe hret_inc) v))
  exact thm_embedding_Z_part_two hnt hSI ⟨inc, hinc_inj⟩ hk

/-- Section 7 remark (`main.tex:2011`): if a group `G` satisfies property `(♡)` (`HasPropertyHeart
G`), then `Aut(A^ℤ)` embeds into `Aut(X)` for every non-trivial strongly irreducible `G`-subshift
`X` over a finite discrete alphabet, without requiring the strong TMP. -/
theorem thm_embedding_Z_of_hasPropertyHeart {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducible X) (hHeart : HasPropertyHeart G) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift X,
      Function.Injective Θ := by
  classical
  by_cases hA : Nonempty A
  · obtain ⟨M, hM_raw⟩ := hasPropertyHeart_iff.mp hHeart
    obtain ⟨_, hM_prop⟩ := hasPropertyHeartWith_iff.mp hM_raw
    have _ : Infinite G := by
      obtain ⟨_, g₀, _, hdisj₀, _⟩ := hM_prop {1}
      refine Infinite.of_injective g₀ fun i j hij ↦ ?_
      by_contra hne
      exact hdisj₀ hne 1 (Finset.mem_singleton_self 1) 1 (Finset.mem_singleton_self 1)
        (by simp [hij])
    obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
    let _ : Fintype A := Fintype.ofFinite A
    let B := (Fin M × Fin M) × ((Fin 1 → Bool) → A)
    let bCard : ℕ := Fintype.card B
    obtain ⟨F₀, _, hF₀_card⟩ :=
      (Set.infinite_univ : (Set.univ : Set G).Infinite).exists_subset_card_eq (2 * K.card * bCard)
    have hK_pos : 1 ≤ K.card :=
      Finset.card_pos.mpr ⟨1, one_mem_of_isStronglyIrreducibleWith hnt hSIK⟩
    have hb_le_lang : bCard ≤ (lang X F₀).ncard := by
      have hpow := prop_lang_two_pow hnt hSIK F₀
      have hexp : (F₀.card : ℝ) / (2 * (K.card : ℝ)) = (bCard : ℝ) := by
        rw [hF₀_card]; push_cast
        have h2K_ne : (2 * (K.card : ℝ)) ≠ 0 := by positivity
        field_simp
      rw [hexp, Real.rpow_natCast] at hpow
      have hnat_pow : 2 ^ bCard ≤ (lang X F₀).ncard := by exact_mod_cast hpow
      exact le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self hnat_pow)
    have hegg := lem_existence_egg_markers_general X hnt.nonempty hSI
    obtain ⟨Y, W, _, E', _, hE', hreal'⟩ := admitsCompleteEggMarkers_iff.mp hegg F₀
    have hE'_fin : E'.Finite := Set.toFinite E'
    have hb_le_toFin : bCard ≤ hE'_fin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card E' hE'_fin]
      have himg : (lang X F₀).ncard ≤ E'.ncard := by
        rw [isEggMarkerRealizes_iff.mp hreal']
        exact Set.ncard_image_le hE'_fin
      exact hb_le_lang.trans himg
    obtain ⟨E_fin, hE_sub_fin, hE_card⟩ := Finset.exists_subset_card_eq hb_le_toFin
    let E : Set (W → A₀) := (E_fin : Set (W → A₀))
    have hE : IsEggMarker X Y W E :=
      hE'.mono_subset fun q hq ↦ (hE'_fin.mem_toFinset).mp (hE_sub_fin hq)
    have hcard_EB : Fintype.card ↥E_fin = Fintype.card B := by rw [Fintype.card_coe, hE_card]
    let Φ : E ≃ B := (Equiv.refl E).trans (Fintype.equivOfCardEq hcard_EB)
    obtain ⟨S, g_seq, hScard, hdisj_WK, hstep_S⟩ := hM_prop (W * K)
    let eS : ↥S ≃ Fin S.card :=
      Fintype.equivOfCardEq ((Fintype.card_coe S).trans (Fintype.card_fin S.card).symm)
    let dirMap (j : Fin M) : G :=
      if hj : j.1 < S.card then (eS.symm ⟨j.1, hj⟩).1 else (g_seq 0)⁻¹ * g_seq 1
    have hmem_range_dirMap : ∀ s ∈ S, ∃ j : Fin M, dirMap j = s := fun s hs ↦ by
      let idxS := eS ⟨s, hs⟩
      refine ⟨⟨idxS.1, lt_of_lt_of_le idxS.2 hScard⟩, ?_⟩
      simp only [dirMap, idxS.2, ↓reduceDIte, idxS, Fin.eta, Equiv.symm_apply_apply]
    let L : EggConveyorLens G E A 1 :=
      { bwdDir := fun q _ ↦ (dirMap (Φ q).1.1)⁻¹
        fwdDir := fun q _ ↦ dirMap (Φ q).1.2
        readTrack := fun q ↦ (Φ q).2
        writeTrack := fun q w ↦ Φ.symm ((Φ q).1, w)
        bwdDir_writeTrack := fun q w ↦ by funext _; simp [Φ.apply_symm_apply]
        fwdDir_writeTrack := fun q w ↦ by funext _; simp [Φ.apply_symm_apply]
        readTrack_writeTrack := fun q w ↦ by simp [Φ.apply_symm_apply]
        writeTrack_readTrack := fun q ↦ by simp [Prod.mk.eta, Φ.symm_apply_apply]
        writeTrack_writeTrack := fun q w₁ w₂ ↦ by simp [Φ.apply_symm_apply] }
    let idx (u : FreeGroup (Fin 1)) : ℤ := Multiplicative.toAdd (freeGroupFin1EquivInt u)
    let γ (u : FreeGroup (Fin 1)) : G := g_seq (idx u)
    have h1K : (1 : G) ∈ K := one_mem_of_isStronglyIrreducibleWith hnt hSIK
    have hKdisj : ∀ u v : FreeGroup (Fin 1), u ≠ v →
        ∀ a ∈ W, ∀ s ∈ K, (γ u * a) * s ∉ ({g | ∃ b ∈ W, γ v * b = g} : Set G) := by
      intro u v huv a haW s hsK ⟨b, hbW, hb_eq⟩
      have hidx_ne : idx u ≠ idx v := fun h ↦
        huv (freeGroupFin1EquivInt.injective (Multiplicative.toAdd.injective h))
      exact hdisj_WK hidx_ne (a * s) (Finset.mul_mem_mul haW hsK) (b * 1)
        (Finset.mul_mem_mul hbW h1K) (by simpa [γ, mul_assoc] using hb_eq.symm)
    have hencode : ∀ (u : FreeGroup (Fin 1)) (w : (Fin 1 → Bool) → A),
        ∃ q : E, (∀ i : Fin 1, L.fwdDir q i = (γ u)⁻¹ * γ (u * FreeGroup.of i)) ∧
          (∀ i : Fin 1, L.bwdDir q i = (γ u)⁻¹ * γ (u * (FreeGroup.of i)⁻¹)) ∧
          L.readTrack q = w := by
      intro u w
      have hidx_of : idx (u * FreeGroup.of 0) = idx u + 1 := by
        dsimp [idx, freeGroupFin1EquivInt]
        rw [map_mul, FreeGroup.lift_apply_of, toAdd_mul, toAdd_ofAdd]
      have hidx_inv : idx (u * (FreeGroup.of 0)⁻¹) = idx u - 1 := by
        dsimp [idx, freeGroupFin1EquivInt]
        rw [map_mul, map_inv, FreeGroup.lift_apply_of, toAdd_mul, toAdd_inv, toAdd_ofAdd]
        ring
      obtain ⟨j₂, hj₂⟩ := hmem_range_dirMap _ (hstep_S (idx u))
      have hprev_mem : (g_seq (idx u - 1))⁻¹ * g_seq (idx u) ∈ S := by
        simpa [sub_add_cancel] using hstep_S (idx u - 1)
      obtain ⟨j₁, hj₁⟩ := hmem_range_dirMap _ hprev_mem
      refine ⟨Φ.symm ((j₁, j₂), w), fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        dsimp [L, γ]; rw [Φ.apply_symm_apply, hj₂, hidx_of]
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        dsimp [L, γ]; rw [Φ.apply_symm_apply, hj₁, hidx_inv]; group
      · simp [L, Φ.apply_symm_apply]
    have hinj_conv := eggConveyorHom_injective_of_witness hE L hnt.nonempty hSIK γ hKdisj hencode
    have hinj_psi := (lem_master_replacement hE).1
    let Θ₁ := (eggAutPsi hE).comp (eggConveyorHom hE L)
    let ιAut := embedFullShiftAutOfGroupInj (A := A) freeGroupFin1EquivInt.symm.toMonoidHom
    have hιAut := embedFullShiftAutOfGroupInj_injective (A := A)
      freeGroupFin1EquivInt.symm.toMonoidHom freeGroupFin1EquivInt.symm.injective
    exact ⟨Θ₁.comp ιAut, (hinj_psi.comp hinj_conv).comp hιAut⟩
  · refine ⟨1, fun φ₁ φ₂ _ ↦ ?_⟩
    have hE_top : IsEmpty (⊤ : MulSubshift A (Multiplicative ℤ)) := ⟨fun x ↦ hA ⟨x.1 1⟩⟩
    exact AutSubshift.ext fun x ↦ False.elim (hE_top.false x)

end MainTheoremEmbeddingF2

end Papers.arxiv_2501_14463
end
