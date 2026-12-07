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

public import Papers.arxiv_2510_01509.CompleteGraphsUpper

/-!
# Explicit Core Construction and Sharp Bounds for Complete-Graph XOR Multiproducts

Formalizes $\ell$-cores, core fusion, mod-$4$ inductive core families, the complete-graph XOR
multiproduct lower bound, and the two-sided bounds on $f_\ell(n, 1)$ from Füredi, Imolay, and
Schweitzer (`Furedi_Imolay_Schweitzer_kneser_xor_products.tex`,
Sections 1.3 and 3.2), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- `IsCore`, `coreUnion`, `coreType`, `coreFamily`, `IsCore.isSemiIntersecting_coreFamily`,
  `IsCore.card_coreFamily_eq`, `ExistsCoreOfType`, `ExistsCoreOfType.exists_isCore_of_le_card`.
- `fusionType`, `ExistsCoreOfType.fusion`, `existsCoreOfType_three`, `existsCoreOfType_four`,
  `existsCoreOfType_five`, `exists_isCore_card_coreUnion_le`.
- `cliqueNum_piXorProd_top_ge`, `cliqueNum_piXorProd_top_fintype_ge`,
  `cliqueNum_piXorProd_top_ge_nat`, `kneserXorCliqueNum_one_right_bounds`,
  `kneserXorCliqueNum_one_right_bounds_nat`, `kneserXorCliqueNum_three_three_one_bounds`.

## Source correspondence

- Section 3.2 (`\label{sscompletes_lower}`, `\label{le:fusion}`, `\label{th_1_lower}`): `IsCore`,
  `coreFamily`, `ExistsCoreOfType.fusion`, `cliqueNum_piXorProd_top_ge`.
- Section 1.3 (`\label{th_1}`): `kneserXorCliqueNum_one_right_bounds`,
  `kneserXorCliqueNum_one_right_bounds_nat`.
-/

public section

namespace Papers.arxiv_2510_01509

open Finset Function SimpleGraph

/-! ### 1. `ℓ`-Cores, Core Enlargement, and `ExistsCoreOfType` -/

section CoreAPI

variable {α : Type*} [DecidableEq α] {ℓ : ℕ}

/-- An `ℓ`-core `B : Fin ℓ → Finset α` on pairwise disjoint classes `A : Fin ℓ → Finset α`. -/
def IsCore (A B : Fin ℓ → Finset α) : Prop :=
  3 ≤ ℓ ∧ Pairwise (Disjoint on A) ∧ (∀ i, B i ⊆ Finset.univ.biUnion A) ∧
    (∀ i, Disjoint (B i) (A i)) ∧ (∀ i j, i ≠ j → (B i ∩ A j).card = 1) ∧
    (∀ i j, Odd ((B i ∩ B j).card + ℓ))
theorem isCore_def (A B : Fin ℓ → Finset α) :
    IsCore A B = (3 ≤ ℓ ∧ Pairwise (Disjoint on A) ∧ (∀ i, B i ⊆ Finset.univ.biUnion A) ∧
      (∀ i, Disjoint (B i) (A i)) ∧ (∀ i j, i ≠ j → (B i ∩ A j).card = 1) ∧
      (∀ i j, Odd ((B i ∩ B j).card + ℓ))) := by rfl
@[simp, grind =] theorem isCore_iff (A B : Fin ℓ → Finset α) :
    IsCore A B ↔ 3 ≤ ℓ ∧ Pairwise (Disjoint on A) ∧ (∀ i, B i ⊆ Finset.univ.biUnion A) ∧
      (∀ i, Disjoint (B i) (A i)) ∧ (∀ i j, i ≠ j → (B i ∩ A j).card = 1) ∧
      (∀ i j, Odd ((B i ∩ B j).card + ℓ)) := by rfl

/-- The vertex union `U(B) = ⋃ i, B i` of an `ℓ`-indexed set family `B`. -/
def coreUnion (B : Fin ℓ → Finset α) : Finset α := Finset.univ.biUnion B
theorem coreUnion_def (B : Fin ℓ → Finset α) : coreUnion B = Finset.univ.biUnion B := by rfl
@[simp] theorem mem_coreUnion_iff {B : Fin ℓ → Finset α} {x : α} :
    x ∈ coreUnion B ↔ ∃ i, x ∈ B i := by simp [coreUnion_def]

/-- The type vector `i ↦ |U(B) ∩ A_i|` of a core `B` relative to `A`. -/
def coreType (A B : Fin ℓ → Finset α) (i : Fin ℓ) : ℕ := (coreUnion B ∩ A i).card
theorem coreType_def (A B : Fin ℓ → Finset α) :
    coreType A B = fun i ↦ (coreUnion B ∩ A i).card := by rfl
@[simp, grind =] theorem coreType_apply (A B : Fin ℓ → Finset α) (i : Fin ℓ) :
    coreType A B i = (coreUnion B ∩ A i).card := by rfl

/-- The enlarged `ℓ`-uniform family `𝒮(B) = {B_i ∪ {x} : i ∈ [ℓ], x ∈ A_i \ U(B)}`. -/
def coreFamily (A B : Fin ℓ → Finset α) : Finset (Finset α) :=
  Finset.univ.biUnion fun i ↦ (A i \ coreUnion B).image fun x ↦ insert x (B i)
theorem coreFamily_def (A B : Fin ℓ → Finset α) :
    coreFamily A B =
      Finset.univ.biUnion fun i ↦ (A i \ coreUnion B).image fun x ↦ insert x (B i) := by rfl

variable {A B : Fin ℓ → Finset α}

theorem IsCore.three_le (h : IsCore A B) : 3 ≤ ℓ := h.1
theorem IsCore.pairwise_disjoint (h : IsCore A B) : Pairwise (Disjoint on A) := h.2.1
theorem IsCore.subset_biUnion (h : IsCore A B) (i : Fin ℓ) :
    B i ⊆ Finset.univ.biUnion A := h.2.2.1 i
theorem IsCore.disjoint_self (h : IsCore A B) (i : Fin ℓ) : Disjoint (B i) (A i) := h.2.2.2.1 i
theorem IsCore.card_inter_eq (h : IsCore A B) {i j : Fin ℓ} (hij : i ≠ j) :
    (B i ∩ A j).card = 1 := h.2.2.2.2.1 i j hij
theorem IsCore.odd_card_inter_add (h : IsCore A B) (i j : Fin ℓ) :
    Odd ((B i ∩ B j).card + ℓ) := h.2.2.2.2.2 i j
theorem IsCore.coreUnion_subset (h : IsCore A B) : coreUnion B ⊆ Finset.univ.biUnion A :=
  Finset.biUnion_subset.mpr fun i _ ↦ h.subset_biUnion i

/-- Every core set `B i` of an `ℓ`-core has cardinality `ℓ - 1`. -/
theorem IsCore.card_eq (h : IsCore A B) (i : Fin ℓ) : (B i).card = ℓ - 1 := by
  have hbi : ((Finset.univ : Finset (Fin ℓ)).erase i).biUnion (fun j ↦ B i ∩ A j) = B i := by
    ext x; simp only [mem_biUnion, mem_erase, ne_eq, mem_univ, and_true, mem_inter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨j, _, hxj⟩ := mem_biUnion.mp (h.subset_biUnion i hx)
      ⟨j, fun hji ↦ Finset.disjoint_left.mp (h.disjoint_self i) hx (hji ▸ hxj), hx, hxj⟩⟩
  have hpw : Set.PairwiseDisjoint (((Finset.univ : Finset (Fin ℓ)).erase i) : Set (Fin ℓ))
      fun j ↦ B i ∩ A j :=
    fun j _ k _ hjk ↦ (h.pairwise_disjoint hjk).mono inter_subset_right inter_subset_right
  rw [← hbi, card_biUnion hpw, Finset.sum_congr rfl fun j hj ↦
    h.card_inter_eq (Ne.symm (Finset.mem_erase.mp hj).1)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- The hyperedges `B i` of an `ℓ`-core are pairwise distinct. -/
theorem IsCore.injective (h : IsCore A B) : Function.Injective B := fun i j hij ↦ by
  by_contra hne
  have hc : (B i ∩ A j).card = 1 := h.card_inter_eq hne
  rw [hij, Finset.disjoint_iff_inter_eq_empty.mp (h.disjoint_self j), Finset.card_empty] at hc
  exact Nat.zero_ne_one hc

/-- For any core `B` on `A`, `|U(B)| = ∑ i, coreType A B i`. -/
theorem IsCore.card_coreUnion_eq_sum_coreType (h : IsCore A B) :
    (coreUnion B).card = ∑ i, coreType A B i := by
  have hbi : Finset.univ.biUnion (fun i ↦ coreUnion B ∩ A i) = coreUnion B := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨i, _, hxi⟩ := mem_biUnion.mp (h.coreUnion_subset hx); ⟨i, hx, hxi⟩⟩
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ))
      fun i ↦ coreUnion B ∩ A i :=
    fun i _ j _ hij ↦ (h.pairwise_disjoint hij).mono inter_subset_right inter_subset_right
  rw [← hbi, card_biUnion hpw]; rfl

/-- Enlarging an `ℓ`-core `B` by elements outside `U(B)` yields a `1`-semi-intersecting family. -/
theorem IsCore.isSemiIntersecting_coreFamily (h : IsCore A B) :
    IsSemiIntersecting A 1 (coreFamily A B) := by
  have hmem_inter {i k : Fin ℓ} {x : α} (hxA : x ∈ A i) : (insert x (B i) ∩ A k).card = 1 := by
    by_cases hki : k = i
    · subst hki
      rw [show insert x (B k) ∩ A k = {x} by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hz, hzA⟩ ↦ hz.elim id fun hzB ↦
            absurd hzA (Finset.disjoint_left.mp (h.disjoint_self k) hzB),
          by rintro rfl; exact ⟨Or.inl rfl, hxA⟩⟩, Finset.card_singleton]
    · have hnx : x ∉ A k := Finset.disjoint_left.mp (h.pairwise_disjoint (Ne.symm hki)) hxA
      rw [show insert x (B i) ∩ A k = B i ∩ A k by
        ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hz, hzA⟩ ↦ ⟨hz.resolve_left fun hzx ↦ hnx (hzx ▸ hzA), hzA⟩,
          fun ⟨hzB, hzA⟩ ↦ ⟨Or.inr hzB, hzA⟩⟩, h.card_inter_eq (Ne.symm hki)]
  have hsub {i : Fin ℓ} {x : α} (hxA : x ∈ A i) : insert x (B i) ⊆ Finset.univ.biUnion A :=
    Finset.insert_subset_iff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxA⟩, h.subset_biUnion i⟩
  rw [isSemiIntersecting_iff]
  refine ⟨h.pairwise_disjoint, fun S hS ↦ ?_, fun S hS T hT hST ↦ ?_⟩
  · obtain ⟨i, -, hSi⟩ := mem_biUnion.mp (coreFamily_def A B ▸ hS)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hSi
    exact ⟨hsub (mem_sdiff.mp hx).1, fun k ↦ hmem_inter (mem_sdiff.mp hx).1⟩
  · obtain ⟨i, -, hSi⟩ := mem_biUnion.mp (coreFamily_def A B ▸ hS)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hSi
    obtain ⟨j, -, hTj⟩ := mem_biUnion.mp (coreFamily_def A B ▸ hT)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hTj
    obtain ⟨hxA, hxU⟩ := mem_sdiff.mp hx; obtain ⟨hyA, hyU⟩ := mem_sdiff.mp hy
    have hxy : x ≠ y := fun heq ↦ hST <| by
      subst heq
      obtain rfl : i = j := by
        by_contra hne; exact Finset.disjoint_left.mp (h.pairwise_disjoint hne) hxA hyA
      rfl
    have hinter_eq : insert x (B i) ∩ insert y (B j) = B i ∩ B j := by
      ext z; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hz1.elim (fun hzx ↦ absurd (hz2.resolve_left (hzx ▸ hxy))
          (fun hBJ ↦ hxU (mem_coreUnion_iff.mpr ⟨j, hzx ▸ hBJ⟩))) id,
        hz2.elim (fun hzy ↦ absurd (hz1.resolve_left (hzy ▸ hxy.symm))
          (fun hBI ↦ hyU (mem_coreUnion_iff.mpr ⟨i, hzy ▸ hBI⟩))) id⟩,
        fun ⟨hz1, hz2⟩ ↦ ⟨Or.inr hz1, Or.inr hz2⟩⟩
    have hbi : Finset.univ.biUnion (fun k ↦ (insert x (B i) ∩ insert y (B j)) ∩ A k) =
        insert x (B i) ∩ insert y (B j) := by
      ext z; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun ⟨hz1, hz2⟩ ↦
        let ⟨k, _, hzk⟩ := mem_biUnion.mp (hsub hxA hz1); ⟨k, ⟨hz1, hz2⟩, hzk⟩⟩
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ))
        fun k ↦ (insert x (B i) ∩ insert y (B j)) ∩ A k :=
      fun k₁ _ k₂ _ hk12 ↦ (h.pairwise_disjoint hk12).mono inter_subset_right inter_subset_right
    have hterm (k : Fin ℓ) : ((insert x (B i) ∩ insert y (B j)) ∩ A k).card +
        (if Disjoint (insert x (B i) ∩ A k) (insert y (B j) ∩ A k) then 1 else 0) = 1 := by
      rw [show (insert x (B i) ∩ insert y (B j)) ∩ A k =
        (insert x (B i) ∩ A k) ∩ (insert y (B j) ∩ A k) by ext z; simp only [mem_inter]; tauto]
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hmem_inter hxA (k := k))
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hmem_inter hyA (k := k))
      rw [hs, ht]; split_ifs with hd
      · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, zero_add]
      · obtain rfl : s = t := by by_contra hne; exact hd (Finset.disjoint_singleton.mpr hne)
        simp
    have hsum_card : (B i ∩ B j).card + (Finset.univ.filter fun k ↦
        Disjoint (insert x (B i) ∩ A k) (insert y (B j) ∩ A k)).card = ℓ := by
      rw [← hinter_eq, ← hbi, card_biUnion hpw, Finset.card_filter, ← Finset.sum_add_distrib]
      simpa using Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hterm k
    obtain ⟨r, hr⟩ := h.odd_card_inter_add i j
    exact ⟨r - (B i ∩ B j).card, by omega⟩

/-- The enlarged family `coreFamily A B` has cardinality `|⋃ i, A i| - |U(B)|`. -/
theorem IsCore.card_coreFamily_eq (h : IsCore A B) :
    (coreFamily A B).card = (Finset.univ.biUnion A).card - (coreUnion B).card := by
  have hsdiff {i : Fin ℓ} {x : α} (hxU : x ∉ coreUnion B) :
      insert x (B i) \ coreUnion B = {x} := by
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨hz, hzU⟩ ↦ hz.resolve_right fun hzB ↦ hzU (mem_coreUnion_iff.mpr ⟨i, hzB⟩),
      by rintro rfl; exact ⟨Or.inl rfl, hxU⟩⟩
  have hinj {i j : Fin ℓ} {x y : α} (hx : x ∈ A i \ coreUnion B) (hy : y ∈ A j \ coreUnion B)
      (heq : insert x (B i) = insert y (B j)) : x = y :=
    Finset.singleton_injective <| by
      rw [← hsdiff (mem_sdiff.mp hx).2, ← hsdiff (mem_sdiff.mp hy).2, heq]
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ))
      (fun i ↦ (A i \ coreUnion B).image fun x ↦ insert x (B i)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun S hSi hSj ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hSi; obtain ⟨y, hy, heq⟩ := mem_image.mp hSj
      exact Finset.disjoint_left.mp (h.pairwise_disjoint hij) (mem_sdiff.mp hx).1
        (hinj hx hy heq.symm ▸ (mem_sdiff.mp hy).1)
  have hpwA : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)) A :=
    fun i _ j _ hij ↦ h.pairwise_disjoint hij
  have hadd : (∑ i, (A i \ coreUnion B).card) + (coreUnion B).card =
      (Finset.univ.biUnion A).card := by
    rw [h.card_coreUnion_eq_sum_coreType, ← Finset.sum_add_distrib, card_biUnion hpwA]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [coreType_apply, Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
  rw [coreFamily_def, card_biUnion hpw, Finset.sum_congr rfl fun i _ ↦
    Finset.card_image_of_injOn fun x hx y hy heq ↦ hinj hx hy heq]
  omega

/-- Reindexing an `ℓ`-core along `e : Fin ℓ' ≃ Fin ℓ` preserves `IsCore`. -/
theorem IsCore.reindex {ℓ' : ℕ} (h : IsCore A B) (e : Fin ℓ' ≃ Fin ℓ) :
    IsCore (A ∘ e) (B ∘ e) := by
  have hℓ : ℓ' = ℓ := by simpa using Fintype.card_congr e
  have hbi : Finset.univ.biUnion (A ∘ e) = Finset.univ.biUnion A := by
    ext z; simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hz⟩ ↦ ⟨e i, hz⟩, fun ⟨j, hz⟩ ↦ ⟨e.symm j, by simpa using hz⟩⟩
  exact (isCore_iff _ _).mpr ⟨hℓ ▸ h.three_le,
    fun i j hij ↦ h.pairwise_disjoint (e.injective.ne hij),
    fun i ↦ hbi.symm ▸ h.subset_biUnion (e i), fun i ↦ h.disjoint_self (e i),
    fun i j hij ↦ h.card_inter_eq (e.injective.ne hij),
    fun i j ↦ hℓ ▸ h.odd_card_inter_add (e i) (e j)⟩

end CoreAPI

/-- Existence of an `ℓ`-core realizing the class-size type tuple `x : Fin ℓ → ℕ`. -/
def ExistsCoreOfType {ℓ : ℕ} (x : Fin ℓ → ℕ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (A B : Fin ℓ → Finset α),
    IsCore A B ∧ ∀ i, coreType A B i = x i
theorem existsCoreOfType_def {ℓ : ℕ} (x : Fin ℓ → ℕ) :
    ExistsCoreOfType x = (∃ (α : Type) (_ : DecidableEq α) (A B : Fin ℓ → Finset α),
      IsCore A B ∧ ∀ i, coreType A B i = x i) := by rfl
@[simp, grind =] theorem existsCoreOfType_iff {ℓ : ℕ} (x : Fin ℓ → ℕ) :
    ExistsCoreOfType x ↔ ∃ (α : Type) (_ : DecidableEq α) (A B : Fin ℓ → Finset α),
      IsCore A B ∧ ∀ i, coreType A B i = x i := by rfl
theorem ExistsCoreOfType.three_le {ℓ : ℕ} {x : Fin ℓ → ℕ} (hx : ExistsCoreOfType x) :
    3 ≤ ℓ := by obtain ⟨_, _, _, _, hcore, -⟩ := hx; exact hcore.three_le

/-- Normalized-classes characterization of `ExistsCoreOfType` (`coreUnion B = ⋃ i, A_i`). -/
theorem existsCoreOfType_iff_classes {ℓ : ℕ} (x : Fin ℓ → ℕ) :
    ExistsCoreOfType x ↔ ∃ (α : Type) (_ : DecidableEq α) (A B : Fin ℓ → Finset α),
      IsCore A B ∧ coreUnion B = Finset.univ.biUnion A ∧ ∀ i, (A i).card = x i := by
  refine ⟨fun ⟨α, _, A, B, hcore, htype⟩ ↦ ?_, fun ⟨α, _, A, B, hcore, hU, hcard⟩ ↦ ?_⟩
  · let A' : Fin ℓ → Finset α := fun i ↦ coreUnion B ∩ A i
    have hU : coreUnion B = Finset.univ.biUnion A' := by
      ext z; simp only [A', mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun hz ↦ let ⟨j, _, hzj⟩ := mem_biUnion.mp (hcore.coreUnion_subset hz)
        ⟨j, hz, hzj⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
    refine ⟨α, inferInstance, A', B, (isCore_iff A' B).mpr ⟨hcore.three_le,
      fun i j hij ↦ (hcore.pairwise_disjoint hij).mono inter_subset_right inter_subset_right,
      fun i ↦ hU ▸ Finset.subset_biUnion_of_mem B (Finset.mem_univ i),
      fun i ↦ (hcore.disjoint_self i).mono_right inter_subset_right,
      fun i j hij ↦ ?_, hcore.odd_card_inter_add⟩, hU, htype⟩
    rw [show B i ∩ A' j = B i ∩ A j by
      ext z; simp only [A', mem_inter]
      exact ⟨fun ⟨hzB, _, hzA⟩ ↦ ⟨hzB, hzA⟩,
        fun ⟨hzB, hzA⟩ ↦ ⟨hzB, mem_coreUnion_iff.mpr ⟨i, hzB⟩, hzA⟩⟩, hcore.card_inter_eq hij]
  · exact ⟨α, inferInstance, A, B, hcore, fun i ↦ by
      rw [coreType_apply,
        Finset.inter_eq_right.mpr (hU ▸ Finset.subset_biUnion_of_mem A (Finset.mem_univ i)),
        hcard i]⟩

/-- Reindexing a core type along `e : Fin ℓ' ≃ Fin ℓ` preserves `ExistsCoreOfType`. -/
theorem ExistsCoreOfType.reindex {ℓ ℓ' : ℕ} {x : Fin ℓ → ℕ} (hx : ExistsCoreOfType x)
    (e : Fin ℓ' ≃ Fin ℓ) : ExistsCoreOfType (x ∘ e) := by
  obtain ⟨α, _, A, B, hcore, htype⟩ := hx
  have hU : coreUnion (B ∘ e) = coreUnion B := by
    ext z; simp only [mem_coreUnion_iff, Function.comp_apply]
    exact ⟨fun ⟨i, hz⟩ ↦ ⟨e i, hz⟩, fun ⟨j, hz⟩ ↦ ⟨e.symm j, by simpa using hz⟩⟩
  exact ⟨α, inferInstance, A ∘ e, B ∘ e, hcore.reindex e, fun i ↦ by
    rw [coreType_apply, Function.comp_apply, hU, ← coreType_apply, htype (e i)]; rfl⟩

/-- Transporting `ExistsCoreOfType` along an index-length equality `hℓ : ℓ = ℓ'`. -/
theorem ExistsCoreOfType.congr {ℓ ℓ' : ℕ} {x : Fin ℓ → ℕ} {y : Fin ℓ' → ℕ}
    (hx : ExistsCoreOfType x) (hℓ : ℓ = ℓ')
    (hy : ∀ i : Fin ℓ', y i = x (Fin.cast hℓ.symm i)) : ExistsCoreOfType y :=
  (funext hy : y = x ∘ (Fin.castOrderIso hℓ.symm).toEquiv) ▸
    hx.reindex (Fin.castOrderIso hℓ.symm).toEquiv

/-- Universe-polymorphic core embedding into pairwise disjoint sets `A` with `x i ≤ |A i|`. -/
theorem ExistsCoreOfType.exists_isCore_of_le_card {β : Type*} [DecidableEq β] {ℓ : ℕ}
    {x : Fin ℓ → ℕ} (hx : ExistsCoreOfType x) {A : Fin ℓ → Finset β}
    (hdisj : Pairwise (Disjoint on A)) (hle : ∀ i, x i ≤ (A i).card) :
    ∃ B : Fin ℓ → Finset β,
      IsCore A B ∧ (∀ i, coreType A B i = x i) ∧ (coreUnion B).card = ∑ i, x i := by
  classical
  obtain ⟨α, _, A₀, B₀, hcore₀, hU₀, hcard₀⟩ := (existsCoreOfType_iff_classes x).mp hx
  have h3 : 3 ≤ ℓ := hcore₀.three_le
  have h1pos : 0 < (A ⟨1, by omega⟩).card := by
    have hc1 := hcore₀.card_inter_eq
      (show (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ from fun h ↦ by simpa using congrArg Fin.val h)
    have hsub : (B₀ ⟨0, by omega⟩ ∩ A₀ ⟨1, by omega⟩).card ≤ (A₀ ⟨1, by omega⟩).card :=
      Finset.card_le_card inter_subset_right
    have := hcard₀ ⟨1, by omega⟩; have := hle ⟨1, by omega⟩; omega
  obtain ⟨b₀, -⟩ := Finset.card_pos.mp h1pos
  choose C hCA hCcard using fun i ↦ Finset.exists_subset_card_eq (hcard₀ i ▸ hle i)
  let eC (i : Fin ℓ) : ↥(A₀ i) ≃ ↥(C i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hCcard i])
  let g (a : α) : β := if h : ∃ i, a ∈ A₀ i then (eC h.choose ⟨a, h.choose_spec⟩).1 else b₀
  have hg_eq {i : Fin ℓ} {a : α} (ha : a ∈ A₀ i) : g a = (eC i ⟨a, ha⟩).1 := by
    have hex : ∃ j, a ∈ A₀ j := ⟨i, ha⟩
    simp only [g, hex, dite_true]
    have hsub : (⟨hex.choose, hex.choose_spec⟩ : {j : Fin ℓ // a ∈ A₀ j}) = ⟨i, ha⟩ :=
      Subtype.ext <| by
        by_contra hne
        exact Finset.disjoint_left.mp (hcore₀.pairwise_disjoint hne) hex.choose_spec ha
    exact congrArg (fun p : {j : Fin ℓ // a ∈ A₀ j} ↦ (eC p.1 ⟨a, p.2⟩).1) hsub
  have hg_mem {i : Fin ℓ} {a : α} (ha : a ∈ A₀ i) : g a ∈ A i :=
    hg_eq ha ▸ hCA i (eC i ⟨a, ha⟩).2
  let V₀ := Finset.univ.biUnion A₀
  have hg_inj : Set.InjOn g (V₀ : Set α) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    obtain ⟨i₁, -, h₁⟩ := Finset.mem_biUnion.mp ha₁
    obtain ⟨i₂, -, h₂⟩ := Finset.mem_biUnion.mp ha₂
    obtain rfl : i₁ = i₂ := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hg_mem h₁) (heq ▸ hg_mem h₂)
    rw [hg_eq h₁, hg_eq h₂] at heq
    exact congrArg Subtype.val ((eC i₁).injective (Subtype.ext heq))
  have himg_inter_A {S : Finset α} (hS : S ⊆ V₀) (j : Fin ℓ) :
      (S.image g ∩ A j).card = (S ∩ A₀ j).card := by
    have heq : S.image g ∩ A j = (S ∩ A₀ j).image g := by
      ext b; simp only [mem_inter, mem_image]
      refine ⟨fun ⟨⟨a, haS, hab⟩, hbA⟩ ↦ ⟨a, ⟨haS, ?_⟩, hab⟩,
        fun ⟨a, ⟨haS, haA⟩, hab⟩ ↦ ⟨⟨a, haS, hab⟩, hab ▸ hg_mem haA⟩⟩
      obtain ⟨k, -, hak⟩ := Finset.mem_biUnion.mp (hS haS)
      obtain rfl : k = j := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hg_mem hak) (hab ▸ hbA)
      exact hak
    rw [heq, Finset.card_image_of_injOn
      (hg_inj.mono (Finset.coe_subset.mpr (inter_subset_left.trans hS)))]
  let B (i : Fin ℓ) : Finset β := (B₀ i).image g
  have hB_inter_B (i j : Fin ℓ) : (B i ∩ B j).card = (B₀ i ∩ B₀ j).card := by
    have heq : B i ∩ B j = (B₀ i ∩ B₀ j).image g := by
      ext b; simp only [B, mem_inter, mem_image]
      exact ⟨fun ⟨⟨a₁, h₁, ha₁⟩, ⟨a₂, h₂, ha₂⟩⟩ ↦
        ⟨a₁, ⟨h₁, hg_inj (hcore₀.subset_biUnion i h₁) (hcore₀.subset_biUnion j h₂)
          (ha₁.trans ha₂.symm) ▸ h₂⟩, ha₁⟩,
        fun ⟨a, ⟨h₁, h₂⟩, hab⟩ ↦ ⟨⟨a, h₁, hab⟩, ⟨a, h₂, hab⟩⟩⟩
    rw [heq, Finset.card_image_of_injOn (hg_inj.mono
      (Finset.coe_subset.mpr (inter_subset_left.trans (hcore₀.subset_biUnion i))))]
  have hU_eq : coreUnion B = (coreUnion B₀).image g := by
    ext b; simp only [mem_coreUnion_iff, B, mem_image]
    exact ⟨fun ⟨i, a, ha, hab⟩ ↦ ⟨a, ⟨i, ha⟩, hab⟩, fun ⟨a, ⟨i, ha⟩, hab⟩ ↦ ⟨i, a, ha, hab⟩⟩
  have hcore : IsCore A B := (isCore_iff A B).mpr ⟨h3, hdisj, fun i b hb ↦ by
      obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨j, -, haj⟩ := Finset.mem_biUnion.mp (hcore₀.subset_biUnion i haB)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hg_mem haj⟩,
    fun i ↦ by rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero,
      himg_inter_A (hcore₀.subset_biUnion i) i,
      Finset.disjoint_iff_inter_eq_empty.mp (hcore₀.disjoint_self i), Finset.card_empty],
    fun i j hij ↦ (himg_inter_A (hcore₀.subset_biUnion i) j).trans (hcore₀.card_inter_eq hij),
    fun i j ↦ hB_inter_B i j ▸ hcore₀.odd_card_inter_add i j⟩
  have htype (i : Fin ℓ) : coreType A B i = x i := by
    rw [coreType_apply, hU_eq, himg_inter_A hcore₀.coreUnion_subset i, hU₀,
      Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem A₀ (Finset.mem_univ i)), hcard₀ i]
  exact ⟨B, hcore, htype, hcore.card_coreUnion_eq_sum_coreType.trans
    (Finset.sum_congr rfl fun i _ ↦ htype i)⟩

/-! ### 2. Core Fusion -/

/-- The fused core type `(x_0, ..., x_{p-2}, x_{p-1} + y_0, y_1, ..., y_{q-1})` on
`Fin (p + q - 1)`. -/
def fusionType {p q : ℕ} (x : Fin p → ℕ) (y : Fin q → ℕ) (k : Fin (p + q - 1)) : ℕ :=
  (if hk : k.1 < p then x ⟨k.1, hk⟩ else 0) +
    (if hk : p - 1 ≤ k.1 ∧ k.1 - (p - 1) < q then y ⟨k.1 - (p - 1), hk.2⟩ else 0)
theorem fusionType_def {p q : ℕ} (x : Fin p → ℕ) (y : Fin q → ℕ) :
    fusionType x y = fun k ↦ (if hk : k.1 < p then x ⟨k.1, hk⟩ else 0) +
      (if hk : p - 1 ≤ k.1 ∧ k.1 - (p - 1) < q then y ⟨k.1 - (p - 1), hk.2⟩ else 0) := by rfl
@[simp, grind =] theorem fusionType_apply {p q : ℕ} (x : Fin p → ℕ) (y : Fin q → ℕ)
    (k : Fin (p + q - 1)) : fusionType x y k = (if hk : k.1 < p then x ⟨k.1, hk⟩ else 0) +
      (if hk : p - 1 ≤ k.1 ∧ k.1 - (p - 1) < q then y ⟨k.1 - (p - 1), hk.2⟩ else 0) := by rfl
theorem fusionType_of_lt {p q : ℕ} (x : Fin p → ℕ) (y : Fin q → ℕ) {k : Fin (p + q - 1)}
    (hk : k.1 < p - 1) : fusionType x y k = x ⟨k.1, by omega⟩ := by
  rw [fusionType_apply]; split_ifs <;> omega
theorem fusionType_pred {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (x : Fin p → ℕ) (y : Fin q → ℕ)
    {k : Fin (p + q - 1)} (hk : k.1 = p - 1) :
    fusionType x y k = x ⟨p - 1, by omega⟩ + y ⟨0, hq⟩ := by
  simp only [fusionType_apply, show k.1 < p by omega,
    show p - 1 ≤ k.1 ∧ k.1 - (p - 1) < q from ⟨by omega, by omega⟩, dite_true]
  exact congrArg₂ (· + ·) (congrArg x (Fin.ext hk)) (congrArg y (Fin.ext (by dsimp; omega)))
theorem fusionType_of_ge {p q : ℕ} (hp : 1 ≤ p) (x : Fin p → ℕ) (y : Fin q → ℕ)
    {k : Fin (p + q - 1)} (hk : p ≤ k.1) :
    fusionType x y k = y ⟨k.1 - (p - 1), by omega⟩ := by
  rw [fusionType_apply]; split_ifs <;> omega

private lemma card_sum_union_inter {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (L₁ L₂ : Finset α₁) (R₁ R₂ : Finset α₂) :
    ((L₁.map Embedding.inl ∪ R₁.map Embedding.inr) ∩
      (L₂.map Embedding.inl ∪ R₂.map Embedding.inr)).card =
      (L₁ ∩ L₂).card + (R₁ ∩ R₂).card := by
  rw [show (L₁.map Embedding.inl ∪ R₁.map Embedding.inr) ∩
      (L₂.map Embedding.inl ∪ R₂.map Embedding.inr) =
      (L₁ ∩ L₂).map Embedding.inl ∪ (R₁ ∩ R₂).map Embedding.inr by ext z; cases z <;> simp,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by simp)),
    Finset.card_map, Finset.card_map]

/-- Core fusion: fusing a `p`-core of type `x` with a `q`-core of type `y` yields a
`(p + q - 1)`-core of type `fusionType x y`. -/
theorem ExistsCoreOfType.fusion {p q : ℕ} {x : Fin p → ℕ} {y : Fin q → ℕ}
    (hx : ExistsCoreOfType x) (hy : ExistsCoreOfType y) :
    ExistsCoreOfType (fusionType x y) := by
  obtain ⟨α₁, _, A₁, B₁, hcore₁, hU₁, hcard₁⟩ := (existsCoreOfType_iff_classes x).mp hx
  obtain ⟨α₂, _, A₂, B₂, hcore₂, hU₂, hcard₂⟩ := (existsCoreOfType_iff_classes y).mp hy
  have hp : 3 ≤ p := hcore₁.three_le; have hq : 3 ≤ q := hcore₂.three_le
  have hds₁ (i : Fin p) : (B₁ i ∩ A₁ i).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (hcore₁.disjoint_self i))
  have hds₂ (j : Fin q) : (B₂ j ∩ A₂ j).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (hcore₂.disjoint_self j))
  let AL (k : Fin (p + q - 1)) : Finset α₁ := if hk : k.1 < p then A₁ ⟨k.1, hk⟩ else ∅
  let AR (k : Fin (p + q - 1)) : Finset α₂ :=
    if hk : p - 1 ≤ k.1 then A₂ ⟨k.1 - (p - 1), by omega⟩ else ∅
  let idxL (k : Fin (p + q - 1)) : Fin p := ⟨min k.1 (p - 1), by omega⟩
  let idxR (k : Fin (p + q - 1)) : Fin q := ⟨k.1 - (p - 1), by omega⟩
  let A (k : Fin (p + q - 1)) : Finset (α₁ ⊕ α₂) :=
    (AL k).map Embedding.inl ∪ (AR k).map Embedding.inr
  let B (k : Fin (p + q - 1)) : Finset (α₁ ⊕ α₂) :=
    (B₁ (idxL k)).map Embedding.inl ∪ (B₂ (idxR k)).map Embedding.inr
  have hBA_L (k₁ k₂ : Fin (p + q - 1)) : (B₁ (idxL k₁) ∩ AL k₂).card =
      if k₂.1 < p then (if min k₁.1 (p - 1) = k₂.1 then 0 else 1) else 0 := by
    simp only [AL, idxL]; split_ifs with hk2 heq
    · exact (congrArg (fun i ↦ (B₁ i ∩ A₁ ⟨k₂.1, hk2⟩).card) (Fin.ext heq)).trans (hds₁ _)
    · exact hcore₁.card_inter_eq fun h ↦ heq (congrArg Fin.val h)
    · simp
  have hBA_R (k₁ k₂ : Fin (p + q - 1)) : (B₂ (idxR k₁) ∩ AR k₂).card =
      if p - 1 ≤ k₂.1 then (if k₁.1 - (p - 1) = k₂.1 - (p - 1) then 0 else 1) else 0 := by
    simp only [AR, idxR]; split_ifs with hk2 heq
    · exact (congrArg (fun j ↦ (B₂ j ∩ A₂ ⟨k₂.1 - (p - 1), by omega⟩).card)
        (Fin.ext heq)).trans (hds₂ _)
    · exact hcore₂.card_inter_eq fun h ↦ heq (congrArg Fin.val h)
    · simp
  have hB_sub (k : Fin (p + q - 1)) : B k ⊆ Finset.univ.biUnion A := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzL | hzR
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hzL
      obtain ⟨i, -, hai⟩ := Finset.mem_biUnion.mp (hcore₁.subset_biUnion (idxL k) ha)
      exact Finset.mem_biUnion.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨a, by simp only [AL, i.2, dite_true]; exact hai, rfl⟩)⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hzR
      obtain ⟨j, -, hbj⟩ := Finset.mem_biUnion.mp (hcore₂.subset_biUnion (idxR k) hb)
      have hge : p - 1 ≤ j.1 + (p - 1) := by omega
      exact Finset.mem_biUnion.mpr ⟨⟨j.1 + (p - 1), by omega⟩, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨b, by simp only [AR, hge, dite_true, Nat.add_sub_cancel]; exact hbj, rfl⟩)⟩
  have hcore : IsCore A B := (isCore_iff A B).mpr ⟨by omega, fun k₁ k₂ hk12 ↦ by
      change Disjoint (A k₁) (A k₂)
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, card_sum_union_inter]
      have hL0 : (AL k₁ ∩ AL k₂).card = 0 := by
        simp only [AL]; split_ifs with h1 h2
        · exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
            (hcore₁.pairwise_disjoint fun h ↦ hk12 (Fin.ext (by simpa using congrArg Fin.val h))))
        all_goals simp
      have hR0 : (AR k₁ ∩ AR k₂).card = 0 := by
        simp only [AR]; split_ifs with h1 h2
        · exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
            (hcore₂.pairwise_disjoint fun h ↦ hk12
              (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))))
        all_goals simp
      omega,
    hB_sub, fun k ↦ by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, card_sum_union_inter,
        hBA_L, hBA_R]; split_ifs <;> omega,
    fun k₁ k₂ hk12 ↦ by
      have := Fin.val_ne_of_ne hk12; rw [card_sum_union_inter, hBA_L, hBA_R]; split_ifs <;> omega,
    fun k₁ k₂ ↦ by
      rw [card_sum_union_inter]
      obtain ⟨r₁, hr₁⟩ := hcore₁.odd_card_inter_add (idxL k₁) (idxL k₂)
      obtain ⟨r₂, hr₂⟩ := hcore₂.odd_card_inter_add (idxR k₁) (idxR k₂)
      exact ⟨r₁ + r₂, by omega⟩⟩
  have hU : coreUnion B = Finset.univ.biUnion A :=
    Finset.Subset.antisymm hcore.coreUnion_subset <| Finset.biUnion_subset.mpr fun k _ z hz ↦ by
      rcases Finset.mem_union.mp hz with hzL | hzR
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hzL
        simp only [AL] at ha; split_ifs at ha with hk
        · obtain ⟨i, hai⟩ := mem_coreUnion_iff.mp
            (hU₁.symm ▸ Finset.mem_biUnion.mpr ⟨(⟨k.1, hk⟩ : Fin p), Finset.mem_univ _, ha⟩)
          have hidx : idxL ⟨i.1, by omega⟩ = i := Fin.ext (by dsimp [idxL]; omega)
          exact mem_coreUnion_iff.mpr ⟨⟨i.1, by omega⟩,
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, hidx ▸ hai, rfl⟩)⟩
        · simp at ha
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hzR
        simp only [AR] at hb; split_ifs at hb with hk
        · obtain ⟨j, hbj⟩ := mem_coreUnion_iff.mp (hU₂.symm ▸ Finset.mem_biUnion.mpr
            ⟨(⟨k.1 - (p - 1), by omega⟩ : Fin q), Finset.mem_univ _, hb⟩)
          have hidx : idxR ⟨j.1 + (p - 1), by omega⟩ = j := Fin.ext (by dsimp [idxR]; omega)
          exact mem_coreUnion_iff.mpr ⟨⟨j.1 + (p - 1), by omega⟩,
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, hidx ▸ hbj, rfl⟩)⟩
        · simp at hb
  refine (existsCoreOfType_iff_classes (fusionType x y)).mpr
    ⟨α₁ ⊕ α₂, inferInstance, A, B, hcore, hU, fun k ↦ ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by simp)),
    Finset.card_map, Finset.card_map, fusionType_apply]
  congr 1
  · simp only [AL]; split_ifs with hk; exacts [hcard₁ ⟨k.1, hk⟩, rfl]
  · have hlt_q : k.1 - (p - 1) < q := by omega
    by_cases hk : p - 1 ≤ k.1
    · simp only [AR, hk, hlt_q, and_self, dite_true]; exact hcard₂ _
    · simp only [AR, hk, false_and, dite_false, Finset.card_empty]

/-! ### 3. Explicit Base Cores `B_3, B_4, B_5` and Mod-4 Induction -/

/-- Explicit `3`-core `B_3` of type `(2, 2, 2)` on `Fin 6`. -/
theorem existsCoreOfType_three : ExistsCoreOfType ![2, 2, 2] :=
  ⟨Fin 6, inferInstance, ![{0, 1}, {2, 3}, {4, 5}], ![{2, 4}, {0, 5}, {1, 3}],
    (isCore_iff _ _).mpr ⟨by decide, fun i j hij ↦ by revert i j hij; decide, by decide, by decide,
      by decide, fun i j ↦ Nat.odd_iff.mpr (by revert i j; decide)⟩,
    fun i ↦ by simp only [coreType_apply, coreUnion_def]; revert i; decide⟩

/-- Explicit `4`-core `B_4` of type `(2, 2, 2, 1)` on `Fin 7`. -/
theorem existsCoreOfType_four : ExistsCoreOfType ![2, 2, 2, 1] :=
  ⟨Fin 7, inferInstance, ![{0, 1}, {2, 3}, {4, 5}, {6}],
    ![{2, 4, 6}, {0, 5, 6}, {1, 3, 6}, {1, 2, 5}],
    (isCore_iff _ _).mpr ⟨by decide, fun i j hij ↦ by revert i j hij; decide, by decide, by decide,
      by decide, fun i j ↦ Nat.odd_iff.mpr (by revert i j; decide)⟩,
    fun i ↦ by simp only [coreType_apply, coreUnion_def]; revert i; decide⟩

/-- Explicit `5`-core `B_5` of type `(2, 2, 2, 1, 1)` on `Fin 8`. -/
theorem existsCoreOfType_five : ExistsCoreOfType ![2, 2, 2, 1, 1] :=
  ⟨Fin 8, inferInstance, ![{0, 1}, {2, 3}, {4, 5}, {6}, {7}],
    ![{2, 4, 6, 7}, {0, 5, 6, 7}, {1, 3, 6, 7}, {1, 2, 5, 7}, {0, 3, 4, 6}],
    (isCore_iff _ _).mpr ⟨by decide, fun i j hij ↦ by revert i j hij; decide, by decide, by decide,
      by decide, fun i j ↦ Nat.odd_iff.mpr (by revert i j; decide)⟩,
    fun i ↦ by simp only [coreType_apply, coreUnion_def]; revert i; decide⟩

/-- For every `1 ≤ m`, there exists a `(4 * m + 1)`-core of type `(1, 2, ..., 2, 1)`. -/
theorem existsCoreOfType_four_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    ExistsCoreOfType (fun i : Fin (4 * m + 1) ↦ if i.1 = 0 ∨ i.1 = 4 * m then 1 else 2) := by
  have h5 : ExistsCoreOfType (fun i : Fin 5 ↦ if i.1 = 0 ∨ i.1 = 4 then 1 else 2) :=
    (show (![2, 2, 2, 1, 1] ∘ ⇑(Equiv.swap (0 : Fin 5) 3)) =
      fun i : Fin 5 ↦ if i.1 = 0 ∨ i.1 = 4 then 1 else 2 by funext i; revert i; decide) ▸
      existsCoreOfType_five.reindex (Equiv.swap (0 : Fin 5) 3)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using h5
  | succ d ih =>
    refine ((ih (by omega)).fusion h5).congr (by omega) fun i ↦ ?_
    simp only [fusionType_apply, Fin.val_cast]; split_ifs <;> omega

/-- For every `m : ℕ`, there exists a `(4 * m + 4)`-core of type `(2, ..., 2, 1)`. -/
theorem existsCoreOfType_four_mul_add_four (m : ℕ) :
    ExistsCoreOfType (fun i : Fin (4 * m + 4) ↦ if i.1 = 4 * m + 3 then 1 else 2) := by
  have h4 : ExistsCoreOfType (fun i : Fin 4 ↦ if i.1 = 3 then 1 else 2) :=
    (show (![2, 2, 2, 1] : Fin 4 → ℕ) = fun i : Fin 4 ↦ if i.1 = 3 then 1 else 2 by
      funext i; revert i; decide) ▸ existsCoreOfType_four
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact h4
  · refine (h4.fusion (existsCoreOfType_four_mul_add_one hm)).congr (by omega) fun i ↦ ?_
    simp only [fusionType_apply, Fin.val_cast]; split_ifs <;> omega

/-- For every `m : ℕ`, there exists a `(4 * m + 3)`-core of uniform type `(2, ..., 2)`. -/
theorem existsCoreOfType_four_mul_add_three (m : ℕ) :
    ExistsCoreOfType (fun _ : Fin (4 * m + 3) ↦ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (show (![2, 2, 2] : Fin 3 → ℕ) = fun _ : Fin 3 ↦ 2 by funext i; revert i; decide) ▸
      existsCoreOfType_three
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h4' : ExistsCoreOfType (fun i : Fin 4 ↦ if i.1 = 0 then 1 else 2) :=
      (show (![2, 2, 2, 1] ∘ ⇑(Equiv.swap (0 : Fin 4) 3)) =
        fun i : Fin 4 ↦ if i.1 = 0 then 1 else 2 by funext i; revert i; decide) ▸
        existsCoreOfType_four.reindex (Equiv.swap (0 : Fin 4) 3)
    refine ((existsCoreOfType_four_mul_add_four d).fusion h4').congr (by omega) fun i ↦ ?_
    simp only [fusionType_apply, Fin.val_cast]; split_ifs <;> omega

/-- For every `m : ℕ`, there exists a `(4 * m + 6)`-core of type `(2, 2, 3, 2, ..., 2)`. -/
theorem existsCoreOfType_four_mul_add_six (m : ℕ) :
    ExistsCoreOfType (fun i : Fin (4 * m + 6) ↦ if i.1 = 2 then 3 else 2) := by
  have h4m4' : ExistsCoreOfType (fun i : Fin (4 * m + 4) ↦ if i.1 = 0 then 1 else 2) := by
    let sw := Equiv.swap (⟨0, by omega⟩ : Fin (4 * m + 4)) ⟨4 * m + 3, by omega⟩
    refine ((existsCoreOfType_four_mul_add_four m).reindex sw).congr rfl fun i ↦ ?_
    simp only [Function.comp_apply, Fin.cast_refl, id_eq]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [sw]
    · by_cases hi3 : i = ⟨4 * m + 3, by omega⟩
      · subst hi3; simp [sw, Equiv.swap_apply_right]
      · have hsw : (sw i).1 = i.1 := congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hi0 hi3)
        simp only [hsw, show i.1 ≠ 0 from fun h ↦ hi0 (Fin.ext h),
          show i.1 ≠ 4 * m + 3 from fun h ↦ hi3 (Fin.ext h), ite_false]
  refine ((existsCoreOfType_four_mul_add_three 0).fusion h4m4').congr (by omega) fun i ↦ ?_
  simp only [fusionType_apply, Fin.val_cast]; split_ifs <;> omega

/-- For `3 ≤ ℓ` and pairwise disjoint `A` with `∀ i, 2 ≤ |A i|` and `∃ i, 3 ≤ |A i|`, there exists
an `ℓ`-core `B` on `A` with `|U(B)| ≤ 2 * ℓ + 1`. -/
theorem exists_isCore_card_coreUnion_le {α : Type*} [DecidableEq α] {ℓ : ℕ}
    {A : Fin ℓ → Finset α} (hℓ : 3 ≤ ℓ) (hdisj : Pairwise (Disjoint on A))
    (hge2 : ∀ i, 2 ≤ (A i).card) (hge3 : ∃ i, 3 ≤ (A i).card) :
    ∃ B : Fin ℓ → Finset α, IsCore A B ∧ (coreUnion B).card ≤ 2 * ℓ + 1 := by
  suffices hex : ∃ x : Fin ℓ → ℕ,
      ExistsCoreOfType x ∧ (∀ i, x i ≤ (A i).card) ∧ (∑ i, x i) ≤ 2 * ℓ + 1 by
    obtain ⟨x, hx, hle, hsum⟩ := hex
    obtain ⟨B, hcore, -, hcardU⟩ := hx.exists_isCore_of_le_card hdisj hle
    exact ⟨B, hcore, hcardU.trans_le hsum⟩
  have of_le2 {k : ℕ} {y : Fin k → ℕ} (hy : ExistsCoreOfType y) (hk : ℓ = k)
      (hle2 : ∀ j, y j ≤ 2) :
      ∃ x : Fin ℓ → ℕ, ExistsCoreOfType x ∧ (∀ i, x i ≤ (A i).card) ∧ (∑ i, x i) ≤ 2 * ℓ + 1 := by
    cases hk; refine ⟨y, hy, fun i ↦ (hle2 i).trans (hge2 i), ?_⟩
    have h1 : ∑ i, y i ≤ ∑ _i : Fin ℓ, 2 := Finset.sum_le_sum fun i _ ↦ hle2 i
    have h2 : (∑ _i : Fin ℓ, 2) = 2 * ℓ := by simp [mul_comm]
    omega
  rcases (by omega : ℓ % 4 = 0 ∨ ℓ % 4 = 1 ∨ ℓ % 4 = 2 ∨ ℓ % 4 = 3) with h0 | h1 | h2 | h3
  · exact of_le2 (existsCoreOfType_four_mul_add_four (ℓ / 4 - 1)) (by omega)
      (fun _ ↦ by split_ifs <;> omega)
  · exact of_le2 (existsCoreOfType_four_mul_add_one (m := ℓ / 4) (by omega)) (by omega)
      (fun _ ↦ by split_ifs <;> omega)
  · obtain ⟨i₀, hi₀⟩ := hge3
    have hx₀ : ExistsCoreOfType (fun i : Fin ℓ ↦ if i.1 = 2 then 3 else 2) :=
      (existsCoreOfType_four_mul_add_six ((ℓ - 6) / 4)).congr (by omega)
        fun i ↦ by simp [Fin.val_cast]
    let i₂ : Fin ℓ := ⟨2, by omega⟩; let sw := Equiv.swap i₂ i₀
    refine ⟨_, hx₀.reindex sw, fun i ↦ ?_, ?_⟩
    · simp only [Function.comp_apply]
      by_cases hii₀ : i = i₀
      · subst hii₀; rw [Equiv.swap_apply_right]; exact hi₀
      · have hne : sw i ≠ i₂ := fun h ↦ hii₀ (by simpa [sw] using congrArg sw h)
        simp only [show (sw i).1 ≠ 2 from fun h ↦ hne (Fin.ext h), ite_false]; exact hge2 i
    · dsimp only [Function.comp_apply]
      rw [Equiv.sum_comp sw (fun j : Fin ℓ ↦ if j.1 = 2 then 3 else 2),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)]
      have hrest : (∑ j ∈ (Finset.univ : Finset (Fin ℓ)).erase i₂,
          (if j.1 = 2 then 3 else 2)) = 2 * (ℓ - 1) := by
        rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Fin.ext h) (Finset.mem_erase.mp hj).1]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i₂), mul_comm]
      have hi₂_val : (if i₂.1 = 2 then 3 else 2) = 3 := rfl
      rw [hi₂_val, hrest]; omega
  · exact of_le2 (existsCoreOfType_four_mul_add_three ((ℓ - 3) / 4)) (by omega) (fun _ ↦ le_rfl)

/-! ### 4. Complete-Graph XOR Multiproduct Lower Bound and Two-Sided Bounds -/

/-- Explicit construction lower bound for the XOR multiproduct of complete graphs when
`∃ i, 3 ≤ n i` (`ℕ` form without subtraction truncation). -/
theorem cliqueNum_piXorProd_top_ge_nat {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (hι : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) (hmax : ∃ i, 3 ≤ n i) :
    (∑ i, n i) - 2 * Fintype.card ι - 1 ≤
      (piXorProd fun i ↦ (⊤ : SimpleGraph (Fin (n i)))).cliqueNum := by
  classical
  let ℓ := Fintype.card ι; let e : Fin ℓ ≃ ι := (Fintype.equivFin ι).symm
  rw [← cliqueNum_eq_of_iso (piXorProdCongr e fun _ ↦ (SimpleGraph.Iso.refl :
      (⊤ : SimpleGraph (Fin (n _))) ≃g ⊤)), cliqueNum_piXorProd_top_eq]
  let A : Fin ℓ → Finset (Σ j : Fin ℓ, Fin (n (e j))) :=
    fun j ↦ Finset.univ.map ⟨Sigma.mk j, sigma_mk_injective⟩
  have hdisj : Pairwise (Disjoint on A) := fun j₁ j₂ hj12 ↦
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hz1; obtain ⟨_, -, h⟩ := Finset.mem_map.mp hz2
      exact hj12 (congrArg Sigma.fst h).symm
  have hcardA (j : Fin ℓ) : (A j).card = n (e j) := by simp [A]
  obtain ⟨i₀, hi₀⟩ := hmax
  obtain ⟨B, hcore, hU_le⟩ := exists_isCore_card_coreUnion_le hι hdisj
    (fun j ↦ (hcardA j).symm ▸ hn (e j)) ⟨e.symm i₀, by simpa [hcardA] using hi₀⟩
  have hcl := card_le_piXorProd_cliqueNum_of_isSemiIntersecting hcore.isSemiIntersecting_coreFamily
    hcardA
  have hpwA : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)) A :=
    fun j₁ _ j₂ _ hj12 ↦ hdisj hj12
  have hV_card : (Finset.univ.biUnion A).card = ∑ i : ι, n i := by
    rw [Finset.card_biUnion hpwA, Finset.sum_congr rfl fun j _ ↦ hcardA j]
    exact Equiv.sum_comp e n
  rw [hcore.card_coreFamily_eq, hV_card] at hcl
  exact (show (∑ i, n i) - 2 * Fintype.card ι - 1 ≤ (∑ i, n i) - (coreUnion B).card by
    dsimp only [ℓ] at hU_le; omega).trans hcl

/-- Lower bound for the clique number of the XOR multiproduct of complete graphs in `ℤ`. -/
theorem cliqueNum_piXorProd_top_ge {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (hι : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) :
    ((∑ i, n i : ℕ) : ℤ) - 2 * (Fintype.card ι : ℤ) - 1 ≤
      ((piXorProd fun i ↦ (⊤ : SimpleGraph (Fin (n i)))).cliqueNum : ℤ) := by
  by_cases hmax : ∃ i, 3 ≤ n i
  · have hnat := cliqueNum_piXorProd_top_ge_nat hι hn hmax
    obtain ⟨i₀, hi₀⟩ := hmax
    have hsum_ge : 2 * Fintype.card ι + 1 ≤ ∑ i, n i := by
      classical
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have herase : 2 * (Fintype.card ι - 1) ≤
          ∑ i ∈ (Finset.univ : Finset ι).erase i₀, n i := by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ i₀), mul_comm] using
          Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι).erase i₀) ↦ hn i
      omega
    omega
  · push Not at hmax
    have hn2 (i : ι) : n i = 2 := by have := hn i; have := hmax i; omega
    rw [show (∑ i, n i) = 2 * Fintype.card ι by simp [hn2, mul_comm]]; omega

/-- Lower bound for the clique number of the XOR multiproduct of complete graphs on arbitrary
finite vertex types `V : ι → Type*` with `2 ≤ Fintype.card (V i)`. -/
theorem cliqueNum_piXorProd_top_fintype_ge {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (hι : 3 ≤ Fintype.card ι) (hV : ∀ i, 2 ≤ Fintype.card (V i)) :
    ((∑ i, Fintype.card (V i) : ℕ) : ℤ) - 2 * (Fintype.card ι : ℤ) - 1 ≤
      ((piXorProd fun i ↦ (⊤ : SimpleGraph (V i))).cliqueNum : ℤ) := by
  have hiso : (piXorProd fun i ↦ (⊤ : SimpleGraph (V i))) ≃g
      piXorProd fun i ↦ (⊤ : SimpleGraph (Fin (Fintype.card (V i)))) :=
    Iso.piXorProdCongr fun i ↦ { toEquiv := Fintype.equivFin (V i), map_rel_iff' := by simp }
  rw [cliqueNum_eq_of_iso hiso]; exact cliqueNum_piXorProd_top_ge hι hV

/-- Two-sided bounds on `f_ℓ(n, 1)` for `3 ≤ ℓ` and `1 ≤ n` in `ℤ`. -/
theorem kneserXorCliqueNum_one_right_bounds {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : 1 ≤ n) :
    (ℓ : ℤ) * (n : ℤ) - 2 * (ℓ : ℤ) - 1 ≤ (kneserXorCliqueNum ℓ n 1 : ℤ) ∧
      (kneserXorCliqueNum ℓ n 1 : ℤ) ≤ (ℓ : ℤ) * (n : ℤ) - (ℓ : ℤ) + 1 := by
  refine ⟨?_, ?_⟩
  · by_cases hn2 : 2 ≤ n
    · rw [kneserXorCliqueNum_one_right_eq_top, xorPow_def]
      simpa using cliqueNum_piXorProd_top_ge (ι := Fin ℓ) (n := fun _ ↦ n)
        (by simpa using hℓ) (fun _ ↦ hn2)
    · obtain rfl : n = 1 := by omega
      omega
  · have hup := kneserXorCliqueNum_one_right_le (ℓ := ℓ) (n := n) (by omega) hn
    have hle_mul : ℓ ≤ ℓ * n := Nat.le_mul_of_pos_right ℓ hn; omega

/-- Natural-number form of the two-sided bounds on `f_ℓ(n, 1)` when `3 ≤ ℓ` and `3 ≤ n`. -/
theorem kneserXorCliqueNum_one_right_bounds_nat {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : 3 ≤ n) :
    ℓ * n - 2 * ℓ - 1 ≤ kneserXorCliqueNum ℓ n 1 ∧
      kneserXorCliqueNum ℓ n 1 ≤ ℓ * n - ℓ + 1 := by
  have ⟨hlo, hhi⟩ := kneserXorCliqueNum_one_right_bounds (ℓ := ℓ) (n := n) hℓ (by omega)
  have hge : 2 * ℓ + 1 ≤ ℓ * n := by nlinarith
  have hge' : ℓ ≤ ℓ * n := by nlinarith
  omega

/-- Concrete non-vacuity witness at `ℓ = 3, n = 3`: `2 ≤ f_3(3, 1) ≤ 7`. -/
theorem kneserXorCliqueNum_three_three_one_bounds :
    2 ≤ kneserXorCliqueNum 3 3 1 ∧ kneserXorCliqueNum 3 3 1 ≤ 7 := by
  simpa using kneserXorCliqueNum_one_right_bounds_nat (ℓ := 3) (n := 3) le_rfl le_rfl

/-- Boundary evaluation at `n = 1`: `f_ℓ(1, 1) = 1` for every `ℓ`. -/
@[simp] theorem kneserXorCliqueNum_one_mid_one (ℓ : ℕ) : kneserXorCliqueNum ℓ 1 1 = 1 := by
  rw [kneserXorCliqueNum_one_right_eq_top, show (⊤ : SimpleGraph (Fin 1)).xorPow ℓ = ⊥ by
    ext x y; simp only [bot_adj, iff_false]
    exact fun hadj ↦ ((⊤ : SimpleGraph (Fin 1)).xorPow ℓ).ne_of_adj hadj (Subsingleton.elim x y),
    cliqueNum_bot]

end Papers.arxiv_2510_01509
