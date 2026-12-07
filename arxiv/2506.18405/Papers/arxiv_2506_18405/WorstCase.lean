module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "$(\ell,δ)$-Diversity: Linkage-Robustness via a Composition Theorem", arXiv:2506.18405 (v2),
   https://arxiv.org/abs/2506.18405. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18405.CyclicReduction
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat

/-!
# Worst-Case Degradation of $\ell$-Diversity Upon Dataset Linkage

This module formalizes worst-case degradation of deterministic $\ell$-diversity upon linking $t$
generalized $N$-record datasets sharing a common user record over any user universe `U` admitting
`Fin N ↪ U`, in both `(u₀, q₀, s₀)`-anchored and target-`q₀` forms, together with the explicit
Hamming-weight reduction and hospital microdata benchmarks in `arXiv:2506.18405v2`.

## Main declarations

* `Papers.«arxiv-2506.18405».worstCaseLinkageValues`, `worstCaseExactLinkageValues`,
  `worstCasePostLinkageDiversity`, `worstCaseTargetLinkageValues`,
  `worstCaseTargetExactLinkageValues`, `worstCaseTargetPostLinkageDiversity`.
* `Papers.«arxiv-2506.18405».worstCasePostLinkageDiversity_eq_sInf_hammingNorm`,
  `worstCaseTargetPostLinkageDiversity_eq`.
* `Papers.«arxiv-2506.18405».lem_l_div_worst`, `prop_l_div_worst`, `prop_l_div_worst_target`,
  `prop_l_div_worst_finUser`, `cor_l_div_worst`, `table1Anonymized_hasExactLDiversity_two`,
  `table2_linkage_degradation`, `worstCasePostLinkageDiversity_fin7_benchmark`.

## Source correspondence

* `prelim.tex` (`sec:problem`), `worst-case.tex` (`sec:worst-case`, `eq:l-div-worst`,
  `prop:l-div-worst`, `eq:l-div-worst-reduce`, `lem:l-div-worst`, `eq:x`, `cor:l-div-worst`),
  and `main-anon.tex` (`tab:anon`, `tab:linkage`) in `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators

private lemma zmod2_ne_zero_iff_eq_one {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by revert x; decide

private lemma zmod2_eq_of_eq_one_iff {x y : ZMod 2} (h : x = 1 ↔ y = 1) : x = y := by
  revert x y h; decide

/-! ### Anchored and target-`q₀` worst-case linkage value sets -/

section LinkageDefs
variable (U : Type*) {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]

/-- Exact post-linkage diversity parameters attained at `q₀` sharing `(u₀, q₀, s₀)` under
threshold $\ell$-diversity. -/
def worstCaseLinkageValues (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (l : ℕ) : Set ℕ :=
  {lhat | ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
    HasCommonUserAt D u₀ q₀ s₀ ∧ (∀ j, ((D j).anonymize (Qbar j)).IsLDiverse l) ∧
    (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity lhat}

lemma worstCaseLinkageValues_def (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (l : ℕ) :
    worstCaseLinkageValues U N t u₀ q₀ s₀ l = {lhat | ∃ (D : Fin t → RawDataset U Q S N)
      (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)), HasCommonUserAt D u₀ q₀ s₀ ∧
      (∀ j, ((D j).anonymize (Qbar j)).IsLDiverse l) ∧
      (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
        lhat} := by rfl

@[simp] lemma mem_worstCaseLinkageValues_iff (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S)
    (l lhat : ℕ) : lhat ∈ worstCaseLinkageValues U N t u₀ q₀ s₀ l ↔
      ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
        HasCommonUserAt D u₀ q₀ s₀ ∧ (∀ j, ((D j).anonymize (Qbar j)).IsLDiverse l) ∧
        (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
          lhat := by rfl

/-- Exact post-linkage diversity parameters attained at `q₀` sharing `(u₀, q₀, s₀)` under exact
$\ell$-diversity `l`. -/
def worstCaseExactLinkageValues (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (l : ℕ) : Set ℕ :=
  {lhat | ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
    HasCommonUserAt D u₀ q₀ s₀ ∧ (∀ j, ((D j).anonymize (Qbar j)).HasExactLDiversity l) ∧
    (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity lhat}

lemma worstCaseExactLinkageValues_def (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (l : ℕ) :
    worstCaseExactLinkageValues U N t u₀ q₀ s₀ l = {lhat | ∃ (D : Fin t → RawDataset U Q S N)
      (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)), HasCommonUserAt D u₀ q₀ s₀ ∧
      (∀ j, ((D j).anonymize (Qbar j)).HasExactLDiversity l) ∧
      (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
        lhat} := by rfl

@[simp] lemma mem_worstCaseExactLinkageValues_iff (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S)
    (l lhat : ℕ) : lhat ∈ worstCaseExactLinkageValues U N t u₀ q₀ s₀ l ↔
      ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
        HasCommonUserAt D u₀ q₀ s₀ ∧ (∀ j, ((D j).anonymize (Qbar j)).HasExactLDiversity l) ∧
        (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
          lhat := by rfl

/-- Worst-case post-linkage $\ell$-diversity $\ell_{[t]}$ anchored at `(u₀, q₀, s₀)`. -/
noncomputable def worstCasePostLinkageDiversity (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S)
    (l : ℕ) : ℕ := sInf (worstCaseLinkageValues U N t u₀ q₀ s₀ l)

lemma worstCasePostLinkageDiversity_def (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (l : ℕ) :
    worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l =
      sInf (worstCaseLinkageValues U N t u₀ q₀ s₀ l) := by rfl

/-- Exact $\ell$-diverse linkage values form a subset of threshold $\ell$-diverse linkage values. -/
theorem worstCaseExactLinkageValues_subset (N t : ℕ) [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S)
    (l : ℕ) : worstCaseExactLinkageValues U N t u₀ q₀ s₀ l ⊆
      worstCaseLinkageValues U N t u₀ q₀ s₀ l :=
  fun _ ⟨D, Qbar, hcom, hexact, hpost⟩ ↦ ⟨D, Qbar, hcom, fun j ↦ (hexact j).isLDiverse, hpost⟩

/-- Exact post-linkage diversity parameters attained at target `q₀` sharing some common user at
`q₀` under threshold $\ell$-diversity. -/
def worstCaseTargetLinkageValues (N t : ℕ) [NeZero t] (q₀ : Q) (l : ℕ) : Set ℕ :=
  {lhat | ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
    (∃ u s, HasCommonUserAt D u q₀ s) ∧ (∀ j, ((D j).anonymize (Qbar j)).IsLDiverse l) ∧
    (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity lhat}

lemma worstCaseTargetLinkageValues_def (N t : ℕ) [NeZero t] (q₀ : Q) (l : ℕ) :
    worstCaseTargetLinkageValues U (S := S) N t q₀ l = {lhat | ∃ (D : Fin t → RawDataset U Q S N)
      (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)), (∃ u s, HasCommonUserAt D u q₀ s) ∧
      (∀ j, ((D j).anonymize (Qbar j)).IsLDiverse l) ∧
      (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
        lhat} := by rfl

@[simp] lemma mem_worstCaseTargetLinkageValues_iff (N t : ℕ) [NeZero t] (q₀ : Q) (l lhat : ℕ) :
    lhat ∈ worstCaseTargetLinkageValues U (S := S) N t q₀ l ↔
      ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
        (∃ u s, HasCommonUserAt D u q₀ s) ∧ (∀ j, ((D j).anonymize (Qbar j)).IsLDiverse l) ∧
        (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
          lhat := by rfl

/-- Exact post-linkage diversity parameters attained at target `q₀` sharing some common user at
`q₀` under exact $\ell$-diversity `l`. -/
def worstCaseTargetExactLinkageValues (N t : ℕ) [NeZero t] (q₀ : Q) (l : ℕ) : Set ℕ :=
  {lhat | ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
    (∃ u s, HasCommonUserAt D u q₀ s) ∧ (∀ j, ((D j).anonymize (Qbar j)).HasExactLDiversity l) ∧
    (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity lhat}

lemma worstCaseTargetExactLinkageValues_def (N t : ℕ) [NeZero t] (q₀ : Q) (l : ℕ) :
    worstCaseTargetExactLinkageValues U (S := S) N t q₀ l =
      {lhat | ∃ (D : Fin t → RawDataset U Q S N)
        (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)), (∃ u s, HasCommonUserAt D u q₀ s) ∧
        (∀ j, ((D j).anonymize (Qbar j)).HasExactLDiversity l) ∧
        (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
          lhat} := by rfl

@[simp] lemma mem_worstCaseTargetExactLinkageValues_iff (N t : ℕ) [NeZero t] (q₀ : Q)
    (l lhat : ℕ) : lhat ∈ worstCaseTargetExactLinkageValues U (S := S) N t q₀ l ↔
      ∃ (D : Fin t → RawDataset U Q S N) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)),
        (∃ u s, HasCommonUserAt D u q₀ s) ∧
        (∀ j, ((D j).anonymize (Qbar j)).HasExactLDiversity l) ∧
        (targetPostLinkageDataset (fun j ↦ (D j).anonymize (Qbar j)) q₀).HasExactLDiversity
          lhat := by rfl

/-- Target-`q₀` worst-case post-linkage $\ell$-diversity. -/
noncomputable def worstCaseTargetPostLinkageDiversity (N t : ℕ) [NeZero t] (q₀ : Q) (l : ℕ) : ℕ :=
  sInf (worstCaseTargetLinkageValues U (S := S) N t q₀ l)

lemma worstCaseTargetPostLinkageDiversity_def (N t : ℕ) [NeZero t] (q₀ : Q) (l : ℕ) :
    worstCaseTargetPostLinkageDiversity U (S := S) N t q₀ l =
      sInf (worstCaseTargetLinkageValues U (S := S) N t q₀ l) := by rfl

/-- Exact target-`q₀` linkage values form a subset of threshold target-`q₀` linkage values. -/
theorem worstCaseTargetExactLinkageValues_subset (N t : ℕ) [NeZero t] (q₀ : Q) (l : ℕ) :
    worstCaseTargetExactLinkageValues U (S := S) N t q₀ l ⊆
      worstCaseTargetLinkageValues U (S := S) N t q₀ l :=
  fun _ ⟨D, Qbar, hcom, hexact, hpost⟩ ↦ ⟨D, Qbar, hcom, fun j ↦ (hexact j).isLDiverse, hpost⟩

end LinkageDefs

/-- Every achievable post-linkage diversity value is at least `1`. -/
theorem one_le_of_mem_worstCaseLinkageValues {U Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {N t : ℕ} [NeZero t] {u₀ : U} {q₀ : Q} {s₀ : S} {l lhat : ℕ}
    (hmem : lhat ∈ worstCaseLinkageValues U N t u₀ q₀ s₀ l) : 1 ≤ lhat := by
  obtain ⟨D, Qbar, hcom, -, hpost⟩ := hmem
  have hpos : ∃ s : S, 0 < postLinkageCount (fun j ↦ (D j).anonymize (Qbar j)) q₀ s :=
    ⟨s₀, hcom.postLinkageCount_pos Qbar⟩
  rw [(targetPostLinkageDataset_hasExactLDiversity_iff _ q₀ hpos lhat).mp hpost,
    postLinkageAttrCount_def]
  exact one_le_distinctSensCount_of_sum_pos ((sum_pos_iff_exists_pos _).mpr hpos)

/-! ### Dataset realization over `Nonempty (Fin N ↪ U)` and Hamming-weight reduction -/

private noncomputable def anchoredUsers {U : Type*} {N : ℕ} (hN : 0 < N) (embU : Fin N ↪ U)
    (u₀ : U) : Fin N → U := fun k ↦ @Equiv.swap U (Classical.decEq U) u₀ (embU ⟨0, hN⟩) (embU k)

private lemma anchoredUsers_zero {U : Type*} {N : ℕ} (hN : 0 < N) (embU : Fin N ↪ U) (u₀ : U) :
    anchoredUsers hN embU u₀ ⟨0, hN⟩ = u₀ :=
  @Equiv.swap_apply_right U (Classical.decEq U) u₀ (embU ⟨0, hN⟩)

private lemma anchoredUsers_injective {U : Type*} {N : ℕ} (hN : 0 < N) (embU : Fin N ↪ U)
    (u₀ : U) : Function.Injective (anchoredUsers hN embU u₀) :=
  (@Equiv.injective _ _ (@Equiv.swap U (Classical.decEq U) u₀ (embU ⟨0, hN⟩))).comp embU.injective

private noncomputable def realizeAttrSetDataset {U Q S : Type*} {N l : ℕ} (hN : 0 < N)
    (embU : Fin N ↪ U) (u₀ : U) (q₀ : Q) (s₀ : S) (A : Finset S) (hs₀ : s₀ ∈ A)
    (hcard : A.card = l) : RawDataset U Q S N := by
  classical
  have hB : Fintype.card (A.erase s₀) = l - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hs₀, hcard]
  let g : Fin (l - 1) ≃ A.erase s₀ := (Fintype.equivFinOfCardEq hB).symm
  exact ⟨anchoredUsers hN embU u₀, anchoredUsers_injective hN embU u₀, fun _ ↦ q₀,
    fun k ↦ if k.1 = 0 then s₀ else if hk : k.1 - 1 < l - 1 then (g ⟨k.1 - 1, hk⟩).1 else s₀⟩

private lemma realizeAttrSetDataset_rawCount_pos_iff {U Q S : Type*} {N l : ℕ} (hN : 0 < N)
    (embU : Fin N ↪ U) (hl₁ : 1 ≤ l) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S)
    (A : Finset S) (hs₀ : s₀ ∈ A) (hcard : A.card = l) (q : Q) (s : S) :
    0 < rawCount (realizeAttrSetDataset hN embU u₀ q₀ s₀ A hs₀ hcard) q s ↔ q = q₀ ∧ s ∈ A := by
  classical
  rw [rawCount_pos_iff]
  have hB : Fintype.card (A.erase s₀) = l - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hs₀, hcard]
  set g : Fin (l - 1) ≃ A.erase s₀ := (Fintype.equivFinOfCardEq hB).symm
  refine ⟨fun ⟨k, hq, hs⟩ ↦ ⟨hq.symm, ?_⟩, fun ⟨rfl, hsA⟩ ↦ ?_⟩
  · subst hs; simp only [realizeAttrSetDataset]; split_ifs with hk0 hklt
    · exact hs₀
    · exact Finset.erase_subset s₀ A (g ⟨k.1 - 1, hklt⟩).2
    · exact hs₀
  · by_cases hss₀ : s = s₀
    · exact ⟨⟨0, hN⟩, rfl, by simp [realizeAttrSetDataset, hss₀]⟩
    · let idx : Fin (l - 1) := g.symm ⟨s, Finset.mem_erase.mpr ⟨hss₀, hsA⟩⟩
      refine ⟨⟨idx.1 + 1, by omega⟩, rfl, ?_⟩
      simp only [realizeAttrSetDataset, show idx.1 + 1 ≠ 0 by omega, ↓reduceIte,
        show idx.1 + 1 - 1 = idx.1 by omega, idx.2, dite_true]
      exact congrArg Subtype.val (g.apply_symm_apply _)

private lemma finpartition_part_eq_singleton {Q : Type*} [Fintype Q] [DecidableEq Q]
    {Qbar : Finpartition (Finset.univ : Finset Q)} {q : Q} (hmem : ({q} : Finset Q) ∈ Qbar.parts) :
    Qbar.part q = {q} :=
  Qbar.eq_of_mem_parts (Qbar.part_mem.mpr (Finset.mem_univ q)) hmem
    (Qbar.mem_part_self.mpr (Finset.mem_univ q)) (Finset.mem_singleton_self q)

private lemma anonymize_bot_part_count {U Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (D : RawDataset U Q S N) (q : Q) (s : S) :
    (D.anonymize ⊥).count ((⊥ : Finpartition (Finset.univ : Finset Q)).part q) s =
      rawCount D q s := by
  have hmem : ({q} : Finset Q) ∈ (⊥ : Finpartition (Finset.univ : Finset Q)).parts :=
    Finpartition.mem_bot_iff.mpr ⟨q, Finset.mem_univ q, rfl⟩
  rw [finpartition_part_eq_singleton hmem, RawDataset.anonymize_count_of_mem D hmem,
    Finset.sum_singleton]

private lemma mem_worstCaseExactLinkageValues_of_hammingNorm_eq {U Q S : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype S] {N t l : ℕ} [NeZero t]
    (hU : Nonempty (Fin N ↪ U)) (hl₁ : 1 ≤ l) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S)
    (ι : Fin t → S → ZMod 2) (hι₀ : ∀ j : Fin t, ι j s₀ = 1)
    (hι : ∀ j : Fin t, hammingNorm (ι j) = l) :
    hammingNorm (fun s ↦ ∏ j : Fin t, ι j s) ∈
      worstCaseExactLinkageValues U N t u₀ q₀ s₀ l := by
  classical
  obtain ⟨embU⟩ := hU; have hN : 0 < N := by omega
  let A : Fin t → Finset S := fun j ↦ Finset.univ.filter fun s ↦ ι j s ≠ 0
  have hs₀A : ∀ j : Fin t, s₀ ∈ A j := fun j ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, zmod2_ne_zero_iff_eq_one.mpr (hι₀ j)⟩
  have hAcard : ∀ j : Fin t, (A j).card = l := hι
  set D : Fin t → RawDataset U Q S N :=
    fun j ↦ realizeAttrSetDataset hN embU u₀ q₀ s₀ (A j) (hs₀A j) (hAcard j)
  let Qbar : Fin t → Finpartition (Finset.univ : Finset Q) := fun _ ↦ ⊥
  have hcom : HasCommonUserAt D u₀ q₀ s₀ := (hasCommonUserAt_def D u₀ q₀ s₀).mpr fun j ↦
    ⟨⟨0, hN⟩, anchoredUsers_zero hN embU u₀, rfl, by simp [D, realizeAttrSetDataset]⟩
  have hrawA : ∀ j s, 0 < rawCount (D j) q₀ s ↔ s ∈ A j := fun j s ↦ by
    dsimp only [D]; rw [realizeAttrSetDataset_rawCount_pos_iff hN embU hl₁ hlN]; simp
  have hexact : ∀ j : Fin t, ((D j).anonymize ⊥).HasExactLDiversity l := fun j ↦ by
    have hcnt : distinctSensCount (rawCount (D j) q₀) = l := by
      rw [distinctSensCount_def, show distinctSensAttrs (rawCount (D j) q₀) = A j by
        ext s; simp [mem_distinctSensAttrs_iff, hrawA], hAcard j]
    have hraw : (D j).IsLDiverse l := (RawDataset.isLDiverse_def (D j) l).mpr
      ⟨hl₁, hAcard j ▸ (A j).card_le_univ, fun q hsum ↦ by
        obtain ⟨s, hs⟩ := (sum_pos_iff_exists_pos _).mp hsum; dsimp only [D] at hs
        rcases (realizeAttrSetDataset_rawCount_pos_iff hN embU hl₁ hlN u₀ q₀ s₀ _ _ _ q s).mp hs
          with ⟨rfl, -⟩; exact hcnt.ge⟩
    refine (AnonymizedDataset.hasExactLDiversity_def _ l).mpr
      ⟨(RawDataset.isLDiverse_iff_anonymize_bot (D j) l).mp hraw, fun l' hl' ↦ ?_⟩
    have hl'r := (RawDataset.isLDiverse_def (D j) l').mp
      ((RawDataset.isLDiverse_iff_anonymize_bot (D j) l').mpr hl')
    exact (hl'r.2.2 q₀ ((sum_pos_iff_exists_pos _).mpr ⟨s₀, (hrawA j s₀).mpr (hs₀A j)⟩)).trans
      hcnt.le
  refine ⟨D, Qbar, hcom, hexact, ?_⟩
  rw [targetPostLinkageDataset_hasExactLDiversity_iff _ q₀ ⟨s₀, hcom.postLinkageCount_pos Qbar⟩,
    postLinkageAttrCount_eq_hammingNorm_prod]
  congr 1; ext s; apply Finset.prod_congr rfl; intro j _; refine (zmod2_eq_of_eq_one_iff ?_).symm
  rw [charVec_eq_one_iff, RawDataset.anonymize_classes, anonymize_bot_part_count, hrawA]
  simp [A, zmod2_ne_zero_iff_eq_one]

private lemma mem_worstCaseExactLinkageValues_of_binaryMatrix {U Q S : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype S] {N t l : ℕ} [NeZero t] (hU : Nonempty (Fin N ↪ U))
    (hl₁ : 1 ≤ l) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S)
    (M : Fin t → Fin (Fintype.card S - 1) → ZMod 2) (hM : ∀ j : Fin t, hammingNorm (M j) = l - 1) :
    1 + (Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).card ∈
      worstCaseExactLinkageValues U N t u₀ q₀ s₀ l := by
  obtain ⟨ι, hι₀, hι, hprod⟩ := exists_hammingNorm_eq_of_binaryMatrix hl₁ s₀ M hM
  exact hprod ▸ mem_worstCaseExactLinkageValues_of_hammingNorm_eq hU hl₁ hlN u₀ q₀ s₀ ι hι₀ hι

private lemma exists_binaryMatrix_le_of_mem_worstCaseLinkageValues {U Q S : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype S] {N t l lhat : ℕ} [NeZero t] (hl₁ : 1 ≤ l)
    {u₀ : U} {q₀ : Q} {s₀ : S} (hmem : lhat ∈ worstCaseLinkageValues U N t u₀ q₀ s₀ l) :
    ∃ M : Fin t → Fin (Fintype.card S - 1) → ZMod 2,
      (∀ j : Fin t, hammingNorm (M j) = l - 1) ∧
      1 + (Finset.univ.filter fun b ↦ ∀ j : Fin t, M j b = 1).card ≤ lhat := by
  obtain ⟨D, Qbar, hcom, hdiv, hpost⟩ := hmem
  let Dbar : Fin t → AnonymizedDataset Q S := fun j ↦ (D j).anonymize (Qbar j)
  have hpos : 0 < postLinkageCount Dbar q₀ s₀ := hcom.postLinkageCount_pos Qbar
  have hpos_j := (postLinkageCount_pos_iff Dbar q₀ s₀).mp hpos
  rw [(targetPostLinkageDataset_hasExactLDiversity_iff Dbar q₀ ⟨s₀, hpos⟩ lhat).mp hpost,
    postLinkageAttrCount_eq_hammingNorm_prod]
  exact exists_binaryMatrix_le_of_hammingNorm_ge hl₁ s₀ (fun j ↦ charVec (Dbar j) q₀)
    (fun j ↦ (charVec_eq_one_iff _ q₀ s₀).mpr (hpos_j j))
    (fun j ↦ le_hammingNorm_charVec_of_isLDiverse (hdiv j) q₀
      ((sum_pos_iff_exists_pos _).mpr ⟨s₀, hpos_j j⟩))

private lemma worstCasePostLinkageDiversity_eq_minBinaryLinkageWeight {U Q S : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype S] (N t : ℕ) [NeZero t] (hU : Nonempty (Fin N ↪ U))
    {l : ℕ} (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S) :
    worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l =
      minBinaryLinkageWeight t (Fintype.card S - 1) l ∧
    minBinaryLinkageWeight t (Fintype.card S - 1) l ∈
      worstCaseExactLinkageValues U N t u₀ q₀ s₀ l := by
  have hleastM := isLeast_minBinaryLinkageWeight t hl₁ (L := Fintype.card S - 1) (by omega)
  obtain ⟨M₀, hM₀, hv_eq⟩ := hleastM.1
  have hmem₀ : minBinaryLinkageWeight t (Fintype.card S - 1) l ∈
      worstCaseExactLinkageValues U N t u₀ q₀ s₀ l :=
    hv_eq.symm ▸ mem_worstCaseExactLinkageValues_of_binaryMatrix hU hl₁ hlN u₀ q₀ s₀ M₀ hM₀
  have hsub := worstCaseExactLinkageValues_subset U N t u₀ q₀ s₀ l
  rw [worstCasePostLinkageDiversity_def]; refine ⟨le_antisymm (Nat.sInf_le (hsub hmem₀)) ?_, hmem₀⟩
  obtain ⟨M, hM, hle⟩ :=
    exists_binaryMatrix_le_of_mem_worstCaseLinkageValues hl₁ (Nat.sInf_mem ⟨_, hsub hmem₀⟩)
  exact (hleastM.2 ⟨M, hM, rfl⟩).trans hle

private lemma real_threshold_eq_natCast {t L : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L) :
    (L : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 = (((L / t) * (t - 1) + 1 : ℕ) : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcastL : (L : ℝ) = ((L / t : ℕ) : ℝ) * (t : ℝ) := by
    conv_lhs => rw [← Nat.div_mul_cancel hdvd]
    exact Nat.cast_mul _ _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, hcastL]
  field_simp [ht0]

private lemma real_threshold_lt_iff {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L) :
    (L : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 < (l : ℝ) ↔ (L / t) * (t - 1) + 1 < l := by
  rw [real_threshold_eq_natCast ht hdvd]; exact Nat.cast_lt

private lemma real_threshold_le_iff {t L l : ℕ} (ht : 2 ≤ t) (hdvd : t ∣ L) :
    (l : ℝ) ≤ (L : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 ↔ l ≤ (L / t) * (t - 1) + 1 := by
  rw [real_threshold_eq_natCast ht hdvd]; exact Nat.cast_le

private lemma real_threshold_two (L : ℕ) :
    (L : ℝ) * ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) + 1 = (L : ℝ) / 2 + 1 := by push_cast; ring

/-! ### Main worst-case linkage reduction and exact formulas -/

section WorstCaseTheorems

variable (U : Type*) {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]

/-- Under `1 ≤ l ≤ |S|`, `l ≤ N`, and `Nonempty (Fin N ↪ U)`, `worstCasePostLinkageDiversity`
is the minimum element of `worstCaseExactLinkageValues`. -/
theorem isLeast_worstCaseExactLinkageValues (N t : ℕ) [NeZero t] (hU : Nonempty (Fin N ↪ U))
    {l : ℕ} (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S) :
    IsLeast (worstCaseExactLinkageValues U N t u₀ q₀ s₀ l)
      (worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l) := by
  obtain ⟨heq, hmem⟩ :=
    worstCasePostLinkageDiversity_eq_minBinaryLinkageWeight N t hU hl₁ hlS hlN u₀ q₀ s₀
  exact ⟨heq.symm ▸ hmem, fun _ hx ↦ worstCasePostLinkageDiversity_def U N t u₀ q₀ s₀ l ▸
    Nat.sInf_le (worstCaseExactLinkageValues_subset U N t u₀ q₀ s₀ l hx)⟩

/-- Under `1 ≤ l ≤ |S|`, `l ≤ N`, and `Nonempty (Fin N ↪ U)`, `worstCasePostLinkageDiversity`
is the minimum element of `worstCaseLinkageValues` (so `sInf` is never a default value). -/
theorem isLeast_worstCaseLinkageValues (N t : ℕ) [NeZero t] (hU : Nonempty (Fin N ↪ U))
    {l : ℕ} (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S) :
    IsLeast (worstCaseLinkageValues U N t u₀ q₀ s₀ l)
      (worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l) := by
  have hexact := isLeast_worstCaseExactLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀
  exact ⟨worstCaseExactLinkageValues_subset U N t u₀ q₀ s₀ l hexact.1,
    fun _ hx ↦ worstCasePostLinkageDiversity_def U N t u₀ q₀ s₀ l ▸ Nat.sInf_le hx⟩

/-- `IsLeast` coincides for `worstCaseLinkageValues` and `worstCaseExactLinkageValues`. -/
theorem isLeast_worstCaseLinkageValues_iff_exact (N t : ℕ) [NeZero t] (hU : Nonempty (Fin N ↪ U))
    {l : ℕ} (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S)
    (v : ℕ) : IsLeast (worstCaseLinkageValues U N t u₀ q₀ s₀ l) v ↔
      IsLeast (worstCaseExactLinkageValues U N t u₀ q₀ s₀ l) v := by
  rw [(isLeast_worstCaseLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀).isLeast_iff_eq,
    (isLeast_worstCaseExactLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀).isLeast_iff_eq]

/-- Explicit Hamming-weight reduction: `worstCasePostLinkageDiversity` equals the minimum Hamming
weight of `fun s ↦ ∏ j, ι j s` over `s₀`-anchored binary vectors in `S → ZMod 2`, under both
threshold weight `l ≤ hammingNorm (ι j)` and exact weight `hammingNorm (ι j) = l`. -/
theorem worstCasePostLinkageDiversity_eq_sInf_hammingNorm (N t : ℕ) [NeZero t]
    (hU : Nonempty (Fin N ↪ U)) {l : ℕ} (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S)
    (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S) :
    worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l =
      sInf {w : ℕ | ∃ ι : Fin t → S → ZMod 2, (∀ j : Fin t, ι j s₀ = 1) ∧
        (∀ j : Fin t, l ≤ hammingNorm (ι j)) ∧ w = hammingNorm (fun s ↦ ∏ j : Fin t, ι j s)} ∧
    worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l =
      sInf {w : ℕ | ∃ ι : Fin t → S → ZMod 2, (∀ j : Fin t, ι j s₀ = 1) ∧
        (∀ j : Fin t, hammingNorm (ι j) = l) ∧ w = hammingNorm (fun s ↦ ∏ j : Fin t, ι j s)} := by
  rw [(worstCasePostLinkageDiversity_eq_minBinaryLinkageWeight N t hU hl₁ hlS hlN u₀ q₀ s₀).1]
  obtain ⟨hge, heq⟩ := sInf_hammingNorm_prod_eq_minBinaryLinkageWeight t hl₁ hlS s₀
  exact ⟨hge.symm, heq.symm⟩

/-- Target-`q₀` worst-case post-linkage diversity equals the `(u₀, q₀, s₀)`-anchored worst-case
post-linkage diversity for every `u₀ : U` and `s₀ : S`. -/
theorem worstCaseTargetPostLinkageDiversity_eq (N t : ℕ) [NeZero t] (hU : Nonempty (Fin N ↪ U))
    {l : ℕ} (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (u₀ : U) (q₀ : Q) (s₀ : S) :
    worstCaseTargetPostLinkageDiversity U (S := S) N t q₀ l =
      worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l := by
  have hleast := isLeast_worstCaseExactLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀
  obtain ⟨D₀, Qbar₀, hcom₀, hexact₀, hpost₀⟩ := hleast.1
  have hv_mem : worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l ∈
      worstCaseTargetLinkageValues U (S := S) N t q₀ l :=
    ⟨D₀, Qbar₀, ⟨u₀, s₀, hcom₀⟩, fun j ↦ (hexact₀ j).isLDiverse, hpost₀⟩
  rw [worstCaseTargetPostLinkageDiversity_def]
  refine le_antisymm (Nat.sInf_le hv_mem) ?_
  obtain ⟨D, Qbar, ⟨u, s, hcom⟩, hdiv, hpost⟩ := Nat.sInf_mem ⟨_, hv_mem⟩
  obtain ⟨M, hM, hle⟩ := exists_binaryMatrix_le_of_mem_worstCaseLinkageValues hl₁
    (u₀ := u) (q₀ := q₀) (s₀ := s) ⟨D, Qbar, hcom, hdiv, hpost⟩
  exact (hleast.2 (mem_worstCaseExactLinkageValues_of_binaryMatrix hU hl₁ hlN u₀ q₀ s₀
    M hM)).trans hle

/-- Under `1 ≤ l ≤ |S|`, `l ≤ N`, and `Nonempty (Fin N ↪ U)`,
`worstCaseTargetPostLinkageDiversity` is the minimum element of both
`worstCaseTargetLinkageValues` and `worstCaseTargetExactLinkageValues`. -/
theorem isLeast_worstCaseTargetLinkageValues (N t : ℕ) [NeZero t] (hU : Nonempty (Fin N ↪ U))
    {l : ℕ} (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (q₀ : Q) :
    IsLeast (worstCaseTargetLinkageValues U (S := S) N t q₀ l)
      (worstCaseTargetPostLinkageDiversity U (S := S) N t q₀ l) ∧
    IsLeast (worstCaseTargetExactLinkageValues U (S := S) N t q₀ l)
      (worstCaseTargetPostLinkageDiversity U (S := S) N t q₀ l) := by
  obtain ⟨embU⟩ := hU
  obtain ⟨s₀⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have heq := worstCaseTargetPostLinkageDiversity_eq U N t ⟨embU⟩ hl₁ hlS hlN (embU ⟨0, by omega⟩)
    q₀ s₀
  obtain ⟨D₀, Qbar₀, hcom₀, hexact₀, hpost₀⟩ :=
    (isLeast_worstCaseExactLinkageValues U N t ⟨embU⟩ hl₁ hlS hlN (embU ⟨0, by omega⟩) q₀ s₀).1
  have hmem_ex : worstCaseTargetPostLinkageDiversity U (S := S) N t q₀ l ∈
      worstCaseTargetExactLinkageValues U (S := S) N t q₀ l :=
    heq.symm ▸ ⟨D₀, Qbar₀, ⟨embU ⟨0, by omega⟩, s₀, hcom₀⟩, hexact₀, hpost₀⟩
  have hsub := worstCaseTargetExactLinkageValues_subset U (S := S) N t q₀ l
  exact ⟨⟨hsub hmem_ex, fun _ hx ↦ worstCaseTargetPostLinkageDiversity_def U (S := S) N t q₀ l ▸
      Nat.sInf_le hx⟩,
    ⟨hmem_ex, fun _ hx ↦ worstCaseTargetPostLinkageDiversity_def U (S := S) N t q₀ l ▸
      Nat.sInf_le (hsub hx)⟩⟩

/-- Strict post-linkage diversity above the threshold: when $t \ge 2$ divides
$L = |\mathcal{S}| - 1$, $1 \le \ell \le |\mathcal{S}|$, $\ell \le N$, `Nonempty (Fin N ↪ U)`,
and $\ell > L \cdot \frac{t - 1}{t} + 1$, we have $\ell_{[t]} > 1$. -/
theorem lem_l_div_worst {N t l : ℕ} [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (ht : 2 ≤ t)
    (hdvd : t ∣ (Fintype.card S - 1)) (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N)
    (hU : Nonempty (Fin N ↪ U))
    (hgt : ((Fintype.card S - 1 : ℕ) : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 < (l : ℝ)) :
    1 < worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l := by
  rw [(worstCasePostLinkageDiversity_eq_minBinaryLinkageWeight N t hU hl₁ hlS hlN u₀ q₀ s₀).1]
  exact one_lt_minBinaryLinkageWeight_of_gt ht hdvd hl₁ (by omega)
    ((real_threshold_lt_iff ht hdvd).mp hgt)

/-- Below or at the threshold $\ell \le L \cdot \frac{t - 1}{t} + 1$, the worst-case post-linkage
diversity equals `1`, attained on both linkage value sets. -/
theorem prop_l_div_worst_of_le {N t l : ℕ} [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (ht : 2 ≤ t)
    (hdvd : t ∣ (Fintype.card S - 1)) (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N)
    (hU : Nonempty (Fin N ↪ U))
    (hle : (l : ℝ) ≤ ((Fintype.card S - 1 : ℕ) : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1) :
    worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l = 1 ∧
      IsLeast (worstCaseLinkageValues U N t u₀ q₀ s₀ l) 1 ∧
      IsLeast (worstCaseExactLinkageValues U N t u₀ q₀ s₀ l) 1 := by
  have heq : worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l = 1 :=
    (worstCasePostLinkageDiversity_eq_minBinaryLinkageWeight N t hU hl₁ hlS hlN u₀ q₀ s₀).1.trans
      (minBinaryLinkageWeight_eq_one_of_le ht hdvd hl₁ (by omega)
        ((real_threshold_le_iff ht hdvd).mp hle))
  exact ⟨heq, heq ▸ isLeast_worstCaseLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀,
    heq ▸ isLeast_worstCaseExactLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀⟩

/-- Above the threshold $\ell > L \cdot \frac{t - 1}{t} + 1$, the worst-case post-linkage
diversity equals `L + 1 - (L + 1 - l) * t` (and `(L : ℤ) + 1 - ((L : ℤ) - l + 1) * t` in `ℤ`). -/
theorem prop_l_div_worst_of_gt {N t l : ℕ} [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (ht : 2 ≤ t)
    (hdvd : t ∣ (Fintype.card S - 1)) (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N)
    (hU : Nonempty (Fin N ↪ U))
    (hgt : ((Fintype.card S - 1 : ℕ) : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 < (l : ℝ)) :
    let L := Fintype.card S - 1
    worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l = L + 1 - (L + 1 - l) * t ∧
      (worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l : ℤ) =
        (L : ℤ) + 1 - ((L : ℤ) - (l : ℤ) + 1) * (t : ℤ) ∧
      IsLeast (worstCaseLinkageValues U N t u₀ q₀ s₀ l) (L + 1 - (L + 1 - l) * t) ∧
      IsLeast (worstCaseExactLinkageValues U N t u₀ q₀ s₀ l) (L + 1 - (L + 1 - l) * t) := by
  dsimp only
  have hgt_nat := (real_threshold_lt_iff ht hdvd).mp hgt
  have hlL : l ≤ (Fintype.card S - 1) + 1 := by omega
  have hd_mul := Nat.div_mul_cancel hdvd
  have hprod_le : (Fintype.card S - 1 + 1 - l) * t ≤ Fintype.card S - 1 := by
    have : (Fintype.card S - 1) / t * (t - 1) + (Fintype.card S - 1) / t = Fintype.card S - 1 :=
      by rw [← Nat.mul_succ, show (t - 1).succ = t by omega, hd_mul]
    exact (Nat.mul_le_mul_right t (by omega)).trans_eq hd_mul
  have heq : worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l =
      Fintype.card S - 1 + 1 - (Fintype.card S - 1 + 1 - l) * t :=
    (worstCasePostLinkageDiversity_eq_minBinaryLinkageWeight N t hU hl₁ hlS hlN u₀ q₀ s₀).1.trans
      ((minBinaryLinkageWeight_eq_of_gt ht hdvd hl₁ hlL hgt_nat).trans (by omega))
  have hz : (worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l : ℤ) =
      ((Fintype.card S - 1 : ℕ) : ℤ) + 1 - (((Fintype.card S - 1 : ℕ) : ℤ) - (l : ℤ) + 1) *
        (t : ℤ) := by
    rw [heq, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_sub hlL, Nat.cast_add, Nat.cast_one]; ring
  exact ⟨heq, hz, heq ▸ isLeast_worstCaseLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀,
    heq ▸ isLeast_worstCaseExactLinkageValues U N t hU hl₁ hlS hlN u₀ q₀ s₀⟩

/-- Exact piecewise formula for worst-case post-linkage $\ell$-diversity $\ell_{[t]}$ across all
$1 \le \ell \le |\mathcal{S}|$ when $t \ge 2$ divides $L = |\mathcal{S}| - 1$, $\ell \le N$, and
`Nonempty (Fin N ↪ U)`. -/
theorem prop_l_div_worst {N t l : ℕ} [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S) (ht : 2 ≤ t)
    (hdvd : t ∣ (Fintype.card S - 1)) (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N)
    (hU : Nonempty (Fin N ↪ U)) :
    let L := Fintype.card S - 1
    worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l =
      if (l : ℝ) ≤ (L : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 then 1
      else L + 1 - (L + 1 - l) * t := by
  dsimp only; split_ifs with hle
  · exact (prop_l_div_worst_of_le U u₀ q₀ s₀ ht hdvd hl₁ hlS hlN hU hle).1
  · exact (prop_l_div_worst_of_gt U u₀ q₀ s₀ ht hdvd hl₁ hlS hlN hU (lt_of_not_ge hle)).1

/-- Target-`q₀` worst-case post-linkage $\ell$-diversity formula (without fixing `u₀` or `s₀`)
over any user universe `U` with `Nonempty (Fin N ↪ U)`. -/
theorem prop_l_div_worst_target {N t l : ℕ} [NeZero t] (q₀ : Q) (ht : 2 ≤ t)
    (hdvd : t ∣ (Fintype.card S - 1)) (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N)
    (hU : Nonempty (Fin N ↪ U)) :
    let L := Fintype.card S - 1
    worstCaseTargetPostLinkageDiversity U (S := S) N t q₀ l =
      if (l : ℝ) ≤ (L : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 then 1
      else L + 1 - (L + 1 - l) * t := by
  obtain ⟨embU⟩ := hU
  obtain ⟨s₀⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  rw [worstCaseTargetPostLinkageDiversity_eq U N t ⟨embU⟩ hl₁ hlS hlN (embU ⟨0, by omega⟩) q₀ s₀]
  exact prop_l_div_worst U (embU ⟨0, by omega⟩) q₀ s₀ ht hdvd hl₁ hlS hlN ⟨embU⟩

/-- Exact threshold equivalence: $\ell_{[t]} > 1$ holds iff $\ell > L \cdot \frac{t - 1}{t} + 1$. -/
theorem one_lt_worstCasePostLinkageDiversity_iff {N t l : ℕ} [NeZero t] (u₀ : U) (q₀ : Q) (s₀ : S)
    (ht : 2 ≤ t) (hdvd : t ∣ (Fintype.card S - 1)) (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S)
    (hlN : l ≤ N) (hU : Nonempty (Fin N ↪ U)) :
    1 < worstCasePostLinkageDiversity U N t u₀ q₀ s₀ l ↔
      ((Fintype.card S - 1 : ℕ) : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 < (l : ℝ) := by
  refine ⟨fun hgt1 ↦ ?_, lem_l_div_worst U u₀ q₀ s₀ ht hdvd hl₁ hlS hlN hU⟩
  by_contra hnot
  have := (prop_l_div_worst_of_le U u₀ q₀ s₀ ht hdvd hl₁ hlS hlN hU (le_of_not_gt hnot)).1; omega

/-- Two-dataset worst-case post-linkage $\ell$-diversity $\ell_{[2]}$ when $2$ divides
$L = |\mathcal{S}| - 1$, in terms of the real threshold $(L : \mathbb{R}) / 2 + 1$. -/
theorem cor_l_div_worst {N l : ℕ} (u₀ : U) (q₀ : Q) (s₀ : S) (hdvd : 2 ∣ (Fintype.card S - 1))
    (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (hU : Nonempty (Fin N ↪ U)) :
    let L := Fintype.card S - 1
    worstCasePostLinkageDiversity U N 2 u₀ q₀ s₀ l =
      if (l : ℝ) ≤ (L : ℝ) / 2 + 1 then 1 else 2 * l - L - 1 := by
  dsimp only
  have hdiv2 := real_threshold_two (Fintype.card S - 1)
  have hprop := prop_l_div_worst U u₀ q₀ s₀ (t := 2) (by decide) hdvd hl₁ hlS hlN hU
  dsimp only at hprop; rw [hdiv2] at hprop; rw [hprop]; split_ifs with hle
  · rfl
  · have hgt_nat := (real_threshold_lt_iff (t := 2) (by decide) hdvd).mp
      (hdiv2.symm ▸ lt_of_not_ge hle)
    have := Nat.div_mul_cancel hdvd; omega

/-- Integer-threshold formulation of two-dataset worst-case post-linkage $\ell$-diversity
$\ell_{[2]}$ when $2$ divides $L = |\mathcal{S}| - 1$. -/
theorem cor_l_div_worst_nat {N l : ℕ} (u₀ : U) (q₀ : Q) (s₀ : S) (hdvd : 2 ∣ (Fintype.card S - 1))
    (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) (hU : Nonempty (Fin N ↪ U)) :
    let L := Fintype.card S - 1
    (l ≤ L / 2 + 1 → worstCasePostLinkageDiversity U N 2 u₀ q₀ s₀ l = 1) ∧
    (L / 2 + 1 < l → worstCasePostLinkageDiversity U N 2 u₀ q₀ s₀ l = 2 * l - L - 1) := by
  dsimp only
  have hcor := cor_l_div_worst U u₀ q₀ s₀ hdvd hl₁ hlS hlN hU; dsimp only at hcor
  have hiff : (l : ℝ) ≤ ((Fintype.card S - 1 : ℕ) : ℝ) / 2 + 1 ↔
      l ≤ (Fintype.card S - 1) / 2 + 1 := by
    rw [← real_threshold_two, real_threshold_le_iff (t := 2) (by decide) hdvd]; simp
  rw [hcor]; refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩ <;> split_ifs with h
  · rfl
  · exact absurd (hiff.mpr hle) h
  · exact absurd (hiff.mp h) (by omega)
  · rfl

end WorstCaseTheorems

/-- Specialization of the target-`q₀` worst-case post-linkage $\ell$-diversity formula to the
canonical finite user index set `U := Fin N`, requiring no auxiliary user-universe binder. -/
theorem prop_l_div_worst_finUser {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    {N t l : ℕ} [NeZero t] (q₀ : Q) (ht : 2 ≤ t) (hdvd : t ∣ (Fintype.card S - 1))
    (hl₁ : 1 ≤ l) (hlS : l ≤ Fintype.card S) (hlN : l ≤ N) :
    let L := Fintype.card S - 1
    worstCaseTargetPostLinkageDiversity (Fin N) (S := S) N t q₀ l =
      if (l : ℝ) ≤ (L : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) + 1 then 1
      else L + 1 - (L + 1 - l) * t :=
  prop_l_div_worst_target (Fin N) q₀ ht hdvd hl₁ hlS hlN ⟨Function.Embedding.refl (Fin N)⟩

/-! ### Concrete medical microdata benchmarks and joint non-vacuity -/

private abbrev compClassCount {U Q S : Type*} [DecidableEq Q] [DecidableEq S] {N : ℕ}
    (D : RawDataset U Q S N) (qbar : Finset Q) (s : S) : ℕ :=
  (Finset.univ.filter fun k : Fin N ↦ D.quasiId k ∈ qbar ∧ D.sensitive k = s).card

private lemma anonymize_count_eq_compClassCount {U Q S : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq S] {N : ℕ} (D : RawDataset U Q S N)
    {Qbar : Finpartition (Finset.univ : Finset Q)} {qbar : Finset Q} (hq : qbar ∈ Qbar.parts) :
    (D.anonymize Qbar).count qbar = compClassCount D qbar := by
  ext s; rw [RawDataset.anonymize_def, anonymizeSamples_count_eq_sampleClassCount _ hq,
    sampleClassCount_def, compClassCount]; congr 1; ext k; simp

private lemma anonymize_isLDiverse_iff_comp {U Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] [DecidableEq S] {N : ℕ} (D : RawDataset U Q S N)
    (Qbar : Finpartition (Finset.univ : Finset Q)) (l : ℕ) :
    (D.anonymize Qbar).IsLDiverse l ↔ 1 ≤ l ∧ l ≤ Fintype.card S ∧
      ∀ qbar ∈ Qbar.parts, 0 < (∑ s : S, compClassCount D qbar s) →
        l ≤ (Finset.univ.filter fun s : S ↦ 0 < compClassCount D qbar s).card := by
  rw [AnonymizedDataset.isLDiverse_def, RawDataset.anonymize_classes]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun qbar hq ↦ ?_
  rw [anonymize_count_eq_compClassCount D hq, distinctSensCount_def, distinctSensAttrs_def]

private lemma hasExactLDiversity_of_succ_not {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {Dbar : AnonymizedDataset Q S} {l : ℕ} (hl : Dbar.IsLDiverse l)
    (hsucc : ¬ Dbar.IsLDiverse (l + 1)) : Dbar.HasExactLDiversity l :=
  (AnonymizedDataset.hasExactLDiversity_def Dbar l).mpr
    ⟨hl, fun _ hl' ↦ by by_contra hgt; exact hsucc (hl'.anti (by omega) (by omega))⟩

/-- Quasi-identifier space `(Gender, PostalCode)` as `Fin 2 × Fin 4`. -/
abbrev HospitalQuasiId : Type := Fin 2 × Fin 4

/-- Six-disease sensitive-attribute alphabet `Fin 6`. -/
abbrev HospitalDisease : Type := Fin 6

/-- Five-record raw hospital microdata dataset prior to generalization. -/
def table1RawDataset : RawDataset (Fin 5) HospitalQuasiId HospitalDisease 5 :=
  ⟨id, Function.injective_id, ![(0, 3), (0, 2), (1, 1), (1, 1), (1, 1)], ![0, 1, 2, 3, 2]⟩

/-- Merged male equivalence class `{(Male, 560012), (Male, 560011)}`. -/
def maleMergedClass : Finset HospitalQuasiId := {(0, 3), (0, 2)}

/-- Generalization partition merging `(Male, 560012)` and `(Male, 560011)`. -/
def table1Partition : Finpartition (Finset.univ : Finset HospitalQuasiId) :=
  (⊥ : Finpartition (Finset.univ \ maleMergedClass)).extend
    (by decide) disjoint_sdiff_self_left (sdiff_sup_cancel (Finset.subset_univ _))

private lemma forall_mem_table1Partition_parts {P : Finset HospitalQuasiId → Prop} :
    (∀ qbar ∈ table1Partition.parts, P qbar) ↔
      P maleMergedClass ∧ ∀ q ∈ Finset.univ \ maleMergedClass, P {q} := by
  simp only [table1Partition, Finpartition.extend_parts, Finset.mem_insert,
    Finpartition.mem_bot_iff]
  refine ⟨fun h ↦ ⟨h _ (Or.inl rfl), fun q hq ↦ h _ (Or.inr ⟨q, hq, rfl⟩)⟩, ?_⟩
  rintro ⟨hm, hs⟩ _ (rfl | ⟨q, hq, rfl⟩)
  · exact hm
  · exact hs q hq

private lemma forall_mem_bot_parts {Q : Type*} [Fintype Q] [DecidableEq Q] {P : Finset Q → Prop} :
    (∀ qbar ∈ (⊥ : Finpartition (Finset.univ : Finset Q)).parts, P qbar) ↔ ∀ q : Q, P {q} := by
  simp only [Finpartition.mem_bot_iff, Finset.mem_univ, true_and]
  exact ⟨fun h q ↦ h {q} ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩

/-- Generalized hospital dataset formed from `table1RawDataset` under `table1Partition`. -/
noncomputable def table1Anonymized : AnonymizedDataset HospitalQuasiId HospitalDisease :=
  table1RawDataset.anonymize table1Partition

/-- Prior to generalization, `table1RawDataset` fails $2$-diversity. -/
theorem not_table1RawDataset_isLDiverse_two : ¬ table1RawDataset.IsLDiverse 2 := by
  rw [RawDataset.isLDiverse_iff_anonymize_bot, anonymize_isLDiverse_iff_comp, forall_mem_bot_parts]
  decide

/-- After generalization via `table1Partition`, `table1Anonymized` satisfies exact $2$-diversity
and $2$-anonymity. -/
theorem table1Anonymized_hasExactLDiversity_two :
    table1Anonymized.HasExactLDiversity 2 ∧ ∀ qbar ∈ table1Anonymized.classes.parts,
      0 < (∑ s : HospitalDisease, table1Anonymized.count qbar s) →
        2 ≤ ∑ s : HospitalDisease, table1Anonymized.count qbar s := by
  refine ⟨hasExactLDiversity_of_succ_not ?_ ?_, ?_⟩
  · rw [table1Anonymized, anonymize_isLDiverse_iff_comp, forall_mem_table1Partition_parts]; decide
  · rw [table1Anonymized, anonymize_isLDiverse_iff_comp, forall_mem_table1Partition_parts]; decide
  · have hgoal : ∀ qbar ∈ table1Partition.parts,
        0 < (∑ s : HospitalDisease, compClassCount table1RawDataset qbar s) →
          2 ≤ ∑ s : HospitalDisease, compClassCount table1RawDataset qbar s := by
      rw [forall_mem_table1Partition_parts]; decide
    intro qbar hq; rw [table1Anonymized, RawDataset.anonymize_classes] at hq
    rw [table1Anonymized, anonymize_count_eq_compClassCount table1RawDataset hq]
    exact hgoal qbar hq

/-- First hospital raw dataset in the linkage example, sharing patient `0` at `((1, 1), 3)`. -/
def table2RawDataset1 : RawDataset ℕ HospitalQuasiId HospitalDisease 4 :=
  ⟨fun k ↦ k.1, fun _ _ h ↦ Fin.ext h, ![(1, 1), (1, 1), (0, 3), (0, 2)], ![3, 2, 0, 1]⟩

/-- Second hospital raw dataset in the linkage example, sharing patient `0` at `((1, 1), 3)`. -/
def table2RawDataset2 : RawDataset ℕ HospitalQuasiId HospitalDisease 4 :=
  ⟨![0, 4, 5, 6], fun k₁ k₂ h ↦ by revert h k₂ k₁; decide,
    ![(1, 1), (1, 1), (1, 0), (1, 0)], ![3, 5, 4, 1]⟩

/-- Pair of raw hospital datasets in the two-hospital linkage example. -/
def table2RawDatasets : Fin 2 → RawDataset ℕ HospitalQuasiId HospitalDisease 4 :=
  ![table2RawDataset1, table2RawDataset2]

/-- Pair of generalization partitions applied independently by the two hospitals. -/
def table2Partitions : Fin 2 → Finpartition (Finset.univ : Finset HospitalQuasiId) :=
  ![table1Partition, ⊥]

/-- Pair of generalized hospital datasets $\overline{\mathcal{D}}_1, \overline{\mathcal{D}}_2$. -/
noncomputable def table2Anonymized : Fin 2 → AnonymizedDataset HospitalQuasiId HospitalDisease :=
  fun j ↦ (table2RawDatasets j).anonymize (table2Partitions j)

private lemma anonymize_singleton_part_count {U Q S : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq S] {N : ℕ} (D : RawDataset U Q S N)
    {Qbar : Finpartition (Finset.univ : Finset Q)} {q : Q} (hmem : ({q} : Finset Q) ∈ Qbar.parts) :
    (D.anonymize Qbar).count ((D.anonymize Qbar).classes.part q) = compClassCount D {q} := by
  rw [RawDataset.anonymize_classes, finpartition_part_eq_singleton hmem,
    anonymize_count_eq_compClassCount D hmem]

/-- Verification of the two-hospital linkage attack: both generalized datasets satisfy exact
$2$-diversity, yet linking at `(1, 1)` isolates `{(3, 1)}` and degrades to exact $1$-diversity. -/
theorem table2_linkage_degradation :
    HasCommonUserAt table2RawDatasets 0 (1, 1) 3 ∧ (table2Anonymized 0).HasExactLDiversity 2 ∧
    (table2Anonymized 1).HasExactLDiversity 2 ∧ linkageSet table2Anonymized (1, 1) = {(3, 1)} ∧
    (targetPostLinkageDataset table2Anonymized (1, 1)).HasExactLDiversity 1 := by
  have hcom : HasCommonUserAt table2RawDatasets 0 (1, 1) 3 := by
    rw [hasCommonUserAt_def]; intro j; revert j; decide
  have hmem0 : ({((1 : Fin 2), (1 : Fin 4))} : Finset HospitalQuasiId) ∈ table1Partition.parts := by
    simp only [table1Partition, Finpartition.extend_parts, Finset.mem_insert,
      Finpartition.mem_bot_iff]; exact Or.inr ⟨(1, 1), by decide, rfl⟩
  have hcnt0 := anonymize_singleton_part_count table2RawDataset1 hmem0
  have hcnt1 := anonymize_singleton_part_count table2RawDataset2
    (Finpartition.mem_bot_iff.mpr ⟨(1, 1), Finset.mem_univ _, rfl⟩)
  have hpost_cnt : postLinkageCount table2Anonymized (1, 1) =
      fun s ↦ min (compClassCount table2RawDataset1 {(1, 1)} s)
        (compClassCount table2RawDataset2 {(1, 1)} s) := by
    ext s; refine le_antisymm (le_min (hcnt0 ▸ postLinkageCount_le table2Anonymized (1, 1) s 0)
      (hcnt1 ▸ postLinkageCount_le table2Anonymized (1, 1) s 1)) ?_
    rw [le_postLinkageCount_iff]; intro j; fin_cases j
    · simp only [Fin.zero_eta]; exact hcnt0.symm ▸ min_le_left _ _
    · simp only [Fin.mk_one]; exact hcnt1.symm ▸ min_le_right _ _
  refine ⟨hcom, hasExactLDiversity_of_succ_not ?_ ?_, hasExactLDiversity_of_succ_not ?_ ?_, ?_, ?_⟩
  · change (table2RawDataset1.anonymize table1Partition).IsLDiverse 2
    rw [anonymize_isLDiverse_iff_comp, forall_mem_table1Partition_parts]; decide
  · change ¬ (table2RawDataset1.anonymize table1Partition).IsLDiverse 3
    rw [anonymize_isLDiverse_iff_comp, forall_mem_table1Partition_parts]; decide
  · change (table2RawDataset2.anonymize ⊥).IsLDiverse 2
    rw [anonymize_isLDiverse_iff_comp, forall_mem_bot_parts]; decide
  · change ¬ (table2RawDataset2.anonymize ⊥).IsLDiverse 3
    rw [anonymize_isLDiverse_iff_comp, forall_mem_bot_parts]; decide
  · have hf : ∀ a : HospitalDisease, min (compClassCount table2RawDataset1 {(1, 1)} a)
        (compClassCount table2RawDataset2 {(1, 1)} a) = if a = 3 then 1 else 0 := by decide
    ext ⟨s, c⟩; simp only [linkageSet_def, Finset.mem_map, mem_distinctSensAttrs_iff,
      Function.Embedding.coeFn_mk, hpost_cnt, hf, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases s <;> simp [eq_comm]
  · rw [targetPostLinkageDataset_hasExactLDiversity_iff table2Anonymized _
        ⟨3, hcom.postLinkageCount_pos table2Partitions⟩,
      postLinkageAttrCount_def, distinctSensCount_def, distinctSensAttrs_def, hpost_cnt]
    symm; decide

/-- Joint non-vacuity and concrete evaluation on `Q = Fin 3, S = Fin 7, N = 6, t = 3, l = 6`
(`L = 6`, threshold `5 < 6`), yielding `4` on both `U = ℕ` and finite `U = Fin 6`. -/
theorem worstCasePostLinkageDiversity_fin7_benchmark :
    ((Fintype.card (Fin 7) - 1 : ℕ) : ℝ) * (((3 : ℝ) - 1) / (3 : ℝ)) + 1 < (6 : ℝ) ∧
    worstCasePostLinkageDiversity ℕ (Q := Fin 3) (S := Fin 7) 6 3 0 0 0 6 = 4 ∧
    IsLeast (worstCaseLinkageValues ℕ (Q := Fin 3) (S := Fin 7) 6 3 0 0 0 6) 4 ∧
    IsLeast (worstCaseExactLinkageValues ℕ (Q := Fin 3) (S := Fin 7) 6 3 0 0 0 6) 4 ∧
    worstCaseTargetPostLinkageDiversity (Fin 6) (Q := Fin 3) (S := Fin 7) 6 3 0 6 = 4 := by
  have hcard : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
  have hgt : ((Fintype.card (Fin 7) - 1 : ℕ) : ℝ) * (((3 : ℝ) - 1) / (3 : ℝ)) + 1 < (6 : ℝ) := by
    rw [hcard]; norm_num
  have hres := prop_l_div_worst_of_gt ℕ (Q := Fin 3) (S := Fin 7) (N := 6) (t := 3) (l := 6)
    0 0 0 (by decide) (by rw [hcard]; decide) (by decide) (by rw [hcard]; decide) (by decide)
    ⟨⟨Fin.val, Fin.val_injective⟩⟩ hgt
  dsimp only at hres
  have hval : Fintype.card (Fin 7) - 1 + 1 - (Fintype.card (Fin 7) - 1 + 1 - 6) * 3 = 4 := by
    rw [hcard]
  rw [hval] at hres
  have hfin := prop_l_div_worst_finUser (Q := Fin 3) (S := Fin 7) (N := 6) (t := 3) (l := 6)
    0 (by decide) (by rw [hcard]; decide) (by decide) (by rw [hcard]; decide) (by decide)
  dsimp only at hfin; rw [hcard] at hfin; norm_num at hfin
  exact ⟨hgt, hres.1, hres.2.2.1, hres.2.2.2, hfin⟩

end Papers.arxiv_2506_18405
