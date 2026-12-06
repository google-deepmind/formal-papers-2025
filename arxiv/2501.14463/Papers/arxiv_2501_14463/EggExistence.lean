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

public import Papers.arxiv_2501_14463.EggMarkers
public import Papers.arxiv_2501_14463.MarkersGeneral

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Existence of Egg Markers and Generalized Ward's Theorem

This module formalizes Section 4.2 (lines 1247–1301) of Barbieri,
Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly irreducible subshift
on a group"* (`arXiv:2501.14463v1`), under standard Lean axioms.

## Main declarations

* Existence of complete egg markers:
  `lem_existence_egg_markers_general`.
* Linear-scale egg markers under the strong TMP:
  `lem_existence_linear_egg_markers`.
* Generalized Ward's theorem: `prop_generalized_ward`, `infinite_of_isStronglyIrreducible`,
  and `cor_generalized_ward`.

## Formalization Notes

None in lines 1247–1301.
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Closedness via finite restrictions and splice idempotence -/

section Helpers

private theorem mem_subshift_of_forall_res_mem_lang {G A : Type*} [Group G] [TopologicalSpace A]
    {X : MulSubshift A G} {x : G → A} (hall : ∀ F : Finset G, res F x ∈ lang X F) : x ∈ X := by
  have hcl : x ∈ closure (X : Set (G → A)) := by
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨F, u, hu, hpi⟩ := isOpen_pi_iff.mp hU x hxU
    obtain ⟨y, hyX, hy_eq⟩ := mem_lang_iff.mp (hall F)
    refine ⟨y, hpi fun f hf ↦ ?_, hyX⟩
    have hf' : f ∈ F := Finset.mem_coe.mp hf
    have hval : y f = x f := by simpa [res_apply] using congrFun hy_eq ⟨f, hf'⟩
    rw [hval]
    exact (hu f hf').2
  have hcl_eq : closure (X : Set (G → A)) = (X : Set (G → A)) := X.isClosed.closure_eq
  rwa [hcl_eq] at hcl

private theorem splicePat_splicePat_self {G A : Type*} (W : Finset G) (x : G → A)
    (q q' : W → A) : splicePat W (splicePat W x q) q' = splicePat W x q' := by
  funext g
  by_cases hg : g ∈ W
  · simp [hg]
  · simp [hg]

private theorem isEggMarker_of_exchange_at_res {G A : Type*} [Group G] [TopologicalSpace A]
    {X : MulSubshift A G} {Y W : Finset G} {d : finsetSdiff W Y → A}
    (hd : IsMarker X Y W d)
    (hexch : ∀ z ∈ X, ∀ q' ∈ lang X W,
      patSub (finsetSdiff_subset W Y) (res W z) = d →
      patSub (finsetSdiff_subset W Y) q' = d →
      splicePat W z q' ∈ X) :
    IsEggMarker X Y W {q ∈ lang X W | patSub (finsetSdiff_subset W Y) q = d} := by
  refine isEggMarker_iff.mpr ⟨(isMarker_iff.mp hd).1, fun _ hq ↦ hq.1,
    ⟨d, hd, fun _ hq ↦ hq.2⟩, fun x _ q hq q' hq' ↦ ⟨fun hxq ↦ ?_, fun hxq' ↦ ?_⟩⟩
  · have hres : res W (splicePat W x q) = q := res_splicePat_self W x q
    have hmem := hexch (splicePat W x q) hxq q' hq'.1 (by rw [hres]; exact hq.2) hq'.2
    rwa [splicePat_splicePat_self] at hmem
  · have hres : res W (splicePat W x q') = q' := res_splicePat_self W x q'
    have hmem := hexch (splicePat W x q') hxq' q hq.1 (by rw [hres]; exact hq'.2) hq.2
    rwa [splicePat_splicePat_self] at hmem

end Helpers

/-! ### 2. Existence of complete and linear egg markers -/

section EggExistence

/-- Existence of complete egg markers: every nonempty
strongly irreducible `G`-subshift `X` over a finite discrete alphabet on an infinite group `G`
admits complete egg markers. -/
theorem lem_existence_egg_markers_general {G A : Type*} [Group G] [Infinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hne : (X : Set (G → A)).Nonempty) (hSI : IsStronglyIrreducible X) :
    AdmitsCompleteEggMarkers X := by
  classical
  rw [admitsCompleteEggMarkers_iff]
  intro F
  by_cases hsub : (X : Set (G → A)).Subsingleton
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset F
    let W : Finset G := insert z F
    have hFW : F ⊆ W := Finset.subset_insert z F
    have hssub : F ⊂ W := Finset.ssubset_insert hz
    let d : finsetSdiff W F → A := res (finsetSdiff W F) x₀
    have hd : IsMarker X F W d := by
      refine isMarker_iff.mpr ⟨hssub, res_mem_lang hx₀ _, fun g _ hgfix ↦ False.elim (hgfix ?_)⟩
      rw [fixSubgroup_eq_top_of_subsingleton hsub]
      exact Subgroup.mem_top g
    let E : Set (W → A) := {q ∈ lang X W | patSub (finsetSdiff_subset W F) q = d}
    have hE : IsEggMarker X F W E := isEggMarker_of_exchange_at_res hd fun z hzX q' hq' _ _ ↦ by
      obtain ⟨y, hyX, rfl⟩ := mem_lang_iff.mp hq'
      have heq_zy : z = y := hsub hzX hyX
      subst heq_zy
      rwa [splicePat_res_self]
    have hreal : IsEggMarkerRealizes hFW E (lang X F) := by
      rw [isEggMarkerRealizes_iff]
      ext p
      constructor
      · intro hp
        obtain ⟨y, hyX, rfl⟩ := mem_lang_iff.mp hp
        have hyx : y = x₀ := hsub hyX hx₀
        subst hyx
        exact ⟨res W y, ⟨res_mem_lang hyX W, patSub_res _ y⟩, patSub_res hFW y⟩
      · rintro ⟨q, hqE, rfl⟩
        exact patSub_mem_lang hFW hqE.1
    exact ⟨F, W, hFW, E, Subset.rfl, hE, hreal⟩
  -- Non-trivial strongly irreducible case
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K₀, hSI₀⟩ := isStronglyIrreducible_iff.mp hSI
  let K : Finset G := insert 1 K₀
  have h1K : (1 : G) ∈ K := Finset.mem_insert_self 1 K₀
  have hSIK : IsStronglyIrreducibleWith X K := hSI₀.mono (Finset.subset_insert 1 K₀)
  let Y : Finset G := F * K
  have hFY : F ⊆ Y := fun f hf ↦ by simpa using Finset.mul_mem_mul hf h1K
  let LY_fin : Finset (Y → A) := (finite_lang X Y).toFinset
  let extSet : ∀ T : Finset G, (finsetSdiff T Y → A) → Finset (Y → A) :=
    fun T q ↦ LY_fin.filter fun p ↦ ∃ x ∈ X, res Y x = p ∧ res (finsetSdiff T Y) x = q
  have hext_mono : ∀ {T₁ T₂ : Finset G} (hT : T₁ ⊆ T₂) {q₁ : finsetSdiff T₁ Y → A}
      {q₂ : finsetSdiff T₂ Y → A},
      patSub (finsetSdiff_subset_finsetSdiff hT Subset.rfl) q₂ = q₁ →
      extSet T₂ q₂ ⊆ extSet T₁ q₁ := by
    intro T₁ T₂ hT q₁ q₂ hsub_q p hp
    rcases Finset.mem_filter.mp hp with ⟨hpL, x, hxX, hxY, hxT₂⟩
    refine Finset.mem_filter.mpr ⟨hpL, x, hxX, hxY, ?_⟩
    rw [← hsub_q, ← hxT₂, patSub_res]
  let P_card : ℕ → Prop := fun n ↦
    ∃ (T : Finset G) (_ : Y ⊆ T) (q : finsetSdiff T Y → A),
      q ∈ lang X (finsetSdiff T Y) ∧ (extSet T q).card = n
  have hP_ex : ∃ n : ℕ, P_card n :=
    ⟨(extSet Y (res (finsetSdiff Y Y) x₀)).card, Y, Subset.rfl, res (finsetSdiff Y Y) x₀,
      res_mem_lang hx₀ _, rfl⟩
  let n_min : ℕ := Nat.find hP_ex
  obtain ⟨T₀, hYT₀, q₀, hq₀_lang, hq₀_card⟩ := Nat.find_spec hP_ex
  have hT₀_sub_T₀K : T₀ ⊆ T₀ * K := fun t ht ↦ by simpa using Finset.mul_mem_mul ht h1K
  have hY_sub_T₀K : Y ⊆ T₀ * K := hYT₀.trans hT₀_sub_T₀K
  have hmark : IsMarkable X := thm_markers X ⟨x₀, hx₀⟩ hSI
  obtain ⟨W, d, hd_mark⟩ := isMarkable_iff.mp hmark (T₀ * K)
  have hT₀K_sub_W : T₀ * K ⊆ W := (isMarker_iff.mp hd_mark).1.subset
  have hT₀_sub_W : T₀ ⊆ W := hT₀_sub_T₀K.trans hT₀K_sub_W
  have hYW : Y ⊆ W := hY_sub_T₀K.trans hT₀K_sub_W
  have hFW : F ⊆ W := hFY.trans hYW
  have hdisj_T₀_W : ∀ s ∈ finsetSdiff T₀ Y, ∀ k ∈ K, s * k ∉ finsetSdiff W (T₀ * K) := by
    intro s hs k hk hm
    exact (mem_finsetSdiff.mp hm).2 (Finset.mul_mem_mul (mem_finsetSdiff.mp hs).1 hk)
  obtain ⟨x_base, hx_base, hx_q₀, hx_d⟩ := isStronglyIrreducibleWith_iff.mp hSIK
    (finsetSdiff T₀ Y) (finsetSdiff W (T₀ * K)) hdisj_T₀_W q₀ hq₀_lang d
    (isMarker_iff.mp hd_mark).2.1
  let p₀ : finsetSdiff W Y → A := res (finsetSdiff W Y) x_base
  have hp₀_lang : p₀ ∈ lang X (finsetSdiff W Y) := res_mem_lang hx_base _
  have hp₀_mark : IsMarker X Y W p₀ :=
    obs_markers_can_be_completed hd_mark hY_sub_T₀K hp₀_lang (by rw [patSub_res, hx_d])
  have hp₀_res_q₀ : patSub (finsetSdiff_subset_finsetSdiff hT₀_sub_W Subset.rfl) p₀ = q₀ := by
    rw [patSub_res, hx_q₀]
  let E : Set (W → A) := {q ∈ lang X W | patSub (finsetSdiff_subset W Y) q = p₀}
  have hE : IsEggMarker X Y W E := by
    refine isEggMarker_of_exchange_at_res hp₀_mark fun z hzX q' hq'_lang hz_p₀ hq'_p₀ ↦ ?_
    obtain ⟨y', hy'X, rfl⟩ := mem_lang_iff.mp hq'_lang
    have hy'_ext_W : res Y y' ∈ extSet W p₀ := by
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (res_mem_lang hy'X Y),
        y', hy'X, rfl, ?_⟩
      rw [← hq'_p₀, patSub_res]
    have hext_W_eq : extSet W p₀ = extSet T₀ q₀ := by
      have hsub_ext := hext_mono hT₀_sub_W hp₀_res_q₀
      have hmin_le : n_min ≤ (extSet W p₀).card :=
        Nat.find_min' hP_ex ⟨W, hYW, p₀, hp₀_lang, rfl⟩
      exact Finset.eq_of_subset_of_card_le hsub_ext (hq₀_card ▸ hmin_le)
    refine mem_subshift_of_forall_res_mem_lang fun V ↦ ?_
    let V' : Finset G := V ∪ W
    have hWV' : W ⊆ V' := Finset.subset_union_right
    have hVV' : V ⊆ V' := Finset.subset_union_left
    have hYV' : Y ⊆ V' := hYW.trans hWV'
    have hT₀V' : T₀ ⊆ V' := hT₀_sub_W.trans hWV'
    let qV' : finsetSdiff V' Y → A := res (finsetSdiff V' Y) z
    have hqV'_lang : qV' ∈ lang X (finsetSdiff V' Y) := res_mem_lang hzX _
    have hqV'_res_q₀ : patSub (finsetSdiff_subset_finsetSdiff hT₀V' Subset.rfl) qV' = q₀ := by
      have h1 : patSub (finsetSdiff_subset_finsetSdiff hWV' Subset.rfl) qV' = p₀ := by
        rw [patSub_res, ← hz_p₀, patSub_res]
      rw [← hp₀_res_q₀, ← h1]
      funext u; simp [patSub_apply]
    have hext_V'_eq : extSet V' qV' = extSet T₀ q₀ := by
      have hsub_ext := hext_mono hT₀V' hqV'_res_q₀
      have hmin_le : n_min ≤ (extSet V' qV').card :=
        Nat.find_min' hP_ex ⟨V', hYV', qV', hqV'_lang, rfl⟩
      exact Finset.eq_of_subset_of_card_le hsub_ext (hq₀_card ▸ hmin_le)
    have hy'_ext_V' : res Y y' ∈ extSet V' qV' := by
      rwa [hext_V'_eq, ← hext_W_eq]
    rcases Finset.mem_filter.mp hy'_ext_V' with ⟨_, w, hwX, hwY, hwV'⟩
    refine mem_lang_iff.mpr ⟨w, hwX, funext fun v ↦ ?_⟩
    rw [res_apply, res_apply]
    by_cases hvW : v.1 ∈ W
    · rw [splicePat_apply_of_mem z (res W y') hvW, res_apply]
      by_cases hvY : v.1 ∈ Y
      · have h1 := congrFun hwY ⟨v.1, hvY⟩
        simpa [res_apply] using h1
      · have hv_sdiffV' : v.1 ∈ finsetSdiff V' Y := mem_finsetSdiff.mpr ⟨hVV' v.2, hvY⟩
        have hv_sdiffW : v.1 ∈ finsetSdiff W Y := mem_finsetSdiff.mpr ⟨hvW, hvY⟩
        have h1 := congrFun hwV' ⟨v.1, hv_sdiffV'⟩
        simp only [res_apply, qV'] at h1
        have h2 := congrFun hz_p₀ ⟨v.1, hv_sdiffW⟩
        have h3 := congrFun hq'_p₀ ⟨v.1, hv_sdiffW⟩
        simp only [patSub_apply, res_apply] at h2 h3
        exact h1.trans (h2.trans h3.symm)
    · rw [splicePat_apply_of_notMem z (res W y') hvW]
      have hvY : v.1 ∉ Y := fun hy ↦ hvW (hYW hy)
      have hv_sdiffV' : v.1 ∈ finsetSdiff V' Y := mem_finsetSdiff.mpr ⟨hVV' v.2, hvY⟩
      have h1 := congrFun hwV' ⟨v.1, hv_sdiffV'⟩
      simpa [res_apply, qV'] using h1
  have hreal : IsEggMarkerRealizes hFW E (lang X F) := by
    rw [isEggMarkerRealizes_iff]
    ext r_pat
    constructor
    · intro hr
      have hdisj_F_WY : ∀ f ∈ F, ∀ k ∈ K, f * k ∉ finsetSdiff W Y := by
        intro f hf k hk hm
        exact (mem_finsetSdiff.mp hm).2 (Finset.mul_mem_mul hf hk)
      obtain ⟨x, hxX, hxF, hxWY⟩ := isStronglyIrreducibleWith_iff.mp hSIK
        F (finsetSdiff W Y) hdisj_F_WY r_pat hr p₀ hp₀_lang
      refine ⟨res W x, ⟨res_mem_lang hxX W, ?_⟩, ?_⟩
      · rw [patSub_res, hxWY]
      · rw [patSub_res, hxF]
    · rintro ⟨q, hqE, rfl⟩
      exact patSub_mem_lang hFW hqE.1
  exact ⟨Y, W, hFW, E, hFY, hE, hreal⟩

/-- Existence of linear-scale egg markers under the strong TMP: for any nonempty strongly
irreducible `G`-subshift
`X` with the strong TMP on a finitely generated infinite group `G`, for all sufficiently large `r`
there exists a `(B(2r), B(74r))`-egg marker realizing `lang X (B(r))`. -/
theorem lem_existence_linear_egg_markers {G A : Type*} [Group G] [Infinite G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hne : (X : Set (G → A)).Nonempty)
    (hSI : IsStronglyIrreducible X) (hTMP : HasStrongTMP X) :
    ∃ R₀ : ℕ, ∀ r ≥ R₀,
      ∃ (hsub : Group.wordBall S r ⊆ Group.wordBall S (74 * r))
        (E : Set (Group.wordBall S (74 * r) → A)),
        IsEggMarker X (Group.wordBall S (2 * r)) (Group.wordBall S (74 * r)) E ∧
        IsEggMarkerRealizes hsub E (lang X (Group.wordBall S r)) := by
  have hgen := hS.closure_eq_top
  obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
  obtain ⟨M, hTMPM⟩ := hasStrongTMP_iff.mp hTMP
  obtain ⟨R_fg, hR_fg⟩ := thm_markers_for_G_fg S hS X hne hSI
  let k_KM : ℕ := (K ∪ M).sup (Group.wordLength (S : Set G))
  refine ⟨max 1 (max k_KM R_fg), fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr_KM : k_KM ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hr_fg : R_fg ≤ 2 * r := by
    have : R_fg ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
    omega
  have hKB : K ⊆ Group.wordBall S r := fun u hu ↦
    Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top u,
      le_trans (Finset.le_sup (f := Group.wordLength (S : Set G)) (Finset.mem_union_left _ hu))
        hr_KM⟩
  have hMB : M ⊆ Group.wordBall S r := fun u hu ↦
    Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top u,
      le_trans (Finset.le_sup (f := Group.wordLength (S : Set G)) (Finset.mem_union_right _ hu))
        hr_KM⟩
  obtain ⟨p_raw, hp_raw⟩ := hR_fg (2 * r) hr_fg
  have h74 : 37 * (2 * r) = 74 * r := by ring
  let Y := Group.wordBall S (2 * r)
  let W := Group.wordBall S (74 * r)
  have hex_mark : ∃ p_r : finsetSdiff W Y → A, IsMarker X Y W p_r := by
    dsimp [Y, W]
    rw [← h74]
    exact ⟨p_raw, hp_raw⟩
  obtain ⟨p_r, hp_r⟩ := hex_mark
  have hsub : Group.wordBall S r ⊆ W := Group.wordBall_mono (by omega)
  let E : Set (W → A) := {q ∈ lang X W | patSub (finsetSdiff_subset W Y) q = p_r}
  have hE : IsEggMarker X Y W E := by
    refine isEggMarker_of_exchange_at_res hp_r fun z hzX q' hq'_lang hz_pr hq'_pr ↦ ?_
    obtain ⟨y, hyX, rfl⟩ := mem_lang_iff.mp hq'_lang
    have hsp_eq : splicePat W z (res W y) = splice Y y z := by
      funext g
      by_cases hgY : g ∈ Y
      · have hgW : g ∈ W := Group.wordBall_mono (by omega) hgY
        simp [hgY, hgW]
      · rw [splice_apply_of_notMem y z hgY]
        by_cases hgW : g ∈ W
        · rw [splicePat_apply_of_mem z (res W y) hgW, res_apply]
          have hg_sd : g ∈ finsetSdiff W Y := mem_finsetSdiff.mpr ⟨hgW, hgY⟩
          have h1 := congrFun hq'_pr ⟨g, hg_sd⟩
          have h2 := congrFun hz_pr ⟨g, hg_sd⟩
          simp only [patSub_apply, res_apply] at h1 h2
          exact h1.trans h2.symm
        · rw [splicePat_apply_of_notMem z (res W y) hgW]
    rw [hsp_eq]
    refine (hasStrongTMPWith_def X M).mp hTMPM Y hyX hzX fun g ⟨f, hf, m, hm, hfm⟩ hg_notY ↦ ?_
    subst hfm
    have hfm_B3 : f * m ∈ Group.wordBall S (2 * r + r) :=
      (Group.wordBall_add S (2 * r) r) ▸ Finset.mul_mem_mul hf (hMB hm)
    have hfm_W : f * m ∈ W := Group.wordBall_mono (by omega) hfm_B3
    have hfm_sd : f * m ∈ finsetSdiff W Y := mem_finsetSdiff.mpr ⟨hfm_W, hg_notY⟩
    have h1 := congrFun hq'_pr ⟨f * m, hfm_sd⟩
    have h2 := congrFun hz_pr ⟨f * m, hfm_sd⟩
    simp only [patSub_apply, res_apply] at h1 h2
    exact h1.trans h2.symm
  have hreal : IsEggMarkerRealizes hsub E (lang X (Group.wordBall S r)) := by
    rw [isEggMarkerRealizes_iff]
    ext p
    constructor
    · intro hp
      have hdisj : ∀ s ∈ Group.wordBall S r, ∀ k ∈ K, s * k ∉ finsetSdiff W Y := by
        intro s hs k hk hm
        have hsk : s * k ∈ Y := by
          dsimp [Y]
          rw [show 2 * r = r + r by ring, Group.wordBall_add]
          exact Finset.mul_mem_mul hs (hKB hk)
        exact (mem_finsetSdiff.mp hm).2 hsk
      obtain ⟨x, hxX, hxB, hxWY⟩ := isStronglyIrreducibleWith_iff.mp hSIK
        (Group.wordBall S r) (finsetSdiff W Y) hdisj p hp p_r (isMarker_iff.mp hp_r).2.1
      refine ⟨res W x, ⟨res_mem_lang hxX W, ?_⟩, ?_⟩
      · rw [patSub_res, hxWY]
      · rw [patSub_res, hxB]
    · rintro ⟨q, hqE, rfl⟩
      exact patSub_mem_lang hsub hqE.1
  exact ⟨hsub, E, hE, hreal⟩

end EggExistence

/-! ### 3. Generalized Ward's theorem -/

section GeneralizedWard

private noncomputable def permExtendInjectiveHom {α β : Type*} (ι : α ↪ β) :
    Equiv.Perm α →* Equiv.Perm β := by
  classical
  let extPerm : Equiv.Perm α → Equiv.Perm β := fun σ ↦
    { toFun := fun b ↦ if hb : b ∈ Set.range ι then ι (σ hb.choose) else b
      invFun := fun b ↦ if hb : b ∈ Set.range ι then ι (σ.symm hb.choose) else b
      left_inv := fun b ↦ by
        by_cases hb : b ∈ Set.range ι
        · have hb' : ι (σ hb.choose) ∈ Set.range ι := ⟨σ hb.choose, rfl⟩
          simp only [hb, hb', ↓reduceDIte]
          have hch : hb'.choose = σ hb.choose := ι.injective hb'.choose_spec
          rw [hch, σ.symm_apply_apply, hb.choose_spec]
        · simp [hb]
      right_inv := fun b ↦ by
        by_cases hb : b ∈ Set.range ι
        · have hb' : ι (σ.symm hb.choose) ∈ Set.range ι := ⟨σ.symm hb.choose, rfl⟩
          simp only [hb, hb', ↓reduceDIte]
          have hch : hb'.choose = σ.symm hb.choose := ι.injective hb'.choose_spec
          rw [hch, σ.apply_symm_apply, hb.choose_spec]
        · simp [hb] }
  have heval_range : ∀ (σ : Equiv.Perm α) (a : α), extPerm σ (ι a) = ι (σ a) := by
    intro σ a
    have ha : ι a ∈ Set.range ι := ⟨a, rfl⟩
    simp only [extPerm, Equiv.coe_fn_mk, ha, ↓reduceDIte]
    exact congrArg ι (congrArg σ (ι.injective ha.choose_spec))
  exact
    { toFun := extPerm
      map_one' := Equiv.ext fun b ↦ by
        by_cases hb : b ∈ Set.range ι
        · rcases hb with ⟨a, rfl⟩
          rw [heval_range, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
        · simp only [extPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply, hb, ↓reduceDIte]
      map_mul' := fun σ₁ σ₂ ↦ Equiv.ext fun b ↦ by
        by_cases hb : b ∈ Set.range ι
        · rcases hb with ⟨a, rfl⟩
          rw [heval_range, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, heval_range, heval_range]
        · simp only [extPerm, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, hb, ↓reduceDIte] }

private theorem permExtendInjectiveHom_injective {α β : Type*} (ι : α ↪ β) :
    Function.Injective (permExtendInjectiveHom ι) := by
  intro σ₁ σ₂ heq
  ext a
  have h1 := Equiv.Perm.ext_iff.mp heq (ι a)
  have ha : ι a ∈ Set.range ι := ⟨a, rfl⟩
  simp only [permExtendInjectiveHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, ha,
    ↓reduceDIte] at h1
  have hch : ha.choose = a := ι.injective ha.choose_spec
  rw [hch] at h1
  exact ι.injective h1

/-- Generalized Ward's theorem: if `X` is an infinite
subshift on a group `G` that admits complete egg markers, then every finite group `H` embeds into
`AutSubshift X`. -/
theorem prop_generalized_ward {G A : Type*} [Group G]
    [TopologicalSpace A] [CompactSpace A] [DiscreteTopology A]
    (X : MulSubshift A G) (hinf : (X : Set (G → A)).Infinite)
    (hegg : AdmitsCompleteEggMarkers X) :
    ∀ (H : Type*) [Group H] [Finite H], ∃ ψ : H →* AutSubshift X, Function.Injective ψ := by
  classical
  intro H _ _
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨S, hSX, hScard⟩ := hinf.exists_subset_card_eq (Fintype.card H)
  have heqv_HS : Nonempty (H ≃ S) := by
    rw [← Fintype.card_eq, Fintype.card_coe, hScard]
  let eHS : H ≃ S := heqv_HS.some
  let pairs : Finset ((G → A) × (G → A)) := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  have hex_diff : ∀ p ∈ pairs, ∃ g : G, p.1 g ≠ p.2 g := fun p hp ↦
    Function.ne_iff.mp (Finset.mem_filter.mp hp).2
  let F : Finset G := pairs.attach.image (fun p ↦ (hex_diff p.1 p.2).choose)
  obtain ⟨Y, W, hFW, E, _, hE, hreal⟩ := admitsCompleteEggMarkers_iff.mp hegg F
  have hreal_eq : lang X F = patSub hFW '' E := isEggMarkerRealizes_iff.mp hreal
  have hex_E : ∀ s : S, ∃ q : E, patSub hFW q.1 = res F s.1 := by
    intro s
    have hs_lang : res F s.1 ∈ lang X F := res_mem_lang (hSX s.2) F
    rw [hreal_eq] at hs_lang
    rcases hs_lang with ⟨q, hqE, hqF⟩
    exact ⟨⟨q, hqE⟩, hqF⟩
  let ι_SE : S ↪ E :=
    { toFun := fun s ↦ (hex_E s).choose
      inj' := fun s₁ s₂ heq ↦ by
        by_contra hne
        have hp_mem : (s₁.1, s₂.1) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨s₁.2, s₂.2⟩, fun h ↦ hne (Subtype.ext h)⟩
        let g₀ := (hex_diff (s₁.1, s₂.1) hp_mem).choose
        have hg₀_ne : s₁.1 g₀ ≠ s₂.1 g₀ := (hex_diff (s₁.1, s₂.1) hp_mem).choose_spec
        have hg₀_F : g₀ ∈ F := Finset.mem_image.mpr
          ⟨⟨(s₁.1, s₂.1), hp_mem⟩, Finset.mem_attach _ _, rfl⟩
        have hres_eq : res F s₁.1 = res F s₂.1 := by
          dsimp at heq
          rw [← (hex_E s₁).choose_spec, ← (hex_E s₂).choose_spec, heq]
        exact hg₀_ne (by simpa [res_apply] using congrFun hres_eq ⟨g₀, hg₀_F⟩) }
  let ι_HE : H ↪ E := eHS.toEmbedding.trans ι_SE
  let cayleyHom : H →* Equiv.Perm H := MulAction.toPermHom H H
  have hcayley_inj : Function.Injective cayleyHom := fun h₁ h₂ heq ↦ by
    have h1 := Equiv.Perm.ext_iff.mp heq 1
    simpa [cayleyHom] using h1
  let ψ : H →* AutSubshift X :=
    (eggPermAutHom hE).comp ((permExtendInjectiveHom ι_HE).comp cayleyHom)
  refine ⟨ψ, ?_⟩
  exact (cor_automorfismo_reemplazos_bien_definido hE).1.comp
    ((permExtendInjectiveHom_injective ι_HE).comp hcayley_inj)

/-- Every non-trivial strongly irreducible subshift over a compact `T2` alphabet on an infinite
group `G` is infinite. -/
theorem infinite_of_isStronglyIrreducible {G A : Type*} [Group G] [Infinite G]
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X) :
    (X : Set (G → A)).Infinite := by
  classical
  obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hnt
  let a₁ : A := p₁ ⟨1, Finset.mem_singleton_self 1⟩
  let a₂ : A := p₂ ⟨1, Finset.mem_singleton_self 1⟩
  have ha_ne : a₁ ≠ a₂ := hp_ne
  -- Build a K-disjoint sequence of elements g_0, g_1, ... in G.
  have hex_next : ∀ U : Finset G, ∃ g : G, g ∉ U ∧ ∀ u ∈ U, ∀ k ∈ K, u * k ≠ g ∧ g * k ≠ u := by
    intro U
    let Bad : Finset G := U ∪ (U * K) ∪ (U * K⁻¹)
    obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset Bad
    refine ⟨g, fun hu ↦ hg (Finset.mem_union_left _ (Finset.mem_union_left _ hu)),
      fun u hu k hk ↦ ⟨fun heq ↦ hg (Finset.mem_union_left _ (Finset.mem_union_right _
        (heq ▸ Finset.mul_mem_mul hu hk))),
        fun heq ↦ hg (Finset.mem_union_right _ (by
          have hgek : g = u * k⁻¹ := by rw [← heq]; group
          rw [hgek]
          exact Finset.mul_mem_mul hu (Finset.mem_inv.mpr (by simpa using hk))))⟩⟩
  let stepU : ℕ → Finset G × G :=
    Nat.rec (∅, (hex_next ∅).choose) (fun _ prev ↦
      let U' := insert prev.2 prev.1
      (U', (hex_next U').choose))
  let g_at : ℕ → G := fun n ↦ (stepU n).2
  have hU_mem : ∀ m n : ℕ, m < n → g_at m ∈ (stepU n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.mem_insert_self _ _
    | @step c _ ih => exact Finset.mem_insert_of_mem ih
  have hg_at_eq : ∀ n : ℕ, g_at n = (hex_next (stepU n).1).choose := fun n ↦ by
    cases n <;> rfl
  have hg_disj : ∀ i j : ℕ, i ≠ j → ∀ k ∈ K, g_at i * k ≠ g_at j := by
    intro i j hij k hk
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [hg_at_eq j]
      exact ((hex_next (stepU j).1).choose_spec.2 (g_at i) (hU_mem i j hlt) k hk).1
    · rw [hg_at_eq i]
      exact ((hex_next (stepU i).1).choose_spec.2 (g_at j) (hU_mem j i hgt) k hk).2
  -- Map each m : ℕ to a configuration x_m ∈ X taking a₁ at g_at m and a₂ at g_at j (j < m).
  have hex_xm : ∀ m : ℕ, ∃ x ∈ X, x (g_at m) = a₁ ∧ ∀ j < m, x (g_at j) = a₂ := by
    intro m
    let Supp : Fin (m + 1) → Finset G := fun i ↦ {g_at i.1}
    have hdisj : IsKDisjoint K Supp := by
      rw [isKDisjoint_iff]
      intro i j hij a ha k hk hm
      rw [Finset.mem_singleton] at ha hm
      subst ha
      exact hg_disj i.1 j.1 (Fin.val_ne_of_ne hij) k hk hm
    let pat : ∀ i : Fin (m + 1), Supp i → A := fun i _ ↦ if i.1 = m then a₁ else a₂
    have hpat : ∀ i : Fin (m + 1), pat i ∈ lang X (Supp i) := by
      intro i
      by_cases him : i.1 = m
      · obtain ⟨y, hyX, hyres⟩ := mem_lang_iff.mp hp₁
        refine mem_lang_iff.mpr ⟨leftShift (g_at i.1) y, mem_mulSubshift_leftShift_iff.mpr hyX,
          funext fun u ↦ ?_⟩
        obtain hu : u.1 = g_at i.1 := Finset.mem_singleton.mp u.2
        have hv := congrFun hyres ⟨1, Finset.mem_singleton_self 1⟩
        simp [pat, him, hu, a₁, ← hv]
      · obtain ⟨y, hyX, hyres⟩ := mem_lang_iff.mp hp₂
        refine mem_lang_iff.mpr ⟨leftShift (g_at i.1) y, mem_mulSubshift_leftShift_iff.mpr hyX,
          funext fun u ↦ ?_⟩
        obtain hu : u.1 = g_at i.1 := Finset.mem_singleton.mp u.2
        have hv := congrFun hyres ⟨1, Finset.mem_singleton_self 1⟩
        simp [pat, him, hu, a₂, ← hv]
    obtain ⟨x, hxX, hxres⟩ := lem_k_irreducible_main hSIK hnt.nonempty hdisj pat hpat
    refine ⟨x, hxX, ?_, fun j hjm ↦ ?_⟩
    · have h1 := congrFun (hxres ⟨m, Nat.lt_succ_self m⟩) ⟨g_at m, Finset.mem_singleton_self _⟩
      simpa [pat] using h1
    · have hj_ne : j ≠ m := ne_of_lt hjm
      have h1 := congrFun (hxres ⟨j, Nat.lt_succ_of_lt hjm⟩) ⟨g_at j, Finset.mem_singleton_self _⟩
      simpa [pat, hj_ne] using h1
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ (hex_xm m).choose)
    (fun i j hij ↦ ?_)
    (fun m ↦ (hex_xm m).choose_spec.1)
  by_contra hne
  dsimp at hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (hex_xm i).choose (g_at i) = a₁ := (hex_xm i).choose_spec.2.1
    have h2 : (hex_xm j).choose (g_at i) = a₂ := (hex_xm j).choose_spec.2.2 i hlt
    rw [hij] at h1
    exact ha_ne (h1.symm.trans h2)
  · have h1 : (hex_xm j).choose (g_at j) = a₁ := (hex_xm j).choose_spec.2.1
    have h2 : (hex_xm i).choose (g_at j) = a₂ := (hex_xm i).choose_spec.2.2 j hgt
    rw [← hij] at h1
    exact ha_ne (h1.symm.trans h2)

/-- Generalized Ward's corollary: every finite group embeds into
the automorphism group `AutSubshift X` of any non-trivial strongly irreducible subshift `X` over a
finite discrete alphabet on an infinite group `G`. -/
theorem cor_generalized_ward {G A : Type*} [Group G] [Infinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X) :
    ∀ (H : Type*) [Group H] [Finite H], ∃ ψ : H →* AutSubshift X, Function.Injective ψ :=
  prop_generalized_ward X (infinite_of_isStronglyIrreducible hnt hSI)
    (lem_existence_egg_markers_general X hnt.nonempty hSI)

end GeneralizedWard

end Papers.arxiv_2501_14463
end
