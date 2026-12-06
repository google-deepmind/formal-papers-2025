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

public import Papers.arxiv_2501_14463.EggExistence

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Ryan's Theorem on Infinite Groups and Hochman's Question

This module formalizes Section 5 (lines 1303–1376) of Barbieri,
Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly irreducible subshift
on a group"* (`arXiv:2501.14463v1`), under standard Lean axioms.
(Note: Example 5.2 is formalized in
`Papers/arxiv_2501_14463/Examples.lean`.)

## Main declarations

* Ryan's theorem from complete egg markers:
  `prop_egg_markers_imply_ryan`.
* Main Theorem A: `thm_ryan` and its faithful specialization
  `thm_ryan_of_isFaithful`.
* Corollary 5.3 and negative resolution of Hochman's question:
  `cor_hochman_answer`, `cor_hochman_answer_fullShift`, and
  `not_nonempty_aut_fullShift_zm_mulEquiv_zn`.

## Formalization Notes

None in lines 1303–1376 (our proof of `prop_egg_markers_imply_ryan` incorporates an explicit
splicing-collar trap ensuring `g_F ∈ W₁` before reading off local coordinates when `Y` exceeds the
CHL window `F`).
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Curtis–Hedlund–Lyndon local rule on a subshift and permutation helpers -/

section RyanHelpers

private lemma patSub_comp {G A : Type*} {F₁ F₂ F₃ : Finset G}
    (h₁₂ : F₁ ⊆ F₂) (h₂₃ : F₂ ⊆ F₃) (q : F₃ → A) :
    patSub h₁₂ (patSub h₂₃ q) = patSub (h₁₂.trans h₂₃) q := by
  funext u
  simp [patSub_apply]

private theorem exists_localRule_autSubshift {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A G} (hne : (X : Set (G → A)).Nonempty) (φ : AutSubshift X) :
    ∃ (F₀ : Finset G) (μ₀ : (F₀ → A) → A),
      ∀ (x : X) (h : G), (φ.1 x).1 h = μ₀ (res F₀ (leftShift h⁻¹ x.1)) := by
  classical
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp X.isClosed.isCompact
  let ev1 : X → A := fun x ↦ (φ.1 x).1 1
  have hcont_ev1 : Continuous ev1 :=
    (continuous_apply 1).comp (continuous_subtype_val.comp φ.1.continuous)
  have hex_Fx : ∀ x : X, ∃ Fx : Finset G, ∀ y : X, res Fx y.1 = res Fx x.1 → ev1 y = ev1 x := by
    intro x
    have hopen_sub : IsOpen (ev1 ⁻¹' {ev1 x}) := (isOpen_discrete {ev1 x}).preimage hcont_ev1
    obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen_sub
    have hxU : x.1 ∈ U := by
      have hx_mem : x ∈ Subtype.val ⁻¹' U := by rw [hU_pre]; rfl
      exact hx_mem
    obtain ⟨Fx, u, hu, hpi⟩ := isOpen_pi_iff.mp hU_open x.1 hxU
    refine ⟨Fx, fun y hy_res ↦ ?_⟩
    have hyU : y.1 ∈ U := hpi fun f hf ↦ by
      have hf' : f ∈ Fx := Finset.mem_coe.mp hf
      have heq : y.1 f = x.1 f := by simpa [res_apply] using congrFun hy_res ⟨f, hf'⟩
      rw [heq]
      exact (hu f hf').2
    have hy_pre : y ∈ ev1 ⁻¹' {ev1 x} := hU_pre ▸ hyU
    exact Set.mem_singleton_iff.mp hy_pre
  let Fx : X → Finset G := fun x ↦ (hex_Fx x).choose
  let Ux : X → Set X := fun x ↦ Subtype.val ⁻¹' cyl (Fx x) (res (Fx x) x.1)
  have hUx_open : ∀ x : X, IsOpen (Ux x) := fun x ↦
    (isOpen_cyl (Fx x) (res (Fx x) x.1)).preimage continuous_subtype_val
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Ux x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, mem_cyl_iff.mpr rfl⟩
  obtain ⟨I, hI_cov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open hcov
  let F₀ : Finset G := I.biUnion Fx
  have hdet : ∀ x y : X, res F₀ x.1 = res F₀ y.1 → ev1 x = ev1 y := by
    intro x y hres
    have hx_cov := hI_cov (Set.mem_univ x)
    rw [Set.mem_iUnion] at hx_cov
    rcases hx_cov with ⟨x₀, hx₀⟩
    rw [Set.mem_iUnion] at hx₀
    rcases hx₀ with ⟨hx₀I, hx_in⟩
    have hFx₀_sub : Fx x₀ ⊆ F₀ := Finset.subset_biUnion_of_mem Fx hx₀I
    have hx_eq : res (Fx x₀) x.1 = res (Fx x₀) x₀.1 := mem_cyl_iff.mp hx_in
    have hy_eq : res (Fx x₀) y.1 = res (Fx x₀) x₀.1 := by
      rw [← patSub_res hFx₀_sub y.1, ← hres, patSub_res, hx_eq]
    have h1 := (hex_Fx x₀).choose_spec x hx_eq
    have h2 := (hex_Fx x₀).choose_spec y hy_eq
    exact h1.trans h2.symm
  obtain ⟨z_def, _⟩ := hne
  let a_def : A := z_def 1
  let μ₀ : (F₀ → A) → A := fun p ↦
    if hp : p ∈ lang X F₀ then
      ev1 ⟨(mem_lang_iff.mp hp).choose, (mem_lang_iff.mp hp).choose_spec.1⟩
    else a_def
  refine ⟨F₀, μ₀, fun x h ↦ ?_⟩
  have hsh : (φ.1 x).1 h = ev1 (restrictLeftShift X h⁻¹ x) := by
    have heq := φ.map_restrictLeftShift h⁻¹ x
    have hv := congrFun (congrArg Subtype.val heq) 1
    simp only [coe_restrictLeftShift, leftShift_apply, inv_inv, mul_one] at hv
    exact hv.symm
  rw [hsh]
  have hp_mem : res F₀ (leftShift h⁻¹ x.1) ∈ lang X F₀ :=
    res_mem_lang (mem_mulSubshift_leftShift_iff.mpr x.2) F₀
  dsimp [μ₀]
  rw [dite_eq_left hp_mem]
  exact hdet (restrictLeftShift X h⁻¹ x)
    ⟨(mem_lang_iff.mp hp_mem).choose, (mem_lang_iff.mp hp_mem).choose_spec.1⟩
    (by rw [coe_restrictLeftShift]; exact (mem_lang_iff.mp hp_mem).choose_spec.2.symm)

private theorem infinite_of_admitsCompleteEggMarkers {G A : Type*} [Group G]
    [TopologicalSpace A] {X : MulSubshift A G}
    (hnotsub : ¬ (X : Set (G → A)).Subsingleton) (hegg : AdmitsCompleteEggMarkers X) :
    (X : Set (G → A)).Infinite := by
  classical
  intro hfin
  let SX : Finset (G → A) := hfin.toFinset
  let pairs := (SX ×ˢ SX).filter (fun p ↦ p.1 ≠ p.2)
  have hex_g : ∀ p ∈ pairs, ∃ g : G, p.1 g ≠ p.2 g := fun p hp ↦
    Function.ne_iff.mp (Finset.mem_filter.mp hp).2
  let F : Finset G := pairs.attach.image (fun p ↦ (hex_g p.1 p.2).choose)
  have hsep : ∀ x ∈ X, ∀ y ∈ X, res F x = res F y → x = y := by
    intro x hx y hy hres
    by_contra hne
    have hp_mem : (x, y) ∈ pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hx,
        (Set.Finite.mem_toFinset hfin).mpr hy⟩, hne⟩
    let g₀ := (hex_g (x, y) hp_mem).choose
    have hg₀_ne : x g₀ ≠ y g₀ := (hex_g (x, y) hp_mem).choose_spec
    have hg₀F : g₀ ∈ F := Finset.mem_image.mpr
      ⟨⟨(x, y), hp_mem⟩, Finset.mem_attach _ _, rfl⟩
    exact hg₀_ne (by simpa [res_apply] using congrFun hres ⟨g₀, hg₀F⟩)
  obtain ⟨Y, W, hFW, E, _, hE, hreal⟩ := admitsCompleteEggMarkers_iff.mp hegg F
  have hreal_eq : lang X F = patSub hFW '' E := isEggMarkerRealizes_iff.mp hreal
  have hresW_mem : ∀ x ∈ X, res W x ∈ E := by
    intro x hx
    have hxF : res F x ∈ lang X F := res_mem_lang hx F
    rw [hreal_eq] at hxF
    rcases hxF with ⟨q, hqE, hqF⟩
    obtain ⟨y, hyX, rfl⟩ := mem_lang_iff.mp (hE.mem_lang_of_mem hqE)
    have hxy : y = x := hsep y hyX x hx (by rwa [← patSub_res hFW y])
    rwa [← hxy]
  obtain ⟨m, hm⟩ := finsetSdiff_nonempty_of_ssubset hE.ssubset
  obtain ⟨d, _, hdq⟩ := hE.marker_exists
  have hconst_m : ∀ x ∈ X, x m = d ⟨m, hm⟩ := fun x hx ↦ by
    have h1 := congrFun (hdq (res W x) (hresW_mem x hx)) ⟨m, hm⟩
    simpa [patSub_apply, res_apply] using h1
  rw [Set.not_subsingleton_iff] at hnotsub
  rcases hnotsub with ⟨x₁, hx₁, x₂, hx₂, hne12⟩
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hne12
  have h1 := hconst_m (leftShift (m * g₀⁻¹) x₁) (mem_mulSubshift_leftShift_iff.mpr hx₁)
  have h2 := hconst_m (leftShift (m * g₀⁻¹) x₂) (mem_mulSubshift_leftShift_iff.mpr hx₂)
  have hsh : ∀ x : G → A, leftShift (m * g₀⁻¹) x m = x g₀ := fun x ↦ by
    rw [leftShift_apply]
    have : (m * g₀⁻¹)⁻¹ * m = g₀ := by group
    rw [this]
  rw [hsh x₁] at h1
  rw [hsh x₂] at h2
  exact hg₀ (h1.trans h2.symm)

private theorem exists_perm_map_pair {α : Type*}
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm α, σ a = c ∧ σ b = d := by
  classical
  let τ₁ : Equiv.Perm α := Equiv.swap a c
  have hτ₁a : τ₁ a = c := Equiv.swap_apply_left a c
  have hτ₁b_ne_c : τ₁ b ≠ c := fun heq ↦ hab (τ₁.injective (hτ₁a.trans heq.symm))
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ b) d
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hτ₁a]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁b_ne_c.symm hcd
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

end RyanHelpers

/-! ### 2. Splicing-collar trap and Proposition 5.1 -/

section EggMarkersImplyRyan

private theorem isEggMarker_insert_spliced {G A : Type*} [Group G] [TopologicalSpace A]
    {X : MulSubshift A G} {Y₁ W₁ Y₂ W₂ : Finset G} {E₁ : Set (W₁ → A)} {E₂ : Set (W₂ → A)}
    (hE₁ : IsEggMarker X Y₁ W₁ E₁) (hE₂ : IsEggMarker X Y₂ W₂ E₂)
    (hW₁Y₂ : W₁ ⊆ Y₂) {Q_a : W₂ → A} (hQa_E₂ : Q_a ∈ E₂)
    {q_a q_b : W₁ → A} (hqa_E₁ : q_a ∈ E₁) (hqb_E₁ : q_b ∈ E₁)
    (hQa_res : patSub (hW₁Y₂.trans hE₂.ssubset.subset) Q_a = q_a)
    {x₀ : G → A} (hx₀ : x₀ ∈ X) (hx₀_res : res W₂ x₀ = Q_a) :
    splicePat W₁ x₀ q_b ∈ X ∧
      IsEggMarker X Y₂ W₂ (E₂ ∪ {res W₂ (splicePat W₁ x₀ q_b)}) := by
  have hW₁W₂ : W₁ ⊆ W₂ := hW₁Y₂.trans hE₂.ssubset.subset
  have hx₀_W₁ : res W₁ x₀ = q_a := by rw [← patSub_res hW₁W₂ x₀, hx₀_res, hQa_res]
  have hx'_mem : splicePat W₁ x₀ q_b ∈ X := by
    have hself : splicePat W₁ x₀ q_a ∈ X := by rw [← hx₀_W₁, splicePat_res_self]; exact hx₀
    exact (hE₁.splicePat_mem_iff hx₀ hqa_E₁ hqb_E₁).mp hself
  let Q' : W₂ → A := res W₂ (splicePat W₁ x₀ q_b)
  have hQ'_lang : Q' ∈ lang X W₂ := res_mem_lang hx'_mem W₂
  obtain ⟨d₂, hd₂M, hd₂q⟩ := hE₂.marker_exists
  have hQ'_d₂ : patSub (finsetSdiff_subset W₂ Y₂) Q' = d₂ := by
    rw [← hd₂q Q_a hQa_E₂]
    funext u
    have hu_notY₂ : u.1 ∉ Y₂ := (mem_finsetSdiff.mp u.2).2
    have hu_notW₁ : u.1 ∉ W₁ := fun hw1 ↦ hu_notY₂ (hW₁Y₂ hw1)
    simp only [patSub_apply, Q', res_apply, splicePat_apply_of_notMem _ _ hu_notW₁, ← hx₀_res]
  have hsp_id : ∀ z : G → A, splicePat W₁ (splicePat W₂ z Q_a) q_b = splicePat W₂ z Q' := by
    intro z
    funext g
    by_cases hgW₁ : g ∈ W₁
    · have hgW₂ : g ∈ W₂ := hW₁W₂ hgW₁
      simp [Q', hgW₁, hgW₂]
    · rw [splicePat_apply_of_notMem _ _ hgW₁]
      by_cases hgW₂ : g ∈ W₂
      · simp [Q', hgW₁, hgW₂, ← hx₀_res]
      · simp [hgW₂]
  have hsp_iff_Qa : ∀ z ∈ X, splicePat W₂ z Q_a ∈ X ↔ splicePat W₂ z Q' ∈ X := by
    intro z _
    constructor
    · intro hzQa
      have hres1 : res W₁ (splicePat W₂ z Q_a) = q_a := by
        rw [← patSub_res hW₁W₂, res_splicePat_self, hQa_res]
      have hself : splicePat W₁ (splicePat W₂ z Q_a) q_a ∈ X := by
        rw [← hres1, splicePat_res_self]; exact hzQa
      have hb := (hE₁.splicePat_mem_iff hzQa hqa_E₁ hqb_E₁).mp hself
      rwa [hsp_id z] at hb
    · intro hzQ'
      -- Apply strong symmetry: splicePat W₁ (splicePat W₂ z Q') q_a = splicePat W₂ z Q_a
      have hback : splicePat W₁ (splicePat W₂ z Q') q_a = splicePat W₂ z Q_a := by
        funext g
        by_cases hgW₁ : g ∈ W₁
        · have hgW₂ : g ∈ W₂ := hW₁W₂ hgW₁
          have h1 := congrFun hQa_res ⟨g, hgW₁⟩
          simp only [patSub_apply] at h1
          simp [hgW₁, hgW₂, h1]
        · rw [splicePat_apply_of_notMem _ _ hgW₁]
          by_cases hgW₂ : g ∈ W₂
          · simp [Q', hgW₁, hgW₂, ← hx₀_res]
          · simp [hgW₂]
      have hres1 : res W₁ (splicePat W₂ z Q') = q_b := by
        rw [← patSub_res hW₁W₂, res_splicePat_self]
        funext u
        simp [Q', u.2]
      have hself : splicePat W₁ (splicePat W₂ z Q') q_b ∈ X := by
        rw [← hres1, splicePat_res_self]; exact hzQ'
      have ha := (hE₁.splicePat_mem_iff hzQ' hqb_E₁ hqa_E₁).mp hself
      rwa [hback] at ha
  refine ⟨hx'_mem, isEggMarker_iff.mpr ⟨hE₂.ssubset, ?_, ⟨d₂, hd₂M, ?_⟩, ?_⟩⟩
  · rintro q (hqE₂ | rfl)
    · exact hE₂.mem_lang_of_mem hqE₂
    · exact hQ'_lang
  · rintro q (hqE₂ | rfl)
    · exact hd₂q q hqE₂
    · exact hQ'_d₂
  · rintro z hzX p₁ (hp₁ | rfl) p₂ (hp₂ | rfl)
    · exact hE₂.splicePat_mem_iff hzX hp₁ hp₂
    · exact (hE₂.splicePat_mem_iff hzX hp₁ hQa_E₂).trans (hsp_iff_Qa z hzX)
    · exact (hsp_iff_Qa z hzX).symm.trans (hE₂.splicePat_mem_iff hzX hQa_E₂ hp₂)
    · exact Iff.rfl

private theorem ryan_collar_trap {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A G} (hegg : AdmitsCompleteEggMarkers X)
    {φ : AutSubshift X} (hφc : φ ∈ Subgroup.center (AutSubshift X))
    {F₀ : Finset G} {μ₀ : (F₀ → A) → A}
    (hμ₀ : ∀ (x : X) (h : G), (φ.1 x).1 h = μ₀ (res F₀ (leftShift h⁻¹ x.1)))
    {Y₁ W₁ : Finset G} {E₁ : Set (W₁ → A)} (hE₁ : IsEggMarker X Y₁ W₁ E₁)
    (hF₀W₁ : F₀ ⊆ W₁) {q_a q_b : W₁ → A} (hqa : q_a ∈ E₁) (hqb : q_b ∈ E₁)
    (hab_ne : μ₀ (patSub hF₀W₁ q_a) ≠ μ₀ (patSub hF₀W₁ q_b))
    (h3W₁ : ∃ p₁ ∈ lang X W₁, ∃ p₂ ∈ lang X W₁, ∃ p₃ ∈ lang X W₁,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃)
    (F₂ : Finset G) (hW₁F₂ : W₁ ⊆ F₂) :
    ∃ g_F ∈ W₁, ∀ r ∈ lang X F₂, ∃ x_r : X,
      res F₂ x_r.1 = r ∧
      (∀ (f : G) (hf : f ∈ F₂), (φ.1 x_r).1 (g_F⁻¹ * f) = r ⟨f, hf⟩) ∧
      x_r.1 g_F = μ₀ (patSub (hF₀W₁.trans hW₁F₂) r) := by
  classical
  obtain ⟨Y₂, W₂, hF₂W₂, E₂, hF₂Y₂, hE₂, hreal₂⟩ := admitsCompleteEggMarkers_iff.mp hegg F₂
  have hreal₂_eq : lang X F₂ = patSub hF₂W₂ '' E₂ := isEggMarkerRealizes_iff.mp hreal₂
  have hW₁Y₂ : W₁ ⊆ Y₂ := hW₁F₂.trans hF₂Y₂
  have hY₂W₂ : Y₂ ⊆ W₂ := hE₂.ssubset.subset
  have hW₁W₂ : W₁ ⊆ W₂ := hW₁F₂.trans hF₂W₂
  have hF₀W₂ : F₀ ⊆ W₂ := hF₀W₁.trans hW₁W₂
  -- Pick Q_a ∈ E₂ extending q_a ∈ lang X W₁
  obtain ⟨z_a, hz_aX, hz_a_qa⟩ := mem_lang_iff.mp (hE₁.mem_lang_of_mem hqa)
  have hz_a_F₂ : res F₂ z_a ∈ lang X F₂ := res_mem_lang hz_aX F₂
  rw [hreal₂_eq] at hz_a_F₂
  rcases hz_a_F₂ with ⟨Q_a, hQa_E₂, hQa_F₂⟩
  have hQa_W₁ : patSub hW₁W₂ Q_a = q_a := by
    calc patSub hW₁W₂ Q_a = patSub hW₁F₂ (patSub hF₂W₂ Q_a) := (patSub_comp _ _ _).symm
      _ = patSub hW₁F₂ (res F₂ z_a) := by rw [hQa_F₂]
      _ = q_a := by rw [patSub_res, hz_a_qa]
  obtain ⟨x₀, hx₀X, hx₀_Qa⟩ := mem_lang_iff.mp (hE₂.mem_lang_of_mem hQa_E₂)
  obtain ⟨hx'_mem, hE₂'⟩ := isEggMarker_insert_spliced hE₁ hE₂ hW₁Y₂ hQa_E₂ hqa hqb hQa_W₁
    hx₀X hx₀_Qa
  let x' : G → A := splicePat W₁ x₀ q_b
  let Q' : W₂ → A := res W₂ x'
  let E₂' : Set (W₂ → A) := E₂ ∪ {Q'}
  let Qa' : E₂' := ⟨Q_a, Or.inl hQa_E₂⟩
  let Qb' : E₂' := ⟨Q', Or.inr rfl⟩
  have hμ_Qa' : μ₀ (patSub hF₀W₂ Qa'.1) = μ₀ (patSub hF₀W₁ q_a) := by
    have : patSub hF₀W₂ Qa'.1 = patSub hF₀W₁ (patSub hW₁W₂ Q_a) := (patSub_comp _ _ _).symm
    rw [this, hQa_W₁]
  have hμ_Qb' : μ₀ (patSub hF₀W₂ Qb'.1) = μ₀ (patSub hF₀W₁ q_b) := by
    have hQb_W₁ : patSub hW₁W₂ Q' = q_b := by
      funext u; simp [Q', x', u.2]
    have : patSub hF₀W₂ Qb'.1 = patSub hF₀W₁ (patSub hW₁W₂ Q') := (patSub_comp _ _ _).symm
    rw [this, hQb_W₁]
  have hQa_ne_Qb : Qa' ≠ Qb' := fun heq ↦ hab_ne (by rw [← hμ_Qa', ← hμ_Qb', heq])
  -- Get 3 distinct elements in E₂' from h3W₁
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hp12, hp13, hp23⟩ := h3W₁
  have hex_lift : ∀ p ∈ lang X W₁, ∃ P : E₂', patSub hW₁W₂ P.1 = p := by
    intro p hp
    obtain ⟨zp, hzpX, rfl⟩ := mem_lang_iff.mp hp
    have hzpF₂ : res F₂ zp ∈ lang X F₂ := res_mem_lang hzpX F₂
    rw [hreal₂_eq] at hzpF₂
    rcases hzpF₂ with ⟨P, hPE₂, hPF₂⟩
    refine ⟨⟨P, Or.inl hPE₂⟩, ?_⟩
    calc patSub hW₁W₂ P = patSub hW₁F₂ (patSub hF₂W₂ P) := (patSub_comp _ _ _).symm
      _ = patSub hW₁F₂ (res F₂ zp) := by rw [hPF₂]
      _ = res W₁ zp := patSub_res hW₁F₂ zp
  obtain ⟨P₁, hP₁⟩ := hex_lift p₁ hp₁
  obtain ⟨P₂, hP₂⟩ := hex_lift p₂ hp₂
  obtain ⟨P₃, hP₃⟩ := hex_lift p₃ hp₃
  have hP12 : P₁ ≠ P₂ := fun h ↦ hp12 (by rw [← hP₁, ← hP₂, h])
  have hP13 : P₁ ≠ P₃ := fun h ↦ hp13 (by rw [← hP₁, ← hP₃, h])
  have hP23 : P₂ ≠ P₃ := fun h ↦ hp23 (by rw [← hP₂, ← hP₃, h])
  -- Step 1: 1 ∈ eggPositions E₂' x₀, and evaluate φ(eggPermAut σ x₀) at 1
  let x₀_sub : X := ⟨x₀, hx₀X⟩
  have h1_pos : (1 : G) ∈ eggPositions E₂' x₀_sub.1 := by
    rw [mem_eggPositions_iff, inv_one, leftShift_one, hx₀_Qa]
    exact Or.inl hQa_E₂
  have hcomm_perm : ∀ σ : Equiv.Perm E₂',
      (eggPermAut hE₂' σ).1 (φ.1 x₀_sub) = φ.1 ((eggPermAut hE₂' σ).1 x₀_sub) := fun σ ↦ by
    have hc := Subgroup.mem_center_iff.mp hφc (eggPermAut hE₂' σ)
    exact congrArg (fun ψ : AutSubshift X ↦ ψ.1 x₀_sub) hc
  have hrhs_eval : ∀ σ : Equiv.Perm E₂',
      (φ.1 ((eggPermAut hE₂' σ).1 x₀_sub)).1 1 = μ₀ (patSub hF₀W₂ (σ Qa').1) := by
    intro σ
    rw [hμ₀ _ 1, inv_one, leftShift_one]
    congr 1
    funext f
    rw [res_apply, patSub_apply,
      eggPermAut_apply_eq hE₂' σ x₀_sub h1_pos ⟨f.1, hF₀W₂ f.2⟩ (one_mul f.1)]
    have hsub_eq : (⟨res W₂ (leftShift (1 : G)⁻¹ x₀_sub.1),
        mem_eggPositions_iff.mp h1_pos⟩ : E₂') = Qa' := by
      apply Subtype.ext; simp [x₀_sub, hx₀_Qa, Qa']
    rw [hsub_eq]
  -- Step 2: There exist h₀ ∈ eggPositions E₂' (φ.1 x₀_sub).1 and g_F ∈ Y₂ with h₀ * g_F = 1
  have hex_hit : ∃ h₀ ∈ eggPositions E₂' (φ.1 x₀_sub).1, ∃ g_F ∈ Y₂, h₀ * g_F = 1 := by
    by_contra hno_Y
    have hlhs_const : ∀ σ : Equiv.Perm E₂',
        ((eggPermAut hE₂' σ).1 (φ.1 x₀_sub)).1 1 = (φ.1 x₀_sub).1 1 := by
      intro σ
      by_cases hexW : ∃ h ∈ eggPositions E₂' (φ.1 x₀_sub).1, ∃ w : W₂, h * w.1 = 1
      · rcases hexW with ⟨h, hh, w, hw1⟩
        have hw_notY : w.1 ∉ Y₂ := fun hwY ↦ hno_Y ⟨h, hh, w.1, hwY, hw1⟩
        have hw_sd : w.1 ∈ finsetSdiff W₂ Y₂ := mem_finsetSdiff.mpr ⟨w.2, hw_notY⟩
        rw [eggPermAut_apply_eq hE₂' σ (φ.1 x₀_sub) hh w hw1]
        let P_raw : E₂' := ⟨res W₂ (leftShift h⁻¹ (φ.1 x₀_sub).1), mem_eggPositions_iff.mp hh⟩
        have hwhite := hE₂'.patSub_eq_of_mem (σ P_raw).2 P_raw.2
        have hw_eq := congrFun hwhite ⟨w.1, hw_sd⟩
        simp only [patSub_apply] at hw_eq
        change (σ P_raw).1 w = _
        have hw_sub : (⟨w.1, (finsetSdiff_subset W₂ Y₂) hw_sd⟩ : W₂) = w := Subtype.ext rfl
        rw [← hw_sub, hw_eq]
        simp [P_raw, res_apply, leftShift_apply, hw1]
      · exact eggPermAut_apply_of_not_exists hE₂' σ (φ.1 x₀_sub) hexW
    have h1 := (hlhs_const (Equiv.swap Qa' Qa')).symm.trans
      (congrFun (congrArg Subtype.val (hcomm_perm (Equiv.swap Qa' Qa'))) 1 |>.trans
        (hrhs_eval (Equiv.swap Qa' Qa')))
    have h2 := (hlhs_const (Equiv.swap Qa' Qb')).symm.trans
      (congrFun (congrArg Subtype.val (hcomm_perm (Equiv.swap Qa' Qb'))) 1 |>.trans
        (hrhs_eval (Equiv.swap Qa' Qb')))
    rw [Equiv.swap_self, Equiv.refl_apply, hμ_Qa'] at h1
    rw [Equiv.swap_apply_left, hμ_Qb'] at h2
    exact hab_ne (h1.symm.trans h2)
  obtain ⟨h₀, hh₀_pos, g_F, hg_FY₂, hh₀_mul⟩ := hex_hit
  have hh₀_eq : h₀ = g_F⁻¹ := eq_inv_of_mul_eq_one_left hh₀_mul
  subst hh₀_eq
  let P₀ : E₂' := ⟨res W₂ (leftShift (g_F⁻¹)⁻¹ (φ.1 x₀_sub).1), mem_eggPositions_iff.mp hh₀_pos⟩
  have heq_all_σ : ∀ σ : Equiv.Perm E₂',
      (σ P₀).1 ⟨g_F, hY₂W₂ hg_FY₂⟩ = μ₀ (patSub hF₀W₂ (σ Qa').1) := by
    intro σ
    have hlhs : ((eggPermAut hE₂' σ).1 (φ.1 x₀_sub)).1 1 = (σ P₀).1 ⟨g_F, hY₂W₂ hg_FY₂⟩ :=
      eggPermAut_apply_eq hE₂' σ (φ.1 x₀_sub) hh₀_pos ⟨g_F, hY₂W₂ hg_FY₂⟩ (inv_mul_cancel g_F)
    have htot := congrFun (congrArg Subtype.val (hcomm_perm σ)) 1
    exact hlhs.symm.trans (htot.trans (hrhs_eval σ))
  -- Step 3: Two-transposition argument forces P₀ = Qa'
  have hP₀_eq_Qa' : P₀ = Qa' := by
    by_contra hne_PQ
    -- Pick W_third ∈ {P₁, P₂, P₃} distinct from both Qa' and Qb'
    have hex_third : ∃ W_third : E₂', W_third ≠ Qa' ∧ W_third ≠ Qb' := by
      by_cases h1a : P₁ ≠ Qa' ∧ P₁ ≠ Qb'
      · exact ⟨P₁, h1a⟩
      · by_cases h2a : P₂ ≠ Qa' ∧ P₂ ≠ Qb'
        · exact ⟨P₂, h2a⟩
        · refine ⟨P₃, ?_, ?_⟩
          · intro h3a
            have h1Qb : P₁ = Qb' := by
              by_contra h1b
              exact h1a ⟨fun h1Qa ↦ hP13 (h1Qa.trans h3a.symm), h1b⟩
            have h2Qb : P₂ = Qb' := by
              by_contra h2b
              exact h2a ⟨fun h2Qa ↦ hP23 (h2Qa.trans h3a.symm), h2b⟩
            exact hP12 (h1Qb.trans h2Qb.symm)
          · intro h3b
            have h1Qa : P₁ = Qa' := by
              by_contra h1a'
              exact h1a ⟨h1a', fun h1Qb ↦ hP13 (h1Qb.trans h3b.symm)⟩
            have h2Qa : P₂ = Qa' := by
              by_contra h2a'
              exact h2a ⟨h2a', fun h2Qb ↦ hP23 (h2Qb.trans h3b.symm)⟩
            exact hP12 (h1Qa.trans h2Qa.symm)
    obtain ⟨W_third, hWa, hWb⟩ := hex_third
    obtain ⟨σ₁, hσ₁P, hσ₁Q⟩ := exists_perm_map_pair hne_PQ hWa
    obtain ⟨σ₂, hσ₂P, hσ₂Q⟩ := exists_perm_map_pair hne_PQ hWb
    have he₁ := heq_all_σ σ₁
    have he₂ := heq_all_σ σ₂
    rw [hσ₁P, hσ₁Q, hμ_Qa'] at he₁
    rw [hσ₂P, hσ₂Q, hμ_Qb'] at he₂
    exact hab_ne (he₁.symm.trans he₂)
  -- Step 4: Collar trap forces g_F ∈ W₁
  have heval_P : ∀ P : E₂', P.1 ⟨g_F, hY₂W₂ hg_FY₂⟩ = μ₀ (patSub hF₀W₂ P.1) := by
    intro P
    have h := heq_all_σ (Equiv.swap Qa' P)
    rw [hP₀_eq_Qa', Equiv.swap_apply_left] at h
    exact h
  have hg_FW₁ : g_F ∈ W₁ := by
    by_contra hg_notW₁
    have hQa_val := heval_P Qa'
    have hQb_val := heval_P Qb'
    rw [hμ_Qa'] at hQa_val
    rw [hμ_Qb'] at hQb_val
    have hsame : Qb'.1 ⟨g_F, hY₂W₂ hg_FY₂⟩ = Qa'.1 ⟨g_F, hY₂W₂ hg_FY₂⟩ := by
      change res W₂ (splicePat W₁ x₀ q_b) ⟨g_F, hY₂W₂ hg_FY₂⟩ = Q_a ⟨g_F, hY₂W₂ hg_FY₂⟩
      rw [res_apply, splicePat_apply_of_notMem _ _ hg_notW₁, ← hx₀_Qa, res_apply]
    exact hab_ne (hQa_val.symm.trans (hsame.symm.trans hQb_val))
  -- Step 5: Transport along Equiv.swap Qa' P for any r ∈ lang X F₂
  refine ⟨g_F, hg_FW₁, fun r hr ↦ ?_⟩
  rw [hreal₂_eq] at hr
  rcases hr with ⟨P_raw, hP_E₂, rfl⟩
  let P : E₂' := ⟨P_raw, Or.inl hP_E₂⟩
  let σ : Equiv.Perm E₂' := Equiv.swap Qa' P
  let x_r : X := (eggPermAut hE₂' σ).1 x₀_sub
  have hx_r_W₂ : res W₂ x_r.1 = P_raw := by
    funext w
    rw [res_apply]
    change ((eggPermAut hE₂' σ).1 x₀_sub).1 w.1 = P_raw w
    rw [eggPermAut_apply_eq hE₂' σ x₀_sub h1_pos w (one_mul w.1)]
    have hsub_eq : (⟨res W₂ (leftShift (1 : G)⁻¹ x₀_sub.1),
        mem_eggPositions_iff.mp h1_pos⟩ : E₂') = Qa' := by
      apply Subtype.ext; simp [x₀_sub, hx₀_Qa, Qa']
    rw [hsub_eq, Equiv.swap_apply_left]
  refine ⟨x_r, ?_, ?_, ?_⟩
  · rw [← patSub_res hF₂W₂ x_r.1, hx_r_W₂]
  · intro f hf
    have hcomm_xr : φ.1 x_r = (eggPermAut hE₂' σ).1 (φ.1 x₀_sub) := (hcomm_perm σ).symm
    rw [hcomm_xr, eggPermAut_apply_eq hE₂' σ (φ.1 x₀_sub) hh₀_pos ⟨f, hF₂W₂ hf⟩ rfl]
    change (σ P₀).1 ⟨f, hF₂W₂ hf⟩ = _
    rw [hP₀_eq_Qa', Equiv.swap_apply_left, patSub_apply]
  · have hg_W₂ : g_F ∈ W₂ := hW₁W₂ hg_FW₁
    have h1 : x_r.1 g_F = P.1 ⟨g_F, hg_W₂⟩ := by
      simpa [res_apply] using congrFun hx_r_W₂ ⟨g_F, hg_W₂⟩
    rw [h1, heval_P P]
    congr 1
    exact (patSub_comp _ hF₂W₂ P_raw).symm

/-- Every central automorphism of a nonempty subshift `X` admitting complete egg markers over a
finite discrete alphabet is a single central right shift `centralRightShiftAut X g₀ hg₀`. -/
theorem exists_centralRightShiftAut_of_admitsCompleteEggMarkers {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A G} (hne : (X : Set (G → A)).Nonempty)
    (hegg : AdmitsCompleteEggMarkers X) {ψ : AutSubshift X}
    (hψc : ψ ∈ Subgroup.center (AutSubshift X)) :
    ∃ (g₀ : G) (hg₀ : (QuotientGroup.mk' (fixSubgroup X)) g₀ ∈
        Subgroup.center (G ⧸ fixSubgroup X)),
      ψ = centralRightShiftAut X g₀ hg₀ := by
  classical
  let φ_c : Subgroup.center (AutSubshift X) := ⟨ψ, hψc⟩
  have hfrom_leftShift : ∀ g₀ : G, (∀ y : X, (φ_c.1.1 y).1 = leftShift g₀⁻¹ y.1) →
      ∃ (g : G) (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈
          Subgroup.center (G ⧸ fixSubgroup X)),
        ψ = centralRightShiftAut X g hg := by
    intro g₀ hφ_eq
    let π := QuotientGroup.mk' (fixSubgroup X)
    have hg₀_center : π g₀ ∈ Subgroup.center (G ⧸ fixSubgroup X) := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      change π (s * g₀) = π (g₀ * s)
      apply QuotientGroup.eq.mpr
      rw [mem_fixSubgroup_iff]
      intro x hx
      let y₀ : X := ⟨leftShift (g₀ * s) x, mem_mulSubshift_leftShift_iff.mpr hx⟩
      have hequiv := congrArg Subtype.val (φ_c.1.map_restrictLeftShift s⁻¹ y₀)
      simp only [coe_restrictLeftShift] at hequiv
      have hsub_eq : restrictLeftShift X s⁻¹ y₀ =
          ⟨leftShift s⁻¹ y₀.1, mem_mulSubshift_leftShift_iff.mpr y₀.2⟩ :=
        Subtype.ext (coe_restrictLeftShift X s⁻¹ y₀)
      rw [hsub_eq, hφ_eq, hφ_eq] at hequiv
      dsimp [y₀] at hequiv
      rw [← leftShift_mul, ← leftShift_mul, ← leftShift_mul, ← leftShift_mul] at hequiv
      have h1 : g₀⁻¹ * s⁻¹ * (g₀ * s) = (s * g₀)⁻¹ * (g₀ * s) := by group
      have h2 : s⁻¹ * g₀⁻¹ * (g₀ * s) = 1 := by group
      rw [h1, h2, leftShift_one] at hequiv
      exact hequiv
    refine ⟨g₀, hg₀_center, AutSubshift.ext fun y ↦ Subtype.ext ?_⟩
    rw [coe_centralRightShiftAut]
    exact hφ_eq y
  by_cases hsub : (X : Set (G → A)).Subsingleton
  · refine hfrom_leftShift 1 fun y ↦ ?_
    rw [inv_one, leftShift_one]
    exact hsub (φ_c.1.1 y).2 y.2
  have hinf : (X : Set (G → A)).Infinite := infinite_of_admitsCompleteEggMarkers hsub hegg
  obtain ⟨F₀, μ₀, hμ₀⟩ := exists_localRule_autSubshift hne φ_c.1
  have hμ₀_nonconst : ∃ r_a ∈ lang X F₀, ∃ r_b ∈ lang X F₀, μ₀ r_a ≠ μ₀ r_b := by
    by_contra hall_eq
    push Not at hall_eq
    rw [Set.not_subsingleton_iff] at hsub
    rcases hsub with ⟨x₁, hx₁, x₂, hx₂, hne12⟩
    have hφ_ne : φ_c.1.1 ⟨x₁, hx₁⟩ ≠ φ_c.1.1 ⟨x₂, hx₂⟩ := fun h ↦
      hne12 (congrArg Subtype.val (φ_c.1.1.injective h))
    have hval_ne : (φ_c.1.1 ⟨x₁, hx₁⟩).1 ≠ (φ_c.1.1 ⟨x₂, hx₂⟩).1 := fun heq ↦
      hφ_ne (Subtype.ext heq)
    obtain ⟨h, hh⟩ := Function.ne_iff.mp hval_ne
    rw [hμ₀ ⟨x₁, hx₁⟩ h, hμ₀ ⟨x₂, hx₂⟩ h] at hh
    exact hh (hall_eq _ (res_mem_lang (mem_mulSubshift_leftShift_iff.mpr hx₁) F₀)
      _ (res_mem_lang (mem_mulSubshift_leftShift_iff.mpr hx₂) F₀))
  obtain ⟨r_a, hr_a, r_b, hr_b, hab_ne⟩ := hμ₀_nonconst
  obtain ⟨S3, hS3X, hS3_card⟩ := hinf.exists_subset_card_eq 3
  have heqv3 : Nonempty (Fin 3 ≃ S3) := by
    rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hS3_card]
  let e3 : Fin 3 ≃ S3 := heqv3.some
  let z₁ : G → A := (e3 0).1
  let z₂ : G → A := (e3 1).1
  let z₃ : G → A := (e3 2).1
  have hz12 : z₁ ≠ z₂ := fun h ↦ by
    have := e3.injective (Subtype.ext h); omega
  have hz13 : z₁ ≠ z₃ := fun h ↦ by
    have := e3.injective (Subtype.ext h); omega
  have hz23 : z₂ ≠ z₃ := fun h ↦ by
    have := e3.injective (Subtype.ext h); omega
  obtain ⟨g₁₂, hg₁₂⟩ := Function.ne_iff.mp hz12
  obtain ⟨g₁₃, hg₁₃⟩ := Function.ne_iff.mp hz13
  obtain ⟨g₂₃, hg₂₃⟩ := Function.ne_iff.mp hz23
  let F₁ : Finset G := F₀ ∪ {g₁₂, g₁₃, g₂₃}
  have hF₀F₁ : F₀ ⊆ F₁ := Finset.subset_union_left
  obtain ⟨Y₁, W₁, hF₁W₁, E₁, _, hE₁, hreal₁⟩ := admitsCompleteEggMarkers_iff.mp hegg F₁
  have hreal₁_eq : lang X F₁ = patSub hF₁W₁ '' E₁ := isEggMarkerRealizes_iff.mp hreal₁
  have hF₀W₁ : F₀ ⊆ W₁ := hF₀F₁.trans hF₁W₁
  have h3W₁ : ∃ p₁ ∈ lang X W₁, ∃ p₂ ∈ lang X W₁, ∃ p₃ ∈ lang X W₁,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    refine ⟨res W₁ z₁, res_mem_lang (hS3X (e3 0).2) W₁,
      res W₁ z₂, res_mem_lang (hS3X (e3 1).2) W₁,
      res W₁ z₃, res_mem_lang (hS3X (e3 2).2) W₁, ?_, ?_, ?_⟩
    · intro h
      have hv := congrFun h ⟨g₁₂, hF₁W₁ (Finset.mem_union_right _ (by simp))⟩
      rw [res_apply, res_apply] at hv
      exact hg₁₂ hv
    · intro h
      have hv := congrFun h ⟨g₁₃, hF₁W₁ (Finset.mem_union_right _ (by simp))⟩
      rw [res_apply, res_apply] at hv
      exact hg₁₃ hv
    · intro h
      have hv := congrFun h ⟨g₂₃, hF₁W₁ (Finset.mem_union_right _ (by simp))⟩
      rw [res_apply, res_apply] at hv
      exact hg₂₃ hv
  have hex_E₁ : ∀ r ∈ lang X F₀, ∃ q ∈ E₁, patSub hF₀W₁ q = r := by
    intro r hr
    obtain ⟨xr, hxrX, rfl⟩ := mem_lang_iff.mp hr
    have hxrF₁ : res F₁ xr ∈ lang X F₁ := res_mem_lang hxrX F₁
    rw [hreal₁_eq] at hxrF₁
    rcases hxrF₁ with ⟨q, hqE₁, hqF₁⟩
    refine ⟨q, hqE₁, ?_⟩
    calc patSub hF₀W₁ q = patSub hF₀F₁ (patSub hF₁W₁ q) := (patSub_comp _ _ _).symm
      _ = patSub hF₀F₁ (res F₁ xr) := by rw [hqF₁]
      _ = res F₀ xr := patSub_res hF₀F₁ xr
  obtain ⟨q_a, hqa_E₁, hqa_ra⟩ := hex_E₁ r_a hr_a
  obtain ⟨q_b, hqb_E₁, hqb_rb⟩ := hex_E₁ r_b hr_b
  have hab_ne' : μ₀ (patSub hF₀W₁ q_a) ≠ μ₀ (patSub hF₀W₁ q_b) := by
    rwa [hqa_ra, hqb_rb]
  obtain ⟨gStar, hgStarW₁, htrap₁⟩ := ryan_collar_trap hegg φ_c.2 hμ₀ hE₁ hF₀W₁ hqa_E₁ hqb_E₁
    hab_ne' h3W₁ W₁ Subset.rfl
  have hφ_right : ∀ (z : X) (h : G), (φ_c.1.1 z).1 h = z.1 (h * gStar) := by
    have hat1 : ∀ z : X, (φ_c.1.1 z).1 1 = z.1 gStar := by
      intro z
      obtain ⟨x_r, hx_r_res, _, hx_r_g⟩ := htrap₁ (res W₁ z.1) (res_mem_lang z.2 W₁)
      have hzg : z.1 gStar = x_r.1 gStar := by
        simpa [res_apply] using (congrFun hx_r_res ⟨gStar, hgStarW₁⟩).symm
      rw [hμ₀ z 1, inv_one, leftShift_one, hzg, hx_r_g, patSub_res]
    intro z h
    have hequiv := congrFun (congrArg Subtype.val (φ_c.1.map_restrictLeftShift h⁻¹ z)) 1
    simp only [coe_restrictLeftShift, leftShift_apply, inv_inv, mul_one] at hequiv
    rw [← hequiv, hat1 (restrictLeftShift X h⁻¹ z), coe_restrictLeftShift, leftShift_apply, inv_inv]
  have hfinite_S₀ : ∀ S₀ : Finset G, ∃ g_S ∈ W₁,
      ∀ f ∈ S₀, ∀ y ∈ X, y f = y (g_S⁻¹ * f * gStar) := by
    intro S₀
    let F₂ : Finset G := W₁ ∪ S₀ ∪ (W₁⁻¹ * S₀ * {gStar})
    have hW₁F₂ : W₁ ⊆ F₂ := Finset.subset_union_left.trans Finset.subset_union_left
    obtain ⟨g_S, hg_SW₁, htrap₂⟩ := ryan_collar_trap hegg φ_c.2 hμ₀ hE₁ hF₀W₁ hqa_E₁ hqb_E₁
      hab_ne' h3W₁ F₂ hW₁F₂
    refine ⟨g_S, hg_SW₁, fun f hfS₀ y hyX ↦ ?_⟩
    have hfF₂ : f ∈ F₂ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hfS₀)
    have hconjF₂ : g_S⁻¹ * f * gStar ∈ F₂ := by
      refine Finset.mem_union_right _ ?_
      have hginv : g_S⁻¹ ∈ W₁⁻¹ := Finset.mem_inv.mpr (by simpa using hg_SW₁)
      exact Finset.mul_mem_mul (Finset.mul_mem_mul hginv hfS₀) (Finset.mem_singleton_self gStar)
    obtain ⟨x_r, hx_r_res, hx_r_ev, _⟩ := htrap₂ (res F₂ y) (res_mem_lang hyX F₂)
    have h1 := hx_r_ev f hfF₂
    rw [hφ_right x_r (g_S⁻¹ * f), res_apply] at h1
    have h2 : x_r.1 (g_S⁻¹ * f * gStar) = y (g_S⁻¹ * f * gStar) := by
      simpa [res_apply] using congrFun hx_r_res ⟨g_S⁻¹ * f * gStar, hconjF₂⟩
    exact h1.symm.trans h2
  have hex_g₀ : ∃ g₀ ∈ W₁, ∀ (f : G) (y : G → A), y ∈ X → y f = y (g₀⁻¹ * f * gStar) := by
    by_contra hno_g₀
    push Not at hno_g₀
    let S₀ : Finset G := W₁.attach.image (fun g ↦ (hno_g₀ g.1 g.2).choose)
    obtain ⟨g_S, hg_SW₁, hall_S₀⟩ := hfinite_S₀ S₀
    let f_bad := (hno_g₀ g_S hg_SW₁).choose
    obtain ⟨y_bad, hy_badX, hne_bad⟩ := (hno_g₀ g_S hg_SW₁).choose_spec
    have hf_in_S₀ : f_bad ∈ S₀ := Finset.mem_image.mpr
      ⟨⟨g_S, hg_SW₁⟩, Finset.mem_attach _ _, rfl⟩
    exact hne_bad (hall_S₀ f_bad hf_in_S₀ y_bad hy_badX)
  obtain ⟨g₀, _, hg₀_all⟩ := hex_g₀
  refine hfrom_leftShift g₀ fun y ↦ funext fun h ↦ ?_
  rw [hφ_right y h, leftShift_apply, inv_inv]
  have heq := hg₀_all (g₀ * h) y.1 y.2
  have hsimp : g₀⁻¹ * (g₀ * h) * gStar = h * gStar := by group
  rw [hsimp] at heq
  exact heq.symm

/-- Central right-shift characterization from complete egg markers: for any group `G` and any
nonempty `G`-subshift `X` over a
finite discrete alphabet admitting complete egg markers,
`centerQuotShiftHom X : Z(G / Fix(X)) →* Z(Aut(X))` is bijective, `Z(Aut(X))` equals the subgroup
generated by central right shifts, and `Z(Aut(X)) ≃* Z(G / Fix(X))`. -/
theorem prop_egg_markers_imply_ryan {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hne : (X : Set (G → A)).Nonempty)
    (hegg : AdmitsCompleteEggMarkers X) :
    Function.Bijective (centerQuotShiftHom X) ∧
      Subgroup.center (AutSubshift X) =
        Subgroup.closure {φ : AutSubshift X | ∃ (g : G)
          (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X)),
          φ = centralRightShiftAut X g hg} ∧
      Nonempty (Subgroup.center (AutSubshift X) ≃* Subgroup.center (G ⧸ fixSubgroup X)) := by
  obtain ⟨hinj, hrange_eq⟩ := prop_center_quotient_embeds_in_center_aut X
  have hsurj : Function.Surjective (centerQuotShiftHom X) := by
    intro φ_c
    obtain ⟨g₀, hg₀, hφ_eq⟩ :=
      exists_centralRightShiftAut_of_admitsCompleteEggMarkers hne hegg φ_c.2
    have hmem_cl : φ_c.1 ∈ Subgroup.closure {φ : AutSubshift X | ∃ (g : G)
        (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X)),
        φ = centralRightShiftAut X g hg} :=
      Subgroup.subset_closure ⟨g₀, hg₀, hφ_eq⟩
    rw [← hrange_eq] at hmem_cl
    rcases hmem_cl with ⟨ψ_c, ⟨z, rfl⟩, hval⟩
    exact ⟨z, Subtype.ext hval⟩
  have hbij : Function.Bijective (centerQuotShiftHom X) := ⟨hinj, hsurj⟩
  have htop : (centerQuotShiftHom X).range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  have hmap_top :
      (⊤ : Subgroup ↥(Subgroup.center (AutSubshift X))).map
        (Subgroup.center (AutSubshift X)).subtype = Subgroup.center (AutSubshift X) := by
    ext ψ; simp
  rw [htop, hmap_top] at hrange_eq
  exact ⟨hbij, hrange_eq, ⟨(MulEquiv.ofBijective (centerQuotShiftHom X) hbij).symm⟩⟩

end EggMarkersImplyRyan

/-! ### 3. Main Theorem A (`thm_ryan`), Corollary 5.3, and Hochman's question -/

section MainTheoremRyan

/-- **Main Theorem A — Generalized Ryan's Theorem**: for any infinite group `G`
and any nonempty strongly irreducible `G`-subshift `X` over a finite discrete alphabet, the center
`Z(Aut(X))` is generated by shifts by elements `g ∈ G` with `g Fix(X) ∈ Z(G / Fix(X))`, and
`Z(Aut(X)) ≃* Z(G / Fix(X))`. -/
theorem thm_ryan {G A : Type*} [Group G] [Infinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hne : (X : Set (G → A)).Nonempty) (hSI : IsStronglyIrreducible X) :
    Function.Bijective (centerQuotShiftHom X) ∧
      Subgroup.center (AutSubshift X) =
        Subgroup.closure {φ : AutSubshift X | ∃ (g : G)
          (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X)),
          φ = centralRightShiftAut X g hg} ∧
      Nonempty (Subgroup.center (AutSubshift X) ≃* Subgroup.center (G ⧸ fixSubgroup X)) :=
  prop_egg_markers_imply_ryan X hne (lem_existence_egg_markers_general X hne hSI)

private noncomputable def mulEquivCenterCongr {M N : Type*} [Group M] [Group N] (e : M ≃* N) :
    Subgroup.center M ≃* Subgroup.center N where
  toFun z := ⟨e z.1, Subgroup.mem_center_iff.mpr fun n ↦ by
    obtain ⟨m, rfl⟩ := e.surjective n
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 m]⟩
  invFun w := ⟨e.symm w.1, Subgroup.mem_center_iff.mpr fun m ↦ by
    obtain ⟨n, rfl⟩ := e.symm.surjective m
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp w.2 n]⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_mul' z₁ z₂ := Subtype.ext (map_mul e z₁.1 z₂.1)

/-- Faithful specialization of Ryan's theorem (`main.tex:215`): for any faithful strongly
irreducible `G`-subshift `X` on an infinite group `G`, `Z(Aut(X)) ≃* Z(G)`. -/
theorem thm_ryan_of_isFaithful {G A : Type*} [Group G] [Infinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hfaith : IsFaithful X) (hSI : IsStronglyIrreducible X) :
    Nonempty (Subgroup.center (AutSubshift X) ≃* Subgroup.center G) := by
  have hne : (X : Set (G → A)).Nonempty := (isNonTrivialSubshift_of_isFaithful hfaith).nonempty
  have hbij := (thm_ryan X hne hSI).1
  have hquot_bij : Function.Bijective (QuotientGroup.mk' (fixSubgroup X)) := by
    refine ⟨fun a b heq ↦ ?_, QuotientGroup.mk_surjective⟩
    have hmem : a⁻¹ * b ∈ fixSubgroup X := QuotientGroup.eq.mp heq
    have hf_bot : fixSubgroup X = ⊥ := by rwa [← isFaithful_def]
    rw [hf_bot, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.mp hmem
  let eG : G ≃* G ⧸ fixSubgroup X := MulEquiv.ofBijective _ hquot_bij
  exact ⟨(MulEquiv.ofBijective (centerQuotShiftHom X) hbij).symm.trans
    (mulEquivCenterCongr eG).symm⟩

/-- Every full shift `⊤ : MulSubshift A G` over an alphabet with `|A| ≥ 2` is faithful. -/
theorem isFaithful_top {G A : Type*} [Group G] [TopologicalSpace A] [Nontrivial A] :
    IsFaithful (⊤ : MulSubshift A G) := by
  classical
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  rw [isFaithful_iff]
  intro g hall
  by_contra hg1
  let x : G → A := fun t ↦ if t = 1 then a₀ else a₁
  have heq := congrFun (hall x (MulSubshift.mem_top x)) g
  simp only [leftShift_apply, inv_mul_cancel, x, ↓reduceIte] at heq
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1] at heq
  exact hne heq

/-- Every full shift `⊤ : MulSubshift A G` over an inhabited alphabet is strongly irreducible
(with constant `{1}`). -/
theorem isStronglyIrreducible_fullShift {G A : Type*} [Group G] [TopologicalSpace A] [Inhabited A] :
    IsStronglyIrreducible (⊤ : MulSubshift A G) := by
  classical
  refine isStronglyIrreducible_iff.mpr ⟨{1}, isStronglyIrreducibleWith_iff.mpr ?_⟩
  intro S T hdisj p _ q _
  let x : G → A := fun g ↦
    if hgS : g ∈ S then p ⟨g, hgS⟩ else if hgT : g ∈ T then q ⟨g, hgT⟩ else default
  refine ⟨x, MulSubshift.mem_top x, funext fun s ↦ ?_, funext fun t ↦ ?_⟩
  · simp [res_apply, x, s.2]
  · have htS : t.1 ∉ S := fun hs ↦
      hdisj t.1 hs 1 (Finset.mem_singleton_self 1) (by simp)
    simp [res_apply, x, htS, t.2]

/-- **Corollary 5.3**: if `G` and `H` are infinite groups, `X` and `Y`
are faithful strongly irreducible subshifts on `G` and `H` over finite discrete alphabets, and
`Aut(X) ≃* Aut(Y)`, then `Z(G) ≃* Z(H)`. -/
theorem cor_hochman_answer {G H A B : Type*} [Group G] [Infinite G] [Group H] [Infinite H]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B H}
    (hfaithX : IsFaithful X) (hSIX : IsStronglyIrreducible X)
    (hfaithY : IsFaithful Y) (hSIY : IsStronglyIrreducible Y)
    (heq : Nonempty (AutSubshift X ≃* AutSubshift Y)) :
    Nonempty (Subgroup.center G ≃* Subgroup.center H) := by
  obtain ⟨eAut⟩ := heq
  obtain ⟨eX⟩ := thm_ryan_of_isFaithful X hfaithX hSIX
  obtain ⟨eY⟩ := thm_ryan_of_isFaithful Y hfaithY hSIY
  exact ⟨eX.symm.trans ((mulEquivCenterCongr eAut).trans eY)⟩

/-- Full-shift specialization of Corollary 5.3 (second sentence): if
`G` and `H` are infinite groups, `|A|, |B| ≥ 2`, and `Aut(A^G) ≃* Aut(B^H)`, then `Z(G) ≃* Z(H)`.
-/
theorem cor_hochman_answer_fullShift {G H A B : Type*} [Group G] [Infinite G] [Group H] [Infinite H]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nontrivial A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nontrivial B]
    (heq : Nonempty (AutSubshift (⊤ : MulSubshift A G) ≃* AutSubshift (⊤ : MulSubshift B H))) :
    Nonempty (Subgroup.center G ≃* Subgroup.center H) := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  let _ : Inhabited A := ⟨a₀⟩
  let _ : Inhabited B := ⟨b₀⟩
  exact cor_hochman_answer isFaithful_top isStronglyIrreducible_fullShift
    isFaithful_top isStronglyIrreducible_fullShift heq

private theorem eq_of_addEquiv_fin_int {m n : ℕ} (e : (Fin m → ℤ) ≃+ (Fin n → ℤ)) : m = n := by
  -- Mod 2 quotient: v ∈ range (2 • ·) iff ∀ i, (v i : ZMod 2) = 0; count cosets = 2^m = 2^n.
  let mod2_m : (Fin m → ℤ) →+ (Fin m → ZMod 2) :=
    { toFun := fun f i ↦ (f i : ZMod 2)
      map_zero' := funext fun _ ↦ Int.cast_zero
      map_add' := fun f g ↦ funext fun i ↦ Int.cast_add (f i) (g i) }
  let mod2_n : (Fin n → ℤ) →+ (Fin n → ZMod 2) :=
    { toFun := fun f i ↦ (f i : ZMod 2)
      map_zero' := funext fun _ ↦ Int.cast_zero
      map_add' := fun f g ↦ funext fun i ↦ Int.cast_add (f i) (g i) }
  have hker_iff : ∀ {d : ℕ} (v : Fin d → ℤ),
      (∀ i : Fin d, ((v i : ℤ) : ZMod 2) = 0) ↔ ∃ u : Fin d → ℤ, u + u = v := by
    intro d v
    constructor
    · intro hz
      refine ⟨fun i ↦ v i / 2, funext fun i ↦ ?_⟩
      have h0 : ((v i : ℤ) : ZMod 2) = 0 := hz i
      have hdvd : (2 : ℤ) ∣ v i := (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp h0
      rcases hdvd with ⟨k, hk⟩
      change v i / 2 + v i / 2 = v i
      omega
    · rintro ⟨u, rfl⟩ i
      change ((u i + u i : ℤ) : ZMod 2) = 0
      rw [Int.cast_add]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc (u i : ZMod 2) + (u i : ZMod 2) = 2 * (u i : ZMod 2) := (two_mul _).symm
        _ = 0 := by rw [h2, zero_mul]
  have hmod2_sec : ∀ x : ZMod 2, (((if x = 0 then (0 : ℤ) else 1) : ℤ) : ZMod 2) = x := by decide
  let lift_m : (Fin m → ZMod 2) → (Fin m → ℤ) := fun c i ↦ if c i = 0 then 0 else 1
  have hsec_m : ∀ c : Fin m → ZMod 2, mod2_m (lift_m c) = c := fun c ↦ funext fun i ↦
    hmod2_sec (c i)
  let lift_n : (Fin n → ZMod 2) → (Fin n → ℤ) := fun c i ↦ if c i = 0 then 0 else 1
  have hsec_n : ∀ c : Fin n → ZMod 2, mod2_n (lift_n c) = c := fun c ↦ funext fun i ↦
    hmod2_sec (c i)
  let φ_mn : (Fin m → ZMod 2) → (Fin n → ZMod 2) := fun c ↦ mod2_n (e (lift_m c))
  let ψ_nm : (Fin n → ZMod 2) → (Fin m → ZMod 2) := fun d ↦ mod2_m (e.symm (lift_n d))
  have hleft : Function.LeftInverse ψ_nm φ_mn := by
    intro c
    -- lift_n (mod2_n (e (lift_m c))) - e (lift_m c) lies in ker mod2_n = {u + u}
    have hdiff_ker : ∀ j : Fin n,
        (((lift_n (φ_mn c) - e (lift_m c)) j : ℤ) : ZMod 2) = 0 := by
      intro j
      change ((lift_n (φ_mn c) j - e (lift_m c) j : ℤ) : ZMod 2) = 0
      rw [Int.cast_sub]
      have hs := congrFun (hsec_n (φ_mn c)) j
      dsimp [mod2_n] at hs
      rw [hs]
      exact sub_self _
    obtain ⟨u, hu⟩ := (hker_iff _).mp hdiff_ker
    have hpull : e.symm (lift_n (φ_mn c)) - lift_m c = e.symm u + e.symm u := by
      rw [← map_add, hu, map_sub, AddEquiv.symm_apply_apply]
    have hmod_zero : mod2_m (e.symm (lift_n (φ_mn c)) - lift_m c) = 0 := by
      funext i
      exact (hker_iff _).mpr ⟨e.symm u, hpull.symm⟩ i
    rw [map_sub, sub_eq_zero] at hmod_zero
    exact hmod_zero.trans (hsec_m c)
  have hright : Function.RightInverse ψ_nm φ_mn := by
    intro d
    have hdiff_ker : ∀ i : Fin m,
        (((lift_m (ψ_nm d) - e.symm (lift_n d)) i : ℤ) : ZMod 2) = 0 := by
      intro i
      change ((lift_m (ψ_nm d) i - e.symm (lift_n d) i : ℤ) : ZMod 2) = 0
      rw [Int.cast_sub]
      have hs := congrFun (hsec_m (ψ_nm d)) i
      dsimp [mod2_m] at hs
      rw [hs]
      exact sub_self _
    obtain ⟨u, hu⟩ := (hker_iff _).mp hdiff_ker
    have hpush : e (lift_m (ψ_nm d)) - lift_n d = e u + e u := by
      rw [← map_add, hu, map_sub, AddEquiv.apply_symm_apply]
    have hmod_zero : mod2_n (e (lift_m (ψ_nm d)) - lift_n d) = 0 := by
      funext j
      exact (hker_iff _).mpr ⟨e u, hpush.symm⟩ j
    rw [map_sub, sub_eq_zero] at hmod_zero
    exact hmod_zero.trans (hsec_n d)
  have hcard_eq : Fintype.card (Fin m → ZMod 2) = Fintype.card (Fin n → ZMod 2) :=
    Fintype.card_congr ⟨φ_mn, ψ_nm, hleft, hright⟩
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard_eq
  exact Nat.pow_right_injective (by omega) hcard_eq

/-- Negative answer to Hochman's question (`main.tex:217, 1375`): for distinct positive (or
non-negative) integers `m ≠ n`, `Aut({0,1}^{ℤ^m})` and `Aut({0,1}^{ℤ^n})` are not isomorphic. -/
theorem not_nonempty_aut_fullShift_zm_mulEquiv_zn {m n : ℕ} (hmn : m ≠ n) :
    ¬ Nonempty (AutSubshift (⊤ : MulSubshift Bool (Multiplicative (Fin m → ℤ))) ≃*
        AutSubshift (⊤ : MulSubshift Bool (Multiplicative (Fin n → ℤ)))) := by
  intro ⟨eAut⟩
  have hfin_iff : ∀ d : ℕ, d = 0 ↔
      Finite (AutSubshift (⊤ : MulSubshift Bool (Multiplicative (Fin d → ℤ)))) := by
    intro d
    constructor
    · rintro rfl
      let Top0 := (⊤ : MulSubshift Bool (Multiplicative (Fin 0 → ℤ)))
      exact Finite.of_injective (fun φ : AutSubshift Top0 ↦ (φ.1 : Top0 → Top0))
        (fun φ₁ φ₂ h ↦ AutSubshift.ext (congrFun h))
    · intro hfin
      by_contra hd0
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have _ : Infinite (Multiplicative (Fin d → ℤ)) :=
        Infinite.of_injective
          (fun k : ℤ ↦ Multiplicative.ofAdd (fun _ : Fin d ↦ k))
          (fun a b hab ↦ congrFun (Multiplicative.toAdd.congr_arg hab) ⟨0, hd_pos⟩)
      have hinj := prop_G_embeds_in_aut_fullShift (A := Bool) (G := Multiplicative (Fin d → ℤ))
      have _ : Finite (Multiplicative (Fin d → ℤ)) := Finite.of_injective _ hinj
      exact not_finite (Multiplicative (Fin d → ℤ))
  by_cases hm0 : m = 0
  · subst hm0
    have hfin_m : Finite (AutSubshift (⊤ : MulSubshift Bool (Multiplicative (Fin 0 → ℤ)))) :=
      (hfin_iff 0).mp rfl
    have hfin_n : Finite (AutSubshift (⊤ : MulSubshift Bool (Multiplicative (Fin n → ℤ)))) :=
      Finite.of_equiv _ eAut.toEquiv
    exact hmn ((hfin_iff n).mpr hfin_n).symm
  · by_cases hn0 : n = 0
    · subst hn0
      have hfin_n : Finite (AutSubshift (⊤ : MulSubshift Bool (Multiplicative (Fin 0 → ℤ)))) :=
        (hfin_iff 0).mp rfl
      have hfin_m : Finite (AutSubshift (⊤ : MulSubshift Bool (Multiplicative (Fin m → ℤ)))) :=
        Finite.of_equiv _ eAut.symm.toEquiv
      exact hmn ((hfin_iff m).mpr hfin_m)
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have _ : Infinite (Multiplicative (Fin m → ℤ)) :=
        Infinite.of_injective
          (fun k : ℤ ↦ Multiplicative.ofAdd (fun _ : Fin m ↦ k))
          (fun a b hab ↦ congrFun (Multiplicative.toAdd.congr_arg hab) ⟨0, hm_pos⟩)
      have _ : Infinite (Multiplicative (Fin n → ℤ)) :=
        Infinite.of_injective
          (fun k : ℤ ↦ Multiplicative.ofAdd (fun _ : Fin n ↦ k))
          (fun a b hab ↦ congrFun (Multiplicative.toAdd.congr_arg hab) ⟨0, hn_pos⟩)
      obtain ⟨eZ⟩ := cor_hochman_answer_fullShift ⟨eAut⟩
      let topMulEquiv : ∀ d : ℕ,
          Multiplicative (Fin d → ℤ) ≃* Subgroup.center (Multiplicative (Fin d → ℤ)) := fun d ↦
        { toFun := fun g ↦ ⟨g, Subgroup.mem_center_iff.mpr fun h ↦ mul_comm h g⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl }
      let eG : Multiplicative (Fin m → ℤ) ≃* Multiplicative (Fin n → ℤ) :=
        (topMulEquiv m).trans (eZ.trans (topMulEquiv n).symm)
      let eAdd : (Fin m → ℤ) ≃+ (Fin n → ℤ) :=
        { toFun := fun v ↦ Multiplicative.toAdd (eG (Multiplicative.ofAdd v))
          invFun := fun w ↦ Multiplicative.toAdd (eG.symm (Multiplicative.ofAdd w))
          left_inv := fun v ↦ by simp
          right_inv := fun w ↦ by simp
          map_add' := fun v₁ v₂ ↦ by simp [ofAdd_add, map_mul, toAdd_mul] }
      exact hmn (eq_of_addEquiv_fin_int eAdd)

end MainTheoremRyan

end Papers.arxiv_2501_14463
end
