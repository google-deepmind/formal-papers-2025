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

public import Papers.arxiv_2501_14463.MarkersFGRange
public import Papers.arxiv_2501_14463.SubshiftRestrictions
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locally Finite Groups, Subgroup Marker Recovery, and the General Marker Theorem

This module completes Section 3 (lines 922–1037) of Barbieri,
Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly irreducible subshift
on a group"* (`arXiv:2501.14463v1`), under standard Lean axioms.

## Main declarations

* Subgroup marker recovery:
  `pushMarkerPat`, `obs_markers_recovered_from_restrictSubshift`,
  `obs_markers_recovered_of_witness`, and the counterexample `not_obs_markers_recovered_perm3` when
  `Fix(X|_H) ≠ Fix(X)`.
* Locally finite infinite groups:
  `lfGenSet`, `claim_balls_in_Gn_grow_exponentially`, `not_claim_balls_in_Gn_two_pow_mul`,
  `claim_group_n_sq_diam_gt`, and `thm_markers_locally_finite`.
* Main marker theorem (Main Theorem E): `thm_markers`.

## Formalization Notes

* Observation 3.15 (`main.tex:924-928`) relies on `Fix(X|_H) = Fix(X)` from Proposition 2.19(2);
  `not_obs_markers_recovered_perm3` exhibits a counterexample on
  `Multiplicative ℤ × Equiv.Perm (Fin 3)`, while `obs_markers_recovered_from_restrictSubshift` and
  `obs_markers_recovered_of_witness` establish equivalence whenever
  `(fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X` (in particular whenever
  `fixWitnessFinset X K ⊆ H`).
* Claim 3.17 (`main.tex:946-959`) writes `|B^{G_n}(r)| ≥ 2^r |Y ∪ K|` for `1 ≤ r ≤ n` via
  `|B^{G_1}(1)| ≥ 2 |Y ∪ K|`; when `Y ∪ K` is already a finite subgroup of exponent `2`,
  `|B^{G_1}(1)| = |Y ∪ K| + 1 < 2 |Y ∪ K|` (`not_claim_balls_in_Gn_two_pow_mul`). The sharp bound
  `2^(r - 1) * |Y ∪ K| ≤ |B^{G_n}(r)|` for `1 ≤ r ≤ n + 1` (`claim_balls_in_Gn_grow_exponentially`)
  still yields `|G_n| ≥ 2^n |Y ∪ K|` at `r = n + 1` and proves Claim 3.18 and Proposition 3.16
  unconditionally. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Subgroup marker recovery and counterexample -/

section SubgroupRecovery

/-- Canonical coercion embedding `H ↪ G` via `Subtype.val` so image elements simplify definitionally
to `h.1`. -/
@[nolint defsWithUnderscore]
def subgroupEmb {G : Type*} [Group G] (H : Subgroup G) : H ↪ G :=
  ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
theorem subgroupEmb_apply {G : Type*} [Group G] (H : Subgroup G) (h : H) :
    subgroupEmb H h = h.1 := (rfl)

/-- Pushforward of a pattern on `finsetSdiff W Y` (`Y, W : Finset H`) to a pattern on
`finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H))`. -/
@[nolint defsWithUnderscore]
noncomputable def pushMarkerPat {G A : Type*} [Group G] (H : Subgroup G) (Y W : Finset H)
    (p : finsetSdiff W Y → A) :
    finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H)) → A :=
  fun u ↦
    have huW : u.1 ∈ W.map (subgroupEmb H) := (mem_finsetSdiff.mp u.2).1
    have huY : u.1 ∉ Y.map (subgroupEmb H) := (mem_finsetSdiff.mp u.2).2
    let h : H := ⟨u.1, by
      rcases Finset.mem_map.mp huW with ⟨h₀, _, heq⟩
      exact heq ▸ h₀.2⟩
    p ⟨h, mem_finsetSdiff.mpr ⟨by
      rcases Finset.mem_map.mp huW with ⟨h₀, hh₀, heq⟩
      have hh : h₀ = h := Subtype.ext heq
      exact hh ▸ hh₀, fun hhY ↦ huY (Finset.mem_map.mpr ⟨h, hhY, rfl⟩)⟩⟩

/-- Pointwise evaluation of `pushMarkerPat H Y W p` at `h.1` for `h ∈ finsetSdiff W Y`. -/
@[simp]
theorem pushMarkerPat_apply {G A : Type*} [Group G] (H : Subgroup G) (Y W : Finset H)
    (p : finsetSdiff W Y → A) (h : H) (hh : h ∈ finsetSdiff W Y)
    (hu : h.1 ∈ finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H))) :
    pushMarkerPat H Y W p ⟨h.1, hu⟩ = p ⟨h, hh⟩ := (rfl)

/-- Repaired subgroup marker recovery:
whenever `(fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X`, a pattern `p` on
`W \ Y` (`Y, W ⊆ H`) is a `(Y, W)`-marker for `X|_H` if and only if `pushMarkerPat H Y W p` is a
`(Y, W)`-marker for `X`. -/
theorem obs_markers_recovered_from_restrictSubshift {G A : Type*} [Group G]
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (X : MulSubshift A G) (H : Subgroup G)
    (hfix : (fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X)
    (Y W : Finset H) (p : finsetSdiff W Y → A) :
    IsMarker (restrictSubshift X H) Y W p ↔
      IsMarker X (Y.map (subgroupEmb H)) (W.map (subgroupEmb H)) (pushMarkerPat H Y W p) := by
  have hmem_map : ∀ (S : Finset H) (h : H), h.1 ∈ S.map (subgroupEmb H) ↔ h ∈ S := fun S h ↦ by
    simp [subgroupEmb]
  have hsdiff_mem : ∀ h : H,
      h.1 ∈ finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H)) ↔ h ∈ finsetSdiff W Y :=
    fun h ↦ by simp [hmem_map]
  have hssub_iff : Y ⊂ W ↔ Y.map (subgroupEmb H) ⊂ W.map (subgroupEmb H) := by
    rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne]
    refine and_congr Finset.map_subset_map.symm (not_congr ?_)
    exact ⟨fun h ↦ by subst h; rfl, fun h ↦ Finset.map_inj.mp h⟩
  have hlang_iff : p ∈ lang (restrictSubshift X H) (finsetSdiff W Y) ↔
      pushMarkerPat H Y W p ∈
        lang X (finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H))) := by
    rw [mem_lang_iff, mem_lang_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases mem_restrictSubshift_iff.mp hy with ⟨x, hx, rfl⟩
      refine ⟨x, hx, funext fun u ↦ ?_⟩
      rcases Finset.mem_map.mp (mem_finsetSdiff.mp u.2).1 with ⟨h, _, hheq⟩
      change h.1 = u.1 at hheq
      have hu_mem : h.1 ∈ finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H)) := by
        rw [hheq]; exact u.2
      have hu_eq : u = ⟨h.1, hu_mem⟩ := Subtype.ext hheq.symm
      have hh_mem : h ∈ finsetSdiff W Y := (hsdiff_mem h).mp hu_mem
      rw [hu_eq, pushMarkerPat_apply H Y W _ h hh_mem hu_mem]
      rw [res_apply, res_apply, resH_apply]
    · rintro ⟨x, hx, hres⟩
      refine ⟨resH H x, mem_restrictSubshift_iff.mpr ⟨x, hx, rfl⟩, funext fun h ↦ ?_⟩
      have hu : h.1.1 ∈ finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H)) :=
        (hsdiff_mem h.1).mpr h.2
      have hv := congrFun hres ⟨h.1.1, hu⟩
      rw [res_apply, pushMarkerPat_apply H Y W p h.1 h.2 hu] at hv
      simpa [res_apply, resH_apply] using hv
  have hfix_iff : ∀ h : H, h ∈ fixSubgroup (restrictSubshift X H) ↔ h.1 ∈ fixSubgroup X := by
    intro h
    rw [← hfix]
    exact ⟨fun hh ↦ Subgroup.mem_map.mpr ⟨h, hh, rfl⟩,
      fun ⟨h', hh', heq⟩ ↦ H.subtype_injective heq ▸ hh'⟩
  have hov_iff : ∀ h : H,
      IsGOverlapping h p ↔ IsGOverlapping h.1 (pushMarkerPat H Y W p) := by
    intro h
    rw [isGOverlapping_iff, isGOverlapping_iff]
    constructor
    · intro hov u hu hgu
      rcases Finset.mem_map.mp (mem_finsetSdiff.mp hu).1 with ⟨t, _, hteq⟩
      change t.1 = u at hteq
      subst hteq
      have ht : t ∈ finsetSdiff W Y := (hsdiff_mem t).mp hu
      have hgt : h⁻¹ * t ∈ finsetSdiff W Y := (hsdiff_mem (h⁻¹ * t)).mp hgu
      rw [pushMarkerPat_apply H Y W p t ht hu]
      have harg : (⟨h.1⁻¹ * t.1, hgu⟩ :
          finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H))) = ⟨(h⁻¹ * t).1, hgu⟩ := rfl
      rw [harg, pushMarkerPat_apply H Y W p (h⁻¹ * t) hgt hgu]
      exact hov t ht hgt
    · intro hov t ht hgt
      have hu : t.1 ∈ finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H)) :=
        (hsdiff_mem t).mpr ht
      have hgu : h.1⁻¹ * t.1 ∈ finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H)) :=
        (hsdiff_mem (h⁻¹ * t)).mpr hgt
      have heq := hov t.1 hu hgu
      rw [pushMarkerPat_apply H Y W p t ht hu] at heq
      have harg : (⟨h.1⁻¹ * t.1, hgu⟩ :
          finsetSdiff (W.map (subgroupEmb H)) (Y.map (subgroupEmb H))) = ⟨(h⁻¹ * t).1, hgu⟩ := rfl
      rwa [harg, pushMarkerPat_apply H Y W p (h⁻¹ * t) hgt hgu] at heq
  rw [isMarker_iff, isMarker_iff, hssub_iff, hlang_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hM g ⟨w, hw, y, hy, hg⟩ hgfix ↦ ?_,
    fun hM h ⟨w, hw, y, hy, hh⟩ hhfix ↦ ?_⟩
  · rcases Finset.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
    subst hg
    change ¬ IsGOverlapping (w₀ * y₀⁻¹ : H).1 _
    rw [← hov_iff]
    exact hM (w₀ * y₀⁻¹) ⟨w₀, hw₀, y₀, hy₀, rfl⟩ (fun hm ↦ hgfix ((hfix_iff _).mp hm))
  · subst hh
    rw [hov_iff]
    exact hM (w * y⁻¹).1
      ⟨w.1, Finset.mem_map_of_mem (subgroupEmb H) hw,
        y.1, Finset.mem_map_of_mem (subgroupEmb H) hy, rfl⟩
      (fun hm ↦ hhfix ((hfix_iff _).mpr hm))

/-- Witness-guarded subgroup marker recovery: whenever `K ⊆ H` and `fixWitnessFinset X K ⊆ H`,
markers on `X|_H` and markers on `X` supported in `H` coincide unconditionally. -/
theorem obs_markers_recovered_of_witness {G A : Type*} [Group G]
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} {K : Finset G} {H : Subgroup G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    (hKH : (K : Set G) ⊆ H) (hwit : (fixWitnessFinset X K : Set G) ⊆ H)
    (Y W : Finset H) (p : finsetSdiff W Y → A) :
    IsMarker (restrictSubshift X H) Y W p ↔
      IsMarker X (Y.map (subgroupEmb H)) (W.map (subgroupEmb H)) (pushMarkerPat H Y W p) :=
  obs_markers_recovered_from_restrictSubshift X H
    (map_fixSubgroup_restrictSubshift_eq_of_witness hnt hSI hKH hwit) Y W p

/-- Counterexample to unqualified Observation 3.15 (`main.tex:924-928`) on the infinite
group `G = Multiplicative ℤ × Equiv.Perm (Fin 3)`: `X` is non-trivial and strongly irreducible with
constant `K ⊆ H`, and `p` is a `(Y, W)`-marker for `X|_H`, yet `pushMarkerPat H Y W p` is not a
`(Y, W)`-marker for `X`. -/
theorem not_obs_markers_recovered_perm3 :
    ∃ (X : MulSubshift Bool (Multiplicative ℤ × Equiv.Perm (Fin 3)))
      (K : Finset (Multiplicative ℤ × Equiv.Perm (Fin 3)))
      (H : Subgroup (Multiplicative ℤ × Equiv.Perm (Fin 3)))
      (Y W : Finset H) (p : finsetSdiff W Y → Bool),
      IsNonTrivialSubshift X ∧ IsStronglyIrreducibleWith X K ∧
      (K : Set (Multiplicative ℤ × Equiv.Perm (Fin 3))) ⊆ H ∧
      IsMarker (restrictSubshift X H) Y W p ∧
      ¬ IsMarker X (Y.map (subgroupEmb H)) (W.map (subgroupEmb H)) (pushMarkerPat H Y W p) := by
  let G := Multiplicative ℤ × Equiv.Perm (Fin 3)
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self 0 1
  have hτ_inv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hτ2
  let t₀ : G := (1, τ)
  have ht₀2 : t₀ * t₀ = 1 := Prod.ext (mul_one 1) hτ2
  have ht₀_inv : t₀⁻¹ = t₀ := inv_eq_of_mul_eq_one_right ht₀2
  let H : Subgroup G :=
    { carrier := {g : G | g.2 = 1 ∨ g.2 = τ}
      mul_mem' := fun {a b} ha hb ↦ by
        change a.2 * b.2 = 1 ∨ a.2 * b.2 = τ
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, hτ2]
      one_mem' := Or.inl rfl
      inv_mem' := fun {a} ha ↦ by
        change a.2⁻¹ = 1 ∨ a.2⁻¹ = τ
        rcases ha with ha | ha <;> simp [ha, hτ_inv] }
  let K : Finset G := {1, t₀}
  have hKH : (K : Set G) ⊆ H := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact H.one_mem
    · rw [Finset.mem_singleton.mp hg']; exact Or.inr rfl
  let X : MulSubshift Bool G :=
    { carrier := {x : G → Bool | ∀ g : G, x (g * t₀) = x g}
      isClosed := by
        have : {x : G → Bool | ∀ g : G, x (g * t₀) = x g} =
            ⋂ g : G, {x : G → Bool | x (g * t₀) = x g} := by ext x; simp
        rw [this]
        exact isClosed_iInter fun g ↦ isClosed_eq (continuous_apply _) (continuous_apply _)
      mapsTo := fun s x hx g ↦ by
        simp only [mulShift_apply, Set.mem_ofPred_eq] at hx ⊢
        rw [← mul_assoc]
        exact hx _ }
  have htrue_mem : (fun _ : G ↦ true) ∈ X := fun _ ↦ rfl
  have hfalse_mem : (fun _ : G ↦ false) ∈ X := fun _ ↦ rfl
  have hnt : IsNonTrivialSubshift X := isNonTrivialSubshift_iff.mpr
    ⟨_, htrue_mem, _, hfalse_mem, fun h ↦ Bool.noConfusion (congrFun h 1)⟩
  have hSI : IsStronglyIrreducibleWith X K := by
    rw [isStronglyIrreducibleWith_iff]
    intro S T hdisj p hp q hq
    obtain ⟨x₁, hx₁, rfl⟩ := mem_lang_iff.mp hp
    obtain ⟨x₂, hx₂, rfl⟩ := mem_lang_iff.mp hq
    let U : Finset G := S ∪ S.image (· * t₀)
    have hU_inv : ∀ g : G, g * t₀ ∈ U ↔ g ∈ U := by
      intro g
      simp only [U, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hS | ⟨s, hs, heq⟩)
        · exact Or.inr ⟨g * t₀, hS, by rw [mul_assoc, ht₀2, mul_one]⟩
        · have hgs : g = s := by
            calc g = (g * t₀) * t₀ := by rw [mul_assoc, ht₀2, mul_one]
              _ = (s * t₀) * t₀ := by rw [heq]
              _ = s := by rw [mul_assoc, ht₀2, mul_one]
          exact Or.inl (hgs ▸ hs)
      · rintro (hS | ⟨s, hs, rfl⟩)
        · exact Or.inr ⟨g, hS, rfl⟩
        · rw [mul_assoc, ht₀2, mul_one]; exact Or.inl hs
    let z : G → Bool := fun g ↦ if g ∈ U then x₁ g else x₂ g
    have hzX : z ∈ X := fun g ↦ by
      dsimp [z]
      rw [if_congr (hU_inv g) rfl rfl]
      split_ifs
      · exact hx₁ g
      · exact hx₂ g
    refine ⟨z, hzX, funext fun s ↦ ?_, funext fun t ↦ ?_⟩
    · have hsU : s.1 ∈ U := Finset.mem_union_left _ s.2
      simp [res_apply, z, hsU]
    · have htU : t.1 ∉ U := by
        simp only [U, Finset.mem_union, Finset.mem_image]
        rintro (htS | ⟨s, hs, heq⟩)
        · exact hdisj t.1 htS 1 (by simp [K]) (by simp [t.2])
        · exact hdisj s hs t₀ (by simp [K]) (heq ▸ t.2)
      simp [res_apply, z, htU]
  let h_t₀ : H := ⟨t₀, Or.inr rfl⟩
  let Y : Finset H := {1}
  let W : Finset H := {1, h_t₀}
  have ht₀_ne : h_t₀ ≠ 1 := fun heq ↦ by
    have h1 : τ = 1 := congrArg Prod.snd (congrArg Subtype.val heq)
    have h01 := Equiv.Perm.ext_iff.mp h1 0
    simp [τ] at h01
  let p : finsetSdiff W Y → Bool := fun _ ↦ true
  have hp_markH : IsMarker (restrictSubshift X H) Y W p := by
    refine isMarker_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; simp [W], fun heq ↦ ht₀_ne ?_⟩
      have hm : h_t₀ ∈ Y := heq ▸ (by simp [W])
      exact Finset.mem_singleton.mp hm
    · refine mem_lang_iff.mpr ⟨resH H (fun _ ↦ true),
        mem_restrictSubshift_iff.mpr ⟨_, htrue_mem, rfl⟩, funext fun _ ↦ by simp [p]⟩
    · rintro g ⟨w, hw, y, hy, rfl⟩ hgfix
      rw [Finset.mem_singleton.mp hy, inv_one, mul_one] at hgfix ⊢
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact False.elim (hgfix (fixSubgroup _).one_mem)
      · rw [Finset.mem_singleton.mp hw'] at hgfix
        refine False.elim (hgfix (mem_fixSubgroup_iff.mpr fun y hyX ↦ ?_))
        rcases mem_restrictSubshift_iff.mp hyX with ⟨x, hxX, rfl⟩
        funext u
        rw [leftShift_apply, resH_apply, resH_apply]
        change x (t₀⁻¹ * u.1) = x u.1
        have hcomm : t₀⁻¹ * u.1 = u.1 * t₀ := by
          rw [ht₀_inv]
          apply Prod.ext
          · change 1 * u.1.1 = u.1.1 * 1; simp
          · change τ * u.1.2 = u.1.2 * τ
            rcases u.2 with hu | hu <;> simp [hu]
        rw [hcomm]
        exact hxX u.1
  have hp_notG : ¬ IsMarker X (Y.map (subgroupEmb H))
      (W.map (subgroupEmb H)) (pushMarkerPat H Y W p) := by
    intro hM
    rcases isMarker_iff.mp hM with ⟨_, _, hno⟩
    have hw_mem : t₀ ∈ W.map (subgroupEmb H) := Finset.mem_map.mpr ⟨h_t₀, by simp [W], rfl⟩
    have hy_mem : (1 : G) ∈ Y.map (subgroupEmb H) := Finset.mem_map.mpr ⟨1, by simp [Y], rfl⟩
    have ht₀_nfix : t₀ ∉ fixSubgroup X := by
      rw [mem_fixSubgroup_iff]
      intro hall
      let x₁ : G → Bool := fun g ↦ decide (g.2 2 = 0)
      have hx₁ : x₁ ∈ X := fun g ↦ by
        change decide ((g.2 * τ) 2 = 0) = decide (g.2 2 = 0)
        have h2 : (g.2 * τ) 2 = g.2 2 := by
          change g.2 (τ 2) = g.2 2
          have hτ2_fix : τ 2 = 2 := by decide
          rw [hτ2_fix]
        rw [h2]
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have heq := congrFun (hall x₁ hx₁) (1, σ)
      simp only [leftShift_apply, ht₀_inv] at heq
      have hL : x₁ (t₀ * (1, σ)) = true := by dsimp [x₁, t₀, τ, σ]; decide
      have hR : x₁ (1, σ) = false := by dsimp [x₁, σ]; decide
      rw [hL, hR] at heq
      exact Bool.noConfusion heq
    have hov : IsGOverlapping t₀ (pushMarkerPat H Y W p) := by
      rw [isGOverlapping_iff]
      intro u hu hgu
      rcases Finset.mem_map.mp (mem_finsetSdiff.mp hu).1 with ⟨w₀, hw₀, hweq⟩
      change w₀.1 = u at hweq
      subst hweq
      rcases Finset.mem_insert.mp hw₀ with rfl | hw₀'
      · exact False.elim ((mem_finsetSdiff.mp hu).2 hy_mem)
      · rw [Finset.mem_singleton.mp hw₀'] at hgu
        have h1 : t₀⁻¹ * h_t₀.1 = 1 := inv_mul_cancel t₀
        rw [h1] at hgu
        exact False.elim ((mem_finsetSdiff.mp hgu).2 hy_mem)
    exact hno t₀ ⟨t₀, hw_mem, 1, hy_mem, by simp⟩ ht₀_nfix hov
  exact ⟨X, K, H, Y, W, p, hnt, hSI, hKH, hp_markH, hp_notG⟩

end SubgroupRecovery

/-! ### 2. Locally finite groups and the general marker theorem -/

section LocallyFiniteAndMain

private theorem wordBall_subset_of_subset {G : Type*} [Group G] [DecidableEq G]
    {S₁ S₂ : Finset G} (h : S₁ ⊆ S₂) : ∀ r : ℕ, Group.wordBall S₁ r ⊆ Group.wordBall S₂ r
  | 0 => by simp [Group.wordBall_zero]
  | r + 1 => by
    rw [Group.wordBall_add, Group.wordBall_add, Group.wordBall_one, Group.wordBall_one,
      Group.symmUnitFinset_def, Group.symmUnitFinset_def]
    refine Finset.mul_subset_mul (wordBall_subset_of_subset h r) fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact Finset.mem_insert_self 1 _
    · rcases Finset.mem_union.mp hxs with hs | hinv
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (h hs))
      · rcases Finset.mem_inv.mp hinv with ⟨u, hu, rfl⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa using h hu)))

private theorem mem_wordBall_one_of_mem {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {s : G} (hs : s ∈ S) : s ∈ Group.wordBall S 1 := by
  rw [Group.wordBall_one]
  exact Group.subset_symmUnitFinset S hs

/-- Recursive symmetric generating sets `S_n` used in the locally finite marker construction
(`main.tex:942`): `lfGenSet S₀ g_seq 0 = S₀ ∪ S₀⁻¹` and
`lfGenSet S₀ g_seq (n + 1) = lfGenSet S₀ g_seq n ∪ {g_seq n, (g_seq n)⁻¹}`. -/
@[nolint defsWithUnderscore]
def lfGenSet {G : Type*} [Group G] [DecidableEq G] (S₀ : Finset G) (g_seq : ℕ → G) :
    ℕ → Finset G
  | 0 => S₀ ∪ S₀⁻¹
  | n + 1 => lfGenSet S₀ g_seq n ∪ {g_seq n, (g_seq n)⁻¹}

private theorem lfGenSet_symm {G : Type*} [Group G] [DecidableEq G] (S₀ : Finset G)
    (g_seq : ℕ → G) : ∀ n : ℕ, ∀ s ∈ lfGenSet S₀ g_seq n, s⁻¹ ∈ lfGenSet S₀ g_seq n
  | 0, s, hs => by
    rcases Finset.mem_union.mp hs with hs0 | hsinv
    · exact Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa using hs0))
    · rcases Finset.mem_inv.mp hsinv with ⟨u, hu, rfl⟩
      exact Finset.mem_union_left _ (by simpa using hu)
  | n + 1, s, hs => by
    rcases Finset.mem_union.mp hs with hsn | hpair
    · exact Finset.mem_union_left _ (lfGenSet_symm S₀ g_seq n s hsn)
    · refine Finset.mem_union_right _ ?_
      rcases Finset.mem_insert.mp hpair with rfl | hinv
      · simp
      · rw [Finset.mem_singleton.mp hinv, inv_inv]; simp

private theorem subset_lfGenSet_zero {G : Type*} [Group G] [DecidableEq G] (S₀ : Finset G)
    (g_seq : ℕ → G) : S₀ ⊆ lfGenSet S₀ g_seq 0 :=
  Finset.subset_union_left

private theorem lfGenSet_mono {G : Type*} [Group G] [DecidableEq G] (S₀ : Finset G)
    (g_seq : ℕ → G) {a b : ℕ} (hab : a ≤ b) : lfGenSet S₀ g_seq a ⊆ lfGenSet S₀ g_seq b := by
  induction hab with
  | refl => exact Subset.rfl
  | @step c _ ih => exact ih.trans Finset.subset_union_left

private theorem card_lfGenSet_le {G : Type*} [Group G] [DecidableEq G] (S₀ : Finset G)
    (g_seq : ℕ → G) : ∀ n : ℕ, (lfGenSet S₀ g_seq n).card ≤ 2 * S₀.card + 2 * n
  | 0 => by
    have h := Finset.card_union_le S₀ S₀⁻¹
    rw [Finset.card_inv] at h
    change (S₀ ∪ S₀⁻¹).card ≤ 2 * S₀.card + 2 * 0
    linarith
  | n + 1 => by
    have h1 := Finset.card_union_le (lfGenSet S₀ g_seq n) {g_seq n, (g_seq n)⁻¹}
    have h2 : ({g_seq n, (g_seq n)⁻¹} : Finset G).card ≤ 2 := by
      have hc := Finset.card_insert_le (g_seq n) {(g_seq n)⁻¹}
      rw [Finset.card_singleton] at hc
      linarith
    have ih := card_lfGenSet_le S₀ g_seq n
    change (lfGenSet S₀ g_seq n ∪ {g_seq n, (g_seq n)⁻¹}).card ≤ 2 * S₀.card + 2 * (n + 1)
    linarith

/-- Repaired Claim 3.17: if `g_seq n` lies
outside `⟨lfGenSet S₀ g_seq n⟩` for every `n`, then for every `n : ℕ` and every `1 ≤ r ≤ n + 1`,
`2 ^ (r - 1) * S₀.card ≤ (Group.wordBall (lfGenSet S₀ g_seq n) r).card`. -/
theorem claim_balls_in_Gn_grow_exponentially {G : Type*} [Group G] [DecidableEq G]
    (S₀ : Finset G) (g_seq : ℕ → G)
    (hg_seq : ∀ n : ℕ, g_seq n ∉ Subgroup.closure (lfGenSet S₀ g_seq n : Set G)) :
    ∀ {r n : ℕ}, 1 ≤ r → r ≤ n + 1 →
      2 ^ (r - 1) * S₀.card ≤ (Group.wordBall (lfGenSet S₀ g_seq n) r).card := by
  intro r
  induction r with
  | zero => intro _ hr _; omega
  | succ r ih =>
    rcases r with _ | r
    · intro n _ _
      simp only [Nat.sub_self, pow_zero, one_mul]
      refine Finset.card_le_card fun u hu ↦ mem_wordBall_one_of_mem
        (lfGenSet_mono S₀ g_seq (Nat.zero_le n) (subset_lfGenSet_zero S₀ g_seq hu))
    · intro n _ hrn
      cases n with
      | zero => omega
      | succ n =>
        have hr_le : r + 1 ≤ n + 1 := by omega
        have prev := ih (Nat.succ_pos r) hr_le
        let Bn := Group.wordBall (lfGenSet S₀ g_seq n) (r + 1)
        let Bn1 := Group.wordBall (lfGenSet S₀ g_seq (n + 1)) (r + 2)
        have hsub_n : Bn ⊆ Group.wordBall (lfGenSet S₀ g_seq (n + 1)) (r + 1) :=
          wordBall_subset_of_subset (lfGenSet_mono S₀ g_seq (Nat.le_succ n)) (r + 1)
        have hsub1 : Bn ⊆ Bn1 := hsub_n.trans (Group.wordBall_mono (by omega))
        have hsub2 : g_seq n • Bn ⊆ Bn1 := by
          intro u hu
          rcases Finset.mem_smul_finset.mp hu with ⟨v, hv, rfl⟩
          rw [smul_eq_mul]
          have hg1 : g_seq n ∈ Group.wordBall (lfGenSet S₀ g_seq (n + 1)) 1 :=
            mem_wordBall_one_of_mem (Finset.mem_union_right _ (by simp))
          have hmul : g_seq n * v ∈ Group.wordBall (lfGenSet S₀ g_seq (n + 1)) (1 + (r + 1)) :=
            (Group.wordBall_add (lfGenSet S₀ g_seq (n + 1)) 1 (r + 1)) ▸
              Finset.mul_mem_mul hg1 (hsub_n hv)
          exact Group.wordBall_mono (by omega) hmul
        have hdisj : Disjoint Bn (g_seq n • Bn) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_smul_finset.mp hu2 with ⟨v, hv, heq⟩
          rw [smul_eq_mul] at heq
          have hu_cl := (Group.mem_wordBall_iff.mp hu1).1
          have hv_cl := (Group.mem_wordBall_iff.mp hv).1
          have hgeq : g_seq n = u * v⁻¹ := by rw [← heq]; group
          exact hg_seq n (hgeq ▸ mul_mem hu_cl (inv_mem hv_cl))
        have hcard_double : 2 * Bn.card ≤ Bn1.card := by
          have hunion : Bn ∪ (g_seq n • Bn) ⊆ Bn1 := Finset.union_subset hsub1 hsub2
          have hc := Finset.card_le_card hunion
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_smul_finset] at hc
          linarith
        change 2 ^ (r + 1) * S₀.card ≤ Bn1.card
        calc 2 ^ (r + 1) * S₀.card = 2 * (2 ^ r * S₀.card) := by rw [pow_succ', mul_assoc]
          _ ≤ 2 * Bn.card := Nat.mul_le_mul_left 2 prev
          _ ≤ Bn1.card := hcard_double

/-- Counterexample to the literal `2 ^ r * |Y ∪ K|` coefficient in Claim 3.17 (`main.tex:946-959`):
on the infinite locally finite group `G = Multiplicative (ℕ → ZMod 2)`, taking `S₀ = Y ∪ K` to be a
`4`-element elementary abelian `2`-subgroup gives `|B^{G_1}(1)| = 5 < 8 = 2 ^ 1 * |S₀|`. -/
theorem not_claim_balls_in_Gn_two_pow_mul :
    ∃ (G : Type) (_ : CommGroup G) (_ : Infinite G) (_ : TauCeti.Group.IsLocallyFinite G)
      (_ : DecidableEq G) (S₀ : Finset G) (g_seq : ℕ → G),
      (1 : G) ∈ S₀ ∧
      (∀ n : ℕ, g_seq n ∉ Subgroup.closure (lfGenSet S₀ g_seq n : Set G)) ∧
      (Group.wordBall (lfGenSet S₀ g_seq 1) 1).card < 2 ^ 1 * S₀.card := by
  classical
  let G := Multiplicative (ℕ → ZMod 2)
  have hInf : Infinite G := by
    refine Infinite.of_injective (fun n : ℕ ↦ Multiplicative.ofAdd (fun k ↦ if k = n then 1 else 0))
      fun i j hij ↦ ?_
    have h1 := congrFun (Multiplicative.toAdd.congr_arg hij) i
    simp only [toAdd_ofAdd, ↓reduceIte] at h1
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h1
    exact one_ne_zero h1
  have hLF : TauCeti.Group.IsLocallyFinite G := by
    rw [TauCeti.Group.isLocallyFinite_iff_isMulTorsion]
    intro x
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨2, by omega, ?_⟩
    apply Multiplicative.toAdd.injective
    funext k
    rw [sq, toAdd_mul, toAdd_one]
    change Multiplicative.toAdd x k + Multiplicative.toAdd x k = 0
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc Multiplicative.toAdd x k + Multiplicative.toAdd x k
        = 2 * Multiplicative.toAdd x k := (two_mul _).symm
      _ = 0 := by rw [h2, zero_mul]
  let e : ℕ → G := fun i ↦ Multiplicative.ofAdd (fun k ↦ if k = i then 1 else 0)
  let S₀ : Finset G := {1, e 0, e 1, e 0 * e 1}
  let g_seq : ℕ → G := fun n ↦ e (n + 2)
  have hS₀_card : S₀.card = 4 := by
    have h10 : (1 : G) ≠ e 0 := fun h ↦ by
      have h' := congrFun (Multiplicative.toAdd.congr_arg h) 0
      rw [toAdd_one] at h'; simp [e] at h'
    have h11 : (1 : G) ≠ e 1 := fun h ↦ by
      have h' := congrFun (Multiplicative.toAdd.congr_arg h) 1
      rw [toAdd_one] at h'; simp [e] at h'
    have h101 : (1 : G) ≠ e 0 * e 1 := fun h ↦ by
      have h' := congrFun (Multiplicative.toAdd.congr_arg h) 0
      rw [toAdd_one, toAdd_mul] at h'; simp [e] at h'
    have h0_01 : e 0 ≠ e 0 * e 1 := fun h ↦ by
      have h' := congrFun (Multiplicative.toAdd.congr_arg h) 1
      rw [toAdd_mul] at h'; simp [e] at h'
    have h1_01 : e 1 ≠ e 0 * e 1 := fun h ↦ by
      have h' := congrFun (Multiplicative.toAdd.congr_arg h) 0
      rw [toAdd_mul] at h'; simp [e] at h'
    have h0_1 : e 0 ≠ e 1 := fun h ↦ by
      have h' := congrFun (Multiplicative.toAdd.congr_arg h) 0
      simp [e] at h'
    simp [S₀, h10, h11, h101, h0_1, h0_01, h1_01]
  have hg_seq : ∀ n : ℕ, g_seq n ∉ Subgroup.closure (lfGenSet S₀ g_seq n : Set G) := by
    intro n hmem
    let Hn : Subgroup G :=
      { carrier := {x : G | Multiplicative.toAdd x (n + 2) = 0}
        mul_mem' := fun {a b} ha hb ↦ by
          change Multiplicative.toAdd a (n + 2) + Multiplicative.toAdd b (n + 2) = 0
          rw [ha, hb, add_zero]
        one_mem' := rfl
        inv_mem' := fun {a} ha ↦ by
          change -Multiplicative.toAdd a (n + 2) = 0
          rw [ha, neg_zero] }
    have hsub : (lfGenSet S₀ g_seq n : Set G) ⊆ Hn := by
      have hrec : ∀ m ≤ n, (lfGenSet S₀ g_seq m : Set G) ⊆ Hn := by
        intro m
        induction m with
        | zero =>
          intro _ u hu
          have hS₀H : (S₀ : Set G) ⊆ Hn := by
            intro s hs
            rcases Finset.mem_insert.mp hs with rfl | hs1
            · exact Hn.one_mem
            · rcases Finset.mem_insert.mp hs1 with rfl | hs2
              · change (if n + 2 = 0 then (1 : ZMod 2) else 0) = 0; simp
              · rcases Finset.mem_insert.mp hs2 with rfl | hs3
                · change (if n + 2 = 1 then (1 : ZMod 2) else 0) = 0; simp
                · rw [Finset.mem_singleton.mp hs3]
                  change (if n + 2 = 0 then (1 : ZMod 2) else 0) +
                    (if n + 2 = 1 then 1 else 0) = 0
                  simp
          rcases Finset.mem_union.mp hu with hu0 | huinv
          · exact hS₀H hu0
          · rcases Finset.mem_inv.mp huinv with ⟨v, hv, rfl⟩
            exact Hn.inv_mem (hS₀H hv)
        | succ m ih =>
          intro hmn u hu
          rcases Finset.mem_union.mp hu with hum | hupair
          · exact ih (by omega) hum
          · have hne_nm : n + 2 ≠ m + 2 := by omega
            rcases Finset.mem_insert.mp hupair with rfl | huinv
            · change (if n + 2 = m + 2 then (1 : ZMod 2) else 0) = 0
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_nm
            · rw [Finset.mem_singleton.mp huinv]
              apply Hn.inv_mem
              change (if n + 2 = m + 2 then (1 : ZMod 2) else 0) = 0
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_nm
      exact hrec n le_rfl
    have hgHn : g_seq n ∈ Hn := (Subgroup.closure_le Hn).mpr hsub hmem
    have h1 : Multiplicative.toAdd (g_seq n) (n + 2) = 1 := by simp [g_seq, e]
    exact one_ne_zero (h1.symm.trans hgHn)
  have hball_le : Group.wordBall (lfGenSet S₀ g_seq 1) 1 ⊆ insert (e 2) S₀ := by
    have hinv_self : ∀ x : G, x⁻¹ = x := fun x ↦ by
      apply Multiplicative.toAdd.injective
      funext k
      change -Multiplicative.toAdd x k = Multiplicative.toAdd x k
      exact ZMod.neg_eq_self_mod_two (Multiplicative.toAdd x k)
    have hgen_sub : lfGenSet S₀ g_seq 1 ⊆ insert (e 2) S₀ := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu0 | hupair
      · rcases Finset.mem_union.mp hu0 with hs | hsinv
        · exact Finset.mem_insert_of_mem hs
        · rcases Finset.mem_inv.mp hsinv with ⟨v, hv, rfl⟩
          rw [hinv_self v]; exact Finset.mem_insert_of_mem hv
      · rcases Finset.mem_insert.mp hupair with rfl | huinv
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp huinv, hinv_self]
          exact Finset.mem_insert_self _ _
    rw [Group.wordBall_one, Group.symmUnitFinset_def]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact Finset.mem_insert_of_mem (by simp [S₀])
    · rcases Finset.mem_union.mp hus with hs | hinv
      · exact hgen_sub hs
      · rcases Finset.mem_inv.mp hinv with ⟨v, hv, rfl⟩
        rw [hinv_self v]; exact hgen_sub hv
  have hcard_lt : (Group.wordBall (lfGenSet S₀ g_seq 1) 1).card < 2 ^ 1 * S₀.card := by
    have hc := (Finset.card_le_card hball_le).trans (Finset.card_insert_le (e 2) S₀)
    omega
  exact ⟨G, inferInstance, hInf, hLF, inferInstance, S₀, g_seq, by simp [S₀], hg_seq, hcard_lt⟩

/-- Claim 3.18: for all sufficiently large `n`,
`G_{n^2} = ⟨lfGenSet S₀ g_seq (n^2)⟩` contains an element of word length strictly greater than `n`.
-/
theorem claim_group_n_sq_diam_gt {G : Type*} [Group G] [DecidableEq G]
    (S₀ : Finset G) (h1S₀ : (1 : G) ∈ S₀) (g_seq : ℕ → G)
    (hg_seq : ∀ n : ℕ, g_seq n ∉ Subgroup.closure (lfGenSet S₀ g_seq n : Set G)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ z ∈ Subgroup.closure (lfGenSet S₀ g_seq (n ^ 2) : Set G),
        n < Group.wordLength (lfGenSet S₀ g_seq (n ^ 2) : Set G) z := by
  have hS₀_pos : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨1, h1S₀⟩
  obtain ⟨T₀, hT₀⟩ := poly_lt_two_pow 2 (3 + 2 * S₀.card)
  refine ⟨max 1 T₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnT : T₀ ≤ n := le_trans (le_max_right _ _) hn
  let Sn := lfGenSet S₀ g_seq (n ^ 2)
  have hcard_Sn : 1 + Sn.card ≤ (3 + 2 * S₀.card) * (n + 1) ^ 2 := by
    have h1 := card_lfGenSet_le S₀ g_seq (n ^ 2)
    nlinarith
  have hbase_lt : 1 + Sn.card < 2 ^ n := lt_of_le_of_lt hcard_Sn (hT₀ n hnT)
  have hball_ub : (Group.wordBall Sn n).card < 2 ^ (n ^ 2) := by
    have h1 := wordBall_card_le_pow Sn (lfGenSet_symm S₀ g_seq (n ^ 2)) n
    have h2 : (1 + Sn.card) ^ n < (2 ^ n) ^ n := Nat.pow_lt_pow_left hbase_lt (by omega)
    have h3 : (2 ^ n) ^ n = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
    omega
  have hball_lb : 2 ^ (n ^ 2) ≤ (Group.wordBall Sn (n ^ 2 + 1)).card := by
    have h := claim_balls_in_Gn_grow_exponentially S₀ g_seq hg_seq
      (r := n ^ 2 + 1) (n := n ^ 2) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at h
    nlinarith
  have hlt_cards : (Group.wordBall Sn n).card < (Group.wordBall Sn (n ^ 2 + 1)).card :=
    lt_of_lt_of_le hball_ub hball_lb
  have hnot_sub : ¬ Group.wordBall Sn (n ^ 2 + 1) ⊆ Group.wordBall Sn n :=
    fun hsub ↦ Nat.not_lt.mpr (Finset.card_le_card hsub) hlt_cards
  obtain ⟨z, hz_big, hz_not⟩ := Finset.not_subset.mp hnot_sub
  have hz_cl := (Group.mem_wordBall_iff.mp hz_big).1
  refine ⟨z, hz_cl, ?_⟩
  by_contra hle
  push Not at hle
  exact hz_not (Group.mem_wordBall_iff.mpr ⟨hz_cl, hle⟩)

private theorem exists_global_rightFixWitness {G A : Type*} [Group G] [TopologicalSpace A]
    (X : MulSubshift A G) (K : Finset G) :
    ∃ W : Finset G, IsRightFixWitness X K W := by
  classical
  let bad := K.filter (fun a ↦ a ∈ rightFixSubgroup X ∧ a ∉ fixSubgroup X)
  have hex : ∀ a ∈ bad, ∃ s : G, s⁻¹ * a * s ∉ rightFixSubgroup X := by
    intro a ha
    have ha_nf := (Finset.mem_filter.mp ha).2.2
    rw [mem_fixSubgroup_iff_forall_conj_mem_rightFixSubgroup] at ha_nf
    push Not at ha_nf
    exact ha_nf
  let W₀ : Finset G := bad.attach.image (fun a ↦ (hex a.1 a.2).choose)
  let W : Finset G := insert 1 (W₀ ∪ W₀⁻¹)
  refine ⟨W, isRightFixWitness_iff.mpr ⟨Finset.mem_insert_self 1 _, ?_, ?_⟩⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp [W]
    · rcases Finset.mem_union.mp hw' with hw0 | hwinv
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa using hw0)))
      · rcases Finset.mem_inv.mp hwinv with ⟨u, hu, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using hu))
  · intro a ha_rf haK ha_nf
    have ha_bad : a ∈ bad := Finset.mem_filter.mpr ⟨haK, ha_rf, ha_nf⟩
    refine ⟨(hex a ha_bad).choose, ?_, (hex a ha_bad).choose_spec⟩
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨a, ha_bad⟩, Finset.mem_attach _ _, rfl⟩))

private theorem isRightFixWitness_restrictSubshift {G A : Type*} [Group G]
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} {K W_R : Finset G} {H : Subgroup G}
    (hWR : IsRightFixWitness X K W_R) (hWH : (W_R : Set G) ⊆ H)
    (hfix : (fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X) :
    IsRightFixWitness (restrictSubshift X H)
      (liftFinsetSubgroup H K) (liftFinsetSubgroup H W_R) := by
  rcases isRightFixWitness_iff.mp hWR with ⟨h1W, hWs, hesc⟩
  refine isRightFixWitness_iff.mpr ⟨mem_liftFinsetSubgroup_iff.mpr h1W, ?_, ?_⟩
  · intro w hw
    exact mem_liftFinsetSubgroup_iff.mpr (hWs w.1 (mem_liftFinsetSubgroup_iff.mp hw))
  · intro a ha_rf haK ha_nf
    have ha_rfG : a.1 ∈ rightFixSubgroup X := by
      rw [mem_rightFixSubgroup_iff]
      intro x hx
      simpa [resH_apply] using mem_rightFixSubgroup_iff.mp ha_rf (resH H x)
        (mem_restrictSubshift_iff.mpr ⟨x, hx, rfl⟩)
    have ha_nfG : a.1 ∉ fixSubgroup X := by
      rw [← hfix]
      rintro ⟨h', hh', heq⟩
      exact ha_nf (H.subtype_injective heq ▸ hh')
    obtain ⟨s, hsW, hs_nrf⟩ := hesc a.1 ha_rfG (mem_liftFinsetSubgroup_iff.mp haK) ha_nfG
    refine ⟨⟨s, hWH hsW⟩, mem_liftFinsetSubgroup_iff.mpr hsW, fun hrfH ↦ hs_nrf ?_⟩
    rw [mem_rightFixSubgroup_iff]
    intro x hx
    simpa [resH_apply] using mem_rightFixSubgroup_iff.mp hrfH (resH H x)
      (mem_restrictSubshift_iff.mpr ⟨x, hx, rfl⟩)

private theorem map_wordBall_liftFinsetSubgroup {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    let H := Subgroup.closure (S : Set G)
    ∀ r : ℕ,
      (Group.wordBall (liftFinsetSubgroup H S) r).map (subgroupEmb H) = Group.wordBall S r := by
  intro H r
  have h1 : (Group.wordBall (liftFinsetSubgroup H S) 1).map (subgroupEmb H) =
      Group.wordBall S 1 := by
    rw [Group.wordBall_one, Group.wordBall_one, Group.symmUnitFinset_def, Group.symmUnitFinset_def]
    ext u
    constructor
    · intro hu
      rcases Finset.mem_map.mp hu with ⟨h, hh, rfl⟩
      rcases Finset.mem_insert.mp hh with rfl | hhs
      · exact Finset.mem_insert_self 1 _
      · rcases Finset.mem_union.mp hhs with hs | hinv
        · exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (mem_liftFinsetSubgroup_iff.mp hs))
        · rcases Finset.mem_inv.mp hinv with ⟨v, hv, rfl⟩
          exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (hS v.1 (mem_liftFinsetSubgroup_iff.mp hv)))
    · intro hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact Finset.mem_map.mpr ⟨1, Finset.mem_insert_self 1 _, rfl⟩
      · have hs : u ∈ S := by
          rcases Finset.mem_union.mp hus with hs | hinv
          · exact hs
          · rcases Finset.mem_inv.mp hinv with ⟨v, hv, rfl⟩
            exact hS v hv
        exact Finset.mem_map.mpr ⟨⟨u, Subgroup.subset_closure hs⟩,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_liftFinsetSubgroup_iff.mpr hs)),
          rfl⟩
  induction r with
  | zero =>
    ext u
    simp [Group.wordBall_zero, subgroupEmb]
  | succ r ih =>
    rw [Group.wordBall_add, Group.wordBall_add, ← ih, ← h1]
    ext u
    simp only [Finset.mem_map, Finset.mem_mul, subgroupEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rfl⟩

private theorem isSymmetricGeneratingSet_liftFinsetSubgroup {G : Type*} [Group G]
    (T : Finset G) (hTs : ∀ t ∈ T, t⁻¹ ∈ T) :
    let H := Subgroup.closure (T : Set G)
    Group.IsSymmetricGeneratingSet (liftFinsetSubgroup H T : Set H) := by
  intro H
  rw [Group.isSymmetricGeneratingSet_iff]
  refine ⟨Set.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, ?_⟩
  · have hs' : s⁻¹ ∈ liftFinsetSubgroup H T := hs
    exact mem_liftFinsetSubgroup_iff.mpr (by
      simpa using hTs s.1⁻¹ (mem_liftFinsetSubgroup_iff.mp hs'))
  · have hs' : s ∈ liftFinsetSubgroup H T := hs
    change s⁻¹ ∈ liftFinsetSubgroup H T
    exact mem_liftFinsetSubgroup_iff.mpr (hTs s.1 (mem_liftFinsetSubgroup_iff.mp hs'))
  · rw [eq_top_iff]
    intro h _
    have hgen_cl : ∀ (g : G) (hg : g ∈ H),
        (⟨g, hg⟩ : H) ∈ Subgroup.closure (liftFinsetSubgroup H T : Set H) := fun g hg ↦
      @Subgroup.closure_induction G _ (T : Set G)
        (fun x hx ↦ (⟨x, hx⟩ : H) ∈ Subgroup.closure (liftFinsetSubgroup H T : Set H))
        (fun x hx ↦ Subgroup.subset_closure (mem_liftFinsetSubgroup_iff.mpr hx))
        (Subgroup.one_mem _)
        (fun _ _ _ _ ih1 ih2 ↦ mul_mem ih1 ih2)
        (fun _ _ ih ↦ inv_mem ih) g hg
    exact hgen_cl h.1 h.2

private theorem groupFG_closure_finset {G : Type*} [Group G] (T : Finset G) :
    Group.FG ↥(Subgroup.closure (T : Set G)) := by
  classical
  let H : Subgroup G := Subgroup.closure (T : Set G)
  let U : Finset H := liftFinsetSubgroup H T
  refine Group.fg_iff.mpr ⟨(U : Set H), le_antisymm le_top fun h _ ↦ ?_, U.finite_toSet⟩
  have hgen_cl : ∀ (g : G) (hg : g ∈ H), (⟨g, hg⟩ : H) ∈ Subgroup.closure (U : Set H) := fun g hg ↦
    @Subgroup.closure_induction G _ (T : Set G)
      (fun x hx ↦ (⟨x, hx⟩ : H) ∈ Subgroup.closure (U : Set H))
      (fun x hx ↦ Subgroup.subset_closure (mem_liftFinsetSubgroup_iff.mpr hx))
      (Subgroup.one_mem _)
      (fun _ _ _ _ ih1 ih2 ↦ mul_mem ih1 ih2)
      (fun _ _ ih ↦ inv_mem ih) g hg
  exact hgen_cl h.1 h.2

/-- Locally finite marker proposition: every
nonempty strongly irreducible subshift on an infinite locally finite group `G` is markable. -/
theorem thm_markers_locally_finite {G A : Type*} [Group G] [Infinite G]
    (hLF : TauCeti.Group.IsLocallyFinite G)
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hne : (X : Set (G → A)).Nonempty) (hSI : IsStronglyIrreducible X) :
    IsMarkable X := by
  classical
  by_cases hsub : (X : Set (G → A)).Subsingleton
  · exact isMarkable_of_subsingleton hne hsub
  have hnt : IsNonTrivialSubshift X := by
    rw [Set.not_subsingleton_iff] at hsub
    rcases hsub with ⟨x₁, hx₁, x₂, hx₂, hne12⟩
    exact isNonTrivialSubshift_iff.mpr ⟨x₁, hx₁, x₂, hx₂, hne12⟩
  obtain ⟨K₀, hSI₀⟩ := isStronglyIrreducible_iff.mp hSI
  let K : Finset G := insert 1 (K₀ ∪ K₀⁻¹)
  have hSIK : IsStronglyIrreducibleWith X K :=
    hSI₀.mono (fun u hu ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
  have hKs : ∀ u ∈ K, u⁻¹ ∈ K := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp [K]
    · rcases Finset.mem_union.mp hu' with hu0 | huinv
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa)))
      · rcases Finset.mem_inv.mp huinv with ⟨v, hv, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using hv))
  obtain ⟨W_R, hWR⟩ := exists_global_rightFixWitness X K
  let Wit := fixWitnessFinset X K
  rw [isMarkable_iff]
  intro Y
  let S₀ : Finset G := Y ∪ K ∪ Wit ∪ W_R
  have h1S₀ : (1 : G) ∈ S₀ :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_self 1 _)))
  have hS₀_pos : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨1, h1S₀⟩
  have hex_not_closure : ∀ T : Finset G, ∃ g : G, g ∉ Subgroup.closure (T : Set G) := by
    intro T
    have hfin : Finite ↥(Subgroup.closure (T : Set G)) :=
      (TauCeti.Group.isLocallyFinite_iff_forall_fg.mp hLF) _ (groupFG_closure_finset T)
    let _ : Fintype ↥(Subgroup.closure (T : Set G)) := Fintype.ofFinite _
    let Tf : Finset G := (Finset.univ : Finset ↥(Subgroup.closure (T : Set G))).map
      (subgroupEmb _)
    obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset Tf
    exact ⟨g, fun hmem ↦ hg (Finset.mem_map.mpr ⟨⟨g, hmem⟩, Finset.mem_univ _, rfl⟩)⟩
  let stepPair : ℕ → Finset G × G :=
    Nat.rec
      (let T0 := S₀ ∪ S₀⁻¹; (T0, (hex_not_closure T0).choose))
      (fun _ prev ↦
        let Tn := prev.1 ∪ {prev.2, prev.2⁻¹}
        (Tn, (hex_not_closure Tn).choose))
  let g_seq : ℕ → G := fun n ↦ (stepPair n).2
  have hgen_eq : ∀ n : ℕ, lfGenSet S₀ g_seq n = (stepPair n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [lfGenSet, stepPair]
      rw [ih]
  have hg_seq : ∀ n : ℕ, g_seq n ∉ Subgroup.closure (lfGenSet S₀ g_seq n : Set G) := by
    intro n
    rw [hgen_eq n]
    cases n with
    | zero => exact (hex_not_closure (S₀ ∪ S₀⁻¹)).choose_spec
    | succ n => exact (hex_not_closure _).choose_spec
  obtain ⟨n_diam, hn_diam⟩ := claim_group_n_sq_diam_gt S₀ h1S₀ g_seq hg_seq
  let C₀ : ℕ := markerConst A (K ∪ W_R)
  let D₀ : ℕ := markerDivisor (K ∪ W_R)
  have h1KW : (1 : G) ∈ K ∪ W_R := Finset.mem_union_left _ (Finset.mem_insert_self 1 _)
  have hKW_pos : 1 ≤ (K ∪ W_R).card := Finset.card_pos.mpr ⟨1, h1KW⟩
  have hA_pos : 1 ≤ Nat.card A := by
    obtain ⟨x₀, _⟩ := hne
    have : Nonempty A := ⟨x₀ 1⟩
    exact Nat.succ_le_of_lt Nat.card_pos
  have hC₀_pos : 1 ≤ C₀ := by
    dsimp [C₀]; rw [markerConst_def]
    exact Nat.one_le_pow _ _ hA_pos
  have hD₀_pos : 1 ≤ D₀ := by
    dsimp [D₀]; rw [markerDivisor_def]
    have h1 : 0 < (K ∪ W_R).card ^ 16 := Nat.one_le_pow _ _ hKW_pos
    exact Nat.mul_pos (Nat.mul_pos (by omega) h1) (by omega)
  have hDC_lt : D₀ * C₀ ≤ 2 ^ (D₀ * C₀) := le_of_lt (D₀ * C₀).lt_two_pow_self
  let L : ℕ := D₀ * C₀
  obtain ⟨N_base, hN_base⟩ := poly_lt_two_pow 2 (3 + 2 * S₀.card + 2 * 39 ^ 2)
  obtain ⟨U_exp, hU_exp⟩ := poly_lt_two_pow 2 (38 * (9 + L) ^ 2)
  let n : ℕ := max (max 8 n_diam) (max N_base (8 + L + U_exp))
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_d : n_diam ≤ 38 * n + 1 := by
    have : n_diam ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hn_base : N_base ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_u : 8 + L + U_exp ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  let idx : ℕ := (38 * n + 1) ^ 2
  let Sn : Finset G := lfGenSet S₀ g_seq idx
  let Hn : Subgroup G := Subgroup.closure (Sn : Set G)
  let SHn : Finset Hn := liftFinsetSubgroup Hn Sn
  have hSHn_symm : Group.IsSymmetricGeneratingSet (SHn : Set Hn) :=
    isSymmetricGeneratingSet_liftFinsetSubgroup Sn (lfGenSet_symm S₀ g_seq idx)
  have hS₀_Hn : (S₀ : Set G) ⊆ Hn := fun u hu ↦
    Subgroup.subset_closure (lfGenSet_mono S₀ g_seq (Nat.zero_le idx)
      (subset_lfGenSet_zero S₀ g_seq hu))
  have hKHn_sub : (K : Set G) ⊆ Hn := fun u hu ↦
    hS₀_Hn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
  have hWit_sub : (Wit : Set G) ⊆ Hn := fun u hu ↦
    hS₀_Hn (Finset.mem_union_left _ (Finset.mem_union_right _ hu))
  have hWR_sub : (W_R : Set G) ⊆ Hn := fun u hu ↦ hS₀_Hn (Finset.mem_union_right _ hu)
  have hY_sub : (Y : Set G) ⊆ Hn := fun u hu ↦
    hS₀_Hn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  have hfix_Hn : (fixSubgroup (restrictSubshift X Hn)).map Hn.subtype = fixSubgroup X :=
    map_fixSubgroup_restrictSubshift_eq_of_witness hnt hSIK hKHn_sub hWit_sub
  let KHn : Finset Hn := liftFinsetSubgroup Hn K
  let WRHn : Finset Hn := liftFinsetSubgroup Hn W_R
  have hnt_Hn : IsNonTrivialSubshift (restrictSubshift X Hn) :=
    isNonTrivialSubshift_restrictSubshift hnt Hn
  have hSI_Hn : IsStronglyIrreducibleWith (restrictSubshift X Hn) KHn :=
    prop_basic_SI_one hSIK hKHn_sub
  have hKs_Hn : ∀ u ∈ KHn, u⁻¹ ∈ KHn := fun u hu ↦
    mem_liftFinsetSubgroup_iff.mpr (hKs u.1 (mem_liftFinsetSubgroup_iff.mp hu))
  have hWR_Hn : IsRightFixWitness (restrictSubshift X Hn) KHn WRHn :=
    isRightFixWitness_restrictSubshift hWR hWR_sub hfix_Hn
  have hMK_Hn : KHn ∪ WRHn ⊆ Group.wordBall SHn 1 := by
    intro u hu
    have huSn : u.1 ∈ Sn := by
      rcases Finset.mem_union.mp hu with huK | huW
      · exact lfGenSet_mono S₀ g_seq (Nat.zero_le idx) (subset_lfGenSet_zero S₀ g_seq
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_liftFinsetSubgroup_iff.mp huK)))))
      · exact lfGenSet_mono S₀ g_seq (Nat.zero_le idx) (subset_lfGenSet_zero S₀ g_seq
          (Finset.mem_union_right _ (mem_liftFinsetSubgroup_iff.mp huW)))
    exact mem_wordBall_one_of_mem (mem_liftFinsetSubgroup_iff.mpr huSn)
  have hcard_KW : (KHn ∪ WRHn).card = (K ∪ W_R).card := by
    have hmap : (KHn ∪ WRHn).map (subgroupEmb Hn) = K ∪ W_R := by
      ext g
      simp only [Finset.mem_map, Finset.mem_union, subgroupEmb_apply, KHn, WRHn,
        mem_liftFinsetSubgroup_iff]
      constructor
      · rintro ⟨_, hh, heq⟩; exact heq ▸ hh
      · intro hg
        have hgH : g ∈ Hn := by
          rcases hg with hgK | hgW
          · exact hKHn_sub hgK
          · exact hWR_sub hgW
        exact ⟨⟨g, hgH⟩, hg, rfl⟩
    rw [← hmap, Finset.card_map]
  have hdiam_Hn : ∃ z : Hn, 38 * n < Group.wordLength (SHn : Set Hn) z := by
    obtain ⟨zG, hzG_cl, hzG_gt⟩ := hn_diam (38 * n + 1) hn_d
    refine ⟨⟨zG, hzG_cl⟩, ?_⟩
    by_contra hle
    push Not at hle
    have hmemH : (⟨zG, hzG_cl⟩ : Hn) ∈ Group.wordBall SHn (38 * n) :=
      Group.mem_wordBall_iff.mpr ⟨hSHn_symm.closure_eq_top ▸ Subgroup.mem_top _, hle⟩
    have hmemG : zG ∈ Group.wordBall Sn (38 * n) := by
      rw [← map_wordBall_liftFinsetSubgroup Sn (lfGenSet_symm S₀ g_seq idx)]
      exact Finset.mem_map.mpr ⟨⟨zG, hzG_cl⟩, hmemH, rfl⟩
    have hlenG := (Group.mem_wordBall_iff.mp hmemG).2
    dsimp [Sn, idx] at hlenG
    omega
  have hcnt_Hn : (Group.wordBall SHn (38 * n)).card *
      (markerConst A (KHn ∪ WRHn)) ^
        ((Group.wordBall SHn (n - 7 * 1)).card / markerDivisor (KHn ∪ WRHn)) <
    (markerConst A (KHn ∪ WRHn) + 1) ^
      ((Group.wordBall SHn (n - 7 * 1)).card / markerDivisor (KHn ∪ WRHn)) := by
    have hC_eq : markerConst A (KHn ∪ WRHn) = C₀ := by
      dsimp [C₀]; rw [markerConst_def, markerConst_def, hcard_KW]
    have hD_eq : markerDivisor (KHn ∪ WRHn) = D₀ := by
      dsimp [D₀]; rw [markerDivisor_def, markerDivisor_def, hcard_KW]
    rw [hC_eq, hD_eq]
    have hcard_38 : (Group.wordBall SHn (38 * n)).card = (Group.wordBall Sn (38 * n)).card := by
      rw [← map_wordBall_liftFinsetSubgroup Sn (lfGenSet_symm S₀ g_seq idx), Finset.card_map]
    have hcard_n7 : (Group.wordBall SHn (n - 7 * 1)).card = (Group.wordBall Sn (n - 7)).card := by
      simp only [mul_one]
      rw [← map_wordBall_liftFinsetSubgroup Sn (lfGenSet_symm S₀ g_seq idx), Finset.card_map]
    rw [hcard_38, hcard_n7]
    let m : ℕ := (Group.wordBall Sn (n - 7)).card / D₀
    let t : ℕ := m / C₀
    let u : ℕ := n - 8 - L
    have hu_ge : U_exp ≤ u := by omega
    have hn_eq_u : n = u + 8 + L := by omega
    have hb_lb : L * 2 ^ u ≤ (Group.wordBall Sn (n - 7)).card := by
      have hidx_ge : n ≤ idx := by dsimp [idx]; nlinarith
      have hgrow := claim_balls_in_Gn_grow_exponentially S₀ g_seq hg_seq
        (r := n - 7) (n := idx) (by omega) (by omega)
      have hpow_split : n - 7 - 1 = L + u := by omega
      calc L * 2 ^ u ≤ 2 ^ L * 2 ^ u := Nat.mul_le_mul_right _ hDC_lt
        _ = 2 ^ (n - 7 - 1) * 1 := by rw [← pow_add, ← hpow_split, mul_one]
        _ ≤ 2 ^ (n - 7 - 1) * S₀.card := Nat.mul_le_mul_left _ hS₀_pos
        _ ≤ (Group.wordBall Sn (n - 7)).card := hgrow
    have ht_ge : 2 ^ u ≤ t := by
      have ht_eq : t = (Group.wordBall Sn (n - 7)).card / L := Nat.div_div_eq_div_mul _ D₀ C₀
      rw [ht_eq]
      have hL_pos : 0 < L := Nat.mul_pos hD₀_pos hC₀_pos
      exact (Nat.le_div_iff_mul_le hL_pos).mpr (by rw [mul_comm]; exact hb_lb)
    have hSn_ub : 1 + Sn.card < 2 ^ n := by
      have h1 := card_lfGenSet_le S₀ g_seq idx
      have h2 : 1 + Sn.card ≤ (3 + 2 * S₀.card + 2 * 39 ^ 2) * (n + 1) ^ 2 := by
        dsimp [Sn, idx] at h1 ⊢
        nlinarith
      exact lt_of_le_of_lt h2 (hN_base n hn_base)
    have hball38_ub : (Group.wordBall Sn (38 * n)).card < 2 ^ (38 * n ^ 2) := by
      have h1 := wordBall_card_le_pow Sn (lfGenSet_symm S₀ g_seq idx) (38 * n)
      have h2 : (1 + Sn.card) ^ (38 * n) < (2 ^ n) ^ (38 * n) :=
        Nat.pow_lt_pow_left hSn_ub (by omega)
      have h3 : (2 ^ n) ^ (38 * n) = 2 ^ (38 * n ^ 2) := by
        rw [← pow_mul]
        congr 1; ring
      omega
    have hexp_lt : 38 * n ^ 2 < 2 ^ u := by
      have hn_le_lin : n ≤ (9 + L) * (u + 1) := by rw [hn_eq_u]; nlinarith
      have h1 : 38 * n ^ 2 ≤ 38 * (9 + L) ^ 2 * (u + 1) ^ 2 := by
        calc 38 * n ^ 2 ≤ 38 * ((9 + L) * (u + 1)) ^ 2 :=
              Nat.mul_le_mul_left 38 (Nat.pow_le_pow_left hn_le_lin 2)
          _ = 38 * (9 + L) ^ 2 * (u + 1) ^ 2 := by ring
      exact lt_of_le_of_lt h1 (hU_exp u hu_ge)
    have hball38_lt_t : (Group.wordBall Sn (38 * n)).card < 2 ^ t := by
      have hpow_mono : 2 ^ (38 * n ^ 2) ≤ 2 ^ t :=
        Nat.pow_le_pow_right (by omega) (le_trans (le_of_lt hexp_lt) ht_ge)
      exact lt_of_lt_of_le hball38_ub hpow_mono
    have hexp_dom : 2 ^ t * C₀ ^ m ≤ (C₀ + 1) ^ m :=
      two_pow_mul_pow_le_succ_pow hC₀_pos (Nat.mul_div_le m C₀)
    have hC₀m_pos : 0 < C₀ ^ m := by positivity
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hball38_lt_t hC₀m_pos) hexp_dom
  obtain ⟨p_raw, hp_raw⟩ := prop_non_overlapping_multiuso SHn hSHn_symm
    (restrictSubshift X Hn) KHn WRHn hnt_Hn hSI_Hn hKs_Hn hWR_Hn hMK_Hn
    (by omega) (by omega) hdiam_Hn hcnt_Hn
  let YHn : Finset Hn := liftFinsetSubgroup Hn Y
  have hYHn_map : YHn.map (subgroupEmb Hn) = Y := by
    ext g
    simp only [Finset.mem_map, subgroupEmb_apply, YHn, mem_liftFinsetSubgroup_iff]
    exact ⟨fun ⟨_, hh, heq⟩ ↦ heq ▸ hh, fun hg ↦ ⟨⟨g, hY_sub hg⟩, hg, rfl⟩⟩
  have hYHn_sub : YHn ⊆ Group.wordBall SHn n := by
    intro u hu
    have huSn : u.1 ∈ Sn := lfGenSet_mono S₀ g_seq (Nat.zero_le idx)
      (subset_lfGenSet_zero S₀ g_seq (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (mem_liftFinsetSubgroup_iff.mp hu)))))
    exact Group.wordBall_mono (by omega)
      (mem_wordBall_one_of_mem (mem_liftFinsetSubgroup_iff.mpr huSn))
  obtain ⟨y_ext, hy_ext, hp_res⟩ := mem_lang_iff.mp (isMarker_iff.mp hp_raw).2.1
  let WHn : Finset Hn := Group.wordBall SHn (37 * n)
  let q_Hn : finsetSdiff WHn YHn → A := res (finsetSdiff WHn YHn) y_ext
  have hq_Hn : IsMarker (restrictSubshift X Hn) YHn WHn q_Hn :=
    obs_markers_can_be_completed hp_raw hYHn_sub (res_mem_lang hy_ext _) (by
      rw [patSub_res, hp_res])
  have hex_G : ∃ q_G, IsMarker X (YHn.map (subgroupEmb Hn)) (WHn.map (subgroupEmb Hn)) q_G :=
    ⟨_, (obs_markers_recovered_from_restrictSubshift X Hn hfix_Hn YHn WHn q_Hn).mp hq_Hn⟩
  rw [hYHn_map] at hex_G
  exact ⟨WHn.map (subgroupEmb Hn), hex_G⟩

/-- **Main Marker Theorem** (Main Theorem E): every nonempty strongly
irreducible subshift `X` over a finite discrete alphabet `A` on an arbitrary infinite group `G` is
markable. -/
theorem thm_markers {G A : Type*} [Group G] [Infinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hne : (X : Set (G → A)).Nonempty) (hSI : IsStronglyIrreducible X) :
    IsMarkable X := by
  classical
  by_cases hsub : (X : Set (G → A)).Subsingleton
  · exact isMarkable_of_subsingleton hne hsub
  by_cases hLF : TauCeti.Group.IsLocallyFinite G
  · exact thm_markers_locally_finite hLF X hne hSI
  have hnt : IsNonTrivialSubshift X := by
    rw [Set.not_subsingleton_iff] at hsub
    rcases hsub with ⟨x₁, hx₁, x₂, hx₂, hne12⟩
    exact isNonTrivialSubshift_iff.mpr ⟨x₁, hx₁, x₂, hx₂, hne12⟩
  rw [TauCeti.Group.isLocallyFinite_iff_forall_fg] at hLF
  push Not at hLF
  obtain ⟨H₀, hH₀_fg, _⟩ := hLF
  obtain ⟨S₀_set, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp hH₀_fg
  let S₀_sub : Finset H₀ := hS₀_fin.toFinset
  obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
  let Wit := fixWitnessFinset X K
  rw [isMarkable_iff]
  intro Y
  let S₀ : Finset G := S₀_sub.map (subgroupEmb H₀)
  let T₀ : Finset G := Y ∪ K ∪ Wit ∪ S₀
  let T : Finset G := insert 1 (T₀ ∪ T₀⁻¹)
  have hTs : ∀ t ∈ T, t⁻¹ ∈ T := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · simp [T]
    · rcases Finset.mem_union.mp ht' with ht0 | htinv
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa using ht0)))
      · rcases Finset.mem_inv.mp htinv with ⟨u, hu, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using hu))
  let H' : Subgroup G := Subgroup.closure (T : Set G)
  have hT₀_sub : (T₀ : Set G) ⊆ H' := fun u hu ↦
    Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
  have hH₀_le : H₀ ≤ H' := by
    intro g hg
    let z₀ : H₀ := ⟨g, hg⟩
    have hz₀_top : z₀ ∈ Subgroup.closure S₀_set := hS₀_gen ▸ Subgroup.mem_top z₀
    exact @Subgroup.closure_induction H₀ _ S₀_set (fun z _ ↦ z.1 ∈ H')
      (fun x hx ↦ hT₀_sub (Finset.mem_union_right _
        (Finset.mem_map_of_mem (subgroupEmb H₀) ((Set.Finite.mem_toFinset hS₀_fin).mpr hx))))
      H'.one_mem (fun _ _ _ _ ih1 ih2 ↦ H'.mul_mem ih1 ih2)
      (fun _ _ ih ↦ H'.inv_mem ih) z₀ hz₀_top
  have _ : Infinite ↥H' := Infinite.of_injective (Subgroup.inclusion hH₀_le)
    (Subgroup.inclusion_injective hH₀_le)
  let SH' : Finset H' := liftFinsetSubgroup H' T
  have hSH'_symm : Group.IsSymmetricGeneratingSet (SH' : Set H') :=
    isSymmetricGeneratingSet_liftFinsetSubgroup T hTs
  have hKH' : (K : Set G) ⊆ H' := fun u hu ↦
    hT₀_sub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
  have hWitH' : (Wit : Set G) ⊆ H' := fun u hu ↦
    hT₀_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hu))
  have hYH' : (Y : Set G) ⊆ H' := fun u hu ↦
    hT₀_sub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  have hSI_H' : IsStronglyIrreducible (restrictSubshift X H') :=
    isStronglyIrreducible_iff.mpr ⟨liftFinsetSubgroup H' K, prop_basic_SI_one hSIK hKH'⟩
  have hne_H' : (restrictSubshift X H' : Set (H' → A)).Nonempty :=
    (isNonTrivialSubshift_restrictSubshift hnt H').nonempty
  obtain ⟨R₀, hR₀⟩ := thm_markers_for_G_fg SH' hSH'_symm (restrictSubshift X H') hne_H' hSI_H'
  let r : ℕ := max 1 R₀
  obtain ⟨p_raw, hp_raw⟩ := hR₀ r (le_max_right _ _)
  let YH' : Finset H' := liftFinsetSubgroup H' Y
  have hYH'_map : YH'.map (subgroupEmb H') = Y := by
    ext g
    simp only [Finset.mem_map, subgroupEmb_apply, YH', mem_liftFinsetSubgroup_iff]
    exact ⟨fun ⟨_, hh, heq⟩ ↦ heq ▸ hh, fun hg ↦ ⟨⟨g, hYH' hg⟩, hg, rfl⟩⟩
  have hYH'_sub : YH' ⊆ Group.wordBall SH' r := by
    intro u hu
    have huT : u.1 ∈ T := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_liftFinsetSubgroup_iff.mp hu)))))
    exact Group.wordBall_mono (le_max_left _ _)
      (mem_wordBall_one_of_mem (mem_liftFinsetSubgroup_iff.mpr huT))
  obtain ⟨y_ext, hy_ext, hp_res⟩ := mem_lang_iff.mp (isMarker_iff.mp hp_raw).2.1
  let WH' : Finset H' := Group.wordBall SH' (37 * r)
  let q_H' : finsetSdiff WH' YH' → A := res (finsetSdiff WH' YH') y_ext
  have hq_H' : IsMarker (restrictSubshift X H') YH' WH' q_H' :=
    obs_markers_can_be_completed hp_raw hYH'_sub (res_mem_lang hy_ext _) (by
      rw [patSub_res, hp_res])
  have hex_G : ∃ q_G, IsMarker X (YH'.map (subgroupEmb H')) (WH'.map (subgroupEmb H')) q_G :=
    ⟨_, (obs_markers_recovered_of_witness hnt hSIK hKH' hWitH' YH' WH' q_H').mp hq_H'⟩
  rw [hYH'_map] at hex_G
  exact ⟨WH'.map (subgroupEmb H'), hex_G⟩

end LocallyFiniteAndMain

end Papers.arxiv_2501_14463
end
