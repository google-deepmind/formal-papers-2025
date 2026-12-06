module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim L. Alderson, "When Arcs Extend
   Uniquely: A Higher-Dimensional Generalization of Barlotti's Result", arXiv:2511.06193,
   https://arxiv.org/abs/2511.06193, DOI: https://doi.org/10.1007/s10623-026-01807-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Design.ProjectiveArc.Quotient

import PaperLib.Combinatorics.Design.ProjectiveArc.BallBlokhuisMazzocca
import PaperLib.Combinatorics.Design.ProjectiveArc.Barlotti
import PaperLib.Combinatorics.Design.ProjectiveArc.Denniston
import PaperLib.Combinatorics.Design.ProjectiveArc.PlanarIncidence
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Quotient Geometries, Maximal Planar Arcs, and Long-Arc Structure

Formalizes the geometric preliminaries, planar maximal-arc bounds, and higher-dimensional long-arc
rigidity results of Tim L. Alderson, *"When Arcs Extend Uniquely: A Higher-Dimensional
Generalization of Barlotti's Result"* (`arXiv:2511.06193v1`, lines 65–145):

* `Papers.arxiv_2511_06193.quotientSubspaceOrderIso`,
  `Papers.arxiv_2511_06193.finrank_quotientSubspaceOrderIso_symm`,
  `Papers.arxiv_2511_06193.isProjectiveHyperplane_quotientSubspaceOrderIso_symm_iff`,
  `Papers.arxiv_2511_06193.mem_quotientSubspace_iff_le`,
  `Papers.arxiv_2511_06193.linearProjection_mem_iff_mem_quotientSubspaceOrderIso_symm`:
  quotient flat lattice and incidence correspondence for `ℙ F (V ⧸ Λ.submodule)`.
* `Papers.arxiv_2511_06193.eq_one_maximal_multiArc_bound`,
  `Papers.arxiv_2511_06193.eq_one_maximal_arc_bound`,
  `Papers.arxiv_2511_06193.exists_complete_arc_and_le_maxProjectiveArcSize`:
  Equation (1) and existence of complete arcs (`k + s ≤ maxProjectiveArcSize F k s`).
* `Papers.arxiv_2511_06193.lem_barlotti_3d_one`,
  `Papers.arxiv_2511_06193.lem_barlotti_3d_two`,
  `Papers.arxiv_2511_06193.lem_barlotti_3d_three`,
  `Papers.arxiv_2511_06193.lem_barlotti_3d_not_dvd`,
  `Papers.arxiv_2511_06193.lem_barlotti_extension_dim_three`: Lemma 1 (items 1–3) and Lemma 2.
* `Papers.arxiv_2511_06193.lem_long_implies_projective_and_cap`,
  `Papers.arxiv_2511_06193.evalSubspace_le_finrank_of_isProjectiveMultiArc_of_gt`,
  `Papers.arxiv_2511_06193.finrank_span_eq_ncard_of_subset_of_isProjectiveArc_of_gt`,
  `Papers.arxiv_2511_06193.isProjectiveArc_quotient_of_gt`,
  `Papers.arxiv_2511_06193.exists_non_cap_arc_at_threshold_zmod_three`:
  Lemma 3, flat rigidity, general linear position, quotient projection, and `ZMod 3` sharpness.
-/

public section

namespace Papers.arxiv_2511_06193

open scoped LinearAlgebra.Projectivization
open Projectivization PaperLib.Projectivization

section QuotientGeometry

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Order isomorphism between flats `M` of `ℙ F V` containing `Λ` and flats of the quotient
projective geometry `ℙ F (V ⧸ Λ.submodule)`. -/
def quotientSubspaceOrderIso (Λ : Projectivization.Subspace F V) :
    {M : Projectivization.Subspace F V // Λ ≤ M} ≃o
      Projectivization.Subspace F (V ⧸ Λ.submodule) where
  toFun M := (M.1.submodule.map Λ.submodule.mkQ).projectivization
  invFun N := ⟨(N.submodule.comap Λ.submodule.mkQ).projectivization,
    Projectivization.Subspace.submodule.map_rel_iff.mp <| by
      change Λ.submodule ≤ ((N.submodule.comap Λ.submodule.mkQ).projectivization).submodule
      rw [Projectivization.Subspace.submodule.apply_symm_apply]
      intro x hx
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact N.submodule.zero_mem⟩
  left_inv M := by
    apply Subtype.ext; apply Projectivization.Subspace.submodule.injective
    change ((M.1.submodule.map Λ.submodule.mkQ).projectivization.submodule.comap
      Λ.submodule.mkQ).projectivization.submodule = M.1.submodule
    rw [Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply, Submodule.comap_map_eq,
      Λ.submodule.ker_mkQ, sup_eq_left.mpr (Projectivization.Subspace.submodule.monotone M.2)]
  right_inv N := by
    apply Projectivization.Subspace.submodule.injective
    change ((N.submodule.comap Λ.submodule.mkQ).projectivization.submodule.map
      Λ.submodule.mkQ).projectivization.submodule = N.submodule
    rw [Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply]
    exact Submodule.map_comap_eq_self
      (by rw [LinearMap.range_eq_top.mpr Λ.submodule.mkQ_surjective]; exact le_top)
  map_rel_iff' {M₁ M₂} := by
    change (M₁.1.submodule.map Λ.submodule.mkQ).projectivization ≤
      (M₂.1.submodule.map Λ.submodule.mkQ).projectivization ↔ M₁ ≤ M₂
    rw [← Projectivization.Subspace.submodule.map_rel_iff,
      Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply]
    exact ((Submodule.quotPointEquiv Λ.submodule).map_rel_iff
      (a := ⟨M₁.1.submodule, Projectivization.Subspace.submodule.monotone M₁.2⟩)
      (b := ⟨M₂.1.submodule, Projectivization.Subspace.submodule.monotone M₂.2⟩)).trans
      (Projectivization.Subspace.submodule.map_rel_iff (a := M₁.1) (b := M₂.1))

theorem quotientSubspaceOrderIso_def (Λ : Projectivization.Subspace F V)
    (M : {M : Projectivization.Subspace F V // Λ ≤ M}) :
    quotientSubspaceOrderIso Λ M = (M.1.submodule.map Λ.submodule.mkQ).projectivization := by rfl

@[simp, grind =]
theorem submodule_quotientSubspaceOrderIso_apply (Λ : Projectivization.Subspace F V)
    (M : {M : Projectivization.Subspace F V // Λ ≤ M}) :
    (quotientSubspaceOrderIso Λ M).submodule = M.1.submodule.map Λ.submodule.mkQ :=
  Projectivization.Subspace.submodule.apply_symm_apply _

@[simp, grind =]
theorem submodule_quotientSubspaceOrderIso_symm_apply (Λ : Projectivization.Subspace F V)
    (N : Projectivization.Subspace F (V ⧸ Λ.submodule)) :
    (((quotientSubspaceOrderIso Λ).symm N).1).submodule = N.submodule.comap Λ.submodule.mkQ :=
  Projectivization.Subspace.submodule.apply_symm_apply _

/-- Lifting a quotient flat `N` of rank `d` along `Λ` produces a flat of rank `d + rank Λ`. -/
theorem finrank_quotientSubspaceOrderIso_symm [FiniteDimensional F V]
    (Λ : Projectivization.Subspace F V) (N : Projectivization.Subspace F (V ⧸ Λ.submodule)) :
    Module.finrank F (((quotientSubspaceOrderIso Λ).symm N).1).submodule =
      Module.finrank F N.submodule + Module.finrank F Λ.submodule := by
  set M := (quotientSubspaceOrderIso Λ).symm N
  have hΛM : Λ.submodule ≤ M.1.submodule := Projectivization.Subspace.submodule.monotone M.2
  have hmap : M.1.submodule.map Λ.submodule.mkQ = N.submodule := by
    rw [← submodule_quotientSubspaceOrderIso_apply Λ M,
      (quotientSubspaceOrderIso Λ).apply_symm_apply]
  have hfm := Submodule.finrank_map_mkQ_eq hΛM; have hle := Submodule.finrank_mono hΛM
  rw [hmap] at hfm; omega

/-- Hyperplanes in `ℙ F (V ⧸ Λ.submodule)` correspond under `quotientSubspaceOrderIso` to
hyperplanes of `ℙ F V` containing `Λ`. -/
theorem isProjectiveHyperplane_quotientSubspaceOrderIso_symm_iff [FiniteDimensional F V]
    (Λ : Projectivization.Subspace F V) (N : Projectivization.Subspace F (V ⧸ Λ.submodule)) :
    IsProjectiveHyperplane ((quotientSubspaceOrderIso Λ).symm N).1 ↔ IsProjectiveHyperplane N := by
  rw [isProjectiveHyperplane_iff, isProjectiveHyperplane_iff, finrank_quotientSubspaceOrderIso_symm]
  have hq := Λ.submodule.finrank_quotient_add_finrank; omega

/-- Incidence in the quotient geometry `ℙ F (V ⧸ Λ.submodule)` corresponds to containment of the
associated flats containing `Λ` in `ℙ F V`. -/
theorem mem_quotientSubspace_iff_le (Λ : Projectivization.Subspace F V)
    (Q : ℙ F (V ⧸ Λ.submodule)) (N : Projectivization.Subspace F (V ⧸ Λ.submodule)) :
    Q ∈ N ↔ ((quotientSubspaceOrderIso Λ).symm (Projectivization.Subspace.span {Q})).1 ≤
      ((quotientSubspaceOrderIso Λ).symm N).1 := by
  change Q ∈ (N : Set _) ↔ _
  rw [← Set.singleton_subset_iff, ← Projectivization.Subspace.span_le_subspace_iff]
  exact ((quotientSubspaceOrderIso Λ).symm.map_rel_iff).symm

/-- For `x ∉ Λ`, `linearProjection Λ.submodule.mkQ x` lies in a quotient flat `N` iff `x` lies in
the lifted flat `((quotientSubspaceOrderIso Λ).symm N).1`. -/
theorem linearProjection_mem_iff_mem_quotientSubspaceOrderIso_symm [FiniteDimensional F V]
    {Λ : Projectivization.Subspace F V} (hΛ : Module.finrank F Λ.submodule < Module.finrank F V)
    {x : ℙ F V} (hx : x ∉ Λ) (N : Projectivization.Subspace F (V ⧸ Λ.submodule)) :
    have : Nonempty (ℙ F (V ⧸ Λ.submodule)) := nonempty_quotient_projectivization hΛ
    linearProjection Λ.submodule.mkQ x ∈ N ↔ x ∈ ((quotientSubspaceOrderIso Λ).symm N).1 := by
  intro _
  have hnz : Λ.submodule.mkQ x.rep ≠ 0 := fun h0 ↦ hx <| by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Projectivization.Subspace.mem_submodule_iff Λ x.rep_ne_zero, x.mk_rep] at h0
  have hproj : linearProjection Λ.submodule.mkQ x = mk F (Λ.submodule.mkQ x.rep) hnz := by
    conv_lhs => rw [← x.mk_rep]
    exact linearProjection_mk Λ.submodule.mkQ x.rep_ne_zero hnz
  rw [hproj, ← Projectivization.Subspace.mem_submodule_iff N hnz, ← Submodule.mem_comap,
    ← submodule_quotientSubspaceOrderIso_symm_apply,
    Projectivization.Subspace.mem_submodule_iff _ x.rep_ne_zero, x.mk_rep]

end QuotientGeometry

section MaximalArcBoundsAndCompleteness

variable {F : Type*} [Field F] [Finite F]

/-- **Equation (1), multi-arc form**: every `(n, k + s - 1)`-multi-arc in `ℙ F (Fin k → F)`
(`2 ≤ k`) has weight at most `(s + 1)(q + 1) + k - 2`. -/
theorem eq_one_maximal_multiArc_bound {k n s : ℕ} [Fintype (ℙ F (Fin k → F))]
    {M : TauCeti.PointMultiset F (Fin k → F)} (hk : 2 ≤ k)
    (hM : IsProjectiveMultiArc M n (k + s - 1)) : n ≤ (s + 1) * (Nat.card F + 1) + k - 2 :=
  card_le_maximal_arc_bound_of_isProjectiveMultiArc hk hM

/-- **Equation (1), arc form**: every `(n, k + s - 1)`-arc in `ℙ F (Fin k → F)` (`2 ≤ k`) satisfies
`n ≤ (s + 1)(q + 1) + k - 2`. -/
theorem eq_one_maximal_arc_bound {k n s : ℕ} {K : Set (ℙ F (Fin k → F))} (hk : 2 ≤ k)
    (hK : IsProjectiveArc K n (k + s - 1)) : n ≤ (s + 1) * (Nat.card F + 1) + k - 2 :=
  card_le_maximal_arc_bound_of_isProjectiveArc hk hK

/-- Every maximal arc in `ℙ F (Fin k → F)` (`2 ≤ k`) is complete. -/
theorem isCompleteProjectiveArc_of_isMaximalProjectiveArc {k s : ℕ} (hk : 2 ≤ k)
    {K : Set (ℙ F (Fin k → F))} (hK : IsMaximalProjectiveArc F K s) :
    IsCompleteProjectiveArc K (k + s - 1) := hK.isComplete hk

/-- Universal upper bound `m^s(k, q) ≤ (s + 1)(q + 1) + k - 2` for `2 ≤ k`. -/
theorem maxProjectiveArcSize_le_maximal_bound {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    maxProjectiveArcSize F k s ≤ (s + 1) * (Nat.card F + 1) + k - 2 :=
  maxProjectiveArcSize_le F hk s

omit [Finite F] in
private lemma pi_single_ne_zero {k : ℕ} (i : Fin k) : (Pi.single i (1 : F) : Fin k → F) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h i)

/-- **General existence of complete `(n, k + s - 1)`-arcs**: for `3 ≤ k` and `s + 1 ≤ Nat.card F`,
there exists a complete `(n, k + s - 1)`-arc in `ℙ F (Fin k → F)` with `k + s ≤ n`, establishing
`k + s ≤ maxProjectiveArcSize F k s`. -/
theorem exists_complete_arc_and_le_maxProjectiveArcSize {k s : ℕ} (hk : 3 ≤ k)
    (hs : s + 1 ≤ Nat.card F) :
    (∃ (K : Set (ℙ F (Fin k → F))) (n : ℕ),
      k + s ≤ n ∧ IsProjectiveArc K n (k + s - 1) ∧ IsCompleteProjectiveArc K (k + s - 1)) ∧
      k + s ≤ maxProjectiveArcSize F k s := by
  classical
  have : Finite (Fin k → F) := Module.finite_of_finite F
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let gB : Fin k → ℙ F (Fin k → F) := fun i ↦ mk F (Pi.single i (1 : F)) (pi_single_ne_zero i)
  have hgB_inj : Function.Injective gB := fun i j heq ↦ by
    by_contra hij; obtain ⟨u, hu⟩ := (mk_eq_mk_iff' F _ _ _ _).mp heq
    have hi := congrFun hu i; simp [hij] at hi
  let P0 := gB i0; let P1 := gB i1
  have hP01 : P0 ≠ P1 := fun h ↦ hi01 (hgB_inj h)
  let L : Projectivization.Subspace F (Fin k → F) := joinLine P0 P1
  have hL_dim : Module.finrank F L.submodule = 2 := finrank_submodule_joinLine_eq_two_iff.mpr hP01
  have hL_card : (L : Set (ℙ F (Fin k → F))).ncard = Nat.card F + 1 := by
    let f : ℙ F L.submodule → ℙ F (Fin k → F) :=
      Projectivization.map L.submodule.subtype L.submodule.subtype_injective
    have hrange : Set.range f = (L : Set (ℙ F (Fin k → F))) := Set.ext fun P ↦
      ⟨fun ⟨Q, hQ⟩ ↦ by
        subst hQ; induction Q using Projectivization.ind with | h w _ =>
        dsimp only [f]
        rw [SetLike.mem_coe, Projectivization.map_mk, ← Projectivization.Subspace.mem_submodule_iff]
        exact w.2, fun hP ↦ by
        induction P using Projectivization.ind with | h v hv =>
        exact ⟨mk F ⟨v, (Projectivization.Subspace.mem_submodule_iff L hv).mpr hP⟩
          (fun h0 ↦ hv (congrArg Subtype.val h0)), Projectivization.map_mk _ _ _ _⟩⟩
    rw [← hrange, Set.ncard_range_of_injective (Projectivization.map_injective _
      L.submodule.subtype_injective), card_of_finrank_two F L.submodule hL_dim]
  obtain ⟨A, hA_sub_L, hA_card⟩ := Set.exists_subset_card_eq (s := (L : Set (ℙ F (Fin k → F))))
    (show s + 2 ≤ (L : Set (ℙ F (Fin k → F))).ncard by rw [hL_card]; omega)
  let idxB : Finset (Fin k) := ((Finset.univ : Finset (Fin k)).erase i0).erase i1
  have hidxB_card : idxB.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let B : Set (ℙ F (Fin k → F)) := gB '' (idxB : Set (Fin k))
  have hB_card : B.ncard = k - 2 := by
    rw [Set.ncard_image_of_injective _ hgB_inj, Set.ncard_coe_finset, hidxB_card]
  have hB_disj_L : ∀ Q ∈ B, Q ∉ L := by
    rintro _ ⟨i, hi, rfl⟩ hmem
    have hi_er := Finset.mem_erase.mp (Finset.mem_coe.mp hi)
    have hi1 : i ≠ i1 := hi_er.1; have hi0 : i ≠ i0 := (Finset.mem_erase.mp hi_er.2).1
    rw [← Projectivization.Subspace.mem_submodule_iff L (pi_single_ne_zero i),
      submodule_joinLine, submodule_mk, submodule_mk, Submodule.mem_sup] at hmem
    rcases hmem with ⟨_, hx, _, hy, hxy⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    have hi_eq := congrFun hxy i; simp [hi0, hi1] at hi_eq
  have hAB_disj : Disjoint A B :=
    Set.disjoint_iff.mpr fun Q ⟨hQA, hQB⟩ ↦ hB_disj_L Q hQB (hA_sub_L hQA)
  have hK₀_arc : IsProjectiveArc (A ∪ B) (k + s) (k + s - 1) := by
    rw [isProjectiveArc_iff, Module.finrank_fin_fun]
    refine ⟨by omega, by omega, ?_, fun H hH ↦ ?_, ?_⟩
    · rw [Set.ncard_union_eq hAB_disj (Set.toFinite A) (Set.toFinite B), hA_card, hB_card]; omega
    · have hle_sum : ((A ∪ B) ∩ (H : Set _)).ncard ≤ (A ∩ H).ncard + (B ∩ H).ncard := by
        rw [Set.union_inter_distrib_right]; exact Set.ncard_union_le _ _
      by_cases hLH : L ≤ H
      · have hnotB : ¬ B ⊆ (H : Set _) := fun hBH ↦ (ne_of_lt hH.lt_top) <|
          Projectivization.Subspace.submodule.injective <| by
            rw [Projectivization.Subspace.submodule.map_top, eq_top_iff]; intro x _
            rw [show x = ∑ i : Fin k, x i • Pi.single i (1 : F) by
              ext j; simp [Finset.sum_apply, Pi.single_apply]]
            refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
            by_cases hi0_eq : i = i0
            · subst hi0_eq; exact (Projectivization.Subspace.mem_submodule_iff H
                (pi_single_ne_zero i0)).mpr (hLH (mem_joinLine_left P0 P1))
            · by_cases hi1_eq : i = i1
              · subst hi1_eq; exact (Projectivization.Subspace.mem_submodule_iff H
                  (pi_single_ne_zero i1)).mpr (hLH (mem_joinLine_right P0 P1))
              · exact (Projectivization.Subspace.mem_submodule_iff H (pi_single_ne_zero i)).mpr
                  (hBH ⟨i, Finset.mem_erase.mpr ⟨hi1_eq, Finset.mem_erase.mpr
                    ⟨hi0_eq, Finset.mem_univ i⟩⟩, rfl⟩)
        obtain ⟨Q, hQB, hQH⟩ := Set.not_subset.mp hnotB
        have hBH_le : (B ∩ (H : Set _)).ncard ≤ k - 3 := by
          have hle := Set.ncard_le_ncard (s := B ∩ (H : Set _)) (t := B \ {Q})
            (fun R ⟨hRB, hRH⟩ ↦ ⟨hRB, fun heq ↦ hQH (Set.mem_singleton_iff.mp heq ▸ hRH)⟩)
            (Set.toFinite _)
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hQB), hB_card,
            Set.ncard_singleton] at hle; omega
        have hAH_le :=
          hA_card ▸ Set.ncard_le_ncard (s := A ∩ H) Set.inter_subset_left (Set.toFinite A)
        omega
      · have hLH_dim : Module.finrank F (L ⊓ H).submodule ≤ 1 := by
          have hlt : (L ⊓ H).submodule < L.submodule := lt_of_le_of_ne
            (by rw [Projectivization.Subspace.submodule_inf]; exact inf_le_left) fun heq ↦ hLH <| by
              rw [← Projectivization.Subspace.submodule.map_rel_iff]
              rw [Projectivization.Subspace.submodule_inf] at heq; exact inf_eq_left.mp heq
          have := Submodule.finrank_lt_finrank_of_lt hlt; omega
        have hmem_inf : ∀ {Z : ℙ F (Fin k → F)}, Z ∈ L → Z ∈ H → Z ∈ L ⊓ H := fun {Z} hZL hZH ↦ by
          induction Z using Projectivization.ind with | h v hv =>
          rw [← Projectivization.Subspace.mem_submodule_iff (L ⊓ H) hv,
            Projectivization.Subspace.submodule_inf, Submodule.mem_inf,
            Projectivization.Subspace.mem_submodule_iff L hv,
            Projectivization.Subspace.mem_submodule_iff H hv]; exact ⟨hZL, hZH⟩
        have hAH_le : (A ∩ (H : Set _)).ncard ≤ 1 := by
          by_contra hgt1
          obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_card_eq (s := A ∩ (H : Set _))
            (show 2 ≤ (A ∩ (H : Set _)).ncard by omega)
          let Tf := (Set.toFinite T).toFinset
          obtain ⟨X, Y, hXY, hTf_eq⟩ := Finset.card_eq_two.mp (show Tf.card = 2 by
            rw [← Set.ncard_coe_finset, (Set.toFinite T).coe_toFinset]; exact hTcard)
          have hX := hTsub ((Set.toFinite T).mem_toFinset.mp (show X ∈ Tf by rw [hTf_eq]; simp))
          have hY := hTsub ((Set.toFinite T).mem_toFinset.mp (show Y ∈ Tf by rw [hTf_eq]; simp))
          have h2 := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone
            (joinLine_le_iff.mpr ⟨hmem_inf (hA_sub_L hX.1) hX.2, hmem_inf (hA_sub_L hY.1) hY.2⟩))
          rw [finrank_submodule_joinLine_eq_two_iff.mpr hXY] at h2; omega
        have hBH_le :=
          hB_card ▸ Set.ncard_le_ncard (s := B ∩ H) Set.inter_subset_left (Set.toFinite B)
        omega
    · let ilast : Fin k := ⟨k - 1, by omega⟩; let φ : (Fin k → F) →ₗ[F] F := LinearMap.proj ilast
      let H₀ : Projectivization.Subspace F (Fin k → F) := (LinearMap.ker φ).projectivization
      have hH₀ : IsProjectiveHyperplane H₀ := by
        rw [isProjectiveHyperplane_iff, Projectivization.Subspace.submodule.apply_symm_apply,
          Module.finrank_fin_fun]
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr (fun a ↦ ⟨Pi.single ilast a, by simp [φ]⟩), finrank_top,
          Module.finrank_self, Module.finrank_fin_fun] at hrn; omega
      have hgB_H₀ : ∀ i : Fin k, gB i ∈ H₀ ↔ i ≠ ilast := fun i ↦ by
        change mk F (Pi.single i (1 : F)) _ ∈ (LinearMap.ker φ).projectivization ↔ i ≠ ilast
        rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]
        by_cases h : i = ilast <;> [subst h; skip] <;> simp [φ, *]
      have h0_lt : i0 ≠ ilast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i0, ilast] at this; omega
      have h1_lt : i1 ≠ ilast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i1, ilast] at this; omega
      have hAH₀ : A ∩ (H₀ : Set _) = A := Set.inter_eq_left.mpr
        (hA_sub_L.trans (joinLine_le_iff.mpr ⟨(hgB_H₀ i0).mpr h0_lt, (hgB_H₀ i1).mpr h1_lt⟩))
      have hBH₀ : B ∩ (H₀ : Set _) = B \ {gB ilast} := Set.ext fun Q ↦
        ⟨fun ⟨⟨i, hi, hQ⟩, hQH⟩ ↦ ⟨⟨i, hi, hQ⟩, fun heq ↦
          ((hgB_H₀ i).mp (hQ ▸ hQH)) (hgB_inj (hQ.trans (Set.mem_singleton_iff.mp heq)))⟩,
         fun ⟨⟨i, hi, hQ⟩, hne⟩ ↦ ⟨⟨i, hi, hQ⟩, hQ ▸ (hgB_H₀ i).mpr fun h ↦
          hne (Set.mem_singleton_iff.mpr (hQ.symm.trans (congrArg gB h)))⟩⟩
      have hlast_B : gB ilast ∈ B := ⟨ilast, Finset.mem_erase.mpr
        ⟨h1_lt.symm, Finset.mem_erase.mpr ⟨h0_lt.symm, Finset.mem_univ _⟩⟩, rfl⟩
      refine ⟨H₀, hH₀, ?_⟩
      rw [Set.union_inter_distrib_right, Set.ncard_union_eq
        (hAB_disj.mono Set.inter_subset_left Set.inter_subset_left) (Set.toFinite _)
        (Set.toFinite _), hAH₀, hA_card, hBH₀,
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr hlast_B), hB_card, Set.ncard_singleton]; omega
  obtain ⟨K, n, -, hkn, hK, hcomp⟩ := exists_complete_superset_of_isProjectiveArc hK₀_arc
  exact ⟨⟨K, n, hkn, hK, hcomp⟩, le_maxProjectiveArcSize_of_isProjectiveArc (by omega) hK₀_arc⟩

end MaximalArcBoundsAndCompleteness

section PlanarBarlottiBounds

variable {F : Type*} [Field F] [Finite F]

/-- **Lemma 1, item (1)** (Barlotti 1956; Ball–Blokhuis–Mazzocca 1997): if `0 < s < q - 2` and
`(s + 2, q)` is not `(2 ^ e, 2 ^ h)`, then `m^s(3, q) ≤ (s + 1)(q + 1) - 1`. -/
theorem lem_barlotti_3d_one {s : ℕ} (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2)
    (hnot : ¬ ∃ e h : ℕ, s + 2 = 2 ^ e ∧ Nat.card F = 2 ^ h) :
    maxProjectiveArcSize F 3 s ≤ (s + 1) * (Nat.card F + 1) - 1 :=
  maxProjectiveArcSize_le_of_not_exists_pow_two hs_pos hs_lt hnot

/-- **Lemma 1, item (2)** (Barlotti 1956): if `(s + 2) ∣ q` and `m^s(3, q) ≥ (s + 1)(q + 1)`,
then `m^s(3, q) = (s + 1)(q + 1) + 1`. -/
theorem lem_barlotti_3d_two {s : ℕ} (hdvd : (s + 2) ∣ Nat.card F)
    (hle : (s + 1) * (Nat.card F + 1) ≤ maxProjectiveArcSize F 3 s) :
    maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) + 1 :=
  maxProjectiveArcSize_eq_of_dvd_of_le hdvd hle

/-- **Lemma 1, item (3)** (Denniston 1969): if `0 < s ≤ q - 2`, `s + 2 = 2 ^ e`, and `q = 2 ^ h`,
then `m^s(3, q) = (s + 1)(q + 1) + 1`. -/
theorem lem_barlotti_3d_three {s e h : ℕ} (hs_pos : 0 < s) (hs_le : s ≤ Nat.card F - 2)
    (hs_pow : s + 2 = 2 ^ e) (hq_pow : Nat.card F = 2 ^ h) :
    maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) + 1 :=
  maxProjectiveArcSize_eq_of_pow_two hs_pos hs_le hs_pow hq_pow

/-- **Barlotti's non-divisibility bound**: under standard Lean axioms, if `0 < s < q - 2` and
`¬ (s + 2) ∣ q`, then `m^s(3, q) ≤ (s + 1)(q + 1) - 1`. -/
theorem lem_barlotti_3d_not_dvd {s : ℕ} (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2)
    (hndvd : ¬ (s + 2) ∣ Nat.card F) :
    maxProjectiveArcSize F 3 s ≤ (s + 1) * (Nat.card F + 1) - 1 :=
  maxProjectiveArcSize_le_of_not_dvd hs_pos hs_lt hndvd

/-- **Lemma 2 (Barlotti's planar unique extension theorem)**: if `(s + 2) ∣ q`, every
`((s + 1)(q + 1), s + 2)`-arc `K` in `ℙ F (Fin 3 → F)` extends uniquely to a maximal arc. -/
theorem lem_barlotti_extension_dim_three {s : ℕ} {K : Set (ℙ F (Fin 3 → F))}
    (hdvd : (s + 2) ∣ Nat.card F) (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2)) :
    ∃! X : ℙ F (Fin 3 → F), X ∉ K ∧
      (∀ H : Projectivization.Subspace F (Fin 3 → F), IsTangentHyperplane K (s + 2) H → X ∈ H) ∧
      (∀ H : Projectivization.Subspace F (Fin 3 → F), IsSecantHyperplane K (s + 2) H → X ∉ H) ∧
      IsMaximalProjectiveArc F (insert X K) s ∧
      (∀ K' : Set (ℙ F (Fin 3 → F)), K ⊆ K' → IsMaximalProjectiveArc F K' s →
        K' = insert X K) := by
  obtain ⟨X, ⟨hXK, htan, hsec, hmax, hYuniq⟩, hXuniq⟩ :=
    exists_unique_extension_of_isProjectiveArc_fin_three hdvd hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hset_uniq : ∀ K' : Set (ℙ F (Fin 3 → F)), K ⊆ K' → IsMaximalProjectiveArc F K' s →
      K' = insert X K := fun K' hKK' hK'max ↦ by
    have hK_card : K.ncard = (s + 1) * (Nat.card F + 1) := (isProjectiveArc_iff.mp hK).2.2.1
    have hK'_card : K'.ncard = (s + 1) * (Nat.card F + 1) + 1 := by
      have hc := (isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK'max)).2.2.1; omega
    obtain ⟨Y, hYK'_diff⟩ := Set.ncard_eq_one.mp (show (K' \ K).ncard = 1 by
      rw [Set.ncard_sdiff hKK', hK'_card, hK_card, Nat.add_sub_cancel_left])
    have hY_mem : Y ∈ K' \ K := hYK'_diff ▸ Set.mem_singleton Y
    have hK'_eq : K' = insert Y K := Set.ext fun Z ↦
      ⟨fun hZK' ↦ by
        by_cases hZK : Z ∈ K
        · exact Set.mem_insert_of_mem Y hZK
        · exact Or.inl (Set.mem_singleton_iff.mp (hYK'_diff ▸ ⟨hZK', hZK⟩)),
       fun h ↦ h.elim (fun hZY ↦ hZY ▸ hY_mem.1) (fun hZK ↦ hKK' hZK)⟩
    rw [hK'_eq] at hK'max ⊢; rw [hYuniq Y hY_mem.2 hK'max]
  refine ⟨X, ⟨hXK, htan, hsec, hmax, hset_uniq⟩, fun Y ⟨hYK, hYtan, hYsec, hYmax, _⟩ ↦ ?_⟩
  exact hXuniq Y ⟨hYK, hYtan, hYsec, hYmax, fun Z hZK hZmax ↦
    (hYuniq Z hZK hZmax).trans (hYuniq Y hYK hYmax).symm⟩

end PlanarBarlottiBounds

section LongArcStructure

variable {F : Type*} [Field F] [Finite F]

private lemma exists_finset_card_le_and_le_sum {α : Type*} (M : α → ℕ) :
    ∀ (t : ℕ) (S : Finset α), t ≤ ∑ P ∈ S, M P → ∃ T ⊆ S, T.card ≤ t ∧ t ≤ ∑ P ∈ T, M P
  | 0, _, _ => ⟨∅, Finset.empty_subset _, by simp⟩
  | t + 1, S, hS => by
    classical
    obtain ⟨T, hTS, hTcard, hTsum⟩ := exists_finset_card_le_and_le_sum M t S (by omega)
    by_cases hgt : t + 1 ≤ ∑ P ∈ T, M P
    · exact ⟨T, hTS, by omega, hgt⟩
    · have hdiff : ∃ P ∈ S, P ∉ T ∧ 0 < M P := by
        by_contra hnone; push Not at hnone
        have hle_sum : ∑ P ∈ S, M P ≤ ∑ P ∈ T, M P := by
          rw [← Finset.sum_subset hTS]
          exact fun P hPS hPT ↦ Nat.eq_zero_of_le_zero (hnone P hPS hPT)
        omega
      obtain ⟨P, hPS, hPT, _⟩ := hdiff
      exact ⟨insert P T, Finset.insert_subset_iff.mpr ⟨hPS, hTS⟩,
        by rw [Finset.card_insert_of_notMem hPT]; omega, by rw [Finset.sum_insert hPT]; omega⟩

omit [Finite F] in
private lemma finrank_sup_finset_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U : Submodule F V) (S : Finset (ℙ F V)) :
    Module.finrank F ↥(U ⊔ S.sup Projectivization.submodule) ≤ Module.finrank F U + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.card_empty, add_zero]
  | @insert P S hPS ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hPS,
      sup_comm P.submodule (S.sup Projectivization.submodule), ← sup_assoc]
    have hg := Submodule.finrank_sup_add_finrank_inf_eq
      (U ⊔ S.sup Projectivization.submodule) P.submodule
    rw [P.finrank_submodule] at hg; omega

/-- **Lemma 3 (`(k - 3)`-flat bound)**: for `3 ≤ k`, if `M` is an `(n, k + s - 1)`-multi-arc in
`ℙ F (Fin k → F)` with `s * (q + 1) + k - 1 < n`, then every codimension-`2` subspace `W`
(`Module.finrank F W + 2 = k`, i.e., a projective `(k - 3)`-flat) satisfies
`M.evalSubspace W ≤ k - 2`. -/
theorem evalSubspace_codim_two_le_of_gt {k n s : ℕ} [Fintype (ℙ F (Fin k → F))]
    {M : TauCeti.PointMultiset F (Fin k → F)} (hk : 3 ≤ k)
    (hM : IsProjectiveMultiArc M n (k + s - 1)) (hgt : s * (Nat.card F + 1) + k - 1 < n)
    {W : Submodule F (Fin k → F)} (hW : Module.finrank F W + 2 = k) :
    M.evalSubspace W ≤ k - 2 := by
  have hM_iff := isProjectiveMultiArc_iff.mp hM
  have hcount := card_add_card_mul_evalSubspace_le_of_forall_hyperplane_le M hM_iff.2.2.2.1
    (by rw [Module.finrank_fin_fun]; exact hW)
  rw [hM_iff.2.2.1] at hcount; by_contra hbad
  have hmul := Nat.mul_le_mul_left (Nat.card F) (show k - 1 ≤ M.evalSubspace W by omega)
  have h1 : n + Nat.card F * (k - 1) ≤ (Nat.card F + 1) * (k + s - 1) := by omega
  zify [show 1 ≤ k by omega, show 1 ≤ k + s by omega,
    show 1 ≤ s * (Nat.card F + 1) + k by omega] at h1 hgt; nlinarith

/-- **Lemma 3 (multiplicity bound)**: for `3 ≤ k`, every `(n, k + s - 1)`-multi-arc `M` in
`ℙ F (Fin k → F)` with `s * (q + 1) + k - 1 < n` satisfies `M.maxMult ≤ 1`. -/
theorem maxMult_le_one_of_isProjectiveMultiArc_of_gt {k n s : ℕ} [Fintype (ℙ F (Fin k → F))]
    {M : TauCeti.PointMultiset F (Fin k → F)} (hk : 3 ≤ k)
    (hM : IsProjectiveMultiArc M n (k + s - 1)) (hgt : s * (Nat.card F + 1) + k - 1 < n) :
    M.maxMult ≤ 1 := by
  classical
  have hM_iff := isProjectiveMultiArc_iff.mp hM
  rw [TauCeti.PointMultiset.maxMult_le_iff]; intro P₀; by_contra hge2
  have hP₀ : 2 ≤ M P₀ := by omega
  have hcard_pos : k - 3 ≤ ∑ P ∈ (Finset.univ.erase P₀ : Finset (ℙ F (Fin k → F))), M P := by
    by_contra hlt
    let T := (Finset.univ.erase P₀ : Finset (ℙ F (Fin k → F))).filter fun P ↦ 0 < M P
    have hT_le_sum : T.card ≤ ∑ P ∈ T, M P := by
      calc T.card = ∑ _P ∈ T, 1 := by simp
        _ ≤ ∑ P ∈ T, M P := Finset.sum_le_sum fun P hP ↦ (Finset.mem_filter.mp hP).2
    have hT_le_er : ∑ P ∈ T, M P ≤ ∑ P ∈ Finset.univ.erase P₀, M P :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hPT_ins : (insert P₀ T).card ≤ k - 1 := by have := Finset.card_insert_le P₀ T; omega
    obtain ⟨Hsub, hSH, hHdim⟩ := exists_submodule_finrank_eq_of_finset_card_le (insert P₀ T)
      hPT_ins (by rw [Module.finrank_fin_fun]; omega)
    have hH : IsProjectiveHyperplane Hsub.projectivization := by
      rw [isProjectiveHyperplane_iff, Projectivization.Subspace.submodule.apply_symm_apply,
        Module.finrank_fin_fun]; omega
    have hMeval : M.evalSubspace Hsub.projectivization.submodule = M.card := by
      rw [TauCeti.PointMultiset.evalSubspace_eq_card_iff,
        Projectivization.Subspace.submodule.apply_symm_apply]
      intro P hMP; by_cases hPP₀ : P = P₀
      · subst hPP₀; exact hSH P (Finset.mem_insert_self P T)
      · exact hSH P (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hPP₀, Finset.mem_univ P⟩, hMP⟩))
    have hle := hM_iff.2.2.2.1 Hsub.projectivization hH
    rw [hMeval, hM_iff.2.2.1] at hle; have := hM_iff.2.1; omega
  obtain ⟨S, hTsub, hScard, hSsum⟩ := exists_finset_card_le_and_le_sum M (k - 3)
    (Finset.univ.erase P₀) hcard_pos
  have hP₀S : P₀ ∉ S := fun hmem ↦ (Finset.notMem_erase P₀ Finset.univ) (hTsub hmem)
  have hS_ins : (insert P₀ S).card ≤ k - 2 := by rw [Finset.card_insert_of_notMem hP₀S]; omega
  obtain ⟨W, hSW, hWdim⟩ :=
    exists_submodule_finrank_eq_of_finset_card_le (insert P₀ S) hS_ins (by simp)
  have hW_le := evalSubspace_codim_two_le_of_gt hk hM hgt (by rw [hWdim]; omega)
  have hW_ge : k - 1 ≤ M.evalSubspace W := by
    rw [TauCeti.PointMultiset.evalSubspace_def]
    calc k - 1 ≤ M P₀ + ∑ P ∈ S, M P := by omega
      _ = ∑ P ∈ insert P₀ S, M P := (Finset.sum_insert hP₀S).symm
      _ = ∑ P ∈ insert P₀ S, (if P.submodule ≤ W then M P else 0) :=
          Finset.sum_congr rfl fun P hP ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hSW P hP) h).symm
      _ ≤ ∑ P : ℙ F (Fin k → F), (if P.submodule ≤ W then M P else 0) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- **Lemma 3 (`\label{lem: long implies projective and cap}`)**: for `3 ≤ k`, any
`(n, k + s - 1)`-multi-arc `M` in `ℙ F (Fin k → F)` with `s * (q + 1) + k - 1 < n` meets every
`(k - 3)`-flat (`finrank = k - 2`) in weight at most `k - 2`, and consequently is a set
(`M.maxMult ≤ 1`). -/
theorem lem_long_implies_projective_and_cap {k n s : ℕ} (hk : 3 ≤ k)
    [Fintype (ℙ F (Fin k → F))] {M : TauCeti.PointMultiset F (Fin k → F)}
    (hM : IsProjectiveMultiArc M n (k + s - 1)) (hgt : s * (Nat.card F + 1) + k - 1 < n) :
    (∀ {W : Submodule F (Fin k → F)}, Module.finrank F W + 2 = k → M.evalSubspace W ≤ k - 2) ∧
      M.maxMult ≤ 1 :=
  ⟨fun hW ↦ evalSubspace_codim_two_le_of_gt hk hM hgt hW,
    maxMult_le_one_of_isProjectiveMultiArc_of_gt hk hM hgt⟩

/-- Point-set representation of a long `(n, k + s - 1)`-multi-arc (`3 ≤ k`,
`s * (q + 1) + k - 1 < n`): `M = pointMultisetOfSet K` for a unique `(n, k + s - 1)`-arc `K`. -/
theorem exists_set_eq_of_isProjectiveMultiArc_of_gt {k n s : ℕ} [Fintype (ℙ F (Fin k → F))]
    {M : TauCeti.PointMultiset F (Fin k → F)} (hk : 3 ≤ k)
    (hM : IsProjectiveMultiArc M n (k + s - 1)) (hgt : s * (Nat.card F + 1) + k - 1 < n) :
    ∃! K : Set (ℙ F (Fin k → F)), M = pointMultisetOfSet K ∧ IsProjectiveArc K n (k + s - 1) := by
  obtain ⟨K, rfl⟩ := (eq_pointMultisetOfSet_iff_maxMult_le_one M).mpr
    (maxMult_le_one_of_isProjectiveMultiArc_of_gt hk hM hgt)
  exact ⟨K, ⟨rfl, isProjectiveMultiArc_pointMultisetOfSet_iff.mp hM⟩,
    fun K' ⟨hK', _⟩ ↦ (pointMultisetOfSet_injective hK').symm⟩

/-- **Generalized flat rigidity**: for `3 ≤ k`, if `M` is an `(n, k + s - 1)`-multi-arc in
`ℙ F (Fin k → F)` with `s * (q + 1) + k - 1 < n`, then every subspace `U` of dimension at most
`k - 2` satisfies `M.evalSubspace U ≤ Module.finrank F U`. -/
theorem evalSubspace_le_finrank_of_isProjectiveMultiArc_of_gt {k n s : ℕ}
    [Fintype (ℙ F (Fin k → F))] {M : TauCeti.PointMultiset F (Fin k → F)} (hk : 3 ≤ k)
    (hM : IsProjectiveMultiArc M n (k + s - 1)) (hgt : s * (Nat.card F + 1) + k - 1 < n)
    {U : Submodule F (Fin k → F)} (hU : Module.finrank F U ≤ k - 2) :
    M.evalSubspace U ≤ Module.finrank F U := by
  classical
  obtain ⟨K, ⟨rfl, hK⟩, -⟩ := exists_set_eq_of_isProjectiveMultiArc_of_gt hk hM hgt
  have hK_iff := isProjectiveArc_iff.mp hK; by_contra hbad
  have hge : Module.finrank F U + 1 ≤ (pointMultisetOfSet K).evalSubspace U := by omega
  rw [evalSubspace_pointMultisetOfSet] at hge
  set A : Set (ℙ F (Fin k → F)) := K ∩ (U.projectivization : Set (ℙ F (Fin k → F)))
  by_cases hAk : k - 1 ≤ A.ncard
  · obtain ⟨W, hUW, hWdim⟩ := exists_submodule_le_finrank_eq hU (by simp : k - 2 ≤ _)
    have hW_le := evalSubspace_codim_two_le_of_gt hk hM hgt (W := W) (by omega)
    rw [evalSubspace_pointMultisetOfSet] at hW_le
    have hAW : A.ncard ≤ (K ∩ (W.projectivization : Set (ℙ F (Fin k → F)))).ncard :=
      Set.ncard_le_ncard (fun P ⟨h1, h2⟩ ↦ ⟨h1,
        (Submodule.mem_projectivization_iff_submodule_le W P).mpr
          (((Submodule.mem_projectivization_iff_submodule_le U P).mp h2).trans hUW)⟩)
        (Set.toFinite _)
    omega
  · have hK_ge : k ≤ K.ncard := by
      have h1 := hK_iff.1; have h2 := hK_iff.2.1; have h3 := hK_iff.2.2.1
      rw [Module.finrank_fin_fun] at h1; omega
    have hpart : A ∪ (K \ (U.projectivization : Set (ℙ F (Fin k → F)))) = K := by
      ext P; simp only [A, Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_sdiff]; tauto
    have hdisj_part : Disjoint A (K \ (U.projectivization : Set (ℙ F (Fin k → F)))) :=
      Set.disjoint_iff.mpr fun P ⟨hPA, hPd⟩ ↦ hPd.2 hPA.2
    have hcard_part : A.ncard + (K \ (U.projectivization : Set (ℙ F (Fin k → F)))).ncard =
        K.ncard := by
      rw [← Set.ncard_union_eq hdisj_part (Set.toFinite A) (Set.toFinite _), hpart]
    obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_card_eq
      (s := K \ (U.projectivization : Set (ℙ F (Fin k → F))))
      (show k - 1 - A.ncard ≤ (K \ (U.projectivization : Set _)).ncard by omega)
    let Tf : Finset (ℙ F (Fin k → F)) := (Set.toFinite T).toFinset
    have hTf_card : Tf.card = k - 1 - A.ncard := by
      rw [← Set.ncard_coe_finset, (Set.toFinite T).coe_toFinset]; exact hTcard
    let W₀ : Submodule F (Fin k → F) := U ⊔ Tf.sup Projectivization.submodule
    have hW₀_dim : Module.finrank F W₀ ≤ k - 2 :=
      (finrank_sup_finset_le U Tf).trans (by rw [hTf_card]; omega)
    obtain ⟨W, hW₀W, hWdim⟩ := exists_submodule_le_finrank_eq hW₀_dim (by simp : k - 2 ≤ _)
    have hW_le := evalSubspace_codim_two_le_of_gt hk hM hgt (W := W) (by omega)
    rw [evalSubspace_pointMultisetOfSet] at hW_le
    have hA_sub : A ⊆ K ∩ (W.projectivization : Set _) := fun P ⟨hPK, hPU⟩ ↦
      ⟨hPK, (Submodule.mem_projectivization_iff_submodule_le W P).mpr <|
        ((Submodule.mem_projectivization_iff_submodule_le U P).mp hPU).trans
          (le_sup_left.trans hW₀W)⟩
    have hT_sub : T ⊆ K ∩ (W.projectivization : Set _) := fun P hPT ↦ by
      have hPU := hTsub hPT
      refine ⟨hPU.1, (Submodule.mem_projectivization_iff_submodule_le W P).mpr ?_⟩
      exact (Finset.le_sup ((Set.toFinite T).mem_toFinset.mpr hPT) : P.submodule ≤ Tf.sup _).trans
        (le_sup_right.trans hW₀W)
    have hAT_disj : Disjoint A T := Set.disjoint_iff.mpr fun P ⟨hPA, hPT⟩ ↦ (hTsub hPT).2 hPA.2
    have hsum_le : (A ∪ T).ncard ≤ (K ∩ (W.projectivization : Set _)).ncard :=
      Set.ncard_le_ncard (Set.union_subset hA_sub hT_sub) (Set.toFinite _)
    rw [Set.ncard_union_eq hAT_disj (Set.toFinite A) (Set.toFinite T), hTcard] at hsum_le; omega

/-- In dimension `4 ≤ k`, every long `(n, k + s - 1)`-multi-arc (`s * (q + 1) + k - 1 < n`) meets
every projective line `joinLine P Q` (`P ≠ Q`) in at most `2` points (cap property). -/
theorem evalSubspace_joinLine_le_two_of_isProjectiveMultiArc_of_gt {k n s : ℕ} (hk : 4 ≤ k)
    [Fintype (ℙ F (Fin k → F))] {M : TauCeti.PointMultiset F (Fin k → F)}
    (hM : IsProjectiveMultiArc M n (k + s - 1)) (hgt : s * (Nat.card F + 1) + k - 1 < n)
    {P Q : ℙ F (Fin k → F)} (hPQ : P ≠ Q) :
    M.evalSubspace (joinLine P Q).submodule ≤ 2 := by
  have hdim : Module.finrank F (joinLine P Q).submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hPQ
  exact hdim ▸ evalSubspace_le_finrank_of_isProjectiveMultiArc_of_gt (by omega) hM hgt
    (by rw [hdim]; omega)

/-- Set version of generalized flat rigidity (`3 ≤ k`, `s * (q + 1) + k - 1 < n`). -/
theorem ncard_inter_le_finrank_of_isProjectiveArc_of_gt {k n s : ℕ}
    {K : Set (ℙ F (Fin k → F))} (hk : 3 ≤ k) (hK : IsProjectiveArc K n (k + s - 1))
    (hgt : s * (Nat.card F + 1) + k - 1 < n) {U : Submodule F (Fin k → F)}
    (hU : Module.finrank F U ≤ k - 2) :
    (K ∩ (U.projectivization : Set (ℙ F (Fin k → F)))).ncard ≤ Module.finrank F U := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofFinite _
  simpa only [evalSubspace_pointMultisetOfSet] using
    evalSubspace_le_finrank_of_isProjectiveMultiArc_of_gt hk hK.toIsProjectiveMultiArc hgt hU

/-- **General linear position of `(≤ k - 2)`-subsets**: any subset `S ⊆ K` of size at most `k - 2`
in a long `(n, k + s - 1)`-arc `K` (`3 ≤ k`, `s * (q + 1) + k - 1 < n`) spans a subspace of rank
`S.ncard` meeting `K` precisely in `S`. -/
theorem finrank_span_eq_ncard_of_subset_of_isProjectiveArc_of_gt {k n s : ℕ}
    {K : Set (ℙ F (Fin k → F))} (hk : 3 ≤ k) (hK : IsProjectiveArc K n (k + s - 1))
    (hgt : s * (Nat.card F + 1) + k - 1 < n) {S : Set (ℙ F (Fin k → F))} (hSK : S ⊆ K)
    (hScard : S.ncard ≤ k - 2) :
    Module.finrank F (Projectivization.Subspace.span S).submodule = S.ncard ∧
      K ∩ (Projectivization.Subspace.span S : Set (ℙ F (Fin k → F))) = S := by
  classical
  have : Finite (Fin k → F) := Module.finite_of_finite F
  let Sf : Finset (ℙ F (Fin k → F)) := (Set.toFinite S).toFinset
  have hSf_coe : (Sf : Set (ℙ F (Fin k → F))) = S := (Set.toFinite S).coe_toFinset
  have hdim_le : Module.finrank F (Projectivization.Subspace.span S).submodule ≤ S.ncard := by
    have hspan : (Projectivization.Subspace.span S).submodule =
        Sf.sup Projectivization.submodule := by
      rw [Projectivization.Subspace.submodule_span, ← hSf_coe]; simp [Finset.sup_eq_iSup]
    have h := finrank_sup_finset_le (⊥ : Submodule F (Fin k → F)) Sf
    rwa [bot_sup_eq, finrank_bot, zero_add, ← Set.ncard_coe_finset, hSf_coe, ← hspan] at h
  have hU_le := ncard_inter_le_finrank_of_isProjectiveArc_of_gt hk hK hgt (hdim_le.trans hScard)
  rw [Projectivization.Subspace.submodule.symm_apply_apply] at hU_le
  have hS_sub : S ⊆ K ∩ (Projectivization.Subspace.span S : Set (ℙ F (Fin k → F))) :=
    Set.subset_inter hSK (Projectivization.Subspace.subset_span S)
  have hS_le_inter := Set.ncard_le_ncard hS_sub (Set.toFinite _)
  exact ⟨by omega, (Set.eq_of_subset_of_ncard_le hS_sub (by omega) (Set.toFinite _)).symm⟩

/-- **Long-arc quotient projection**: projecting an `(n, k + s - 1)`-arc `K ⊆ ℙ F (Fin k → F)`
(`3 ≤ k`, `s * (q + 1) + k - 1 < n`) from a `d`-dimensional subspace `W` (`d + 3 ≤ k`) meeting
`K` in `d` points and contained in a secant hyperplane yields an `(n - d, k - d + s - 1)`-arc in
`ℙ F ((Fin k → F) ⧸ W)`. -/
theorem isProjectiveArc_quotient_of_gt {k n s d : ℕ}
    {K : Set (ℙ F (Fin k → F))} (hk : 3 ≤ k) (hK : IsProjectiveArc K n (k + s - 1))
    (hgt : s * (Nat.card F + 1) + k - 1 < n) {W : Submodule F (Fin k → F)}
    (hWdim : Module.finrank F W = d) (hd : d + 3 ≤ k)
    (hKW : (K ∩ (W.projectivization : Set (ℙ F (Fin k → F)))).ncard = d)
    (hsec : ∃ H : Projectivization.Subspace F (Fin k → F),
      IsSecantHyperplane K (k + s - 1) H ∧ W.projectivization ≤ H) :
    have : Nonempty (ℙ F ((Fin k → F) ⧸ W)) :=
      nonempty_quotient_projectivization (by rw [Module.finrank_fin_fun]; omega)
    IsProjectiveArc
      (linearProjection W.mkQ '' (K \ (W.projectivization : Set (ℙ F (Fin k → F)))))
      (n - d) (k - d + s - 1) := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have hWlt : Module.finrank F W < Module.finrank F (Fin k → F) := by
    rw [Module.finrank_fin_fun]; omega
  have hinj :
      have : Nonempty (ℙ F ((Fin k → F) ⧸ W)) := nonempty_quotient_projectivization hWlt
      Set.InjOn (linearProjection W.mkQ) (K \ (W.projectivization : Set (ℙ F (Fin k → F)))) := by
    refine injOn_linearProjection_sdiff (Set.toFinite K) hWlt hKW fun x _ ↦ ?_
    have hg := Submodule.finrank_sup_add_finrank_inf_eq x.submodule W
    rw [x.finrank_submodule, hWdim] at hg
    exact (ncard_inter_le_finrank_of_isProjectiveArc_of_gt hk hK hgt (by omega)).trans (by omega)
  have harc := isProjectiveArc_linearProjection_sdiff (Set.toFinite K) hK hWdim
    (by rw [Module.finrank_fin_fun]; omega) hKW hinj hsec
  rwa [show k + s - 1 - d = k - d + s - 1 by omega] at harc

end LongArcStructure

section ThresholdSharpness

private lemma zmod3_vec_ne {v : Fin 3 → ZMod 3} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun h0 ↦ h (by rw [h0]; rfl)

private lemma zmod3_mk_ne {u v : Fin 3 → ZMod 3} {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3)
    (hdet : u i * v j ≠ u j * v i) : mk (ZMod 3) u hu ≠ mk (ZMod 3) v hv := by
  intro h; obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 3) u v hu hv).mp h
  have hi : c * v i = u i := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc i
  have hj : c * v j = u j := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  exact hdet (by rw [← hi, ← hj]; ring)

/-- **Threshold sharpness witness for Lemma 3**: at `n = s(q + 1) + k - 1 = 6`
(`k = 3, s = 1, q = 3`), there exists a `(6, 3)`-arc in `ℙ (ZMod 3) (Fin 3 → ZMod 3)` containing
`3` collinear points. -/
theorem exists_non_cap_arc_at_threshold_zmod_three :
    ∃ K : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)), IsProjectiveArc K 6 3 ∧
      ∃ P Q : ℙ (ZMod 3) (Fin 3 → ZMod 3), P ≠ Q ∧ (K ∩ (joinLine P Q : Set _)).ncard = 3 := by
  let vP1 : Fin 3 → ZMod 3 := ![1, 0, 0]; let vP2 : Fin 3 → ZMod 3 := ![0, 1, 0]
  let vP3 : Fin 3 → ZMod 3 := ![1, 1, 0]; let vQ1 : Fin 3 → ZMod 3 := ![0, 0, 1]
  let vQ2 : Fin 3 → ZMod 3 := ![1, 2, 1]; let vQ3 : Fin 3 → ZMod 3 := ![2, 1, 1]
  let P1 := mk (ZMod 3) vP1 (zmod3_vec_ne 0 one_ne_zero)
  let P2 := mk (ZMod 3) vP2 (zmod3_vec_ne 1 one_ne_zero)
  let P3 := mk (ZMod 3) vP3 (zmod3_vec_ne 0 one_ne_zero)
  let Q1 := mk (ZMod 3) vQ1 (zmod3_vec_ne 2 one_ne_zero)
  let Q2 := mk (ZMod 3) vQ2 (zmod3_vec_ne 0 one_ne_zero)
  let Q3 := mk (ZMod 3) vQ3 (zmod3_vec_ne 2 one_ne_zero)
  have hP12 : P1 ≠ P2 := zmod3_mk_ne 0 1 (by decide)
  have hP13 : P1 ≠ P3 := zmod3_mk_ne 0 1 (by decide)
  have hP23 : P2 ≠ P3 := zmod3_mk_ne 0 1 (by decide)
  have hQ12 : Q1 ≠ Q2 := zmod3_mk_ne 0 2 (by decide)
  have hQ13 : Q1 ≠ Q3 := zmod3_mk_ne 0 2 (by decide)
  have hQ23 : Q2 ≠ Q3 := zmod3_mk_ne 0 2 (by decide)
  let L1 := joinLine P1 P2; let L2 := joinLine Q1 Q2
  let A1 : Set _ := {P1, P2, P3}; let A2 : Set _ := {Q1, Q2, Q3}
  have hA1_card : A1.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hP12, hP13]), Set.ncard_pair hP23]
  have hA2_card : A2.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hQ12, hQ13]), Set.ncard_pair hQ23]
  have hA1_L1 : A1 ⊆ (L1 : Set _) := by
    rintro X (rfl | rfl | rfl); exacts [mem_joinLine_left P1 P2, mem_joinLine_right P1 P2, by
      change mk (ZMod 3) vP3 _ ∈ L1
      rw [← Projectivization.Subspace.mem_submodule_iff L1 (zmod3_vec_ne 0 one_ne_zero),
        submodule_joinLine, submodule_mk, submodule_mk,
        show vP3 = vP1 + vP2 by ext i; fin_cases i <;> decide]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.mem_span_singleton_self _)]
  have hA2_L2 : A2 ⊆ (L2 : Set _) := by
    rintro X (rfl | rfl | rfl); exacts [mem_joinLine_left Q1 Q2, mem_joinLine_right Q1 Q2, by
      change mk (ZMod 3) vQ3 _ ∈ L2
      rw [← Projectivization.Subspace.mem_submodule_iff L2 (zmod3_vec_ne 2 one_ne_zero),
        submodule_joinLine, submodule_mk, submodule_mk,
        show vQ3 = (2 : ZMod 3) • vQ1 + (2 : ZMod 3) • vQ2 by ext i; fin_cases i <;> decide]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))]
  have hA2_not_L1 : ∀ X ∈ A2, X ∉ L1 := by
    have hnot : ∀ {w : Fin 3 → ZMod 3} (hw : w ≠ 0), w 2 ≠ 0 → mk (ZMod 3) w hw ∉ L1 := by
      intro w hw hw2 hmem
      rw [← Projectivization.Subspace.mem_submodule_iff L1 hw, submodule_joinLine, submodule_mk,
        submodule_mk, Submodule.mem_sup] at hmem
      rcases hmem with ⟨_, hx, _, hy, hxy⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      exact hw2 (by simpa [vP1, vP2] using (congrFun hxy 2).symm)
    rintro X (rfl | rfl | rfl) <;> exact hnot _ one_ne_zero
  have hA1_not_L2 : ∀ X ∈ A1, X ∉ L2 := by
    have hnot : ∀ {w : Fin 3 → ZMod 3} (hw : w ≠ 0), w 0 + w 1 ≠ 0 → mk (ZMod 3) w hw ∉ L2 := by
      intro w hw hsum hmem
      rw [← Projectivization.Subspace.mem_submodule_iff L2 hw, submodule_joinLine, submodule_mk,
        submodule_mk, Submodule.mem_sup] at hmem
      rcases hmem with ⟨_, hx, _, hy, hxy⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      have h0 : b = w 0 := by simpa [vQ1, vQ2] using congrFun hxy 0
      have h1 : b * 2 = w 1 := by simpa [vQ1, vQ2] using congrFun hxy 1
      exact hsum (by rw [← h0, ← h1]; exact (by decide : ∀ x : ZMod 3, x + x * 2 = 0) b)
    rintro X (rfl | rfl | rfl) <;> exact hnot _ (by decide)
  have hdisj : Disjoint A1 A2 := Set.disjoint_iff.mpr fun X ⟨h1, h2⟩ ↦ hA2_not_L1 X h2 (hA1_L1 h1)
  have hKL1 : (A1 ∪ A2) ∩ (L1 : Set _) = A1 := Set.ext fun X ↦
    ⟨fun ⟨hX, hXL⟩ ↦ hX.resolve_right fun h2 ↦ hA2_not_L1 X h2 hXL, fun h1 ↦ ⟨Or.inl h1, hA1_L1 h1⟩⟩
  have hKL2 : (A1 ∪ A2) ∩ (L2 : Set _) = A2 := Set.ext fun X ↦
    ⟨fun ⟨hX, hXL⟩ ↦ hX.resolve_left fun h1 ↦ hA1_not_L2 X h1 hXL, fun h2 ↦ ⟨Or.inr h2, hA2_L2 h2⟩⟩
  have hL1_hyp : IsProjectiveHyperplane L1 := isProjectiveHyperplane_joinLine_fin_three hP12
  have hL2_hyp : IsProjectiveHyperplane L2 := isProjectiveHyperplane_joinLine_fin_three hQ12
  refine ⟨A1 ∪ A2, ?_, P1, P2, hP12, by rw [hKL1, hA1_card]⟩
  rw [isProjectiveArc_iff, Module.finrank_fin_fun]
  refine ⟨by omega, by omega,
    by rw [Set.ncard_union_eq hdisj (Set.toFinite A1) (Set.toFinite A2), hA1_card, hA2_card],
    fun H hH ↦ ?_, L1, hL1_hyp, by rw [hKL1, hA1_card]⟩
  by_cases hHL1 : H = L1
  · rw [hHL1, hKL1, hA1_card]
  · by_cases hHL2 : H = L2
    · rw [hHL2, hKL2, hA2_card]
    · obtain ⟨U1, -, hU1⟩ := exists_unique_inter_of_isProjectiveHyperplane_ne_fin_three hL1_hyp hH
        (Ne.symm hHL1)
      obtain ⟨U2, -, hU2⟩ := exists_unique_inter_of_isProjectiveHyperplane_ne_fin_three hL2_hyp hH
        (Ne.symm hHL2)
      have hle1 : (A1 ∩ (H : Set _)).ncard ≤ 1 := Set.ncard_singleton U1 ▸
        Set.ncard_le_ncard (fun X ⟨hXA, hXH⟩ ↦ Set.mem_singleton_iff.mpr
          (hU1 X ⟨hA1_L1 hXA, hXH⟩)) (Set.finite_singleton U1)
      have hle2 : (A2 ∩ (H : Set _)).ncard ≤ 1 := Set.ncard_singleton U2 ▸
        Set.ncard_le_ncard (fun X ⟨hXA, hXH⟩ ↦ Set.mem_singleton_iff.mpr
          (hU2 X ⟨hA2_L2 hXA, hXH⟩)) (Set.finite_singleton U2)
      have hunion := Set.ncard_union_le (A1 ∩ (H : Set _)) (A2 ∩ (H : Set _))
      rw [← Set.union_inter_distrib_right] at hunion; omega

end ThresholdSharpness

end Papers.arxiv_2511_06193
