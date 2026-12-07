module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ApproachSpace.UnitInterval
public import Papers.arxiv_2506_10951.ConvergenceSpaces


/-!
# Pre-Approach Adherence, Contraction Converses, and the Unit-Interval Approach Space

This module formalizes the adherence/pre-approach characterization and reflection theory of
Section 1.2 together with the unit-interval quantale approach results of Section 1.4 in Frédéric
Mynard, *"On (pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Preimage adherence and pre-approach reflection (§1.2)**:
  - `Papers.arxiv_2506_10951.preimage_adhFilter_le`,
    `Papers.arxiv_2506_10951.preimage_adhSet_le`: preimage adherence inequalities for
    contractions.
  - `Papers.arxiv_2506_10951.limit_eq_iInf_grill_adhSet`,
    `Papers.arxiv_2506_10951.isPreApproachSpace_iff_limit_eq_iInf_adhSet`: adherence-grill
    characterization of pre-approach spaces.
  - `Papers.arxiv_2506_10951.preApproachReflect`,
    `Papers.arxiv_2506_10951.isPreApproachSpace_preApproachReflect`,
    `Papers.arxiv_2506_10951.adhSet_preApproachReflect`,
    `Papers.arxiv_2506_10951.isContraction_preApproachReflect_iff`: pre-approach reflection
    `S₀(X)` and its invariance of subset adherences.
  - `Papers.arxiv_2506_10951.isContraction_of_adhFilter_comap`,
    `Papers.arxiv_2506_10951.isContraction_of_adhSet_preimage`: adherence converses for maps
    into pseudo-approach and pre-approach spaces.
  - `Papers.arxiv_2506_10951.setFamilyLimsup_mul_const`,
    `Papers.arxiv_2506_10951.setFamilyLiminf_mul_const`,
    `Papers.arxiv_2506_10951.setFamilyLimsup_res_const`,
    `Papers.arxiv_2506_10951.setFamilyLiminf_res_const`: set-family asymptotic distribution
    laws for multiplication and residuum.
- **Approach structure on `unitInterval` (§1.4)**:
  - `Papers.arxiv_2506_10951.limit_unitInterval_eq_res_iSup_grill_sInf`,
    `Papers.arxiv_2506_10951.limit_unitInterval_eq_res_setFamilyLiminf_grill`,
    `Papers.arxiv_2506_10951.res_sInf_adhLevel_mul_le`,
    `Papers.arxiv_2506_10951.adhSet_unitInterval_eq`,
    `Papers.arxiv_2506_10951.isApproachSpace_unitInterval_thm`: residuum/set-family limit
    formulas, explicit diagonal inequality, subset adherence formula, and `IsApproachSpace`
    witness on `unitInterval`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`):
  - §1.2 (L415–504, L571–580): `prop:preimageadh` (`eq:adhcontraction`,
    `eq:princadhcontraction` via `preimage_adhFilter_le`, `preimage_adhSet_le`), `thm:praprefl`
    (`eq:preAPadh-1`, `eq:sameadhS0` via `limit_eq_iInf_grill_adhSet`,
    `isPreApproachSpace_iff_limit_eq_iInf_adhSet`, `preApproachReflect`,
    `adhSet_preApproachReflect`, `isContraction_preApproachReflect_iff`), unlabeled Proposition at
    L467–504 (`isContraction_of_adhFilter_comap`, `isContraction_of_adhSet_preimage`), and
    `eq:limsupstarv` / `eq:liminfstarv` (`setFamilyLimsup_mul_const`, `setFamilyLiminf_mul_const`,
    `setFamilyLimsup_res_const`, `setFamilyLiminf_res_const`).
  - §1.4 (L653–748): `eq:lambdaV1` (`limit_unitInterval_eq_res_iSup_grill_sInf`,
    `limit_unitInterval_eq_res_setFamilyLiminf_grill`), `lem:adhinV` (`adhSet_unitInterval_eq`),
    `cor:Vap` (`isApproachSpace_unitInterval_thm`), and `eq:APV` (`res_sInf_adhLevel_mul_le`).

## Formalization notes

- Set-family distribution laws (`setFamilyLimsup_mul_const`, `setFamilyLiminf_mul_const`,
  `setFamilyLimsup_res_const`, `setFamilyLiminf_res_const`) carry explicit nonemptiness guards
  (`hℱ : ℱ.Nonempty` / `∀ F ∈ ℱ, F.Nonempty`) because `sInf ∅ = ⊤` and `sSup ∅ = ⊥` in
  `unitInterval` (`1 * 0 = 0 ≠ 1`, `res 0 0 = 1 ≠ 0`).
- `isPreApproachSpace_iff_limit_eq_iInf_adhSet` omits `D.Nonempty` in `limit (sSup D) x`
  via `PaperLib.Topology.ConvergenceApproachSpace.limit_sSup_eq_iInf`.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace

section PreApproachAndAdherence

variable {X Y : Type*}

/-- Distributivity of `⨅ A ∈ (sSup D).grill, φ A` over a family of filters `D`. -/
lemma iInf_grill_sSup {α : Type*} (D : Set (Filter α)) (φ : Set α → unitInterval) :
    (⨅ A ∈ (sSup D).grill, φ A) = ⨅ F ∈ D, ⨅ A ∈ F.grill, φ A := by
  have hgrill : (sSup D).grill = ⋃ F ∈ D, F.grill := by
    ext A
    simp only [Filter.mem_grill_iff_compl_notMem, Filter.mem_sSup, Set.mem_iUnion, exists_prop]
    push Not
    rfl
  apply le_antisymm
  · refine le_iInf₂ fun F hF ↦ le_iInf₂ fun A hAF ↦ iInf₂_le A ?_
    rw [hgrill]
    exact Set.mem_iUnion₂.mpr ⟨F, hF, hAF⟩
  · refine le_iInf₂ fun A hA ↦ ?_
    rw [hgrill] at hA
    rcases Set.mem_iUnion₂.mp hA with ⟨F, hF, hAF⟩
    exact (iInf₂_le F hF).trans (iInf₂_le A hAF)

/-- Preimage adherence inequality for filters under a contraction:
`adhFilter (Filter.comap f G) x ≤ adhFilter G (f x)`. -/
theorem preimage_adhFilter_le [ConvergenceApproachSpace X] [ConvergenceApproachSpace Y]
    {f : X → Y} (hf : IsContraction f) (G : Filter Y) (x : X) :
    adhFilter (Filter.comap f G) x ≤ adhFilter G (f x) := by
  rw [adhFilter_def, adhFilter_def]
  refine iSup₂_le fun U hU ↦ ?_
  have hmap : ((U.map f : Ultrafilter Y) : Filter Y) ≤ G :=
    (Filter.map_mono hU).trans Filter.map_comap_le
  exact (hf (U : Filter X) x).trans (le_iSup₂ (f := fun (W : Ultrafilter Y)
    (_ : (W : Filter Y) ≤ G) ↦ limit (W : Filter Y) (f x)) (U.map f) hmap)

/-- Preimage adherence inequality for subsets under a contraction:
`adhSet (f ⁻¹' A) x ≤ adhSet A (f x)`. -/
theorem preimage_adhSet_le [ConvergenceApproachSpace X] [ConvergenceApproachSpace Y]
    {f : X → Y} (hf : IsContraction f) (A : Set Y) (x : X) :
    adhSet (f ⁻¹' A) x ≤ adhSet A (f x) := by
  rw [adhSet_def, adhSet_def, ← Filter.comap_principal]
  exact preimage_adhFilter_le hf (𝓟 A) x

/-- In a pre-approach space, `limit F x = ⨅ A ∈ F.grill, adhSet A x`. -/
theorem limit_eq_iInf_grill_adhSet (X : Type*) [ConvergenceApproachSpace X] [IsPreApproachSpace X]
    (F : Filter X) (x : X) :
    limit F x = ⨅ A ∈ F.grill, adhSet A x := by
  by_cases hF : F.NeBot
  · apply le_antisymm
    · refine le_iInf₂ (f := fun (A : Set X) (_ : A ∈ F.grill) ↦ adhSet A x) fun A hAF ↦ ?_
      rw [adhSet_eq_iSup_grill]
      exact le_iSup₂ (f := fun G (_ : A ∈ G.grill) ↦ limit G x) F hAF
    · rw [← not_lt]
      intro hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hlt)
      let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
        hr2.le.trans (unitInterval.le_one _)⟩
      let Φ : Set (Filter X) :=
        {G : Filter X | ∃ U : Ultrafilter X, (U : Filter X) = G ∧ rI < limit G x}
      have hΦ_cover : ∀ A ∈ F.grill, ∃ G ∈ Φ, A ∈ G := fun A hAF ↦ by
        have hadh : rI < adhSet A x :=
          lt_of_lt_of_le (Subtype.coe_lt_coe.mp hr2)
            (iInf₂_le (f := fun (B : Set X) (_ : B ∈ F.grill) ↦ adhSet B x) A hAF)
        rw [adhSet_eq_iSup_ultrafilter] at hadh
        obtain ⟨U, hU⟩ := lt_iSup_iff.mp hadh
        obtain ⟨hUA, hUlim⟩ := lt_iSup_iff.mp hU
        exact ⟨(U : Filter X), ⟨U, rfl, hUlim⟩, hUA⟩
      have huniv : Set.univ ∈ F.grill := Filter.mem_grill_iff.mpr fun s hs ↦ by
        simpa only [Set.inter_univ] using ‹F.NeBot›.nonempty_of_mem hs
      obtain ⟨G₀, hG₀, _⟩ := hΦ_cover Set.univ huniv
      have hΦne : Φ.Nonempty := ⟨G₀, hG₀⟩
      have hF_le : F ≤ sSup Φ := fun s hs ↦ by
        by_contra hns
        have hsc : sᶜ ∈ F.grill := by
          rw [Filter.mem_grill_iff_compl_notMem, compl_compl]
          exact hns
        obtain ⟨G, hG, hscG⟩ := hΦ_cover sᶜ hsc
        rcases hG with ⟨U, rfl, hUlim⟩
        have hsU : s ∈ (U : Filter X) := (Filter.mem_sSup.mp hs) (U : Filter X) ⟨U, rfl, hUlim⟩
        exact U.empty_notMem (Set.inter_compl_self s ▸ Filter.inter_mem hsU hscG)
      have hlim_le : rI ≤ limit (sSup Φ) x := by
        rw [IsPreApproachSpace.limit_sSup hΦne x]
        exact le_iInf₂ (f := fun G (_ : G ∈ Φ) ↦ limit G x) fun G ⟨_, _, hGlim⟩ ↦ hGlim.le
      have hcontra := hlim_le.trans (limit_anti hF_le x)
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr hcontra) hr1
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    rw [limit_bot]
    refine le_antisymm ?_ le_top
    refine le_iInf₂ (f := fun (A : Set X) (_ : A ∈ (⊥ : Filter X).grill) ↦ adhSet A x) fun A hA ↦ ?_
    obtain ⟨y, hy, _⟩ := Filter.mem_grill_iff.mp hA ∅ Filter.mem_bot
    exact False.elim hy

/-- A convergence approach space `X` is a pre-approach space iff `limit F x = ⨅ A ∈ F.grill,
adhSet A x` for every filter `F` and point `x`. -/
theorem isPreApproachSpace_iff_limit_eq_iInf_adhSet [ConvergenceApproachSpace X] :
    IsPreApproachSpace X ↔
      ∀ (F : Filter X) (x : X), limit F x = ⨅ A ∈ F.grill, adhSet A x := by
  refine ⟨fun h F x ↦ @limit_eq_iInf_grill_adhSet X _ h F x, fun h ↦ ⟨fun {D} _ x ↦ ?_⟩⟩
  simp_rw [h]
  exact iInf_grill_sSup D (fun A ↦ adhSet A x)

/-- Pre-approach reflection `S₀(X)` on `Cap`: `limit_{S₀} F x = ⨅ A ∈ F.grill, adhSet A x`. -/
@[expose, instance_reducible]
noncomputable def preApproachReflect (X : Type*) [ConvergenceApproachSpace X] :
    ConvergenceApproachSpace X where
  limit F x := ⨅ A ∈ F.grill, adhSet A x
  pure_limit x := by
    apply top_unique
    refine le_iInf₂ fun (A : Set X) (hA : A ∈ (pure x : Filter X).grill) ↦ ?_
    have hxA : x ∈ A := by
      have hm := Filter.mem_grill_iff.mp hA {x} (Filter.mem_pure.mpr rfl)
      rcases hm with ⟨y, hyx, hyA⟩
      exact (Set.mem_singleton_iff.mp hyx) ▸ hyA
    exact (self_mem_le_adhSet hxA).symm.le
  antitone_limit _ _ hFG x := le_iInf₂ (f := fun (A : Set X) (_ : A ∈ _) ↦ adhSet A x)
    fun A hA ↦ iInf₂_le (f := fun (B : Set X) (_ : B ∈ _) ↦ adhSet B x) A
      (Filter.grill_mono_filter hFG hA)

/-- Evaluation formula for `preApproachReflect`. -/
lemma preApproachReflect_limit (X : Type*) [ConvergenceApproachSpace X] (F : Filter X) (x : X) :
    @limit X (preApproachReflect X) F x = ⨅ A ∈ F.grill, adhSet A x := rfl

/-- The identity map `X → preApproachReflect X` is a contraction (reflection unit). -/
lemma isContraction_id_preApproachReflect (X : Type*) [ConvergenceApproachSpace X] :
    @IsContraction X X ‹ConvergenceApproachSpace X› (preApproachReflect X) id := by
  intro F x
  rw [Filter.map_id, id_eq, preApproachReflect_limit]
  by_cases hF : F.NeBot
  · refine le_iInf₂ (f := fun (A : Set X) (_ : A ∈ F.grill) ↦ adhSet A x) fun A hAF ↦ ?_
    rw [adhSet_eq_iSup_grill]
    exact le_iSup₂ (f := fun G (_ : A ∈ G.grill) ↦ limit G x) F hAF
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    rw [limit_bot]
    refine le_iInf₂ (f := fun (A : Set X) (_ : A ∈ (⊥ : Filter X).grill) ↦ adhSet A x)
      fun A hA ↦ ?_
    obtain ⟨y, hy, _⟩ := Filter.mem_grill_iff.mp hA ∅ Filter.mem_bot
    exact False.elim hy

/-- `preApproachReflect X` is a pre-approach space. -/
theorem isPreApproachSpace_preApproachReflect (X : Type*) [ConvergenceApproachSpace X] :
    @IsPreApproachSpace X (preApproachReflect X) := by
  refine @IsPreApproachSpace.mk X (preApproachReflect X) fun {D} _ x ↦ ?_
  simp_rw [preApproachReflect_limit]
  exact iInf_grill_sSup D (fun A ↦ adhSet A x)

/-- The pre-approach reflection `preApproachReflect X` preserves subset adherences. -/
theorem adhSet_preApproachReflect [ConvergenceApproachSpace X] (A : Set X) :
    @adhSet X (preApproachReflect X) A = adhSet A := by
  funext x
  apply le_antisymm
  · rw [@adhSet_eq_iSup_ultrafilter X (preApproachReflect X)]
    refine iSup₂_le (f := fun (U : Ultrafilter X) (_ : A ∈ U) ↦
      @limit X (preApproachReflect X) (U : Filter X) x) fun U hUA ↦ ?_
    rw [preApproachReflect_limit]
    have hAgr : A ∈ (U : Filter X).grill := by
      rw [Filter.mem_grill_iff_compl_notMem, Ultrafilter.mem_coe, Ultrafilter.compl_mem_iff_notMem,
        not_not]
      exact hUA
    exact iInf₂_le A hAgr
  · rw [adhSet_eq_iSup_ultrafilter]
    refine iSup₂_le (f := fun (U : Ultrafilter X) (_ : A ∈ U) ↦ limit (U : Filter X) x)
      fun U hUA ↦ ?_
    have hlim : limit (U : Filter X) x ≤ @limit X (preApproachReflect X) (U : Filter X) x := by
      rw [preApproachReflect_limit]
      refine le_iInf₂ fun B hBU ↦ ?_
      have hBU' : B ∈ U := by
        rw [Filter.mem_grill_iff_compl_notMem, Ultrafilter.mem_coe,
          Ultrafilter.compl_mem_iff_notMem, not_not] at hBU
        exact hBU
      rw [adhSet_eq_iSup_ultrafilter]
      exact le_iSup₂ (f := fun (W : Ultrafilter X) (_ : B ∈ W) ↦ limit (W : Filter X) x) U hBU'
    refine hlim.trans ?_
    rw [@adhSet_eq_iSup_ultrafilter X (preApproachReflect X)]
    exact le_iSup₂ (f := fun (W : Ultrafilter X) (_ : A ∈ W) ↦
      @limit X (preApproachReflect X) (W : Filter X) x) U hUA

/-- Converse preimage adherence criterion for maps into a pseudo-approach space: if
`adhFilter (Filter.comap f G) ≤ adhFilter G ∘ f` for every `G : Filter Y`, then `f` is a
contraction. -/
theorem isContraction_of_adhFilter_comap (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [IsPseudoApproachSpace Y] {f : X → Y}
    (h : ∀ G : Filter Y, adhFilter (Filter.comap f G) ≤ adhFilter G ∘ f) :
    IsContraction f := by
  intro F x
  have hu : ∀ U : Ultrafilter X, limit (U : Filter X) x ≤
      limit ((U.map f : Ultrafilter Y) : Filter Y) (f x) := fun U ↦ by
    have hU : (U : Filter X) ≤ Filter.comap f (U.map f : Filter Y) :=
      Filter.map_le_iff_le_comap.mp le_rfl
    have h2 : adhFilter (Filter.comap f (U.map f : Filter Y)) x ≤
        adhFilter (U.map f : Filter Y) (f x) := h (U.map f : Filter Y) x
    rw [adhFilter_ultrafilter (U.map f)] at h2
    exact (limit_le_adhFilter (U : Filter X) x).trans ((adhFilter_anti hU x).trans h2)
  rw [IsPseudoApproachSpace.limit_eq_iInf_ultrafilter (Filter.map f F) (f x)]
  refine le_iInf₂ fun W hWF ↦ ?_
  have hne : (F ⊓ Filter.comap f (W : Filter Y)).NeBot := by
    rw [Filter.inf_neBot_iff]
    intro s hs t ht
    obtain ⟨u, huW, hut⟩ := Filter.mem_comap.mp ht
    by_contra hdisj
    have hsub : f '' s ⊆ uᶜ := by
      rintro _ ⟨y, hys, rfl⟩ hyu
      exact hdisj ⟨y, hys, hut hyu⟩
    have huc : uᶜ ∈ Filter.map f F := Filter.mem_of_superset (Filter.image_mem_map hs) hsub
    exact W.empty_notMem (Set.inter_compl_self u ▸ Filter.inter_mem huW (hWF huc))
  let U : Ultrafilter X := Ultrafilter.of (F ⊓ Filter.comap f (W : Filter Y))
  have hUF : (U : Filter X) ≤ F := (Ultrafilter.of_le _).trans inf_le_left
  have hUW : (U.map f : Filter Y) ≤ W :=
    (Filter.map_mono ((Ultrafilter.of_le _).trans inf_le_right)).trans Filter.map_comap_le
  have hEq : U.map f = W := Ultrafilter.coe_le_coe.mp hUW
  calc
    limit F x ≤ limit (U : Filter X) x := limit_anti hUF x
    _ ≤ limit ((U.map f : Ultrafilter Y) : Filter Y) (f x) := hu U
    _ = limit (W : Filter Y) (f x) := by rw [hEq]

/-- Converse preimage adherence criterion for maps into a pre-approach space: if
`adhSet (f ⁻¹' A) ≤ adhSet A ∘ f` for every `A : Set Y`, then `f` is a contraction. -/
theorem isContraction_of_adhSet_preimage (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [IsPreApproachSpace Y] {f : X → Y}
    (h : ∀ A : Set Y, adhSet (f ⁻¹' A) ≤ adhSet A ∘ f) :
    IsContraction f := by
  intro F x
  by_cases hF : F.NeBot
  · rw [limit_eq_iInf_grill_adhSet Y (Filter.map f F) (f x)]
    refine le_iInf₂ fun A hAF ↦ ?_
    have hfA : f ⁻¹' A ∈ F.grill := by
      rw [Filter.mem_grill_iff] at hAF ⊢
      intro s hs
      obtain ⟨y, hy⟩ := hAF (f '' s) (Filter.image_mem_map hs)
      rcases hy.1 with ⟨z, hzs, rfl⟩
      exact ⟨z, hzs, hy.2⟩
    have hlim : limit F x ≤ adhSet (f ⁻¹' A) x := by
      rw [adhSet_eq_iSup_grill]
      exact le_iSup₂ (f := fun G (_ : f ⁻¹' A ∈ G.grill) ↦ limit G x) F hfA
    exact hlim.trans (h A x)
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    rw [limit_bot, Filter.map_bot, limit_bot]

/-- Universal property of `preApproachReflect X`: for any pre-approach space `Y`, contractions
`preApproachReflect X → Y` coincide with contractions `X → Y`. -/
theorem isContraction_preApproachReflect_iff (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [IsPreApproachSpace Y] (f : X → Y) :
    @IsContraction X Y (preApproachReflect X) ‹ConvergenceApproachSpace Y› f ↔
      IsContraction f := by
  constructor
  · intro hf
    exact @IsContraction.comp X X Y _ (preApproachReflect X) _ f id hf
      (isContraction_id_preApproachReflect X)
  · intro hf
    refine @isContraction_of_adhSet_preimage X Y (preApproachReflect X) _ _ f fun A x ↦ ?_
    rw [adhSet_preApproachReflect]
    exact preimage_adhSet_le hf A x

private lemma iSup₂_eq_sSup_image {α : Type*} (S : Set α) (f : α → unitInterval) :
    (⨆ a ∈ S, f a) = sSup (f '' S) :=
  le_antisymm (iSup₂_le fun a ha ↦ le_sSup ⟨a, ha, rfl⟩)
    (sSup_le fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ le_iSup₂ (f := fun b _ ↦ f b) a ha)

private lemma iInf₂_eq_sInf_image {α : Type*} (S : Set α) (f : α → unitInterval) :
    (⨅ a ∈ S, f a) = sInf (f '' S) :=
  le_antisymm (le_sInf fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ iInf₂_le (f := fun b _ ↦ f b) a ha)
    (le_iInf₂ fun a ha ↦ sInf_le ⟨a, ha, rfl⟩)

/-- Constant right multiplication distributes over `setFamilyLimsup` for nonempty families. -/
theorem setFamilyLimsup_mul_const {ℱ : Set (Set X)} (hℱ : ℱ.Nonempty)
    (φ : X → unitInterval) (v : unitInterval) :
    setFamilyLimsup ℱ φ * v = setFamilyLimsup ℱ (fun x ↦ φ x * v) := by
  rw [setFamilyLimsup_def, setFamilyLimsup_def]
  have h1 : (⨅ F ∈ ℱ, ⨆ x ∈ F, φ x) =
      sInf ((fun F : Set X ↦ ⨆ x ∈ F, φ x) '' ℱ) := iInf₂_eq_sInf_image ℱ _
  have hsup : ∀ F : Set X, (⨆ x ∈ F, φ x) * v = ⨆ x ∈ F, φ x * v := fun F ↦ by
    rw [iSup₂_eq_sSup_image F φ, iSup₂_eq_sSup_image F (fun x ↦ φ x * v), unitInterval.sSup_mul]
    exact le_antisymm
      (iSup₂_le fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ le_sSup ⟨x, hx, rfl⟩)
      (sSup_le fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ le_iSup₂ (f := fun y _ ↦ y * v) (φ x) ⟨x, hx, rfl⟩)
  rw [h1, unitInterval.sInf_mul (hℱ.image _)]
  apply le_antisymm
  · refine le_iInf₂ fun F hF ↦ ?_
    rw [← hsup F]
    exact iInf₂_le (f := fun y _ ↦ y * v) (⨆ x ∈ F, φ x) ⟨F, hF, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [hsup F]
    exact iInf₂_le (f := fun G _ ↦ ⨆ x ∈ G, φ x * v) F hF

/-- Constant right multiplication distributes over `setFamilyLiminf` for families of nonempty sets.
-/
theorem setFamilyLiminf_mul_const {ℱ : Set (Set X)} (hne : ∀ F ∈ ℱ, F.Nonempty)
    (φ : X → unitInterval) (v : unitInterval) :
    setFamilyLiminf ℱ φ * v = setFamilyLiminf ℱ (fun x ↦ φ x * v) := by
  rw [setFamilyLiminf_def, setFamilyLiminf_def]
  have h1 : (⨆ F ∈ ℱ, ⨅ x ∈ F, φ x) =
      sSup ((fun F : Set X ↦ ⨅ x ∈ F, φ x) '' ℱ) := iSup₂_eq_sSup_image ℱ _
  have hinf : ∀ F ∈ ℱ, (⨅ x ∈ F, φ x) * v = ⨅ x ∈ F, φ x * v := fun F hF ↦ by
    rw [iInf₂_eq_sInf_image F φ, unitInterval.sInf_mul ((hne F hF).image φ)]
    exact le_antisymm
      (le_iInf₂ fun x hx ↦ iInf₂_le (f := fun y _ ↦ y * v) (φ x) ⟨x, hx, rfl⟩)
      (le_iInf₂ fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ iInf₂_le (f := fun y _ ↦ φ y * v) x hx)
  rw [h1, unitInterval.sSup_mul]
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [hinf F hF]
    exact le_iSup₂ (f := fun G _ ↦ ⨅ x ∈ G, φ x * v) F hF
  · refine iSup₂_le fun F hF ↦ ?_
    rw [← hinf F hF]
    exact le_iSup₂ (f := fun y _ ↦ y * v) (⨅ x ∈ F, φ x) ⟨F, hF, rfl⟩

/-- Constant denominator residuum distributes over `setFamilyLimsup` for families of nonempty sets.
-/
theorem setFamilyLimsup_res_const {ℱ : Set (Set X)} (hne : ∀ F ∈ ℱ, F.Nonempty)
    (φ : X → unitInterval) (v : unitInterval) :
    unitInterval.res (setFamilyLimsup ℱ φ) v =
      setFamilyLimsup ℱ (fun x ↦ unitInterval.res (φ x) v) := by
  rw [setFamilyLimsup_def, setFamilyLimsup_def]
  have h1 : (⨅ F ∈ ℱ, ⨆ x ∈ F, φ x) =
      sInf ((fun F : Set X ↦ ⨆ x ∈ F, φ x) '' ℱ) := iInf₂_eq_sInf_image ℱ _
  have hsup : ∀ F ∈ ℱ, unitInterval.res (⨆ x ∈ F, φ x) v =
      ⨆ x ∈ F, unitInterval.res (φ x) v := fun F hF ↦ by
    rw [iSup₂_eq_sSup_image F φ, unitInterval.sSup_res ((hne F hF).image φ)]
    exact le_antisymm
      (iSup₂_le fun _ ⟨x, hx, hEq⟩ ↦
        hEq ▸ le_iSup₂ (f := fun y _ ↦ unitInterval.res (φ y) v) x hx)
      (iSup₂_le fun x hx ↦
        le_iSup₂ (f := fun y _ ↦ unitInterval.res y v) (φ x) ⟨x, hx, rfl⟩)
  rw [h1, unitInterval.sInf_res]
  apply le_antisymm
  · refine le_iInf₂ fun F hF ↦ ?_
    rw [← hsup F hF]
    exact iInf₂_le (f := fun y _ ↦ unitInterval.res y v) (⨆ x ∈ F, φ x) ⟨F, hF, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [hsup F hF]
    exact iInf₂_le (f := fun G _ ↦ ⨆ x ∈ G, unitInterval.res (φ x) v) F hF

/-- Constant denominator residuum distributes over `setFamilyLiminf` for nonempty families. -/
theorem setFamilyLiminf_res_const {ℱ : Set (Set X)} (hℱ : ℱ.Nonempty)
    (φ : X → unitInterval) (v : unitInterval) :
    unitInterval.res (setFamilyLiminf ℱ φ) v =
      setFamilyLiminf ℱ (fun x ↦ unitInterval.res (φ x) v) := by
  rw [setFamilyLiminf_def, setFamilyLiminf_def]
  have h1 : (⨆ F ∈ ℱ, ⨅ x ∈ F, φ x) =
      sSup ((fun F : Set X ↦ ⨅ x ∈ F, φ x) '' ℱ) := iSup₂_eq_sSup_image ℱ _
  have hinf : ∀ F : Set X, unitInterval.res (⨅ x ∈ F, φ x) v =
      ⨅ x ∈ F, unitInterval.res (φ x) v := fun F ↦ by
    rw [iInf₂_eq_sInf_image F φ, unitInterval.sInf_res]
    exact le_antisymm
      (le_iInf₂ fun x hx ↦ iInf₂_le (f := fun y _ ↦ unitInterval.res y v) (φ x) ⟨x, hx, rfl⟩)
      (le_iInf₂ fun _ ⟨x, hx, hEq⟩ ↦
        hEq ▸ iInf₂_le (f := fun y _ ↦ unitInterval.res (φ y) v) x hx)
  rw [h1, unitInterval.sSup_res (hℱ.image _)]
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [hinf F]
    exact le_iSup₂ (f := fun G _ ↦ ⨅ x ∈ G, unitInterval.res (φ x) v) F hF
  · refine iSup₂_le fun F hF ↦ ?_
    rw [← hinf F]
    exact le_iSup₂ (f := fun y _ ↦ unitInterval.res y v) (⨅ x ∈ F, φ x) ⟨F, hF, rfl⟩

end PreApproachAndAdherence

section UnitIntervalApproach

open unitInterval

attribute [local instance] instConvergenceApproachSpaceUnitInterval

private lemma res_iSup_prop {α : Type*} {p : α → Prop} (v : unitInterval)
    (f : ∀ a, p a → unitInterval) :
    res v (⨆ a, ⨆ h : p a, f a h) = ⨅ a, ⨅ h : p a, res v (f a h) := by
  apply le_antisymm
  · exact le_iInf fun a ↦ le_iInf fun h ↦ res_anti_right v (le_iSup₂ a h)
  · rw [← mul_le_iff_le_res, mul_comm, mul_le_iff_le_res]
    refine iSup₂_le fun a h ↦ ?_
    rw [← mul_le_iff_le_res, mul_comm, mul_le_iff_le_res]
    exact iInf₂_le a h

/-- Formula for `λ_V(F)(v)` as residuum against the grill supremum of set infima. -/
theorem limit_unitInterval_eq_res_iSup_grill_sInf (F : Filter unitInterval) (v : unitInterval) :
    @limit unitInterval instConvergenceApproachSpaceUnitInterval F v =
      res v (⨆ A ∈ F.grill, sInf A) := by
  rw [limit_unitInterval_eq_iInf_grill, res_iSup_prop]

/-- Formula for `λ_V(F)(v)` via `setFamilyLiminf F.grill id`. -/
theorem limit_unitInterval_eq_res_setFamilyLiminf_grill (F : Filter unitInterval)
    (v : unitInterval) :
    @limit unitInterval instConvergenceApproachSpaceUnitInterval F v =
      res v (setFamilyLiminf F.grill id) := by
  rw [limit_unitInterval_eq_res_iSup_grill_sInf, setFamilyLiminf_def]
  congr 1
  refine iSup_congr fun A ↦ iSup_congr fun _ ↦ le_antisymm
    (le_iInf₂ fun a ha ↦ sInf_le ha) (le_sInf fun a ha ↦ iInf₂_le a ha)

/-- Explicit diagonal inequality on `unitInterval`. -/
theorem res_sInf_adhLevel_mul_le (A : Set unitInterval) (v ε : unitInterval) :
    res v (sInf (@adhLevel unitInterval instConvergenceApproachSpaceUnitInterval A ε)) * ε ≤
      res v (sInf A) := by
  by_cases hA : A.Nonempty
  · have hBne : (@adhLevel unitInterval instConvergenceApproachSpaceUnitInterval A ε).Nonempty :=
      ⟨sInf A * ε, by rw [adhLevel_unitInterval_eq hA]; exact Set.mem_Ici.mpr le_rfl⟩
    have hdiag := isApproachSpace_unitInterval.diagonal A v ε
    rwa [adhSet_unitInterval hA, adhSet_unitInterval hBne] at hdiag
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    have h1 : (⊤ : unitInterval) = 1 := rfl
    rw [sInf_empty, h1, res_one]
    by_cases hε : ε = 0
    · subst hε; rw [mul_zero]; exact bot_le
    · have hεpos : 0 < ε := unitInterval.pos_iff_ne_zero.mpr hε
      have hB : @adhLevel unitInterval instConvergenceApproachSpaceUnitInterval ∅ ε = ∅ := by
        ext w
        simp only [mem_adhLevel_iff, adhSet_empty, Pi.bot_apply, Set.mem_empty_iff_false,
          iff_false, not_le]
        exact hεpos
      rw [hB, sInf_empty, h1, res_one]
      exact unitInterval.mul_le_left

/-- Lemma 7 (`lem:adhinV`, `APinCaprevisedApril25.tex:682-688`): subset adherence in
`unitInterval` for any nonempty `A : Set unitInterval`. -/
theorem adhSet_unitInterval_eq {A : Set unitInterval} (hA : A.Nonempty) (v : unitInterval) :
    @adhSet unitInterval instConvergenceApproachSpaceUnitInterval A v = res v (sInf A) :=
  adhSet_unitInterval hA v

/-- Corollary 8 (`cor:Vap`, `APinCaprevisedApril25.tex:725-728`): `(unitInterval, λ_V)` is an
approach space. -/
theorem isApproachSpace_unitInterval_thm :
    @IsApproachSpace unitInterval instConvergenceApproachSpaceUnitInterval :=
  isApproachSpace_unitInterval

end UnitIntervalApproach

end Papers.arxiv_2506_10951
