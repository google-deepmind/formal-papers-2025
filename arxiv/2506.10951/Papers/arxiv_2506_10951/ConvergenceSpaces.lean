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

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.ConvergenceMetric
public import PaperLib.Topology.ApproachSpace.Quantale


/-!
# Convergence Spaces and Quantale Preliminaries

This module formalizes Sections 1.1 and the quantale/asymptotic part of Section 1.2 of Frédéric
Mynard, *"On (pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`).

## Main declarations

- **§1.1 Convergence spaces**:
  - `Papers.arxiv_2506_10951.meshing_iff_inf_neBot`,
    `Papers.arxiv_2506_10951.mem_grill_iff_exists_ultrafilter`: meshing and grill
    characterizations.
  - `Papers.arxiv_2506_10951.adherenceFilter`,
    `Papers.arxiv_2506_10951.adherenceFilter_principal`,
    `Papers.arxiv_2506_10951.adherenceFilter_eq_iUnion_neBot`,
    `Papers.arxiv_2506_10951.adherenceFilter_eq_iUnion_le`,
    `Papers.arxiv_2506_10951.adherenceFilter_eq_iUnion_ultrafilter`,
    `Papers.arxiv_2506_10951.adherence_eq_iUnion_grill`,
    `Papers.arxiv_2506_10951.adherence_eq_iUnion_mem`,
    `Papers.arxiv_2506_10951.adherence_eq_iUnion_ultrafilter`: filter and subset adherence
    formulas.
  - `Papers.arxiv_2506_10951.isChoquetSpace_iff_eq_iInter_ultrafilter`,
    `Papers.arxiv_2506_10951.choquetModification_eq_iInter_ultrafilter`,
    `Papers.arxiv_2506_10951.choquetModification_eq_iInter_adherenceFilter`,
    `Papers.arxiv_2506_10951.pretopologicalModification_eq_adherenceLimit`,
    `Papers.arxiv_2506_10951.pretopologicalModification_eq_iInter_adherence`,
    `Papers.arxiv_2506_10951.adherence_pretopologicalModification`,
    `Papers.arxiv_2506_10951.topologicalModification_eq_topologicalLimit`,
    `Papers.arxiv_2506_10951.topologicalModification_minimal`,
    `Papers.arxiv_2506_10951.topologicalModification_eq_iInter_closure`,
    `Papers.arxiv_2506_10951.isOpenConv`,
    `Papers.arxiv_2506_10951.isOpenConv_iff_isClosed_compl`,
    `Papers.arxiv_2506_10951.isTopological_iff_adherence_idem`: pseudotopological,
    pretopological, and topological modifications together with open/closed set duality.
- **§1.2 Quantale isomorphism and set-family asymptotics**:
  - `Papers.arxiv_2506_10951.negLogToENNRealDual`,
    `Papers.arxiv_2506_10951.expNegEDistOrderIso`,
    `Papers.arxiv_2506_10951.expNegEDistOrderIso_add`,
    `Papers.arxiv_2506_10951.negLogToENNRealDual_mul`,
    `Papers.arxiv_2506_10951.negLogToENNRealDual_sInf`,
    `Papers.arxiv_2506_10951.negLogToENNRealDual_sSup`: quantale isomorphism between
    `([0, 1], *)` and `([0, ∞], +)ᵒᵈ`.
  - `Papers.arxiv_2506_10951.unitLiminf_ultrafilter_eq_unitLimsup`,
    `Papers.arxiv_2506_10951.setFamilyLiminf`,
    `Papers.arxiv_2506_10951.setFamilyLimsup`,
    `Papers.arxiv_2506_10951.setFamilyLiminf_mono`,
    `Papers.arxiv_2506_10951.setFamilyLimsup_anti`: set-family lower/upper limits and
    ultrafilter complete distributivity.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`):
  - §1.1 (L143–295): `eq:adherence` (`adherenceFilter_eq_iUnion_neBot`,
    `adherenceFilter_eq_iUnion_le`, `adherenceFilter_eq_iUnion_ultrafilter`),
    `eq:pseudotop` (`isChoquetSpace_iff_eq_iInter_ultrafilter`),
    `eq:Sreflector` (`choquetModification_eq_iInter_ultrafilter`,
    `choquetModification_eq_iInter_adherenceFilter`),
    `eq:S0adh` (`pretopologicalModification_eq_adherenceLimit`,
    `pretopologicalModification_eq_iInter_adherence`),
    `eq:Tclosure` (`topologicalModification_eq_iInter_closure`,
    `topologicalModification_eq_topologicalLimit`), and open/closed duality (`isOpenConv`,
    `isOpenConv_iff_isClosed_compl`, `isClosed_conv_iff_forall_mem`,
    `isOpen_cechClosureTopology_adherence_iff`, `isTopological_iff_adherence_idem`).
  - §1.2 (L335–338, L534–563): quantale isomorphism `-\ln : ([0, 1], \times) \to
    ([0, \infty], +)^{op}` (`expNegEDistOrderIso`, `expNegEDistOrderIso_add`,
    `expNegEDistOrderIso_sInf`, `expNegEDistOrderIso_sSup`, `negLogToENNRealDual_mul`,
    `negLogToENNRealDual_sInf`, `negLogToENNRealDual_sSup`), `eq:CDultra`
    (`unitLiminf_ultrafilter_eq_unitLimsup`), and `eq:liminfmonotone` (`setFamilyLiminf`,
    `setFamilyLimsup`, `setFamilyLiminf_mono`, `setFamilyLimsup_anti`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology

section ConvergenceSpaces

open FilterConvergence

variable {X Y : Type*}

/-- Two filters `F` and `G` mesh (`F.sets ⊆ G.grill`) iff `(F ⊓ G).NeBot`. -/
theorem meshing_iff_inf_neBot {F G : Filter X} : F.sets ⊆ G.grill ↔ (F ⊓ G).NeBot := by
  rw [Filter.inf_neBot_iff]
  refine ⟨fun h s hs t ht ↦ ?_, fun h s hs ↦ Filter.mem_grill_iff.mpr fun t ht ↦ ?_⟩
  · obtain ⟨x, hxt, hxs⟩ := Filter.mem_grill_iff.mp (h hs) t ht
    exact ⟨x, hxs, hxt⟩
  · obtain ⟨x, hxs, hxt⟩ := h hs ht
    exact ⟨x, hxt, hxs⟩

/-- A set belongs to `F.grill` iff it belongs to some ultrafilter finer than `F`. -/
theorem mem_grill_iff_exists_ultrafilter {F : Filter X} {A : Set X} :
    A ∈ F.grill ↔ ∃ U : Ultrafilter X, (U : Filter X) ≤ F ∧ A ∈ U := by
  rw [Filter.mem_grill_iff_inf_principal_neBot]
  constructor
  · intro _
    exact ⟨Ultrafilter.of (F ⊓ 𝓟 A), (Ultrafilter.of_le _).trans inf_le_left,
      (Ultrafilter.of_le _) (Filter.mem_inf_of_right (Filter.mem_principal_self A))⟩
  · rintro ⟨U, hUF, hUA⟩
    exact U.neBot.mono (le_inf hUF (Filter.le_principal_iff.mpr hUA))

/-- Adherence of a filter `F` under a filter limit operator `L`:
`x ∈ adherenceFilter L F ↔ ∃ G : Filter X, (G ⊓ F).NeBot ∧ x ∈ L G`. -/
@[expose]
def adherenceFilter (L : Filter X → Set X) (F : Filter X) : Set X :=
  {x : X | ∃ G : Filter X, (G ⊓ F).NeBot ∧ x ∈ L G}

/-- Definitional unfolding of `adherenceFilter`. -/
lemma adherenceFilter_def (L : Filter X → Set X) (F : Filter X) :
    adherenceFilter L F = {x : X | ∃ G : Filter X, (G ⊓ F).NeBot ∧ x ∈ L G} := rfl

@[simp, grind =]
lemma mem_adherenceFilter_iff {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ adherenceFilter L F ↔ ∃ G : Filter X, (G ⊓ F).NeBot ∧ x ∈ L G := Iff.rfl

/-- Adherence of a principal filter `𝓟 A` equals `FilterConvergence.adherence L A`. -/
theorem adherenceFilter_principal (L : Filter X → Set X) (A : Set X) :
    adherenceFilter L (𝓟 A) = FilterConvergence.adherence L A := by
  ext x
  simp only [mem_adherenceFilter_iff, mem_adherence_iff,
    Filter.mem_grill_iff_inf_principal_neBot]

/-- Meshing-union formula for `adherenceFilter`. -/
theorem adherenceFilter_eq_iUnion_neBot (L : Filter X → Set X) (F : Filter X) :
    adherenceFilter L F = ⋃ (G : Filter X) (_ : (G ⊓ F).NeBot), L G := by
  ext x; simp [mem_adherenceFilter_iff]

/-- Finer-proper-filter union formula for `adherenceFilter`. -/
theorem adherenceFilter_eq_iUnion_le {L : Filter X → Set X} (hL : IsPreconvergence L)
    (F : Filter X) :
    adherenceFilter L F = ⋃ (G : Filter X) (_ : G.NeBot) (_ : G ≤ F), L G := by
  ext x
  simp only [mem_adherenceFilter_iff, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨G, hGF, hxG⟩ ↦ ⟨G ⊓ F, hGF, inf_le_right, hL inf_le_left hxG⟩,
    fun ⟨G, hG, hGF, hxG⟩ ↦ ⟨G, by rwa [inf_of_le_left hGF], hxG⟩⟩

/-- Ultrafilter union formula for `adherenceFilter`. -/
theorem adherenceFilter_eq_iUnion_ultrafilter {L : Filter X → Set X} (hL : IsPreconvergence L)
    (F : Filter X) :
    adherenceFilter L F = ⋃ (U : Ultrafilter X) (_ : (U : Filter X) ≤ F), L (U : Filter X) := by
  ext x
  simp only [mem_adherenceFilter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨G, hGF, hxG⟩
    let U : Ultrafilter X := Ultrafilter.of (G ⊓ F)
    exact ⟨U, (Ultrafilter.of_le _).trans inf_le_right,
      hL ((Ultrafilter.of_le _).trans inf_le_left) hxG⟩
  · rintro ⟨U, hUF, hxU⟩
    exact ⟨U, by rw [inf_of_le_left hUF]; exact U.neBot, hxU⟩

/-- Grill union formula for `FilterConvergence.adherence`. -/
theorem adherence_eq_iUnion_grill (L : Filter X → Set X) (A : Set X) :
    adherence L A = ⋃ (G : Filter X) (_ : A ∈ G.grill), L G := by
  ext x; simp [mem_adherence_iff]

/-- Proper-filter membership union formula for `FilterConvergence.adherence`. -/
theorem adherence_eq_iUnion_mem {L : Filter X → Set X} (hL : IsPreconvergence L) (A : Set X) :
    adherence L A = ⋃ (G : Filter X) (_ : G.NeBot) (_ : A ∈ G), L G := by
  rw [← adherenceFilter_principal, adherenceFilter_eq_iUnion_le hL]
  ext x; simp only [Set.mem_iUnion, exists_prop, Filter.le_principal_iff]

/-- Ultrafilter union formula for `FilterConvergence.adherence`. -/
theorem adherence_eq_iUnion_ultrafilter {L : Filter X → Set X} (hL : IsPreconvergence L)
    (A : Set X) :
    adherence L A = ⋃ (U : Ultrafilter X) (_ : A ∈ U), L (U : Filter X) := by
  rw [← adherenceFilter_principal, adherenceFilter_eq_iUnion_ultrafilter hL]
  ext x; simp only [Set.mem_iUnion, exists_prop, Filter.le_principal_iff, Ultrafilter.mem_coe]

/-- Characterization of `IsChoquetSpace` as ultrafilter-intersection determination. -/
theorem isChoquetSpace_iff_eq_iInter_ultrafilter {L : Filter X → Set X} :
    IsChoquetSpace L ↔ IsKentSpace L ∧
      ∀ F : Filter X, L F = ⋂ (U : Ultrafilter X) (_ : (U : Filter X) ≤ F), L (U : Filter X) := by
  rw [isChoquetSpace_iff]
  refine ⟨fun ⟨hK, hU⟩ ↦ ⟨hK, fun F ↦ Set.Subset.antisymm (Set.subset_iInter₂ fun U hUF ↦
      hK.1 hUF) fun x hx ↦ hU fun U hUF ↦ Set.mem_iInter₂.mp hx U hUF⟩,
    fun ⟨hK, hEq⟩ ↦ ⟨hK, fun F x hx ↦ (hEq F).symm ▸ Set.mem_iInter₂.mpr hx⟩⟩

/-- Ultrafilter intersection formula for `choquetModification`. -/
theorem choquetModification_eq_iInter_ultrafilter (L : Filter X → Set X) (F : Filter X) :
    choquetModification L F =
      ⋂ (U : Ultrafilter X) (_ : (U : Filter X) ≤ F), L (U : Filter X) := by
  ext x; simp [mem_choquetModification_iff]

/-- Adherence-intersection formula for `choquetModification`. -/
theorem choquetModification_eq_iInter_adherenceFilter {L : Filter X → Set X}
    (hL : IsPreconvergence L) (F : Filter X) :
    choquetModification L F =
      ⋂ (G : Filter X) (_ : (G ⊓ F).NeBot), adherenceFilter L G := by
  ext x
  simp only [mem_choquetModification_iff, Set.mem_iInter]
  constructor
  · intro hx G hGF
    let U : Ultrafilter X := Ultrafilter.of (G ⊓ F)
    rw [adherenceFilter_eq_iUnion_ultrafilter hL]
    exact Set.mem_iUnion₂.mpr ⟨U, (Ultrafilter.of_le _).trans inf_le_left,
      hx U ((Ultrafilter.of_le _).trans inf_le_right)⟩
  · intro hx U hUF
    have hUadh := hx (U : Filter X) (by rw [inf_of_le_left hUF]; exact U.neBot)
    rw [adherenceFilter_eq_iUnion_ultrafilter hL] at hUadh
    obtain ⟨W, hWU, hxW⟩ := Set.mem_iUnion₂.mp hUadh
    exact Ultrafilter.coe_le_coe.mp hWU ▸ hxW

/-- `pretopologicalModification L` coincides with `adherenceLimit (adherence L)`. -/
theorem pretopologicalModification_eq_adherenceLimit (L : Filter X → Set X) :
    pretopologicalModification L = adherenceLimit (adherence L) := by
  ext F x
  rw [mem_pretopologicalModification_iff, mem_adherenceLimit_iff]
  constructor
  · intro hF A hAF
    by_contra hx
    have hAc : Aᶜ ∈ nhds L x := by
      rw [mem_nhds_iff]
      intro G hxG
      by_contra hnot
      exact hx (mem_adherence_iff.mpr ⟨G, Filter.mem_grill_iff_compl_notMem.mpr hnot, hxG⟩)
    exact Filter.mem_grill_iff_compl_notMem.mp hAF (hF hAc)
  · intro hA s hs
    by_contra hnot
    have hsc : sᶜ ∈ F.grill := Filter.mem_grill_iff_compl_notMem.mpr (by simpa only [compl_compl])
    obtain ⟨G, hscG, hxG⟩ := mem_adherence_iff.mp (hA sᶜ hsc)
    exact Filter.mem_grill_iff_compl_notMem.mp hscG
      (by simpa only [compl_compl] using mem_nhds_iff.mp hs G hxG)

/-- Principal-adherence intersection formula for `pretopologicalModification`. -/
theorem pretopologicalModification_eq_iInter_adherence (L : Filter X → Set X) (F : Filter X) :
    pretopologicalModification L F = ⋂ A ∈ F.grill, adherence L A := by
  ext x
  rw [pretopologicalModification_eq_adherenceLimit, mem_adherenceLimit_iff]
  simp only [Set.mem_iInter]

/-- Pretopological modification preserves principal adherences when `L` is centered. -/
theorem adherence_pretopologicalModification {L : Filter X → Set X} (hL : IsCentered L) :
    adherence (pretopologicalModification L) = adherence L := by
  rw [pretopologicalModification_eq_adherenceLimit]
  exact adherence_adherenceLimit (isCechClosureOp_iff_isAdherenceOp_and_subset.mpr
    ⟨isAdherenceOp_adherence L, fun U x hxU ↦
      mem_adherence_iff.mpr ⟨pure x, fun S hS ↦ ⟨x, hS, hxU⟩, hL x⟩⟩)

/-- Closedness equivalence for preconvergences: `IsClosed L A ↔ ∀ F, F.NeBot → A ∈ F → L F ⊆ A`.
-/
theorem isClosed_conv_iff_forall_mem {L : Filter X → Set X} (hL : IsPreconvergence L)
    {A : Set X} :
    FilterConvergence.IsClosed L A ↔ ∀ F : Filter X, F.NeBot → A ∈ F → L F ⊆ A := by
  rw [isClosed_iff]
  refine ⟨fun h F hF hAF x hx ↦ h ?_ hx, fun h F hAF x hx ↦ ?_⟩
  · rw [Filter.mem_grill_iff_inf_principal_neBot, inf_of_le_left (Filter.le_principal_iff.mpr hAF)]
    exact hF
  · exact h (F ⊓ 𝓟 A) (Filter.mem_grill_iff_inf_principal_neBot.mp hAF)
      (Filter.mem_inf_of_right (Filter.mem_principal_self A)) (hL inf_le_left hx)

/-- Open subset under a filter limit operator `L`: `(L F ∩ U).Nonempty → U ∈ F`. -/
@[expose]
def isOpenConv (L : Filter X → Set X) (U : Set X) : Prop :=
  ∀ ⦃F : Filter X⦄, (L F ∩ U).Nonempty → U ∈ F

@[grind =]
lemma isOpenConv_iff {L : Filter X → Set X} {U : Set X} :
    isOpenConv L U ↔ ∀ ⦃F : Filter X⦄, (L F ∩ U).Nonempty → U ∈ F := Iff.rfl

/-- A subset is `L`-open iff its complement is `L`-closed. -/
theorem isOpenConv_iff_isClosed_compl {L : Filter X → Set X} {U : Set X} :
    isOpenConv L U ↔ FilterConvergence.IsClosed L Uᶜ := by
  rw [isOpenConv_iff, isClosed_iff]
  constructor
  · intro h F hUc x hx
    by_contra hxU
    have hxU' : x ∈ U := by simpa using hxU
    exact Filter.mem_grill_iff_compl_notMem.mp hUc
      (by simpa only [compl_compl] using h ⟨x, hx, hxU'⟩)
  · intro h F ⟨x, hxF, hxU⟩
    by_contra hUF
    have hUc : Uᶜ ∈ F.grill := Filter.mem_grill_iff_compl_notMem.mpr (by simpa only [compl_compl])
    exact h hUc hxF hxU

/-- The open sets of `cechClosureTopology (adherence L)` coincide with `isOpenConv L`. -/
theorem isOpen_cechClosureTopology_adherence_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    {U : Set X} :
    @_root_.IsOpen X
      (TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL)) U ↔
      isOpenConv L U := by
  let _ := TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL)
  rw [← isClosed_compl_iff, isClosed_cechClosureTopology_adherence_iff hL,
    isOpenConv_iff_isClosed_compl]

/-- Openness under `topologicalLimit X` recovers topological openness. -/
theorem isOpenConv_topologicalLimit_iff [TopologicalSpace X] {U : Set X} :
    isOpenConv (topologicalLimit X) U ↔ IsOpen U := by
  rw [isOpenConv_iff, isOpen_iff_mem_nhds]
  exact ⟨fun h x hx ↦ h ⟨x, mem_topologicalLimit_iff.mpr le_rfl, hx⟩,
    fun h F ⟨x, hxF, hxU⟩ ↦ hxF (h x hxU)⟩

/-- Topological modification equals `topologicalLimit` of `cechClosureTopology (adherence L)`. -/
theorem topologicalModification_eq_topologicalLimit {L : Filter X → Set X} (hL : IsKentSpace L) :
    topologicalModification L =
      @topologicalLimit X
        (TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL)) :=
  (topologicalLimit_cechClosureTopology_adherence hL).symm

/-- Universal property of `topologicalModification`: finest topological convergence coarser than
`L`. -/
theorem topologicalModification_minimal {L : Filter X → Set X} (τ : TopologicalSpace X)
    (hfin : IsFiner L (@topologicalLimit X τ)) :
    IsFiner (topologicalModification L) (@topologicalLimit X τ) := by
  intro F x hx
  rw [@mem_topologicalLimit_iff_opens X τ]
  intro U hU hxU
  by_contra hUF
  have hUc : Uᶜ ∈ F.grill := Filter.mem_grill_iff_compl_notMem.mpr (by simpa only [compl_compl])
  have hcl : FilterConvergence.IsClosed L Uᶜ := by
    intro G hGc y hyG
    by_contra hyU
    have hyU' : y ∈ U := by simpa using hyU
    have hUG : U ∈ G := (@mem_topologicalLimit_iff_opens X τ G y).mp (hfin G hyG) U hU hyU'
    exact Filter.mem_grill_iff_compl_notMem.mp hGc (by simpa only [compl_compl] using hUG)
  exact hx Uᶜ hUc hcl hxU

/-- Principal adherence is always contained in induced topological closure. -/
theorem adherence_subset_closure (L : Filter X → Set X) (A : Set X) :
    adherence L A ⊆ FilterConvergence.closure L A :=
  ((isAdherenceOp_adherence L).monotone (subset_closure L A)).trans
    (isClosed_iff_adherence_subset.mp (isClosed_closure L A))

/-- Closure-intersection formula for `topologicalModification`. -/
theorem topologicalModification_eq_iInter_closure (L : Filter X → Set X) (F : Filter X) :
    topologicalModification L F = ⋂ A ∈ F.grill, FilterConvergence.closure L A := by
  ext x
  simp only [mem_topologicalModification_iff, Set.mem_iInter, mem_closure_iff]
  exact ⟨fun h A hAF B hBcl hAB ↦ h B (Filter.grill_mono_set hAB hAF) hBcl,
    fun h A hAF hAcl ↦ h A hAF A hAcl Set.Subset.rfl⟩

/-- Adherence under `topologicalLimit X` coincides with topological closure. -/
theorem adherence_topologicalLimit_eq_closure [TopologicalSpace X] (A : Set X) :
    adherence (topologicalLimit X) A = _root_.closure A := by
  ext x
  rw [mem_adherence_iff, _root_.mem_closure_iff_nhds]
  refine ⟨fun ⟨F, hAF, hxF⟩ t ht ↦ ?_, fun h ↦ ⟨𝓝 x, Filter.mem_grill_iff.mpr fun t ht ↦ ?_,
    mem_topologicalLimit_iff.mpr le_rfl⟩⟩
  · exact Filter.mem_grill_iff.mp hAF t (mem_topologicalLimit_iff.mp hxF ht)
  · exact h t ht

/-- When `adherence L` is idempotent on a pretopological space, `adherence L = closure L`. -/
theorem adherence_eq_closure_of_idem {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L)
    (hidem : ∀ A : Set X, adherence L (adherence L A) = adherence L A) (A : Set X) :
    adherence L A = FilterConvergence.closure L A :=
  Set.Subset.antisymm (adherence_subset_closure L A)
    (closure_minimal (isClosed_iff_adherence_subset.mpr (hidem A).le)
      ((isCechClosureOp_adherence hL.1).subset A))

/-- A pretopological convergence operator is topological iff its adherence operator is
idempotent. -/
theorem isTopological_iff_adherence_idem {L : Filter X → Set X} (hL : IsPretopologicalSpace L) :
    (∃ τ : TopologicalSpace X, L = @topologicalLimit X τ) ↔
      ∀ A : Set X, adherence L (adherence L A) = adherence L A := by
  constructor
  · rintro ⟨τ, rfl⟩ A
    simp only [adherence_topologicalLimit_eq_closure, closure_closure]
  · intro hidem
    refine ⟨TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL.1),
      ?_⟩
    rw [topologicalLimit_cechClosureTopology_adherence hL.1]
    have hEq : topologicalModification L = adherenceLimit (adherence L) := by
      ext F x
      rw [topologicalModification_eq_iInter_closure, mem_adherenceLimit_iff]
      simp only [Set.mem_iInter, ← adherence_eq_closure_of_idem hL hidem]
    rw [hEq, adherenceLimit_adherence hL]

end ConvergenceSpaces

section QuantaleAndAsymptotics

open ConvergenceApproachSpace unitInterval

/-- Inverse map `v ↦ toDual (-log v)` from `unitInterval` to `ENNRealᵒᵈ`, sending `0 ↦ ⊤`. -/
@[expose]
noncomputable def negLogToENNRealDual (v : unitInterval) : ENNRealᵒᵈ :=
  if (v : ℝ) = 0 then OrderDual.toDual (⊤ : ENNReal)
  else OrderDual.toDual (ENNReal.ofReal (-Real.log (v : ℝ)))

/-- Quantale order isomorphism `ENNRealᵒᵈ ≃o unitInterval` given by `d ↦ exp(-d)` and
`v ↦ -log v`. -/
@[expose]
noncomputable def expNegEDistOrderIso : ENNRealᵒᵈ ≃o unitInterval where
  toFun d := expNegEDist (OrderDual.ofDual d)
  invFun := negLogToENNRealDual
  left_inv d := by
    dsimp only
    rcases eq_or_ne (OrderDual.ofDual d) ⊤ with hd | hd
    · have hd' : d = OrderDual.toDual ⊤ := hd
      subst hd'
      rw [OrderDual.ofDual_toDual, expNegEDist_top, negLogToENNRealDual,
        ite_eq_left Set.Icc.coe_zero]
    · have hpos : (0 : ℝ) < (expNegEDist (OrderDual.ofDual d) : ℝ) := by
        rw [expNegEDist_def, ite_eq_right hd]
        exact Real.exp_pos _
      rw [negLogToENNRealDual, ite_eq_right hpos.ne', expNegEDist_def, ite_eq_right hd,
        Real.log_exp, neg_neg, ENNReal.ofReal_toReal hd, OrderDual.toDual_ofDual]
  right_inv v := by
    ext
    dsimp only
    rw [negLogToENNRealDual]
    split_ifs with hv
    · rw [OrderDual.ofDual_toDual, expNegEDist_top, Set.Icc.coe_zero, hv]
    · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv)
      have hneg : 0 ≤ -Real.log (v : ℝ) := neg_nonneg.mpr (Real.log_nonpos v.2.1 v.2.2)
      rw [OrderDual.ofDual_toDual, expNegEDist_def, ite_eq_right ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hneg, neg_neg, Real.exp_log hvpos]
  map_rel_iff' {a b} := by
    refine ⟨fun hab ↦ ?_, fun hab ↦ expNegEDist_anti (OrderDual.ofDual_le_ofDual.mpr hab)⟩
    change expNegEDist (OrderDual.ofDual a) ≤ expNegEDist (OrderDual.ofDual b) at hab
    rcases eq_or_ne (OrderDual.ofDual a) ⊤ with ha | ha
    · have ha' : a = OrderDual.toDual ⊤ := ha
      subst ha'
      exact bot_le
    · have hapos : 0 < (expNegEDist (OrderDual.ofDual a) : ℝ) := by
        rw [expNegEDist_def, ite_eq_right ha]
        exact Real.exp_pos _
      have hbpos : 0 < (expNegEDist (OrderDual.ofDual b) : ℝ) :=
        lt_of_lt_of_le hapos (Subtype.coe_le_coe.mpr hab)
      have hb : OrderDual.ofDual b ≠ ⊤ := fun hbt ↦ by
        rw [hbt, expNegEDist_top, Set.Icc.coe_zero] at hbpos
        exact lt_irrefl 0 hbpos
      rw [← Subtype.coe_le_coe, expNegEDist_def, ite_eq_right ha, expNegEDist_def,
        ite_eq_right hb] at hab
      have hle : (OrderDual.ofDual b).toReal ≤ (OrderDual.ofDual a).toReal := by
        linarith [Real.exp_le_exp.mp hab]
      exact OrderDual.ofDual_le_ofDual.mp ((ENNReal.toReal_le_toReal hb ha).mp hle)

@[simp, grind =]
lemma expNegEDistOrderIso_apply (d : ENNRealᵒᵈ) :
    expNegEDistOrderIso d = expNegEDist (OrderDual.ofDual d) := rfl

@[simp, grind =]
lemma expNegEDistOrderIso_symm_apply (v : unitInterval) :
    expNegEDistOrderIso.symm v = negLogToENNRealDual v := rfl

/-- `expNegEDistOrderIso` sends `+` on `ENNReal` to `*` on `unitInterval`. -/
theorem expNegEDistOrderIso_add (a b : ENNReal) :
    expNegEDistOrderIso (OrderDual.toDual (a + b)) =
      expNegEDistOrderIso (OrderDual.toDual a) * expNegEDistOrderIso (OrderDual.toDual b) :=
  expNegEDist_add a b

/-- `expNegEDistOrderIso` sends `sInf` on `ENNReal` to `iSup` on `unitInterval`. -/
theorem expNegEDistOrderIso_sInf (S : Set ENNReal) :
    expNegEDistOrderIso (OrderDual.toDual (sInf S)) =
      ⨆ d ∈ S, expNegEDistOrderIso (OrderDual.toDual d) :=
  expNegEDist_sInf S

/-- `expNegEDistOrderIso` sends nonempty `sSup` on `ENNReal` to `iInf` on `unitInterval`. -/
theorem expNegEDistOrderIso_sSup {S : Set ENNReal} (hS : S.Nonempty) :
    expNegEDistOrderIso (OrderDual.toDual (sSup S)) =
      ⨅ d ∈ S, expNegEDistOrderIso (OrderDual.toDual d) :=
  expNegEDist_sSup S hS

/-- `negLogToENNRealDual` sends `*` on `unitInterval` to `+` on `ENNReal` (`-ln (a * b) =
-ln a + -ln b`). -/
theorem negLogToENNRealDual_mul (a b : unitInterval) :
    OrderDual.ofDual (negLogToENNRealDual (a * b)) =
      OrderDual.ofDual (negLogToENNRealDual a) + OrderDual.ofDual (negLogToENNRealDual b) := by
  let x : ENNReal := OrderDual.ofDual (negLogToENNRealDual a)
  let y : ENNReal := OrderDual.ofDual (negLogToENNRealDual b)
  have ha : expNegEDistOrderIso (OrderDual.toDual x) = a :=
    expNegEDistOrderIso.apply_symm_apply a
  have hb : expNegEDistOrderIso (OrderDual.toDual y) = b :=
    expNegEDistOrderIso.apply_symm_apply b
  have hab : a * b = expNegEDistOrderIso (OrderDual.toDual (x + y)) := by
    rw [← ha, ← hb, ← expNegEDistOrderIso_add]
  change OrderDual.ofDual (expNegEDistOrderIso.symm (a * b)) = x + y
  rw [hab, expNegEDistOrderIso.symm_apply_apply]
  rfl

/-- `negLogToENNRealDual` converts `sInf` in `unitInterval` to `sSup` in `ENNReal`. -/
theorem negLogToENNRealDual_sInf (S : Set unitInterval) :
    OrderDual.ofDual (negLogToENNRealDual (sInf S)) =
      sSup ((fun v ↦ OrderDual.ofDual (negLogToENNRealDual v)) '' S) := by
  apply le_antisymm
  · let M : ENNReal := sSup ((fun v ↦ OrderDual.ofDual (negLogToENNRealDual v)) '' S)
    change OrderDual.ofDual (expNegEDistOrderIso.symm (sInf S)) ≤
      OrderDual.ofDual (OrderDual.toDual M)
    rw [OrderDual.ofDual_le_ofDual]
    have hle : expNegEDistOrderIso (OrderDual.toDual M) ≤ sInf S := by
      refine le_sInf fun v hv ↦ ?_
      have hvm : OrderDual.ofDual (expNegEDistOrderIso.symm v) ≤
          OrderDual.ofDual (OrderDual.toDual M) :=
        le_sSup ⟨v, hv, rfl⟩
      rw [OrderDual.ofDual_le_ofDual] at hvm
      exact (expNegEDistOrderIso.le_symm_apply).mp hvm
    exact (expNegEDistOrderIso.le_symm_apply).mpr hle
  · refine sSup_le ?_
    rintro _ ⟨v, hv, rfl⟩
    exact OrderDual.toDual_le_toDual.mp (expNegEDistOrderIso.symm.monotone (sInf_le hv))

/-- `negLogToENNRealDual` converts `sSup` in `unitInterval` to `sInf` in `ENNReal`. -/
theorem negLogToENNRealDual_sSup (S : Set unitInterval) :
    OrderDual.ofDual (negLogToENNRealDual (sSup S)) =
      sInf ((fun v ↦ OrderDual.ofDual (negLogToENNRealDual v)) '' S) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨v, hv, rfl⟩
    exact OrderDual.toDual_le_toDual.mp (expNegEDistOrderIso.symm.monotone (le_sSup hv))
  · let m : ENNReal := sInf ((fun v ↦ OrderDual.ofDual (negLogToENNRealDual v)) '' S)
    change OrderDual.ofDual (OrderDual.toDual m) ≤
      OrderDual.ofDual (expNegEDistOrderIso.symm (sSup S))
    rw [OrderDual.ofDual_le_ofDual]
    have hle : sSup S ≤ expNegEDistOrderIso (OrderDual.toDual m) := by
      refine sSup_le fun v hv ↦ ?_
      have hmv : OrderDual.ofDual (OrderDual.toDual m) ≤
          OrderDual.ofDual (expNegEDistOrderIso.symm v) :=
        sInf_le ⟨v, hv, rfl⟩
      rw [OrderDual.ofDual_le_ofDual] at hmv
      exact (expNegEDistOrderIso.symm_apply_le).mp hmv
    exact (expNegEDistOrderIso.symm_apply_le).mpr hle

/-- For any ultrafilter `U`, `unitLiminf U φ = unitLimsup U φ`. -/
theorem unitLiminf_ultrafilter_eq_unitLimsup {X : Type*} (U : Ultrafilter X)
    (φ : X → unitInterval) :
    Filter.unitLiminf (U : Filter X) φ = Filter.unitLimsup (U : Filter X) φ := by
  rw [← Filter.iSup_grill_iInf_eq_unitLimsup, Filter.unitLiminf_def]
  simp only [Filter.mem_grill_iff_compl_notMem, Ultrafilter.mem_coe,
    Ultrafilter.compl_mem_iff_notMem, not_not]

/-- Lower limit `⨆ F ∈ ℱ, ⨅ x ∈ F, φ x` of an arbitrary set family `ℱ : Set (Set X)`. -/
@[expose]
noncomputable def setFamilyLiminf {X : Type*} (ℱ : Set (Set X)) (φ : X → unitInterval) :
    unitInterval :=
  ⨆ F ∈ ℱ, ⨅ x ∈ F, φ x

/-- Upper limit `⨅ F ∈ ℱ, ⨆ x ∈ F, φ x` of an arbitrary set family `ℱ : Set (Set X)`. -/
@[expose]
noncomputable def setFamilyLimsup {X : Type*} (ℱ : Set (Set X)) (φ : X → unitInterval) :
    unitInterval :=
  ⨅ F ∈ ℱ, ⨆ x ∈ F, φ x

/-- Definitional unfolding of `setFamilyLiminf`. -/
lemma setFamilyLiminf_def {X : Type*} (ℱ : Set (Set X)) (φ : X → unitInterval) :
    setFamilyLiminf ℱ φ = ⨆ F ∈ ℱ, ⨅ x ∈ F, φ x := rfl

/-- Definitional unfolding of `setFamilyLimsup`. -/
lemma setFamilyLimsup_def {X : Type*} (ℱ : Set (Set X)) (φ : X → unitInterval) :
    setFamilyLimsup ℱ φ = ⨅ F ∈ ℱ, ⨆ x ∈ F, φ x := rfl

/-- Monotonicity of `setFamilyLiminf` in the set family. -/
theorem setFamilyLiminf_mono {X : Type*} {ℱ 𝒢 : Set (Set X)} (h : ℱ ⊆ 𝒢)
    (φ : X → unitInterval) :
    setFamilyLiminf ℱ φ ≤ setFamilyLiminf 𝒢 φ :=
  iSup₂_le fun F hF ↦ le_iSup₂ (f := fun G _ ↦ ⨅ x ∈ G, φ x) F (h hF)

/-- Antitonicity of `setFamilyLimsup` in the set family. -/
theorem setFamilyLimsup_anti {X : Type*} {ℱ 𝒢 : Set (Set X)} (h : ℱ ⊆ 𝒢)
    (φ : X → unitInterval) :
    setFamilyLimsup 𝒢 φ ≤ setFamilyLimsup ℱ φ :=
  le_iInf₂ fun F hF ↦ iInf₂_le F (h hF)

end QuantaleAndAsymptotics

end Papers.arxiv_2506_10951
