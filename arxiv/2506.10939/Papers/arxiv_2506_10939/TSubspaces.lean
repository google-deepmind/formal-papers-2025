module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Castro Herrejón, Frédéric Mynard, "On
   connected subsets of a convergence space", arXiv:2506.10939 (v1),
   https://arxiv.org/abs/2506.10939, DOI: https://doi.org/10.3390/ijt2030013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10939.Basic
public import Papers.arxiv_2506_10939.FiniteDigraph
import Mathlib.Tactic.FinCases

/-!
# T-Subspaces of Convergence Spaces (Section 6)

Formalization of Section 6 of Bryan Castro Herrejón and Frédéric Mynard,
*On connected subsets of a convergence space* (`arXiv:2506.10939v1`):

* Definition of a `T`-subspace (`IsTSubspace L A`: `(T ξ)|_A = T(ξ|_A)`) and equivalent
  characterizations via closed sets (`isTSubspace_iff_isClosed`) and adherence/closure
  (`isTSubspace_iff_adherence_inter_eq`, Equations (2.1), (6.1), and (6.2)).
* `prop:Tsubconnected` (`IsTSubspace.isConnectedSubset_iff`): a `T`-subspace `A` is `ξ`-connected
  if and only if it is `T ξ`-connected.
* `exa:nonTsubfinite` (`not_isTSubspace_fin3_endpoints`): on `Fin 3` with the directed-step
  pretopology `0 → 1 → 2`, `{0, 2}` is not a `T`-subspace.
* Bisequence pretopology (`BiseqPoint`, `biseqLimit`) and `exa:noTsubinfinite`
  (`not_isTSubspace_biseq_isolated_top`): `{x_{n,k} : n, k ∈ ℕ} ∪ {x_∞}` is not a `T`-subspace.
* `prop:notTsub` (`not_isTSubspace_insert_of_mem_closure_sdiff_adherence`): if
  `x ∈ cl_ξ S \ adh_ξ S`, then `S ∪ {x}` is not a `T`-subspace.
* Corollary (`tfae_pretopologicalModification_eq_topologicalModification`): equivalence of
  `S₀ ξ = T ξ`, topological defect 1, and every subset being a `T`-subspace.
* Singletons (`isTSubspace_singleton`), `rem:Tsubnotclosedunderoperations` (failure of closure
  under binary unions and complements), `exa:intersectionofTsub` (diamond pretopology on `Fin 4`
  where `{0, 1, 2}` and `{0, 2, 3}` are `T`-subspaces but `{0, 2}` is not), `lem:openorclosedT`
  (`IsClosed.isTSubspace`, `IsOpen.isTSubspace`), and `rem:neitherclosednoropen` (symmetric
  diamond pretopology on `Fin 4` exhibiting non-singleton `T`-subspaces that are neither open
  nor closed).
-/

namespace Papers.arxiv_2506_10939

public section

open Filter Set FilterConvergence

section TSubspaceDefinitions

variable {X : Type*}

private lemma isPreconvergence_topologicalModification (L : Filter X → Set X) :
    IsPreconvergence (topologicalModification L) :=
  fun _ _ hFG _ hx A hAF hAclosed ↦ hx A (Filter.grill_mono_filter hFG hAF) hAclosed

/-- A subset `A` of a convergence space `(X, L)` is a *`T`-subspace* if the subspace topology
`(T L)|_A` coincides with the topological modification `T(L|_A)` of the subspace convergence
(Castro Herrejón & Mynard, Section 6). -/
def IsTSubspace (L : Filter X → Set X) (A : Set X) : Prop :=
  subspace (topologicalModification L) A = topologicalModification (subspace L A)

/-- Equations (2.1) and (6.1): for any preconvergence `L`, `A` is a `T`-subspace if and only if
`(T L)|_A` is finer than `T(L|_A)`. -/
theorem isTSubspace_iff_isFiner {L : Filter X → Set X} (hL : IsPreconvergence L) (A : Set X) :
    IsTSubspace L A ↔
      IsFiner (subspace (topologicalModification L) A)
        (topologicalModification (subspace L A)) := by
  refine ⟨fun h ↦ h ▸ fun _ _ hx ↦ hx, fun h ↦ ?_⟩
  ext F a
  exact ⟨fun ha ↦ h F ha, fun ha ↦ topologicalModification_subspace_le hL A F ha⟩

/-- A subset `A` of a preconvergence `(X, L)` is a `T`-subspace if and only if every
`L|_A`-closed subset of `A` is `(T L)|_A`-closed (Equation (6.1)). -/
theorem isTSubspace_iff_isClosed {L : Filter X → Set X} (hL : IsPreconvergence L) (A : Set X) :
    IsTSubspace L A ↔
      ∀ C : Set A, FilterConvergence.IsClosed (subspace L A) C →
        FilterConvergence.IsClosed (subspace (topologicalModification L) A) C := by
  constructor
  · intro h C hC
    rw [h, isClosed_topologicalModification_iff]
    exact hC
  · intro h
    rw [isTSubspace_iff_isFiner hL A]
    intro F a ha C hCF hC
    exact h C hC hCF ha

/-- **Equation (6.2)**: a subset `A` of a Kent convergence space `(X, L)` is a `T`-subspace if and
only if `adh_L B ∩ A = B → cl_L B ∩ A = B` for every subset `B ⊆ X` (equivalently, every
`B ⊆ A`). -/
theorem isTSubspace_iff_adherence_inter_eq {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    IsTSubspace L A ↔
      ∀ B : Set X, adherence L B ∩ A = B → FilterConvergence.closure L B ∩ A = B := by
  rw [isTSubspace_iff_isClosed hL.1 A]
  constructor
  · intro h B hadhB
    have hBA : B ⊆ A := by
      rw [← hadhB]
      exact Set.inter_subset_right
    let C : Set A := Subtype.val ⁻¹' B
    have hC_image : Subtype.val '' C = B := by
      ext x
      simp only [C, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hBA hx, hx⟩⟩
    have hC_closed : FilterConvergence.IsClosed (subspace L A) C := by
      rw [isClosed_iff_adherence_subset, adherence_subspace hL.1, hC_image]
      intro a ha
      change a.1 ∈ B
      rw [← hadhB]
      exact ⟨ha, a.2⟩
    have hC_Tclosed :
        FilterConvergence.IsClosed (subspace (topologicalModification L) A) C := h C hC_closed
    have hadh_T :
        adherence (subspace (topologicalModification L) A) C ⊆ C :=
      isClosed_iff_adherence_subset.mp hC_Tclosed
    rw [adherence_subspace (isPreconvergence_topologicalModification L), hC_image,
      adherence_topologicalModification hL] at hadh_T
    refine Set.Subset.antisymm (fun x ⟨hxcl, hxA⟩ ↦ ?_)
      (Set.subset_inter (subset_closure L B) hBA)
    exact hadh_T (a := ⟨x, hxA⟩) hxcl
  · intro h C hC
    rw [isClosed_iff_adherence_subset,
      adherence_subspace (isPreconvergence_topologicalModification L),
      adherence_topologicalModification hL]
    have hC_adh : adherence (subspace L A) C ⊆ C := isClosed_iff_adherence_subset.mp hC
    rw [adherence_subspace hL.1] at hC_adh
    have hadh_eq : adherence L (Subtype.val '' C) ∩ A = Subtype.val '' C := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro x ⟨hxadh, hxA⟩
        exact ⟨⟨x, hxA⟩, hC_adh hxadh, rfl⟩
      · rintro _ ⟨a, haC, rfl⟩
        exact ⟨(forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 _ ⟨a, haC, rfl⟩, a.2⟩
    have hcl_eq := h (Subtype.val '' C) hadh_eq
    intro a ha
    have hmem : a.1 ∈ Subtype.val '' C := hcl_eq ▸ ⟨ha, a.2⟩
    rcases hmem with ⟨b, hbC, hba⟩
    exact Subtype.ext hba ▸ hbC

/-- **Proposition `prop:Tsubconnected`** (Castro Herrejón & Mynard, Section 6): if `(X, ξ)` is a
convergence space and `A ⊆ X` is a `T`-subspace, then `A` is `ξ`-connected if and only if it is
`T ξ`-connected. -/
theorem IsTSubspace.isConnectedSubset_iff {L : Filter X → Set X}
    {A : Set X} (hA : IsTSubspace L A) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  rw [FilterConvergence.isConnectedSubset_iff, FilterConvergence.isConnectedSubset_iff,
    isConnected_iff_isConnected_topologicalModification, hA,
    ← isConnected_iff_isConnected_topologicalModification]

/-- **Proposition `prop:notTsub`** (Castro Herrejón & Mynard, Section 6): if `(X, ξ)` is a
convergence space, `S ⊆ X`, and `x ∈ cl_ξ S \ adh_ξ S`, then `S ∪ {x}` is not a `T`-subspace. -/
theorem not_isTSubspace_insert_of_mem_closure_sdiff_adherence {L : Filter X → Set X}
    (hL : IsKentSpace L) {S : Set X} {x : X}
    (hxcl : x ∈ FilterConvergence.closure L S) (hxadh : x ∉ adherence L S) :
    ¬ IsTSubspace L (insert x S) := by
  intro hT
  have hxS : x ∉ S := fun hxS ↦
    hxadh ((forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 S hxS)
  have hadh_inter : adherence L S ∩ insert x S = S := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨hyadh, hy⟩ ↦ ?_, fun hyS ↦
      ⟨(forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 S hyS, Or.inr hyS⟩⟩
    rcases hy with rfl | hyS
    · exact False.elim (hxadh hyadh)
    · exact hyS
  have hcl_inter := (isTSubspace_iff_adherence_inter_eq hL (insert x S)).mp hT S hadh_inter
  have hx_in : x ∈ S := hcl_inter ▸ ⟨hxcl, Set.mem_insert x S⟩
  exact hxS hx_in

/-- **Corollary** (Castro Herrejón & Mynard, Section 6): for a convergence space `(X, ξ)`, the
following are equivalent:
1. `S₀ ξ = T ξ`;
2. `ξ` has topological defect 1;
3. Every subset of `X` is a `T`-subspace. -/
theorem tfae_pretopologicalModification_eq_topologicalModification {L : Filter X → Set X}
    (hL : IsKentSpace L) :
    List.TFAE
      [pretopologicalModification L = topologicalModification L,
       HasTopologicalDefectOne L,
       ∀ A : Set X, IsTSubspace L A] := by
  tfae_have 1 ↔ 2 :=
    (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification hL).symm
  tfae_have 1 → 3 := by
    intro heq A
    have hS0_sub :
        subspace (topologicalModification L) A = pretopologicalModification (subspace L A) := by
      rw [← heq]
      exact (pretopologicalModification_subspace hL.1 A).symm
    have hS0_sub_top :
        pretopologicalModification (subspace L A) = topologicalModification (subspace L A) := by
      have hadh_sub : HasTopologicalDefectOne (subspace L A) := by
        have hdef : HasTopologicalDefectOne L :=
          (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification
            hL).mpr heq
        intro B
        ext a
        rw [adherence_subspace hL.1, Set.mem_preimage, hdef]
        refine ⟨fun ha ↦ FilterConvergence.mem_closure_iff.mpr fun C hC hBC ↦ ?_, fun ha ↦ ?_⟩
        · have hadh_C :
              adherence (subspace (topologicalModification L) A) C ⊆ C := by
            rw [hS0_sub]
            have hS0_eq : pretopologicalModification (subspace L A) =
                adherenceLimit (adherence (subspace L A)) := by
              ext G z
              simp only [mem_pretopologicalModification_iff, mem_adherenceLimit_iff,
                mem_adherence_iff, Filter.le_def, mem_nhds_iff]
              refine ⟨fun h S hS ↦ by_contra fun hnot ↦ ?_, fun h D hD ↦ by_contra fun hnot ↦ ?_⟩
              · push Not at hnot
                exact Filter.mem_grill_iff_compl_notMem.mp hS
                  (h Sᶜ fun H hzH ↦ by_contra fun hScH ↦
                    hnot H (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hScH)) hzH)
              · obtain ⟨H, hDcH, hzH⟩ :=
                  h Dᶜ (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hnot))
                exact Filter.mem_grill_iff_compl_notMem.mp hDcH (by simpa using hD H hzH)
            rw [hS0_eq, adherence_adherenceLimit (isCechClosureOp_adherence (hL.subspace A))]
            exact isClosed_iff_adherence_subset.mp hC
          rw [adherence_subspace (isPreconvergence_topologicalModification L),
            adherence_topologicalModification hL] at hadh_C
          exact hadh_C (a := a)
            (FilterConvergence.closure_minimal (isClosed_closure L (Subtype.val '' C))
              ((Set.image_mono hBC).trans (subset_closure L (Subtype.val '' C))) ha)
        · rw [FilterConvergence.mem_closure_iff]
          intro D hD hBD
          have hD_sub : FilterConvergence.IsClosed (subspace L A) (Subtype.val ⁻¹' D) :=
            hD.subspace hL.1 A
          have ha_in : a ∈ Subtype.val ⁻¹' D :=
            FilterConvergence.mem_closure_iff.mp ha _ hD_sub (Set.image_subset_iff.mp hBD)
          exact ha_in
      exact ((hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification
        (hL.subspace A)).mp hadh_sub)
    rw [IsTSubspace, hS0_sub, hS0_sub_top]
  tfae_have 3 → 2 := by
    intro hall S
    refine Set.Subset.antisymm
      (fun x hx ↦ FilterConvergence.mem_closure_iff.mpr fun C hC hSC ↦
        isClosed_iff_adherence_subset.mp hC ((isAdherenceOp_adherence L).monotone hSC hx))
      fun x hx ↦ by_contra fun hxadh ↦ ?_
    exact not_isTSubspace_insert_of_mem_closure_sdiff_adherence hL hx hxadh (hall (insert x S))
  tfae_finish

/-- Every singleton `{x}` is a `T`-subspace (Castro Herrejón & Mynard, Section 6). -/
theorem isTSubspace_singleton {L : Filter X → Set X} (hL : IsKentSpace L) (x : X) :
    IsTSubspace L {x} := by
  rw [isTSubspace_iff_adherence_inter_eq hL {x}]
  intro B hadhB
  have hBsub : B ⊆ {x} := hadhB ▸ Set.inter_subset_right
  rcases Set.subset_singleton_iff_eq.mp hBsub with rfl | rfl
  · have hcl_empty : FilterConvergence.closure L ∅ = ∅ :=
      Set.Subset.antisymm
        (FilterConvergence.closure_minimal
          (fun _ hF _ _ ↦ by rcases hF Set.univ Filter.univ_mem with ⟨_, _, hy⟩; exact hy)
          (Set.empty_subset _))
        (Set.empty_subset _)
    simp [hcl_empty]
  · refine Set.Subset.antisymm Set.inter_subset_right ?_
    exact Set.subset_inter (subset_closure L {x}) Set.Subset.rfl

/-- **Lemma `lem:openorclosedT`** (Castro Herrejón & Mynard, Section 6): every closed subset of a
convergence space is a `T`-subspace. -/
theorem IsClosed.isTSubspace {L : Filter X → Set X} (hL : IsPreconvergence L)
    {A : Set X} (hA : FilterConvergence.IsClosed L A) :
    IsTSubspace L A := by
  rw [isTSubspace_iff_isClosed hL A]
  intro C hC F hCF a ha
  have ha' : a.1 ∈ topologicalModification L (Filter.map Subtype.val F) := ha
  have hclosed : FilterConvergence.IsClosed L (Subtype.val '' C) := by
    intro G hGC y hy
    have hGA : A ∈ G.grill :=
      Filter.grill_mono_set (by rintro _ ⟨b, _, rfl⟩; exact b.2) hGC
    have hyA : y ∈ A := hA hGA hy
    have hmap : Filter.map (Subtype.val : A → X) (Filter.comap (Subtype.val : A → X) G) =
        G ⊓ 𝓟 A := by
      rw [Filter.map_comap, Subtype.range_val]
    have hy_sub : ⟨y, hyA⟩ ∈ subspace L A (Filter.comap (Subtype.val : A → X) G) := by
      rw [mem_subspace_iff, hmap]
      exact hL inf_le_left hy
    have hC_grill : C ∈ (Filter.comap (Subtype.val : A → X) G).grill := by
      rw [← image_val_mem_grill_map_iff, hmap, Filter.mem_grill_iff_inf_principal_neBot,
        inf_assoc, inf_of_le_right (Filter.principal_mono.mpr
          (by rintro _ ⟨b, _, rfl⟩; exact b.2))]
      exact Filter.mem_grill_iff_inf_principal_neBot.mp hGC
    exact ⟨⟨y, hyA⟩, hC hC_grill hy_sub, rfl⟩
  obtain ⟨b, hbC, hba⟩ := ha' (Subtype.val '' C) (image_val_mem_grill_map_iff.mpr hCF) hclosed
  exact Subtype.ext hba ▸ hbC

/-- **Lemma `lem:openorclosedT`** (Castro Herrejón & Mynard, Section 6): every open subset of a
convergence space is a `T`-subspace. -/
theorem IsOpen.isTSubspace {L : Filter X → Set X} (hL : IsPreconvergence L)
    {A : Set X} (hA : FilterConvergence.IsOpen L A) :
    IsTSubspace L A := by
  rw [isTSubspace_iff_isClosed hL A]
  intro C hC
  rw [isClosed_iff_isOpen_compl] at hC ⊢
  intro F ⟨a, haF, haUc⟩
  have hopen : FilterConvergence.IsOpen L (Subtype.val '' Cᶜ) := by
    intro G ⟨y, hyG, hy_im⟩
    rcases hy_im with ⟨b, hbUc, rfl⟩
    have hGA : A ∈ G := hA ⟨b.1, hyG, b.2⟩
    have hmap : Filter.map (Subtype.val : A → X) (Filter.comap (Subtype.val : A → X) G) = G := by
      rw [Filter.map_comap, Subtype.range_val, inf_of_le_left (Filter.le_principal_iff.mpr hGA)]
    have hb_sub : b ∈ subspace L A (Filter.comap (Subtype.val : A → X) G) := by
      rw [mem_subspace_iff, hmap]
      exact hyG
    have hUc_mem : Cᶜ ∈ Filter.comap (Subtype.val : A → X) G := hC ⟨b, hb_sub, hbUc⟩
    rw [← hmap, Filter.mem_map]
    exact Filter.mem_of_superset hUc_mem fun c hc ↦ ⟨c, hc, rfl⟩
  have htop_open : FilterConvergence.IsOpen (topologicalModification L) (Subtype.val '' Cᶜ) := by
    rw [isOpen_iff_isClosed_compl, isClosed_topologicalModification_iff,
      ← isOpen_iff_isClosed_compl]
    exact hopen
  have ha_open : Subtype.val '' Cᶜ ∈ Filter.map Subtype.val F :=
    htop_open ⟨a.1, haF, ⟨a, haUc, rfl⟩⟩
  rw [Filter.mem_map] at ha_open
  exact Filter.mem_of_superset ha_open fun b ⟨c, hc, hcb⟩ ↦ Subtype.val_injective hcb ▸ hc

end TSubspaceDefinitions

section Counterexamples

/-- **Example `exa:nonTsubfinite`** (Castro Herrejón & Mynard, Section 6): on `Fin 3` with the
directed-step pretopology `0 → 1 → 2` (`FilterConvergence.directedStepLimit`), the subset
`{0, 2}` is not a `T`-subspace. -/
theorem not_isTSubspace_fin3_endpoints :
    ¬ IsTSubspace directedStepLimit ({0, 2} : Set (Fin 3)) := by
  have h2_cl : (2 : Fin 3) ∈ FilterConvergence.closure directedStepLimit ({0} : Set (Fin 3)) := by
    have h2_iter := iteratedAdherence_two_singleton_zero_directedStepLimit
    have hmem : (2 : Fin 3) ∈ iteratedAdherence directedStepLimit 2 ({0} : Set (Fin 3)) := by
      rw [h2_iter]
      trivial
    exact iteratedAdherence_subset_closure directedStepLimit 2 ({0} : Set (Fin 3)) hmem
  have h2_not_adh : (2 : Fin 3) ∉ adherence directedStepLimit ({0} : Set (Fin 3)) := by
    rw [adherence_singleton_zero_directedStepLimit]
    decide
  have hset : insert (2 : Fin 3) ({0} : Set (Fin 3)) = ({0, 2} : Set (Fin 3)) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hset]
  exact not_isTSubspace_insert_of_mem_closure_sdiff_adherence
    isPretopologicalSpace_directedStepLimit.1 h2_cl h2_not_adh

/-- Carrier type for the bisequence pretopology (`exa:bisequence` and `exa:noTsubinfinite`):
isolated points `x_{n,k}` (`inl (n, k)`), column limits `x_n` (`inr (inl n)`), and the top
point `x_∞` (`inr (inr ())`). -/
abbrev BiseqPoint : Type := (ℕ × ℕ) ⊕ ℕ ⊕ Unit

/-- Isolated point `x_{n,k}` of the bisequence space. -/
@[expose] def biseqIsolated (n k : ℕ) : BiseqPoint := Sum.inl (n, k)

/-- Column limit point `x_n` of the bisequence space. -/
@[expose] def biseqCol (n : ℕ) : BiseqPoint := Sum.inr (Sum.inl n)

/-- Top limit point `x_∞` of the bisequence space. -/
@[expose] def biseqTop : BiseqPoint := Sum.inr (Sum.inr ())

/-- Principal adherence operator of the standard bisequence pretopology on `BiseqPoint`. -/
@[expose] def biseqAdherence (S : Set BiseqPoint) : Set BiseqPoint :=
  S ∪ {p : BiseqPoint |
    (∃ n : ℕ, p = biseqCol n ∧ Set.Infinite {k : ℕ | biseqIsolated n k ∈ S}) ∨
    (p = biseqTop ∧ Set.Infinite {n : ℕ | biseqCol n ∈ S})}

/-- `biseqAdherence` is a Čech closure operator on `BiseqPoint`. -/
theorem isCechClosureOp_biseqAdherence : TopologicalSpace.IsCechClosureOp biseqAdherence := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨?_, fun _ _ hx ↦ Or.inl hx, fun U V ↦ Set.ext fun p ↦ ?_⟩
  · ext p
    simp [biseqAdherence]
  · simp only [biseqAdherence, Set.mem_union, Set.mem_ofPred_eq]
    have hinf1 : ∀ n : ℕ,
        Set.Infinite {k : ℕ | biseqIsolated n k ∈ U ∨ biseqIsolated n k ∈ V} ↔
          Set.Infinite {k : ℕ | biseqIsolated n k ∈ U} ∨
            Set.Infinite {k : ℕ | biseqIsolated n k ∈ V} := fun n ↦
      Set.infinite_union (s := {k : ℕ | biseqIsolated n k ∈ U})
        (t := {k : ℕ | biseqIsolated n k ∈ V})
    have hinf2 :
        Set.Infinite {n : ℕ | biseqCol n ∈ U ∨ biseqCol n ∈ V} ↔
          Set.Infinite {n : ℕ | biseqCol n ∈ U} ∨
            Set.Infinite {n : ℕ | biseqCol n ∈ V} :=
      Set.infinite_union (s := {n : ℕ | biseqCol n ∈ U})
        (t := {n : ℕ | biseqCol n ∈ V})
    constructor
    · rintro ((hpU | hpV) | (⟨n, rfl, hinf⟩ | ⟨rfl, hinf⟩))
      · exact Or.inl (Or.inl hpU)
      · exact Or.inr (Or.inl hpV)
      · rcases (hinf1 n).mp hinf with hU | hV
        · exact Or.inl (Or.inr (Or.inl ⟨n, rfl, hU⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨n, rfl, hV⟩))
      · rcases hinf2.mp hinf with hU | hV
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, hU⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hV⟩))
    · rintro ((hpU | (⟨n, rfl, hU⟩ | ⟨rfl, hU⟩)) | (hpV | (⟨n, rfl, hV⟩ | ⟨rfl, hV⟩)))
      · exact Or.inl (Or.inl hpU)
      · exact Or.inr (Or.inl ⟨n, rfl, (hinf1 n).mpr (Or.inl hU)⟩)
      · exact Or.inr (Or.inr ⟨rfl, hinf2.mpr (Or.inl hU)⟩)
      · exact Or.inl (Or.inr hpV)
      · exact Or.inr (Or.inl ⟨n, rfl, (hinf1 n).mpr (Or.inr hV)⟩)
      · exact Or.inr (Or.inr ⟨rfl, hinf2.mpr (Or.inr hV)⟩)

/-- The standard bisequence pretopology `biseqLimit` on `BiseqPoint`
(Dolecki–Mynard, Example V.4.6; Castro Herrejón & Mynard, Examples `exa:bisequence` and
`exa:noTsubinfinite`). -/
def biseqLimit : Filter BiseqPoint → Set BiseqPoint :=
  adherenceLimit biseqAdherence

/-- `biseqLimit` is a pretopological space. -/
theorem isPretopologicalSpace_biseqLimit : IsPretopologicalSpace biseqLimit :=
  isPretopologicalSpace_adherenceLimit isCechClosureOp_biseqAdherence

/-- The adherence operator of `biseqLimit` is `biseqAdherence`. -/
@[simp]
theorem adherence_biseqLimit : adherence biseqLimit = biseqAdherence :=
  adherence_adherenceLimit isCechClosureOp_biseqAdherence

/-- `biseqLimit` is `T₁`. -/
theorem isT1_biseqLimit : IsT1 biseqLimit := by
  intro p
  rw [isClosed_iff_adherence_subset, adherence_biseqLimit]
  rintro q (rfl | (⟨n, rfl, hinf⟩ | ⟨rfl, hinf⟩))
  · rfl
  · exfalso
    cases p with
    | inl nk =>
      have hsub : {k : ℕ | biseqIsolated n k ∈ ({Sum.inl nk} : Set BiseqPoint)} ⊆ {nk.2} := by
        intro k hk
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, biseqIsolated, Sum.inl.injEq] at hk
        exact congrArg Prod.snd hk
      exact ((Set.finite_singleton nk.2).subset hsub).not_infinite hinf
    | inr r =>
      have hsub : {k : ℕ | biseqIsolated n k ∈ ({Sum.inr r} : Set BiseqPoint)} ⊆ ∅ := by
        intro k hk
        simp [biseqIsolated] at hk
      exact (Set.finite_empty.subset hsub).not_infinite hinf
  · exfalso
    cases p with
    | inl nk =>
      have hsub : {n : ℕ | biseqCol n ∈ ({Sum.inl nk} : Set BiseqPoint)} ⊆ ∅ := by
        intro n hn
        simp [biseqCol] at hn
      exact (Set.finite_empty.subset hsub).not_infinite hinf
    | inr r =>
      cases r with
      | inl m =>
        have hsub : {n : ℕ | biseqCol n ∈ ({Sum.inr (Sum.inl m)} : Set BiseqPoint)} ⊆ {m} := by
          intro n hn
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, biseqCol, Sum.inr.injEq,
            Sum.inl.injEq] at hn
          exact hn
        exact ((Set.finite_singleton m).subset hsub).not_infinite hinf
      | inr u =>
        have hsub : {n : ℕ | biseqCol n ∈ ({Sum.inr (Sum.inr u)} : Set BiseqPoint)} ⊆ ∅ := by
          intro n hn
          simp [biseqCol] at hn
        exact (Set.finite_empty.subset hsub).not_infinite hinf

private lemma biseqLimit_not_both_mem {F : Filter BiseqPoint} (hF : F.NeBot)
    {x y : BiseqPoint} (hx : x ∈ biseqLimit F) (hy : y ∈ biseqLimit F)
    {S : Set BiseqPoint} (hxS : x ∉ biseqAdherence Sᶜ) (hyS : y ∉ biseqAdherence S) :
    False := by
  by_cases hmem : S ∈ F.grill
  · exact hyS (hy S hmem)
  · have hcmem : Sᶜ ∈ F.grill := by
      rw [Filter.mem_grill_iff_compl_notMem] at hmem ⊢
      intro hSS
      rw [compl_compl] at hSS
      exact hF.ne (Filter.empty_mem_iff_bot.mp (by
        simpa using Filter.inter_mem hSS (not_not.mp hmem)))
    exact hxS (hx Sᶜ hcmem)

/-- `biseqLimit` is Hausdorff (`IsHausdorff`). -/
theorem isHausdorff_biseqLimit : IsHausdorff biseqLimit := by
  intro F hF x y hx hy
  by_contra hne
  have hcol_sep : ∀ (n : ℕ) (z : BiseqPoint), biseqCol n ≠ z →
      ∃ S : Set BiseqPoint, biseqCol n ∉ biseqAdherence Sᶜ ∧ z ∉ biseqAdherence S := by
    intro n z hnz
    let S : Set BiseqPoint := {p | p = biseqCol n ∨ ∃ k : ℕ, p = biseqIsolated n k} \ {z}
    refine ⟨S, ?_, ?_⟩
    · rintro (hxc | ⟨m, hm, hinf⟩ | ⟨hm, _⟩)
      · exact hxc ⟨Or.inl rfl, hnz⟩
      · have hmn : m = n := by
          simpa [biseqCol] using hm.symm
        subst hmn
        have hsub : {k : ℕ | biseqIsolated m k ∈ Sᶜ} ⊆ {k : ℕ | biseqIsolated m k = z} := by
          intro k hk
          by_contra hkz
          exact hk ⟨Or.inr ⟨k, rfl⟩, hkz⟩
        have hfin : {k : ℕ | biseqIsolated m k = z}.Finite := by
          cases z with
          | inl nk =>
            refine (Set.finite_singleton nk.2).subset fun k hk ↦ ?_
            simp only [Set.mem_ofPred_eq, biseqIsolated, Sum.inl.injEq] at hk
            exact congrArg Prod.snd hk
          | inr r =>
            refine Set.finite_empty.subset fun k hk ↦ ?_
            simp [biseqIsolated] at hk
        exact (hfin.subset hsub).not_infinite hinf
      · cases hm
    · rintro (hzS | ⟨m, hm, hinf⟩ | ⟨rfl, hinf⟩)
      · exact hzS.2 rfl
      · have hmn : m ≠ n := by
          intro heq
          subst heq
          exact hnz hm.symm
        have hsub : {k : ℕ | biseqIsolated m k ∈ S} ⊆ ∅ := by
          rintro k ⟨hk1, _⟩
          rcases hk1 with h | ⟨k', hk'⟩
          · simp [biseqIsolated, biseqCol] at h
          · simp only [biseqIsolated, Sum.inl.injEq, Prod.mk.injEq] at hk'
            exact hmn hk'.1
        exact (Set.finite_empty.subset hsub).not_infinite hinf
      · have hsub : {m : ℕ | biseqCol m ∈ S} ⊆ {n} := by
          rintro m ⟨hm1, _⟩
          rcases hm1 with h | ⟨k, hk⟩
          · simpa [biseqCol] using h
          · simp [biseqCol, biseqIsolated] at hk
        exact ((Set.finite_singleton n).subset hsub).not_infinite hinf
  have hiso_sep : ∀ (nk : ℕ × ℕ) (z : BiseqPoint), biseqIsolated nk.1 nk.2 ≠ z →
      ∃ S : Set BiseqPoint,
        biseqIsolated nk.1 nk.2 ∉ biseqAdherence Sᶜ ∧ z ∉ biseqAdherence S := by
    intro nk z hnz
    refine ⟨{biseqIsolated nk.1 nk.2}, ?_, ?_⟩
    · rintro (hxc | ⟨_, hm, _⟩ | ⟨hm, _⟩)
      · exact hxc rfl
      · cases hm
      · cases hm
    · rintro (hz | ⟨m, _, hinf⟩ | ⟨_, hinf⟩)
      · exact hnz hz.symm
      · have hsub : {k : ℕ | biseqIsolated m k ∈ ({biseqIsolated nk.1 nk.2} : Set BiseqPoint)} ⊆
            {nk.2} := by
          intro k hk
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, biseqIsolated, Sum.inl.injEq] at hk
          exact congrArg Prod.snd hk
        exact ((Set.finite_singleton nk.2).subset hsub).not_infinite hinf
      · have hsub : {m : ℕ | biseqCol m ∈ ({biseqIsolated nk.1 nk.2} : Set BiseqPoint)} ⊆ ∅ := by
          intro m hm
          simp [biseqCol, biseqIsolated] at hm
        exact (Set.finite_empty.subset hsub).not_infinite hinf
  cases x with
  | inl nk =>
    obtain ⟨S, hxS, hyS⟩ := hiso_sep nk y hne
    exact biseqLimit_not_both_mem hF hx hy hxS hyS
  | inr rx =>
    cases rx with
    | inl n =>
      obtain ⟨S, hxS, hyS⟩ := hcol_sep n y hne
      exact biseqLimit_not_both_mem hF hx hy hxS hyS
    | inr ux =>
      cases y with
      | inl nk =>
        obtain ⟨S, hyS, hxS⟩ := hiso_sep nk (Sum.inr (Sum.inr ux)) (Ne.symm hne)
        exact biseqLimit_not_both_mem hF hy hx hyS hxS
      | inr ry =>
        cases ry with
        | inl m =>
          obtain ⟨S, hyS, hxS⟩ := hcol_sep m (Sum.inr (Sum.inr ux)) (Ne.symm hne)
          exact biseqLimit_not_both_mem hF hy hx hyS hxS
        | inr uy =>
          cases ux; cases uy; exact hne rfl

/-- **Example `exa:noTsubinfinite`** (Castro Herrejón & Mynard, Section 6): in the Hausdorff/T₁
bisequence pretopology `biseqLimit`, the subset `A = {x_{n,k} : n, k ∈ ℕ} ∪ {x_∞}` is not a
`T`-subspace. -/
theorem not_isTSubspace_biseq_isolated_top :
    ¬ IsTSubspace biseqLimit
      (insert biseqTop (Set.range fun p : ℕ × ℕ ↦ biseqIsolated p.1 p.2)) := by
  let S : Set BiseqPoint := Set.range fun p : ℕ × ℕ ↦ biseqIsolated p.1 p.2
  have htop_cl : biseqTop ∈ FilterConvergence.closure biseqLimit S := by
    rw [FilterConvergence.mem_closure_iff]
    intro C hC hSC
    have hcol : ∀ n : ℕ, biseqCol n ∈ C := by
      intro n
      apply isClosed_iff_adherence_subset.mp hC
      rw [adherence_biseqLimit]
      right
      left
      refine ⟨n, rfl, ?_⟩
      have heq : {k : ℕ | biseqIsolated n k ∈ C} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hSC ⟨(n, k), rfl⟩
      rw [heq]
      exact Set.infinite_univ
    apply isClosed_iff_adherence_subset.mp hC
    rw [adherence_biseqLimit]
    right
    right
    refine ⟨rfl, ?_⟩
    have heq : {n : ℕ | biseqCol n ∈ C} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hcol n
    rw [heq]
    exact Set.infinite_univ
  have htop_not_adh : biseqTop ∉ adherence biseqLimit S := by
    rw [adherence_biseqLimit]
    rintro (⟨⟨n, k⟩, h⟩ | (⟨n, h, _⟩ | ⟨_, hinf⟩))
    · simp [biseqIsolated, biseqTop] at h
    · simp [biseqCol, biseqTop] at h
    · have hempty : {n : ℕ | biseqCol n ∈ S} = ∅ := by
        ext n
        simp [S, biseqCol, biseqIsolated]
      rw [hempty] at hinf
      exact Set.finite_empty.not_infinite hinf
  exact not_isTSubspace_insert_of_mem_closure_sdiff_adherence
    isPretopologicalSpace_biseqLimit.1 htop_cl htop_not_adh

/-- **Remark `rem:Tsubnotclosedunderoperations`** (Castro Herrejón & Mynard, Section 6): in
`directedStepLimit` on `Fin 3`, `{0}` and `{2}` are `T`-subspaces whose union `{0, 2}` is not a
`T`-subspace, and `{1}` is a `T`-subspace whose complement `{1}ᶜ` is not a `T`-subspace. -/
theorem tSubspace_not_closed_under_union_and_compl :
    (IsTSubspace directedStepLimit ({0} : Set (Fin 3)) ∧
      IsTSubspace directedStepLimit ({2} : Set (Fin 3)) ∧
      ¬ IsTSubspace directedStepLimit (({0} : Set (Fin 3)) ∪ {2})) ∧
    (IsTSubspace directedStepLimit ({1} : Set (Fin 3)) ∧
      ¬ IsTSubspace directedStepLimit ({1} : Set (Fin 3))ᶜ) := by
  have h02 : (({0} : Set (Fin 3)) ∪ {2}) = ({0, 2} : Set (Fin 3)) := by
    ext x; simp [or_comm]
  have h1c : ({1} : Set (Fin 3))ᶜ = ({0, 2} : Set (Fin 3)) := by
    ext x; fin_cases x <;> decide
  exact ⟨⟨isTSubspace_singleton isPretopologicalSpace_directedStepLimit.1 0,
      isTSubspace_singleton isPretopologicalSpace_directedStepLimit.1 2,
      h02 ▸ not_isTSubspace_fin3_endpoints⟩,
    ⟨isTSubspace_singleton isPretopologicalSpace_directedStepLimit.1 1,
      h1c ▸ not_isTSubspace_fin3_endpoints⟩⟩

/-- Čech closure operator for the diamond pretopology on `Fin 4` (`0 → 1 → 2` and `0 → 3 → 2`,
Castro Herrejón & Mynard, Example `exa:intersectionofTsub`). -/
def diamondAdherence (S : Set (Fin 4)) : Set (Fin 4) :=
  S ∪ {y : Fin 4 | (0 ∈ S ∧ (y = 1 ∨ y = 3)) ∨ ((1 ∈ S ∨ 3 ∈ S) ∧ y = 2)}

/-- `diamondAdherence` is a Čech closure operator on `Fin 4`. -/
theorem isCechClosureOp_diamondAdherence : TopologicalSpace.IsCechClosureOp diamondAdherence := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨by ext y; simp [diamondAdherence], fun _ _ hx ↦ Or.inl hx, fun U V ↦ Set.ext fun y ↦ ?_⟩
  simp only [diamondAdherence, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- Diamond pretopology on `Fin 4` (`Example exa:intersectionofTsub`). -/
def diamondLimit : Filter (Fin 4) → Set (Fin 4) :=
  adherenceLimit diamondAdherence

/-- `diamondLimit` is a pretopological space with adherence `diamondAdherence`. -/
theorem isPretopologicalSpace_diamondLimit : IsPretopologicalSpace diamondLimit :=
  isPretopologicalSpace_adherenceLimit isCechClosureOp_diamondAdherence

@[simp]
theorem adherence_diamondLimit : adherence diamondLimit = diamondAdherence :=
  adherence_adherenceLimit isCechClosureOp_diamondAdherence

/-- **Example `exa:intersectionofTsub`** (Castro Herrejón & Mynard, Section 6): in `diamondLimit`
on `Fin 4`, `A = {0, 1, 2}` and `B = {0, 2, 3}` are `T`-subspaces whose intersection
`A ∩ B = {0, 2}` is not a `T`-subspace. -/
theorem diamondLimit_intersection_not_isTSubspace :
    IsTSubspace diamondLimit ({0, 1, 2} : Set (Fin 4)) ∧
    IsTSubspace diamondLimit ({0, 2, 3} : Set (Fin 4)) ∧
    ¬ IsTSubspace diamondLimit (({0, 1, 2} : Set (Fin 4)) ∩ {0, 2, 3}) := by
  have hA : IsTSubspace diamondLimit ({0, 1, 2} : Set (Fin 4)) := by
    classical
    rw [isTSubspace_iff_adherence_inter_eq isPretopologicalSpace_diamondLimit.1]
    intro B hadhB
    rw [adherence_diamondLimit] at hadhB
    have hBsub : B ⊆ ({0, 1, 2} : Set (Fin 4)) := hadhB ▸ Set.inter_subset_right
    have hB3 : (3 : Fin 4) ∉ B := fun h3 ↦
      absurd (hBsub h3) (by decide)
    let C : Set (Fin 4) := if (0 : Fin 4) ∈ B then insert 3 B else B
    have hBC : B ⊆ C := by
      dsimp only [C]; split_ifs
      · exact Set.subset_insert 3 B
      · exact Set.Subset.rfl
    have hC_inter : C ∩ ({0, 1, 2} : Set (Fin 4)) = B := by
      dsimp only [C]; split_ifs
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        refine ⟨fun ⟨hx, hxA⟩ ↦ ?_, fun hxB ↦ ⟨Or.inr hxB, hBsub hxB⟩⟩
        rcases hx with rfl | hxB
        · exact absurd hxA (by decide)
        · exact hxB
      · exact Set.inter_eq_left.mpr hBsub
    have hC_closed : FilterConvergence.IsClosed diamondLimit C := by
      rw [isClosed_iff_adherence_subset, adherence_diamondLimit]
      dsimp only [C]; split_ifs with h0
      · intro y hy
        rcases hy with hyC | (⟨_, hy13⟩ | ⟨_, rfl⟩)
        · exact hyC
        · rcases hy13 with rfl | rfl
          · right
            have h1 : (1 : Fin 4) ∈ diamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inl ⟨h0, Or.inl rfl⟩), by decide⟩
            rwa [hadhB] at h1
          · exact Set.mem_insert 3 B
        · right
          have h1 : (1 : Fin 4) ∈ diamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
            ⟨Or.inr (Or.inl ⟨h0, Or.inl rfl⟩), by decide⟩
          rw [hadhB] at h1
          have h2 : (2 : Fin 4) ∈ diamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
            ⟨Or.inr (Or.inr ⟨Or.inl h1, rfl⟩), by decide⟩
          rwa [hadhB] at h2
      · intro y hy
        rcases hy with hyB | (⟨h0', _⟩ | ⟨h13, rfl⟩)
        · exact hyB
        · exact False.elim (h0 h0')
        · rcases h13 with h1 | h3
          · have h2 : (2 : Fin 4) ∈ diamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inr ⟨Or.inl h1, rfl⟩), by decide⟩
            rwa [hadhB] at h2
          · exact False.elim (hB3 h3)
    refine Set.Subset.antisymm ?_ (Set.subset_inter (subset_closure diamondLimit B) hBsub)
    rintro x ⟨hxcl, hxA⟩
    rw [← hC_inter]
    exact ⟨FilterConvergence.closure_minimal hC_closed hBC hxcl, hxA⟩
  have hB : IsTSubspace diamondLimit ({0, 2, 3} : Set (Fin 4)) := by
    classical
    rw [isTSubspace_iff_adherence_inter_eq isPretopologicalSpace_diamondLimit.1]
    intro B hadhB
    rw [adherence_diamondLimit] at hadhB
    have hBsub : B ⊆ ({0, 2, 3} : Set (Fin 4)) := hadhB ▸ Set.inter_subset_right
    have hB1 : (1 : Fin 4) ∉ B := fun h1 ↦
      absurd (hBsub h1) (by decide)
    let C : Set (Fin 4) := if (0 : Fin 4) ∈ B then insert 1 B else B
    have hBC : B ⊆ C := by
      dsimp only [C]; split_ifs
      · exact Set.subset_insert 1 B
      · exact Set.Subset.rfl
    have hC_inter : C ∩ ({0, 2, 3} : Set (Fin 4)) = B := by
      dsimp only [C]; split_ifs
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        refine ⟨fun ⟨hx, hxB'⟩ ↦ ?_, fun hxB ↦ ⟨Or.inr hxB, hBsub hxB⟩⟩
        rcases hx with rfl | hxB
        · exact absurd hxB' (by decide)
        · exact hxB
      · exact Set.inter_eq_left.mpr hBsub
    have hC_closed : FilterConvergence.IsClosed diamondLimit C := by
      rw [isClosed_iff_adherence_subset, adherence_diamondLimit]
      dsimp only [C]; split_ifs with h0
      · intro y hy
        rcases hy with hyC | (⟨_, hy13⟩ | ⟨_, rfl⟩)
        · exact hyC
        · rcases hy13 with rfl | rfl
          · exact Set.mem_insert 1 B
          · right
            have h3 : (3 : Fin 4) ∈ diamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inl ⟨h0, Or.inr rfl⟩), by decide⟩
            rwa [hadhB] at h3
        · right
          have h3 : (3 : Fin 4) ∈ diamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
            ⟨Or.inr (Or.inl ⟨h0, Or.inr rfl⟩), by decide⟩
          rw [hadhB] at h3
          have h2 : (2 : Fin 4) ∈ diamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
            ⟨Or.inr (Or.inr ⟨Or.inr h3, rfl⟩), by decide⟩
          rwa [hadhB] at h2
      · intro y hy
        rcases hy with hyB | (⟨h0', _⟩ | ⟨h13, rfl⟩)
        · exact hyB
        · exact False.elim (h0 h0')
        · rcases h13 with h1 | h3
          · exact False.elim (hB1 h1)
          · have h2 : (2 : Fin 4) ∈ diamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inr ⟨Or.inr h3, rfl⟩), by decide⟩
            rwa [hadhB] at h2
    refine Set.Subset.antisymm ?_ (Set.subset_inter (subset_closure diamondLimit B) hBsub)
    rintro x ⟨hxcl, hxA⟩
    rw [← hC_inter]
    exact ⟨FilterConvergence.closure_minimal hC_closed hBC hxcl, hxA⟩
  have hAB : ¬ IsTSubspace diamondLimit (({0, 1, 2} : Set (Fin 4)) ∩ {0, 2, 3}) := by
    have hinter :
        (({0, 1, 2} : Set (Fin 4)) ∩ {0, 2, 3}) = insert (2 : Fin 4) ({0} : Set (Fin 4)) := by
      ext x; fin_cases x <;> decide
    rw [hinter]
    refine not_isTSubspace_insert_of_mem_closure_sdiff_adherence
      isPretopologicalSpace_diamondLimit.1 ?_ ?_
    · rw [FilterConvergence.mem_closure_iff]
      intro C hC h0C
      have h0 : (0 : Fin 4) ∈ C := h0C rfl
      have h1 : (1 : Fin 4) ∈ C := isClosed_iff_adherence_subset.mp hC
        (by rw [adherence_diamondLimit]; exact Or.inr (Or.inl ⟨h0, Or.inl rfl⟩))
      exact isClosed_iff_adherence_subset.mp hC
        (by rw [adherence_diamondLimit]; exact Or.inr (Or.inr ⟨Or.inl h1, rfl⟩))
    · rw [adherence_diamondLimit]
      rintro (h | (⟨_, hy13⟩ | ⟨h13, _⟩))
      · exact absurd h (by decide)
      · rcases hy13 with h | h <;> exact absurd h (by decide)
      · rcases h13 with h | h <;> exact absurd h (by decide)
  exact ⟨hA, hB, hAB⟩

/-- Čech closure operator for the symmetric diamond pretopology on `Fin 4`
(`0 ↔ 1 ↔ 2 ↔ 3 ↔ 0`, Castro Herrejón & Mynard, Remark `rem:neitherclosednoropen`). -/
def symDiamondAdherence (S : Set (Fin 4)) : Set (Fin 4) :=
  S ∪ {y : Fin 4 |
    ((0 ∈ S ∨ 2 ∈ S) ∧ (y = 1 ∨ y = 3)) ∨
    ((1 ∈ S ∨ 3 ∈ S) ∧ (y = 0 ∨ y = 2))}

/-- `symDiamondAdherence` is a Čech closure operator on `Fin 4`. -/
theorem isCechClosureOp_symDiamondAdherence :
    TopologicalSpace.IsCechClosureOp symDiamondAdherence := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨by ext y; simp [symDiamondAdherence], fun _ _ hx ↦ Or.inl hx,
    fun U V ↦ Set.ext fun y ↦ ?_⟩
  simp only [symDiamondAdherence, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- Symmetric diamond pretopology on `Fin 4` (`Remark rem:neitherclosednoropen`). -/
def symDiamondLimit : Filter (Fin 4) → Set (Fin 4) :=
  adherenceLimit symDiamondAdherence

/-- `symDiamondLimit` is a pretopological space with adherence `symDiamondAdherence`. -/
theorem isPretopologicalSpace_symDiamondLimit : IsPretopologicalSpace symDiamondLimit :=
  isPretopologicalSpace_adherenceLimit isCechClosureOp_symDiamondAdherence

@[simp]
theorem adherence_symDiamondLimit : adherence symDiamondLimit = symDiamondAdherence :=
  adherence_adherenceLimit isCechClosureOp_symDiamondAdherence

/-- **Remark `rem:neitherclosednoropen`** (Castro Herrejón & Mynard, Section 6): in
`symDiamondLimit` on `Fin 4`, `A = {0, 1, 2}` and `B = {0, 2, 3}` are non-singleton `T`-subspaces
that are neither closed nor open, yet `A ∩ B = {0, 2}` is not a `T`-subspace. -/
theorem symDiamondLimit_neither_closed_nor_open_TSubspaces :
    (IsTSubspace symDiamondLimit ({0, 1, 2} : Set (Fin 4)) ∧
      ¬ FilterConvergence.IsClosed symDiamondLimit ({0, 1, 2} : Set (Fin 4)) ∧
      ¬ FilterConvergence.IsOpen symDiamondLimit ({0, 1, 2} : Set (Fin 4))) ∧
    (IsTSubspace symDiamondLimit ({0, 2, 3} : Set (Fin 4)) ∧
      ¬ FilterConvergence.IsClosed symDiamondLimit ({0, 2, 3} : Set (Fin 4)) ∧
      ¬ FilterConvergence.IsOpen symDiamondLimit ({0, 2, 3} : Set (Fin 4))) ∧
    ¬ IsTSubspace symDiamondLimit (({0, 1, 2} : Set (Fin 4)) ∩ {0, 2, 3}) := by
  have hA_T : IsTSubspace symDiamondLimit ({0, 1, 2} : Set (Fin 4)) := by
    rw [isTSubspace_iff_adherence_inter_eq isPretopologicalSpace_symDiamondLimit.1]
    intro B hadhB
    rw [adherence_symDiamondLimit] at hadhB
    have hBsub : B ⊆ ({0, 1, 2} : Set (Fin 4)) := hadhB ▸ Set.inter_subset_right
    rcases Set.eq_empty_or_nonempty B with rfl | ⟨x, hxB⟩
    · have hcl_empty : FilterConvergence.closure symDiamondLimit ∅ = ∅ :=
        Set.Subset.antisymm
          (FilterConvergence.closure_minimal
            (fun _ hF _ _ ↦ by rcases hF Set.univ Filter.univ_mem with ⟨_, _, hy⟩; exact hy)
            (Set.empty_subset _))
          (Set.empty_subset _)
      simp [hcl_empty]
    · have hB_eq : B = ({0, 1, 2} : Set (Fin 4)) := by
        have hxA : x ∈ ({0, 1, 2} : Set (Fin 4)) := hBsub hxB
        have h1 : (1 : Fin 4) ∈ B := by
          fin_cases x
          · have : (1 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inl ⟨Or.inl hxB, Or.inl rfl⟩), by decide⟩
            rwa [hadhB] at this
          · exact hxB
          · have : (1 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inl ⟨Or.inr hxB, Or.inl rfl⟩), by decide⟩
            rwa [hadhB] at this
          · exact absurd hxA (by decide)
        have h0 : (0 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
          ⟨Or.inr (Or.inr ⟨Or.inl h1, Or.inl rfl⟩), by decide⟩
        rw [hadhB] at h0
        have h2 : (2 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 1, 2} : Set (Fin 4)) :=
          ⟨Or.inr (Or.inr ⟨Or.inl h1, Or.inr rfl⟩), by decide⟩
        rw [hadhB] at h2
        refine Set.Subset.antisymm hBsub fun y hy ↦ ?_
        fin_cases y
        · exact h0
        · exact h1
        · exact h2
        · exact absurd hy (by decide)
      rw [hB_eq]
      exact Set.inter_eq_right.mpr (subset_closure symDiamondLimit _)
  have hB_T : IsTSubspace symDiamondLimit ({0, 2, 3} : Set (Fin 4)) := by
    rw [isTSubspace_iff_adherence_inter_eq isPretopologicalSpace_symDiamondLimit.1]
    intro B hadhB
    rw [adherence_symDiamondLimit] at hadhB
    have hBsub : B ⊆ ({0, 2, 3} : Set (Fin 4)) := hadhB ▸ Set.inter_subset_right
    rcases Set.eq_empty_or_nonempty B with rfl | ⟨x, hxB⟩
    · have hcl_empty : FilterConvergence.closure symDiamondLimit ∅ = ∅ :=
        Set.Subset.antisymm
          (FilterConvergence.closure_minimal
            (fun _ hF _ _ ↦ by rcases hF Set.univ Filter.univ_mem with ⟨_, _, hy⟩; exact hy)
            (Set.empty_subset _))
          (Set.empty_subset _)
      simp [hcl_empty]
    · have hB_eq : B = ({0, 2, 3} : Set (Fin 4)) := by
        have hxB' : x ∈ ({0, 2, 3} : Set (Fin 4)) := hBsub hxB
        have h3 : (3 : Fin 4) ∈ B := by
          fin_cases x
          · have : (3 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inl ⟨Or.inl hxB, Or.inr rfl⟩), by decide⟩
            rwa [hadhB] at this
          · exact absurd hxB' (by decide)
          · have : (3 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
              ⟨Or.inr (Or.inl ⟨Or.inr hxB, Or.inr rfl⟩), by decide⟩
            rwa [hadhB] at this
          · exact hxB
        have h0 : (0 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
          ⟨Or.inr (Or.inr ⟨Or.inr h3, Or.inl rfl⟩), by decide⟩
        rw [hadhB] at h0
        have h2 : (2 : Fin 4) ∈ symDiamondAdherence B ∩ ({0, 2, 3} : Set (Fin 4)) :=
          ⟨Or.inr (Or.inr ⟨Or.inr h3, Or.inr rfl⟩), by decide⟩
        rw [hadhB] at h2
        refine Set.Subset.antisymm hBsub fun y hy ↦ ?_
        fin_cases y
        · exact h0
        · exact absurd hy (by decide)
        · exact h2
        · exact h3
      rw [hB_eq]
      exact Set.inter_eq_right.mpr (subset_closure symDiamondLimit _)
  have hA_not_closed : ¬ FilterConvergence.IsClosed symDiamondLimit ({0, 1, 2} : Set (Fin 4)) := by
    rw [isClosed_iff_adherence_subset, adherence_symDiamondLimit]
    intro hsub
    have : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) :=
      hsub (Or.inr (Or.inl ⟨Or.inl (by decide), Or.inr rfl⟩))
    exact absurd this (by decide)
  have hA_not_open : ¬ FilterConvergence.IsOpen symDiamondLimit ({0, 1, 2} : Set (Fin 4)) := by
    rw [isOpen_iff_isClosed_compl, isClosed_iff_adherence_subset, adherence_symDiamondLimit]
    intro hsub
    have h3c : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))ᶜ := by decide
    have : (0 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))ᶜ :=
      hsub (Or.inr (Or.inr ⟨Or.inr h3c, Or.inl rfl⟩))
    exact absurd this (by decide)
  have hB_not_closed : ¬ FilterConvergence.IsClosed symDiamondLimit ({0, 2, 3} : Set (Fin 4)) := by
    rw [isClosed_iff_adherence_subset, adherence_symDiamondLimit]
    intro hsub
    have : (1 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4)) :=
      hsub (Or.inr (Or.inl ⟨Or.inl (by decide), Or.inl rfl⟩))
    exact absurd this (by decide)
  have hB_not_open : ¬ FilterConvergence.IsOpen symDiamondLimit ({0, 2, 3} : Set (Fin 4)) := by
    rw [isOpen_iff_isClosed_compl, isClosed_iff_adherence_subset, adherence_symDiamondLimit]
    intro hsub
    have h1c : (1 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4))ᶜ := by decide
    have h0c : (0 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4))ᶜ :=
      hsub (Or.inr (Or.inr ⟨Or.inl h1c, Or.inl rfl⟩))
    have hnot0 : (0 : Fin 4) ∉ ({0, 2, 3} : Set (Fin 4))ᶜ := fun h ↦ h (Or.inl rfl)
    exact hnot0 h0c
  have hAB : ¬ IsTSubspace symDiamondLimit (({0, 1, 2} : Set (Fin 4)) ∩ {0, 2, 3}) := by
    have hinter :
        (({0, 1, 2} : Set (Fin 4)) ∩ {0, 2, 3}) = insert (2 : Fin 4) ({0} : Set (Fin 4)) := by
      ext x; fin_cases x <;> decide
    rw [hinter]
    refine not_isTSubspace_insert_of_mem_closure_sdiff_adherence
      isPretopologicalSpace_symDiamondLimit.1 ?_ ?_
    · rw [FilterConvergence.mem_closure_iff]
      intro C hC h0C
      have h0 : (0 : Fin 4) ∈ C := h0C rfl
      have h1 : (1 : Fin 4) ∈ C := isClosed_iff_adherence_subset.mp hC
        (by rw [adherence_symDiamondLimit]; exact Or.inr (Or.inl ⟨Or.inl h0, Or.inl rfl⟩))
      exact isClosed_iff_adherence_subset.mp hC
        (by rw [adherence_symDiamondLimit]; exact Or.inr (Or.inr ⟨Or.inl h1, Or.inr rfl⟩))
    · rw [adherence_symDiamondLimit]
      rintro (h | (⟨_, hy13⟩ | ⟨h13, _⟩))
      · exact absurd h (by decide)
      · rcases hy13 with h1 | h3
        · exact absurd h1 (by decide)
        · exact absurd h3 (by decide)
      · rcases h13 with h1 | h3
        · exact absurd h1 (by decide)
        · exact absurd h3 (by decide)
  exact ⟨⟨hA_T, hA_not_closed, hA_not_open⟩, ⟨hB_T, hB_not_closed, hB_not_open⟩, hAB⟩

end Counterexamples

section FiniteTSubspaces

variable {X : Type*}

/-- **Proposition** (Castro Herrejón & Mynard, Section 6): if `(X, ξ)` is a finite convergence
space, then `A ⊆ X` is a `T`-subspace if and only if for every `a, b ∈ A`, whenever there is a
directed path from `a` to `b`, there is also a directed path from `a` to `b` in `A`. -/
theorem isTSubspace_iff_forall_isDirectedPathIn [Finite X] {L : Filter X → Set X}
    (hL : IsKentSpace L) (A : Set X) :
    IsTSubspace L A ↔
      ∀ a ∈ A, ∀ b ∈ A,
        (∃ l : List X, IsDirectedPath L l ∧ l.head? = some a ∧ l.getLast? = some b) →
        (∃ l : List X, IsDirectedPathIn L A l ∧ l.head? = some a ∧ l.getLast? = some b) := by
  have hsub : IsKentSpace (subspace L A) := hL.subspace A
  have hadj_sub : ∀ x y : A, digraphAdj (subspace L A) x y ↔ digraphAdj L x.1 y.1 := by
    intro x y
    simp [digraphAdj_iff, mem_subspace_iff, Filter.map_pure]
  have hpath_iff :
      (∀ a ∈ A, ∀ b ∈ A,
        (∃ l : List X, IsDirectedPath L l ∧ l.head? = some a ∧ l.getLast? = some b) →
        (∃ l : List X, IsDirectedPathIn L A l ∧ l.head? = some a ∧ l.getLast? = some b)) ↔
      (∀ x y : A, Relation.ReflTransGen (digraphAdj L) x.1 y.1 →
        Relation.ReflTransGen (digraphAdj (subspace L A)) x y) := by
    constructor
    · intro h x y hxy
      obtain ⟨l, hl, hh, hlast⟩ := exists_isDirectedPath_iff_reflTransGen.mpr hxy
      obtain ⟨l', hl', hh', hlast'⟩ := h x.1 x.2 y.1 y.2 ⟨l, hl, hh, hlast⟩
      have hrelA :
          Relation.ReflTransGen (fun u v : A ↦ digraphAdj L u.1 v.1) x y :=
        exists_isDirectedPathIn_iff_reflTransGen.mp ⟨l', hl', hh', hlast'⟩
      clear hxy hl hh hlast l l' hl' hh' hlast' h
      induction hrelA with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ huv ih => exact ih.tail ((hadj_sub u v).mpr huv)
    · intro h a ha b hb hpath
      have hrel : Relation.ReflTransGen (digraphAdj L) a b :=
        exists_isDirectedPath_iff_reflTransGen.mp hpath
      have hrel_sub : Relation.ReflTransGen (digraphAdj (subspace L A)) ⟨a, ha⟩ ⟨b, hb⟩ :=
        h ⟨a, ha⟩ ⟨b, hb⟩ hrel
      have hrelA :
          Relation.ReflTransGen (fun u v : A ↦ digraphAdj L u.1 v.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
        clear hpath hrel h
        generalize hu : (⟨a, ha⟩ : A) = u at hrel_sub
        generalize hv : (⟨b, hb⟩ : A) = v at hrel_sub
        clear hu hv a ha b hb
        induction hrel_sub with
        | refl => exact Relation.ReflTransGen.refl
        | @tail w z _ hwz ih => exact ih.tail ((hadj_sub w z).mp hwz)
      exact exists_isDirectedPathIn_iff_reflTransGen.mpr hrelA
  rw [hpath_iff]
  constructor
  · intro hT x y hxy
    have hy_top : y.1 ∈ topologicalModification L (pure x.1) :=
      (mem_topologicalModification_pure_iff_reflTransGen hL).mpr hxy
    have hy_sub : y ∈ subspace (topologicalModification L) A (pure x) := by
      rw [mem_subspace_iff, Filter.map_pure]
      exact hy_top
    rw [hT] at hy_sub
    exact (mem_topologicalModification_pure_iff_reflTransGen hsub).mp hy_sub
  · intro hpath
    rw [isTSubspace_iff_isClosed hL.1 A]
    intro C hC
    rw [isClosed_iff_digraphAdj hsub] at hC
    intro F hCF x hx
    have hF_grill : Subtype.val '' C ∈ (Filter.map Subtype.val F).grill :=
      image_val_mem_grill_map_iff.mpr hCF
    have hex_c : ∃ c ∈ C, c.1 ∈ ⋂₀ (Filter.map Subtype.val F).sets := by
      classical
      by_contra hnot
      push Not at hnot
      have hfin : (Subtype.val '' C).Finite := Set.toFinite _
      have hmem_sets : ∀ z ∈ Subtype.val '' C, ∃ S ∈ Filter.map Subtype.val F, z ∉ S := by
        rintro _ ⟨c, hcC, rfl⟩
        have hc := hnot c hcC
        rw [Set.mem_sInter] at hc
        push Not at hc
        exact hc
      let S : X → Set X := fun z ↦
        if hz : z ∈ Subtype.val '' C then (hmem_sets z hz).choose else Set.univ
      have hinter_mem : (⋂ z ∈ hfin.toFinset, S z) ∈ Filter.map Subtype.val F := by
        refine (Filter.biInter_finset_mem hfin.toFinset).mpr fun z hz ↦ ?_
        have hz_im : z ∈ Subtype.val '' C := hfin.mem_toFinset.mp hz
        simp only [S, hz_im, ↓reduceDIte]
        exact (hmem_sets z hz_im).choose_spec.1
      obtain ⟨w, hw_inter, hwC⟩ := hF_grill _ hinter_mem
      have hw_in : w ∈ S w := Set.mem_iInter₂.mp hw_inter w (hfin.mem_toFinset.mpr hwC)
      simp only [S, hwC, ↓reduceDIte] at hw_in
      exact (hmem_sets w hwC).choose_spec.2 hw_in
    obtain ⟨c, hcC, hc_sInter⟩ := hex_c
    have hle_pure : pure c.1 ≤ Filter.map Subtype.val F :=
      fun T hT ↦ Filter.mem_pure.mpr (Set.mem_sInter.mp hc_sInter T hT)
    have hx_pure : x.1 ∈ topologicalModification L (pure c.1) :=
      isPreconvergence_topologicalModification L hle_pure hx
    have hrel : Relation.ReflTransGen (digraphAdj L) c.1 x.1 :=
      (mem_topologicalModification_pure_iff_reflTransGen hL).mp hx_pure
    have hrel_sub : Relation.ReflTransGen (digraphAdj (subspace L A)) c x := hpath c x hrel
    clear hx hx_pure hrel hle_pure hc_sInter hF_grill hCF F hpath
    generalize hc_eq : c = u at hrel_sub hcC
    clear hc_eq c
    induction hrel_sub with
    | refl => exact hcC
    | @tail w z _ hwz ih => exact hC w ih z hwz

end FiniteTSubspaces

end

end Papers.arxiv_2506_10939
