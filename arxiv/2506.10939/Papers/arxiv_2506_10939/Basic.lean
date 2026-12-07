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

public import PaperLib.Topology.UniformSpace.ConvergenceConnectedness
public import Mathlib.Topology.Sequences

/-!
# Preliminaries on Convergence Spaces and Connected Subsets (Sections 1–2)

Formalization of Sections 1 and 2 of Bryan Castro Herrejón and Frédéric Mynard,
*On connected subsets of a convergence space* (`arXiv:2506.10939v1`):

* Topological defect 1 (`HasTopologicalDefectOne`), equivalence with `S₀ ξ = T ξ`, and the
  characterization of topological spaces among pretopologies via idempotence of adherence.
* `prop:pretopconnect` (`isConnectedSubset_iff_pretopologicalModification`): a subset `A` of a
  convergence space `(X, ξ)` is `ξ`-connected if and only if it is `S₀ ξ`-connected.
* `prop:adhsandwich` (`isConnectedSubset_of_subset_adherence`): Dolecki–Mynard adherence sandwich.
* `prop:closedconn` (`isConnectedSubset_closure`): closure of a connected subset is connected.
* `prop:unionconnected` (`isConnectedSubset_iUnion`): union of connected subspaces with nonempty
  intersection is connected.
* `prop:iterated` (`isConnectedSubset_iteratedAdherence`): transfinite iterated adherences of a
  connected subspace are connected.
* `prop:S0xiTxi` (`isConnectedSubset_iff_topologicalModification_of_defectOne`,
  `isConnectedSubset_iff_topologicalModification_of_eq`): when `S₀ ξ = T ξ`,
  `ξ`-connected and `T ξ`-connected subsets coincide.
* **Remark 1** (`piLimit`, `prodLimit`, `isConnected_piLimit_iff`, `isConnected_prodLimit_iff`,
  `topologicalModification_piLimit_le`, `topologicalModification_prodLimit_ne`): product
  convergence, non-commutativity of `T` with products, and the equivalence between connectedness
  of a nonempty product convergence space and connectedness of each factor.
* Whyburn's accessibility spaces (`IsAccessibilitySpace`), Dolecki–Greco topologically maximal
  pretopologies (`IsTopologicallyMaximalPretopology`), the implication from accessibility to
  topological maximality (`isTopologicallyMaximalPretopology_of_isAccessibilitySpace`), the
  implication from Fréchet–Urysohn spaces with unique sequential limits
  (`isAccessibilitySpace_of_frechetUrysohn_unique_seq`), and the Corollary for convergence spaces
  whose topological modification is Hausdorff Fréchet–Urysohn
  (`isConnectedSubset_iff_topologicalModification_of_t2_frechetUrysohn`).
-/

namespace Papers.arxiv_2506_10939

public section

open Filter Set FilterConvergence
open scoped Topology

section TopologicalDefectOne

variable {X : Type*}

/-- A convergence space `(X, L)` has *topological defect 1* when the principal adherence operator
coincides with the closure operator of its topological modification (`adh_L A = cl_L A` for all
`A ⊆ X`). -/
@[expose] def HasTopologicalDefectOne (L : Filter X → Set X) : Prop :=
  ∀ A : Set X, adherence L A = FilterConvergence.closure L A

private lemma pretopologicalModification_eq_adherenceLimit (M : Filter X → Set X) :
    pretopologicalModification M = adherenceLimit (adherence M) := by
  ext G z
  simp only [mem_pretopologicalModification_iff, mem_adherenceLimit_iff, mem_adherence_iff,
    Filter.le_def, mem_nhds_iff]
  refine ⟨fun h S hS ↦ ?_, fun h B hB ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hSc : Sᶜ ∈ G := h Sᶜ fun H hzH ↦ by_contra fun hScH ↦
      hnot H (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hScH)) hzH
    exact Filter.mem_grill_iff_compl_notMem.mp hS hSc
  · by_contra hnot
    obtain ⟨H, hBcH, hzH⟩ := h Bᶜ (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hnot))
    exact Filter.mem_grill_iff_compl_notMem.mp hBcH (by simpa using hB H hzH)

/-- Helper lemma: the adherence of `topologicalModification L` coincides with
`FilterConvergence.closure L` for any Kent convergence space `L`. -/
lemma adherence_topologicalModification {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    adherence (topologicalModification L) A = FilterConvergence.closure L A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  have htop : topologicalLimit X = topologicalModification L :=
    topologicalLimit_topologicalModificationTopology hL
  have hcl : _root_.closure A = FilterConvergence.closure L A :=
    closure_topologicalModificationTopology_eq hL A
  rw [← htop, ← hcl]
  ext x
  simp only [mem_adherence_iff, mem_topologicalLimit_iff_opens, _root_.mem_closure_iff]
  refine ⟨fun ⟨F, hAF, hxF⟩ U hU hxU ↦ ?_, fun hx ↦ ?_⟩
  · rcases hAF U (hxF U hU hxU) with ⟨y, hyU, hyA⟩
    exact ⟨y, hyU, hyA⟩
  · refine ⟨𝓝 x ⊓ 𝓟 A, ?_, fun U hU hxU ↦ Filter.mem_inf_of_left (hU.mem_nhds hxU)⟩
    intro S hS
    rw [Filter.mem_inf_principal] at hS
    rcases mem_nhds_iff.mp hS with ⟨U, hUT, hU, hxU⟩
    rcases hx U hU hxU with ⟨y, hyU, hyA⟩
    exact ⟨y, hUT hyU hyA, hyA⟩

/-- Topological defect 1 is equivalent to the equality `S₀ L = T L` between the pretopological
and topological modifications of a Kent convergence space `L`. -/
theorem hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification
    {L : Filter X → Set X} (hL : IsKentSpace L) :
    HasTopologicalDefectOne L ↔
      pretopologicalModification L = topologicalModification L := by
  constructor
  · intro hdef
    rw [pretopologicalModification_eq_adherenceLimit]
    ext F x
    simp only [mem_adherenceLimit_iff, mem_topologicalModification_iff]
    refine ⟨fun h A hAF hAclosed ↦ ?_, fun h A hAF ↦ ?_⟩
    · have hAeq : adherence L A = A :=
        Set.Subset.antisymm (isClosed_iff_adherence_subset.mp hAclosed)
          ((forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 A)
      exact hAeq ▸ h A hAF
    · rw [hdef A]
      exact mem_closure_iff.mpr fun B hB hAB ↦ h B (Filter.grill_mono_set hAB hAF) hB
  · intro heq A
    have hadhS0 : adherence (pretopologicalModification L) A = adherence L A := by
      rw [pretopologicalModification_eq_adherenceLimit,
        adherence_adherenceLimit (isCechClosureOp_adherence hL)]
    rw [← hadhS0, heq, adherence_topologicalModification hL]

/-- A pretopological space is topological (i.e. `L = topologicalModification L`) if and only if
its principal adherence operator is idempotent (`adh_L (adh_L A) = adh_L A` for all `A`),
equivalently if it has topological defect 1. -/
theorem isTopological_iff_adherence_idem {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L) :
    L = topologicalModification L ↔ ∀ A : Set X, adherence L (adherence L A) = adherence L A := by
  have hS0 : pretopologicalModification L = L := by
    rw [pretopologicalModification_eq_adherenceLimit, adherenceLimit_adherence hL]
  constructor
  · intro htop A
    have hdef : HasTopologicalDefectOne L :=
      (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification hL.1).mpr
        (hS0.trans htop)
    rw [hdef A, hdef (FilterConvergence.closure L A), closure_idem]
  · intro hidem
    have hdef : HasTopologicalDefectOne L := by
      intro A
      refine Set.Subset.antisymm
        (fun x hx ↦ mem_closure_iff.mpr fun B hB hAB ↦
          isClosed_iff_adherence_subset.mp hB ((isAdherenceOp_adherence L).monotone hAB hx))
        (closure_minimal ?_ ((forall_subset_adherence_iff_isCentered hL.1.1).mpr hL.1.2 A))
      rw [isClosed_iff_adherence_subset]
      exact (hidem A).subset
    have heq : pretopologicalModification L = topologicalModification L :=
      (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification
        hL.1).mp hdef
    rw [hS0] at heq
    exact heq

end TopologicalDefectOne

section ConnectednessProperties

variable {X : Type*}

/-- **Proposition `prop:pretopconnect`** (Castro Herrejón & Mynard, Section 2): a subset `A` of
a convergence space `(X, ξ)` is `ξ`-connected if and only if it is `S₀ ξ`-connected. -/
theorem isConnectedSubset_iff_pretopologicalModification {L : Filter X → Set X}
    (hL : IsKentSpace L) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (pretopologicalModification L) A :=
  isConnectedSubset_pretopologicalModification_iff hL A

/-- **Proposition `prop:adhsandwich`** (Dolecki–Mynard, Prop. XII.1.25): if `A` is a
`ξ`-connected subset of `X` and `A ⊆ B ⊆ adh_ξ A`, then `B` is also `ξ`-connected. -/
theorem isConnectedSubset_of_subset_adherence {L : Filter X → Set X} (hL : IsKentSpace L)
    {A B : Set X} (hA : IsConnectedSubset L A) (hAB : A ⊆ B) (hBadh : B ⊆ adherence L A) :
    IsConnectedSubset L B :=
  hA.of_subset_adherence hL hAB hBadh

/-- **Proposition `prop:closedconn`** (Castro Herrejón & Mynard, Section 2): if `S` is a
`ξ`-connected subset of `X`, then `cl_ξ S` is `ξ`-connected. -/
theorem isConnectedSubset_closure {L : Filter X → Set X} (hL : IsKentSpace L) {S : Set X}
    (hS : IsConnectedSubset L S) :
    IsConnectedSubset L (FilterConvergence.closure L S) :=
  hS.closure hL

/-- **Proposition `prop:unionconnected`** (Dolecki–Mynard, Corollary XX.1.22): if
`{A_t : t ∈ T}` is a collection of connected subspaces of a convergence space `(X, ξ)` and
`⋂ t, A_t` is nonempty, then `⋃ t, A_t` is also a connected subspace. -/
theorem isConnectedSubset_iUnion {ι : Sort*} {L : Filter X → Set X}
    {A : ι → Set X} (hA : ∀ i, IsConnectedSubset L (A i)) (hne : (⋂ i, A i).Nonempty) :
    IsConnectedSubset L (⋃ i, A i) :=
  FilterConvergence.isConnectedSubset_iUnion hA hne

/-- **Proposition `prop:iterated`** (Castro Herrejón & Mynard, Section 2): if `A` is a connected
subspace of a convergence space `(X, ξ)`, then `adh_ξ^α A` is connected for every ordinal `α`. -/
theorem isConnectedSubset_iteratedAdherence {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} (hA : IsConnectedSubset L A) (α : Ordinal) :
    IsConnectedSubset L (iteratedAdherence L α A) :=
  hA.iteratedAdherence hL α

/-- **Proposition `prop:S0xiTxi`** (Castro Herrejón & Mynard, Section 2): if `(X, ξ)` is a
convergence space with topological defect 1 (equivalently, `S₀ ξ = T ξ`), then `ξ`-connected
subsets and `T ξ`-connected subsets coincide. -/
theorem isConnectedSubset_iff_topologicalModification_of_defectOne {L : Filter X → Set X}
    (hL : IsKentSpace L) (hdef : HasTopologicalDefectOne L) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  have heq : pretopologicalModification L = topologicalModification L :=
    (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification hL).mp hdef
  rw [isConnectedSubset_iff_pretopologicalModification hL A, heq]

/-- Variant of Proposition `prop:S0xiTxi` phrased directly in terms of `S₀ ξ = T ξ`. -/
theorem isConnectedSubset_iff_topologicalModification_of_eq {L : Filter X → Set X}
    (hL : IsKentSpace L) (heq : pretopologicalModification L = topologicalModification L)
    (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  rw [isConnectedSubset_iff_pretopologicalModification hL A, heq]

end ConnectednessProperties

section AccessibilityAndFrechetUrysohn

variable {X : Type*}

/-- Whyburn's *accessibility space* property (Whyburn 1970; Castro Herrejón & Mynard, Section 2):
a topological space `(X, τ)` is an accessibility space if for each `x₀ ∈ X` and every `H ⊆ X` with
`x₀ ∈ cl_τ(H \ {x₀})`, there is a closed subset `F` of `X` with `x₀ ∈ cl_τ(F \ {x₀})` and
`x₀ ∉ cl_τ((F \ H) \ {x₀})`. -/
def IsAccessibilitySpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x₀ : X) (H : Set X), x₀ ∈ _root_.closure (H \ {x₀}) →
    ∃ F : Set X, _root_.IsClosed F ∧ x₀ ∈ _root_.closure (F \ {x₀}) ∧
      x₀ ∉ _root_.closure ((F \ H) \ {x₀})

/-- Dolecki–Greco *topologically maximal pretopology* (Dolecki & Greco 1984; Castro Herrejón &
Mynard, Section 2): a pretopology `τ` on `X` is topologically maximal within the class of
pretopologies if every pretopology `σ` finer than `τ` with `T σ = T τ` coincides with `τ`. -/
def IsTopologicallyMaximalPretopology (τ : Filter X → Set X) : Prop :=
  ∀ σ : Filter X → Set X, IsPretopologicalSpace σ → IsFiner σ τ →
    topologicalModification σ = topologicalModification τ → σ = τ

/-- Every accessibility topological space `(X, τ)` has its induced limit operator
`topologicalLimit X` topologically maximal within the class of pretopologies (Dolecki & Greco
1984; Dolecki & Pillot 1998). -/
theorem isTopologicallyMaximalPretopology_of_isAccessibilitySpace [TopologicalSpace X]
    (hacc : IsAccessibilitySpace X) :
    IsTopologicallyMaximalPretopology (topologicalLimit X) := by
  intro σ hσ hfiner htop
  have hadh_top : ∀ S : Set X, adherence (topologicalLimit X) S = _root_.closure S := by
    intro S
    ext x
    simp only [mem_adherence_iff, mem_topologicalLimit_iff_opens, _root_.mem_closure_iff]
    refine ⟨fun ⟨F, hSF, hxF⟩ U hU hxU ↦ ?_, fun hx ↦ ?_⟩
    · rcases hSF U (hxF U hU hxU) with ⟨y, hyU, hyS⟩
      exact ⟨y, hyU, hyS⟩
    · refine ⟨𝓝 x ⊓ 𝓟 S, ?_, fun U hU hxU ↦ Filter.mem_inf_of_left (hU.mem_nhds hxU)⟩
      intro T hT
      rw [Filter.mem_inf_principal] at hT
      rcases mem_nhds_iff.mp hT with ⟨U, hUT, hU, hxU⟩
      rcases hx U hU hxU with ⟨y, hyU, hyS⟩
      exact ⟨y, hUT hyU hyS, hyS⟩
  have hclosed_top : ∀ A : Set X, FilterConvergence.IsClosed (topologicalLimit X) A ↔
      _root_.IsClosed A := by
    intro A
    rw [isClosed_iff_adherence_subset, hadh_top, closure_subset_iff_isClosed]
  have htop_tau : topologicalModification (topologicalLimit X) = topologicalLimit X := by
    ext F x
    simp only [mem_topologicalModification_iff, mem_topologicalLimit_iff_opens, hclosed_top]
    refine ⟨fun h U hU hxU ↦ by_contra fun hUF ↦ ?_, fun h A hAF hAclosed ↦ by_contra fun hxA ↦ ?_⟩
    · have hUc : Uᶜ ∈ F.grill := Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hUF)
      exact h Uᶜ hUc hU.isClosed_compl hxU
    · have hAc_mem : Aᶜ ∈ F := h Aᶜ hAclosed.isOpen_compl hxA
      exact Filter.mem_grill_iff_compl_notMem.mp hAF hAc_mem
  rw [htop_tau] at htop
  suffices hadh : adherence σ = _root_.closure by
    rw [← adherenceLimit_adherence hσ, hadh]
    ext F x
    simp only [mem_adherenceLimit_iff, mem_topologicalLimit_iff_opens]
    constructor
    · intro h U hU hxU
      by_contra hUF
      have hUc : Uᶜ ∈ F.grill :=
        Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hUF)
      have hxUc : x ∈ _root_.closure Uᶜ := h Uᶜ hUc
      rw [hU.isClosed_compl.closure_eq] at hxUc
      exact hxUc hxU
    · intro h S hSF
      by_contra hxS
      have hx_in : x ∈ (_root_.closure S)ᶜ := by
        simpa using hxS
      exact Filter.mem_grill_iff_compl_notMem.mp hSF
        (Filter.mem_of_superset (h (_root_.closure S)ᶜ isClosed_closure.isOpen_compl hx_in)
          (Set.compl_subset_compl.mpr subset_closure))
  ext H x₀
  refine ⟨fun ⟨F, hHF, hxF⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hadh_top H]
    exact ⟨F, hHF, hfiner F hxF⟩
  · by_contra hnot
    have hx₀H : x₀ ∉ H := fun hxH ↦
      hnot ((forall_subset_adherence_iff_isCentered hσ.1.1).mpr hσ.1.2 H hxH)
    have hHdiff : H \ {x₀} = H := Set.sdiff_singleton_eq_self hx₀H
    have hxcl : x₀ ∈ _root_.closure (H \ {x₀}) := by rwa [hHdiff]
    rcases hacc x₀ H hxcl with ⟨F, hFclosed, hxF, hxFH⟩
    have hnot1 : x₀ ∉ adherence σ (H \ {x₀}) := by rwa [hHdiff]
    have hnot2 : x₀ ∉ adherence σ ((F \ H) \ {x₀}) := fun ⟨G, hG, hxG⟩ ↦ by
      have hmem' : x₀ ∈ adherence (topologicalLimit X) ((F \ H) \ {x₀}) :=
        ⟨G, hG, hfiner G hxG⟩
      rw [hadh_top] at hmem'
      exact hxFH hmem'
    have hnot_union :
        x₀ ∉ adherence σ ((H \ {x₀}) ∪ ((F \ H) \ {x₀})) := by
      rw [(isAdherenceOp_adherence σ).2]
      exact not_or.mpr ⟨hnot1, hnot2⟩
    have hsub_union : F \ {x₀} ⊆ (H \ {x₀}) ∪ ((F \ H) \ {x₀}) := by
      intro y ⟨hyF, hyx⟩
      by_cases hyH : y ∈ H
      · exact Or.inl ⟨hyH, hyx⟩
      · exact Or.inr ⟨⟨hyF, hyH⟩, hyx⟩
    have hnotF : x₀ ∉ adherence σ (F \ {x₀}) := fun hmem ↦
      hnot_union ((isAdherenceOp_adherence σ).monotone hsub_union hmem)
    have hF_sigma_closed : FilterConvergence.IsClosed σ F := by
      rw [← isClosed_topologicalModification_iff, htop, hclosed_top]
      exact hFclosed
    have hFdiff_sigma_closed : FilterConvergence.IsClosed σ (F \ {x₀}) := by
      rw [isClosed_iff_adherence_subset]
      intro y hy
      have hyF : y ∈ F :=
        isClosed_iff_adherence_subset.mp hF_sigma_closed
          ((isAdherenceOp_adherence σ).monotone Set.sdiff_subset hy)
      refine ⟨hyF, ?_⟩
      rintro rfl
      exact hnotF hy
    have hFdiff_tau_closed : _root_.IsClosed (F \ {x₀}) := by
      rw [← hclosed_top, ← htop, isClosed_topologicalModification_iff]
      exact hFdiff_sigma_closed
    rw [hFdiff_tau_closed.closure_eq] at hxF
    exact hxF.2 rfl

/-- Any Fréchet–Urysohn topological space in which convergent sequences have unique limits is an
accessibility space (Whyburn 1970; Chigr & Mynard 2019; Castro Herrejón & Mynard, Section 2). -/
theorem isAccessibilitySpace_of_frechetUrysohn_unique_seq [TopologicalSpace X]
    [FrechetUrysohnSpace X]
    (huniq : ∀ {u : ℕ → X} {a b : X}, Tendsto u atTop (𝓝 a) → Tendsto u atTop (𝓝 b) → a = b) :
    IsAccessibilitySpace X := by
  intro x₀ H hxcl
  rcases seqClosure_eq_closure (s := H \ {x₀}) ▸ hxcl with ⟨u, huH, hux₀⟩
  let F : Set X := {x₀} ∪ Set.range u
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rcases seqClosure_eq_closure (s := F) ▸ hy with ⟨v, hvF, hvy⟩
    by_cases hinf_x₀ : ∃ᶠ m in atTop, v m = x₀
    · rcases extraction_of_frequently_atTop hinf_x₀ with ⟨φ, hφ_mono, hφ_eq⟩
      have hconst : Tendsto (fun _ : ℕ ↦ x₀) atTop (𝓝 y) :=
        (hvy.comp hφ_mono.tendsto_atTop).congr fun n ↦ hφ_eq n
      exact Or.inl (huniq hconst tendsto_const_nhds)
    · rw [Filter.not_frequently, Filter.eventually_atTop] at hinf_x₀
      rcases hinf_x₀ with ⟨m₀, hm₀⟩
      classical
      let k : ℕ → ℕ := fun m ↦ if hm : ∃ n, u n = v m then hm.choose else 0
      have hk_eq : ∀ m ≥ m₀, u (k m) = v m := by
        intro m hm
        have hv_mem : ∃ n, u n = v m := by
          rcases hvF m with h0 | hmem
          · exact False.elim (hm₀ m hm h0)
          · exact hmem
        simp only [k, hv_mem, ↓reduceDIte]
        exact hv_mem.choose_spec
      by_cases hbdd : BddAbove (Set.range k)
      · rcases hbdd with ⟨M, hM⟩
        have hmem_fin : ∀ m, k m ∈ Finset.Iic M :=
          fun m ↦ Finset.mem_Iic.mpr (hM ⟨m, rfl⟩)
        have hex_freq : ∃ n₀ ∈ Finset.Iic M, ∃ᶠ m in atTop, k m = n₀ := by
          by_contra hall
          push Not at hall
          have hev_all : ∀ᶠ m in atTop, ∀ n₀ ∈ Finset.Iic M, k m ≠ n₀ :=
            Filter.eventually_all_finset (Finset.Iic M) |>.mpr hall
          rcases (hev_all.and (Filter.eventually_ge_atTop m₀)).exists with ⟨m, hm1, _⟩
          exact hm1 (k m) (hmem_fin m) rfl
        rcases hex_freq with ⟨n₀, _, hfreq_n₀⟩
        rcases extraction_of_frequently_atTop
          (hfreq_n₀.and_eventually (Filter.eventually_ge_atTop m₀)) with ⟨φ, hφ_mono, hφ_prop⟩
        have hconst : Tendsto (fun _ : ℕ ↦ u n₀) atTop (𝓝 y) := by
          refine (hvy.comp hφ_mono.tendsto_atTop).congr fun i ↦ ?_
          change v (φ i) = u n₀
          rw [← hk_eq (φ i) (hφ_prop i).2, (hφ_prop i).1]
        exact Or.inr ⟨n₀, huniq tendsto_const_nhds hconst⟩
      · have hstep : ∀ (a b : ℕ), ∃ m > a, b < k m := by
          intro a b
          by_contra hno_m
          push Not at hno_m
          refine hbdd ⟨max b ((Finset.Iic a).sup k), ?_⟩
          rintro _ ⟨m, rfl⟩
          by_cases hma : m ≤ a
          · exact le_max_of_le_right (Finset.le_sup (Finset.mem_Iic.mpr hma))
          · exact le_max_of_le_left (hno_m m (Nat.lt_of_not_ge hma))
        let ψ : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦ (hstep prev (k prev)).choose
        have hψ_ge : ∀ i, m₀ ≤ ψ i := by
          intro i
          induction i with
          | zero => exact le_rfl
          | succ i ih => exact le_trans ih (le_of_lt (hstep (ψ i) (k (ψ i))).choose_spec.1)
        have hψ_strict : StrictMono ψ :=
          strictMono_nat_of_lt_succ fun i ↦ (hstep (ψ i) (k (ψ i))).choose_spec.1
        have hkψ_strict : StrictMono (k ∘ ψ) :=
          strictMono_nat_of_lt_succ fun i ↦ (hstep (ψ i) (k (ψ i))).choose_spec.2
        have hlim_x₀ : Tendsto (u ∘ k ∘ ψ) atTop (𝓝 x₀) :=
          hux₀.comp hkψ_strict.tendsto_atTop
        have hlim_y : Tendsto (u ∘ k ∘ ψ) atTop (𝓝 y) :=
          (hvy.comp hψ_strict.tendsto_atTop).congr fun i ↦ (hk_eq (ψ i) (hψ_ge i)).symm
        exact Or.inl (huniq hlim_y hlim_x₀)
  · rw [← seqClosure_eq_closure]
    refine ⟨u, fun n ↦ ⟨Or.inr ⟨n, rfl⟩, (huH n).2⟩, hux₀⟩
  · have hempty : (F \ H) \ {x₀} = ∅ := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and,
        F, Set.mem_union, Set.mem_range]
      rintro ⟨rfl | ⟨n, rfl⟩, hzH⟩ hzx₀
      · exact hzx₀ rfl
      · exact hzH (huH n).1
    rw [hempty, closure_empty]
    exact Set.notMem_empty x₀

/-- Any Hausdorff Fréchet–Urysohn topological space is an accessibility space. -/
theorem isAccessibilitySpace_of_frechetUrysohn_t2 [TopologicalSpace X] [FrechetUrysohnSpace X]
    [T2Space X] :
    IsAccessibilitySpace X :=
  isAccessibilitySpace_of_frechetUrysohn_unique_seq fun ha hb ↦ tendsto_nhds_unique ha hb

/-- If `(X, ξ)` is a convergence space whose topological modification `T ξ` is an accessibility
space, then `S₀ ξ = T ξ` and `ξ`-connected subsets coincide with `T ξ`-connected subsets
(Castro Herrejón & Mynard, Section 2). -/
theorem isConnectedSubset_iff_topologicalModification_of_accessibility {L : Filter X → Set X}
    (hL : IsKentSpace L)
    (hacc : @IsAccessibilitySpace X (topologicalModificationTopology hL)) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  have hmax : IsTopologicallyMaximalPretopology (topologicalLimit X) :=
    isTopologicallyMaximalPretopology_of_isAccessibilitySpace hacc
  have htop_eq : topologicalLimit X = topologicalModification L :=
    topologicalLimit_topologicalModificationTopology hL
  have hS0_eq : pretopologicalModification L = topologicalModification L := by
    rw [← htop_eq]
    refine hmax (pretopologicalModification L)
      (isPretopologicalSpace_pretopologicalModification hL.2) ?_ ?_
    · rw [htop_eq]
      exact pretopologicalModification_minimal
        (htop_eq ▸ isPretopologicalSpace_topologicalLimit)
        (isFiner_topologicalModification L)
    · rw [htop_eq]
      ext F x
      simp only [mem_topologicalModification_iff, isClosed_iff_adherence_subset]
      have hadhS0 : adherence (pretopologicalModification L) = adherence L := by
        rw [pretopologicalModification_eq_adherenceLimit,
          adherence_adherenceLimit (isCechClosureOp_adherence hL)]
      simp only [hadhS0, adherence_topologicalModification hL]
      refine forall₂_congr fun B _ ↦ imp_congr_left
        ⟨fun hB ↦ FilterConvergence.closure_minimal
            (isClosed_iff_adherence_subset.mpr hB) Set.Subset.rfl,
          fun hB x hx ↦ hB (mem_closure_iff.mpr fun C hC hBC ↦
            isClosed_iff_adherence_subset.mp hC ((isAdherenceOp_adherence L).monotone hBC hx))⟩
  exact isConnectedSubset_iff_topologicalModification_of_eq hL hS0_eq A

/-- **Corollary** (Castro Herrejón & Mynard, Section 2): if `(X, ξ)` is a convergence space for
which `T ξ` is a Hausdorff Fréchet–Urysohn topology, then `ξ`-connected and `T ξ`-connected
subsets coincide. -/
theorem isConnectedSubset_iff_topologicalModification_of_t2_frechetUrysohn {L : Filter X → Set X}
    (hL : IsKentSpace L)
    (hfu : @FrechetUrysohnSpace X (topologicalModificationTopology hL))
    (ht2 : @T2Space X (topologicalModificationTopology hL)) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (topologicalModification L) A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  exact isConnectedSubset_iff_topologicalModification_of_accessibility hL
    isAccessibilitySpace_of_frechetUrysohn_t2 A

end AccessibilityAndFrechetUrysohn

section ProductConnectedness

/-- Product filter limit operator `piLimit L` on `∀ i : ι, X i`, defined as the initial
convergence along all coordinate projections `fun x : ∀ i, X i ↦ x i`
(Castro Herrejón & Mynard, Section 1 and Remark 1). -/
@[expose] def piLimit {ι : Type*} {X : ι → Type*} (L : ∀ i : ι, Filter (X i) → Set (X i))
    (F : Filter (∀ i : ι, X i)) : Set (∀ i : ι, X i) :=
  {x : ∀ i : ι, X i | ∀ i : ι, x i ∈ L i (Filter.map (fun y ↦ y i) F)}

/-- Definitional unfolding of `piLimit`. -/
lemma piLimit_def {ι : Type*} {X : ι → Type*} (L : ∀ i : ι, Filter (X i) → Set (X i))
    (F : Filter (∀ i : ι, X i)) :
    piLimit L F = {x : ∀ i : ι, X i | ∀ i : ι, x i ∈ L i (Filter.map (fun y ↦ y i) F)} :=
  rfl

/-- Membership characterization for `piLimit`. -/
@[simp, grind =]
lemma mem_piLimit_iff {ι : Type*} {X : ι → Type*} {L : ∀ i : ι, Filter (X i) → Set (X i)}
    {F : Filter (∀ i : ι, X i)} {x : ∀ i : ι, X i} :
    x ∈ piLimit L F ↔ ∀ i : ι, x i ∈ L i (Filter.map (fun y ↦ y i) F) :=
  Iff.rfl

/-- Any product of Kent convergence spaces is a Kent convergence space. -/
theorem isKentSpace_piLimit {ι : Type*} {X : ι → Type*}
    {L : ∀ i : ι, Filter (X i) → Set (X i)} (hL : ∀ i, IsKentSpace (L i)) :
    IsKentSpace (piLimit L) := by
  refine ⟨fun F G hFG x hx i ↦ (hL i).1 (Filter.map_mono hFG) (hx i), fun x i ↦ ?_⟩
  rw [Filter.map_pure]
  exact (hL i).2 (x i)

/-- Binary product filter limit operator `prodLimit L₁ L₂` on `X × Y`
(Castro Herrejón & Mynard, Section 1 and Remark 1). -/
@[expose] def prodLimit {X Y : Type*} (L₁ : Filter X → Set X) (L₂ : Filter Y → Set Y)
    (F : Filter (X × Y)) : Set (X × Y) :=
  {p : X × Y | p.1 ∈ L₁ (Filter.map Prod.fst F) ∧ p.2 ∈ L₂ (Filter.map Prod.snd F)}

/-- Definitional unfolding of `prodLimit`. -/
lemma prodLimit_def {X Y : Type*} (L₁ : Filter X → Set X) (L₂ : Filter Y → Set Y)
    (F : Filter (X × Y)) :
    prodLimit L₁ L₂ F =
      {p : X × Y | p.1 ∈ L₁ (Filter.map Prod.fst F) ∧ p.2 ∈ L₂ (Filter.map Prod.snd F)} :=
  rfl

/-- Membership characterization for `prodLimit`. -/
@[simp, grind =]
lemma mem_prodLimit_iff {X Y : Type*} {L₁ : Filter X → Set X} {L₂ : Filter Y → Set Y}
    {F : Filter (X × Y)} {p : X × Y} :
    p ∈ prodLimit L₁ L₂ F ↔
      p.1 ∈ L₁ (Filter.map Prod.fst F) ∧ p.2 ∈ L₂ (Filter.map Prod.snd F) :=
  Iff.rfl

/-- The binary product of Kent convergence spaces is a Kent convergence space. -/
theorem isKentSpace_prodLimit {X Y : Type*} {L₁ : Filter X → Set X} {L₂ : Filter Y → Set Y}
    (h₁ : IsKentSpace L₁) (h₂ : IsKentSpace L₂) :
    IsKentSpace (prodLimit L₁ L₂) := by
  refine ⟨fun F G hFG p ⟨hp1, hp2⟩ ↦ ⟨h₁.1 (Filter.map_mono hFG) hp1,
    h₂.1 (Filter.map_mono hFG) hp2⟩, fun p ↦ ?_⟩
  simp only [mem_prodLimit_iff, Filter.map_pure]
  exact ⟨h₁.2 p.1, h₂.2 p.2⟩

private lemma isClosed_preimage_of_isContinuous {X Y : Type*}
    {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y}
    (hf : IsContinuous L_X L_Y f) {C : Set Y} (hC : FilterConvergence.IsClosed L_Y C) :
    FilterConvergence.IsClosed L_X (f ⁻¹' C) := by
  intro F hCF x hx
  have hmap : C ∈ (Filter.map f F).grill := by
    intro S hS
    obtain ⟨w, hw1, hw2⟩ := hCF (f ⁻¹' S) hS
    exact ⟨f w, hw1, hw2⟩
  exact hC hmap (hf hx)

private lemma isClopen_preimage_of_isContinuous {X Y : Type*}
    {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y}
    (hf : IsContinuous L_X L_Y f) {U : Set Y} (hU : IsClopen L_Y U) :
    IsClopen L_X (f ⁻¹' U) := by
  refine ⟨isClosed_preimage_of_isContinuous hf hU.1, fun F ⟨x, hxF, hxU⟩ ↦ ?_⟩
  exact hU.2 ⟨f x, hf hxF, hxU⟩

/-- For any family of convergence spaces, the topological modification of the product is finer than
the product of the topological modifications (`T(∏ ξᵢ) ≥ ∏ T(ξᵢ)`). -/
theorem topologicalModification_piLimit_le {ι : Type*} {X : ι → Type*}
    (L : ∀ i : ι, Filter (X i) → Set (X i)) :
    IsFiner (topologicalModification (piLimit L))
      (piLimit fun i ↦ topologicalModification (L i)) := by
  intro F x hx i A hAF hAclosed
  have hproj : IsContinuous (piLimit L) (L i) (fun y : ∀ j, X j ↦ y i) :=
    fun _ _ hy ↦ hy i
  have hpre_grill : (fun y : ∀ j, X j ↦ y i) ⁻¹' A ∈ F.grill := by
    intro S hS
    obtain ⟨w, hw1, hw2⟩ := hAF ((fun y : ∀ j, X j ↦ y i) '' S) (Filter.image_mem_map hS)
    obtain ⟨y, hyS, rfl⟩ := hw1
    exact ⟨y, hyS, hw2⟩
  exact hx _ hpre_grill (isClosed_preimage_of_isContinuous hproj hAclosed)

/-- Binary version: the topological modification of a binary product is finer than the product of
the topological modifications (`T(ξ₁ × ξ₂) ≥ T(ξ₁) × T(ξ₂)`). -/
theorem topologicalModification_prodLimit_le {X Y : Type*}
    (L₁ : Filter X → Set X) (L₂ : Filter Y → Set Y) :
    IsFiner (topologicalModification (prodLimit L₁ L₂))
      (prodLimit (topologicalModification L₁) (topologicalModification L₂)) := by
  intro F p hp
  refine ⟨fun A hAF hAclosed ↦ ?_, fun B hBF hBclosed ↦ ?_⟩
  · have hfst : IsContinuous (prodLimit L₁ L₂) L₁ Prod.fst := fun _ _ hq ↦ hq.1
    have hpre : Prod.fst ⁻¹' A ∈ F.grill := fun S hS ↦ by
      obtain ⟨w, ⟨q, hqS, rfl⟩, hwA⟩ := hAF (Prod.fst '' S) (Filter.image_mem_map hS)
      exact ⟨q, hqS, hwA⟩
    exact hp _ hpre (isClosed_preimage_of_isContinuous hfst hAclosed)
  · have hsnd : IsContinuous (prodLimit L₁ L₂) L₂ Prod.snd := fun _ _ hq ↦ hq.2
    have hpre : Prod.snd ⁻¹' B ∈ F.grill := fun S hS ↦ by
      obtain ⟨w, ⟨q, hqS, rfl⟩, hwB⟩ := hBF (Prod.snd '' S) (Filter.image_mem_map hS)
      exact ⟨q, hqS, hwB⟩
    exact hp _ hpre (isClosed_preimage_of_isContinuous hsnd hBclosed)

/-- **Remark 1** (Castro Herrejón & Mynard, Section 2): a nonempty product convergence space is
connected if and only if each factor is connected. -/
theorem isConnected_piLimit_iff {ι : Type*} {X : ι → Type*} [Nonempty (∀ i, X i)]
    {L : ∀ i : ι, Filter (X i) → Set (X i)} (hL : ∀ i, IsKentSpace (L i)) :
    IsConnected (piLimit L) ↔ ∀ i : ι, IsConnected (L i) := by
  classical
  constructor
  · intro hconn i U hU
    have hproj : IsContinuous (piLimit L) (L i) (fun y : ∀ j, X j ↦ y i) :=
      fun _ _ hy ↦ hy i
    rcases hconn _ (isClopen_preimage_of_isContinuous hproj hU) with hemp | huniv
    · left
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hyU
      let a := Classical.arbitrary (∀ j, X j)
      have hmem : Function.update a i y ∈ (fun z : ∀ j, X j ↦ z i) ⁻¹' U := by
        simpa using hyU
      rw [hemp] at hmem
      exact hmem
    · right
      refine Set.eq_univ_of_forall fun y ↦ ?_
      let a := Classical.arbitrary (∀ j, X j)
      have hmem : Function.update a i y ∈ (Set.univ : Set (∀ j, X j)) := trivial
      rw [← huniv] at hmem
      simpa using hmem
  · intro hconn U hU
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨a, haU⟩
    · exact Or.inl rfl
    · right
      refine Set.eq_univ_of_forall fun b ↦ ?_
      have hupd : ∀ (c : ∀ j, X j) (i : ι) (y : X i),
          c ∈ U → Function.update c i y ∈ U := by
        intro c i y hcU
        let s : X i → ∀ j, X j := Function.update c i
        have hs : IsContinuous (L i) (piLimit L) s := by
          intro G z hz j
          rw [Filter.map_map]
          by_cases hj : j = i
          · subst hj
            have hcomp : ((fun w : ∀ k, X k ↦ w j) ∘ s) = id := by
              ext w
              simp [s]
            rw [hcomp, Filter.map_id]
            simpa [s] using hz
          · have hcomp : ((fun w : ∀ k, X k ↦ w j) ∘ s) = fun _ ↦ c j := by
              ext w
              simp [s, hj]
            have hmap : Filter.map ((fun w : ∀ k, X k ↦ w j) ∘ s) G ≤ pure (c j) := by
              rw [hcomp]
              intro T hT
              simp only [Filter.mem_map, Filter.mem_pure] at hT ⊢
              exact Filter.Eventually.of_forall fun _ ↦ hT
            simpa [s, hj] using (hL j).1 hmap ((hL j).2 (c j))
        have hclopen : IsClopen (L i) (s ⁻¹' U) := isClopen_preimage_of_isContinuous hs hU
        rcases hconn i (s ⁻¹' U) hclopen with hemp | huniv
        · exfalso
          have hmem : c i ∈ s ⁻¹' U := by simpa [s] using hcU
          rw [hemp] at hmem
          exact hmem
        · have hmem : y ∈ (Set.univ : Set (X i)) := trivial
          rw [← huniv] at hmem
          exact hmem
      let patch : Finset ι → ∀ i, X i := fun J i ↦ if i ∈ J then b i else a i
      have hpatch : ∀ J : Finset ι, patch J ∈ U := by
        intro J
        induction J using Finset.induction with
        | empty => simpa [patch] using haU
        | @insert i J hi ih =>
          have heq : patch (insert i J) = Function.update (patch J) i (b i) := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [patch]
            · simp [patch, hj]
          rw [heq]
          exact hupd (patch J) i (b i) ih
      let F : Filter (∀ i, X i) := Filter.map patch Filter.atTop
      have hFne : F.NeBot := Filter.map_neBot
      have hUF : U ∈ F := Filter.mem_map.mpr (Filter.Eventually.of_forall hpatch)
      have hUgrill : U ∈ F.grill := by
        rw [Filter.mem_grill_iff_compl_notMem]
        intro hUc
        exact hFne.ne (Filter.empty_mem_iff_bot.mp (by
          simpa using Filter.inter_mem hUF hUc))
      have hbF : b ∈ piLimit L F := by
        intro i
        have hmap : Filter.map (fun y : ∀ j, X j ↦ y i) F ≤ pure (b i) := by
          intro T hT
          simp only [F, Filter.mem_map, Filter.mem_pure] at hT ⊢
          rw [Filter.mem_atTop_sets]
          refine ⟨{i}, fun J hJ ↦ ?_⟩
          have hiJ : i ∈ J := hJ (Finset.mem_singleton_self i)
          simpa [patch, hiJ] using hT
        exact (hL i).1 hmap ((hL i).2 (b i))
      exact hU.1 hUgrill hbF

/-- Binary version of **Remark 1**: a nonempty product of two convergence spaces is connected
if and only if both factors are connected. -/
theorem isConnected_prodLimit_iff {X Y : Type*} [Nonempty X] [Nonempty Y]
    {L₁ : Filter X → Set X} {L₂ : Filter Y → Set Y}
    (h₁ : IsKentSpace L₁) (h₂ : IsKentSpace L₂) :
    IsConnected (prodLimit L₁ L₂) ↔ IsConnected L₁ ∧ IsConnected L₂ := by
  constructor
  · intro hconn
    constructor
    · intro U hU
      have hfst : IsContinuous (prodLimit L₁ L₂) L₁ Prod.fst := fun _ _ hp ↦ hp.1
      rcases hconn _ (isClopen_preimage_of_isContinuous hfst hU) with hemp | huniv
      · left
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hxU
        let y := Classical.arbitrary Y
        have hmem : (x, y) ∈ Prod.fst ⁻¹' U := hxU
        rw [hemp] at hmem
        exact hmem
      · right
        refine Set.eq_univ_of_forall fun x ↦ ?_
        let y := Classical.arbitrary Y
        have hmem : (x, y) ∈ (Set.univ : Set (X × Y)) := trivial
        rw [← huniv] at hmem
        exact hmem
    · intro V hV
      have hsnd : IsContinuous (prodLimit L₁ L₂) L₂ Prod.snd := fun _ _ hp ↦ hp.2
      rcases hconn _ (isClopen_preimage_of_isContinuous hsnd hV) with hemp | huniv
      · left
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hyV
        let x := Classical.arbitrary X
        have hmem : (x, y) ∈ Prod.snd ⁻¹' V := hyV
        rw [hemp] at hmem
        exact hmem
      · right
        refine Set.eq_univ_of_forall fun y ↦ ?_
        let x := Classical.arbitrary X
        have hmem : (x, y) ∈ (Set.univ : Set (X × Y)) := trivial
        rw [← huniv] at hmem
        exact hmem
  · rintro ⟨hc₁, hc₂⟩ U hU
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨⟨a, b⟩, habU⟩
    · exact Or.inl rfl
    · right
      refine Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
      have hslice₁ : IsContinuous L₁ (prodLimit L₁ L₂) (fun z : X ↦ (z, b)) := by
        intro F z hz
        refine ⟨?_, ?_⟩
        · have hfst : (Prod.fst ∘ fun z : X ↦ (z, b)) = id := rfl
          rw [Filter.map_map, hfst, Filter.map_id]
          exact hz
        · rw [Filter.map_map]
          have hmap : Filter.map (Prod.snd ∘ fun z : X ↦ (z, b)) F ≤ pure b := by
            intro T hT
            simp only [Filter.mem_map, Filter.mem_pure] at hT ⊢
            exact Filter.Eventually.of_forall fun _ ↦ hT
          exact h₂.1 hmap (h₂.2 b)
      have hx_slice : x ∈ (fun z : X ↦ (z, b)) ⁻¹' U := by
        rcases hc₁ _ (isClopen_preimage_of_isContinuous hslice₁ hU) with hemp | huniv
        · exfalso
          have hmem : a ∈ (fun z : X ↦ (z, b)) ⁻¹' U := habU
          rw [hemp] at hmem
          exact hmem
        · rw [huniv]
          trivial
      have hslice₂ : IsContinuous L₂ (prodLimit L₁ L₂) (fun w : Y ↦ (x, w)) := by
        intro F w hw
        refine ⟨?_, ?_⟩
        · rw [Filter.map_map]
          have hmap : Filter.map (Prod.fst ∘ fun w : Y ↦ (x, w)) F ≤ pure x := by
            intro T hT
            simp only [Filter.mem_map, Filter.mem_pure] at hT ⊢
            exact Filter.Eventually.of_forall fun _ ↦ hT
          exact h₁.1 hmap (h₁.2 x)
        · have hsnd : (Prod.snd ∘ fun w : Y ↦ (x, w)) = id := rfl
          rw [Filter.map_map, hsnd, Filter.map_id]
          exact hw
      rcases hc₂ _ (isClopen_preimage_of_isContinuous hslice₂ hU) with hemp | huniv
      · exfalso
        have hmem : b ∈ (fun w : Y ↦ (x, w)) ⁻¹' U := hx_slice
        rw [hemp] at hmem
        exact hmem
      · have hmem : y ∈ (Set.univ : Set Y) := trivial
        rw [← huniv] at hmem
        exact hmem

/-- Subtype of `ℝ` omitting `{1 / (n + 1) | n : ℕ}`, used in `topologicalModification_prodLimit_ne`
to witness that `topologicalModification` does not commute with products. -/
abbrev NonLocallyCompactReal : Type :=
  {x : ℝ // ∀ n : ℕ, x ≠ 1 / ((n : ℝ) + 1)}

/-- Carrier `(ℕ × ℕ) ⊕ Unit` for the finite-column sequential fan convergence `seqFanLimit`. -/
abbrev SeqFanPt : Type := (ℕ × ℕ) ⊕ Unit

/-- Finite-column sequential fan convergence on `SeqFanPt`: filters converge to `Sum.inr ()` iff
they are finer than the supremum of finitely many column tails together with `pure (Sum.inr ())`. -/
def seqFanLimit (F : Filter SeqFanPt) : Set SeqFanPt :=
  {y : SeqFanPt |
    (∃ nk : ℕ × ℕ, y = Sum.inl nk ∧ F ≤ pure (Sum.inl nk)) ∨
    (y = Sum.inr () ∧ ∃ s : Finset ℕ,
      F ≤ (⨆ n ∈ s, Filter.map (fun k : ℕ ↦ Sum.inl (n, k)) Filter.atTop) ⊔
        pure (Sum.inr ()))}

/-- `seqFanLimit` is a Kent convergence space. -/
theorem isKentSpace_seqFanLimit : IsKentSpace seqFanLimit := by
  refine ⟨fun F G hFG y hy ↦ ?_, fun y ↦ ?_⟩
  · rcases hy with ⟨nk, rfl, hle⟩ | ⟨rfl, s, hle⟩
    · exact Or.inl ⟨nk, rfl, hFG.trans hle⟩
    · exact Or.inr ⟨rfl, s, hFG.trans hle⟩
  · cases y with
    | inl nk => exact Or.inl ⟨nk, rfl, le_rfl⟩
    | inr u => exact Or.inr ⟨rfl, ∅, le_sup_right⟩

private noncomputable def nonLocCompactSeqVal (n k : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2))

private lemma nonLocCompactSeqVal_mem (n k : ℕ) :
    ∀ m : ℕ, nonLocCompactSeqVal n k ≠ 1 / ((m : ℝ) + 1) := by
  intro m h
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
  have hlt1 : (1 : ℝ) / ((n : ℝ) + 1) < nonLocCompactSeqVal n k := by
    unfold nonLocCompactSeqVal
    have hpos : (0 : ℝ) < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2)) := by positivity
    linarith
  have hlt2 : nonLocCompactSeqVal n k < 1 / (n : ℝ) ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr rfl
    · left
      unfold nonLocCompactSeqVal
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiff : (1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1) =
          1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      have hsmall : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2)) <
          1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        have h1 : (n : ℝ) * ((n : ℝ) + 1) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
        have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
            ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
      linarith
  by_cases hm : m < n
  · rcases hlt2 with hlt2 | rfl
    · have hm1 : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hm
      have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hm1
      linarith
    · omega
  · have hmn : n ≤ m := Nat.le_of_not_lt hm
    have hm1 : ((n : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hn1 hm1
    linarith

private noncomputable def nonLocCompactSeq (n k : ℕ) : NonLocallyCompactReal :=
  ⟨nonLocCompactSeqVal n k, nonLocCompactSeqVal_mem n k⟩

/-- **Remark 1** (first sentence): `topologicalModification` does not commute with products in
general. On `NonLocallyCompactReal = {x : ℝ // ∀ n : ℕ, x ≠ 1 / (n + 1)}` with the subspace
Euclidean topology and `SeqFanPt = (ℕ × ℕ) ⊕ Unit` with the finite-column sequential fan
convergence `seqFanLimit`, `topologicalModification (prodLimit L₁ L₂) ≠
prodLimit (topologicalModification L₁) (topologicalModification L₂)`. -/
theorem topologicalModification_prodLimit_ne :
    let L₁ := topologicalLimit NonLocallyCompactReal
    let L₂ := seqFanLimit
    topologicalModification (prodLimit L₁ L₂) ≠
      prodLimit (topologicalModification L₁) (topologicalModification L₂) := by
  classical
  intro L₁ L₂ heq
  let C : Set (NonLocallyCompactReal × SeqFanPt) :=
    {p | ∃ n k : ℕ, p = (nonLocCompactSeq n k, Sum.inl (n, k))}
  let x₀ : NonLocallyCompactReal :=
    ⟨0, fun n h ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
  have hCclosed : FilterConvergence.IsClosed (prodLimit L₁ L₂) C := by
    intro F hCF ⟨x, y⟩ ⟨hxF, hyF⟩
    rcases hyF with ⟨nk, rfl, hle⟩ | ⟨rfl, s, hle⟩
    · let G : Filter (NonLocallyCompactReal × SeqFanPt) := F ⊓ 𝓟 C
      have hG_ne : G.NeBot := Filter.inf_principal_neBot_iff.mpr hCF
      have hG_fst_ne : (Filter.map Prod.fst G).NeBot := hG_ne.map Prod.fst
      have hle_pure : Filter.map Prod.fst G ≤ pure (nonLocCompactSeq nk.1 nk.2) := by
        intro S hS
        rw [Filter.mem_map]
        have h1 : Prod.snd ⁻¹' ({Sum.inl nk} : Set SeqFanPt) ∈ G :=
          Filter.mem_inf_of_left (hle (Filter.mem_pure.mpr rfl))
        have h2 : C ∈ G := Filter.mem_inf_of_right (Filter.mem_principal_self C)
        refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
        rintro ⟨z, w⟩ ⟨hw, n, k, hzw⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
        subst hw
        simp only [Prod.mk.injEq] at hzw
        rcases hzw with ⟨rfl, hw_eq⟩
        have hnk : (n, k) = nk := Sum.inl.inj hw_eq.symm
        have hn_eq : n = nk.1 := congrArg Prod.fst hnk
        have hk_eq : k = nk.2 := congrArg Prod.snd hnk
        rw [hn_eq, hk_eq]
        exact hS
      have hG_nhds : Filter.map Prod.fst G ≤ 𝓝 x :=
        isKentSpace_topologicalLimit.1 (Filter.map_mono inf_le_left) hxF
      have hnhds : x = nonLocCompactSeq nk.1 nk.2 := by
        by_contra hne
        have hne_val : x.1 ≠ nonLocCompactSeqVal nk.1 nk.2 := fun h ↦
          hne (Subtype.ext h)
        let ε : ℝ := |nonLocCompactSeqVal nk.1 nk.2 - x.1| / 2
        have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne_val.symm))
        have hball : Subtype.val ⁻¹' Metric.ball x.1 ε ∈ Filter.map Prod.fst G := by
          apply hG_nhds
          rw [nhds_subtype_eq_comap]
          exact Filter.preimage_mem_comap (Metric.ball_mem_nhds x.1 hε)
        have hsing : ({nonLocCompactSeq nk.1 nk.2} : Set NonLocallyCompactReal) ∈
            Filter.map Prod.fst G := hle_pure (Filter.mem_pure.mpr rfl)
        obtain ⟨z, hz_ball, hz_eq⟩ := hG_fst_ne.nonempty_of_mem (Filter.inter_mem hball hsing)
        simp only [Set.mem_singleton_iff] at hz_eq
        subst hz_eq
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hz_ball
        dsimp [nonLocCompactSeq] at hz_ball
        have h0 : 0 < |nonLocCompactSeqVal nk.1 nk.2 - x.1| :=
          abs_pos.mpr (sub_ne_zero.mpr hne_val.symm)
        dsimp [ε] at hz_ball
        linarith [h0]
      subst hnhds
      exact ⟨nk.1, nk.2, rfl⟩
    · exfalso
      have hdelta : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ 2 * δ = |x.1 - 1 / ((n : ℝ) + 1)| := by
        intro n
        have hne : x.1 - 1 / ((n : ℝ) + 1) ≠ 0 := sub_ne_zero.mpr (x.2 n)
        exact ⟨|x.1 - 1 / ((n : ℝ) + 1)| / 2, half_pos (abs_pos.mpr hne), by ring⟩
      choose δ hδ_pos hδ_eq using hdelta
      have hK : ∀ n : ℕ, ∃ K : ℕ,
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((K : ℝ) + 2)) < δ n := by
        intro n
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ n)
        refine ⟨K, ?_⟩
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        have hK2 : (K : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((K : ℝ) + 2) := by
          have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
          nlinarith
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((K : ℝ) + 2) := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < δ n * (K : ℝ) := by
          have := (div_lt_iff₀ (hδ_pos n)).mp hK
          linarith
        nlinarith [hδ_pos n]
      choose K hK_lt using hK
      let U : Set NonLocallyCompactReal :=
        ⋂ n ∈ s, Subtype.val ⁻¹' Metric.ball x.1 (δ n)
      have hU_mem : U ∈ 𝓝 x := by
        rw [nhds_subtype_eq_comap]
        exact (Filter.biInter_finset_mem s).mpr fun n _ ↦
          Filter.preimage_mem_comap (Metric.ball_mem_nhds x.1 (hδ_pos n))
      let V : Set SeqFanPt :=
        insert (Sum.inr ()) (⋃ n ∈ s, {w : SeqFanPt | ∃ k ≥ K n, w = Sum.inl (n, k)})
      have hV_mem : V ∈ Filter.map Prod.snd F := by
        apply hle
        rw [Filter.mem_sup]
        refine ⟨?_, ?_⟩
        · rw [Filter.mem_iSup]
          intro n
          rw [Filter.mem_iSup]
          intro hns
          rw [Filter.mem_map, Filter.mem_atTop_sets]
          refine ⟨K n, fun k hk ↦ Or.inr ?_⟩
          exact Set.mem_iUnion₂.mpr ⟨n, hns, k, hk, rfl⟩
        · exact Filter.mem_pure.mpr (Or.inl rfl)
      have hmemF : Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' V ∈ F :=
        Filter.inter_mem (hxF hU_mem) hV_mem
      obtain ⟨⟨z, w⟩, ⟨hzU, hwV⟩, n, k, hzw⟩ := hCF _ hmemF
      simp only [Prod.mk.injEq] at hzw
      rcases hzw with ⟨rfl, rfl⟩
      rcases hwV with h_eq | hwU
      · cases h_eq
      · obtain ⟨n', hn's, k', hk', heq_inl⟩ := Set.mem_iUnion₂.mp hwU
        simp only [Sum.inl.injEq, Prod.mk.injEq] at heq_inl
        rcases heq_inl with ⟨rfl, rfl⟩
        have hz_lt : |nonLocCompactSeqVal n k - x.1| < δ n := by
          have hball := Set.mem_iInter₂.mp hzU n hn's
          rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hball
        have hdiff_val :
            |nonLocCompactSeqVal n k - 1 / ((n : ℝ) + 1)| =
              1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2)) := by
          unfold nonLocCompactSeqVal
          rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        have hk_le : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2)) ≤
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((K n : ℝ) + 2)) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hkR : (K n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
          have hn12 : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
          nlinarith
        have hval_lt : |nonLocCompactSeqVal n k - 1 / ((n : ℝ) + 1)| < δ n := by
          rw [hdiff_val]
          exact lt_of_le_of_lt hk_le (hK_lt n)
        have htri : |x.1 - 1 / ((n : ℝ) + 1)| ≤
            |nonLocCompactSeqVal n k - x.1| +
              |nonLocCompactSeqVal n k - 1 / ((n : ℝ) + 1)| := by
          have : x.1 - 1 / ((n : ℝ) + 1) =
              -(nonLocCompactSeqVal n k - x.1) +
                (nonLocCompactSeqVal n k - 1 / ((n : ℝ) + 1)) := by ring
          rw [this]
          calc |-(nonLocCompactSeqVal n k - x.1) +
                (nonLocCompactSeqVal n k - 1 / ((n : ℝ) + 1))|
              ≤ |-(nonLocCompactSeqVal n k - x.1)| +
                |nonLocCompactSeqVal n k - 1 / ((n : ℝ) + 1)| := abs_add_le _ _
            _ = |nonLocCompactSeqVal n k - x.1| +
                |nonLocCompactSeqVal n k - 1 / ((n : ℝ) + 1)| := by rw [abs_neg]
        linarith [hδ_eq n]
  let WType := {W : Set SeqFanPt // FilterConvergence.IsOpen L₂ W ∧ Sum.inr () ∈ W}
  let N₂ : Filter SeqFanPt := ⨅ W : WType, 𝓟 W.1
  let F : Filter (NonLocallyCompactReal × SeqFanPt) := (𝓝 x₀ ×ˢ N₂) ⊓ 𝓟 C
  have hF_neBot : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    rw [Filter.mem_prod_iff] at hS
    obtain ⟨U, hU, V, hV, hUVS⟩ := hS
    have hU_ball : ∃ ε : ℝ, 0 < ε ∧
        ∀ z : NonLocallyCompactReal, |z.1| < ε → z ∈ U := by
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
      obtain ⟨U', hU', hU'sub⟩ := hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU'
      refine ⟨ε, hε, fun z hz ↦ hU'sub (hball ?_)⟩
      simpa [x₀, Real.dist_eq] using hz
    obtain ⟨ε, hε, hε_sub⟩ := hU_ball
    have hV_open : ∃ W : Set SeqFanPt, FilterConvergence.IsOpen L₂ W ∧ Sum.inr () ∈ W ∧ W ⊆ V := by
      have : Nonempty WType := ⟨⟨Set.univ, fun _ _ ↦ Filter.univ_mem, trivial⟩⟩
      have hdir : Directed (fun x₁ x₂ : Filter SeqFanPt ↦ x₁ ≥ x₂) (fun W : WType ↦ 𝓟 W.1) := by
        intro W₁ W₂
        refine ⟨⟨W₁.1 ∩ W₂.1, ?_, ⟨W₁.2.2, W₂.2.2⟩⟩,
          Filter.principal_mono.mpr Set.inter_subset_left,
          Filter.principal_mono.mpr Set.inter_subset_right⟩
        intro G ⟨w, hwG, hw1, hw2⟩
        exact Filter.inter_mem (W₁.2.1 ⟨w, hwG, hw1⟩) (W₂.2.1 ⟨w, hwG, hw2⟩)
      obtain ⟨I, hI⟩ := (Filter.mem_iInf_of_directed hdir V).mp hV
      exact ⟨I.1, I.2.1, I.2.2, Filter.mem_principal.mp hI⟩
    obtain ⟨W, hW_open, hW_inr, hWV⟩ := hV_open
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hW_col : W ∈ Filter.map (fun k : ℕ ↦ Sum.inl (n, k)) Filter.atTop := by
      refine hW_open ⟨Sum.inr (), ?_, hW_inr⟩
      refine Or.inr ⟨rfl, {n}, le_sup_of_le_left ?_⟩
      exact le_iSup₂ (f := fun m (_ : m ∈ ({n} : Finset ℕ)) ↦
        Filter.map (fun k : ℕ ↦ Sum.inl (m, k)) Filter.atTop) n (Finset.mem_singleton_self n)
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hW_col
    obtain ⟨k, hk⟩ := hW_col
    have hkW : Sum.inl (n, k) ∈ W := hk k le_rfl
    have hval_lt : |nonLocCompactSeqVal n k| < ε := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
      have hpos : 0 < nonLocCompactSeqVal n k := by unfold nonLocCompactSeqVal; positivity
      rw [abs_of_pos hpos]
      have hle : nonLocCompactSeqVal n k ≤ 2 / ((n : ℝ) + 1) := by
        unfold nonLocCompactSeqVal
        have hpart : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2)) ≤
            1 / ((n : ℝ) + 1) := by
          apply one_div_le_one_div_of_le hn1
          have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) :=
            le_mul_of_one_le_right hn1.le hn2
          have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
              ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((k : ℝ) + 2) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
          exact h1.trans h2
        linarith [show (1 : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) by ring]
      have hlt2 : 2 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hn1]
        have h1 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
        nlinarith
      exact lt_of_le_of_lt hle hlt2
    exact ⟨(nonLocCompactSeq n k, Sum.inl (n, k)),
      ⟨hUVS ⟨hε_sub _ hval_lt, hWV hkW⟩, ⟨n, k, rfl⟩⟩⟩
  have hmem_rhs :
      (x₀, Sum.inr ()) ∈ prodLimit (topologicalModification L₁) (topologicalModification L₂) F := by
    refine ⟨?_, ?_⟩
    · intro A hAF hAclosed
      have hfst_le : Filter.map Prod.fst F ≤ 𝓝 x₀ :=
        (Filter.map_mono inf_le_left).trans Filter.tendsto_fst
      exact hAclosed hAF hfst_le
    · intro B hBF hBclosed
      by_contra hnot
      have hsnd_le : Filter.map Prod.snd F ≤ N₂ :=
        (Filter.map_mono inf_le_left).trans Filter.tendsto_snd
      have hBc_open : FilterConvergence.IsOpen L₂ Bᶜ :=
        isOpen_iff_isClosed_compl.mpr (by simpa using hBclosed)
      have hBc_N₂ : Bᶜ ∈ N₂ :=
        (iInf_le (fun W : WType ↦ 𝓟 W.1) ⟨Bᶜ, hBc_open, hnot⟩) (Filter.mem_principal_self Bᶜ)
      have hBc_snd : Bᶜ ∈ Filter.map Prod.snd F := hsnd_le hBc_N₂
      exact (Filter.mem_grill_iff_compl_notMem.mp hBF) (by simpa using hBc_snd)
  rw [← heq] at hmem_rhs
  have hCgrill : C ∈ F.grill := by
    rw [Filter.mem_grill_iff_compl_notMem]
    intro hCc
    have hCmem : C ∈ F := Filter.mem_inf_of_right (Filter.mem_principal_self C)
    exact hF_neBot.ne (Filter.empty_mem_iff_bot.mp (by simpa using Filter.inter_mem hCmem hCc))
  obtain ⟨n, k, hnk⟩ := hmem_rhs C hCgrill hCclosed
  have h_eq := congrArg Prod.snd hnk
  cases h_eq

end ProductConnectedness

end

end Papers.arxiv_2506_10939
