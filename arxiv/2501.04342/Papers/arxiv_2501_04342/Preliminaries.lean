module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   common independent set", arXiv:2501.04342v3, https://arxiv.org/abs/2501.04342v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatroid.AugmentingPath
public import PaperLib.Combinatorics.InfiniteMatroid.Hindrance
public import PaperLib.SetTheory.Cardinal.ClubFilter
public import Mathlib.Combinatorics.Matroid.Rank.Cardinal
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Tactic.TautoSet

/-!
# Preliminaries for Hindrance from a Wasteful Common Independent Set

This module formalizes Sections 1, 2.1, 2.3, and 4.1 (countable case) of Attila Joó,
*Hindrance from a wasteful common independent set* (`arXiv:2501.04342v3`):

* **Set-theoretic preliminaries**: $\Delta$-systems (`IsDeltaSystem`), small-cardinality
  non-stationarity, Fodor's pressing-down lemma (`exists_isStationary_preimage_singleton_of_lt`),
  and its regressive-union corollary (`fodor_nonstationary_iUnion`).
* **Hindrances and minor monotonicity**: `(M, N)`-hindrances (`Matroid.IsHindrance`) and
  hindered pairs (`Matroid.IsHindered`) imported from
  `PaperLib.Combinatorics.InfiniteMatroid.Hindrance` (where Joó's wasteful hindrance
  conjecture is stated as `Matroid.WastefulHindranceConjecture`), together with minor
  preservation under deletion in `M` and contraction in `N`
  (`isHindrance_of_delete_contract`, `isHindered_of_delete_contract`) and equivalence with
  Joó's `M`-independence-free formulation (`isHindered_iff_exists_indep_not_spanning`).
* **Circuits, scrawls, and augmenting paths**: extraction of fundamental-circuit arcs from a
  circuit meeting a basis (`exists_mem_fundCircuit_of_isCircuit`), construction of a finitary
  matroid from a family satisfying strong circuit elimination (`ofStrongCircuitElimination`) so
  members become scrawls (`IsScrawl`), and the augmenting-path vs. bipartition/hindrance dichotomy
  (`aug_path_or_bipartition`) together with the countable rank reduction
  (`isHindered_of_cRank_le_aleph0`).

## Main declarations

* `Papers.arxiv_2501_04342.IsDeltaSystem`,
  `Papers.arxiv_2501_04342.exists_isStationary_preimage_singleton_of_lt`,
  `Papers.arxiv_2501_04342.fodor_nonstationary_iUnion`
* `Papers.arxiv_2501_04342.exists_mem_fundCircuit_of_isCircuit`,
  `Papers.arxiv_2501_04342.StrongCircuitElimination`,
  `Papers.arxiv_2501_04342.IsScrawl`,
  `Papers.arxiv_2501_04342.ofStrongCircuitElimination`
* `Papers.arxiv_2501_04342.isHindrance_of_delete_contract`,
  `Papers.arxiv_2501_04342.isHindered_of_delete_contract`,
  `Papers.arxiv_2501_04342.isHindered_iff_exists_indep_not_spanning`,
  `Papers.arxiv_2501_04342.aug_path_or_bipartition`,
  `Papers.arxiv_2501_04342.isHindered_of_cRank_le_aleph0`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 2.1 (`Set theory`): `IsDeltaSystem`; Lemma 2.2
    `exists_isStationary_preimage_singleton_of_lt`; Corollary 2.3
    `fodor_nonstationary_iUnion`.
  * Section 2.3 (`Matroids`): Claim 2.4
    `exists_mem_fundCircuit_of_isCircuit`; Lemma 2.5
    `StrongCircuitElimination`, `IsScrawl`, `ofStrongCircuitElimination`;
    `Matroid.IsHindrance`, `Matroid.IsHindered`, `isHindered_iff_exists_indep_not_spanning`;
    Observation 2.6 `isHindrance_of_delete_contract`,
    `isHindered_of_delete_contract`; Lemma 2.7
    `aug_path_or_bipartition`.
  * Section 4.1 (`Preprocessing`): `isHindered_of_cRank_le_aleph0`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Ordinal Order Set
open scoped Matroid

namespace Papers.arxiv_2501_04342

/-! ### 1. Set Theory: Delta-Systems, Regular Ordinals, and Fodor Corollary -/

section DeltaSystem

variable {α : Type*} {𝒟 : Set (Set α)} {K : Set α}

/-- A family `𝒟` of sets forms a *$\Delta$-system* with kernel `K` if `K` is contained in every
member of `𝒟` and the petals `{C \ K | C ∈ 𝒟}` are pairwise disjoint (equivalently, any two
distinct members of `𝒟` intersect in `K`). -/
def IsDeltaSystem (𝒟 : Set (Set α)) (K : Set α) : Prop :=
  (∀ C ∈ 𝒟, K ⊆ C) ∧ ∀ C₁ ∈ 𝒟, ∀ C₂ ∈ 𝒟, C₁ ≠ C₂ → C₁ ∩ C₂ = K

/-- Unfolding equation for `IsDeltaSystem`. -/
lemma isDeltaSystem_def (𝒟 : Set (Set α)) (K : Set α) :
    IsDeltaSystem 𝒟 K =
      ((∀ C ∈ 𝒟, K ⊆ C) ∧ ∀ C₁ ∈ 𝒟, ∀ C₂ ∈ 𝒟, C₁ ≠ C₂ → C₁ ∩ C₂ = K) := rfl

/-- Characterization of `IsDeltaSystem` via petal disjointness. -/
lemma isDeltaSystem_iff_pairwiseDisjoint :
    IsDeltaSystem 𝒟 K ↔
      (∀ C ∈ 𝒟, K ⊆ C) ∧ 𝒟.PairwiseDisjoint (· \ K) := by
  refine ⟨fun ⟨hsub, hinter⟩ ↦ ⟨hsub, fun C₁ h₁ C₂ h₂ hne ↦ ?_⟩,
    fun ⟨hsub, hdj⟩ ↦ ⟨hsub, fun C₁ h₁ C₂ h₂ hne ↦ ?_⟩⟩
  · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 ?_
    rw [← hinter C₁ h₁ C₂ h₂ hne]
    exact ⟨hx₁.1, hx₂.1⟩
  · refine Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (subset_inter (hsub C₁ h₁) (hsub C₂ h₂))
    by_contra hxK
    exact (hdj h₁ h₂ hne).le_bot ⟨⟨hx₁, hxK⟩, ⟨hx₂, hxK⟩⟩

/-- Every subset of a $\Delta$-system with kernel `K` is a $\Delta$-system with kernel `K`. -/
lemma IsDeltaSystem.mono {𝒟' : Set (Set α)} (h𝒟 : IsDeltaSystem 𝒟 K) (hsub : 𝒟' ⊆ 𝒟) :
    IsDeltaSystem 𝒟' K :=
  ⟨fun C hC ↦ h𝒟.1 C (hsub hC), fun C₁ h₁ C₂ h₂ hne ↦ h𝒟.2 C₁ (hsub h₁) C₂ (hsub h₂) hne⟩

/-- In a $\Delta$-system, any subset `A` of cardinality `< κ` meets fewer than `κ` petals
`C \ K`. -/
lemma card_petals_inter_lt_of_isDeltaSystem {κ : Cardinal}
    (h𝒟 : IsDeltaSystem 𝒟 K) {A : Set α} (hA : #A < κ) :
    #{C ∈ 𝒟 | ((C \ K) ∩ A).Nonempty} < κ := by
  classical
  have hd : ∀ C ∈ {C ∈ 𝒟 | ((C \ K) ∩ A).Nonempty}, ∃ x, x ∈ (C \ K) ∩ A := fun _ h ↦ h.2
  choose f hf using hd
  let g : {C ∈ 𝒟 | ((C \ K) ∩ A).Nonempty} → A := fun C ↦ ⟨f C.1 C.2, (hf C.1 C.2).2⟩
  have hinj : Function.Injective g := by
    rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ heq
    have hfx : f C₁ h₁ = f C₂ h₂ := congrArg Subtype.val heq
    by_contra hne
    have hne' : C₁ ≠ C₂ := fun h ↦ hne (Subtype.ext h)
    have h1 : f C₁ h₁ ∈ C₁ \ K := (hf C₁ h₁).1
    have h2 : f C₁ h₁ ∈ C₂ \ K := hfx ▸ (hf C₂ h₂).1
    exact ((isDeltaSystem_iff_pairwiseDisjoint.mp h𝒟).2 h₁.1 h₂.1 hne').le_bot ⟨h1, h2⟩
  exact (mk_le_of_injective hinj).trans_lt hA

end DeltaSystem

section FodorSetTheory

/-- Order-type conversion: for an uncountable regular cardinal `κ`, `κ.ord.ToType` is a
nonempty well-founded regular cardinal order with cofinality distinct from `ℵ₀`. -/
lemma isRegularCardinalOrder_ord_toType {κ : Cardinal} (hκ_reg : κ.IsRegular)
    (hκ_unc : ℵ₀ < κ) :
    Nonempty κ.ord.ToType ∧ IsRegularCardinalOrder κ.ord.ToType ∧ Order.cof κ.ord.ToType ≠ ℵ₀ := by
  have hne : Nonempty κ.ord.ToType := by
    rw [← mk_ne_zero_iff, mk_ord_toType]
    exact hκ_reg.ne_zero
  have hreg : IsRegularCardinalOrder κ.ord.ToType := by
    refine ⟨?_⟩
    rw [Ordinal.type_toType, ← Ordinal.cof_type κ.ord.ToType, Ordinal.type_toType, hκ_reg.cof_ord]
  have hcof : Order.cof κ.ord.ToType ≠ ℵ₀ := by
    rw [Order.cof_eq_cardinalMk, mk_ord_toType]
    exact hκ_unc.ne'
  exact ⟨hne, hreg, hcof⟩

/-- Any subset `S` of a linear order `α` with `#S < Order.cof α` is bounded above
(hence non-stationary). -/
lemma not_isStationary_of_card_lt {α : Type*} [LinearOrder α]
    {S : Set α} (hS : #S < Order.cof α) : ¬ IsStationary S := by
  have hncof : ¬ IsCofinal S := fun hc ↦ (Order.cof_le hc).not_gt hS
  rw [not_isCofinal_iff] at hncof
  obtain ⟨a, ha⟩ := hncof
  rw [not_isStationary_iff]
  refine ⟨Set.Ici a, ⟨DirSupClosed.Ici a, IsCofinal.Ici a⟩, disjoint_left.mpr fun x hxS hxa ↦ ?_⟩
  exact (ha x hxS).not_ge hxa

/-- Fodor's pressing-down lemma: on a regular cardinal order `α` of uncountable cofinality
`ℵ₀ < Order.cof α`, any function `f : α → α` that is regressive on `{x ∈ S | ∃ y, y < x}` is
constant on a stationary subset `S ∩ f ⁻¹' {a}` of `S`. -/
theorem exists_isStationary_preimage_singleton_of_lt {α : Type*} [LinearOrder α]
    [WellFoundedLT α] [IsRegularCardinalOrder α] (hα : ℵ₀ < Order.cof α)
    {S : Set α} (hS : IsStationary S) {f : α → α}
    (hf : ∀ x ∈ S, (∃ y, y < x) → f x < x) :
    ∃ a : α, IsStationary (S ∩ f ⁻¹' {a}) := by
  classical
  let S₀ : Set α := {x ∈ S | ¬ ∃ y, y < x}
  let S' : Set α := {x ∈ S | ∃ y, y < x}
  have hS₀_sub : S₀.Subsingleton := fun x hx y hy ↦
    le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨y, hlt⟩) (not_lt.mp fun hlt ↦ hy.2 ⟨x, hlt⟩)
  have hS₀_nonstat : ¬ IsStationary S₀ := by
    apply not_isStationary_of_card_lt
    have h1 : #S₀ ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hS₀_sub
    exact h1.trans_lt (lt_trans Cardinal.one_lt_aleph0 hα)
  have hS_union : S = S₀ ∪ S' := by
    ext x
    simp only [S₀, S', mem_union, mem_ofPred_eq]
    tauto
  have hS'_stat : IsStationary S' := by
    rw [hS_union, isStationary_union_iff hα.ne'] at hS
    exact hS.resolve_left hS₀_nonstat
  obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton hα.ne' hS'_stat
    (fun x hx ↦ hf x hx.1 hx.2)
  exact ⟨a, ha.mono fun x ⟨hxS', hfx⟩ ↦ ⟨hxS'.1, hfx⟩⟩

/-- On an uncountable regular cardinal order `α`, if each `O a ⊆ Set.Ioi a` is non-stationary,
then `⋃ a, O a` is non-stationary. -/
theorem fodor_nonstationary_iUnion {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {O : α → Set α}
    (hsub : ∀ a, O a ⊆ Set.Ioi a) (hnonstat : ∀ a, ¬ IsStationary (O a)) :
    ¬ IsStationary (⋃ a, O a) := by
  classical
  intro hstat
  let f : α → α := fun x ↦ if hx : x ∈ ⋃ a, O a then
    WellFounded.min wellFounded_lt {a | x ∈ O a} (by
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx; exact ⟨a, ha⟩)
    else x
  have hf_lt : ∀ x ∈ ⋃ a, O a, f x < x := fun x hx ↦ by
    have hne : {a | x ∈ O a}.Nonempty := by
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx; exact ⟨a, ha⟩
    have hmem : WellFounded.min wellFounded_lt {a | x ∈ O a} hne ∈ {a | x ∈ O a} :=
      WellFounded.min_mem wellFounded_lt {a | x ∈ O a} hne
    simpa only [f, hx, ↓reduceDIte] using mem_Ioi.mp (hsub _ hmem)
  obtain ⟨a, ha_stat⟩ := exists_isStationary_preimage_singleton hα hstat hf_lt
  apply hnonstat a
  refine ha_stat.mono fun x ⟨hxU, hfx⟩ ↦ ?_
  have hne : {b | x ∈ O b}.Nonempty := by
    obtain ⟨b, hb⟩ := mem_iUnion.mp hxU; exact ⟨b, hb⟩
  have hmem : WellFounded.min wellFounded_lt {b | x ∈ O b} hne ∈ {b | x ∈ O b} :=
    WellFounded.min_mem wellFounded_lt {b | x ∈ O b} hne
  have hfx' : WellFounded.min wellFounded_lt {b | x ∈ O b} hne = a := by
    simpa only [f, hxU, ↓reduceDIte, mem_preimage, mem_singleton_iff] using hfx
  exact hfx' ▸ hmem

end FodorSetTheory

/-! ### 2. Circuit Arc Extraction, Scrawls, and Augmenting Paths -/

section CircuitsAndScrawls

variable {α : Type*} {M N : Matroid α} {C B I : Set α} {f : α}

/-- If `C` is a circuit and `B` is a base of `M`, then for every `f ∈ C ∩ B` there exists
`e ∈ C \ B` such that `f ∈ M.fundCircuit e B`. -/
theorem exists_mem_fundCircuit_of_isCircuit (hC : M.IsCircuit C) (hB : M.IsBase B)
    (hfC : f ∈ C) (hfB : f ∈ B) : ∃ e ∈ C \ B, f ∈ M.fundCircuit e B := by
  by_contra! hno
  have hsp : C \ {f} ⊆ M.closure (B \ {f}) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact M.mem_closure_of_mem' ⟨hxB, hx.2⟩ (hB.subset_ground hxB)
    · have hxC : x ∈ C \ B := ⟨hx.1, hxB⟩
      have hcirc := hB.fundCircuit_isCircuit (hC.subset_ground hx.1) hxB
      have hfx := hcirc.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x B)
      refine M.closure_subset_closure ?_ hfx
      intro y hy
      have hyB : y ∈ B := (M.fundCircuit_subset_insert x B hy.1).resolve_left hy.2
      exact ⟨hyB, fun hyf ↦ hno x hxC (hyf ▸ hy.1)⟩
  have hfcl : f ∈ M.closure (B \ {f}) :=
    M.closure_subset_closure_of_subset_closure hsp (hC.mem_closure_sdiff_singleton_of_mem hfC)
  exact hB.indep.notMem_closure_sdiff_of_mem hfB hfcl

/-- A collection `ℱ` of sets satisfies the *strong circuit elimination axiom* if for every
`C₀, C₁ ∈ ℱ`, `e ∈ C₀ ∩ C₁`, and `f ∈ symmDiff C₀ C₁`, there exists `C ∈ ℱ` with
`f ∈ C ⊆ (C₀ ∪ C₁) \ {e}`. -/
def StrongCircuitElimination (ℱ : Set (Set α)) : Prop :=
  ∀ C₀ ∈ ℱ, ∀ C₁ ∈ ℱ, ∀ e ∈ C₀ ∩ C₁, ∀ f ∈ symmDiff C₀ C₁,
    ∃ C ∈ ℱ, f ∈ C ∧ C ⊆ (C₀ ∪ C₁) \ {e}

/-- Unfolding equation for `StrongCircuitElimination`. -/
lemma strongCircuitElimination_def (ℱ : Set (Set α)) :
    StrongCircuitElimination ℱ =
      (∀ C₀ ∈ ℱ, ∀ C₁ ∈ ℱ, ∀ e ∈ C₀ ∩ C₁, ∀ f ∈ symmDiff C₀ C₁,
        ∃ C ∈ ℱ, f ∈ C ∧ C ⊆ (C₀ ∪ C₁) \ {e}) := rfl

/-- A set `S` is a *scrawl* of `M` if it is a union of `M`-circuits (equivalently, every
element of `S` belongs to an `M`-circuit contained in `S`). -/
def IsScrawl (M : Matroid α) (S : Set α) : Prop :=
  ∀ e ∈ S, ∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ S

/-- Unfolding equation for `IsScrawl`. -/
lemma isScrawl_def (M : Matroid α) (S : Set α) :
    IsScrawl M S = (∀ e ∈ S, ∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ S) := rfl

/-- `IsScrawl M S` holds if and only if `S` is the union of some set of `M`-circuits. -/
lemma isScrawl_iff_exists_sUnion {S : Set α} :
    IsScrawl M S ↔ ∃ 𝒞 : Set (Set α), (∀ C ∈ 𝒞, M.IsCircuit C) ∧ S = ⋃₀ 𝒞 := by
  refine ⟨fun h ↦ ⟨{C | M.IsCircuit C ∧ C ⊆ S}, fun _ hC ↦ hC.1, ?_⟩,
    fun ⟨𝒞, h𝒞, hS⟩ e he ↦ ?_⟩
  · ext e
    refine ⟨fun he ↦ ?_, fun ⟨C, hC, heC⟩ ↦ hC.2 heC⟩
    obtain ⟨C, hC, heC, hCS⟩ := h e he
    exact ⟨C, ⟨hC, hCS⟩, heC⟩
  · subst hS
    obtain ⟨C, hC, heC⟩ := mem_sUnion.mp he
    exact ⟨C, h𝒞 C hC, heC, subset_sUnion_of_mem hC⟩

private lemma exists_elim_subset_insert {α : Type*} {ℱ : Set (Set α)}
    (hfin : ∀ F ∈ ℱ, F.Finite) (hstrong : StrongCircuitElimination ℱ) {I B : Set α} {e : α}
    (hB : ∀ x ∈ B \ I, ∃ F ∈ ℱ, x ∈ F ∧ F ⊆ insert x I) (heI : e ∉ I) (heB : e ∉ B)
    (F₀ : Set α) (hF₀ : F₀ ∈ ℱ) (heF₀ : e ∈ F₀) (hF₀sub : F₀ ⊆ insert e B) :
    ∃ F ∈ ℱ, e ∈ F ∧ F ⊆ insert e I := by
  have hmain : ∀ n : ℕ, ∀ F ∈ ℱ, e ∈ F → F \ insert e I ⊆ B \ I →
      (F \ insert e I).ncard ≤ n → ∃ F' ∈ ℱ, e ∈ F' ∧ F' ⊆ insert e I := by
    intro n
    induction n with
    | zero =>
      intro F hF heF _ hnc
      have hdiff_empty : F \ insert e I = ∅ := by
        rw [← ncard_eq_zero ((hfin F hF).sdiff)]
        omega
      exact ⟨F, hF, heF, sdiff_eq_empty.mp hdiff_empty⟩
    | succ n ih =>
      intro F hF heF hFsub hnc
      by_cases hsub : F ⊆ insert e I
      · exact ⟨F, hF, heF, hsub⟩
      obtain ⟨x, hxF, hxn⟩ := not_subset.mp hsub
      have hx_sdiff : x ∈ F \ insert e I := ⟨hxF, hxn⟩
      obtain ⟨hxB, hxI⟩ := hFsub hx_sdiff
      obtain ⟨Fₓ, hFₓ, hxFₓ, hFₓsub⟩ := hB x ⟨hxB, hxI⟩
      have he_not_Fₓ : e ∉ Fₓ := fun he' ↦ by
        rcases hFₓsub he' with rfl | h
        · exact heB hxB
        · exact heI h
      obtain ⟨F₁, hF₁, heF₁, hF₁sub⟩ :=
        hstrong F hF Fₓ hFₓ x ⟨hxF, hxFₓ⟩ e (Or.inl ⟨heF, he_not_Fₓ⟩)
      have hF₁diff : F₁ \ insert e I ⊆ (F \ insert e I) \ {x} := by
        rintro z ⟨hzF₁, hzn⟩
        have hz := hF₁sub hzF₁
        rcases hz.1 with hzF | hzFₓ
        · exact ⟨⟨hzF, hzn⟩, hz.2⟩
        · rcases hFₓsub hzFₓ with rfl | hzI
          · exact False.elim (hz.2 rfl)
          · exact False.elim (hzn (mem_insert_of_mem e hzI))
      have hnc₁ : (F₁ \ insert e I).ncard ≤ n := by
        have hlt : (F₁ \ insert e I).ncard < (F \ insert e I).ncard := by
          have hle := ncard_le_ncard hF₁diff ((hfin F hF).sdiff.sdiff)
          rw [ncard_sdiff_singleton_of_mem hx_sdiff] at hle
          have hpos : 0 < (F \ insert e I).ncard :=
            (ncard_pos ((hfin F hF).sdiff)).mpr ⟨x, hx_sdiff⟩
          omega
        omega
      exact ih F₁ hF₁ heF₁ ((hF₁diff.trans sdiff_subset).trans hFsub) hnc₁
  have hdiff₀ : F₀ \ insert e I ⊆ B \ I := by
    rintro x ⟨hxF₀, hxn⟩
    have hxe : x ≠ e := fun h ↦ hxn (h ▸ mem_insert e I)
    exact ⟨(hF₀sub hxF₀).resolve_left hxe, fun hxI ↦ hxn (mem_insert_of_mem e hxI)⟩
  exact hmain (F₀ \ insert e I).ncard F₀ hF₀ heF₀ hdiff₀ le_rfl

/-- Given a ground set `E : Set α` and a family `ℱ` of finite nonempty sets satisfying the strong
circuit elimination axiom, construct the finitary matroid on `E` whose independent sets are the
subsets of `E` containing no member of `ℱ`. -/
noncomputable def ofStrongCircuitElimination (E : Set α) (ℱ : Set (Set α))
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hfin : ∀ F ∈ ℱ, F.Finite)
    (hstrong : StrongCircuitElimination ℱ) : Matroid α :=
  (IndepMatroid.ofFinitary E (fun I ↦ I ⊆ E ∧ ∀ F ∈ ℱ, ¬ F ⊆ I)
    ⟨empty_subset E, fun F hF hFE ↦ (hne F hF).ne_empty (subset_empty_iff.mp hFE)⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, fun F hF hFI ↦ hJ.2 F hF (hFI.trans hIJ)⟩)
    (by
      intro I B ⟨hIE, hI⟩ hImax hBmax
      obtain ⟨hBE, hB⟩ := hBmax.1
      rw [Maximal] at hImax
      push Not at hImax
      obtain ⟨J, ⟨hJE, hJ⟩, hIJ, hJI⟩ := hImax ⟨hIE, hI⟩
      obtain ⟨e, heJ, heI⟩ := not_subset.mp hJI
      have heE : e ∈ E := hJE heJ
      have heInd : ∀ F ∈ ℱ, ¬ F ⊆ insert e I :=
        fun F hF hFsub ↦ hJ F hF (hFsub.trans (insert_subset heJ hIJ))
      by_contra! hno
      have hBx : ∀ x ∈ B \ I, ∃ F ∈ ℱ, x ∈ F ∧ F ⊆ insert x I := by
        intro x ⟨hxB, hxI⟩
        obtain ⟨F, hF, hFsub⟩ := hno x ⟨hxB, hxI⟩ (insert_subset (hBE hxB) hIE)
        have hxF : x ∈ F := by_contra fun hx' ↦ hI F hF (by rwa [← subset_insert_iff_of_notMem hx'])
        exact ⟨F, hF, hxF, hFsub⟩
      have heB : e ∉ B := fun heB' ↦ by
        obtain ⟨F, hF, hFsub⟩ := hno e ⟨heB', heI⟩ (insert_subset heE hIE)
        exact heInd F hF hFsub
      have hnot_insB : ¬ (insert e B ⊆ E ∧ ∀ F ∈ ℱ, ¬ F ⊆ insert e B) := fun hins ↦
        heB (hBmax.2 hins (subset_insert e B) (mem_insert e B))
      push Not at hnot_insB
      obtain ⟨F₀, hF₀, hF₀sub⟩ := hnot_insB (insert_subset heE hBE)
      have heF₀ : e ∈ F₀ := by_contra fun he' ↦
        hB F₀ hF₀ (by rwa [← subset_insert_iff_of_notMem he'])
      obtain ⟨F, hF, -, hFsub⟩ :=
        exists_elim_subset_insert hfin hstrong hBx heI heB F₀ hF₀ heF₀ hF₀sub
      exact heInd F hF hFsub)
    (fun I hIfin ↦
      ⟨fun x hxI ↦ (hIfin {x} (singleton_subset_iff.mpr hxI) (finite_singleton x)).1
        (mem_singleton x),
      fun F hF hFI ↦ (hIfin F hFI (hfin F hF)).2 F hF Subset.rfl⟩)
    (fun _ hI ↦ hI.1)).matroid

@[simp] lemma ofStrongCircuitElimination_ground {E : Set α} {ℱ : Set (Set α)}
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hfin : ∀ F ∈ ℱ, F.Finite)
    (hstrong : StrongCircuitElimination ℱ) :
    (ofStrongCircuitElimination E ℱ hne hfin hstrong).E = E := rfl

lemma ofStrongCircuitElimination_indep_iff {E : Set α} {ℱ : Set (Set α)}
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hfin : ∀ F ∈ ℱ, F.Finite)
    (hstrong : StrongCircuitElimination ℱ) {I : Set α} :
    (ofStrongCircuitElimination E ℱ hne hfin hstrong).Indep I ↔
      I ⊆ E ∧ ∀ F ∈ ℱ, ¬ F ⊆ I := Iff.rfl

/-- Every matroid constructed via `ofStrongCircuitElimination` is finitary. -/
instance instFinitaryOfStrongCircuitElimination {E : Set α} {ℱ : Set (Set α)}
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hfin : ∀ F ∈ ℱ, F.Finite)
    (hstrong : StrongCircuitElimination ℱ) :
    (ofStrongCircuitElimination E ℱ hne hfin hstrong).Finitary := by
  unfold ofStrongCircuitElimination
  infer_instance

/-- The circuits of `ofStrongCircuitElimination` are precisely the `⊆`-minimal members of `ℱ`. -/
theorem ofStrongCircuitElimination_isCircuit_iff {E : Set α} {ℱ : Set (Set α)}
    (hsub : ∀ F ∈ ℱ, F ⊆ E) (hne : ∀ F ∈ ℱ, F.Nonempty) (hfin : ∀ F ∈ ℱ, F.Finite)
    (hstrong : StrongCircuitElimination ℱ) {C : Set α} :
    (ofStrongCircuitElimination E ℱ hne hfin hstrong).IsCircuit C ↔
      Minimal (· ∈ ℱ) C := by
  let M := ofStrongCircuitElimination E ℱ hne hfin hstrong
  refine ⟨fun hC ↦ ⟨?_, fun D hD hDC ↦ ?_⟩, fun hmin ↦ ?_⟩
  · have hdep := hC.dep
    rw [Matroid.dep_iff, ofStrongCircuitElimination_indep_iff,
      ofStrongCircuitElimination_ground] at hdep
    have hnot : ¬ ∀ F ∈ ℱ, ¬ F ⊆ C := fun h ↦ hdep.1 ⟨hdep.2, h⟩
    push Not at hnot
    obtain ⟨F, hF, hFC⟩ := hnot
    have hpow : {G ∈ ℱ | G ⊆ F}.Finite := (hfin F hF).finite_subsets.subset fun _ h ↦ h.2
    obtain ⟨F', ⟨hF', hF'F⟩, hminF'⟩ := hpow.exists_minimal ⟨F, hF, Subset.rfl⟩
    have hF'dep : M.Dep F' := by
      rw [Matroid.dep_iff, ofStrongCircuitElimination_indep_iff, ofStrongCircuitElimination_ground]
      exact ⟨fun h ↦ h.2 F' hF' Subset.rfl, hsub F' hF'⟩
    have hEq : C = F' := (hC.eq_of_dep_subset hF'dep (hF'F.trans hFC)).symm
    rw [hEq]
    exact hF'
  · have hDdep : M.Dep D := by
      rw [Matroid.dep_iff, ofStrongCircuitElimination_indep_iff, ofStrongCircuitElimination_ground]
      exact ⟨fun h ↦ h.2 D hD Subset.rfl, hsub D hD⟩
    exact (hC.eq_of_dep_subset hDdep hDC).symm.subset
  · rw [Matroid.isCircuit_iff, Matroid.dep_iff, ofStrongCircuitElimination_indep_iff,
      ofStrongCircuitElimination_ground]
    refine ⟨⟨fun h ↦ h.2 C hmin.1 Subset.rfl, hsub C hmin.1⟩, fun D hD hDC ↦ ?_⟩
    rw [Matroid.dep_iff, ofStrongCircuitElimination_indep_iff, ofStrongCircuitElimination_ground]
      at hD
    have hnot : ¬ ∀ F ∈ ℱ, ¬ F ⊆ D := fun h ↦ hD.1 ⟨hD.2, h⟩
    push Not at hnot
    obtain ⟨F, hF, hFD⟩ := hnot
    exact hDC.antisymm ((hmin.2 hF (hFD.trans hDC)).trans hFD)

/-- Every member of `ℱ` is a scrawl of `ofStrongCircuitElimination E ℱ ...`. -/
theorem ofStrongCircuitElimination_isScrawl {E : Set α} {ℱ : Set (Set α)}
    (hsub : ∀ F ∈ ℱ, F ⊆ E) (hne : ∀ F ∈ ℱ, F.Nonempty) (hfin : ∀ F ∈ ℱ, F.Finite)
    (hstrong : StrongCircuitElimination ℱ) {F : Set α} (hF : F ∈ ℱ) :
    IsScrawl (ofStrongCircuitElimination E ℱ hne hfin hstrong) F := by
  intro f hfF
  let 𝒮 : Set (Set α) := {C ∈ ℱ | f ∈ C ∧ C ⊆ F}
  have hpow : 𝒮.Finite := (hfin F hF).finite_subsets.subset fun _ h ↦ h.2.2
  obtain ⟨C, ⟨hCℱ, hfC, hCF⟩, hmin⟩ := hpow.exists_minimal ⟨F, hF, hfF, Subset.rfl⟩
  refine ⟨C, (ofStrongCircuitElimination_isCircuit_iff hsub hne hfin hstrong).mpr ⟨hCℱ, ?_⟩,
    hfC, hCF⟩
  intro G hG hGC
  by_cases hfG : f ∈ G
  · exact hmin ⟨hG, hfG, hGC.trans hCF⟩ hGC
  · obtain ⟨e, heG⟩ := hne G hG
    obtain ⟨H, hH, hfH, hHsub⟩ :=
      hstrong C hCℱ G hG e ⟨hGC heG, heG⟩ f (Or.inl ⟨hfC, hfG⟩)
    have hHC : H ⊆ C := fun z hz ↦ by
      have hz' := hHsub hz
      exact (hz'.1.elim id fun hzG ↦ hGC hzG)
    have heH : e ∉ H := fun he ↦ (hHsub he).2 rfl
    exact False.elim (heH (hmin ⟨hH, hfH, hHC.trans hCF⟩ hHC (hGC heG)))

end CircuitsAndScrawls

section AugmentingPathsAndCountable

variable {α : Type*} {M N : Matroid α} {I : Set α}

private lemma cardinal_add_cancel_left_of_lt_aleph0 {a x y : Cardinal} (ha : a < ℵ₀)
    (h : a + x = a + y) : x = y := by
  by_cases hx : x < ℵ₀
  · by_cases hy : y < ℵ₀
    · obtain ⟨na, rfl⟩ := lt_aleph0.mp ha
      obtain ⟨nx, rfl⟩ := lt_aleph0.mp hx
      obtain ⟨ny, rfl⟩ := lt_aleph0.mp hy
      norm_cast at h ⊢
      omega
    · rw [not_lt] at hy
      have h1 : a + y = y := by
        rw [add_comm, add_eq_max hy, max_eq_left (ha.le.trans hy)]
      have h2 : a + x < ℵ₀ := add_lt_aleph0 ha hx
      exact False.elim (hy.not_gt (h1 ▸ h ▸ h2))
  · rw [not_lt] at hx
    have h1 : a + x = x := by
      rw [add_comm, add_eq_max hx, max_eq_left (ha.le.trans hx)]
    by_cases hy : y < ℵ₀
    · exact False.elim (hx.not_gt (h1 ▸ h.symm ▸ add_lt_aleph0 ha hy))
    · rw [not_lt] at hy
      have h2 : a + y = y := by
        rw [add_comm, add_eq_max hy, max_eq_left (ha.le.trans hy)]
      rw [← h1, h, h2]

private lemma cRank_contract_add_ncard_eq_cRank [M.Finitary] {I₀ K : Set α}
    (hI : M.Indep (I₀ ∪ K)) (hdj : Disjoint I₀ K) (hKfin : K.Finite) :
    (M ／ (I₀ ∪ K)).cRank + K.ncard = (M ／ I₀).cRank := by
  have hI₀ : M.Indep I₀ := hI.subset subset_union_left
  have hKM : (M ／ I₀).Indep K := hI₀.contract_indep_iff.mpr ⟨hdj.symm, by rwa [union_comm]⟩
  obtain ⟨B, hB⟩ := (M ／ (I₀ ∪ K)).exists_isBase
  have hBK := hB
  rw [← Matroid.contract_contract, hKM.contract_isBase_iff] at hBK
  obtain ⟨hB', hBKdj⟩ := hBK
  rw [← hB.cardinalMk_eq_cRank, ← hB'.cardinalMk_eq_cRank, mk_union_of_disjoint hBKdj,
    Set.cast_ncard hKfin]

private lemma isBasis_singleton_aug_end {P : Set α} (hE : M.E = N.E) (hIM : M.Indep I)
    (hP : M.IsAugmentingPath N I P) :
    (M ／ I).IsBasis {M.augmentingPathEnd hP} (symmDiff I P \ I) := by
  let w := M.augmentingPathEnd hP
  have hw_mem := Matroid.augmentingPathEnd_mem hP
  have hwI : w ∉ I := fun hw ↦ hw_mem.2.2 (M.mem_closure_of_mem' hw hw_mem.2.1)
  have hws : w ∈ symmDiff I P \ I := ⟨Or.inr ⟨hw_mem.1, hwI⟩, hwI⟩
  have hwind : (M ／ I).Indep {w} := by
    rw [hIM.contract_indep_iff, singleton_union, hIM.insert_indep_iff_of_notMem hwI]
    exact ⟨disjoint_singleton_left.mpr hwI, ⟨hw_mem.2.1, hw_mem.2.2⟩⟩
  refine hwind.isBasis_of_subset_of_subset_closure (singleton_subset_iff.mpr hws) ?_
  intro x hx
  have hxP : x ∈ symmDiff I P := hx.1
  have hcl := hP.closure_symmDiff_insert_end hE hIM
  have hxcl : x ∈ M.closure (insert w I) := hcl ▸ M.mem_closure_of_mem' hxP
    ((hP.indep_symmDiff_left hE hIM).subset_ground hxP)
  rw [Matroid.contract_closure_eq, singleton_union]
  exact ⟨hxcl, hx.2⟩

private lemma cRk_contract_aug_eq_one {P : Set α} (hE : M.E = N.E) (hIM : M.Indep I)
    (hP : M.IsAugmentingPath N I P) :
    (M ／ I).cRk (symmDiff I P \ I) = 1 := by
  have hb := isBasis_singleton_aug_end hE hIM hP
  refine (Matroid.cRk_le_iff.mpr fun B hB ↦ ?_).antisymm (by simpa using hb.cardinalMk_le_cRk)
  have henc : B.encard = 1 := (hB.encard_eq_encard hb.isBasis').trans (encard_singleton _)
  obtain ⟨y, hy⟩ := encard_eq_one.mp henc
  rw [hy, mk_singleton]

/-- Minor monotonicity of hindrances (Observation 2.6): if `M.E = N.E`, every
`(M ＼ A, N ／ A)`-hindrance is also an `(M, N)`-hindrance. -/
theorem isHindrance_of_delete_contract (hE : M.E = N.E) {A H : Set α}
    (h : (M ＼ A).IsHindrance (N ／ A) H) : M.IsHindrance N H := by
  have hHM : H ⊆ M.E \ A := by
    have hsub := h.isWaveSet.subset_ground_left
    rwa [Matroid.delete_ground] at hsub
  have hcl_sub : (M ＼ A).closure H ⊆ M.E \ A := (M ＼ A).closure_subset_ground H
  have hcl_sub' : (M ＼ A).closure H ⊆ N.E \ A := hE ▸ hcl_sub
  have hcon_eq : (N ／ A).contractTo ((M ＼ A).closure H) = N.contractTo ((M ＼ A).closure H) :=
    Matroid.contract_contractTo_of_subset hcl_sub'
  have hcl_le : (M ＼ A).closure H ⊆ M.closure H := by
    rw [Matroid.delete_eq_restrict, M.restrict_closure_eq hHM sdiff_subset]
    exact inter_subset_left
  have hH_sub : H ⊆ (M ＼ A).closure H :=
    (M ＼ A).subset_closure H (by rwa [Matroid.delete_ground])
  have hcon_eq2 : N.contractTo ((M ＼ A).closure H) =
      (N.contractTo (M.closure H)) ／ (M.closure H \ (M ＼ A).closure H) :=
    (Matroid.contractTo_contract_sdiff hcl_le).symm
  have hNind : (N.contractTo (M.closure H)).Indep H := by
    have hi := h.indep_contractTo_closure
    rw [hcon_eq, hcon_eq2] at hi
    exact hi.of_contract
  rw [Matroid.isHindrance_iff, Matroid.isWaveSet_iff]
  refine ⟨⟨h.indep_left.of_delete, hNind⟩, fun hsp ↦ ?_⟩
  have hsp' := hsp.contract (M.closure H \ (M ＼ A).closure H)
  rw [sdiff_eq_left.mpr (disjoint_sdiff_right.mono_left hH_sub)] at hsp'
  rw [← hcon_eq2, ← hcon_eq] at hsp'
  exact h.not_spanning hsp'

/-- Minor monotonicity of `Matroid.IsHindered` (Observation 2.6): if `(M ＼ A, N ／ A)` is
hindered and `M.E = N.E`, then `(M, N)` is hindered. -/
theorem isHindered_of_delete_contract (hE : M.E = N.E) {A : Set α}
    (h : (M ＼ A).IsHindered (N ／ A)) : M.IsHindered N :=
  let ⟨_, hH⟩ := Matroid.isHindered_iff.mp h
  (isHindrance_of_delete_contract hE hH).isHindered

/-- Joó's hindrance formulation (without requiring `M.Indep H` explicitly) defines the exact
same hindered pairs `Matroid.IsHindered M N` as `Matroid.IsHindrance`: any `H` that is independent
and non-spanning in `N.contractTo (M.closure H)` can be shrunk to an `M`-basis `H' ⊆ H` of `H`,
preserving `M`-closure, independence, and non-spanning in `N.contractTo (M.closure H')`. -/
theorem isHindered_iff_exists_indep_not_spanning :
    Matroid.IsHindered M N ↔
      ∃ H : Set α, (N.contractTo (M.closure H)).Indep H ∧
        ¬ (N.contractTo (M.closure H)).Spanning H := by
  rw [Matroid.isHindered_iff]
  refine ⟨fun ⟨H, hH⟩ ↦ ⟨H, hH.indep_contractTo_closure, hH.not_spanning⟩, fun ⟨H, hi, hns⟩ ↦ ?_⟩
  have hHM : H ⊆ M.E := by
    have hsub := hi.subset_ground
    rw [Matroid.contractTo_ground] at hsub
    exact hsub.trans (inter_subset_right.trans (M.closure_subset_ground H))
  obtain ⟨H', hH'⟩ := M.exists_isBasis H hHM
  refine ⟨H', Matroid.isHindrance_iff.mpr ⟨Matroid.isWaveSet_iff.mpr ⟨hH'.indep, ?_⟩,
    fun hsp ↦ hns ?_⟩⟩
  · rw [hH'.closure_eq_closure]
    exact hi.subset hH'.subset
  · rw [hH'.closure_eq_closure] at hsp
    exact hsp.superset hH'.subset hi.subset_ground

private lemma isHindrance_of_bipartition (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hnotN : ¬ N.Spanning I) {E_M : Set α} (hEM : E_M ⊆ M.E)
    (hbM : M.IsBasis (I ∩ E_M) E_M) (hbN : N.IsBasis (I \ E_M) (M.E \ E_M)) :
    Matroid.IsHindrance M N (I ∩ E_M) := by
  let H := I ∩ E_M
  have hIE : I ⊆ M.E := hIM.subset_ground
  have hW : E_M ⊆ M.closure H := hbM.subset_closure
  have hNcon : (N.contractTo E_M).Indep H := by
    have h1 : N.E \ E_M = M.E \ E_M := hE ▸ rfl
    rw [Matroid.contractTo_def, h1, hbN.contract_indep_iff]
    refine ⟨?_, disjoint_sdiff_left.mono_right inter_subset_right⟩
    have hU : H ∪ (I \ E_M) = I := by
      dsimp only [H]
      tauto_set
    rwa [hU]
  have hNcon_cl : (N.contractTo (M.closure H)).Indep H := by
    have heq : N.contractTo E_M = (N.contractTo (M.closure H)) ／ (M.closure H \ E_M) :=
      (Matroid.contractTo_contract_sdiff hW).symm
    rw [heq] at hNcon
    exact hNcon.of_contract
  rw [Matroid.isHindrance_iff, Matroid.isWaveSet_iff]
  refine ⟨⟨hIM.subset inter_subset_left, hNcon_cl⟩, fun hsp ↦ hnotN ?_⟩
  rw [Matroid.spanning_iff_closure_eq (hE ▸ hIE)]
  have hcl_M : M.closure H ⊆ N.closure I := by
    have h1 := (Matroid.contract_spanning_iff'.mp hsp).1
    have h2 : M.closure H ⊆ N.closure (H ∪ (N.E \ M.closure H ∩ N.E)) :=
      ((M.closure_subset_ground H).trans_eq hE).trans
        (h1.closure_eq.symm.subset.trans (N.closure_mono (by tauto_set)))
    have h3 : N.E \ M.closure H ⊆ N.closure (I \ E_M) := by
      refine Subset.trans ?_ hbN.subset_closure
      rw [← hE]
      exact sdiff_subset_sdiff_right hW
    refine h2.trans (Matroid.closure_subset_closure_of_subset_closure ?_)
    refine union_subset (N.subset_closure_of_subset' inter_subset_left
      (hE ▸ inter_subset_left.trans hIE)) ?_
    exact inter_subset_left.trans (h3.trans (N.closure_mono sdiff_subset))
  refine Subset.antisymm (N.closure_subset_ground I) ?_
  intro x hx
  by_cases hxW : x ∈ M.closure H
  · exact hcl_M hxW
  · have hxEM : x ∈ M.E \ E_M := ⟨hE ▸ hx, fun hxE ↦ hxW (hW hxE)⟩
    exact N.closure_mono sdiff_subset (hbN.subset_closure hxEM)

/-- For every `I ∈ ℐ(M) ∩ ℐ(N)`, either there exists `J ∈ ℐ(M) ∩ ℐ(N)` with
`r_{M/I}(J \ I) = r_{N/I}(J \ I) = 1`, or there is a partition `E = E_M ∪ E_N` where `I ∩ E_M`
spans `E_M` in `M` and `I ∩ E_N` spans `E_N` in `N`; in the second case, if `I` does not span `N`,
then `I ∩ E_M` is an `(M, N)`-hindrance. -/
theorem aug_path_or_bipartition (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I) :
    (∃ J, M.Indep J ∧ N.Indep J ∧ (M ／ I).cRk (J \ I) = 1 ∧ (N ／ I).cRk (J \ I) = 1) ∨
      (∃ E_M E_N, E_M ∪ E_N = M.E ∧ Disjoint E_M E_N ∧
        M.IsBasis (I ∩ E_M) E_M ∧ N.IsBasis (I ∩ E_N) E_N ∧
        (¬ N.Spanning I → Matroid.IsHindrance M N (I ∩ E_M))) := by
  by_cases hex : ∃ P, M.IsAugmentingPath N I P
  · obtain ⟨P, hP⟩ := hex
    refine Or.inl ⟨symmDiff I P, hP.indep_symmDiff_left hE hIM, hP.indep_symmDiff_right hE hIN,
      cRk_contract_aug_eq_one hE hIM hP, ?_⟩
    exact cRk_contract_aug_eq_one hE.symm hIN (hP.symm hE)
  · obtain ⟨hEM, hbM, hbN⟩ :=
      Matroid.exists_bipartition_of_not_exists_isAugmentingPath hE hIM hIN hex
    set E_M := {y ∈ M.E | ∃ x ∈ M.E \ N.closure I, Relation.ReflTransGen (M.exchangeArc N I) x y}
    have hIE_N : I ∩ (M.E \ E_M) = I \ E_M := by
      ext x; simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨hxI, _, hxEM⟩ ↦ ⟨hxI, hxEM⟩, fun ⟨hxI, hxEM⟩ ↦ ⟨hxI, hIM.subset_ground hxI, hxEM⟩⟩
    refine Or.inr ⟨E_M, M.E \ E_M, union_sdiff_cancel hEM, disjoint_sdiff_self_right, hbM,
      hIE_N ▸ hbN, fun hnotN ↦ isHindrance_of_bipartition hE hIM hIN hnotN hEM hbM hbN⟩

/-- Countable rank case: if `M` and `N` are finitary with `M.E = N.E`, `I ∈ ℐ(M) ∩ ℐ(N)`,
`(M ／ I).cRank < (N ／ I).cRank`, and `(N ／ I).cRank ≤ ℵ₀`, then `(M, N)` is hindered. -/
theorem isHindered_of_cRank_le_aleph0 [M.Finitary] [N.Finitary] (hE : M.E = N.E)
    {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I) (hrk : (M ／ I).cRank < (N ／ I).cRank)
    (hcnt : (N ／ I).cRank ≤ ℵ₀) : Matroid.IsHindered M N := by
  have hfinM : (M ／ I).cRank < ℵ₀ := hrk.trans_le hcnt
  obtain ⟨n, hn⟩ := lt_aleph0.mp hfinM
  suffices h : ∀ k : ℕ, ∀ J : Set α, M.Indep J → N.Indep J →
      (M ／ J).cRank = k → (M ／ J).cRank < (N ／ J).cRank → Matroid.IsHindered M N from
    h n I hIM hIN hn hrk
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro J hJM hJN hJk hJrk
    by_cases hex : ∃ P, M.IsAugmentingPath N J P
    · obtain ⟨P, hP⟩ := hex
      let J' := symmDiff J P
      have hJ'M := hP.indep_symmDiff_left hE hJM
      have hJ'N := hP.indep_symmDiff_right hE hJN
      let J₀ := J ∩ J'
      have hJ_eq : J = J₀ ∪ (J \ J') := (inter_union_sdiff J J').symm
      have hJ'_eq : J' = J₀ ∪ (J' \ J) := by
        dsimp only [J₀]; rw [inter_comm]; exact (inter_union_sdiff J' J).symm
      have hdj1 : Disjoint J₀ (J \ J') := disjoint_sdiff_self_right.mono_left inter_subset_right
      have hdj2 : Disjoint J₀ (J' \ J) := disjoint_sdiff_self_right.mono_left inter_subset_left
      have hfin1 : (J \ J').Finite := by
        have : J \ J' = P ∩ J := by
          ext z; simp only [J', Set.mem_symmDiff, mem_sdiff, mem_inter_iff]; tauto
        rw [this]; exact hP.finite.inter_of_left J
      have hfin2 : (J' \ J).Finite := by
        have : J' \ J = P \ J := by ext z; simp only [J', Set.mem_symmDiff, mem_sdiff]; tauto
        rw [this]; exact hP.finite.sdiff
      have hcard : (J' \ J).ncard = (J \ J').ncard + 1 := hP.ncard_symmDiff_sdiff_eq hE
      have hrkM0 : (M ／ J).cRank + (J \ J').ncard = (M ／ J₀).cRank := by
        simpa [← hJ_eq] using cRank_contract_add_ncard_eq_cRank (hJ_eq ▸ hJM) hdj1 hfin1
      have hrkM1 : (M ／ J').cRank + (J' \ J).ncard = (M ／ J₀).cRank := by
        simpa [← hJ'_eq] using cRank_contract_add_ncard_eq_cRank (hJ'_eq ▸ hJ'M) hdj2 hfin2
      have hrkN0 : (N ／ J).cRank + (J \ J').ncard = (N ／ J₀).cRank := by
        simpa [← hJ_eq] using cRank_contract_add_ncard_eq_cRank (hJ_eq ▸ hJN) hdj1 hfin1
      have hrkN1 : (N ／ J').cRank + (J' \ J).ncard = (N ／ J₀).cRank := by
        simpa [← hJ'_eq] using cRank_contract_add_ncard_eq_cRank (hJ'_eq ▸ hJ'N) hdj2 hfin2
      have hMeq : (M ／ J').cRank + 1 = (M ／ J).cRank := by
        have h1 : ((J \ J').ncard : Cardinal) + (M ／ J).cRank =
            ((J \ J').ncard : Cardinal) + ((M ／ J').cRank + 1) := by
          rw [add_comm ((J \ J').ncard : Cardinal), hrkM0, ← hrkM1, hcard, Nat.cast_add,
            Nat.cast_one, ← add_assoc, add_comm (M ／ J').cRank, add_assoc]
        exact (cardinal_add_cancel_left_of_lt_aleph0 (natCast_lt_aleph0) h1).symm
      have hNeq : (N ／ J').cRank + 1 = (N ／ J).cRank := by
        have h1 : ((J \ J').ncard : Cardinal) + (N ／ J).cRank =
            ((J \ J').ncard : Cardinal) + ((N ／ J').cRank + 1) := by
          rw [add_comm ((J \ J').ncard : Cardinal), hrkN0, ← hrkN1, hcard, Nat.cast_add,
            Nat.cast_one, ← add_assoc, add_comm (N ／ J').cRank, add_assoc]
        exact (cardinal_add_cancel_left_of_lt_aleph0 (natCast_lt_aleph0) h1).symm
      have hkpos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', Nat.cast_zero] at hJk
        have hsum : (M ／ J').cRank + 1 = 0 := hMeq.trans hJk
        exact one_ne_zero (add_eq_zero.mp hsum).2
      have hJ'rk_k : (M ／ J').cRank = ((k - 1 : ℕ) : Cardinal) := by
        have hkk : (k : Cardinal) = ((k - 1 : ℕ) : Cardinal) + (1 : Cardinal) := by
          exact_mod_cast (Nat.sub_add_cancel hkpos).symm
        have h1 : (1 : Cardinal) + (M ／ J').cRank = (1 : Cardinal) + ((k - 1 : ℕ) : Cardinal) := by
          rw [add_comm (1 : Cardinal), hMeq, hJk, hkk, add_comm]
        exact cardinal_add_cancel_left_of_lt_aleph0 one_lt_aleph0 h1
      have hlt' : (M ／ J').cRank < (N ／ J').cRank := by
        rw [← hMeq, ← hNeq] at hJrk
        exact lt_of_not_ge fun hge ↦ hJrk.not_ge (by gcongr)
      exact ih (k - 1) (by omega) J' hJ'M hJ'N hJ'rk_k hlt'
    · obtain ⟨hEM, hbM, hbN⟩ :=
        Matroid.exists_bipartition_of_not_exists_isAugmentingPath hE hJM hJN hex
      have hnotN : ¬ N.Spanning J := by
        intro hsp
        have h0 : (N ／ J).cRank = 0 := by
          rw [← le_zero_iff, Matroid.cRank_le_iff]
          intro B hB
          have hb_empty : B = ∅ := by
            by_contra hne
            obtain ⟨e, heB⟩ := nonempty_iff_ne_empty.mpr hne
            have heN : e ∈ (N ／ J).E := hB.subset_ground heB
            have heJ : e ∈ N.closure J := by
              rw [hsp.closure_eq]
              exact heN.1
            have heLoop : (N ／ J).IsLoop e :=
              Matroid.contract_isLoop_iff_mem_closure.mpr ⟨heJ, heN.2⟩
            exact heLoop.not_indep_of_mem heB (hB.indep)
          simp [hb_empty]
        rw [h0] at hJrk
        exact not_lt_zero hJrk
      exact (isHindrance_of_bipartition hE hJM hJN hnotN hEM hbM hbN).isHindered

end AugmentingPathsAndCountable

end Papers.arxiv_2501_04342
