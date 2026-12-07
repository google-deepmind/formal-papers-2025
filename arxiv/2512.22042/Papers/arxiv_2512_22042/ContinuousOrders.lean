module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Nicolau Almeida, Guram
   Bezhanishvili, Nick Bezhanishvili, "Esakia order-compactifications and locally Esakia
   spaces", arXiv:2512.22042, https://arxiv.org/abs/2512.22042. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22042.OrderCompactifications

/-!
# Continuous Orders, p-Morphisms, and Esakia Space Preliminaries

Continuous orders, Stone-space characterizations of Esakia spaces, p-morphisms and their fourfold
equivalence, categorical Esakia duality on canonical `EsakiaCat`,
`PriestleySpectrum`–`HeytingSpectrum` transport, and the basic properties of Esakia spaces and
continuous p-morphisms from the first half of Section 4 of Rodrigo Nicolau Almeida, Guram
Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and locally Esakia spaces*
(`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».IsContinuouslyOrdered`, `Papers.«arxiv-2512.22042».IsEsakiaSpace`,
  `Papers.«arxiv-2512.22042».esakiaSpace_iff_priestleySpace_and_isContinuouslyOrdered`,
  `Papers.«arxiv-2512.22042».esakiaSpace_stone_tfae`: continuous orders, compact Esakia spaces, and
  equivalent characterizations on ordered Stone spaces.
- `Papers.«arxiv-2512.22042».IsPMorphism`, `Papers.«arxiv-2512.22042».isPMorphism_tfae`,
  `Papers.«arxiv-2512.22042».IsPMorphism.toEsakiaHom`,
  `Papers.«arxiv-2512.22042».isPMorphism_esakiaIso`,
  `Papers.«arxiv-2512.22042».esakiaSpace_of_esakiaIso`,
  `Papers.«arxiv-2512.22042».exists_isTopOrderEmbedding_not_isPMorphism`: p-morphisms, equivalent
  upset/downset presentations, and separation from topological order-embeddings.
- `Papers.«arxiv-2512.22042».esakiaCatDuality`,
  `Papers.«arxiv-2512.22042».equivPriestleySpectrum`,
  `Papers.«arxiv-2512.22042».PriestleySpectrum.instEsakiaSpaceOfHeytingAlgebra`: categorical Esakia
  duality `EsakiaCat.{u} ≌ HeytAlg.{u}ᵒᵖ` on canonical `EsakiaCat` and identification of
  `PriestleySpectrum H` with `HeytingSpectrum H` for Heyting algebras.
- `Papers.«arxiv-2512.22042».IsImageCompact`,
  `Papers.«arxiv-2512.22042».esakiaSpace_of_isClosed_isUpperSet`,
  `Papers.«arxiv-2512.22042».coe_himp_clopenUpperSet_eq_setOf_Ici`,
  `Papers.«arxiv-2512.22042».isPMorphism_iff_comap_map_himp`,
  `Papers.«arxiv-2512.22042».comap_map_himp_iff_preimage_lowerClosure_subset`,
  `Papers.«arxiv-2512.22042».heytingHom_injective_iff_surjective_comap`,
  `Papers.«arxiv-2512.22042».heytingHom_injective_iff_surjective_priestleyComap`: closed upper
  subspaces, Heyting implication on `ClopenUpperSet`, algebraic characterization of continuous
  p-morphisms on image-compact spaces, and injective–surjective duality on spectra.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 4 (lines 572–686):
- Definition 4.1 (lines 572–587): `IsContinuouslyOrdered`, `IsEsakiaSpace`.
- Theorem 4.2 (lines 597–607): `esakiaSpace_iff_priestleySpace_and_isContinuouslyOrdered`,
  `esakiaSpace_stone_tfae`.
- Definition 4.3 and Remark 4.4 (lines 613–636): `IsPMorphism`, `isPMorphism_tfae`,
  `isPMorphism_esakiaIso`, `exists_isTopOrderEmbedding_not_isPMorphism`.
- Theorem 4.5 (lines 657–661): `esakiaCatDuality` (via canonical `EsakiaCat` and `esakiaDuality`).
- Fact 4.6 (lines 667–682): `esakiaSpace_of_isClosed_isUpperSet`,
  `coe_himp_clopenUpperSet_eq_setOf_Ici`, `IsPMorphism.comap_map_himp`,
  `isPMorphism_iff_comap_map_himp`, `comap_map_himp_iff_preimage_lowerClosure_subset`,
  `heytingHom_injective_iff_surjective_comap`,
  `heytingHom_injective_iff_surjective_priestleyComap`.
-/

public section

namespace Papers.arxiv_2512_22042

open CategoryTheory Set TopologicalSpace Topology
open scoped EsakiaIso

universe u

/-! ### 1. Continuous orders and Stone-space characterizations of Esakia spaces -/

/-- A preordered topological space `X` is *continuously ordered* if every principal upset
`Set.Ici x` is closed and the downward closure `lowerClosure U` of every open set `U` is open. -/
class IsContinuouslyOrdered (X : Type*) [Preorder X] [TopologicalSpace X] : Prop where
  /-- Every principal upset `Set.Ici x` is closed in `X`. -/
  isClosed_Ici : ∀ x : X, IsClosed (Set.Ici x)
  /-- The downward closure of every open subset of `X` is open in `X`. -/
  isOpen_lowerClosure : ∀ ⦃U : Set X⦄, IsOpen U → IsOpen (lowerClosure U : Set X)

section ContinuouslyOrderedAPI

variable {X : Type*} [Preorder X] [TopologicalSpace X]

@[grind =] theorem isContinuouslyOrdered_iff :
    IsContinuouslyOrdered X ↔
      (∀ x : X, IsClosed (Set.Ici x)) ∧
        ∀ ⦃U : Set X⦄, IsOpen U → IsOpen (lowerClosure U : Set X) :=
  ⟨fun h ↦ ⟨h.isClosed_Ici, h.isOpen_lowerClosure⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every discrete preordered space is continuously ordered. -/
instance (priority := 100) IsContinuouslyOrdered.of_discreteTopology [DiscreteTopology X] :
    IsContinuouslyOrdered X where
  isClosed_Ici _ := isClosed_discrete _
  isOpen_lowerClosure _ _ := isOpen_discrete _

/-- Every order-zero-dimensional space satisfying `EsakiaSpace` (clopen sets have clopen downward
closures) is continuously ordered. -/
instance (priority := 100) IsContinuouslyOrdered.of_esakiaSpace [IsOrderZeroDimensional X]
    [EsakiaSpace X] : IsContinuouslyOrdered X where
  isClosed_Ici := PriestleySpace.isClosed_Ici
  isOpen_lowerClosure U hU := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨y, hyU, hxy⟩ := mem_lowerClosure.mp hx
    obtain ⟨A, B, hyAB, hABU⟩ :=
      IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hU hyU
    refine ⟨lowerClosure ((A : Set X) \ B), lowerClosure_mono hABU,
      (EsakiaSpace.isClopen_lowerClosure (A.isClopen.diff B.isClopen)).isOpen,
      mem_lowerClosure.mpr ⟨y, hyAB, hxy⟩⟩

variable (X) in
/-- A preordered topological space `X` is a *compact Esakia space* if it is compact and satisfies
`EsakiaSpace X`. -/
class IsEsakiaSpace : Prop where
  /-- Compactness of the space. -/
  compactSpace : CompactSpace X
  /-- Priestley separation and clopen downward-closure preservation. -/
  esakiaSpace : EsakiaSpace X

@[simp, grind =] theorem isEsakiaSpace_iff :
    IsEsakiaSpace X ↔ CompactSpace X ∧ EsakiaSpace X :=
  ⟨fun h ↦ ⟨h.compactSpace, h.esakiaSpace⟩, fun ⟨hc, he⟩ ↦ ⟨hc, he⟩⟩

/-- Automatic synthesis of `IsEsakiaSpace` from `CompactSpace` and `EsakiaSpace`. -/
instance instIsEsakiaSpace [CompactSpace X] [EsakiaSpace X] : IsEsakiaSpace X :=
  ⟨inferInstance, inferInstance⟩

theorem IsEsakiaSpace.toCompactSpace [h : IsEsakiaSpace X] : CompactSpace X := h.compactSpace
theorem IsEsakiaSpace.toEsakiaSpace [h : IsEsakiaSpace X] : EsakiaSpace X := h.esakiaSpace
theorem IsEsakiaSpace.isPriestleySpace [h : IsEsakiaSpace X] : IsPriestleySpace X :=
  ⟨h.compactSpace, h.esakiaSpace.toPriestleySpace⟩

end ContinuouslyOrderedAPI

section StoneEsakiaCharacterizations

/-- On any compact partially ordered space `X`, `EsakiaSpace X` holds if and only if `X` satisfies
the Priestley separation axiom and is continuously ordered. -/
theorem esakiaSpace_iff_priestleySpace_and_isContinuouslyOrdered {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] :
    EsakiaSpace X ↔ PriestleySpace X ∧ IsContinuouslyOrdered X := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hco⟩ ↦ ?_⟩
  · have : EsakiaSpace X := h
    have : IsOrderZeroDimensional X := PriestleySpace.instIsOrderZeroDimensional
    exact ⟨h.toPriestleySpace, inferInstance⟩
  · refine @EsakiaSpace.mk X _ _ hp fun {s} hs ↦ ?_
    have : PriestleySpace X := hp
    exact ⟨isCompact_isClosed_lowerClosure hs.isClosed.isCompact,
      hco.isOpen_lowerClosure hs.isOpen⟩

private lemma isOpen_lowerClosure_of_upperClosure_closure_eq {X : Type*} [Preorder X]
    [TopologicalSpace X]
    (hclosure : ∀ A : Set X, (upperClosure (closure A) : Set X) = closure (upperClosure A : Set X))
    {U : Set X} (hU : IsOpen U) : IsOpen (lowerClosure U : Set X) := by
  rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
  intro x hxcl hxlow
  obtain ⟨y, hyU, hxy⟩ := mem_lowerClosure.mp hxlow
  have hy_upp : y ∈ (upperClosure (closure (lowerClosure U : Set X)ᶜ) : Set X) :=
    mem_upperClosure.mpr ⟨x, hxcl, hxy⟩
  rw [hclosure] at hy_upp
  obtain ⟨z, hzU, hza⟩ := mem_closure_iff.mp hy_upp U hU hyU
  obtain ⟨w, hw_compl, hwz⟩ := mem_upperClosure.mp hza
  exact hw_compl (mem_lowerClosure.mpr ⟨z, hzU, hwz⟩)

private lemma orderClosedTopology_of_stone_closure_cond {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [ZeroDimensionalSpace X]
    (hIic : ∀ x : X, IsClosed (Set.Iic x))
    (hclosure :
      ∀ A : Set X, (upperClosure (closure A) : Set X) = closure (upperClosure A : Set X)) :
    OrderClosedTopology X := by
  refine ⟨isClosed_iff_forall_filter.mpr ?_⟩
  rintro ⟨x, y⟩ f hf_ne hf_prin hf_nhds
  have hx_mem : x ∈ closure (Set.Iic y) := by
    rw [mem_closure_iff]
    intro W hWo hxW
    have hbasis := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mp
      (inferInstance : ZeroDimensionalSpace X)
    obtain ⟨K, hKcl, hxK, hKW⟩ := hbasis.exists_subset_of_mem_open hxW hWo
    have hy_cl : y ∈ closure (upperClosure K : Set X) := by
      rw [mem_closure_iff]
      intro V hVo hyV
      have hprod_nhds : K ×ˢ V ∈ 𝓝 (x, y) := (hKcl.isOpen.prod hVo).mem_nhds ⟨hxK, hyV⟩
      have hmem : (K ×ˢ V) ∩ {p : X × X | p.1 ≤ p.2} ∈ f :=
        Filter.inter_mem (hf_nhds hprod_nhds) (Filter.le_principal_iff.mp hf_prin)
      obtain ⟨⟨a, b⟩, ⟨haK, hbV⟩, hab⟩ := hf_ne.nonempty_of_mem hmem
      exact ⟨b, hbV, mem_upperClosure.mpr ⟨a, haK, hab⟩⟩
    rw [← hclosure K, hKcl.isClosed.closure_eq] at hy_cl
    obtain ⟨z, hzK, hzy⟩ := mem_upperClosure.mp hy_cl
    exact ⟨z, hKW hzK, hzy⟩
  have hxy : x ∈ Set.Iic y := by rwa [(hIic y).closure_eq] at hx_mem
  exact hxy

/-- For any ordered Stone space `X` (`[CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]`),
`EsakiaSpace X`, Priestley separation with open downward closures of open sets, and closedness of
principal downsets together with ${\uparrow}\overline{A} = \overline{{\uparrow}A}$ are equivalent.
-/
theorem esakiaSpace_stone_tfae {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    List.TFAE
      [EsakiaSpace X,
        PriestleySpace X ∧ ∀ ⦃U : Set X⦄, IsOpen U → IsOpen (lowerClosure U : Set X),
        (∀ x : X, IsClosed (Set.Iic x)) ∧
          ∀ A : Set X, (upperClosure (closure A) : Set X) = closure (upperClosure A : Set X)] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨hp, hco⟩ :=
      (esakiaSpace_iff_priestleySpace_and_isContinuouslyOrdered (X := X)).mp h
    exact ⟨hp, hco.isOpen_lowerClosure⟩
  tfae_have 2 → 3 := fun ⟨hp, hopen⟩ ↦ by
    have : PriestleySpace X := hp
    refine ⟨PriestleySpace.isClosed_Iic, fun A ↦ Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hxcl, hxy⟩ := mem_upperClosure.mp hy
      rw [mem_closure_iff]
      intro V hVo hyV
      obtain ⟨a, haVlow, haA⟩ := mem_closure_iff.mp hxcl (lowerClosure V)
        (hopen hVo) (mem_lowerClosure.mpr ⟨y, hyV, hxy⟩)
      obtain ⟨b, hbV, hab⟩ := mem_lowerClosure.mp haVlow
      exact ⟨b, hbV, mem_upperClosure.mpr ⟨a, haA, hab⟩⟩
    · refine (isCompact_isClosed_upperClosure isClosed_closure.isCompact).closure_subset_iff.mpr ?_
      intro z hz
      obtain ⟨a, haA, haz⟩ := mem_upperClosure.mp hz
      exact mem_upperClosure.mpr ⟨a, subset_closure haA, haz⟩
  tfae_have 3 → 1 := fun ⟨hIic, hclosure⟩ ↦ by
    have hopen : ∀ ⦃U : Set X⦄, IsOpen U → IsOpen (lowerClosure U : Set X) :=
      fun _ hU ↦ isOpen_lowerClosure_of_upperClosure_closure_eq hclosure hU
    have hoc : OrderClosedTopology X := orderClosedTopology_of_stone_closure_cond hIic hclosure
    have hbasis := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mp
      (inferInstance : ZeroDimensionalSpace X)
    have hp : PriestleySpace X := ⟨fun {x y} hxy ↦ by
      have hy_open : y ∈ (Set.Ici x)ᶜ := hxy
      obtain ⟨C, hCcl, hyC, hCIci⟩ :=
        hbasis.exists_subset_of_mem_open hy_open isClosed_Ici.isOpen_compl
      have hlow_cl : IsClopen (lowerClosure C : Set X) :=
        ⟨isCompact_isClosed_lowerClosure hCcl.isClosed.isCompact, hopen hCcl.isOpen⟩
      refine ⟨(lowerClosure C : Set X)ᶜ, hlow_cl.compl, (lowerClosure C).lower.compl, ?_, ?_⟩
      · intro hxlow
        obtain ⟨z, hzC, hxz⟩ := mem_lowerClosure.mp hxlow
        exact hCIci hzC hxz
      · exact notMem_compl_iff.mpr (subset_lowerClosure hyC)⟩
    have : PriestleySpace X := hp
    exact @EsakiaSpace.mk X _ _ hp fun {s} hs ↦
      ⟨isCompact_isClosed_lowerClosure hs.isClosed.isCompact, hopen hs.isOpen⟩
  tfae_finish

end StoneEsakiaCharacterizations

/-! ### 2. p-Morphisms and equivalent presentations -/

/-- A map `f : X → Y` between preordered types is a *p-morphism* (bounded morphism) if it is
monotone and satisfies the forth lifting property: whenever `f x ≤ y`, there exists `x' ≥ x` with
`f x' = y`. -/
def IsPMorphism {X Y : Type*} [Preorder X] [Preorder Y] (f : X → Y) : Prop :=
  Monotone f ∧ ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃ x' : X, x ≤ x' ∧ f x' = y

theorem isPMorphism_def {X Y : Type*} [Preorder X] [Preorder Y] (f : X → Y) :
    IsPMorphism f =
      (Monotone f ∧ ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃ x' : X, x ≤ x' ∧ f x' = y) := by
  rfl

@[simp, grind =] theorem isPMorphism_iff {X Y : Type*} [Preorder X] [Preorder Y] {f : X → Y} :
    IsPMorphism f ↔
      Monotone f ∧ ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃ x' : X, x ≤ x' ∧ f x' = y := by
  rfl

section PMorphismPresentations

variable {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z]

/-- Equivalent characterizations of p-morphisms among order-preserving maps via images of upsets,
principal upsets, and preimages of principal downsets. -/
theorem isPMorphism_tfae {f : X → Y} (hf : Monotone f) :
    List.TFAE
      [IsPMorphism f,
        ∀ ⦃U : Set X⦄, IsUpperSet U → IsUpperSet (f '' U),
        ∀ x : X, Set.Ici (f x) ⊆ f '' Set.Ici x,
        ∀ y : Y, f ⁻¹' Set.Iic y ⊆ (lowerClosure (f ⁻¹' {y}) : Set X)] := by
  tfae_have 1 → 2 := by
    intro hp U hU y₁ y₂ hy₁₂ hy₁
    obtain ⟨x, hxU, rfl⟩ := hy₁
    obtain ⟨x', hxx', rfl⟩ := hp.2 hy₁₂
    exact ⟨x', hU hxx' hxU, rfl⟩
  tfae_have 2 → 3 := fun himg x y hxy ↦
    himg (IsUpperSet.Ici x) hxy ⟨x, le_rfl, rfl⟩
  tfae_have 3 → 4 := fun hIci y x hxy ↦ by
    obtain ⟨x', hxx', hfx'⟩ := hIci x hxy
    exact mem_lowerClosure.mpr ⟨x', hfx', hxx'⟩
  tfae_have 4 → 1 := fun hpre ↦ ⟨hf, fun x y hxy ↦ by
    obtain ⟨x', hfx', hxx'⟩ := mem_lowerClosure.mp (hpre y hxy)
    exact ⟨x', hxx', hfx'⟩⟩
  tfae_finish

theorem IsPMorphism.monotone {f : X → Y} (hf : IsPMorphism f) : Monotone f := hf.1

theorem IsPMorphism.exists_map_eq_of_map_le {f : X → Y} (hf : IsPMorphism f) {x : X} {y : Y}
    (h : f x ≤ y) : ∃ x' : X, x ≤ x' ∧ f x' = y := hf.2 h

theorem IsPMorphism.isUpperSet_image {f : X → Y} (hf : IsPMorphism f) {U : Set X}
    (hU : IsUpperSet U) : IsUpperSet (f '' U) := by
  rintro _ y h ⟨x, hx, rfl⟩
  obtain ⟨x', hxx', rfl⟩ := hf.exists_map_eq_of_map_le h
  exact ⟨x', hU hxx' hx, rfl⟩

theorem IsPMorphism.isUpperSet_range {f : X → Y} (hf : IsPMorphism f) :
    IsUpperSet (Set.range f) := by
  rw [← Set.image_univ]
  exact hf.isUpperSet_image isUpperSet_univ

theorem IsPMorphism.id : IsPMorphism (_root_.id : X → X) :=
  ⟨monotone_id, fun _ y hxy ↦ ⟨y, hxy, rfl⟩⟩

theorem IsPMorphism.comp {g : Y → Z} {f : X → Y} (hg : IsPMorphism g) (hf : IsPMorphism f) :
    IsPMorphism (g ∘ f) :=
  ⟨hg.monotone.comp hf.monotone, fun _ _ hgz ↦ by
    obtain ⟨y, hfy, rfl⟩ := hg.exists_map_eq_of_map_le hgz
    obtain ⟨x', hxx', rfl⟩ := hf.exists_map_eq_of_map_le hfy
    exact ⟨x', hxx', rfl⟩⟩

end PMorphismPresentations

section ContinuousPMorphisms

variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]

/-- Every bundled continuous p-morphism `f : EsakiaHom X Y` satisfies `IsPMorphism f`. -/
theorem isPMorphism_esakiaHom (f : EsakiaHom X Y) : IsPMorphism f :=
  ⟨f.monotone', fun _ _ h ↦ exists_map_eq_of_map_le f h⟩

/-- Bundle a continuous p-morphism as an `EsakiaHom X Y`. -/
def IsPMorphism.toEsakiaHom {f : X → Y} (hf_cont : Continuous f) (hf : IsPMorphism f) :
    EsakiaHom X Y where
  toFun := f
  monotone' := hf.monotone
  continuous_toFun := hf_cont
  exists_map_eq_of_map_le' := fun _ _ h ↦ hf.exists_map_eq_of_map_le h

@[simp, grind =] theorem IsPMorphism.toEsakiaHom_apply {f : X → Y} (hf_cont : Continuous f)
    (hf : IsPMorphism f) (x : X) : hf.toEsakiaHom hf_cont x = f x := by
  rfl

/-- Every order-homeomorphism `X ≃ₑ Y` is a p-morphism. -/
theorem isPMorphism_esakiaIso (e : X ≃ₑ Y) : IsPMorphism e :=
  isPMorphism_esakiaHom e.toEsakiaHom

end ContinuousPMorphisms

/-- Not every topological order-embedding is a p-morphism, witnessed by the constant `0` map
`Fin 1 → Fin 2`. -/
theorem exists_isTopOrderEmbedding_not_isPMorphism :
    ∃ f : Fin 1 → Fin 2, IsTopOrderEmbedding f ∧ ¬ IsPMorphism f := by
  refine ⟨fun _ ↦ 0, ⟨⟨⟨le_antisymm continuous_of_discreteTopology.le_induced ?_⟩,
    fun a b _ ↦ Subsingleton.elim a b⟩,
    fun a b ↦ by simp [Subsingleton.elim a b]⟩, fun hp ↦ ?_⟩
  · rw [TopologicalSpace.le_def]
    intro s _
    rw [isOpen_induced_iff]
    by_cases hs : (0 : Fin 1) ∈ s
    · refine ⟨Set.univ, isOpen_univ, Set.ext fun x ↦ ?_⟩
      simp [Subsingleton.elim x 0, hs]
    · refine ⟨∅, isOpen_empty, Set.ext fun x ↦ ?_⟩
      simp [Subsingleton.elim x 0, hs]
  · obtain ⟨_, -, h01⟩ := hp.exists_map_eq_of_map_le (x := 0) (y := 1) (by decide)
    exact absurd h01 (by decide)

/-! ### 3. `PriestleySpectrum`–`HeytingSpectrum` bridge and categorical Esakia duality -/

section HeytingPriestleySpectrumBridge

variable {A : Type*} [HeytingAlgebra A]

/-- Order-homeomorphism identifying `HeytingSpectrum A` with `PriestleySpectrum A` for any Heyting
algebra `A`. -/
noncomputable def equivPriestleySpectrum : HeytingSpectrum A ≃ₑ PriestleySpectrum A where
  toFun P := ⟨P.toPFilter, P.isPrime'⟩
  invFun P := ⟨P.toPFilter, P.isPrime'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun a : A ↦ ?_)
    change Continuous (fun P : HeytingSpectrum A ↦ P.indicator a)
    exact (continuous_apply a).comp HeytingSpectrum.continuous_indicator
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun a : A ↦ ?_)
    change Continuous (fun P : PriestleySpectrum A ↦ P.indicator a)
    exact (continuous_apply a).comp PriestleySpectrum.continuous_indicator

@[simp, grind =] theorem mem_equivPriestleySpectrum_iff {P : HeytingSpectrum A} {a : A} :
    a ∈ equivPriestleySpectrum P ↔ a ∈ P := by
  rfl

@[simp, grind =] theorem mem_equivPriestleySpectrum_symm_iff {P : PriestleySpectrum A} {a : A} :
    a ∈ equivPriestleySpectrum.symm P ↔ a ∈ P := by
  rfl

/-- Pullback of `EsakiaSpace` along any order-homeomorphism `X ≃ₑ Y`. -/
theorem esakiaSpace_of_esakiaIso {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] [EsakiaSpace Y] (e : X ≃ₑ Y) : EsakiaSpace X where
  toPriestleySpace := (isTopOrderEmbedding_esakiaIso e).priestleySpace
  isClopen_lowerClosure {s} hs := by
    have himg : IsClopen (e '' s) := by
      rw [show e '' s = e.toHomeomorph '' s from rfl, Homeomorph.image_eq_preimage_symm]
      exact hs.preimage e.toHomeomorph.symm.continuous
    have heq : (lowerClosure s : Set X) = e ⁻¹' (lowerClosure (e '' s) : Set Y) := by
      ext x
      simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_preimage, Set.mem_image]
      refine ⟨fun ⟨x', hx's, hxx'⟩ ↦ ⟨e x', ⟨x', hx's, rfl⟩, e.map_le_map_iff.mpr hxx'⟩, ?_⟩
      rintro ⟨_, ⟨x', hx's, rfl⟩, hle⟩
      exact ⟨x', hx's, e.map_le_map_iff.mp hle⟩
    rw [heq]
    exact (EsakiaSpace.isClopen_lowerClosure himg).preimage e.continuous_toFun

/-- For any Heyting algebra `A`, `PriestleySpectrum A` is an Esakia space. -/
instance PriestleySpectrum.instEsakiaSpaceOfHeytingAlgebra : EsakiaSpace (PriestleySpectrum A) :=
  esakiaSpace_of_esakiaIso (equivPriestleySpectrum (A := A)).symm

/-- On a Heyting algebra `A`, `PriestleySpectrum.toClopenUpperSet` preserves Heyting implication. -/
theorem PriestleySpectrum.toClopenUpperSet_himp (a b : A) :
    PriestleySpectrum.toClopenUpperSet (a ⇨ b) =
      PriestleySpectrum.toClopenUpperSet a ⇨ PriestleySpectrum.toClopenUpperSet b := by
  ext P
  let e := equivPriestleySpectrum (A := A)
  have hmem := SetLike.ext_iff.mp
    ((HeytingSpectrum.toClopenUpperSetHom A).map_himp' a b) (e.symm P)
  change e.symm P ∈ HeytingSpectrum.toClopenUpperSet (a ⇨ b) ↔
    e.symm P ∈ HeytingSpectrum.toClopenUpperSet a ⇨ HeytingSpectrum.toClopenUpperSet b at hmem
  rw [HeytingSpectrum.mem_toClopenUpperSet_iff, ClopenUpperSet.mem_himp_iff,
    mem_equivPriestleySpectrum_symm_iff] at hmem
  simp only [SetLike.mem_coe, PriestleySpectrum.mem_toClopenUpperSet_iff,
    ClopenUpperSet.mem_himp_iff]
  rw [hmem]
  refine ⟨fun h Q hPQ haQ ↦ ?_, fun h Q hPQ haQ ↦ ?_⟩
  · exact h (e.symm Q) (e.symm.map_le_map_iff.mpr hPQ) haQ
  · have hQ := h (e Q) (by simpa [e] using e.map_le_map_iff.mpr hPQ) haQ
    simpa [e] using hQ

end HeytingPriestleySpectrumBridge

/-- Categorical Esakia duality between the category `EsakiaCat.{u}` of compact partially ordered
Esakia spaces with continuous p-morphisms and `HeytAlg.{u}ᵒᵖ`. -/
noncomputable def esakiaCatDuality : EsakiaCat.{u} ≌ HeytAlg.{u}ᵒᵖ :=
  esakiaDuality.symm

@[simp] theorem esakiaCatDuality_functor :
    esakiaCatDuality.{u}.functor = EsakiaCat.toHeytAlg := by
  rfl

@[simp] theorem esakiaCatDuality_inverse :
    esakiaCatDuality.{u}.inverse = HeytAlg.toEsakiaCat := by
  rfl

/-! ### 4. Image-compactness and basic properties of Esakia spaces and continuous p-morphisms -/

/-- A preordered topological space `X` is *image-compact* if every principal upset `Set.Ici x` is
compact. -/
class IsImageCompact (X : Type*) [Preorder X] [TopologicalSpace X] : Prop where
  /-- Compactness of every principal upset `Set.Ici x`. -/
  isCompact_Ici : ∀ x : X, IsCompact (Set.Ici x)

@[grind =] theorem isImageCompact_iff {X : Type*} [Preorder X] [TopologicalSpace X] :
    IsImageCompact X ↔ ∀ x : X, IsCompact (Set.Ici x) :=
  ⟨fun h ↦ h.isCompact_Ici, fun h ↦ ⟨h⟩⟩

/-- Every compact order-closed space is image-compact. -/
instance (priority := 100) IsImageCompact.of_compactSpace_orderClosed {X : Type*} [Preorder X]
    [TopologicalSpace X] [CompactSpace X] [OrderClosedTopology X] : IsImageCompact X where
  isCompact_Ici _ := isClosed_Ici.isCompact

/-- Every finite preordered topological space is image-compact. -/
instance (priority := 100) IsImageCompact.of_finite {X : Type*} [Preorder X] [TopologicalSpace X]
    [Finite X] : IsImageCompact X where
  isCompact_Ici _ := (Set.toFinite _).isCompact

section EsakiaSpaceAndPMorphismFacts

/-- Every closed upper subset of a compact partially ordered Esakia space is a compact Esakia
space. -/
theorem esakiaSpace_of_isClosed_isUpperSet {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] {s : Set X} (hs_closed : IsClosed s) (hs_up : IsUpperSet s) :
    CompactSpace s ∧ EsakiaSpace s :=
  ⟨isCompact_iff_compactSpace.mp hs_closed.isCompact, EsakiaSpace.ofIsClosedUpper hs_closed hs_up⟩

/-- In any Esakia space `X`, Heyting implication on `ClopenUpperSet X` satisfies
`(U ⇨ V : Set X) = {x : X | Set.Ici x ∩ U ⊆ V}` (matching `(lowerClosure (U \ V))ᶜ`). -/
theorem coe_himp_clopenUpperSet_eq_setOf_Ici {X : Type*} [Preorder X] [TopologicalSpace X]
    [EsakiaSpace X] (U V : ClopenUpperSet X) :
    ((U ⇨ V : ClopenUpperSet X) : Set X) = {x : X | Set.Ici x ∩ (U : Set X) ⊆ V} := by
  ext x
  simp only [SetLike.mem_coe, ClopenUpperSet.mem_himp_iff, Set.mem_ofPred_eq, Set.subset_def,
    Set.mem_inter_iff, Set.mem_Ici, and_imp]

/-- Equivalence between preserving Heyting implication under `ClopenUpperSet.comap f` and the
inclusion `f ⁻¹' lowerClosure (U \ V) ⊆ lowerClosure (f ⁻¹' (U \ V))` on `EsakiaSpace`s. -/
theorem comap_map_himp_iff_preimage_lowerClosure_subset {X Y : Type*} [Preorder X]
    [TopologicalSpace X] [EsakiaSpace X] [Preorder Y] [TopologicalSpace Y] [EsakiaSpace Y]
    (f : X →Co Y) :
    (∀ U V : ClopenUpperSet Y,
      ClopenUpperSet.comap f (U ⇨ V) = ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V) ↔
    (∀ U V : ClopenUpperSet Y,
      f ⁻¹' (lowerClosure ((U : Set Y) \ V) : Set Y) ⊆
        (lowerClosure (f ⁻¹' ((U : Set Y) \ V)) : Set X)) := by
  refine forall₂_congr fun U V ↦ ?_
  rw [SetLike.ext'_iff, ClopenUpperSet.coe_comap, ClopenUpperSet.coe_himp,
    ClopenUpperSet.coe_himp, ClopenUpperSet.coe_comap, ClopenUpperSet.coe_comap,
    Set.preimage_compl, ← Set.preimage_sdiff, compl_inj_iff]
  refine ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h ?_⟩
  rintro x ⟨x', hx', hxx'⟩
  exact mem_lowerClosure.mpr ⟨f x', hx', f.monotone' hxx'⟩

/-- If a continuous monotone map `f : X →Co Y` between `EsakiaSpace`s is a p-morphism, then
`ClopenUpperSet.comap f` preserves Heyting implication. -/
theorem IsPMorphism.comap_map_himp {X Y : Type*} [Preorder X] [TopologicalSpace X] [EsakiaSpace X]
    [Preorder Y] [TopologicalSpace Y] [EsakiaSpace Y] {f : X →Co Y} (hf : IsPMorphism f)
    (U V : ClopenUpperSet Y) :
    ClopenUpperSet.comap f (U ⇨ V) = ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V := by
  have h := (hf.toEsakiaHom f.continuous_toFun).comapHeytingHom.map_himp' U V
  ext x
  exact SetLike.ext_iff.mp h x

/-- For any image-compact partially ordered Esakia space `X` and partially ordered Esakia space
`Y`, a continuous order-preserving map `f : X →Co Y` is a p-morphism if and only if
`ClopenUpperSet.comap f` preserves Heyting implication. -/
theorem isPMorphism_iff_comap_map_himp {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [EsakiaSpace X] [IsImageCompact X] [PartialOrder Y] [TopologicalSpace Y] [EsakiaSpace Y]
    (f : X →Co Y) :
    IsPMorphism f ↔
      ∀ U V : ClopenUpperSet Y,
        ClopenUpperSet.comap f (U ⇨ V) = ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V := by
  refine ⟨fun hf ↦ hf.comap_map_himp, fun hm ↦ ⟨f.monotone', fun x y' hfxy' ↦ ?_⟩⟩
  by_contra hno
  push Not at hno
  have hsep : ∀ z : Set.Ici x, ∃ UV : ClopenUpperSet Y × ClopenUpperSet Y,
      (y' ∈ UV.1 ∧ y' ∉ UV.2) ∧ f z.1 ∉ (UV.1 : Set Y) \ UV.2 := fun z ↦ by
    by_cases hle : f z.1 ≤ y'
    · obtain ⟨U, hUcl, hUup, hy'U, hfzU⟩ :=
        exists_isClopen_upper_of_not_le fun hge ↦ hno z.1 z.2 (le_antisymm hle hge)
      exact ⟨(ClopenUpperSet.ofIsClopen U hUcl hUup, ⊥), ⟨hy'U, id⟩, fun h ↦ hfzU h.1⟩
    · obtain ⟨V, hVcl, hVup, hfzV, hy'V⟩ := exists_isClopen_upper_of_not_le hle
      exact ⟨(⊤, ClopenUpperSet.ofIsClopen V hVcl hVup), ⟨trivial, hy'V⟩, fun h ↦ h.2 hfzV⟩
  choose UV hUV_y' hUV_fz using hsep
  obtain ⟨t, ht⟩ := (IsImageCompact.isCompact_Ici x).elim_finite_subcover
    (fun z : Set.Ici x ↦ (f ⁻¹' ((UV z).1 \ (UV z).2 : Set Y))ᶜ)
    (fun z ↦
      (((UV z).1.isClopen.diff (UV z).2.isClopen).preimage f.continuous_toFun).compl.isOpen)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hUV_fz ⟨w, hw⟩⟩)
  classical
  let U : ClopenUpperSet Y := t.inf fun z ↦ (UV z).1
  let V : ClopenUpperSet Y := t.sup fun z ↦ (UV z).2
  have hy'U : y' ∈ U := ClopenUpperSet.mem_finsetInf_iff.mpr fun z _ ↦ (hUV_y' z).1
  have hy'V : y' ∉ V := fun h ↦ by
    obtain ⟨z, -, hz⟩ := ClopenUpperSet.mem_finsetSup_iff.mp h
    exact (hUV_y' z).2 hz
  have hx_himp : x ∈ ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V :=
    ClopenUpperSet.mem_himp_iff.mpr fun w hxw hwU ↦ Classical.not_not.mp fun hwV ↦ by
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hxw)
      exact hwz ⟨ClopenUpperSet.mem_finsetInf_iff.mp hwU z hzt,
        fun hVz ↦ hwV (ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hVz⟩)⟩
  rw [← hm U V, ClopenUpperSet.mem_comap_iff, ClopenUpperSet.mem_himp_iff] at hx_himp
  exact hy'V (hx_himp y' hfxy' hy'U)

/-- A Heyting algebra homomorphism `f : HeytingHom H₁ H₂` is injective if and only if its spectral
pullback `HeytingSpectrum.comap f` is surjective. -/
theorem heytingHom_injective_iff_surjective_comap {H₁ H₂ : Type*} [HeytingAlgebra H₁]
    [HeytingAlgebra H₂] (f : HeytingHom H₁ H₂) :
    Function.Injective f ↔ Function.Surjective (HeytingSpectrum.comap f) :=
  (HeytingSpectrum.surjective_comap_iff_injective f).symm

/-- A Heyting algebra homomorphism `f : HeytingHom H₁ H₂` is injective if and only if its Priestley
spectral pullback `PriestleySpectrum.comap f` is surjective. -/
theorem heytingHom_injective_iff_surjective_priestleyComap {H₁ H₂ : Type*} [HeytingAlgebra H₁]
    [HeytingAlgebra H₂] (f : HeytingHom H₁ H₂) :
    Function.Injective f ↔
      Function.Surjective (PriestleySpectrum.comap (f : BoundedLatticeHom H₁ H₂)) := by
  rw [heytingHom_injective_iff_surjective_comap]
  let e₁ := equivPriestleySpectrum (A := H₁)
  let e₂ := equivPriestleySpectrum (A := H₂)
  refine ⟨fun h P ↦ ?_, fun h P ↦ ?_⟩
  · obtain ⟨Q, hQ⟩ := h (e₁.symm P)
    refine ⟨e₂ Q, PriestleySpectrum.ext fun a ↦ ?_⟩
    exact SetLike.ext_iff.mp hQ a
  · obtain ⟨Q, hQ⟩ := h (e₁ P)
    refine ⟨e₂.symm Q, HeytingSpectrum.ext fun a ↦ ?_⟩
    exact SetLike.ext_iff.mp hQ a

end EsakiaSpaceAndPMorphismFacts

end Papers.arxiv_2512_22042
