module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037 (v1),
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2508_19037.ModelCategories
public import Papers.arxiv_2508_19037.GCGWHSpaces

import TauCeti.Topology.Homotopy.SerreFibration.Basic

/-!
# Standard Model Structure Classes on `G`-CGWH Spaces and Weak Hausdorff Cones

This module formalizes the category structure on `G`-CGWH spaces with `G`-equivariant morphisms,
the standard weak equivalences, fibrations, and cofibrations (`[Swe, Prop. B.7]`), fibrancy of
all `G`-CGWH spaces, and weak-Hausdorff separation for unreduced topological cones over weak
Hausdorff bases (used in `MappingCylinderCofibrations.lean` to prove Proposition 3.4).

## Main declarations

- `Papers.arxiv_2508_19037.GCGWHHom`, `Papers.arxiv_2508_19037.instCategoryGCGWHObj`: category
  structure on `GCGWHObj.{u, u} G` with `G`-equivariant continuous morphisms.
- `Papers.arxiv_2508_19037.standardGWeakEquivalences`,
  `Papers.arxiv_2508_19037.standardGFibrations`,
  `Papers.arxiv_2508_19037.standardGCofibrations`,
  `Papers.arxiv_2508_19037.standardGFibrations_terminal_from`: weak equivalences (`f^H` is a
  weak homotopy equivalence for every closed subgroup `H ≤ G`), fibrations (`f^H` is a Serre
  fibration for every closed subgroup `H ≤ G`), cofibrations (`llp` against acyclic fibrations),
  and fibrancy of all `G`-CGWH objects.
- `Papers.arxiv_2508_19037.ConeSpace`, `Papers.arxiv_2508_19037.coneSliceHomeo`,
  `Papers.arxiv_2508_19037.instUWeakHausdorffSpaceConeSpace`: unreduced cone `ConeSpace A` and
  its `UWeakHausdorffSpace.{u}` structure when `A` is `u`-weak Hausdorff.
- `Papers.arxiv_2508_19037.mappingSpaceFunctor`,
  `Papers.arxiv_2508_19037.isClosedEmbedding_mappingSpaceFunctor_map`,
  `Papers.arxiv_2508_19037.mappingSpaceFunctor_map_mem_standardGWeakEquivalences_iff`,
  `Papers.arxiv_2508_19037.mappingSpaceFunctor_map_mem_standardGFibrations_iff`: CGWH mapping
  space functor `X ↦ cgwhMappingSpace K X` and its closed-embedding, standard weak-equivalence,
  and standard fibration characterization bridges.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Standard model structure definitions (`[Swe, Prop. B.7]`): `standardGWeakEquivalences`,
    `standardGFibrations`, `standardGCofibrations`, `standardGFibrations_terminal_from`.

## Formalization notes

None.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology
open scoped unitInterval Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. Category of `G`-CGWH Spaces and Standard Model Structure Classes -/

/-- Bundled `G`-equivariant continuous morphism in `GCGWHObj.{u, u} G`. -/
structure GCGWHHom {G : Type u} [Group G] [TopologicalSpace G] (X Y : GCGWHObj.{u, u} G) where
  /-- Underlying `G`-equivariant continuous map. -/
  hom : EquivariantMap G X Y

instance instCategoryGCGWHObj (G : Type u) [Group G] [TopologicalSpace G] :
    Category.{u, u + 1} (GCGWHObj.{u, u} G) where
  Hom X Y := GCGWHHom X Y
  id X :=
    GCGWHHom.mk
      { toContinuousMap := ContinuousMap.id X
        map_smul' := fun _ _ ↦ rfl }
  comp f g :=
    GCGWHHom.mk
      { toContinuousMap := g.hom.toContinuousMap.comp f.hom.toContinuousMap
        map_smul' := fun h x ↦ by
          change g.hom (f.hom (h • x)) = h • g.hom (f.hom x)
          rw [EquivariantMap.map_smul f.hom h x, EquivariantMap.map_smul g.hom h] }

/-- Constructor for morphisms in `GCGWHObj.{u, u} G` from an `EquivariantMap G X Y`. -/
@[expose]
def GCGWHHom.of {G : Type u} [Group G] [TopologicalSpace G] {X Y : GCGWHObj.{u, u} G}
    (f : EquivariantMap G X Y) : X ⟶ Y :=
  GCGWHHom.mk f

/-- Underlying `EquivariantMap G X Y` of a morphism `f : X ⟶ Y` in `GCGWHObj.{u, u} G`. -/
@[expose]
def GCGWHHom.toEquivariantMap {G : Type u} [Group G] [TopologicalSpace G] {X Y : GCGWHObj.{u, u} G}
    (f : X ⟶ Y) : EquivariantMap G X Y :=
  (f : GCGWHHom X Y).hom

@[ext]
lemma GCGWHHom.ext {G : Type u} [Group G] [TopologicalSpace G] {X Y : GCGWHObj.{u, u} G}
    {f g : X ⟶ Y}
    (h : ∀ x : X, GCGWHHom.toEquivariantMap f x = GCGWHHom.toEquivariantMap g x) :
    f = g := by
  change GCGWHHom.mk (GCGWHHom.toEquivariantMap f) = GCGWHHom.mk (GCGWHHom.toEquivariantMap g)
  congr 1
  exact EquivariantMap.ext h

/-- Forgetful functor from `GCGWHObj.{u, u} G` to `TopCat.{u}`. -/
@[expose]
def gcgwhForgetToTop (G : Type u) [Group G] [TopologicalSpace G] :
    GCGWHObj.{u, u} G ⥤ TopCat.{u} where
  obj X := TopCat.of X
  map f := TopCat.ofHom (GCGWHHom.toEquivariantMap f).toContinuousMap
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

/-- `H`-fixed point functor `X ↦ X^H` from `GCGWHObj.{u, u} G` to `TopCat.{u}`. -/
@[expose]
def gcgwhFixedPointFunctor {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    GCGWHObj.{u, u} G ⥤ TopCat.{u} where
  obj X := TopCat.of (MulAction.fixedPoints H X)
  map f := TopCat.ofHom ((GCGWHHom.toEquivariantMap f).fixedPointMap H)
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

/-- Standard weak equivalences of `G`-CGWH spaces (`[Swe, Prop. B.7]`): `G`-equivariant maps
`f : X ⟶ Y` such that `f^H : X^H → Y^H` is a weak homotopy equivalence for every closed subgroup
`H ≤ G`. -/
@[expose]
def standardGWeakEquivalences (G : Type u) [Group G] [TopologicalSpace G] :
    MorphismProperty (GCGWHObj.{u, u} G) :=
  fun {_ _} f ↦ ∀ (H : Subgroup G), IsClosed (H : Set G) →
    ((GCGWHHom.toEquivariantMap f).fixedPointMap H).IsWeakHomotopyEquivalence

/-- Standard fibrations of `G`-CGWH spaces (`[Swe, Prop. B.7]`): `G`-equivariant maps `f : X ⟶ Y`
such that `f^H : X^H → Y^H` is a Serre fibration for every closed subgroup `H ≤ G`. -/
@[expose]
def standardGFibrations (G : Type u) [Group G] [TopologicalSpace G] :
    MorphismProperty (GCGWHObj.{u, u} G) :=
  fun {_ _} f ↦ ∀ (H : Subgroup G), IsClosed (H : Set G) →
    TauCeti.TopCat.serreFibrations.{u}
      (TopCat.ofHom ((GCGWHHom.toEquivariantMap f).fixedPointMap H))

/-- Standard cofibrations of `G`-CGWH spaces (`[Swe, Prop. B.7]`): morphisms having the left
lifting property with respect to all standard acyclic fibrations. -/
@[expose]
def standardGCofibrations (G : Type u) [Group G] [TopologicalSpace G] :
    MorphismProperty (GCGWHObj.{u, u} G) :=
  (standardGFibrations G ⊓ standardGWeakEquivalences G).llp

/-- Every `G`-CGWH space is fibrant in the standard model structure: the unique morphism to any
terminal `G`-CGWH space belongs to `standardGFibrations G`. -/
theorem standardGFibrations_terminal_from {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
    (X T : GCGWHObj.{u, u} G) (hT : IsTerminal T) (f : X ⟶ T) :
    standardGFibrations G f := by
  intro H _
  have hCG_G : UCompactlyGeneratedSpace.{u} G :=
    uCompactlyGeneratedSpace_of_isClosed fun s hs ↦ by
      simpa using hs (CompHaus.of.{u} G) (ContinuousMap.id G)
  have hUCG_G : UCGWHSpace.{u} G := ⟨⟩
  have hsub : Subsingleton T := by
    refine ⟨fun t₁ t₂ ↦ ?_⟩
    let GObj : GCGWHObj.{u, u} G := GCGWHObj.of G
    let m₁ : GObj ⟶ T :=
      GCGWHHom.of
        { toContinuousMap := ⟨fun g : G ↦ g • t₁, continuous_id.smul continuous_const⟩
          map_smul' := fun g₁ g₂ ↦ mul_smul g₁ g₂ t₁ }
    let m₂ : GObj ⟶ T :=
      GCGWHHom.of
        { toContinuousMap := ⟨fun g : G ↦ g • t₂, continuous_id.smul continuous_const⟩
          map_smul' := fun g₁ g₂ ↦ mul_smul g₁ g₂ t₂ }
    have heq : m₁ = m₂ := hT.hom_ext m₁ m₂
    have h1 := DFunLike.congr_fun
      (congrArg (fun u : GObj ⟶ T ↦ (GCGWHHom.toEquivariantMap u).toContinuousMap) heq) 1
    simp only [m₁, m₂, GCGWHHom.of, GCGWHHom.toEquivariantMap, ContinuousMap.coe_mk, one_smul] at h1
    exact h1
  have hsubH : Subsingleton (MulAction.fixedPoints H T) :=
    ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  rw [TauCeti.TopCat.mem_serreFibrations_iff_hasLiftingProperty]
  intro n
  refine ⟨fun {p q} _ ↦ ?_⟩
  refine ⟨⟨{
    l := TopCat.ofHom
      ⟨fun x ↦ p x.1, p.hom.continuous.comp continuous_fst⟩
    fac_left := by
      ext x
      rfl
    fac_right := by
      ext x
      exact Subsingleton.elim _ _ }⟩⟩

/-! ### 2. Unreduced Cone and Weak Hausdorff Separation Helper -/

section ConeHelper

/-- Equivalence relation collapsing `A × {1}` to a single apex in `A × I`. -/
@[expose]
def coneRel (A : Type u) : (A × I) → (A × I) → Prop :=
  fun p₁ p₂ ↦ p₁ = p₂ ∨ (p₁.2 = 1 ∧ p₂.2 = 1)

/-- Setoid defining the unreduced topological cone `ConeSpace A`. -/
@[expose]
def coneSetoid (A : Type u) : Setoid (A × I) where
  r := coneRel A
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro _ _ (rfl | ⟨h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩
      trans := by
        rintro _ _ _ (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩ }

/-- Unreduced topological cone `(A × I) ⧸ (A × {1})`. -/
@[expose]
def ConeSpace (A : Type u) : Type u :=
  Quotient (coneSetoid A)

instance instTopologicalSpaceConeSpace (A : Type u) [TopologicalSpace A] :
    TopologicalSpace (ConeSpace A) :=
  instTopologicalSpaceQuotient

/-- Canonical quotient map `A × I → ConeSpace A`. -/
@[expose]
def coneMk {A : Type u} (p : A × I) : ConeSpace A :=
  Quotient.mk (coneSetoid A) p

/-- Apex `[a, 1]` of `ConeSpace A`. -/
@[expose]
def coneApex (A : Type u) (a : A) : ConeSpace A :=
  coneMk (a, 1)

lemma coneApex_eq (A : Type u) (a₁ a₂ : A) :
    coneApex A a₁ = coneApex A a₂ :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

lemma coneMk_eq_iff {A : Type u} (p₁ p₂ : A × I) :
    coneMk p₁ = coneMk p₂ ↔ p₁ = p₂ ∨ (p₁.2 = 1 ∧ p₂.2 = 1) :=
  Quotient.eq

/-- For `r < 1`, the quotient projection embeds `A × [0, r]` homeomorphically onto its image in
`ConeSpace A`. -/
@[expose]
noncomputable def coneSliceHomeo {A : Type u} [TopologicalSpace A] (r : I) (hr : r < 1) :
    A × Set.Iic r ≃ₜ (coneMk '' ((Set.univ : Set A) ×ˢ Set.Iic r) : Set (ConeSpace A)) := by
  let g : A × Set.Iic r → coneMk '' ((Set.univ : Set A) ×ˢ Set.Iic r) :=
    fun p ↦ ⟨coneMk (p.1, p.2.1), ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩, rfl⟩⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun y ↦ ?_⟩
    · have heq := congrArg Subtype.val h
      have hne : (p₁.1, p₁.2.1).2 ≠ 1 := ne_of_lt (lt_of_le_of_lt p₁.2.2 hr)
      rcases (coneMk_eq_iff _ _).mp heq with hp | ⟨h1, _⟩
      · simp only [Prod.mk.injEq] at hp
        exact Prod.ext hp.1 (Subtype.ext hp.2)
      · exact absurd h1 hne
    · obtain ⟨⟨a, t⟩, ⟨_, ht⟩, hy⟩ := y.2
      exact ⟨⟨a, ⟨t, ht⟩⟩, Subtype.ext hy⟩
  have hq_cone : Topology.IsQuotientMap (coneMk : A × I → ConeSpace A) :=
    isQuotientMap_quotient_mk'
  have hg_closed : IsClosedMap g := by
    intro F hF
    have hpre : coneMk ⁻¹' (Subtype.val '' (g '' F)) =
        (fun p : A × Set.Iic r ↦ (p.1, p.2.1)) '' F := by
      ext ⟨a, t⟩
      simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨⟨a', t'⟩, ⟨_, ht'⟩, hq⟩, ⟨p, hpF, hpg⟩, rfl⟩
        have hp_eq : coneMk (p.1, p.2.1) = coneMk (a, t) := congrArg Subtype.val hpg
        have hne : (p.1, p.2.1).2 ≠ 1 := ne_of_lt (lt_of_le_of_lt p.2.2 hr)
        rcases (coneMk_eq_iff _ _).mp hp_eq with heq | ⟨h1, _⟩
        · exact ⟨p, hpF, heq⟩
        · exact absurd h1 hne
      · rintro ⟨p, hpF, hp_eq⟩
        exact ⟨coneMk (p.1, p.2.1), ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩, rfl⟩,
          ⟨p, hpF, rfl⟩, congrArg coneMk hp_eq⟩
    have hemb : Topology.IsClosedEmbedding (fun p : A × Set.Iic r ↦ (p.1, p.2.1)) :=
      Topology.IsClosedEmbedding.id.prodMap isClosed_Iic.isClosedEmbedding_subtypeVal
    have hcl_amb : IsClosed (Subtype.val '' (g '' F)) := by
      rw [← hq_cone.isClosed_preimage, hpre]
      exact hemb.isClosedMap F hF
    rw [← Set.preimage_image_eq (g '' F) Subtype.val_injective]
    exact hcl_amb.preimage continuous_subtype_val
  have hg_cont : Continuous g :=
    (continuous_quotient_mk'.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hg_cont hg_bij.1 hg_closed).toHomeomorphOfSurjective hg_bij.2

/-- The unreduced cone `ConeSpace A` over a `u`-weak Hausdorff space `A` is `u`-weak Hausdorff. -/
instance instUWeakHausdorffSpaceConeSpace (A : Type u) [TopologicalSpace A]
    [UWeakHausdorffSpace.{u} A] : UWeakHausdorffSpace.{u} (ConeSpace A) where
  isClosed_range K f := by
    have hq_cone : Topology.IsQuotientMap (coneMk : A × I → ConeSpace A) :=
      isQuotientMap_quotient_mk'
    rw [← hq_cone.isClosed_preimage, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨a, t⟩ hat
    have hnot : coneMk (a, t) ∉ Set.range f := hat
    let cut (n : ℕ) : I :=
      ⟨1 - 1 / (n + 2 : ℝ),
        by
          have hn : (0 : ℝ) < n + 2 := by positivity
          have hle : 1 / (n + 2 : ℝ) ≤ 1 := by
            rw [div_le_one hn]
            linarith
          linarith,
        by
          have hn : (0 : ℝ) < n + 2 := by positivity
          have hpos : 0 < 1 / (n + 2 : ℝ) := div_pos zero_lt_one hn
          linarith⟩
    have hcut_lt : ∀ n : ℕ, cut n < 1 := fun n ↦ by
      change (1 - 1 / (n + 2 : ℝ)) < 1
      have hn : (0 : ℝ) < n + 2 := by positivity
      linarith [div_pos zero_lt_one hn]
    have hcut_mono : Monotone cut := fun m n hmn ↦ by
      change (1 - 1 / (m + 2 : ℝ)) ≤ (1 - 1 / (n + 2 : ℝ))
      have hm : (0 : ℝ) < m + 2 := by positivity
      have hle : (m + 2 : ℝ) ≤ n + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      linarith [div_le_div_of_nonneg_left zero_le_one hm hle]
    by_cases ht1 : t = 1
    · subst ht1
      let U (n : ℕ) : Set (ConeSpace A) := coneMk '' ((Set.univ : Set A) ×ˢ Set.Iio (cut n))
      have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
        rw [← hq_cone.isOpen_preimage]
        have hpre : coneMk ⁻¹' (U n) = (Set.univ : Set A) ×ˢ Set.Iio (cut n) := by
          ext ⟨a', t'⟩
          simp only [U, Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
            coneMk_eq_iff]
          constructor
          · rintro ⟨⟨a'', t''⟩, ht'', heq | ⟨h1, _⟩⟩
            · cases heq
              exact ht''
            · exact absurd h1 (ne_of_lt (lt_trans ht'' (hcut_lt n)))
          · intro ht'
            exact ⟨(a', t'), ht', Or.inl rfl⟩
        rw [hpre]
        exact isOpen_univ.prod isOpen_Iio
      have hcov : Set.range f ⊆ ⋃ n : ℕ, U n := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨⟨a', t'⟩, (hk : coneMk (a', t') = f k)⟩ := Quotient.exists_rep (f k)
        have ht'_ne : t' ≠ 1 := fun h1 ↦ by
          apply hnot
          refine ⟨k, hk.symm.trans ?_⟩
          rw [h1]
          exact (Quotient.sound (Or.inr ⟨rfl, rfl⟩) : coneMk (a', (1 : I)) = coneMk (a, (1 : I)))
        have ht'_lt : (t' : ℝ) < 1 := lt_of_le_of_ne t'.2.2 (Subtype.coe_ne_coe.mpr ht'_ne)
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (t' : ℝ)))
        refine Set.mem_iUnion.mpr ⟨n, ⟨a', t'⟩, ⟨trivial, ?_⟩, hk⟩
        change (t' : ℝ) < 1 - 1 / (n + 2 : ℝ)
        have hpos : 0 < 1 - (t' : ℝ) := sub_pos.mpr ht'_lt
        have hn2 : 1 / (1 - (t' : ℝ)) < (n + 2 : ℝ) :=
          lt_trans hn (by exact_mod_cast Nat.lt_add_of_pos_right (by omega))
        have hdiv : 1 / (n + 2 : ℝ) < 1 - (t' : ℝ) := by
          rw [div_lt_comm₀ (by positivity) hpos]
          exact hn2
        linarith
      obtain ⟨s, hs⟩ := (isCompact_range f.continuous).elim_finite_subcover U hU_open hcov
      let N := s.sup id
      have hsubN : Set.range f ⊆ coneMk '' ((Set.univ : Set A) ×ˢ Set.Iic (cut N)) := by
        intro y hy
        obtain ⟨n, hns, hyU⟩ := Set.mem_iUnion₂.mp (hs hy)
        obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hyU
        exact ⟨p, ⟨trivial, le_trans (le_of_lt hp) (hcut_mono (Finset.le_sup (f := id) hns))⟩, rfl⟩
      let e := coneSliceHomeo (A := A) (cut N) (hcut_lt N)
      let lift : C(K, A × I) :=
        ⟨fun k ↦
          let q := e.symm ⟨f k, hsubN ⟨k, rfl⟩⟩
          (q.1, q.2.1),
         (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).comp
           (e.symm.continuous.comp (f.continuous.subtype_mk fun k ↦ hsubN ⟨k, rfl⟩))⟩
      have hlift_eq : ∀ k : K, coneMk (lift k) = f k := fun k ↦
        congrArg Subtype.val (e.apply_symm_apply ⟨f k, hsubN ⟨k, rfl⟩⟩)
      have hF_eq : coneMk ⁻¹' Set.range f = Set.range lift := by
        ext p
        simp only [Set.mem_preimage, Set.mem_range]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hk' : coneMk (lift k) = coneMk p := (hlift_eq k).trans hk
          have hne : (lift k).2 ≠ 1 := by
            let q := e.symm ⟨f k, hsubN ⟨k, rfl⟩⟩
            exact ne_of_lt (lt_of_le_of_lt q.2.2 (hcut_lt N))
          rcases (coneMk_eq_iff _ _).mp hk' with heq | ⟨h1, _⟩
          · exact heq
          · exact absurd h1 hne
        · rintro ⟨k, rfl⟩
          exact ⟨k, (hlift_eq k).symm⟩
      have hcl : IsClosed (coneMk ⁻¹' Set.range f) := by
        rw [hF_eq]
        exact UWeakHausdorffSpace.isClosed_range K lift
      exact hcl.isOpen_compl.mem_nhds hat
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.mpr ht1)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (t : ℝ)))
      have ht_cut : t < cut n := by
        change (t : ℝ) < 1 - 1 / (n + 2 : ℝ)
        have hpos : 0 < 1 - (t : ℝ) := sub_pos.mpr ht_lt
        have hn2 : 1 / (1 - (t : ℝ)) < (n + 2 : ℝ) :=
          lt_trans hn (by exact_mod_cast Nat.lt_add_of_pos_right (by omega))
        have hdiv : 1 / (n + 2 : ℝ) < 1 - (t : ℝ) := by
          rw [div_lt_comm₀ (by positivity) hpos]
          exact hn2
        linarith
      let J := Set.Iic (cut n)
      have hJ_cl : IsClosed (coneMk '' ((Set.univ : Set A) ×ˢ J)) := by
        rw [← hq_cone.isClosed_preimage]
        have hpre :
            coneMk ⁻¹' (coneMk '' ((Set.univ : Set A) ×ˢ J)) = (Set.univ : Set A) ×ˢ J := by
          ext ⟨a', t'⟩
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
            coneMk_eq_iff]
          constructor
          · rintro ⟨⟨a'', t''⟩, ht'', heq | ⟨h1, _⟩⟩
            · cases heq
              exact ht''
            · exact absurd h1 (ne_of_lt (lt_of_le_of_lt ht'' (hcut_lt n)))
          · intro ht'
            exact ⟨(a', t'), ht', Or.inl rfl⟩
        rw [hpre]
        exact isClosed_univ.prod isClosed_Iic
      have : CompactSpace (f ⁻¹' (coneMk '' ((Set.univ : Set A) ×ˢ J))) :=
        isCompact_iff_compactSpace.mp (hJ_cl.preimage f.continuous).isCompact
      let Kn : CompHaus.{u} :=
        CompHaus.of (f ⁻¹' (coneMk '' ((Set.univ : Set A) ×ˢ J)))
      let e := coneSliceHomeo (A := A) (cut n) (hcut_lt n)
      let lift : C(Kn, A × I) :=
        ⟨fun k ↦
          let q := e.symm ⟨f k.1, k.2⟩
          (q.1, q.2.1),
         (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).comp
           (e.symm.continuous.comp
             ((f.continuous.comp continuous_subtype_val).subtype_mk fun k ↦ k.2))⟩
      have hlift_eq : ∀ k : Kn, coneMk (lift k) = f k.1 := fun k ↦
        congrArg Subtype.val (e.apply_symm_apply ⟨f k.1, k.2⟩)
      have hcl_lift : IsClosed (Set.range lift) := UWeakHausdorffSpace.isClosed_range Kn lift
      have hnot_lift : (a, t) ∉ Set.range lift := by
        rintro ⟨k, hk⟩
        exact hnot ⟨k.1, (hlift_eq k).symm.trans (congrArg coneMk hk)⟩
      refine Filter.mem_of_superset
        ((hcl_lift.isOpen_compl.inter (isOpen_univ.prod isOpen_Iio)).mem_nhds
          ⟨hnot_lift, trivial, ht_cut⟩) ?_
      rintro ⟨a', t'⟩ ⟨hnot', _, ht'⟩ ⟨k, hk⟩
      have hk_mem : k ∈ f ⁻¹' (coneMk '' ((Set.univ : Set A) ×ˢ J)) := by
        change f k ∈ coneMk '' ((Set.univ : Set A) ×ˢ J)
        rw [hk]
        exact ⟨(a', t'), ⟨trivial, le_of_lt ht'⟩, rfl⟩
      have hmk_eq : coneMk (lift ⟨k, hk_mem⟩) = coneMk (a', t') :=
        (hlift_eq ⟨k, hk_mem⟩).trans hk
      have hne : (a', t').2 ≠ 1 := ne_of_lt (lt_trans ht' (hcut_lt n))
      rcases (coneMk_eq_iff _ _).mp hmk_eq with heq | ⟨_, h2⟩
      · exact hnot' ⟨⟨k, hk_mem⟩, heq⟩
      · exact absurd h2 hne

end ConeHelper

/-! ### 3. CGWH Mapping Space Functor and Preservation Bridges -/

section MappingSpaceFunctor

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- Functor `X ↦ cgwhMappingSpace K X` on `GCGWHObj.{u, u} G` for a compact Hausdorff `G`-space
`K`, sending a morphism `f : X ⟶ Y` to post-composition
`cgwhMappingSpacePostcomp K (GCGWHHom.toEquivariantMap f)`. -/
@[expose]
def mappingSpaceFunctor (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K] :
    GCGWHObj.{u, u} G ⥤ GCGWHObj.{u, u} G where
  obj X := cgwhMappingSpace K X
  map f := GCGWHHom.of (cgwhMappingSpacePostcomp K (GCGWHHom.toEquivariantMap f))
  map_id X := by
    apply GCGWHHom.ext
    intro φ
    apply (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X))).injective
    ext k
    rfl
  map_comp f g := by
    apply GCGWHHom.ext
    intro φ
    apply (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, _))).injective
    ext k
    rfl

/-- Object action of `mappingSpaceFunctor K`. -/
@[simp]
theorem mappingSpaceFunctor_obj (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K] (X : GCGWHObj.{u, u} G) :
    (mappingSpaceFunctor K).obj X = cgwhMappingSpace K X :=
  rfl

/-- Morphism action of `mappingSpaceFunctor K`. -/
@[simp]
theorem mappingSpaceFunctor_map (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K] {X Y : GCGWHObj.{u, u} G} (f : X ⟶ Y) :
    (mappingSpaceFunctor K).map f =
      GCGWHHom.of (cgwhMappingSpacePostcomp K (GCGWHHom.toEquivariantMap f)) :=
  rfl

/-- Pointwise evaluation of `(mappingSpaceFunctor K).map f` via `WithGeneratedByTopology.equiv`. -/
theorem equiv_mappingSpaceFunctor_map_apply {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MulAction G K] [ContinuousSMul G K] {X Y : GCGWHObj.{u, u} G} (f : X ⟶ Y)
    (φ : cgwhMappingSpace K X) :
    WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, Y))
        (GCGWHHom.toEquivariantMap ((mappingSpaceFunctor K).map f) φ) =
      (GCGWHHom.toEquivariantMap f).toContinuousMap.comp
        (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) φ) :=
  rfl

/-- `mappingSpaceFunctor K` preserves closed embeddings of `G`-CGWH spaces. -/
theorem isClosedEmbedding_mappingSpaceFunctor_map (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding (GCGWHHom.toEquivariantMap f)) :
    Topology.IsClosedEmbedding (GCGWHHom.toEquivariantMap ((mappingSpaceFunctor K).map f)) :=
  isClosedEmbedding_cgwhMappingSpacePostcomp K (GCGWHHom.toEquivariantMap f) hf

/-- `(mappingSpaceFunctor K).map f` is a standard `G`-weak equivalence if and only if
post-composition on `H`-equivariant mapping spaces is a weak homotopy equivalence for every closed
subgroup `H ≤ G`. -/
theorem mappingSpaceFunctor_map_mem_standardGWeakEquivalences_iff (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : X ⟶ Y) :
    standardGWeakEquivalences G ((mappingSpaceFunctor K).map f) ↔
      ∀ (H : Subgroup G), IsClosed (H : Set G) →
        (equivariantMapPostcomp (K := K) H
          (GCGWHHom.toEquivariantMap f)).IsWeakHomotopyEquivalence := by
  refine forall_congr' fun H ↦ imp_congr_right fun _ ↦ ?_
  exact isWeakHomotopyEquivalence_fixedPoints_cgwhMappingSpacePostcomp_iff K
    (GCGWHHom.toEquivariantMap f) H

/-- `(mappingSpaceFunctor K).map p` is a standard `G`-fibration if and only if post-composition on
`H`-equivariant mapping spaces is a Serre fibration for every closed subgroup `H ≤ G`. -/
theorem mappingSpaceFunctor_map_mem_standardGFibrations_iff (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (p : X ⟶ Y) :
    standardGFibrations G ((mappingSpaceFunctor K).map p) ↔
      ∀ (H : Subgroup G), IsClosed (H : Set G) →
        TauCeti.TopCat.serreFibrations
          (TopCat.ofHom (equivariantMapPostcomp (K := K) H (GCGWHHom.toEquivariantMap p))) := by
  refine forall_congr' fun H ↦ imp_congr_right fun _ ↦ ?_
  exact serreFibrations_fixedPoints_cgwhMappingSpacePostcomp_iff K
    (GCGWHHom.toEquivariantMap p) H

end MappingSpaceFunctor

end Papers.arxiv_2508_19037
