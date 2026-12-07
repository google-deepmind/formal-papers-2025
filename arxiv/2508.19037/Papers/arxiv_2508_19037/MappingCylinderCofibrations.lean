module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037,
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19037.MappingCylinder

/-!
# Equivariant Mapping Path Fibrations and Proposition 3.4

This module constructs the equivariant mapping path space `pathCylObj i` over the weak-Hausdorff
mapping cylinder `WHCyl i` (from `MappingCylinder.lean`), proves that the endpoint evaluation map
`pathCylProj i : pathCylObj i ⟶ B` is a standard acyclic fibration
(`standardGFibrations G ⊓ standardGWeakEquivalences G`), and deduces **Proposition 3.4** of
`arXiv:2508.19037`: every cofibration in the standard model structure on `G`-CGWH spaces
(`[Swe, Prop. B.7]`) is a closed `G`-inclusion (`Topology.IsClosedEmbedding i`).

## Main declarations

- `Papers.arxiv_2508_19037.pathCylObj`, `Papers.arxiv_2508_19037.pathCylProj`: equivariant
  mapping path space and endpoint fibration.
- `Papers.arxiv_2508_19037.pathCylProj_mem_standardGWeakEquivalences`,
  `Papers.arxiv_2508_19037.pathCylProj_mem_standardGFibrations`: standard weak-equivalence and
  Serre-fibration properties of `pathCylProj i`.
- `Papers.arxiv_2508_19037.isClosedEmbedding_of_standardGCofibrations`: Proposition 3.4.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Proposition 3.4: `isClosedEmbedding_of_standardGCofibrations`.

## Formalization Notes

None.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology
open scoped unitInterval Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

section MappingPathSpace

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `u`-compactly generated path space `WithGeneratedByTopology _ C(I, B)`. -/
@[expose]
def PathSpaceI (B : Type u) [TopologicalSpace B] : Type u :=
  WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) C(I, B)

instance instTopologicalSpacePathSpaceI (B : Type u) [TopologicalSpace B] :
    TopologicalSpace (PathSpaceI B) :=
  inferInstanceAs (TopologicalSpace (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) C(I, B)))

instance instUWeakHausdorffSpacePathSpaceI (B : Type u) [TopologicalSpace B]
    [UWeakHausdorffSpace.{u} B] : UWeakHausdorffSpace.{u} (PathSpaceI B) := by
  change UWeakHausdorffSpace.{u} (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) C(I, B))
  rw [uWeakHausdorffSpace_withGeneratedByTopology_iff_isClosed_eq]
  intro K f g
  have heq : {k : K | f k = g k} = ⋂ t : I, {k : K | f k t = g k t} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ContinuousMap.ext_iff]
  rw [heq]
  refine isClosed_iInter fun t ↦ ?_
  have hB : UWeakHausdorffSpace.{u} (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) B) :=
    UWeakHausdorffSpace.instUWeakHausdorffSpaceWithGeneratedByTopology
  let ft : C(K, B) := ⟨fun k : K ↦ f k t, (continuous_eval_const t).comp f.continuous⟩
  let gt : C(K, B) := ⟨fun k : K ↦ g k t, (continuous_eval_const t).comp g.continuous⟩
  exact (uWeakHausdorffSpace_withGeneratedByTopology_iff_isClosed_eq (Y := B)).mp hB K ft gt

instance instUCompactlyGeneratedSpacePathSpaceI (B : Type u) [TopologicalSpace B] :
    UCompactlyGeneratedSpace.{u} (PathSpaceI B) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u}
    (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) C(I, B)))

instance instUCGWHSpacePathSpaceI (B : Type u) [TopologicalSpace B]
    [UWeakHausdorffSpace.{u} B] : UCGWHSpace.{u} (PathSpaceI B) :=
  ⟨⟩

/-- Unwrap an element of `PathSpaceI B` as a continuous path `C(I, B)`. -/
@[expose]
def pathSpaceIVal {B : Type u} [TopologicalSpace B] (γ : PathSpaceI B) : C(I, B) :=
  WithGeneratedByTopology.equiv γ

/-- Wrap a continuous path `C(I, B)` in `PathSpaceI B`. -/
@[expose]
def mkPathSpaceI {B : Type u} [TopologicalSpace B] (γ : C(I, B)) : PathSpaceI B :=
  WithGeneratedByTopology.equiv.symm γ

lemma continuous_pathSpaceIVal {B : Type u} [TopologicalSpace B] :
    Continuous (pathSpaceIVal (B := B)) :=
  WithGeneratedByTopology.continuous_equiv

lemma continuous_mkPathSpaceI_of_compHaus {B : Type u} [TopologicalSpace B]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : C(K, C(I, B))) :
    Continuous (fun k : K ↦ mkPathSpaceI (f k)) := by
  let L : CompHaus.{u} := CompHaus.of K
  let f' : C(L, C(I, B)) := f
  let gGen : C(L, PathSpaceI B) := f'.toGeneratedBy (fun M : CompHaus.{u} ↦ M)
  have hcomp : (fun k : K ↦ mkPathSpaceI (f k)) = fun k : K ↦ gGen (k : L) := by
    ext k
    change WithGeneratedByTopology.equiv.symm (f' (k : L)) =
      f'.toGeneratedBy (fun M : CompHaus.{u} ↦ M) (k : L)
    apply (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M) (Y := C(I, B))).injective
    rw [WithGeneratedByTopology.equiv.apply_symm_apply, ContinuousMap.toGeneratedBy_apply]
    rfl
  rw [hcomp]
  exact gGen.continuous

lemma continuous_mkPathSpaceI {Z : Type*} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    {B : Type u} [TopologicalSpace B] (f : C(Z, C(I, B))) :
    Continuous (fun z : Z ↦ mkPathSpaceI (f z)) := by
  rw [Topology.IsGeneratedBy.continuous_iff (X := fun K : CompHaus.{u} ↦ K)]
  intro K φ
  exact continuous_mkPathSpaceI_of_compHaus (f.comp φ)

instance instMulActionPathSpaceI (B : Type u) [TopologicalSpace B]
    [MulAction G B] [ContinuousSMul G B] :
    MulAction G (PathSpaceI B) where
  smul g γ :=
    mkPathSpaceI
      ⟨fun t : I ↦ g • pathSpaceIVal γ t,
       (continuous_const_smul g).comp (pathSpaceIVal γ).continuous⟩
  one_smul γ := by
    apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (Y := C(I, B))).injective
    ext t
    exact one_smul G (pathSpaceIVal γ t)
  mul_smul g₁ g₂ γ := by
    apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (Y := C(I, B))).injective
    ext t
    exact mul_smul g₁ g₂ (pathSpaceIVal γ t)

instance instContinuousSMulPathSpaceI [CompactSpace G] [T2Space G]
    (B : Type u) [TopologicalSpace B]
    [MulAction G B] [ContinuousSMul G B] :
    ContinuousSMul G (PathSpaceI B) where
  continuous_smul := by
    have _ : UCompactlyGeneratedSpace.{u} (G × PathSpaceI B) :=
      Topology.uCompactlyGeneratedSpace_prod_of_compactSpace_left.{u, u} G
    rw [Topology.IsGeneratedBy.continuous_iff (X := fun K : CompHaus.{u} ↦ K)]
    intro K φ
    have hcont : Continuous (fun p : K × I ↦ (φ p.1).1 • pathSpaceIVal (φ p.1).2 p.2) := by
      have _ := continuous_pathSpaceIVal (B := B)
      fun_prop
    exact continuous_mkPathSpaceI_of_compHaus (ContinuousMap.curry ⟨_, hcont⟩)

/-- Ambient `u`-CGWH product space `k(WHCylCarrier i × PathSpaceI B)`. -/
@[expose]
noncomputable def PathCylAmbient
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) : Type u :=
  WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (WHCylCarrier i × PathSpaceI B)

noncomputable instance instTopologicalSpacePathCylAmbient
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    TopologicalSpace (PathCylAmbient i) :=
  inferInstanceAs (TopologicalSpace
    (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (WHCylCarrier i × PathSpaceI B)))

noncomputable instance instUCGWHSpacePathCylAmbient
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UCGWHSpace.{u} (PathCylAmbient i) := by
  have _ : UCGWHSpace.{u} B := inferInstanceAs (UCGWHSpace.{u} B.carrier)
  exact UCGWHSpace.instUCGWHSpaceWithGeneratedByTopology

noncomputable instance instUCompactlyGeneratedSpacePathCylAmbient
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UCompactlyGeneratedSpace.{u} (PathCylAmbient i) :=
  (instUCGWHSpacePathCylAmbient i).toUCompactlyGeneratedSpace

noncomputable instance instUWeakHausdorffSpacePathCylAmbient
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UWeakHausdorffSpace.{u} (PathCylAmbient i) :=
  (instUCGWHSpacePathCylAmbient i).toUWeakHausdorffSpace

/-- Mapping path space carrier `{(w, γ) : PathCylAmbient i | cylRetr i w = γ 0}`. -/
@[expose]
noncomputable def PathCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) : Type u :=
  { p : PathCylAmbient i //
      GCGWHHom.toEquivariantMap (cylRetr i) (WithGeneratedByTopology.equiv p).1 =
        pathSpaceIVal (WithGeneratedByTopology.equiv p).2 0 }

noncomputable instance instTopologicalSpacePathCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    TopologicalSpace (PathCylCarrier i) :=
  instTopologicalSpaceSubtype

lemma isClosed_pathCylSet [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    IsClosed { p : PathCylAmbient i |
      GCGWHHom.toEquivariantMap (cylRetr i) (WithGeneratedByTopology.equiv p).1 =
        pathSpaceIVal (WithGeneratedByTopology.equiv p).2 0 } := by
  have _ : UCGWHSpace.{u} B := inferInstanceAs (UCGWHSpace.{u} B.carrier)
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  refine UCompactlyGeneratedSpace.isClosed fun K f ↦ ?_
  let f₁ : K → B := fun k ↦
    GCGWHHom.toEquivariantMap (cylRetr i) (WithGeneratedByTopology.equiv (f k)).1
  let f₂ : K → B := fun k ↦
    pathSpaceIVal (WithGeneratedByTopology.equiv (f k)).2 0
  have hf₁ : Continuous f₁ :=
    (GCGWHHom.toEquivariantMap (cylRetr i)).toContinuousMap.continuous.comp
      (continuous_fst.comp (hev.comp f.continuous))
  have hf₂ : Continuous f₂ :=
    (continuous_eval_const 0).comp
      (continuous_pathSpaceIVal.comp (continuous_snd.comp (hev.comp f.continuous)))
  let pairMap : K ⊕ K → B := Sum.elim f₁ f₂
  have : T2Space (Set.range pairMap) :=
    UWeakHausdorffSpace.t2Space_range (continuous_sum_dom.mpr ⟨hf₁, hf₂⟩)
  let g₁ : K → Set.range pairMap := fun k ↦ ⟨f₁ k, ⟨Sum.inl k, rfl⟩⟩
  let g₂ : K → Set.range pairMap := fun k ↦ ⟨f₂ k, ⟨Sum.inr k, rfl⟩⟩
  have heq : f ⁻¹' { p : PathCylAmbient i |
      GCGWHHom.toEquivariantMap (cylRetr i) (WithGeneratedByTopology.equiv p).1 =
        pathSpaceIVal (WithGeneratedByTopology.equiv p).2 0 } = { k : K | g₁ k = g₂ k } := by
    ext k
    simp [g₁, g₂, f₁, f₂, Subtype.ext_iff]
  rw [heq]
  exact isClosed_eq (hf₁.subtype_mk _) (hf₂.subtype_mk _)

noncomputable instance instUCompactlyGeneratedSpacePathCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UCompactlyGeneratedSpace.{u} (PathCylCarrier i) :=
  (isClosed_pathCylSet i).uCompactlyGeneratedSpace

noncomputable instance instUWeakHausdorffSpacePathCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UWeakHausdorffSpace.{u} (PathCylCarrier i) where
  isClosed_range K f := by
    let f' : C(K, PathCylAmbient i) :=
      ⟨fun k ↦ (f k).1, continuous_subtype_val.comp f.continuous⟩
    have heq : Set.range f = Subtype.val ⁻¹' Set.range f' := by
      ext p
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
    rw [heq]
    exact (UWeakHausdorffSpace.isClosed_range K f').preimage continuous_subtype_val

noncomputable instance instUCGWHSpacePathCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    UCGWHSpace.{u} (PathCylCarrier i) :=
  ⟨⟩

/-- First component `w : WHCylCarrier i` of a point in `PathCylCarrier i`. -/
@[expose]
noncomputable def pathCylBase [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} {i : A ⟶ B} (p : PathCylCarrier i) : WHCylCarrier i :=
  (WithGeneratedByTopology.equiv p.1).1

/-- Path component `γ : C(I, B)` of a point in `PathCylCarrier i`. -/
@[expose]
noncomputable def pathCylPath [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} {i : A ⟶ B} (p : PathCylCarrier i) : C(I, B) :=
  pathSpaceIVal (WithGeneratedByTopology.equiv p.1).2

lemma pathCyl_cond [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} {i : A ⟶ B} (p : PathCylCarrier i) :
    GCGWHHom.toEquivariantMap (cylRetr i) (pathCylBase p) = pathCylPath p 0 :=
  p.2

/-- Constructor for `PathCylCarrier i` from `w : WHCylCarrier i` and `γ : C(I, B)`. -/
@[expose]
noncomputable def mkPathCyl [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (w : WHCylCarrier i) (γ : C(I, B))
    (h0 : GCGWHHom.toEquivariantMap (cylRetr i) w = γ 0) : PathCylCarrier i :=
  ⟨WithGeneratedByTopology.equiv.symm (w, mkPathSpaceI γ), h0⟩

@[ext]
lemma PathCylCarrier.ext [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} {i : A ⟶ B} {p₁ p₂ : PathCylCarrier i}
    (h1 : pathCylBase p₁ = pathCylBase p₂) (h2 : pathCylPath p₁ = pathCylPath p₂) :
    p₁ = p₂ := by
  apply Subtype.ext
  apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
    (Y := WHCylCarrier i × PathSpaceI B)).injective
  apply Prod.ext h1
  exact (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (Y := C(I, B))).injective h2

lemma continuous_toPathCylAmbient
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B)
    {Z : Type*} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    (f1 : C(Z, WHCylCarrier i)) (f2 : C(Z, PathSpaceI B)) :
    Continuous (fun z : Z ↦
      (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
        (Y := WHCylCarrier i × PathSpaceI B)).symm (f1 z, f2 z)) := by
  rw [Topology.IsGeneratedBy.continuous_iff (X := fun K : CompHaus.{u} ↦ K)]
  intro K φ
  let L : CompHaus.{u} := CompHaus.of K
  let g : C(L, WHCylCarrier i × PathSpaceI B) := (f1.prodMk f2).comp φ
  let gGen : C(L, PathCylAmbient i) := g.toGeneratedBy (fun M : CompHaus.{u} ↦ M)
  have hcomp :
      (fun k : K ↦
        (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M)
          (Y := WHCylCarrier i × PathSpaceI B)).symm (f1 (φ k), f2 (φ k))) =
      fun k : K ↦ gGen (k : L) := by
    ext k
    change (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M)
      (Y := WHCylCarrier i × PathSpaceI B)).symm (g (k : L)) =
      g.toGeneratedBy (fun M : CompHaus.{u} ↦ M) (k : L)
    apply (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M)
      (Y := WHCylCarrier i × PathSpaceI B)).injective
    rw [WithGeneratedByTopology.equiv.apply_symm_apply, ContinuousMap.toGeneratedBy_apply]
    rfl
  change Continuous fun k : K ↦
    (WithGeneratedByTopology.equiv (X := fun M : CompHaus.{u} ↦ M)
      (Y := WHCylCarrier i × PathSpaceI B)).symm (f1 (φ k), f2 (φ k))
  rw [hcomp]
  exact gGen.continuous

noncomputable instance instMulActionPathCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    MulAction G (PathCylCarrier i) where
  smul g p :=
    ⟨WithGeneratedByTopology.equiv.symm
        (g • (WithGeneratedByTopology.equiv p.1).1, g • (WithGeneratedByTopology.equiv p.1).2),
      by
        have h := EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cylRetr i)) g
          ((WithGeneratedByTopology.equiv p.1).1 : WHCyl i)
        exact h.trans (congrArg (g • ·) p.2)⟩
  one_smul p := by
    apply Subtype.ext
    apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)).injective
    exact Prod.ext (one_smul G _) (one_smul G _)
  mul_smul g₁ g₂ p := by
    apply Subtype.ext
    apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)).injective
    exact Prod.ext (mul_smul g₁ g₂ _) (mul_smul g₁ g₂ _)

noncomputable instance instContinuousSMulPathCylCarrier [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    ContinuousSMul G (PathCylCarrier i) where
  continuous_smul := by
    have _ : UCGWHSpace.{u} B := inferInstanceAs (UCGWHSpace.{u} B.carrier)
    have _ : UCompactlyGeneratedSpace.{u} (G × PathCylCarrier i) :=
      Topology.uCompactlyGeneratedSpace_prod_of_compactSpace_left.{u, u} G
    have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
        (Y := WHCylCarrier i × PathSpaceI B)) :=
      WithGeneratedByTopology.continuous_equiv
    have hsub : Continuous (Subtype.val : PathCylCarrier i → PathCylAmbient i) :=
      continuous_subtype_val
    let f1 : C(G × PathCylCarrier i, WHCylCarrier i) :=
      ⟨fun q ↦ q.1 • (WithGeneratedByTopology.equiv q.2.1).1,
       continuous_fst.smul
         (continuous_fst.comp (hev.comp (hsub.comp continuous_snd)))⟩
    let f2 : C(G × PathCylCarrier i, PathSpaceI B) :=
      ⟨fun q ↦ q.1 • (WithGeneratedByTopology.equiv q.2.1).2,
       continuous_fst.smul
         (continuous_snd.comp (hev.comp (hsub.comp continuous_snd)))⟩
    exact (continuous_toPathCylAmbient i f1 f2).subtype_mk _

/-- Bundled `G`-CGWH mapping path space `pathCylObj i`. -/
@[expose]
noncomputable def pathCylObj [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) : GCGWHObj.{u, u} G :=
  GCGWHObj.of (PathCylCarrier i)

/-- Endpoint evaluation fibration `pathCylProj i : pathCylObj i ⟶ B`, `(w, γ) ↦ γ 1`. -/
@[expose]
noncomputable def pathCylProj [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) : pathCylObj i ⟶ B :=
  GCGWHHom.of
    { toContinuousMap :=
        ⟨fun p : PathCylCarrier i ↦ pathCylPath p 1,
         (continuous_eval_const 1).comp
           (continuous_pathSpaceIVal.comp
             (continuous_snd.comp
               ((WithGeneratedByTopology.continuous_equiv).comp continuous_subtype_val)))⟩
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def pathCylSection [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G) :
    C(MulAction.fixedPoints H B, MulAction.fixedPoints H (PathCylCarrier i)) :=
  have _ : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H B) :=
    (isClosed_fixedPoints_of_uCGWHSpace (X := B) H).uCompactlyGeneratedSpace
  let gPath : C(MulAction.fixedPoints H B, C(I, B)) :=
    ContinuousMap.curry ⟨fun p : MulAction.fixedPoints H B × I ↦ p.1.1,
      continuous_subtype_val.comp continuous_fst⟩
  ⟨fun b ↦
    ⟨mkPathCyl i (whCylMk i (Sum.inr b.1)) (gPath b) rfl,
     fun h ↦ by
       refine PathCylCarrier.ext ?_ ?_
       · change (h : G) • whCylMk i (Sum.inr b.1) = whCylMk i (Sum.inr b.1)
         rw [smul_whCylMk]
         exact congrArg (fun x : B ↦ whCylMk i (Sum.inr x)) (b.2 h)
       · ext t
         exact b.2 h⟩,
   ((continuous_toPathCylAmbient i
     ⟨fun b : MulAction.fixedPoints H B ↦ whCylMk i (Sum.inr b.1),
      (isQuotientMap_whCylMk i).continuous.comp (continuous_inr.comp continuous_subtype_val)⟩
     ⟨fun b : MulAction.fixedPoints H B ↦ mkPathSpaceI (gPath b),
      continuous_mkPathSpaceI gPath⟩).subtype_mk _).subtype_mk _⟩

private noncomputable def pathCylRetract₁ [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G) :
    C(MulAction.fixedPoints H (PathCylCarrier i), MulAction.fixedPoints H (PathCylCarrier i)) :=
  have _ : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H (PathCylCarrier i)) :=
    (isClosed_fixedPoints_of_uCGWHSpace (X := pathCylObj i) H).uCompactlyGeneratedSpace
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  have htoAmb : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  ⟨fun p ↦
    ⟨mkPathCyl i (pathCylBase p.1) (ContinuousMap.const I (pathCylPath p.1 0)) (pathCyl_cond p.1),
     fun h ↦ by
       refine PathCylCarrier.ext ?_ ?_
       · change pathCylBase ((h : G) • p.1) = pathCylBase p.1
         exact congrArg pathCylBase (p.2 h)
       · ext t
         change (h : G) • pathCylPath p.1 0 = pathCylPath p.1 0
         exact congrArg (fun q : PathCylCarrier i ↦ pathCylPath q 0) (p.2 h)⟩,
   ((continuous_toPathCylAmbient i
     ⟨fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦ pathCylBase p.1,
      continuous_fst.comp (hev.comp htoAmb)⟩
     ⟨fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
        mkPathSpaceI (ContinuousMap.const I (pathCylPath p.1 0)),
      continuous_mkPathSpaceI
        (ContinuousMap.curry
          ⟨fun q : MulAction.fixedPoints H (PathCylCarrier i) × I ↦ pathCylPath q.1.1 0,
           (continuous_eval_const 0).comp
             ((continuous_pathSpaceIVal.comp (continuous_snd.comp (hev.comp htoAmb))).comp
               continuous_fst)⟩)⟩).subtype_mk _).subtype_mk _⟩

private noncomputable def pathCylRetract₂ [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G) :
    C(MulAction.fixedPoints H (PathCylCarrier i), MulAction.fixedPoints H (PathCylCarrier i)) :=
  have _ : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H (PathCylCarrier i)) :=
    (isClosed_fixedPoints_of_uCGWHSpace (X := pathCylObj i) H).uCompactlyGeneratedSpace
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  have htoAmb : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hpath0 : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
      pathCylPath p.1 0) :=
    (continuous_eval_const 0).comp
      (continuous_pathSpaceIVal.comp (continuous_snd.comp (hev.comp htoAmb)))
  ⟨fun p ↦
    ⟨mkPathCyl i (whCylMk i (Sum.inr (pathCylPath p.1 0)))
      (ContinuousMap.const I (pathCylPath p.1 0)) rfl,
     fun h ↦ by
       refine PathCylCarrier.ext ?_ ?_
       · change (h : G) • whCylMk i (Sum.inr (pathCylPath p.1 0)) =
           whCylMk i (Sum.inr (pathCylPath p.1 0))
         rw [smul_whCylMk]
         exact congrArg (fun r : PathCylCarrier i ↦ whCylMk i (Sum.inr (pathCylPath r 0))) (p.2 h)
       · ext t
         exact congrArg (fun r : PathCylCarrier i ↦ pathCylPath r 0) (p.2 h)⟩,
   ((continuous_toPathCylAmbient i
     ⟨fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
        whCylMk i (Sum.inr (pathCylPath p.1 0)),
      (isQuotientMap_whCylMk i).continuous.comp (continuous_inr.comp hpath0)⟩
     ⟨fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
        mkPathSpaceI (ContinuousMap.const I (pathCylPath p.1 0)),
      continuous_mkPathSpaceI
        (ContinuousMap.curry
          ⟨fun q : MulAction.fixedPoints H (PathCylCarrier i) × I ↦ pathCylPath q.1.1 0,
           hpath0.comp continuous_fst⟩)⟩).subtype_mk _).subtype_mk _⟩

private noncomputable def pathCylH1Path [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G) :
    C(I × MulAction.fixedPoints H (PathCylCarrier i), C(I, B)) :=
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  have htoAmb : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hpath_cont : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
      pathCylPath p.1) :=
    continuous_pathSpaceIVal.comp (continuous_snd.comp (hev.comp htoAmb))
  have hs : Continuous (fun q : (I × MulAction.fixedPoints H (PathCylCarrier i)) × I ↦
      (q.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have ht : Continuous (fun q : (I × MulAction.fixedPoints H (PathCylCarrier i)) × I ↦
      (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hg2 : Continuous (fun q : (I × MulAction.fixedPoints H (PathCylCarrier i)) × I ↦
      Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (q.1.1 : ℝ)) * (q.2 : ℝ))) :=
    continuous_projIcc.comp ((continuous_const.sub hs).mul ht)
  have hh1_cont : Continuous (fun q : (I × MulAction.fixedPoints H (PathCylCarrier i)) × I ↦
      pathCylPath q.1.2.1
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (q.1.1 : ℝ)) * (q.2 : ℝ)))) :=
    continuous_eval.comp
      ((hpath_cont.comp (continuous_snd.comp continuous_fst)).prodMk hg2)
  ContinuousMap.curry
    ⟨fun q : (I × MulAction.fixedPoints H (PathCylCarrier i)) × I ↦
      pathCylPath q.1.2.1
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (q.1.1 : ℝ)) * (q.2 : ℝ))),
     hh1_cont⟩

private lemma pathCylH1Path_zero [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G)
    (q : I × MulAction.fixedPoints H (PathCylCarrier i)) :
    GCGWHHom.toEquivariantMap (cylRetr i) (pathCylBase q.2.1) = pathCylH1Path i H q 0 := by
  change GCGWHHom.toEquivariantMap (cylRetr i) (pathCylBase q.2.1) =
    pathCylPath q.2.1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (q.1 : ℝ)) * ((0 : I) : ℝ)))
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (q.1 : ℝ)) * ((0 : I) : ℝ)) = 0 :=
    Subtype.ext (by simp)
  rw [h0]
  exact pathCyl_cond q.2.1

private noncomputable def pathCylHomotopy₁ [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G) :
    ContinuousMap.Homotopy (ContinuousMap.id _) (pathCylRetract₁ i H) :=
  have _ : UCompactlyGeneratedSpace.{u} I := uCompactlyGeneratedSpace_unitInterval
  have _ : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H (PathCylCarrier i)) :=
    (isClosed_fixedPoints_of_uCGWHSpace (X := pathCylObj i) H).uCompactlyGeneratedSpace
  have _ : UCompactlyGeneratedSpace.{u} (I × MulAction.fixedPoints H (PathCylCarrier i)) :=
    Topology.uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left.{u, 0, u}
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  have htoAmb : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hbase_cont : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
      pathCylBase p.1) :=
    continuous_fst.comp (hev.comp htoAmb)
  { toContinuousMap :=
      ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦
        ⟨mkPathCyl i (pathCylBase q.2.1) (pathCylH1Path i H q) (pathCylH1Path_zero i H q),
         fun h ↦ by
           refine PathCylCarrier.ext ?_ ?_
           · change pathCylBase ((h : G) • q.2.1) = pathCylBase q.2.1
             exact congrArg pathCylBase (q.2.2 h)
           · ext t
             change pathCylPath ((h : G) • q.2.1) _ = pathCylPath q.2.1 _
             exact congrArg (fun r : PathCylCarrier i ↦ pathCylPath r _) (q.2.2 h)⟩,
       ((continuous_toPathCylAmbient i
         ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦ pathCylBase q.2.1,
          hbase_cont.comp continuous_snd⟩
         ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦
            mkPathSpaceI (pathCylH1Path i H q),
          continuous_mkPathSpaceI.{u, u} (pathCylH1Path i H)⟩).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p ↦ by
      apply Subtype.ext
      refine PathCylCarrier.ext rfl ?_
      ext t
      change pathCylPath p.1
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - ((0 : I) : ℝ)) * (t : ℝ))) = pathCylPath p.1 t
      congr 1
      apply Subtype.ext
      simp
    map_one_left := fun p ↦ by
      apply Subtype.ext
      refine PathCylCarrier.ext rfl ?_
      ext t
      change pathCylPath p.1
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - ((1 : I) : ℝ)) * (t : ℝ))) = pathCylPath p.1 0
      congr 1
      apply Subtype.ext
      simp }

private noncomputable def pathCylHomotopy₂ [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G) :
    ContinuousMap.Homotopy (pathCylRetract₁ i H) (pathCylRetract₂ i H) :=
  have _ : UCompactlyGeneratedSpace.{u} I := uCompactlyGeneratedSpace_unitInterval
  have _ : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H (PathCylCarrier i)) :=
    (isClosed_fixedPoints_of_uCGWHSpace (X := pathCylObj i) H).uCompactlyGeneratedSpace
  have _ : UCompactlyGeneratedSpace.{u} (I × MulAction.fixedPoints H (PathCylCarrier i)) :=
    Topology.uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left.{u, 0, u}
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  have htoAmb : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hbase_cont : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
      pathCylBase p.1) :=
    continuous_fst.comp (hev.comp htoAmb)
  have hpath0 : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
      pathCylPath p.1 0) :=
    (continuous_eval_const 0).comp
      (continuous_pathSpaceIVal.comp (continuous_snd.comp (hev.comp htoAmb)))
  let h2Path : C(I × MulAction.fixedPoints H (PathCylCarrier i), C(I, B)) :=
    ContinuousMap.curry
      ⟨fun q : (I × MulAction.fixedPoints H (PathCylCarrier i)) × I ↦ pathCylPath q.1.2.1 0,
       hpath0.comp (continuous_snd.comp continuous_fst)⟩
  have hcyl_cont : Continuous (fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦
      cylHomotopy i q.1 (pathCylBase q.2.1)) :=
    Continuous.comp
      (f := fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦ (q.1, pathCylBase q.2.1))
      (g := fun p : I × WHCylCarrier i ↦ cylHomotopy i p.1 p.2)
      (continuous_cylHomotopy i)
      (continuous_fst.prodMk (hbase_cont.comp continuous_snd))
  { toContinuousMap :=
      ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦
        ⟨mkPathCyl i (cylHomotopy i q.1 (pathCylBase q.2.1)) (h2Path q)
          ((cylRetr_cylHomotopy i q.1 (pathCylBase q.2.1)).trans (pathCyl_cond q.2.1)),
         fun h ↦ by
           refine PathCylCarrier.ext ?_ ?_
           · change (h : H) • cylHomotopy i q.1 (pathCylBase q.2.1) =
               cylHomotopy i q.1 (pathCylBase q.2.1)
             rw [Subgroup.smul_def, ← cylHomotopy_smul]
             exact congrArg (cylHomotopy i q.1) (congrArg pathCylBase (q.2.2 h))
           · ext t
             exact congrArg (fun r : PathCylCarrier i ↦ pathCylPath r 0) (q.2.2 h)⟩,
       ((continuous_toPathCylAmbient i
         ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦
            cylHomotopy i q.1 (pathCylBase q.2.1),
          hcyl_cont⟩
         ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦ mkPathSpaceI (h2Path q),
          continuous_mkPathSpaceI.{u, u} h2Path⟩).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun p ↦ by
      apply Subtype.ext
      refine PathCylCarrier.ext (cylHomotopy_zero i (pathCylBase p.1)) ?_
      ext t
      rfl
    map_one_left := fun p ↦ by
      apply Subtype.ext
      refine PathCylCarrier.ext ?_ ?_
      · exact (cylHomotopy_one i (pathCylBase p.1)).trans
          (congrArg (fun x : B ↦ whCylMk i (Sum.inr x)) (pathCyl_cond p.1))
      · ext t
        rfl }

private noncomputable def pathCylHomotopy₃ [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (H : Subgroup G) :
    ContinuousMap.Homotopy (pathCylRetract₂ i H)
      ((pathCylSection i H).comp ((GCGWHHom.toEquivariantMap (pathCylProj i)).fixedPointMap H)) :=
  have _ : UCompactlyGeneratedSpace.{u} I := uCompactlyGeneratedSpace_unitInterval
  have _ : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H (PathCylCarrier i)) :=
    (isClosed_fixedPoints_of_uCGWHSpace (X := pathCylObj i) H).uCompactlyGeneratedSpace
  have _ : UCompactlyGeneratedSpace.{u} (I × MulAction.fixedPoints H (PathCylCarrier i)) :=
    Topology.uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left.{u, 0, u}
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  have htoAmb : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hpath_cont : Continuous (fun p : MulAction.fixedPoints H (PathCylCarrier i) ↦
      pathCylPath p.1) :=
    continuous_pathSpaceIVal.comp (continuous_snd.comp (hev.comp htoAmb))
  let h3Path : C(I × MulAction.fixedPoints H (PathCylCarrier i), C(I, B)) :=
    ContinuousMap.curry
      ⟨fun q : (I × MulAction.fixedPoints H (PathCylCarrier i)) × I ↦ pathCylPath q.1.2.1 q.1.1,
       continuous_eval.comp
         ((hpath_cont.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp continuous_fst))⟩
  { toContinuousMap :=
      ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦
        ⟨mkPathCyl i (whCylMk i (Sum.inr (pathCylPath q.2.1 q.1))) (h3Path q) rfl,
         fun h ↦ by
           refine PathCylCarrier.ext ?_ ?_
           · change (h : G) • whCylMk i (Sum.inr (pathCylPath q.2.1 q.1)) =
               whCylMk i (Sum.inr (pathCylPath q.2.1 q.1))
             rw [smul_whCylMk]
             exact congrArg (fun r : PathCylCarrier i ↦ whCylMk i (Sum.inr (pathCylPath r q.1)))
               (q.2.2 h)
           · ext t
             exact congrArg (fun r : PathCylCarrier i ↦ pathCylPath r q.1) (q.2.2 h)⟩,
       ((continuous_toPathCylAmbient i
         ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦
            whCylMk i (Sum.inr (pathCylPath q.2.1 q.1)),
          (isQuotientMap_whCylMk i).continuous.comp (continuous_inr.comp
            (continuous_eval.comp ((hpath_cont.comp continuous_snd).prodMk continuous_fst)))⟩
         ⟨fun q : I × MulAction.fixedPoints H (PathCylCarrier i) ↦ mkPathSpaceI (h3Path q),
          continuous_mkPathSpaceI.{u, u} h3Path⟩).subtype_mk _).subtype_mk _⟩
    map_zero_left := fun _ ↦ Subtype.ext (PathCylCarrier.ext rfl (by ext t; rfl))
    map_one_left := fun _ ↦ Subtype.ext (PathCylCarrier.ext rfl (by ext t; rfl)) }

/-- `pathCylProj i : pathCylObj i ⟶ B` is a standard weak equivalence of `G`-CGWH spaces. -/
theorem pathCylProj_mem_standardGWeakEquivalences [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    standardGWeakEquivalences G (pathCylProj i) := by
  intro H _
  let f : C(MulAction.fixedPoints H (PathCylCarrier i), MulAction.fixedPoints H B) :=
    (GCGWHHom.toEquivariantMap (pathCylProj i)).fixedPointMap H
  let g : C(MulAction.fixedPoints H B, MulAction.fixedPoints H (PathCylCarrier i)) :=
    pathCylSection i H
  have hfg : ContinuousMap.Homotopic (f.comp g) (ContinuousMap.id _) := by
    have heq : f.comp g = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro b
      exact Subtype.ext rfl
    rw [heq]
  have hgf : ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id _) :=
    ContinuousMap.Homotopic.trans
      (ContinuousMap.Homotopic.trans ⟨(pathCylHomotopy₃ i H).symm⟩ ⟨(pathCylHomotopy₂ i H).symm⟩)
      ⟨(pathCylHomotopy₁ i H).symm⟩
  exact ({ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg } :
    ContinuousMap.HomotopyEquiv _ _).isWeakHomotopyEquivalence

/-- `pathCylProj i : pathCylObj i ⟶ B` is a standard fibration of `G`-CGWH spaces. -/
theorem pathCylProj_mem_standardGFibrations [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) :
    standardGFibrations G (pathCylProj i) := by
  intro H _
  have _ : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H (PathCylCarrier i)) :=
    (isClosed_fixedPoints_of_uCGWHSpace (X := pathCylObj i) H).uCompactlyGeneratedSpace
  rw [TauCeti.TopCat.mem_serreFibrations_iff]
  intro n p Hhom hH₀
  let D : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hsq_pt : ∀ x : D, (Hhom (0, x)).1 = pathCylPath (p x).1 1 := fun x ↦
    congrArg Subtype.val (hH₀ x)
  have _ : UCompactlyGeneratedSpace.{u} (I × D) := by
    refine uCompactlyGeneratedSpace_of_isClosed fun s hs ↦ ?_
    let φ : C(CompHaus.of.{u} (ULift.{u} (I × D)), I × D) :=
      ⟨ULift.down, continuous_uliftDown⟩
    have hquot : Topology.IsQuotientMap φ := Homeomorph.ulift.isQuotientMap
    exact hquot.isClosed_preimage.mp (hs (CompHaus.of.{u} (ULift.{u} (I × D))) φ)
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  let p1 : D → (pathCylObj i).carrier := fun x ↦ (p x).1
  have hp1 : Continuous p1 := continuous_subtype_val.comp p.continuous
  let pAmb : D → PathCylAmbient i := fun x ↦ (p1 x).1
  have hpAmb : Continuous pAmb := continuous_subtype_val.comp hp1
  let liftPath : C(I × D, C(I, B)) :=
    ContinuousMap.curry
      ⟨fun z : (I × D) × I ↦
        if (1 + (z.1.1 : ℝ)) * (z.2 : ℝ) ≤ 1 then
          pathCylPath (p z.1.2).1
            (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (z.1.1 : ℝ)) * (z.2 : ℝ)))
        else
          (Hhom
            (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (z.1.1 : ℝ)) * (z.2 : ℝ) - 1),
             z.1.2)).1,
       by
         refine Continuous.if_le ?_ ?_ ?_
           (continuous_const : Continuous (fun _ : (I × D) × I ↦ (1 : ℝ))) (fun z hz ↦ ?_)
         · have hpath : Continuous (fun z : (I × D) × I ↦ pathCylPath (p z.1.2).1) :=
             continuous_pathSpaceIVal.comp (continuous_snd.comp
               (hev.comp (hpAmb.comp (continuous_snd.comp continuous_fst))))
           fun_prop
         · exact continuous_subtype_val.comp (Hhom.continuous.comp
             ((continuous_projIcc.comp
               (((continuous_const.add (continuous_subtype_val.comp
                   (continuous_fst.comp continuous_fst))).mul
                   (continuous_subtype_val.comp continuous_snd)).sub continuous_const)).prodMk
               (continuous_snd.comp continuous_fst)))
         · exact (continuous_const.add (continuous_subtype_val.comp
             (continuous_fst.comp continuous_fst))).mul
             (continuous_subtype_val.comp continuous_snd)
         · have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (z.1.1 : ℝ)) * (z.2 : ℝ)) = 1 :=
             Subtype.ext (by simp [hz])
           have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (z.1.1 : ℝ)) * (z.2 : ℝ) - 1) = 0 :=
             Subtype.ext (by simp [hz])
           rw [h1, h0, hsq_pt]⟩
  have hliftPath_zero : ∀ z : I × D, liftPath z 0 = pathCylPath (p z.2).1 0 := by
    intro ⟨s, x⟩
    change (if (1 + (s : ℝ)) * ((0 : I) : ℝ) ≤ 1 then _ else _) = _
    split_ifs with hu
    · congr 1
      apply Subtype.ext
      simp
    · exfalso
      apply hu
      simp
  have hliftPath_one : ∀ z : I × D, liftPath z 1 = (Hhom z).1 := by
    intro ⟨s, x⟩
    by_cases hs0 : (s : ℝ) = 0
    · have hs : s = 0 := Subtype.ext hs0
      subst hs
      change (if (1 + ((0 : I) : ℝ)) * ((1 : I) : ℝ) ≤ 1 then _ else _) = _
      split_ifs with hu
      · have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + ((0 : I) : ℝ)) * ((1 : I) : ℝ)) = 1 :=
          Subtype.ext (by simp)
        rw [h1, ← hsq_pt x]
      · exfalso
        apply hu
        simp
    · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      change (if (1 + (s : ℝ)) * ((1 : I) : ℝ) ≤ 1 then _ else _) = _
      split_ifs with hu
      · exfalso
        simp at hu
        linarith
      · have hproj :
            Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (s : ℝ)) * ((1 : I) : ℝ) - 1) = s :=
          Subtype.ext (by simp)
        rw [hproj]
  let Ghom : C(I × D, MulAction.fixedPoints H (PathCylCarrier i)) :=
    ⟨fun z : I × D ↦
      ⟨mkPathCyl i (pathCylBase (p z.2).1) (liftPath z)
        ((pathCyl_cond (p z.2).1).trans (hliftPath_zero z).symm),
       fun h ↦ by
         refine PathCylCarrier.ext ?_ ?_
         · change pathCylBase ((h : G) • (p z.2).1) = pathCylBase (p z.2).1
           exact congrArg pathCylBase ((p z.2).2 h)
         · ext t
           change (h : G) • liftPath z t = liftPath z t
           dsimp only [liftPath, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
           split_ifs with hu
           · exact congrArg (fun r : PathCylCarrier i ↦ pathCylPath r _) ((p z.2).2 h)
           · exact (Hhom (_, z.2)).2 h⟩,
     ((continuous_toPathCylAmbient i
       ⟨fun z : I × D ↦ pathCylBase (p z.2).1,
        continuous_fst.comp (hev.comp (hpAmb.comp continuous_snd))⟩
       ⟨fun z : I × D ↦ mkPathSpaceI (liftPath z),
        continuous_mkPathSpaceI liftPath⟩).subtype_mk _).subtype_mk _⟩
  refine ⟨Ghom, funext fun z ↦ ?_, fun x ↦ ?_⟩
  · apply Subtype.ext
    exact hliftPath_one z
  · apply Subtype.ext
    refine PathCylCarrier.ext rfl ?_
    ext t
    change (if (1 + ((0 : I) : ℝ)) * (t : ℝ) ≤ 1 then _ else _) = pathCylPath (p x).1 t
    split_ifs with hu
    · congr 1
      apply Subtype.ext
      simp
    · exfalso
      apply hu
      simp [t.2.2]

end MappingPathSpace

private lemma isClosed_eq_of_uWeakHausdorff
    {Z Y : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    [TopologicalSpace Y] [UWeakHausdorffSpace.{u} Y]
    {f g : Z → Y} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z : Z | f z = g z} := by
  refine UCompactlyGeneratedSpace.isClosed fun K φ ↦ ?_
  let pairMap : K ⊕ K → Y := Sum.elim (f ∘ φ) (g ∘ φ)
  have : T2Space (Set.range pairMap) :=
    UWeakHausdorffSpace.t2Space_range
      (continuous_sum_dom.mpr ⟨hf.comp φ.continuous, hg.comp φ.continuous⟩)
  let g₁ : K → Set.range pairMap := fun k ↦ ⟨f (φ k), ⟨Sum.inl k, rfl⟩⟩
  let g₂ : K → Set.range pairMap := fun k ↦ ⟨g (φ k), ⟨Sum.inr k, rfl⟩⟩
  have heq : φ ⁻¹' {z : Z | f z = g z} = {k : K | g₁ k = g₂ k} := by
    ext k
    simp [g₁, g₂, Subtype.ext_iff]
  rw [heq]
  exact isClosed_eq ((hf.comp φ.continuous).subtype_mk _) ((hg.comp φ.continuous).subtype_mk _)

section Proposition34

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Proposition 3.4**: Every cofibration `i : A ⟶ B` in the standard model
structure on `G`-CGWH spaces is a closed `G`-inclusion (`Topology.IsClosedEmbedding i`). -/
theorem isClosedEmbedding_of_standardGCofibrations [CompactSpace G] [T2Space G]
    {A B : GCGWHObj.{u, u} G} (i : A ⟶ B) (hi : standardGCofibrations G i) :
    Topology.IsClosedEmbedding (GCGWHHom.toEquivariantMap i) := by
  have _ : UCGWHSpace.{u} B := inferInstanceAs (UCGWHSpace.{u} B.carrier)
  have _ : UCompactlyGeneratedSpace.{u} (WHCylCarrier i) :=
    instUCompactlyGeneratedSpaceWHCylCarrier i
  have hev : Continuous (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
      (Y := WHCylCarrier i × PathSpaceI B)) :=
    WithGeneratedByTopology.continuous_equiv
  let cMap : WHCyl i ⟶ pathCylObj i :=
    GCGWHHom.of
      { toContinuousMap :=
          ⟨fun w : WHCylCarrier i ↦
            mkPathCyl i w (ContinuousMap.const I (GCGWHHom.toEquivariantMap (cylRetr i) w)) rfl,
           (continuous_toPathCylAmbient i
             (ContinuousMap.id (WHCylCarrier i))
             ⟨fun w : WHCylCarrier i ↦ mkPathSpaceI
                (ContinuousMap.const I (GCGWHHom.toEquivariantMap (cylRetr i) w)),
              @continuous_mkPathSpaceI (WHCylCarrier i) _
                (instUCompactlyGeneratedSpaceWHCylCarrier i) _ _
                (ContinuousMap.curry
                  ⟨fun q : WHCylCarrier i × I ↦ GCGWHHom.toEquivariantMap (cylRetr i) q.1,
                   (GCGWHHom.toEquivariantMap (cylRetr i)).toContinuousMap.continuous.comp
                     continuous_fst⟩)⟩).subtype_mk _⟩
        map_smul' := fun g w ↦ PathCylCarrier.ext rfl (by
          ext t
          change GCGWHHom.toEquivariantMap (cylRetr i) (g • w) =
            g • GCGWHHom.toEquivariantMap (cylRetr i) w
          exact EquivariantMap.map_smul _ g w) }
  have hsq : CommSq (cylIncl₀ i ≫ cMap) i (pathCylProj i) (𝟙 B) :=
    ⟨by
      ext a
      rfl⟩
  have hacyc : (standardGFibrations G ⊓ standardGWeakEquivalences G) (pathCylProj i) :=
    ⟨pathCylProj_mem_standardGFibrations i, pathCylProj_mem_standardGWeakEquivalences i⟩
  have hlift : HasLiftingProperty i (pathCylProj i) := hi (pathCylProj i) hacyc
  obtain ⟨r, hr_left, hr_right⟩ := hlift.sq_hasLift hsq
  have hri : ∀ a : A, GCGWHHom.toEquivariantMap r (GCGWHHom.toEquivariantMap i a) =
      GCGWHHom.toEquivariantMap (cylIncl₀ i ≫ cMap) a := fun a ↦
    congrArg (fun u : A ⟶ pathCylObj i ↦ GCGWHHom.toEquivariantMap u a) hr_left
  have hpr : ∀ b : B, GCGWHHom.toEquivariantMap (pathCylProj i)
      (GCGWHHom.toEquivariantMap r b) = b := fun b ↦
    congrArg (fun u : B ⟶ B ↦ GCGWHHom.toEquivariantMap u b) hr_right
  have hc₀ := isClosedEmbedding_cylIncl₀ i
  have hvalPathAmb : Continuous (Subtype.val : PathCylCarrier i → PathCylAmbient i) :=
    continuous_subtype_val
  have hc_emb : Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (cylIncl₀ i ≫ cMap)) := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (GCGWHHom.toEquivariantMap (cylIncl₀ i ≫ cMap)).toContinuousMap.continuous
      (fun a₁ a₂ h ↦ hc₀.injective (congrArg pathCylBase h))
      (fun F hF ↦ ?_)
    have hset : GCGWHHom.toEquivariantMap (cylIncl₀ i ≫ cMap) '' F =
        { p : PathCylCarrier i |
          pathCylBase p ∈ GCGWHHom.toEquivariantMap (cylIncl₀ i) '' F } ∩
        { p : PathCylCarrier i |
          (WithGeneratedByTopology.equiv p.1).2 = mkPathSpaceI
            (ContinuousMap.const I (GCGWHHom.toEquivariantMap (cylRetr i) (pathCylBase p))) } := by
      ext p
      simp only [Set.mem_image]
      change (∃ a ∈ F, (GCGWHHom.toEquivariantMap (cylIncl₀ i ≫ cMap)) a = p) ↔
        (∃ a ∈ F, (GCGWHHom.toEquivariantMap (cylIncl₀ i)) a = pathCylBase p) ∧
        (WithGeneratedByTopology.equiv p.1).2 = mkPathSpaceI
          (ContinuousMap.const I (GCGWHHom.toEquivariantMap (cylRetr i) (pathCylBase p)))
      constructor
      · rintro ⟨a, haF, rfl⟩
        exact ⟨⟨a, haF, rfl⟩, rfl⟩
      · rintro ⟨⟨a, haF, ha_base⟩, hp2⟩
        refine ⟨a, haF, ?_⟩
        apply Subtype.ext
        apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)
          (Y := WHCylCarrier i × PathSpaceI B)).injective
        refine Prod.ext ha_base ?_
        change mkPathSpaceI
          (ContinuousMap.const I
            (GCGWHHom.toEquivariantMap (cylRetr i) ((GCGWHHom.toEquivariantMap (cylIncl₀ i)) a))) =
          (WithGeneratedByTopology.equiv p.1).2
        rw [ha_base]
        exact hp2.symm
    rw [hset]
    refine IsClosed.inter ((hc₀.isClosedMap F hF).preimage
        (continuous_fst.comp (hev.comp hvalPathAmb))) ?_
    exact isClosed_eq_of_uWeakHausdorff
      (continuous_snd.comp (hev.comp hvalPathAmb))
      (continuous_mkPathSpaceI.{u, u}
        (ContinuousMap.curry
          ⟨fun q : PathCylCarrier i × I ↦ GCGWHHom.toEquivariantMap (cylRetr i) (pathCylBase q.1),
           (GCGWHHom.toEquivariantMap (cylRetr i)).toContinuousMap.continuous.comp
             (continuous_fst.comp (hev.comp (hvalPathAmb.comp continuous_fst)))⟩))
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (GCGWHHom.toEquivariantMap i).toContinuousMap.continuous
    (fun a₁ a₂ h ↦ hc_emb.injective
      ((hri a₁).symm.trans ((congrArg (GCGWHHom.toEquivariantMap r) h).trans (hri a₂))))
    (fun F hF ↦ ?_)
  have himg : GCGWHHom.toEquivariantMap i '' F =
      GCGWHHom.toEquivariantMap r ⁻¹'
        (GCGWHHom.toEquivariantMap (cylIncl₀ i ≫ cMap) '' F) := by
    ext b
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨a, haF, rfl⟩
      exact ⟨a, haF, (hri a).symm⟩
    · rintro ⟨a, haF, hra⟩
      refine ⟨a, haF, ?_⟩
      have h1 := congrArg (GCGWHHom.toEquivariantMap (pathCylProj i)) hra
      rw [hpr b] at h1
      exact h1
  rw [himg]
  exact (hc_emb.isClosedMap F hF).preimage
    (GCGWHHom.toEquivariantMap r).toContinuousMap.continuous

end Proposition34

end Papers.arxiv_2508_19037
