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

public import Papers.arxiv_2508_19037.HomotopyColimits
public import Papers.arxiv_2508_19037.MappingSpacePreservation

/-!
# Sequential Homotopy Colimits and Compact `G`-CW Mapping Spaces (Corollaries 3.12–3.13)

This module completes the formalization of Section 3.3 of `arXiv:2508.19037v1` (*"$G\mathrm{-CGWH}$
spaces and their (homotopy) colimits"*):

1. **Corollary 3.12 in `GCGWHObj.{u, u} G`** (standard Lean axioms): for a compact
   Hausdorff group `G`, a compact Hausdorff `G`-space `K`, and a sequential diagram `X` of `G`-CGWH
   spaces along closed `G`-inclusions, the canonical comparison morphism
   `colim_{n ∈ ℕ} Map(K, X_n) ⟶ Map(K, colim_{n ∈ ℕ} X_n)` is a standard `G`-weak homotopy
   equivalence (`corollary_3_12_gcgwh_weakEquivalence`).
2. **Derived mapping space functor on `Ho(G-CGWH)`**: for a compact finite-dimensional real Lie
   group `G` and a compact `G`-CW complex `K`, `mappingSpaceFunctor K` descends to the homotopy
   category `Ho(G-CGWH)` (`derivedMappingSpaceFunctor`, `derivedMappingSpaceFunctorIso`).
3. **Corollary 3.13**: for a compact finite-dimensional real Lie group `G`, a
   compact `G`-CW complex `K`, and an arbitrary sequential diagram `X : ℕ ⥤ GCGWHObj.{u, u} G`:
   - Homotopy-category isomorphism
     `hocolim_{n ∈ ℕ} Map(K, X_n) ≅ Map(K, hocolim_{n ∈ ℕ} X_n)` in `Ho(G-CGWH)`
     (`hocolimFunctor_mappingSpace_iso`);
   - Point-set `G`-weak homotopy equivalence in `GCGWHObj.{u, u} G` between the homotopy colimit
     of `X ⋙ mappingSpaceFunctor K` and `Map(K, hocolim_{n ∈ ℕ} X_n)`
     (`hocolim_mappingSpace_weakEquivalence` and its finite-skeleton wrapper
     `hocolim_mappingSpace_weakEquivalence_of_finiteGCW`).
4. **Non-vacuity witness** (standard Lean axioms): `compactLie_compactGCW_nonempty` exhibits a
   nontrivial compact finite-dimensional real Lie group (`Circle`) and a nontrivial compact
   `G`-CW complex (`Circle ⧸ ⊥`).

## Main declarations

- `Papers.arxiv_2508_19037.corollary_3_12_gcgwh_weakEquivalence`: Corollary 3.12
  at the `G`-CGWH object level.
- `Papers.arxiv_2508_19037.t2Space_of_compact_equivariantCWPresentation`: Hausdorffness of compact
  `G`-CW complexes over compact finite-dimensional real Lie groups.
- `Papers.arxiv_2508_19037.derivedMappingSpaceFunctor`,
  `Papers.arxiv_2508_19037.derivedMappingSpaceFunctorIso`: derived mapping space functor on
  `Ho(G-CGWH)`.
- `Papers.arxiv_2508_19037.hocolimFunctor_mappingSpace_iso`: Corollary 3.13 as
  a homotopy-category isomorphism via `hocolimFunctor`.
- `Papers.arxiv_2508_19037.hocolim_mappingSpace_weakEquivalence`,
  `Papers.arxiv_2508_19037.hocolim_mappingSpace_weakEquivalence_of_finiteGCW`: Corollary 3.13 as a
  point-set `standardGWeakEquivalences G` morphism in `GCGWHObj.{u, u} G`.
- `Papers.arxiv_2508_19037.compactLie_compactGCW_nonempty`: non-degenerate non-vacuity witness
  on `G = Circle` and `K = Circle ⧸ ⊥`.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Corollary 3.12: `corollary_3_12_gcgwh_weakEquivalence`.
  - Corollary 3.13: `hocolimFunctor_mappingSpace_iso`,
    `hocolim_mappingSpace_weakEquivalence`, `hocolim_mappingSpace_weakEquivalence_of_finiteGCW`.

Sections 1 and 4 are proved under standard Lean axioms; Sections 2 and 3 use
`TopologicalSpace.illman_homogeneous_space_equivariantFiniteCWSkeleton` via
`MappingSpacePreservation.lean`.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology HomotopicalAlgebra
open scoped Topology ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. Corollary 3.12 in `GCGWHObj.{u, u} G` -/

section Corollary312GCGWH

private lemma t1Space_equivariantMap_of_uCGWH
    {G : Type u} [Group G] [TopologicalSpace G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [MulAction G K]
    (X : GCGWHObj.{u, u} G) (H : Subgroup G) :
    T1Space (EquivariantMap H K X) := by
  have : UWeakHausdorffSpace.{u} C(K, X) := uWeakHausdorffSpace_continuousMap_of_compHaus
  have : T1Space C(K, X) :=
    @UWeakHausdorffSpace.instT1SpaceOfUWeakHausdorffSpace _ _ this
  have hemb : Topology.IsEmbedding (fun φ : EquivariantMap H K X ↦ φ.toContinuousMap) :=
    { eq_induced := rfl
      injective := fun _ _ h ↦ EquivariantMap.ext fun k ↦ DFunLike.congr_fun h k }
  exact hemb.t1Space

private def fixedPointsCgwhMappingSpaceToEquivariant
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    (X : GCGWHObj.{u, u} G) (H : Subgroup G) :
    TopCat.of (MulAction.fixedPoints H (cgwhMappingSpace K X)) ⟶
      TopCat.of (EquivariantMap H K X) :=
  TopCat.ofHom
    ((⟨WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L),
      WithGeneratedByTopology.continuous_equiv⟩ :
      C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) (EquivariantMap H K X),
        EquivariantMap H K X)).comp
      (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X) H :
        C(MulAction.fixedPoints H (cgwhMappingSpace K X),
          WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) (EquivariantMap H K X))))

private theorem isWeakHomotopyEquivalence_fixedPointsCgwhMappingSpaceToEquivariant
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    (X : GCGWHObj.{u, u} G) (H : Subgroup G) :
    (fixedPointsCgwhMappingSpaceToEquivariant K X H).hom.IsWeakHomotopyEquivalence :=
  (isWeakHomotopyEquivalence_withGeneratedByTopology_equiv (EquivariantMap H K X)).comp
    ((fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X :=
      X) H).toHomotopyEquiv.isWeakHomotopyEquivalence)

private def fixedPointsMappingToEquivariantNatTrans
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    (X : ℕ ⥤ GCGWHObj.{u, u} G) (H : Subgroup G) :
    (X ⋙ mappingSpaceFunctor K) ⋙ gcgwhFixedPointFunctor H ⟶
      @equivariantMapTopDiagram G _ K _ _ (X ⋙ gcgwhForgetToTop G)
        (fun n ↦ (X.obj n).mulAction)
        (fun n g x ↦ EquivariantMap.map_smul
          (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))) g x) H where
  app n := fixedPointsCgwhMappingSpaceToEquivariant K (X.obj n) H
  naturality {m n} f := by
    ext φ
    let _ : MulAction G ((X ⋙ gcgwhForgetToTop G).obj m) := (X.obj m).mulAction
    let _ : MulAction G ((X ⋙ gcgwhForgetToTop G).obj n) := (X.obj n).mulAction
    let φ' : MulAction.fixedPoints H (cgwhMappingSpace K (X.obj m)) := φ
    refine EquivariantMap.ext fun k ↦ ?_
    change (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
        (Y := EquivariantMap H K (X.obj n))
        (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X.obj n) H
          ((cgwhMappingSpacePostcomp K
            (GCGWHHom.toEquivariantMap (X.map f))).fixedPointMap H φ'))) k =
      (GCGWHHom.toEquivariantMap (X.map f))
        ((WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
          (Y := EquivariantMap H K (X.obj m))
          (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X.obj m) H φ')) k)
    rw [equiv_fixedPointsCgwhMappingSpaceHomeomorph_apply,
      equiv_fixedPointsCgwhMappingSpaceHomeomorph_apply]
    exact congrArg (fun g : C(K, X.obj n) ↦ g k)
      (equiv_cgwhMappingSpacePostcomp_apply (K := K) (GCGWHHom.toEquivariantMap (X.map f)) φ'.1)

/-- **Corollary 3.12 in `GCGWHObj.{u, u} G`**: For a compact Hausdorff group `G`,
a compact Hausdorff `G`-space `K`, a sequential diagram `X : ℕ ⥤ GCGWHObj.{u, u} G` along closed
`G`-inclusions, and colimit cocones `cX` of `X` and `cM` of `X ⋙ mappingSpaceFunctor K`, the
canonical comparison morphism `colim_{n ∈ ℕ} Map(K, X_n) ⟶ Map(K, colim_{n ∈ ℕ} X_n)` is a
standard `G`-weak homotopy equivalence (`standardGWeakEquivalences G`). -/
theorem corollary_3_12_gcgwh_weakEquivalence
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    (X : ℕ ⥤ GCGWHObj.{u, u} G)
    (hstepX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))))
    (cX : Cocone X) (hcX : IsColimit cX)
    (cM : Cocone (X ⋙ mappingSpaceFunctor K)) (hcM : IsColimit cM) :
    standardGWeakEquivalences G (hcM.desc ((mappingSpaceFunctor K).mapCocone cX)) := by
  have hstepM : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap
        ((X ⋙ mappingSpaceFunctor K).map (homOfLE (Nat.le_succ n)))) :=
    fun n ↦ isClosedEmbedding_mappingSpaceFunctor_map K _ (hstepX n)
  have hcXTop : IsColimit ((gcgwhForgetToTop G).mapCocone cX) :=
    isColimit_gcgwhForgetToTop_mapCocone X hstepX cX hcX
  intro H _
  let F := mappingSpaceFunctor (G := G) K
  let MH := (X ⋙ F) ⋙ gcgwhFixedPointFunctor H
  let cMH : Cocone MH := (gcgwhFixedPointFunctor H).mapCocone cM
  have hcMH : IsColimit cMH :=
    isColimit_gcgwhFixedPointFunctor_mapCocone H (X ⋙ F) hstepM cM hcM
  let hstepXG : ∀ (n : ℕ) (g : G) (x : (X ⋙ gcgwhForgetToTop G).obj n),
      (X ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n)) ((X.obj n).mulAction.smul g x) =
        (X.obj (n + 1)).mulAction.smul g
          ((X ⋙ gcgwhForgetToTop G).map (homOfLE (Nat.le_succ n)) x) :=
    fun n g x ↦ EquivariantMap.map_smul
      (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))) g x
  let E : ℕ ⥤ TopCat.{u} :=
    @equivariantMapTopDiagram G _ K _ _ (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ (X.obj n).mulAction) hstepXG H
  let cE : Cocone E := Limits.colimit.cocone E
  let hcE : IsColimit cE := Limits.colimit.isColimit E
  let η : MH ⟶ E := fixedPointsMappingToEquivariantNatTrans K X H
  have _ : ∀ n : ℕ, T1Space (MH.obj n) := fun n ↦
    @UWeakHausdorffSpace.instT1SpaceOfUWeakHausdorffSpace _ _
      ((isClosed_fixedPoints_of_uCGWHSpace
        (X := (X ⋙ F).obj n) H).uCGWHSpace.toUWeakHausdorffSpace)
  have _ : ∀ n : ℕ, T1Space (E.obj n) := fun n ↦
    t1Space_equivariantMap_of_uCGWH K (X.obj n) H
  let _ : ∀ n : ℕ, MulAction G (((X ⋙ F) ⋙ gcgwhForgetToTop G).obj n) :=
    fun n ↦ ((X ⋙ F).obj n).mulAction
  have hstepMH : ∀ n : ℕ, Topology.IsClosedEmbedding (MH.map (homOfLE (Nat.le_succ n))) :=
    @isClosedEmbedding_fixedPointsDiagram_step G _ H ((X ⋙ F) ⋙ gcgwhForgetToTop G)
      (fun n ↦ ((X ⋙ F).obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul _ g x) hstepM
  let _ : ∀ n : ℕ, MulAction G ((X ⋙ gcgwhForgetToTop G).obj n) :=
    fun n ↦ (X.obj n).mulAction
  have hstepE : ∀ n : ℕ, Topology.IsClosedEmbedding (E.map (homOfLE (Nat.le_succ n))) :=
    @isClosedEmbedding_equivariantMapTopDiagram_step G _ K _ _ _ _ (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ (X.obj n).mulAction) hstepXG hstepX H
  have hη_we : ∀ n : ℕ, (η.app n).hom.IsWeakHomotopyEquivalence := fun n ↦
    isWeakHomotopyEquivalence_fixedPointsCgwhMappingSpaceToEquivariant K (X.obj n) H
  have hcolim_η : (hcMH.desc { pt := cE.pt, ι := η ≫ cE.ι }).hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_colimit_map hstepMH hstepE cMH hcMH cE hcE η hη_we
  let cocE : Cocone E := hocolimConjMapCocone (CompHaus.of.{u} K) X cX H
  have hcor312 : (hcE.desc cocE).hom.IsWeakHomotopyEquivalence :=
    @corollary_3_12_isWeakHomotopyEquivalence G _ (CompHaus.of.{u} K) _
      (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ inferInstanceAs (UCGWHSpace.{u} (X.obj n)))
      (fun n ↦ (X.obj n).mulAction) hstepXG
      ((gcgwhForgetToTop G).mapCocone cX) hcXTop cX.pt.mulAction
      (fun n g x ↦ EquivariantMap.map_smul (GCGWHHom.toEquivariantMap (cX.ι.app n)) g x)
      hstepX H cE hcE
  let eC : (gcgwhFixedPointFunctor H).obj (F.obj cX.pt) ⟶
      TopCat.of (EquivariantMap H K cX.pt) :=
    fixedPointsCgwhMappingSpaceToEquivariant K cX.pt H
  have heC : eC.hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_fixedPointsCgwhMappingSpaceToEquivariant K cX.pt H
  let descH : cMH.pt ⟶ (gcgwhFixedPointFunctor H).obj (F.obj cX.pt) :=
    (gcgwhFixedPointFunctor H).map (hcM.desc (F.mapCocone cX))
  have hcomm : descH ≫ eC = hcMH.desc { pt := cE.pt, ι := η ≫ cE.ι } ≫ hcE.desc cocE := by
    apply hcMH.hom_ext
    intro n
    have hL : cMH.ι.app n ≫ descH ≫ eC =
        (gcgwhFixedPointFunctor H).map (F.map (cX.ι.app n)) ≫ eC := by
      rw [← Category.assoc]
      have hfacM : cMH.ι.app n ≫ descH = (gcgwhFixedPointFunctor H).map (F.map (cX.ι.app n)) := by
        change (gcgwhFixedPointFunctor H).map (cM.ι.app n) ≫
            (gcgwhFixedPointFunctor H).map (hcM.desc (F.mapCocone cX)) = _
        rw [← (gcgwhFixedPointFunctor H).map_comp, hcM.fac]
        rfl
      rw [hfacM]
    have hR : cMH.ι.app n ≫ hcMH.desc { pt := cE.pt, ι := η ≫ cE.ι } ≫ hcE.desc cocE =
        η.app n ≫ cocE.ι.app n := by
      rw [← Category.assoc, hcMH.fac]
      change (η.app n ≫ cE.ι.app n) ≫ hcE.desc cocE = _
      rw [Category.assoc, hcE.fac]
    refine hL.trans (Eq.trans ?_ hR.symm)
    refine TopCat.ext fun φ ↦ ?_
    let _ : MulAction G ((X ⋙ gcgwhForgetToTop G).obj n) := (X.obj n).mulAction
    let _ : MulAction G ((gcgwhForgetToTop G).mapCocone cX).pt := cX.pt.mulAction
    let φ' : MulAction.fixedPoints H (cgwhMappingSpace K (X.obj n)) := φ
    refine EquivariantMap.ext fun k ↦ ?_
    change (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
        (Y := EquivariantMap H K cX.pt)
        (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := cX.pt) H
          ((cgwhMappingSpacePostcomp K
            (GCGWHHom.toEquivariantMap (cX.ι.app n))).fixedPointMap H φ'))) k =
      (GCGWHHom.toEquivariantMap (cX.ι.app n))
        ((WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
          (Y := EquivariantMap H K (X.obj n))
          (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X.obj n) H φ')) k)
    rw [equiv_fixedPointsCgwhMappingSpaceHomeomorph_apply,
      equiv_fixedPointsCgwhMappingSpaceHomeomorph_apply]
    exact congrArg (fun g : C(K, cX.pt) ↦ g k)
      (equiv_cgwhMappingSpacePostcomp_apply (K := K)
        (GCGWHHom.toEquivariantMap (cX.ι.app n)) φ'.1)
  have hcomp_hom : eC.hom.comp descH.hom =
      (hcE.desc cocE).hom.comp (hcMH.desc { pt := cE.pt, ι := η ≫ cE.ι }).hom :=
    ContinuousMap.ext fun φ ↦ ConcreteCategory.congr_hom hcomm φ
  exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp heC
    (hcomp_hom ▸ hcor312.comp hcolim_η)

end Corollary312GCGWH

/-! ### 2. Derived Mapping Space Functor on `Ho(G-CGWH)` -/

section DerivedMappingSpace

/-- Every compact `G`-CW complex over a compact finite-dimensional real Lie group `G` is
Hausdorff. -/
theorem t2Space_of_compact_equivariantCWPresentation
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [MulAction G K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K) :
    T2Space K := by
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  obtain ⟨_, ⟨sk⟩⟩ := cw.equivariantFiniteCWSkeleton_of_compactSpace
  exact sk.t2Space

/-- Derived mapping space functor `Map(K, -) : Ho(G-CGWH) ⥤ Ho(G-CGWH)` induced by
`mappingSpaceFunctor K` for a compact finite-dimensional real Lie group `G` and a compact `G`-CW
complex `K`. -/
noncomputable def derivedMappingSpaceFunctor
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [MulAction G K] [CompactSpace K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    {H₂ : Type*} [Category H₂] (L₂ : GCGWHObj.{u, u} G ⥤ H₂)
    [L₂.IsLocalization (weakEquivalences (GCGWHObj.{u, u} G))] :
    H₂ ⥤ H₂ :=
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : T2Space G := hG.t2Space
  have _ : T2Space K := t2Space_of_compact_equivariantCWPresentation hG cw
  have _ : ContinuousSMul G K := cw.continuousSMul
  Localization.lift (mappingSpaceFunctor K ⋙ L₂)
    (fun _ _ f hf ↦ by
      have hfStd : standardGWeakEquivalences G f := hW0 ▸ hf
      have hmap : weakEquivalences (GCGWHObj.{u, u} G) ((mappingSpaceFunctor K).map f) := by
        rw [hW0]
        exact mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_compactGCW hG cw f hfStd
      exact Localization.inverts L₂ (weakEquivalences (GCGWHObj.{u, u} G)) _ hmap) L₂

/-- Canonical natural isomorphism `L₂ ⋙ derivedMappingSpaceFunctor ≅ mappingSpaceFunctor K ⋙ L₂`
exhibiting `derivedMappingSpaceFunctor` as the localization of `mappingSpaceFunctor K`. -/
noncomputable def derivedMappingSpaceFunctorIso
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [MulAction G K] [CompactSpace K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    {H₂ : Type*} [Category H₂] (L₂ : GCGWHObj.{u, u} G ⥤ H₂)
    [L₂.IsLocalization (weakEquivalences (GCGWHObj.{u, u} G))] :
    have _ : IsTopologicalGroup G := hG.isTopologicalGroup
    L₂ ⋙ derivedMappingSpaceFunctor hG cw hW0 L₂ ≅
      @mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _ _
        (t2Space_of_compact_equivariantCWPresentation hG cw) _ cw.continuousSMul ⋙ L₂ :=
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : T2Space G := hG.t2Space
  have _ : T2Space K := t2Space_of_compact_equivariantCWPresentation hG cw
  have _ : ContinuousSMul G K := cw.continuousSMul
  Localization.fac (mappingSpaceFunctor K ⋙ L₂)
    (fun _ _ f hf ↦ by
      have hfStd : standardGWeakEquivalences G f := hW0 ▸ hf
      have hmap : weakEquivalences (GCGWHObj.{u, u} G) ((mappingSpaceFunctor K).map f) := by
        rw [hW0]
        exact mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_compactGCW hG cw f hfStd
      exact Localization.inverts L₂ (weakEquivalences (GCGWHObj.{u, u} G)) _ hmap) L₂

end DerivedMappingSpace

/-! ### 3. Corollary 3.13: Homotopy-Category and Point-Set Versions -/

section Corollary313

/-- **Corollary 3.13 (`\label{hmap}`, homotopy-category isomorphism)**: For a compact
finite-dimensional real Lie group `G`, a compact `G`-CW complex `K`, and any sequential diagram
`X : ℕ ⥤ GCGWHObj.{u, u} G`, the sequential homotopy colimit commutes with the derived mapping
space functor `Map(K, -)` in `Ho(G-CGWH)`:
`hocolim_{n ∈ ℕ} Map(K, X_n) ≅ Map(K, hocolim_{n ∈ ℕ} X_n)`. -/
noncomputable def hocolimFunctor_mappingSpace_iso
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [MulAction G K] [CompactSpace K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [HasColimitsOfShape ℕ (GCGWHObj.{u, u} G)]
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    {H₁ : Type*} [Category H₁] {H₂ : Type*} [Category H₂]
    (L₁ : (ℕ ⥤ GCGWHObj.{u, u} G) ⥤ H₁)
    [L₁.IsLocalization (weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G))]
    (L₂ : GCGWHObj.{u, u} G ⥤ H₂)
    [L₂.IsLocalization (weakEquivalences (GCGWHObj.{u, u} G))]
    (X : ℕ ⥤ GCGWHObj.{u, u} G) :
    have _ : IsTopologicalGroup G := hG.isTopologicalGroup
    (hocolimFunctor hW hF L₁ L₂).obj
        (L₁.obj (X ⋙ @mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _ _
          (t2Space_of_compact_equivariantCWPresentation hG cw) _ cw.continuousSMul)) ≅
      (derivedMappingSpaceFunctor hG cw hW0 L₂).obj
        ((hocolimFunctor hW hF L₁ L₂).obj (L₁.obj X)) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : T2Space G := hG.t2Space
  have _ : T2Space K := t2Space_of_compact_equivariantCWPresentation hG cw
  have _ : ContinuousSMul G K := cw.continuousSMul
  let F := mappingSpaceFunctor (G := G) K
  let facX := MorphismProperty.factorizationData
    (cofibrations (ℕ ⥤ GCGWHObj.{u, u} G)) (trivialFibrations (ℕ ⥤ GCGWHObj.{u, u} G))
    (initial.to X)
  let CX : ℕ ⥤ GCGWHObj.{u, u} G := facX.Z
  have : IsCofibrant CX :=
    (isCofibrant_iff_of_isInitial facX.i initialIsInitial).mpr ((cofibration_iff _).mpr facX.hi)
  let w : CX ⟶ X := facX.p
  have hw : WeakEquivalence w := ((mem_trivialFibrations_iff w).mp facX.hp).2
  let wF : CX ⋙ F ⟶ X ⋙ F := Functor.whiskerRight w F
  have hwF_we : WeakEquivalence wF := by
    rw [weakEquivalence_iff, hW]
    intro n
    have hwn : standardGWeakEquivalences G (w.app n) := by
      have h1 : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) w := (weakEquivalence_iff w).mp hw
      rw [hW, hW0] at h1
      exact h1 n
    rw [hW0]
    exact mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_compactGCW hG cw (w.app n) hwn
  have : IsIso (L₁.map wF) :=
    Localization.inverts L₁ (weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G)) wF (mem_weakEquivalences wF)
  let iso1 : (hocolimFunctor hW hF L₁ L₂).obj (L₁.obj (X ⋙ F)) ≅
      (hocolimFunctor hW hF L₁ L₂).obj (L₁.obj (CX ⋙ F)) :=
    (hocolimFunctor hW hF L₁ L₂).mapIso (asIso (L₁.map wF)).symm
  have hstepCX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) :=
    isClosedEmbedding_step_of_projective_isCofibrant hW0 hF0 hW hF CX
  have hstepCXF : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap ((CX ⋙ F).map (homOfLE (Nat.le_succ n)))) :=
    fun n ↦ isClosedEmbedding_mappingSpaceFunctor_map K _ (hstepCX n)
  let facCXF := MorphismProperty.factorizationData
    (cofibrations (ℕ ⥤ GCGWHObj.{u, u} G)) (trivialFibrations (ℕ ⥤ GCGWHObj.{u, u} G))
    (initial.to (CX ⋙ F))
  let MCX : ℕ ⥤ GCGWHObj.{u, u} G := facCXF.Z
  have : IsCofibrant MCX :=
    (isCofibrant_iff_of_isInitial facCXF.i initialIsInitial).mpr
      ((cofibration_iff _).mpr facCXF.hi)
  let v : MCX ⟶ CX ⋙ F := facCXF.p
  have hv : WeakEquivalence v := ((mem_trivialFibrations_iff v).mp facCXF.hp).2
  let cCXF : Cocone (CX ⋙ F) := Limits.colimit.cocone (CX ⋙ F)
  let hcCXF : IsColimit cCXF := Limits.colimit.isColimit (CX ⋙ F)
  let iso2 : (hocolimFunctor hW hF L₁ L₂).obj (L₁.obj (CX ⋙ F)) ≅ L₂.obj cCXF.pt :=
    isColimit_homotopyColimit_of_isClosedEmbedding hW0 hF0 hW hF L₁ L₂
      (CX ⋙ F) hstepCXF v hv cCXF hcCXF
  let cCX : Cocone CX := Limits.colimit.cocone CX
  let hcCX : IsColimit cCX := Limits.colimit.isColimit CX
  let compMap : cCXF.pt ⟶ F.obj cCX.pt := hcCXF.desc (F.mapCocone cCX)
  have hcomp_std : standardGWeakEquivalences G compMap :=
    corollary_3_12_gcgwh_weakEquivalence K CX hstepCX cCX hcCX cCXF hcCXF
  have hcomp_we : weakEquivalences (GCGWHObj.{u, u} G) compMap := by
    rw [hW0]
    exact hcomp_std
  have : IsIso (L₂.map compMap) :=
    Localization.inverts L₂ (weakEquivalences (GCGWHObj.{u, u} G)) compMap hcomp_we
  let iso3 : L₂.obj cCXF.pt ≅ L₂.obj (F.obj cCX.pt) := asIso (L₂.map compMap)
  let iso4 : L₂.obj (F.obj cCX.pt) ≅
      (derivedMappingSpaceFunctor hG cw hW0 L₂).obj (L₂.obj cCX.pt) :=
    (derivedMappingSpaceFunctorIso hG cw hW0 L₂).symm.app cCX.pt
  let iso5 : (hocolimFunctor hW hF L₁ L₂).obj (L₁.obj X) ≅ L₂.obj cCX.pt :=
    hocolimFunctor_obj_iso_of_isCofibrant hW hF L₁ L₂ w
  exact iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫
    (derivedMappingSpaceFunctor hG cw hW0 L₂).mapIso iso5.symm

/-- **Corollary 3.13 (`\label{hmap}`, point-set `G`-weak homotopy equivalence)**: For a compact
finite-dimensional real Lie group `G`, a compact `G`-CW complex `K`, any sequential diagram
`X : ℕ ⥤ GCGWHObj.{u, u} G`, any projective cofibrant replacement `w : CX ⟶ X` (with `w` a
projective trivial fibration) and colimit cocone `cCX` of `CX`, and any projective cofibrant
replacement `v : M ⟶ X ⋙ mappingSpaceFunctor K` and colimit cocone `cM` of `M`, there exists a
lift `u : M ⟶ CX ⋙ mappingSpaceFunctor K` over `v` whose induced morphism
`colim_{n ∈ ℕ} M_n ⟶ Map(K, colim_{n ∈ ℕ} CX_n)` in `GCGWHObj.{u, u} G` is a standard `G`-weak
homotopy equivalence (`standardGWeakEquivalences G`). -/
theorem hocolim_mappingSpace_weakEquivalence
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [MulAction G K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (X : ℕ ⥤ GCGWHObj.{u, u} G)
    {CX : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant CX]
    (w : CX ⟶ X) (hw : WeakEquivalence w) (hwF : Fibration w)
    (cCX : Cocone CX) (hcCX : IsColimit cCX)
    {M : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant M]
    (v : M ⟶ X ⋙ @mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _ _
      (t2Space_of_compact_equivariantCWPresentation hG cw) _
      (have _ : IsTopologicalGroup G := hG.isTopologicalGroup; cw.continuousSMul))
    (hv : WeakEquivalence v)
    (cM : Cocone M) (hcM : IsColimit cM) :
    have _ : IsTopologicalGroup G := hG.isTopologicalGroup
    ∃ u : M ⟶ CX ⋙ @mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _ _
        (t2Space_of_compact_equivariantCWPresentation hG cw) _ cw.continuousSMul,
      u ≫ Functor.whiskerRight w _ = v ∧
      standardGWeakEquivalences G
        (hcM.desc
          { pt := (@mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _ _
              (t2Space_of_compact_equivariantCWPresentation hG cw) _ cw.continuousSMul).obj cCX.pt
            ι := u ≫ ((@mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _ _
              (t2Space_of_compact_equivariantCWPresentation hG cw) _
              cw.continuousSMul).mapCocone cCX).ι }) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : T2Space G := hG.t2Space
  have _ : T2Space K := t2Space_of_compact_equivariantCWPresentation hG cw
  have _ : ContinuousSMul G K := cw.continuousSMul
  let F := mappingSpaceFunctor (G := G) K
  let wF : CX ⋙ F ⟶ X ⋙ F := Functor.whiskerRight w F
  have hwF_we : WeakEquivalence wF := by
    rw [weakEquivalence_iff, hW]
    intro n
    have hwn : standardGWeakEquivalences G (w.app n) := by
      have h1 : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) w := (weakEquivalence_iff w).mp hw
      rw [hW, hW0] at h1
      exact h1 n
    rw [hW0]
    exact mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_compactGCW hG cw (w.app n) hwn
  have hwF_fib : Fibration wF := by
    rw [fibration_iff, hF]
    intro n
    have hwn : standardGFibrations G (w.app n) := by
      have h1 : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) w := (fibration_iff w).mp hwF
      rw [hF, hF0] at h1
      exact h1 n
    rw [hF0]
    exact mappingSpaceFunctor_map_mem_standardGFibrations_of_compactGCW hG cw (w.app n) hwn
  have hwF_tf : trivialFibrations (ℕ ⥤ GCGWHObj.{u, u} G) wF :=
    (mem_trivialFibrations_iff wF).mpr ⟨hwF_fib, hwF_we⟩
  have hllp : HasLiftingProperty (initial.to M) wF := by
    have hcof : Cofibration (initial.to M) := (isCofibrant_iff M).mp ‹IsCofibrant M›
    have hmem : (trivialFibrations (ℕ ⥤ GCGWHObj.{u, u} G)).llp (initial.to M) := by
      rw [trivialFibrations_llp]
      exact (cofibration_iff _).mp hcof
    exact hmem wF hwF_tf
  have hsq : CommSq (initial.to (CX ⋙ F)) (initial.to M) wF v := ⟨initial.hom_ext _ _⟩
  obtain ⟨u, _, hu_comm⟩ := hllp.sq_hasLift hsq
  have hu_we : WeakEquivalence u := by
    rw [weakEquivalence_iff]
    exact (weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G)).of_postcomp u wF
      ((weakEquivalence_iff wF).mp hwF_we) (hu_comm.symm ▸ (weakEquivalence_iff v).mp hv)
  have hstepCX : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) :=
    isClosedEmbedding_step_of_projective_isCofibrant hW0 hF0 hW hF CX
  have hstepCXF : ∀ n : ℕ, Topology.IsClosedEmbedding
      (GCGWHHom.toEquivariantMap ((CX ⋙ F).map (homOfLE (Nat.le_succ n)))) :=
    fun n ↦ isClosedEmbedding_mappingSpaceFunctor_map K _ (hstepCX n)
  let cMCX : Cocone (CX ⋙ F) := gcgwhSeqColimitCocone (CX ⋙ F) hstepCXF
  let hcMCX : IsColimit cMCX := isColimit_gcgwhSeqColimitCocone (CX ⋙ F) hstepCXF
  let f₁ : cM.pt ⟶ cMCX.pt := hcM.desc { pt := cMCX.pt, ι := u ≫ cMCX.ι }
  let f₂ : cMCX.pt ⟶ F.obj cCX.pt := hcMCX.desc (F.mapCocone cCX)
  have hf₁ : standardGWeakEquivalences G f₁ :=
    colimit_map_mem_standardGWeakEquivalences_of_isClosedEmbedding
      hW0 hF0 hW hF (CX ⋙ F) hstepCXF u hu_we cM hcM cMCX hcMCX
  have hf₂ : standardGWeakEquivalences G f₂ :=
    corollary_3_12_gcgwh_weakEquivalence K CX hstepCX cCX hcCX cMCX hcMCX
  have hcomp_eq : f₁ ≫ f₂ = hcM.desc { pt := F.obj cCX.pt, ι := u ≫ (F.mapCocone cCX).ι } := by
    apply hcM.hom_ext
    intro n
    rw [hcM.fac, ← Category.assoc, hcM.fac]
    change (u.app n ≫ cMCX.ι.app n) ≫ f₂ = u.app n ≫ (F.mapCocone cCX).ι.app n
    rw [Category.assoc, hcMCX.fac]
  refine ⟨u, hu_comm, ?_⟩
  rw [← hcomp_eq]
  intro H hH
  exact (hf₂ H hH).comp (hf₁ H hH)

/-- **Corollary 3.13 (`\label{hmap}`, finite `G`-CW skeleton version)**: point-set `G`-weak
homotopy equivalence in `GCGWHObj.{u, u} G` for a finite `G`-CW complex presented by
`TopologicalSpace.EquivariantFiniteCWSkeleton G d K`. -/
theorem hocolim_mappingSpace_weakEquivalence_of_finiteGCW
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {d : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K]
    (sk : TopologicalSpace.EquivariantFiniteCWSkeleton G d K)
    [ModelCategory (GCGWHObj.{u, u} G)]
    (hW0 : weakEquivalences (GCGWHObj.{u, u} G) = standardGWeakEquivalences G)
    (hF0 : fibrations (GCGWHObj.{u, u} G) = standardGFibrations G)
    [ModelCategory (ℕ ⥤ GCGWHObj.{u, u} G)]
    (hW : weakEquivalences (ℕ ⥤ GCGWHObj.{u, u} G) =
      (weakEquivalences (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ GCGWHObj.{u, u} G) =
      (fibrations (GCGWHObj.{u, u} G)).functorCategory ℕ)
    (X : ℕ ⥤ GCGWHObj.{u, u} G)
    {CX : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant CX]
    (w : CX ⟶ X) (hw : WeakEquivalence w) (hwF : Fibration w)
    (cCX : Cocone CX) (hcCX : IsColimit cCX)
    {M : ℕ ⥤ GCGWHObj.{u, u} G} [IsCofibrant M]
    (v : M ⟶ X ⋙ @mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _ sk.compactSpace
      (have _ : IsTopologicalGroup G := hG.isTopologicalGroup; sk.t2Space) _
      (have _ : IsTopologicalGroup G := hG.isTopologicalGroup; sk.continuousSMul))
    (hv : WeakEquivalence v)
    (cM : Cocone M) (hcM : IsColimit cM) :
    have _ : IsTopologicalGroup G := hG.isTopologicalGroup
    ∃ u : M ⟶ CX ⋙ @mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _
        sk.compactSpace sk.t2Space _ sk.continuousSMul,
      u ≫ Functor.whiskerRight w _ = v ∧
      standardGWeakEquivalences G
        (hcM.desc
          { pt := (@mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _
              sk.compactSpace sk.t2Space _ sk.continuousSMul).obj cCX.pt
            ι := u ≫ ((@mappingSpaceFunctor G _ _ hG.isTopologicalGroup _ hG.t2Space K _
              sk.compactSpace sk.t2Space _ sk.continuousSMul).mapCocone cCX).ι }) :=
  have _ : CompactSpace K := sk.compactSpace
  hocolim_mappingSpace_weakEquivalence hG (TopologicalSpace.EquivariantCWPresentation.ofFinite sk)
    hW0 hF0 hW hF X w hw hwF cCX hcCX v hv cM hcM

end Corollary313

/-! ### 4. Non-Degenerate Non-Vacuity Witness -/

section NonVacuity

/-- Non-degenerate non-vacuity witness for Corollary 3.13: the circle group
`G = Circle` is a nontrivial compact finite-dimensional real Lie group, and `K = Circle ⧸ ⊥` is a
nontrivial compact `G`-CW complex admitting an `EquivariantCWPresentation`. -/
theorem compactLie_compactGCW_nonempty :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : CompactSpace G)
      (K : Type) (_ : TopologicalSpace K) (_ : MulAction G K) (_ : CompactSpace K),
      Nontrivial G ∧ Nontrivial K ∧
        TopologicalGroup.IsFiniteDimRealLieGroup G ∧
        Nonempty (TopologicalSpace.EquivariantCWPresentation G K) := by
  have hClosedBot : IsClosed ((⊥ : Subgroup Circle) : Set Circle) := by
    change IsClosed ({(1 : Circle)} : Set Circle)
    exact isClosed_singleton
  have hne : (-1 : Circle) ≠ 1 := by
    intro h
    have hc := congrArg Subtype.val h
    norm_num at hc
  have hntG : Nontrivial Circle := ⟨⟨-1, 1, hne⟩⟩
  have hntK : Nontrivial (Circle ⧸ (⊥ : Subgroup Circle)) := by
    refine ⟨⟨QuotientGroup.mk (-1), QuotientGroup.mk 1, fun h ↦ ?_⟩⟩
    have hmem : (-1 : Circle)⁻¹ * 1 ∈ (⊥ : Subgroup Circle) :=
      QuotientGroup.eq.mp h
    rw [Subgroup.mem_bot, mul_one, inv_eq_one] at hmem
    exact hne hmem
  exact ⟨Circle, inferInstance, inferInstance, inferInstance,
    Circle ⧸ (⊥ : Subgroup Circle), inferInstance, inferInstance, Quotient.compactSpace,
    hntG, hntK, TopologicalGroup.isFiniteDimRealLieGroup_circle,
    ⟨TopologicalSpace.EquivariantCWPresentation.ofFinite
      (@TopologicalSpace.EquivariantFiniteCWSkeleton.orbit Circle _ _ (⊥ : Subgroup Circle)
        hClosedBot)⟩⟩

end NonVacuity

end Papers.arxiv_2508_19037
