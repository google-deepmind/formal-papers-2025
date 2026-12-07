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

public import PaperLib.Topology.CWComplex.EquivariantSkeleton
public import PaperLib.Topology.Convenient.CartesianClosed
public import PaperLib.Topology.Convenient.WeakHausdorff
public import PaperLib.Topology.Homotopy.EquivariantDescent
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

import Mathlib.Topology.CompactOpen

/-!
# `G`-CGWH Spaces, `G`-CW Complexes, Equivariant Mapping Spaces, and Homotopy Groups

This module formalizes the foundational objects and structural lemmas of Section 3 of
`arXiv:2508.19037v1`: compactly generated weak Hausdorff spaces equipped with a continuous action
of a compact topological or compact Lie group `G` (`GCGWHObj`), orbit spaces `G ⧸ H` for closed
subgroups `H ≤ G`, finite and sequential `G`-CW complexes and their CGWH structure (both compact
generation and weak Hausdorffness), `k`-ification bridge lemmas for weak homotopy equivalences,
Serre fibrations, and closed embeddings, the CGWH conjugation mapping space `cgwhMappingSpace`
with fixed-point identification `(cgwhMappingSpace K X)^H ≃ₜ k(EquivariantMap H K X)`, and
equivariant homotopy groups `π_k^H(X, x)`.

## Main declarations

- `Papers.arxiv_2508_19037.GCGWHObj`: bundled compactly generated weak Hausdorff `G`-space.
- `Papers.arxiv_2508_19037.instUCGWHSpaceQuotientSubgroupOfIsClosed`: orbit spaces `G ⧸ H` of
  compact Hausdorff topological groups by closed subgroups are `u`-CGWH.
- `Papers.arxiv_2508_19037.uCGWHSpace_equivariantFiniteCWSkeleton`,
  `Papers.arxiv_2508_19037.uCGWHSpace_equivariantCWPresentation`,
  `Papers.arxiv_2508_19037.equivariantFiniteCWSkeleton_nonempty`,
  `Papers.arxiv_2508_19037.equivariantCWPresentation_nonempty`: every finite `G`-CW complex is
  compact Hausdorff (hence `u`-CGWH), and every sequential `G`-CW complex along closed equivariant
  embeddings is `u`-CGWH (via canonical `TopologicalSpace.EquivariantFiniteCWSkeleton` and
  `TopologicalSpace.EquivariantCWPresentation`), together with non-vacuity witnesses on `G ⧸ ⊥`.
- `Papers.arxiv_2508_19037.uWeakHausdorffSpace_continuousMap_of_compHaus`,
  `Papers.arxiv_2508_19037.withGeneratedByTopologyMap`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_withGeneratedByTopology_equiv`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_withGeneratedByTopologyMap_iff`,
  `Papers.arxiv_2508_19037.serreFibrations_withGeneratedByTopologyMap_iff`,
  `Papers.arxiv_2508_19037.isClosedEmbedding_withGeneratedByTopologyMap`: `k`-ification bridges.
- `Papers.arxiv_2508_19037.conjAct`, `Papers.arxiv_2508_19037.continuous_conjAct`,
  `Papers.arxiv_2508_19037.isClosed_fixedPoints_of_uCGWHSpace`,
  `Papers.arxiv_2508_19037.uCGWHSpace_fixedPoints`,
  `Papers.arxiv_2508_19037.fixedPointsConjContinuousMapHomeomorph`,
  `Papers.arxiv_2508_19037.cgwhMappingSpace`,
  `Papers.arxiv_2508_19037.cgwhMappingSpacePostcomp`,
  `Papers.arxiv_2508_19037.isClosedEmbedding_cgwhMappingSpacePostcomp`,
  `Papers.arxiv_2508_19037.equivariantMapPostcomp`,
  `Papers.arxiv_2508_19037.fixedPointsCgwhMappingSpaceHomeomorph`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_fixedPoints_cgwhMappingSpacePostcomp_iff`,
  `Papers.arxiv_2508_19037.serreFibrations_fixedPoints_cgwhMappingSpacePostcomp_iff`: Remark 3.5
  (`cgwhMappingSpace` as a `G`-CGWH space and fixed-point bridges).
- `Papers.arxiv_2508_19037.equivariantHomotopyGroup`,
  `Papers.arxiv_2508_19037.equivariantHomotopyGroupMap`: equivariant homotopy groups
  `π_k^H(X, x) := π_k(X^H, x)` and induced maps along `G`-equivariant continuous maps.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Definition 3.1 & Remark 3.2: `GCGWHObj`.
  - Proposition 3.3: `instUCGWHSpaceQuotientSubgroupOfIsClosed`,
    `uCGWHSpace_equivariantFiniteCWSkeleton`, `uCGWHSpace_equivariantCWPresentation`,
    `equivariantFiniteCWSkeleton_nonempty`, `equivariantCWPresentation_nonempty`.
  - Remark 3.5: `conjAct`, `continuous_conjAct`,
    `isClosed_fixedPoints_of_uCGWHSpace`, `uCGWHSpace_fixedPoints`,
    `fixedPointsConjContinuousMapHomeomorph`, `cgwhMappingSpace`,
    `cgwhMappingSpacePostcomp`, `fixedPointsCgwhMappingSpaceHomeomorph`.
  - Definition 3.8: `equivariantHomotopyGroup`, `equivariantHomotopyGroupMap`.

## Formalization notes

None.
-/

public section

universe u v w

open CategoryTheory TopologicalSpace Topology
open scoped ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. `G`-CGWH Spaces and Orbit Spaces `G ⧸ H` -/

/-- A `w`-small `u`-compactly generated `u`-weak Hausdorff space equipped with a continuous
action of a topological group `G`. -/
structure GCGWHObj (G : Type*) [Group G] [TopologicalSpace G] where
  /-- Underlying `u`-compactly generated `u`-weak Hausdorff space. -/
  carrier : CGWHCat.{u, w}
  /-- Continuous action of `G` on `carrier`. -/
  mulAction : MulAction G carrier
  /-- Joint continuity of the scalar action `G × carrier → carrier`. -/
  continuousSMul : ContinuousSMul G carrier

attribute [scoped instance] GCGWHObj.mulAction GCGWHObj.continuousSMul

namespace GCGWHObj

variable {G : Type*} [Group G] [TopologicalSpace G]

instance : CoeSort (GCGWHObj.{u, w} G) (Type w) :=
  ⟨fun X ↦ X.carrier⟩

/-- Bundle a `G`-space satisfying `UCGWHSpace.{u}` as an object of `GCGWHObj.{u, w} G`. -/
abbrev of (X : Type w) [TopologicalSpace X] [UCGWHSpace.{u} X]
    [MulAction G X] [ContinuousSMul G X] : GCGWHObj.{u, w} G where
  carrier := CGWHCat.of.{u, w} X
  mulAction := ‹_›
  continuousSMul := ‹_›

/-- Morphisms in the category of `G`-CGWH spaces (continuous maps, not necessarily equivariant). -/
abbrev Hom (X Y : GCGWHObj.{u, w} G) : Type w :=
  C(X, Y)

/-- `G`-equivariant continuous morphisms between `G`-CGWH spaces. -/
abbrev EquivariantHom (X Y : GCGWHObj.{u, w} G) : Type w :=
  EquivariantMap G X Y

end GCGWHObj

section OrbitSpaces

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a closed subgroup `H ≤ G` of a compact Hausdorff topological group `G`, the orbit space
`G ⧸ H` is `u`-compactly generated and `u`-weak Hausdorff (`UCGWHSpace.{u}`). -/
scoped instance instUCGWHSpaceQuotientSubgroupOfIsClosed [CompactSpace G] [T2Space G]
    (H : Subgroup G) [IsClosed (H : Set G)] : UCGWHSpace.{u} (G ⧸ H) := by
  have : CompactSpace (G ⧸ H) := Quotient.compactSpace
  have : UCompactlyGeneratedSpace.{u} (G ⧸ H) :=
    uCompactlyGeneratedSpace_of_isClosed fun s hs ↦ by
      rw [isClosed_coinduced]
      exact hs (CompHaus.of G) ⟨fun g : G ↦ (g : G ⧸ H), continuous_coinduced_rng⟩
  infer_instance

end OrbitSpaces

/-! ### 2. Finite and Sequential `G`-CW Complexes Are `u`-CGWH -/

/-- Every finite `G`-CW skeleton over a compact topological group `G` is `u`-CGWH
(Proposition 3.3 of `arXiv:2508.19037v1`). -/
theorem uCGWHSpace_equivariantFiniteCWSkeleton {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {n : ℕ} {K : Type u} [TopologicalSpace K]
    [MulAction G K] (sk : EquivariantFiniteCWSkeleton G n K) : UCGWHSpace.{u} K :=
  sk.uCGWHSpace

/-- Every sequential `G`-CW presentation over a compact topological group `G` is `u`-CGWH
(Proposition 3.3 of `arXiv:2508.19037v1`). -/
theorem uCGWHSpace_equivariantCWPresentation {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {K : Type u} [TopologicalSpace K]
    [MulAction G K] (cw : EquivariantCWPresentation G K) : UCGWHSpace.{u} K :=
  cw.uCGWHSpace

/-- Non-vacuity witness for `EquivariantFiniteCWSkeleton`: for every Hausdorff topological group
`G`, the orbit space `G ⧸ (⊥ : Subgroup G)` admits a `0`-dimensional finite `G`-CW skeleton. -/
theorem equivariantFiniteCWSkeleton_nonempty (G : Type u) [Group G] [TopologicalSpace G]
    [T2Space G] :
    Nonempty (EquivariantFiniteCWSkeleton G 0 (G ⧸ (⊥ : Subgroup G))) :=
  have : IsClosed ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]
    exact @isClosed_singleton G _ T2Space.t1Space 1
  ⟨EquivariantFiniteCWSkeleton.orbit G ⊥⟩

/-- Non-vacuity witness for `EquivariantCWPresentation`: for every Hausdorff topological group
`G`, the orbit space `G ⧸ (⊥ : Subgroup G)` admits a sequential `G`-CW presentation along closed
equivariant embeddings. -/
theorem equivariantCWPresentation_nonempty (G : Type u) [Group G] [TopologicalSpace G]
    [T2Space G] :
    Nonempty (EquivariantCWPresentation G (G ⧸ (⊥ : Subgroup G))) :=
  (equivariantFiniteCWSkeleton_nonempty G).map EquivariantCWPresentation.ofFinite

/-! ### 3. Conjugation `G`-Action on Mapping Spaces and Fixed-Point Subspaces -/

section MappingSpaceAction

variable {G K X : Type*} [Group G]
  [TopologicalSpace K] [TopologicalSpace X]
  [MulAction G K] [MulAction G X]

/-- Conjugation action `(g • f)(k) = g • f(g⁻¹ • k)` of `G` on `C(K, X)`. -/
@[expose] def conjAct [ContinuousConstSMul G K] [ContinuousConstSMul G X] (g : G) (f : C(K, X)) :
    C(K, X) where
  toFun k := g • f (g⁻¹ • k)
  continuous_toFun :=
    (continuous_const_smul g).comp (f.continuous.comp (continuous_const_smul g⁻¹))

/-- Evaluation formula for `conjAct g f k`. -/
@[simp, grind =]
theorem conjAct_apply [ContinuousConstSMul G K] [ContinuousConstSMul G X]
    (g : G) (f : C(K, X)) (k : K) :
    conjAct g f k = g • f (g⁻¹ • k) := rfl

/-- Identity law `conjAct 1 f = f`. -/
@[simp, grind =]
theorem conjAct_one [ContinuousConstSMul G K] [ContinuousConstSMul G X] (f : C(K, X)) :
    conjAct (1 : G) f = f := by
  ext k
  simp

/-- Multiplicativity law `conjAct (g₁ * g₂) f = conjAct g₁ (conjAct g₂ f)`. -/
@[simp, grind =]
theorem conjAct_mul [ContinuousConstSMul G K] [ContinuousConstSMul G X]
    (g₁ g₂ : G) (f : C(K, X)) :
    conjAct (g₁ * g₂) f = conjAct g₁ (conjAct g₂ f) := by
  ext k
  simp [mul_inv_rev, mul_smul]

/-- Joint continuity of the conjugation action `(g, f) ↦ conjAct g f` on `G × C(K, X)` when `K`
is locally compact (in particular, when `K` is compact Hausdorff). -/
theorem continuous_conjAct [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace K]
    [ContinuousSMul G K] [ContinuousSMul G X] :
    Continuous (fun p : G × C(K, X) ↦ conjAct p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous (fun p : (G × C(K, X)) × K ↦ p.1.1) := continuous_fst.comp continuous_fst
  have h2 : Continuous (fun p : (G × C(K, X)) × K ↦ p.1.2) := continuous_snd.comp continuous_fst
  have h3 : Continuous (fun p : (G × C(K, X)) × K ↦ p.1.1⁻¹ • p.2) :=
    h1.inv.smul continuous_snd
  exact h1.smul (h2.eval h3)

end MappingSpaceAction

section FixedPointsCGWH

variable {G : Type*} {X : Type v} [Group G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- In a `u`-compactly generated `u`-weak Hausdorff space `X` with continuous `G`-action, the
fixed-point set `MulAction.fixedPoints H X` is closed in `X` for every subgroup `H ≤ G`. -/
theorem isClosed_fixedPoints_of_uCGWHSpace [UCGWHSpace.{u} X] (H : Subgroup G) :
    IsClosed (MulAction.fixedPoints H X) := by
  refine UCompactlyGeneratedSpace.isClosed fun K f ↦ ?_
  have heq : f ⁻¹' MulAction.fixedPoints H X =
      ⋂ h : H, {k : K | (h : G) • f k = f k} := by
    ext k
    simp only [Set.mem_preimage, MulAction.mem_fixedPoints, Subgroup.smul_def,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun h ↦ ?_
  let pairMap : K ⊕ K → X := Sum.elim f (fun k ↦ (h : G) • f k)
  have hpair_cont : Continuous pairMap :=
    continuous_sum_dom.mpr ⟨f.continuous, (continuous_const_smul (h : G)).comp f.continuous⟩
  have : T2Space (Set.range pairMap) := UWeakHausdorffSpace.t2Space_range hpair_cont
  let f₁ : K → Set.range pairMap := fun k ↦ ⟨f k, ⟨Sum.inl k, rfl⟩⟩
  let f₂ : K → Set.range pairMap := fun k ↦ ⟨(h : G) • f k, ⟨Sum.inr k, rfl⟩⟩
  have hf₁ : Continuous f₁ := f.continuous.subtype_mk _
  have hf₂ : Continuous f₂ := ((continuous_const_smul (h : G)).comp f.continuous).subtype_mk _
  have hsub : {k : K | (h : G) • f k = f k} = {k : K | f₂ k = f₁ k} := by
    ext k
    simp [f₁, f₂, Subtype.ext_iff]
  rw [hsub]
  exact isClosed_eq hf₂ hf₁

/-- In a `u`-CGWH `G`-space `X`, the subgroup fixed-point subspace `MulAction.fixedPoints H X` is
again `u`-CGWH (`UCGWHSpace.{u}`). -/
scoped instance uCGWHSpace_fixedPoints [UCGWHSpace.{u} X] (H : Subgroup G) :
    UCGWHSpace.{u} (MulAction.fixedPoints H X) :=
  (isClosed_fixedPoints_of_uCGWHSpace H).uCGWHSpace

end FixedPointsCGWH

section FixedPointsMappingSpace

/-- Subspace topology on `EquivariantMap H K X` induced from `C(K, X)`, scoped to the paper
namespace. -/
scoped instance instTopologicalSpaceEquivariantMap {G K X : Type*} [Group G]
    [TopologicalSpace K] [TopologicalSpace X] [MulAction G K] [MulAction G X]
    (H : Subgroup G) :
    TopologicalSpace (EquivariantMap H K X) :=
  TopologicalSpace.induced (fun f : EquivariantMap H K X ↦ f.toContinuousMap) inferInstance

variable {G K X : Type*} [Group G]
  [TopologicalSpace K] [TopologicalSpace X]
  [MulAction G K] [MulAction G X]
  [ContinuousConstSMul G K] [ContinuousConstSMul G X]

/-- Homeomorphism `{f : C(K, X) // ∀ h : H, conjAct (h : G) f = f} ≃ₜ EquivariantMap H K X`
identifying `H`-fixed continuous maps under the conjugation action with `H`-equivariant continuous
maps (with the subspace topology induced from `C(K, X)`). -/
@[expose] def fixedPointsConjContinuousMapHomeomorph (H : Subgroup G) :
    {f : C(K, X) // ∀ h : H, conjAct (h : G) f = f} ≃ₜ EquivariantMap H K X where
  toFun f :=
    { toContinuousMap := f.1
      map_smul' := fun h k ↦ by
        have hh : conjAct (h : G) f.1 = f.1 := f.2 h
        have heval := DFunLike.congr_fun hh ((h : G) • k)
        have hinv : (h : G)⁻¹ • ((h : G) • k) = k := by
          rw [← mul_smul, inv_mul_cancel, one_smul]
        rw [conjAct_apply, hinv] at heval
        exact heval.symm }
  invFun f :=
    ⟨f.toContinuousMap, fun h ↦ by
      ext k
      rw [conjAct_apply]
      have hmap := f.map_smul h ((h : G)⁻¹ • k)
      have hinv : h • ((h : G)⁻¹ • k) = k := by
        rw [Subgroup.smul_def, ← mul_smul, mul_inv_cancel, one_smul]
      change h • f ((h : G)⁻¹ • k) = f k
      rw [← hmap, hinv]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by
    ext k
    rfl
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact continuous_subtype_val
  continuous_invFun := continuous_induced_dom.subtype_mk _

/-- Underlying continuous map of `fixedPointsConjContinuousMapHomeomorph H f`. -/
theorem fixedPointsConjContinuousMapHomeomorph_toContinuousMap (H : Subgroup G)
    (f : {f : C(K, X) // ∀ h : H, conjAct (h : G) f = f}) :
    (fixedPointsConjContinuousMapHomeomorph H f).toContinuousMap = f.1 :=
  rfl

end FixedPointsMappingSpace

/-! ### 4. `k`-ification Bridges for Homotopy, Serre Fibrations, and Closed Embeddings -/

section KificationBridges

open scoped unitInterval

private theorem isGeneratedBy_compHaus_of_compact_t2 {A : Type} [TopologicalSpace A]
    [CompactSpace A] [T2Space A] :
    IsGeneratedBy (fun L : CompHaus.{u} ↦ L) A := by
  have : CompactSpace (ULift.{u} A) :=
    Homeomorph.ulift.symm.surjective.compactSpace Homeomorph.ulift.symm.continuous
  have : T2Space (ULift.{u} A) := Homeomorph.ulift.isEmbedding.t2Space
  have : IsGeneratedBy (fun L : CompHaus.{u} ↦ L) (CompHaus.of (ULift.{u} A)) := inferInstance
  exact (Homeomorph.ulift : ULift.{u} A ≃ₜ A).isQuotientMap.isGeneratedBy

/-- When `K : Type u` is compact Hausdorff and `X : Type u` is `u`-weak Hausdorff, the
compact-open mapping space `C(K, X)` is `u`-weak Hausdorff. -/
theorem uWeakHausdorffSpace_continuousMap_of_compHaus {K X : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace X] [UWeakHausdorffSpace.{u} X] :
    UWeakHausdorffSpace.{u} C(K, X) :=
  (ContinuousMapGeneratedBy.homeomorphContinuousMapOfCompHaus K X).uWeakHausdorffSpace_iff.mp
    inferInstance

/-- Functorial `k`-ification map `k(A) → k(B)` induced by a continuous map `f : C(A, B)`. -/
@[expose] def withGeneratedByTopologyMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) :
    C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) A,
      WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) B) :=
  f.continuous.continuousGeneratedBy.continuousMap

/-- Pointwise evaluation of `withGeneratedByTopologyMap`. -/
@[simp, grind =]
theorem withGeneratedByTopologyMap_apply {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B))
    (a : WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) A) :
    withGeneratedByTopologyMap f a =
      WithGeneratedByTopology.equiv.symm (f (WithGeneratedByTopology.equiv a)) :=
  rfl

/-- The `k`-ification counit `WithGeneratedByTopology (CompHaus.{u}) Y → Y` is a weak homotopy
equivalence (`ContinuousMap.IsWeakHomotopyEquivalence`). -/
theorem isWeakHomotopyEquivalence_withGeneratedByTopology_equiv (Y : Type u)
    [TopologicalSpace Y] :
    (⟨WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L),
      WithGeneratedByTopology.continuous_equiv⟩ :
      C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) Y, Y)).IsWeakHomotopyEquivalence := by
  let c : C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) Y, Y) :=
    ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  refine ⟨fun y ↦ ⟨WithGeneratedByTopology.equiv.symm y, ?_⟩, fun n x ↦ ?_⟩
  · simpa [c] using Joined.refl y
  · have : IsGeneratedBy (fun L : CompHaus.{u} ↦ L) (Fin n → I) :=
      isGeneratedBy_compHaus_of_compact_t2
    have : IsGeneratedBy (fun L : CompHaus.{u} ↦ L) (I × (Fin n → I)) :=
      isGeneratedBy_compHaus_of_compact_t2
    let liftLoop :
        GenLoop (Fin n) Y (c x) →
          GenLoop (Fin n) (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) Y) x := fun q ↦
      ⟨q.1.toGeneratedBy (fun L : CompHaus.{u} ↦ L), fun t ht ↦ by
        apply WithGeneratedByTopology.equiv.injective
        simpa [c] using q.2 t ht⟩
    let invFn : HomotopyGroup (Fin n) Y (c x) →
        HomotopyGroup (Fin n) (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) Y) x :=
      Quotient.lift (fun q ↦ ⟦liftLoop q⟧) fun q₁ q₂ ⟨H⟩ ↦ Quotient.sound ⟨{
        toHomotopy :=
          { toContinuousMap := H.toContinuousMap.toGeneratedBy (fun L : CompHaus.{u} ↦ L)
            map_zero_left := fun t ↦ by
              apply WithGeneratedByTopology.equiv.injective
              simp [liftLoop]
            map_one_left := fun t ↦ by
              apply WithGeneratedByTopology.equiv.injective
              simp [liftLoop] }
        prop' := fun s t ht ↦ by
          apply WithGeneratedByTopology.equiv.injective
          simpa [liftLoop] using H.prop s t ht }⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨invFn, ?_, ?_⟩
    · intro a
      induction a using Quotient.inductionOn with
      | _ p =>
        rw [HomotopyGroup.map_mk]
        change invFn ⟦GenLoop.map c rfl p⟧ = ⟦p⟧
        apply congrArg Quotient.mk'
        ext t
        change (liftLoop (GenLoop.map c rfl p) : GenLoop (Fin n) _ x).1 t = p.1 t
        dsimp [liftLoop]
        rw [ContinuousMap.toGeneratedBy_apply, GenLoop.coe_coe, GenLoop.map_apply]
        exact WithGeneratedByTopology.equiv.symm_apply_apply (p t)
    · intro b
      induction b using Quotient.inductionOn with
      | _ q =>
        change HomotopyGroup.map c rfl (⟦liftLoop q⟧) = ⟦q⟧
        rw [HomotopyGroup.map_mk]
        apply congrArg Quotient.mk'
        ext t
        rw [GenLoop.map_apply]
        change WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := Y)
            (q.1.toGeneratedBy (fun L : CompHaus.{u} ↦ L) t) = q t
        rw [ContinuousMap.toGeneratedBy_apply]
        exact WithGeneratedByTopology.equiv.apply_symm_apply (q t)

/-- `k`-ification preserves and reflects weak homotopy equivalences. -/
theorem isWeakHomotopyEquivalence_withGeneratedByTopologyMap_iff {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    (withGeneratedByTopologyMap f).IsWeakHomotopyEquivalence ↔ f.IsWeakHomotopyEquivalence := by
  let cA : C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) A, A) :=
    ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  let cB : C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) B, B) :=
    ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  have hcA := isWeakHomotopyEquivalence_withGeneratedByTopology_equiv A
  have hcB := isWeakHomotopyEquivalence_withGeneratedByTopology_equiv B
  have hsq : cB.comp (withGeneratedByTopologyMap f) = f.comp cA := by
    ext a
    exact WithGeneratedByTopology.equiv.apply_symm_apply _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ContinuousMap.IsWeakHomotopyEquivalence.of_precomp hcA (hsq ▸ hcB.comp h)
  · exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp hcB (hsq.symm ▸ h.comp hcA)

/-- `k`-ification preserves and reflects Serre fibrations (`TauCeti.TopCat.serreFibrations`). -/
theorem serreFibrations_withGeneratedByTopologyMap_iff {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    TauCeti.TopCat.serreFibrations (TopCat.ofHom (withGeneratedByTopologyMap f)) ↔
      TauCeti.TopCat.serreFibrations (TopCat.ofHom f) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube, TauCeti.TopCat.mem_serreFibrations_iff_cube]
  refine forall_congr' fun m ↦ ?_
  have : IsGeneratedBy (fun L : CompHaus.{u} ↦ L) (Fin m → I) :=
    isGeneratedBy_compHaus_of_compact_t2
  have : IsGeneratedBy (fun L : CompHaus.{u} ↦ L) (I × (Fin m → I)) :=
    isGeneratedBy_compHaus_of_compact_t2
  let cA := WithGeneratedByTopology.counit (fun L : CompHaus.{u} ↦ L) A
  let cB := WithGeneratedByTopology.counit (fun L : CompHaus.{u} ↦ L) B
  constructor
  · intro h g₀ H hH
    let g₀' := g₀.toGeneratedBy (fun L : CompHaus.{u} ↦ L)
    let H' := H.toGeneratedBy (fun L : CompHaus.{u} ↦ L)
    have hH' : ∀ a, H' (0, a) = withGeneratedByTopologyMap f (g₀' a) := fun a ↦ by
      apply (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := B)).injective
      simp [g₀', H', hH a]
    obtain ⟨G', hG', hG'₀⟩ := h g₀' H' hH'
    refine ⟨cA.comp G', funext fun x ↦ ?_, fun a ↦ ?_⟩
    · have hx := congrArg
        (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := B)) (congrFun hG' x)
      simpa [cA, H'] using hx
    · have ha := congrArg
        (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := A)) (hG'₀ a)
      simpa [cA, g₀'] using ha
  · intro h g₀' H' hH'
    let g₀ := cA.comp g₀'
    let H := cB.comp H'
    have hH : ∀ a, H (0, a) = f (g₀ a) := fun a ↦ by
      have ha := congrArg
        (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := B)) (hH' a)
      simpa [g₀, H, cA, cB] using ha
    obtain ⟨G, hG, hG₀⟩ := h g₀ H hH
    refine ⟨G.toGeneratedBy (fun L : CompHaus.{u} ↦ L), funext fun x ↦ ?_, fun a ↦ ?_⟩
    · apply (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := B)).injective
      change WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := B)
          (withGeneratedByTopologyMap f (G.toGeneratedBy (fun L : CompHaus.{u} ↦ L) x)) =
        WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := B) (H' x)
      rw [withGeneratedByTopologyMap_apply, ContinuousMap.toGeneratedBy_apply,
        Equiv.apply_symm_apply]
      have hx := congrFun hG x
      simpa [H, cB] using hx
    · apply (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := A)).injective
      change WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := A)
          (G.toGeneratedBy (fun L : CompHaus.{u} ↦ L) (0, a)) =
        WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := A) (g₀' a)
      rw [ContinuousMap.toGeneratedBy_apply,
        (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := A)).apply_symm_apply]
      simpa [g₀, cA] using hG₀ a

/-- `k`-ification preserves closed embeddings (`Topology.IsClosedEmbedding`). -/
theorem isClosedEmbedding_withGeneratedByTopologyMap {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (hf : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding (withGeneratedByTopologyMap f) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (withGeneratedByTopologyMap f).continuous ?_ fun F hF ↦ ?_
  · intro a₁ a₂ h
    apply WithGeneratedByTopology.equiv.injective
    apply hf.injective
    simpa using congrArg (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)) h
  · rw [WithGeneratedByTopology.isClosed_iff]
    intro L g
    let L' : Set L := g ⁻¹' Set.range f
    have hL'_closed : IsClosed L' := hf.isClosed_range.preimage g.continuous
    have : CompactSpace L' := isCompact_iff_compactSpace.mp hL'_closed.isCompact
    let e : A ≃ₜ Set.range f := hf.toIsEmbedding.toHomeomorph
    let hA : C(CompHaus.of L', A) :=
      ⟨fun x ↦ e.symm ⟨g x.1, x.2⟩,
        e.symm.continuous.comp ((g.continuous.comp continuous_subtype_val).subtype_mk _)⟩
    rw [WithGeneratedByTopology.isClosed_iff] at hF
    have hF_L' : IsClosed (hA ⁻¹' (WithGeneratedByTopology.equiv.symm ⁻¹' F)) := hF hA
    have himg : Subtype.val '' (hA ⁻¹' (WithGeneratedByTopology.equiv.symm ⁻¹' F)) =
        g ⁻¹' (WithGeneratedByTopology.equiv.symm ⁻¹' ((withGeneratedByTopologyMap f) '' F)) := by
      ext l
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨l', hl', hmem, rfl⟩
        refine ⟨WithGeneratedByTopology.equiv.symm (hA ⟨l', hl'⟩), hmem, ?_⟩
        apply WithGeneratedByTopology.equiv.injective
        rw [withGeneratedByTopologyMap_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨g l', hl'⟩)
      · rintro ⟨a, haF, ha⟩
        have ha' : f (WithGeneratedByTopology.equiv a) = g l := by
          simpa using congrArg (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)) ha
        have hl' : l ∈ L' := ⟨WithGeneratedByTopology.equiv a, ha'⟩
        refine ⟨l, hl', ?_, rfl⟩
        have h_eq : hA ⟨l, hl'⟩ = WithGeneratedByTopology.equiv a := by
          apply hf.injective
          exact (congrArg Subtype.val (e.apply_symm_apply ⟨g l, hl'⟩)).trans ha'.symm
        simpa [h_eq] using haF
    rw [← himg]
    exact hL'_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hF_L'

end KificationBridges

/-! ### 5. CGWH Mapping Space `cgwhMappingSpace` and Fixed-Point Bridges (Remark 3.5) -/

section CGWHMappingSpaces

/-- For a compact Hausdorff `G`-space `K` and a `G`-CGWH space `X`, `cgwhMappingSpace K X` is the
`k`-ified compact-open mapping space `WithGeneratedByTopology (CompHaus.{u}) C(K, X)` equipped with
its `u`-CGWH structure and continuous conjugation `G`-action (Remark 3.5). -/
@[expose] def cgwhMappingSpace {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    (X : GCGWHObj.{u, u} G) : GCGWHObj.{u, u} G :=
  let _ : UWeakHausdorffSpace.{u} C(K, X) := uWeakHausdorffSpace_continuousMap_of_compHaus
  let _ : UCGWHSpace.{u} (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X)) :=
    inferInstance
  let act : MulAction G (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X)) :=
    { smul g f := WithGeneratedByTopology.equiv.symm (conjAct g (WithGeneratedByTopology.equiv f))
      one_smul f := by
        change WithGeneratedByTopology.equiv.symm (conjAct 1 (WithGeneratedByTopology.equiv f)) = f
        apply WithGeneratedByTopology.equiv.injective
        simp
      mul_smul g₁ g₂ f := by
        change WithGeneratedByTopology.equiv.symm
            (conjAct (g₁ * g₂) (WithGeneratedByTopology.equiv f)) =
          WithGeneratedByTopology.equiv.symm
            (conjAct g₁ (WithGeneratedByTopology.equiv
              (WithGeneratedByTopology.equiv.symm
                (conjAct g₂ (WithGeneratedByTopology.equiv f)))))
        apply WithGeneratedByTopology.equiv.injective
        simp }
  let csmul : @ContinuousSMul G (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X))
      act.toSMul _ _ := by
    let _ : MulAction G (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X)) := act
    refine ⟨?_⟩
    let kMap := WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X)
    have : UCompactlyGeneratedSpace.{u} (G × kMap) :=
      Topology.uCompactlyGeneratedSpace_prod_of_compactSpace_left G
    have : IsGeneratedBy (fun L : CompHaus.{u} ↦ L) (G × kMap) := inferInstance
    change Continuous
      ((WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)).symm ∘
        fun p : G × kMap ↦ conjAct p.1 (WithGeneratedByTopology.equiv p.2))
    rw [IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun L : CompHaus.{u} ↦ L)]
    exact (continuous_conjAct (G := G) (K := K) (X := X)).comp
      (continuous_id.prodMap WithGeneratedByTopology.continuous_equiv)
  @GCGWHObj.mk G _ _
    (CGWHCat.of.{u, u} (WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X))) act csmul

/-- Evaluation of the conjugation `G`-action on `cgwhMappingSpace K X` via
`WithGeneratedByTopology.equiv`. -/
@[simp]
theorem equiv_cgwhMappingSpace_smul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X : GCGWHObj.{u, u} G} (g : G) (f : cgwhMappingSpace K X) :
    WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) (g • f) =
      conjAct g (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) f) :=
  rfl

/-- Post-composition by a `G`-equivariant continuous map `f : EquivariantMap G X Y` induces a
`G`-equivariant continuous map `cgwhMappingSpace K X → cgwhMappingSpace K Y`. -/
@[expose] def cgwhMappingSpacePostcomp {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : EquivariantMap G X Y) :
    EquivariantMap G (cgwhMappingSpace K X) (cgwhMappingSpace K Y) :=
  let post : C(C(K, X), C(K, Y)) :=
    ⟨fun φ : C(K, X) ↦ f.toContinuousMap.comp φ,
      ContinuousMap.continuous_postcomp f.toContinuousMap⟩
  let kpost : C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X),
      WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, Y)) :=
    withGeneratedByTopologyMap post
  { toContinuousMap := kpost
    map_smul' := fun g φ ↦ by
      apply (WithGeneratedByTopology.equiv
        (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, Y))).injective
      ext k
      change f (g • WithGeneratedByTopology.equiv
          (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) φ (g⁻¹ • k)) =
        g • f (WithGeneratedByTopology.equiv
          (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) φ (g⁻¹ • k))
      exact f.map_smul g _ }

/-- Evaluation of `cgwhMappingSpacePostcomp K f` via `WithGeneratedByTopology.equiv`. -/
@[simp]
theorem equiv_cgwhMappingSpacePostcomp_apply {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : EquivariantMap G X Y) (φ : cgwhMappingSpace K X) :
    WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, Y))
        (cgwhMappingSpacePostcomp K f φ) =
      f.toContinuousMap.comp
        (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) φ) :=
  rfl

private theorem isClosedEmbedding_continuousMap_postcomp {K X Y : Type*}
    [TopologicalSpace K] [LocallyCompactSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding
      (⟨fun g : C(K, X) ↦ f.comp g, ContinuousMap.continuous_postcomp f⟩ :
        C(C(K, X), C(K, Y))) := by
  let e : X ≃ₜ Set.range f := hf.toIsEmbedding.toHomeomorph
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (ContinuousMap.continuous_postcomp f)
    (fun g₁ g₂ h ↦ by ext k; exact hf.injective (DFunLike.congr_fun h k))
    fun F hF ↦ ?_
  let R : Set C(K, Y) := {g | ∀ k : K, g k ∈ Set.range f}
  have hR_closed : IsClosed R := by
    have heq : R = ⋂ k : K, (fun g : C(K, Y) ↦ g k) ⁻¹' Set.range f := by ext g; simp [R]
    rw [heq]
    exact isClosed_iInter fun k ↦ hf.isClosed_range.preimage (continuous_eval_const k)
  let Φ : R → C(K, X) := fun g ↦
    ⟨fun k ↦ e.symm ⟨g.1 k, g.2 k⟩, e.symm.continuous.comp (g.1.continuous.subtype_mk g.2)⟩
  have hΦ_cont : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact e.symm.continuous.comp
      ((continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)).subtype_mk
        fun (p : R × K) ↦ (p.1.2 : ∀ k : K, p.1.1 k ∈ Set.range f) p.2)
  have himg : (fun g : C(K, X) ↦ f.comp g) '' F = Subtype.val '' (Φ ⁻¹' F) := by
    ext g
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨g₀, hg₀F, rfl⟩
      refine ⟨f.comp g₀, fun k ↦ ⟨g₀ k, rfl⟩, ?_, rfl⟩
      convert hg₀F using 1
      ext k
      exact e.symm_apply_apply (g₀ k)
    · rintro ⟨g', hgR, hgF, rfl⟩
      refine ⟨Φ ⟨g', hgR⟩, hgF, ?_⟩
      ext k
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g' k, hgR k⟩)
  change IsClosed ((fun g : C(K, X) ↦ f.comp g) '' F)
  rw [himg]
  exact hR_closed.isClosedMap_subtype_val _ (hF.preimage hΦ_cont)

/-- If `f : EquivariantMap G X Y` is a closed embedding, then `cgwhMappingSpacePostcomp K f` is
also a closed embedding. -/
theorem isClosedEmbedding_cgwhMappingSpacePostcomp {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : EquivariantMap G X Y)
    (hf : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding (cgwhMappingSpacePostcomp K f) :=
  let post : C(C(K, X), C(K, Y)) :=
    ⟨fun φ : C(K, X) ↦ f.toContinuousMap.comp φ,
      ContinuousMap.continuous_postcomp f.toContinuousMap⟩
  isClosedEmbedding_withGeneratedByTopologyMap post
    (isClosedEmbedding_continuousMap_postcomp f.toContinuousMap hf)

/-- Post-composition `EquivariantMap H K X → EquivariantMap H K Y` induced by a `G`-equivariant
continuous map `f : EquivariantMap G X Y`. -/
@[expose] def equivariantMapPostcomp {G K X Y : Type*} [Group G]
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G K] [MulAction G X] [MulAction G Y]
    (H : Subgroup G) (f : EquivariantMap G X Y) :
    C(EquivariantMap H K X, EquivariantMap H K Y) where
  toFun φ := (f.restrictSubgroup H).comp φ
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp continuous_induced_dom

/-- Pointwise evaluation of `equivariantMapPostcomp`. -/
@[simp]
theorem equivariantMapPostcomp_apply {G K X Y : Type*} [Group G]
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G K] [MulAction G X] [MulAction G Y]
    (H : Subgroup G) (f : EquivariantMap G X Y) (φ : EquivariantMap H K X) :
    equivariantMapPostcomp H f φ = (f.restrictSubgroup H).comp φ :=
  rfl

/-- Homeomorphism identifying the `H`-fixed-point subspace of `cgwhMappingSpace K X` with the
`k`-ified space of `H`-equivariant continuous maps `EquivariantMap H K X`
(Remark 3.5). -/
def fixedPointsCgwhMappingSpaceHomeomorph {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X : GCGWHObj.{u, u} G} (H : Subgroup G) :
    MulAction.fixedPoints H (cgwhMappingSpace K X) ≃ₜ
      WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) (EquivariantMap H K X) := by
  let _ : UCompactlyGeneratedSpace.{u} (cgwhMappingSpace K X) :=
    (inferInstance : UCGWHSpace.{u} (cgwhMappingSpace K X)).toUCompactlyGeneratedSpace
  have hclosed : IsClosed (MulAction.fixedPoints H (cgwhMappingSpace K X)) :=
    isClosed_fixedPoints_of_uCGWHSpace H
  have : UCompactlyGeneratedSpace.{u} (MulAction.fixedPoints H (cgwhMappingSpace K X)) :=
    hclosed.uCompactlyGeneratedSpace
  have : IsGeneratedBy (fun L : CompHaus.{u} ↦ L)
      (MulAction.fixedPoints H (cgwhMappingSpace K X)) := inferInstance
  let eConj := fixedPointsConjContinuousMapHomeomorph (G := G) (K := K) (X := X) H
  let toSub : C(MulAction.fixedPoints H (cgwhMappingSpace K X),
      {f : C(K, X) // ∀ h : H, conjAct (h : G) f = f}) :=
    ⟨fun f ↦ ⟨WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) f.1,
        fun h ↦ congrArg (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
          (Y := C(K, X))) (f.2 h)⟩,
      ((WithGeneratedByTopology.continuous_equiv
        (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X))).comp continuous_subtype_val).subtype_mk _⟩
  let toRaw : C(MulAction.fixedPoints H (cgwhMappingSpace K X), EquivariantMap H K X) :=
    (eConj : C(_, _)).comp toSub
  let toFunCont := toRaw.toGeneratedBy (fun L : CompHaus.{u} ↦ L)
  let invRaw : C(EquivariantMap H K X, C(K, X)) :=
    ⟨fun f ↦ f.toContinuousMap, continuous_induced_dom⟩
  let kmap : C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) (EquivariantMap H K X),
      WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) C(K, X)) :=
    withGeneratedByTopologyMap invRaw
  let invFunCont : C(WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) (EquivariantMap H K X),
      MulAction.fixedPoints H (cgwhMappingSpace K X)) :=
    ⟨fun g ↦ ⟨kmap g, fun h ↦ by
        apply (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
          (Y := C(K, X))).injective
        exact (eConj.symm (WithGeneratedByTopology.equiv g)).2 h⟩,
      kmap.continuous.subtype_mk _⟩
  exact
    { toFun := toFunCont
      invFun := invFunCont
      left_inv := fun f ↦ Subtype.ext (by
        change kmap (toFunCont f) = f.1
        rw [show kmap (toFunCont f) =
            withGeneratedByTopologyMap invRaw (toRaw.toGeneratedBy _ f) from rfl,
          withGeneratedByTopologyMap_apply, ContinuousMap.toGeneratedBy_apply,
          (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
            (Y := EquivariantMap H K X)).apply_symm_apply]
        change WithGeneratedByTopology.equiv.symm ((eConj (toSub f)).toContinuousMap) = f.1
        rw [fixedPointsConjContinuousMapHomeomorph_toContinuousMap]
        exact (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
          (Y := C(K, X))).symm_apply_apply f.1)
      right_inv := fun g ↦ by
        apply (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
          (Y := EquivariantMap H K X)).injective
        change WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
            (Y := EquivariantMap H K X) (toRaw.toGeneratedBy _ (invFunCont g)) =
          WithGeneratedByTopology.equiv g
        rw [ContinuousMap.toGeneratedBy_apply,
          (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
            (Y := EquivariantMap H K X)).apply_symm_apply]
        refine EquivariantMap.ext fun k ↦ ?_
        change (eConj (toSub (invFunCont g))).toContinuousMap k =
          (WithGeneratedByTopology.equiv g) k
        rw [fixedPointsConjContinuousMapHomeomorph_toContinuousMap]
        change (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X))
            (kmap g)) k = (WithGeneratedByTopology.equiv g) k
        rw [show kmap g = withGeneratedByTopologyMap invRaw g from rfl,
          withGeneratedByTopologyMap_apply,
          (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
            (Y := C(K, X))).apply_symm_apply]
        rfl
      continuous_toFun := toFunCont.continuous
      continuous_invFun := invFunCont.continuous }

/-- Pointwise evaluation of `fixedPointsCgwhMappingSpaceHomeomorph` after forgetting `k`-ification.
-/
@[simp]
theorem equiv_fixedPointsCgwhMappingSpaceHomeomorph_apply {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X : GCGWHObj.{u, u} G} (H : Subgroup G)
    (φ : MulAction.fixedPoints H (cgwhMappingSpace K X)) (k : K) :
    (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
        (Y := EquivariantMap H K X)
        (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X) H φ)) k =
      (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
        (Y := C(K, X)) φ.1) k := by
  have h1 : fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X) H φ =
      (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
        (Y := EquivariantMap H K X)).symm
        (fixedPointsConjContinuousMapHomeomorph (G := G) (K := K) (X := X) H
          ⟨WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, X)) φ.1,
            fun h ↦ congrArg (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
              (Y := C(K, X))) (φ.2 h)⟩) :=
    ContinuousMap.toGeneratedBy_apply _ φ
  rw [h1, (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
    (Y := EquivariantMap H K X)).apply_symm_apply]; rfl

/-- Naturality of `fixedPointsCgwhMappingSpaceHomeomorph` with respect to
`cgwhMappingSpacePostcomp`. -/
theorem fixedPointsCgwhMappingSpaceHomeomorph_comp_fixedPointMap {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : EquivariantMap G X Y) (H : Subgroup G) :
    (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := Y) H :
      C(MulAction.fixedPoints H (cgwhMappingSpace K Y),
        WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) (EquivariantMap H K Y))).comp
        ((cgwhMappingSpacePostcomp K f).fixedPointMap H) =
      (withGeneratedByTopologyMap (equivariantMapPostcomp (K := K) H f)).comp
        (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X) H :
          C(MulAction.fixedPoints H (cgwhMappingSpace K X),
            WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) (EquivariantMap H K X))) := by
  ext φ
  refine (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
    (Y := EquivariantMap H K Y)).injective (EquivariantMap.ext fun k ↦ ?_)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  change (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
      (Y := EquivariantMap H K Y) (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := Y) H
        ((cgwhMappingSpacePostcomp K f).fixedPointMap H φ))) k =
    (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := EquivariantMap H K Y)
      (withGeneratedByTopologyMap (equivariantMapPostcomp (K := K) H f)
        (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X) H φ))) k
  rw [equiv_fixedPointsCgwhMappingSpaceHomeomorph_apply, withGeneratedByTopologyMap_apply,
    (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L)
      (Y := EquivariantMap H K Y)).apply_symm_apply]
  change (WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := C(K, Y))
      (cgwhMappingSpacePostcomp K f φ.1)) k =
    f ((WithGeneratedByTopology.equiv (X := fun L : CompHaus.{u} ↦ L) (Y := EquivariantMap H K X)
      (fixedPointsCgwhMappingSpaceHomeomorph (K := K) (X := X) H φ)) k)
  rw [equiv_cgwhMappingSpacePostcomp_apply, equiv_fixedPointsCgwhMappingSpaceHomeomorph_apply]; rfl

/-- `(cgwhMappingSpacePostcomp K f)^H` is a weak homotopy equivalence if and only if
`equivariantMapPostcomp H f` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_fixedPoints_cgwhMappingSpacePostcomp_iff {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : EquivariantMap G X Y) (H : Subgroup G) :
    ((cgwhMappingSpacePostcomp K f).fixedPointMap H).IsWeakHomotopyEquivalence ↔
      (equivariantMapPostcomp (K := K) H f).IsWeakHomotopyEquivalence := by
  let eX := fixedPointsCgwhMappingSpaceHomeomorph (G := G) (K := K) (X := X) H
  let eY := fixedPointsCgwhMappingSpaceHomeomorph (G := G) (K := K) (X := Y) H
  have heX := eX.toHomotopyEquiv.isWeakHomotopyEquivalence
  have heY := eY.toHomotopyEquiv.isWeakHomotopyEquivalence
  have hsq := fixedPointsCgwhMappingSpaceHomeomorph_comp_fixedPointMap (K := K) f H
  refine Iff.trans ?_
    (isWeakHomotopyEquivalence_withGeneratedByTopologyMap_iff (equivariantMapPostcomp (K := K) H f))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ContinuousMap.IsWeakHomotopyEquivalence.of_precomp heX (hsq ▸ heY.comp h)
  · exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp heY (hsq.symm ▸ h.comp heX)

/-- `(cgwhMappingSpacePostcomp K f)^H` is a Serre fibration if and only if
`equivariantMapPostcomp H f` is a Serre fibration. -/
theorem serreFibrations_fixedPoints_cgwhMappingSpacePostcomp_iff {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {X Y : GCGWHObj.{u, u} G} (f : EquivariantMap G X Y) (H : Subgroup G) :
    TauCeti.TopCat.serreFibrations
        (TopCat.ofHom ((cgwhMappingSpacePostcomp K f).fixedPointMap H)) ↔
      TauCeti.TopCat.serreFibrations
        (TopCat.ofHom (equivariantMapPostcomp (K := K) H f)) := by
  let eX := fixedPointsCgwhMappingSpaceHomeomorph (G := G) (K := K) (X := X) H
  let eY := fixedPointsCgwhMappingSpaceHomeomorph (G := G) (K := K) (X := Y) H
  let iso :
      Arrow.mk (TopCat.ofHom ((cgwhMappingSpacePostcomp K f).fixedPointMap H)) ≅
        Arrow.mk (TopCat.ofHom
          (withGeneratedByTopologyMap (equivariantMapPostcomp (K := K) H f))) :=
    Arrow.isoMk (TopCat.isoOfHomeo eX) (TopCat.isoOfHomeo eY) (by
      ext φ
      exact (ConcreteCategory.congr_hom
        (congrArg TopCat.ofHom
          (fixedPointsCgwhMappingSpaceHomeomorph_comp_fixedPointMap (K := K) f H)) φ).symm)
  rw [← serreFibrations_withGeneratedByTopologyMap_iff (equivariantMapPostcomp (K := K) H f)]
  exact TauCeti.TopCat.serreFibrations.arrow_mk_iso_iff iso

end CGWHMappingSpaces

/-! ### 6. Equivariant Homotopy Groups `π_k^H(X, x)` -/

section EquivariantHomotopyGroups

section Defs

variable {G : Type*} [Group G] (H : Subgroup G) (X : Type*) [TopologicalSpace X] [MulAction G X]

/-- For a subgroup `H ≤ G`, a `G`-space `X`, and a `G`-fixed point `x ∈ MulAction.fixedPoints G X`,
the `k`-th `H`-equivariant homotopy group is `π_k^H(X, x) := π_k(X^H, x)`. -/
@[expose] def equivariantHomotopyGroup (k : ℕ) (x : MulAction.fixedPoints G X) : Type _ :=
  HomotopyGroup (Fin k) (MulAction.fixedPoints H X) ⟨x.1, fun h ↦ x.2 h⟩

/-- Definitional unfolding of `equivariantHomotopyGroup` as the `k`-th homotopy group of `X^H`. -/
theorem equivariantHomotopyGroup_def (k : ℕ) (x : MulAction.fixedPoints G X) :
    equivariantHomotopyGroup H X k x =
      HomotopyGroup (Fin k) (MulAction.fixedPoints H X) ⟨x.1, fun h ↦ x.2 h⟩ :=
  rfl

noncomputable instance (m : ℕ) (x : MulAction.fixedPoints G X) :
    Group (equivariantHomotopyGroup H X (m + 1) x) :=
  HomotopyGroup.group (Fin (m + 1))

end Defs

section Map

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

/-- Induced map `π_k^H(X, x) → π_k^H(Y, f x)` on equivariant homotopy groups for a `G`-equivariant
continuous map `f : EquivariantMap G X Y`. -/
@[expose]
noncomputable def equivariantHomotopyGroupMap (k : ℕ) (H : Subgroup G)
    (f : EquivariantMap G X Y) (x : MulAction.fixedPoints G X) :
    equivariantHomotopyGroup H X k x →
      equivariantHomotopyGroup H Y k ⟨f x.1, fun g ↦ by
        rw [← f.map_smul g x.1]
        exact congrArg f (x.2 g)⟩ :=
  HomotopyGroup.map (f.fixedPointMap H) rfl

end Map

end EquivariantHomotopyGroups

end Papers.arxiv_2508_19037
