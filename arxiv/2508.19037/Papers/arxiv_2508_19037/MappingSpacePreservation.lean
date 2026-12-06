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

public import Papers.arxiv_2508_19037.EquivariantMappingSpaces
public import PaperLib.Topology.CWComplex.EquivariantRestriction
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import Mathlib.Topology.CompactOpen

/-!
# Preservation of `G`-Weak Equivalences and `G`-Fibrations by Compact `G`-CW Mapping Spaces

This module proves that for a compact finite-dimensional real Lie group `G` and a compact `G`-CW
complex `K` (presented either by `TopologicalSpace.EquivariantFiniteCWSkeleton G d K` or by
`[CompactSpace K]` together with `TopologicalSpace.EquivariantCWPresentation G K`), post-composition
on the equivariant mapping spaces `EquivariantMap H K -` preserves both standard `G`-weak homotopy
equivalences (`standardGWeakEquivalences G`) and standard `G`-Serre fibrations
(`standardGFibrations G`) for every closed subgroup `H ≤ G`, with no auxiliary subgroup-specific
skeleton hypothesis.

## Main declarations

- `Papers.arxiv_2508_19037.equivariantMapPostcompH`,
  `Papers.arxiv_2508_19037.equivariantMapProdCompactHomeomorph`: continuous post-composition on
  `EquivariantMap H K -` and the compact-Hausdorff exponential homeomorphism
  `EquivariantMap H (A × Y) Z ≃ₜ C(Y, EquivariantMap H A Z)`.
- `Papers.arxiv_2508_19037.cellInclSD`, `Papers.arxiv_2508_19037.serreFibrations_pi`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_pushout_equivariantMap_step`,
  `Papers.arxiv_2508_19037.serreFibrations_pushout_equivariantMap_step`: unified cellular
  pushout step lemmas for weak homotopy equivalences and Serre fibrations on `EquivariantMap H -`.
- `Papers.arxiv_2508_19037.serreFibrations_equivariantMap_postcomp_of_H_skeleton`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_equivariantMap_postcomp_of_H_skeleton`:
  standard-axiom preservation for finite `H`-CW skeletons over compact Hausdorff groups `H`.
- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_equivariantMap_postcomp_of_finiteGCW`,
  `Papers.arxiv_2508_19037.serreFibrations_equivariantMap_postcomp_of_finiteGCW`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_equivariantMap_postcomp_of_compactGCW`,
  `Papers.arxiv_2508_19037.serreFibrations_equivariantMap_postcomp_of_compactGCW`,
  `Papers.arxiv_2508_19037.mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_finiteGCW`,
  `Papers.arxiv_2508_19037.mappingSpaceFunctor_map_mem_standardGFibrations_of_finiteGCW`,
  `Papers.arxiv_2508_19037.mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_compactGCW`,
  `Papers.arxiv_2508_19037.mappingSpaceFunctor_map_mem_standardGFibrations_of_compactGCW`:
  compact Lie group `G`-CW mapping-space preservation theorems (via Illman's homogeneous-space
  restriction theorem `TopologicalSpace.illman_homogeneous_space_equivariantFiniteCWSkeleton`).

Sections 1–3 are proved under standard Lean axioms; Section 4 uses
`TopologicalSpace.illman_homogeneous_space_equivariantFiniteCWSkeleton`.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology unitInterval
open scoped Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. Post-Composition and Compact-Hausdorff Exponential Homeomorphism -/

section ProductExponential

/-- Continuous post-composition map `EquivariantMap H K X → EquivariantMap H K Y` induced by an
`H`-equivariant continuous map `f : EquivariantMap H X Y`. -/
@[expose]
def equivariantMapPostcompH {H K X Y : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    [SMul H K] [SMul H X] [SMul H Y]
    (f : EquivariantMap H X Y) :
    C(EquivariantMap H K X, EquivariantMap H K Y) where
  toFun φ := f.comp φ
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp continuous_induced_dom

/-- Pointwise evaluation of `equivariantMapPostcompH`. -/
@[simp, grind =]
theorem equivariantMapPostcompH_apply {H K X Y : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    [SMul H K] [SMul H X] [SMul H Y]
    (f : EquivariantMap H X Y) (φ : EquivariantMap H K X) :
    equivariantMapPostcompH (K := K) f φ = f.comp φ :=
  rfl

/-- Compact-Hausdorff exponential homeomorphism
`EquivariantMap H (A × Y) Z ≃ₜ C(Y, EquivariantMap H A Z)` where `H` acts on the left factor `A`
and trivially on `Y`. -/
def equivariantMapProdCompactHomeomorph
    (H : Type u) [Group H]
    (A : Type u) [TopologicalSpace A] [CompactSpace A] [T2Space A] [MulAction H A]
    (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
    @EquivariantMap H (A × Y) Z _ _ (EquivariantCW.prodLeftMulAction H A Y).toSMul _ ≃ₜ
      C(Y, EquivariantMap H A Z) where
  toFun φ :=
    { toFun := fun y ↦
        { toContinuousMap :=
            ⟨fun a ↦ φ (a, y),
              (@EquivariantMap.continuous H (A × Y) Z _ _
                (EquivariantCW.prodLeftMulAction H A Y).toSMul _ φ).comp
                (continuous_id.prodMk continuous_const)⟩
          map_smul' := fun h a ↦
            @EquivariantMap.map_smul H (A × Y) Z _ _
              (EquivariantCW.prodLeftMulAction H A Y).toSMul _ φ h (a, y) }
      continuous_toFun := by
        rw [continuous_induced_rng]
        exact ContinuousMap.continuous_of_continuous_uncurry _
          ((@EquivariantMap.continuous H (A × Y) Z _ _
            (EquivariantCW.prodLeftMulAction H A Y).toSMul _ φ).comp continuous_swap) }
  invFun ψ := by
    let _ : MulAction H (A × Y) := EquivariantCW.prodLeftMulAction H A Y
    exact
      { toContinuousMap :=
          ⟨fun p : A × Y ↦ (ψ p.2) p.1,
            continuous_eval.comp
              (((continuous_induced_dom (f := fun f : EquivariantMap H A Z ↦
                f.toContinuousMap)).comp (ψ.continuous.comp continuous_snd)).prodMk
                continuous_fst)⟩
        map_smul' := fun h p ↦ (ψ p.2).map_smul h p.1 }
  left_inv φ := by
    let _ : MulAction H (A × Y) := EquivariantCW.prodLeftMulAction H A Y
    exact EquivariantMap.ext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := by ext _ _; rfl
  continuous_toFun := by
    let _ : MulAction H (A × Y) := EquivariantCW.prodLeftMulAction H A Y
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    rw [continuous_induced_rng]
    exact ContinuousMap.continuous_of_continuous_uncurry _ <| continuous_eval.comp
      (((continuous_induced_dom (f := fun f : @EquivariantMap H (A × Y) Z _ _
        (EquivariantCW.prodLeftMulAction H A Y).toSMul _ ↦ f.toContinuousMap)).comp
        (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  continuous_invFun := by
    let _ : MulAction H (A × Y) := EquivariantCW.prodLeftMulAction H A Y
    rw [continuous_induced_rng]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_eval.comp
      (((continuous_induced_dom (f := fun f : EquivariantMap H A Z ↦
        f.toContinuousMap)).comp
        (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
        (continuous_fst.comp continuous_snd))

/-- Forward evaluation formula for `equivariantMapProdCompactHomeomorph`. -/
@[simp, grind =]
theorem equivariantMapProdCompactHomeomorph_apply
    (H : Type u) [Group H]
    (A : Type u) [TopologicalSpace A] [CompactSpace A] [T2Space A] [MulAction H A]
    (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (Z : Type u) [TopologicalSpace Z] [MulAction H Z]
    (φ : @EquivariantMap H (A × Y) Z _ _ (EquivariantCW.prodLeftMulAction H A Y).toSMul _)
    (y : Y) (a : A) :
    equivariantMapProdCompactHomeomorph H A Y Z φ y a = φ (a, y) := by
  rfl

/-- Inverse evaluation formula for `equivariantMapProdCompactHomeomorph`. -/
@[simp, grind =]
theorem equivariantMapProdCompactHomeomorph_symm_apply
    (H : Type u) [Group H]
    (A : Type u) [TopologicalSpace A] [CompactSpace A] [T2Space A] [MulAction H A]
    (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (Z : Type u) [TopologicalSpace Z] [MulAction H Z]
    (ψ : C(Y, EquivariantMap H A Z)) (p : A × Y) :
    (equivariantMapProdCompactHomeomorph H A Y Z).symm ψ p = ψ p.2 p.1 := by
  rfl

end ProductExponential

/-! ### 2. Unified Cellular Pushout Step Lemmas for Weak Equivalences and Serre Fibrations -/

section PushoutSteps

private theorem isWeakHomotopyEquivalence_of_homeomorph_comm {X₁ Y₁ X₂ Y₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace Y₁] [TopologicalSpace X₂] [TopologicalSpace Y₂]
    (f₁ : C(X₁, Y₁)) (f₂ : C(X₂, Y₂)) (eX : X₁ ≃ₜ X₂) (eY : Y₁ ≃ₜ Y₂)
    (hcomm : ∀ x : X₁, eY (f₁ x) = f₂ (eX x)) (hf₂ : f₂.IsWeakHomotopyEquivalence) :
    f₁.IsWeakHomotopyEquivalence :=
  ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
    eY.toHomotopyEquiv.isWeakHomotopyEquivalence
    ((ContinuousMap.ext hcomm :
      (⟨eY, eY.continuous⟩ : C(Y₁, Y₂)).comp f₁ = f₂.comp ⟨eX, eX.continuous⟩) ▸
      hf₂.comp eX.toHomotopyEquiv.isWeakHomotopyEquivalence)

private theorem serreFibrations_of_homeomorph_comm {E₁ B₁ E₂ B₂ : Type u}
    [TopologicalSpace E₁] [TopologicalSpace B₁] [TopologicalSpace E₂] [TopologicalSpace B₂]
    (p₁ : C(E₁, B₁)) (p₂ : C(E₂, B₂)) (eE : E₁ ≃ₜ E₂) (eB : B₁ ≃ₜ B₂)
    (hcomm : ∀ x : E₁, eB (p₁ x) = p₂ (eE x))
    (hp₂ : TauCeti.TopCat.serreFibrations (TopCat.ofHom p₂)) :
    TauCeti.TopCat.serreFibrations (TopCat.ofHom p₁) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro m f H hH
  obtain ⟨G₂, hG₂_proj, hG₂_zero⟩ :=
    TauCeti.TopCat.mem_serreFibrations_iff_cube.1 hp₂ m
      ⟨fun q ↦ eE (f q), eE.continuous.comp f.continuous⟩
      ⟨fun z ↦ eB (H z), eB.continuous.comp H.continuous⟩
      fun q ↦ by change eB (H (0, q)) = p₂ (eE (f q)); rw [hH q]; exact hcomm (f q)
  refine ⟨⟨fun z ↦ eE.symm (G₂ z), eE.symm.continuous.comp G₂.continuous⟩, ?_, fun q ↦ ?_⟩
  · funext z
    apply eB.injective
    change eB (p₁ (eE.symm (G₂ z))) = eB (H z)
    rw [hcomm, eE.apply_symm_apply]
    exact congrFun hG₂_proj z
  · change eE.symm (G₂ (0, q)) = f q
    rw [hG₂_zero q]
    exact eE.symm_apply_apply (f q)

/-- Arbitrary products of Serre fibrations are Serre fibrations. -/
theorem serreFibrations_pi {J : Type*}
    {E B : J → Type u} [∀ j, TopologicalSpace (E j)] [∀ j, TopologicalSpace (B j)]
    (p : ∀ j, C(E j, B j))
    (hp : ∀ j, TauCeti.TopCat.serreFibrations (TopCat.ofHom (p j))) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom
        (⟨Pi.map fun j ↦ p j,
          continuous_pi fun j ↦ (p j).continuous.comp (continuous_apply j)⟩ :
          C(Π j, E j, Π j, B j))) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro m f H hH
  have hlift : ∀ j : J, ∃ Gj : C(I × (Fin m → I), E j),
      (∀ z : I × (Fin m → I), p j (Gj z) = H z j) ∧
      (∀ q : Fin m → I, Gj (0, q) = f q j) := fun j ↦ by
    obtain ⟨Gj, hproj, h0⟩ := TauCeti.TopCat.mem_serreFibrations_iff_cube.1 (hp j) m
      ⟨fun q ↦ f q j, (continuous_apply j).comp f.continuous⟩
      ⟨fun z ↦ H z j, (continuous_apply j).comp H.continuous⟩
      fun q ↦ congrFun (hH q) j
    exact ⟨Gj, fun z ↦ congrFun hproj z, h0⟩
  choose Gj hGj_proj hGj_zero using hlift
  refine ⟨⟨fun z j ↦ Gj j z, continuous_pi fun j ↦ (Gj j).continuous⟩, ?_, fun q ↦ ?_⟩
  · funext z j; exact hGj_proj j z
  · funext j; exact hGj_zero j q

private lemma compactSpace_ulift_stdSphere_aux (k : ℕ) :
    CompactSpace (ULift.{u} (StdSphere k)) :=
  have : CompactSpace (StdSphere k) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  Homeomorph.ulift.symm.compactSpace

private lemma compactSpace_ulift_stdClosedBall_aux (k : ℕ) :
    CompactSpace (ULift.{u} (StdClosedBall k)) :=
  have : CompactSpace (StdClosedBall k) :=
    isCompact_iff_compactSpace.mp
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  Homeomorph.ulift.symm.compactSpace

/-- Canonical boundary inclusion
`Σ j, A j × ULift S^k → Σ j, A j × ULift D^{k+1}` for a family of `H`-spaces `A j`. -/
@[expose]
def cellInclSD {J : Type u} (A : J → Type u) [∀ j, TopologicalSpace (A j)] (k : ℕ) :
    C(Σ j : J, A j × ULift.{u} (StdSphere k),
      Σ j : J, A j × ULift.{u} (StdClosedBall k)) where
  toFun := Sigma.map id fun _ ↦ Prod.map id (uliftSphereToBall k)
  continuous_toFun :=
    Continuous.sigma_map fun _ ↦ continuous_id.prodMap (uliftSphereToBall k).continuous

/-- Pointwise evaluation of `cellInclSD`. -/
@[simp, grind =]
theorem cellInclSD_apply {J : Type u} (A : J → Type u) [∀ j, TopologicalSpace (A j)] (k : ℕ)
    (p : Σ j : J, A j × ULift.{u} (StdSphere k)) :
    cellInclSD A k p = ⟨p.1, p.2.1, uliftSphereToBall k p.2.2⟩ :=
  rfl

private def cellDHomeo {H : Type u} [Group H]
    {J : Type u} (A : J → Type u) [∀ j, TopologicalSpace (A j)]
    [∀ j, CompactSpace (A j)] [∀ j, T2Space (A j)] [∀ j, MulAction H (A j)]
    (k : ℕ) (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
    @EquivariantMap H (Σ j : J, A j × ULift.{u} (StdClosedBall k)) Z _ _
        (@EquivariantCW.sigmaMulAction H _ J _
          (fun j ↦ EquivariantCW.prodLeftMulAction H (A j)
            (ULift.{u} (StdClosedBall k)))).toSMul _ ≃ₜ
      Π j : J, C(ULift.{u} (StdClosedBall k), EquivariantMap H (A j) Z) :=
  have : CompactSpace (ULift.{u} (StdClosedBall k)) := compactSpace_ulift_stdClosedBall_aux k
  have : ∀ j : J, LocallyCompactSpace (A j × ULift.{u} (StdClosedBall k)) := fun _ ↦ inferInstance
  (@equivariantMapSigmaHomeomorph H _ J
    (fun j ↦ A j × ULift.{u} (StdClosedBall k)) _ _
    (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) _) Z _ _).trans
    (Homeomorph.piCongrRight fun j ↦
      equivariantMapProdCompactHomeomorph H (A j) (ULift.{u} (StdClosedBall k)) Z)

private def cellSHomeo {H : Type u} [Group H]
    {J : Type u} (A : J → Type u) [∀ j, TopologicalSpace (A j)]
    [∀ j, CompactSpace (A j)] [∀ j, T2Space (A j)] [∀ j, MulAction H (A j)]
    (k : ℕ) (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
    @EquivariantMap H (Σ j : J, A j × ULift.{u} (StdSphere k)) Z _ _
        (@EquivariantCW.sigmaMulAction H _ J _
          (fun j ↦ EquivariantCW.prodLeftMulAction H (A j)
            (ULift.{u} (StdSphere k)))).toSMul _ ≃ₜ
      Π j : J, C(ULift.{u} (StdSphere k), EquivariantMap H (A j) Z) :=
  have : CompactSpace (ULift.{u} (StdSphere k)) := compactSpace_ulift_stdSphere_aux k
  have : ∀ j : J, LocallyCompactSpace (A j × ULift.{u} (StdSphere k)) := fun _ ↦ inferInstance
  (@equivariantMapSigmaHomeomorph H _ J
    (fun j ↦ A j × ULift.{u} (StdSphere k)) _ _
    (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) _) Z _ _).trans
    (Homeomorph.piCongrRight fun j ↦
      equivariantMapProdCompactHomeomorph H (A j) (ULift.{u} (StdSphere k)) Z)

section CellularPushoutData

variable {H : Type u} [Group H]
  {J : Type u} [Finite J] (A : J → Type u) [∀ j, TopologicalSpace (A j)]
  [∀ j, CompactSpace (A j)] [∀ j, T2Space (A j)] [∀ j, MulAction H (A j)]
  {k : ℕ}
  {KPrev KNext : Type u} [TopologicalSpace KPrev] [CompactSpace KPrev] [T2Space KPrev]
  [MulAction H KPrev] [TopologicalSpace KNext] [T2Space KNext] [MulAction H KNext]
  (attach : @EquivariantMap H (Σ j : J, A j × ULift.{u} (StdSphere k)) KPrev _ _
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdSphere k)))).toSMul _)
  (inl : EquivariantMap H KPrev KNext)
  (inr : @EquivariantMap H (Σ j : J, A j × ULift.{u} (StdClosedBall k)) KNext _ _
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdClosedBall k)))).toSMul _)
  (hpo : IsPushout
    (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KPrev _ _
      (@EquivariantCW.sigmaMulAction H _ J _
        (fun j ↦ EquivariantCW.prodLeftMulAction H (A j)
          (ULift.{u} (StdSphere k)))).toSMul _ attach))
    (TopCat.ofHom (cellInclSD A k))
    (TopCat.ofHom inl.toContinuousMap)
    (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KNext _ _
      (@EquivariantCW.sigmaMulAction H _ J _
        (fun j ↦ EquivariantCW.prodLeftMulAction H (A j)
          (ULift.{u} (StdClosedBall k)))).toSMul _ inr)))

include hpo

private noncomputable def pushoutEquivariantPullbackHomeo
    (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
    EquivariantMap H KNext Z ≃ₜ
      { q : EquivariantMap H KPrev Z ×
          @EquivariantMap H (Σ j : J, A j × ULift.{u} (StdClosedBall k)) Z _ _
            (@EquivariantCW.sigmaMulAction H _ J _
              (fun j ↦ EquivariantCW.prodLeftMulAction H (A j)
                (ULift.{u} (StdClosedBall k)))).toSMul _ //
        q.1.toContinuousMap.comp
          (@EquivariantMap.toContinuousMap H _ KPrev _ _
            (@EquivariantCW.sigmaMulAction H _ J _
              (fun j ↦ EquivariantCW.prodLeftMulAction H (A j)
                (ULift.{u} (StdSphere k)))).toSMul _ attach) =
          (@EquivariantMap.toContinuousMap H _ Z _ _
            (@EquivariantCW.sigmaMulAction H _ J _
              (fun j ↦ EquivariantCW.prodLeftMulAction H (A j)
                (ULift.{u} (StdClosedBall k)))).toSMul _ q.2).comp (cellInclSD A k) } := by
  let SCell := Σ j : J, A j × ULift.{u} (StdSphere k)
  let DCell := Σ j : J, A j × ULift.{u} (StdClosedBall k)
  let smulS : SMul H SCell :=
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdSphere k)))).toSMul
  let smulD : SMul H DCell :=
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdClosedBall k)))).toSMul
  let pbObj := { q : EquivariantMap H KPrev Z × @EquivariantMap H DCell Z _ _ smulD _ //
    q.1.toContinuousMap.comp (@EquivariantMap.toContinuousMap H SCell KPrev _ _ smulS _ attach) =
      (@EquivariantMap.toContinuousMap H DCell Z _ _ smulD _ q.2).comp (cellInclSD A k) }
  have : CompactSpace (ULift.{u} (StdClosedBall k)) := compactSpace_ulift_stdClosedBall_aux k
  have : CompactSpace DCell := inferInstance
  have : T2Space DCell := inferInstance
  have : LocallyCompactSpace KPrev := inferInstance
  have : LocallyCompactSpace DCell := inferInstance
  have hq_push : Topology.IsQuotientMap
      (Sum.elim (TopCat.ofHom inl.toContinuousMap)
        (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KNext _ _ smulD _ inr)) :
        KPrev ⊕ DCell → KNext) :=
    isQuotientMap_pushout_sumElim hpo
  let pbCoc (q : pbObj) :
      PushoutCocone
        (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KPrev _ _ smulS _ attach))
        (TopCat.ofHom (cellInclSD A k)) :=
    PushoutCocone.mk (TopCat.ofHom q.1.1.toContinuousMap)
      (TopCat.ofHom (@EquivariantMap.toContinuousMap H DCell Z _ _ smulD _ q.1.2))
      (by ext z; exact DFunLike.congr_fun q.2 z)
  have hmem : ∀ φ : EquivariantMap H KNext Z,
      (φ.comp inl).toContinuousMap.comp attach.toContinuousMap =
        (@EquivariantMap.comp H DCell KNext Z _ _ _ smulD _ _ φ inr).toContinuousMap.comp
          (cellInclSD A k) := fun φ ↦ by
    ext z; exact congrArg φ (ConcreteCategory.congr_hom hpo.w z)
  exact
    { toFun := fun φ ↦
        ⟨(φ.comp inl, @EquivariantMap.comp H DCell KNext Z _ _ _ smulD _ _ φ inr), hmem φ⟩
      invFun := fun q ↦
        { toContinuousMap := (hpo.isColimit.desc (pbCoc q)).hom
          map_smul' := fun h x ↦ by
            let descMap : C(KNext, Z) := (hpo.isColimit.desc (pbCoc q)).hom
            obtain ⟨z, rfl⟩ := hq_push.surjective x
            rcases z with x₁ | x₂
            · have h1 : descMap (inl x₁) = q.1.1 x₁ :=
                ConcreteCategory.congr_hom (hpo.isColimit.fac (pbCoc q) WalkingSpan.left) x₁
              have h2 : descMap (inl (h • x₁)) = q.1.1 (h • x₁) :=
                ConcreteCategory.congr_hom
                  (hpo.isColimit.fac (pbCoc q) WalkingSpan.left) (h • x₁)
              change descMap (h • inl x₁) = h • descMap (inl x₁)
              rw [← inl.map_smul, h2, h1, q.1.1.map_smul]
            · have h1 : descMap (inr x₂) = q.1.2 x₂ :=
                ConcreteCategory.congr_hom (hpo.isColimit.fac (pbCoc q) WalkingSpan.right) x₂
              have h2 : descMap (inr (h • x₂)) = q.1.2 (h • x₂) :=
                ConcreteCategory.congr_hom
                  (hpo.isColimit.fac (pbCoc q) WalkingSpan.right) (h • x₂)
              have hinr_s := @EquivariantMap.map_smul H DCell KNext _ _ smulD _ inr h x₂
              have hq2_s := @EquivariantMap.map_smul H DCell Z _ _ smulD _ q.1.2 h x₂
              change descMap (h • inr x₂) = h • descMap (inr x₂)
              rw [← hinr_s, h2, h1, hq2_s] }
      left_inv := fun φ ↦ EquivariantMap.ext fun x ↦
        (ConcreteCategory.congr_hom
          (hpo.isColimit.uniq
            (PushoutCocone.mk (TopCat.ofHom (φ.comp inl).toContinuousMap)
              (TopCat.ofHom (@EquivariantMap.toContinuousMap H DCell Z _ _ smulD _
                (@EquivariantMap.comp H DCell KNext Z _ _ _ smulD _ _ φ inr))) _)
            (TopCat.ofHom φ.toContinuousMap)
            fun s ↦ by rcases s with _ | _ | _ <;> ext w <;> rfl) x).symm
      right_inv := fun q ↦ Subtype.ext <| Prod.ext
        (EquivariantMap.ext fun x₁ ↦
          ConcreteCategory.congr_hom (hpo.isColimit.fac (pbCoc q) WalkingSpan.left) x₁)
        (@EquivariantMap.ext H DCell Z _ _ smulD _ _ _ fun x₂ ↦
          ConcreteCategory.congr_hom (hpo.isColimit.fac (pbCoc q) WalkingSpan.right) x₂)
      continuous_toFun :=
        ((by rw [continuous_induced_rng]
             exact (ContinuousMap.continuous_precomp inl.toContinuousMap).comp
               continuous_induced_dom :
            Continuous fun φ : EquivariantMap H KNext Z ↦ φ.comp inl).prodMk
          (by rw [continuous_induced_rng]
              exact (ContinuousMap.continuous_precomp
                (@EquivariantMap.toContinuousMap H DCell KNext _ _ smulD _ inr)).comp
                continuous_induced_dom :
            Continuous fun φ : EquivariantMap H KNext Z ↦
              @EquivariantMap.comp H DCell KNext Z _ _ _ smulD _ _ φ inr)).subtype_mk hmem
      continuous_invFun := by
        rw [continuous_induced_rng]
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        have hq_prod : Topology.IsQuotientMap
            (Prod.map (id : pbObj → pbObj)
              (Sum.elim (TopCat.ofHom inl.toContinuousMap)
                (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KNext _ _ smulD _ inr)))) :=
          (isProperMap_id.prodMap hq_push.continuous.isProperMap).isClosedMap.isQuotientMap
            (continuous_id.prodMap hq_push.continuous)
            (Function.surjective_id.prodMap hq_push.surjective)
        rw [hq_prod.continuous_iff]
        let eSum : pbObj × (KPrev ⊕ DCell) ≃ₜ (pbObj × KPrev) ⊕ (pbObj × DCell) :=
          Homeomorph.prodSumDistrib
        have hcomp :
            ((fun p : pbObj × KNext ↦ (hpo.isColimit.desc (pbCoc p.1)).hom p.2) ∘
              Prod.map id (Sum.elim (TopCat.ofHom inl.toContinuousMap)
                (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KNext _ _ smulD _ inr)))) =
            (Sum.elim (fun r : pbObj × KPrev ↦ r.1.1.1 r.2)
              (fun r : pbObj × DCell ↦ r.1.1.2 r.2)) ∘ eSum := by
          ext ⟨q, x₁ | x₂⟩
          · exact ConcreteCategory.congr_hom (hpo.isColimit.fac (pbCoc q) WalkingSpan.left) x₁
          · exact ConcreteCategory.congr_hom (hpo.isColimit.fac (pbCoc q) WalkingSpan.right) x₂
        change Continuous
          ((fun p : pbObj × KNext ↦ (hpo.isColimit.desc (pbCoc p.1)).hom p.2) ∘
            Prod.map id (Sum.elim (TopCat.ofHom inl.toContinuousMap)
              (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KNext _ _ smulD _ inr))))
        rw [hcomp]
        exact (continuous_sum_dom.mpr
          ⟨continuous_eval.comp
            (((continuous_induced_dom (f := fun f : EquivariantMap H KPrev Z ↦
              f.toContinuousMap)).comp
              (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
              continuous_snd),
           continuous_eval.comp
            (((continuous_induced_dom (f := fun f : @EquivariantMap H DCell Z _ _ smulD _ ↦
              f.toContinuousMap)).comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk
              continuous_snd)⟩).comp eSum.continuous }

/-- **Unified cellular pushout step for weak homotopy equivalences**: for any group `H`, finite
index type `J`, compact Hausdorff `H`-spaces `A j` and `KPrev`, Hausdorff `H`-space `KNext`
obtained by attaching `Σ j, A j × ULift D^{k+1}` along `Σ j, A j × ULift S^k`, and an
`H`-equivariant map `f : EquivariantMap H X Y`, if post-composition with `f` is a weak homotopy
equivalence on `EquivariantMap H KPrev -` and on each `EquivariantMap H (A j) -`, then it is a
weak homotopy equivalence on `EquivariantMap H KNext -`. -/
theorem isWeakHomotopyEquivalence_pushout_equivariantMap_step
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction H X] [MulAction H Y]
    (f : EquivariantMap H X Y)
    (hfPrev : (equivariantMapPostcompH (K := KPrev) f).IsWeakHomotopyEquivalence)
    (hfA : ∀ j : J, (equivariantMapPostcompH (K := A j) f).IsWeakHomotopyEquivalence) :
    (equivariantMapPostcompH (K := KNext) f).IsWeakHomotopyEquivalence := by
  let SCell := Σ j : J, A j × ULift.{u} (StdSphere k)
  let DCell := Σ j : J, A j × ULift.{u} (StdClosedBall k)
  let smulS : SMul H SCell :=
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdSphere k)))).toSMul
  let smulD : SMul H DCell :=
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdClosedBall k)))).toSMul
  let resMap (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
      TopCat.of (@EquivariantMap H DCell Z _ _ smulD _) ⟶
      TopCat.of (@EquivariantMap H SCell Z _ _ smulS _) :=
    TopCat.ofHom
      ⟨fun φ ↦
        { toContinuousMap := φ.toContinuousMap.comp (cellInclSD A k)
          map_smul' := fun h ⟨j, a, x⟩ ↦
            @EquivariantMap.map_smul H DCell Z _ _ smulD _ φ h ⟨j, a, uliftSphereToBall k x⟩ },
        by rw [continuous_induced_rng]
           exact (ContinuousMap.continuous_precomp (cellInclSD A k)).comp continuous_induced_dom⟩
  let attMap (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
      TopCat.of (EquivariantMap H KPrev Z) ⟶ TopCat.of (@EquivariantMap H SCell Z _ _ smulS _) :=
    TopCat.ofHom
      ⟨fun φ ↦ @EquivariantMap.comp H SCell KPrev Z _ _ _ smulS _ _ φ attach,
        by rw [continuous_induced_rng]
           exact (ContinuousMap.continuous_precomp attach.toContinuousMap).comp
             continuous_induced_dom⟩
  have hres_serre : ∀ (Z : Type u) [TopologicalSpace Z] [MulAction H Z],
      TauCeti.TopCat.serreFibrations (resMap Z) := fun Z _ _ ↦
    serreFibrations_of_homeomorph_comm (resMap Z).hom
      ⟨Pi.map fun j ↦ precompMap (EquivariantMap H (A j) Z) (uliftSphereToBall k),
        continuous_pi fun j ↦
          (precompMap (EquivariantMap H (A j) Z) (uliftSphereToBall k)).continuous.comp
            (continuous_apply j)⟩
      (cellDHomeo A k Z) (cellSHomeo A k Z) (fun _ ↦ funext fun _ ↦ by ext _ _; rfl)
      (serreFibrations_pi (fun j ↦ precompMap (EquivariantMap H (A j) Z) (uliftSphereToBall k))
        fun j ↦ serreFibrations_closedBall_sphere_precomp k (TopCat.of (EquivariantMap H (A j) Z)))
  let postD : C(@EquivariantMap H DCell X _ _ smulD _, @EquivariantMap H DCell Y _ _ smulD _) :=
    @equivariantMapPostcompH H DCell X Y _ _ _ smulD _ _ f
  let postS : C(@EquivariantMap H SCell X _ _ smulS _, @EquivariantMap H SCell Y _ _ smulS _) :=
    @equivariantMapPostcompH H SCell X Y _ _ _ smulS _ _ f
  have hpostD_we : postD.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_of_homeomorph_comm postD
      ⟨Pi.map fun j ↦ postcompMap _ (equivariantMapPostcompH (K := A j) f),
        continuous_pi fun j ↦
          (postcompMap _ (equivariantMapPostcompH (K := A j) f)).continuous.comp
            (continuous_apply j)⟩
      (cellDHomeo A k X) (cellDHomeo A k Y) (fun _ ↦ funext fun _ ↦ by ext _ _; rfl)
      (isWeakHomotopyEquivalence_pi _ fun j ↦
        isWeakHomotopyEquivalence_closedBall_precomp k (hfA j))
  have hpostS_we : postS.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_of_homeomorph_comm postS
      ⟨Pi.map fun j ↦ postcompMap _ (equivariantMapPostcompH (K := A j) f),
        continuous_pi fun j ↦
          (postcompMap _ (equivariantMapPostcompH (K := A j) f)).continuous.comp
            (continuous_apply j)⟩
      (cellSHomeo A k X) (cellSHomeo A k Y) (fun _ ↦ funext fun _ ↦ by ext _ _; rfl)
      (isWeakHomotopyEquivalence_pi _ fun j ↦
        isWeakHomotopyEquivalence_sphere_precomp k (hfA j))
  let pbEqHomeo (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
      EquivariantMap H KNext Z ≃ₜ
        { q : EquivariantMap H KPrev Z × @EquivariantMap H DCell Z _ _ smulD _ //
          attMap Z q.1 = resMap Z q.2 } :=
    (pushoutEquivariantPullbackHomeo A attach inl inr hpo Z).trans
      { toFun := fun q ↦ ⟨q.1, @EquivariantMap.ext H SCell Z _ _ smulS _ _ _ fun z ↦
          DFunLike.congr_fun q.2 z⟩
        invFun := fun q ↦ ⟨q.1, ContinuousMap.ext fun z ↦
          DFunLike.congr_fun (congrArg (@EquivariantMap.toContinuousMap H SCell Z _ _ smulS _) q.2)
            z⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let pbMap :
      TopCat.of { q : EquivariantMap H KPrev X × @EquivariantMap H DCell X _ _ smulD _ //
        attMap X q.1 = resMap X q.2 } ⟶
      TopCat.of { q : EquivariantMap H KPrev Y × @EquivariantMap H DCell Y _ _ smulD _ //
        attMap Y q.1 = resMap Y q.2 } :=
    TopCat.ofHom
      ⟨fun q ↦ ⟨(equivariantMapPostcompH (K := KPrev) f q.1.1, postD q.1.2),
        @EquivariantMap.ext H SCell Y _ _ smulS _ _ _ fun z ↦
          congrArg f (DFunLike.congr_fun
            (congrArg (@EquivariantMap.toContinuousMap H SCell X _ _ smulS _) q.2) z)⟩,
        (((equivariantMapPostcompH (K := KPrev) f).continuous.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
          (postD.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  exact isWeakHomotopyEquivalence_of_homeomorph_comm
    (equivariantMapPostcompH (K := KNext) f) pbMap.hom (pbEqHomeo X) (pbEqHomeo Y)
    (fun _ ↦ Subtype.ext (Prod.ext (EquivariantMap.ext fun _ ↦ rfl)
      (@EquivariantMap.ext H DCell Y _ _ smulD _ _ _ fun _ ↦ rfl)))
    (isWeakHomotopyEquivalence_pullback_map
      (k' := attMap X) (p' := resMap X) (k := attMap Y) (p := resMap Y)
      (g₁ := TopCat.ofHom (equivariantMapPostcompH (K := KPrev) f))
      (g := TopCat.ofHom postS) (f := TopCat.ofHom postD)
      (hres_serre X) (hres_serre Y)
      ⟨by ext _ _; rfl⟩ ⟨by ext _ _; rfl⟩ hfPrev hpostS_we hpostD_we)

/-- **Unified cellular pushout step for Serre fibrations**: under the same equivariant cell
attachment pushout hypotheses, if post-composition with `p : EquivariantMap H E B` is a Serre
fibration on `EquivariantMap H KPrev -` and on each `EquivariantMap H (A j) -`, then it is a
Serre fibration on `EquivariantMap H KNext -`. -/
theorem serreFibrations_pushout_equivariantMap_step
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [MulAction H E] [MulAction H B]
    (p : EquivariantMap H E B)
    (hpPrev : TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (equivariantMapPostcompH (K := KPrev) p)))
    (hpA : ∀ j : J, TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (equivariantMapPostcompH (K := A j) p))) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (equivariantMapPostcompH (K := KNext) p)) := by
  let SCell := Σ j : J, A j × ULift.{u} (StdSphere k)
  let DCell := Σ j : J, A j × ULift.{u} (StdClosedBall k)
  let smulS : SMul H SCell :=
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdSphere k)))).toSMul
  let smulD : SMul H DCell :=
    (@EquivariantCW.sigmaMulAction H _ J _
      (fun j ↦ EquivariantCW.prodLeftMulAction H (A j) (ULift.{u} (StdClosedBall k)))).toSMul
  let pbE := pushoutEquivariantPullbackHomeo A attach inl inr hpo E
  let pbB := pushoutEquivariantPullbackHomeo A attach inl inr hpo B
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro m g₀ H₀ hH₀
  obtain ⟨GPrev, hGPrev_proj, hGPrev₀⟩ :=
    TauCeti.TopCat.mem_serreFibrations_iff_cube.1 hpPrev m
      ⟨fun q ↦ (pbE (g₀ q)).1.1,
        continuous_fst.comp (continuous_subtype_val.comp (pbE.continuous.comp g₀.continuous))⟩
      ⟨fun z ↦ (pbB (H₀ z)).1.1,
        continuous_fst.comp (continuous_subtype_val.comp (pbB.continuous.comp H₀.continuous))⟩
      fun q ↦ EquivariantMap.ext fun x ↦ by
        change H₀ (0, q) (inl x) = p (g₀ q (inl x))
        exact congrArg (fun ψ : EquivariantMap H KNext B ↦ ψ (inl x)) (hH₀ q)
  have hGPrev_att_cont : Continuous (fun z : I × (Fin m → I) ↦
      @EquivariantMap.comp H SCell KPrev E _ _ _ smulS _ _ (GPrev z) attach) := by
    rw [continuous_induced_rng]
    exact (ContinuousMap.continuous_precomp attach.toContinuousMap).comp
      (continuous_induced_dom.comp GPrev.continuous)
  have hliftJ : ∀ j : J, ∃ GDj :
      C(I × (Fin m → I), C(ULift.{u} (StdClosedBall k), EquivariantMap H (A j) E)),
      (∀ z : I × (Fin m → I), (GDj z).comp (uliftSphereToBall k) =
        cellSHomeo A k E (@EquivariantMap.comp H SCell KPrev E _ _ _ smulS _ _
          (GPrev z) attach) j) ∧
      (∀ z : I × (Fin m → I), (equivariantMapPostcompH (K := A j) p).comp (GDj z) =
        cellDHomeo A k B (pbB (H₀ z)).1.2 j) ∧
      (∀ q : Fin m → I, GDj (0, q) = cellDHomeo A k E (pbE (g₀ q)).1.2 j) := fun j ↦ by
    let sj : C(I × (Fin m → I), C(ULift.{u} (StdSphere k), EquivariantMap H (A j) E)) :=
      ⟨fun z ↦ cellSHomeo A k E
          (@EquivariantMap.comp H SCell KPrev E _ _ _ smulS _ _ (GPrev z) attach) j,
        (continuous_apply j).comp ((cellSHomeo A k E).continuous.comp hGPrev_att_cont)⟩
    let dj : C(I × (Fin m → I), C(ULift.{u} (StdClosedBall k), EquivariantMap H (A j) B)) :=
      ⟨fun z ↦ cellDHomeo A k B (pbB (H₀ z)).1.2 j,
        (continuous_apply j).comp ((cellDHomeo A k B).continuous.comp
          (continuous_snd.comp (continuous_subtype_val.comp (pbB.continuous.comp H₀.continuous))))⟩
    have hHj_mem : ∀ z : I × (Fin m → I),
        (equivariantMapPostcompH (K := A j) p).comp (sj z) =
          (dj z).comp (uliftSphereToBall k) := fun z ↦ by
      ext x a
      change p ((GPrev z) (attach ⟨j, a, x⟩)) = (H₀ z) (inr ⟨j, a, uliftSphereToBall k x⟩)
      exact (congrArg (fun ψ : EquivariantMap H KPrev B ↦ ψ (attach ⟨j, a, x⟩))
        (congrFun hGPrev_proj z)).trans
        (congrArg (H₀ z) (ConcreteCategory.congr_hom hpo.w ⟨j, a, x⟩))
    obtain ⟨GDj, hGDj_proj, hGDj_zero⟩ :=
      TauCeti.TopCat.mem_serreFibrations_iff_cube.1
        (serreFibrations_closedBall_sphere_cornerMap k
          (TopCat.ofHom (equivariantMapPostcompH (K := A j) p)) (hpA j)) m
        ⟨fun q ↦ cellDHomeo A k E (pbE (g₀ q)).1.2 j,
          (continuous_apply j).comp ((cellDHomeo A k E).continuous.comp
            (continuous_snd.comp
              (continuous_subtype_val.comp (pbE.continuous.comp g₀.continuous))))⟩
        ⟨fun z ↦ ⟨(sj z, dj z), hHj_mem z⟩, (sj.continuous.prodMk dj.continuous).subtype_mk hHj_mem⟩
        fun q ↦ Subtype.ext <| Prod.ext
          (by ext x a
              change (GPrev (0, q)) (attach ⟨j, a, x⟩) = (g₀ q) (inr ⟨j, a, uliftSphereToBall k x⟩)
              exact (congrArg (fun ψ : EquivariantMap H KPrev E ↦ ψ (attach ⟨j, a, x⟩))
                (hGPrev₀ q)).trans (congrArg (g₀ q) (ConcreteCategory.congr_hom hpo.w ⟨j, a, x⟩)))
          (by ext x a
              change (H₀ (0, q)) (inr ⟨j, a, x⟩) = p ((g₀ q) (inr ⟨j, a, x⟩))
              exact congrArg (fun ψ : EquivariantMap H KNext B ↦ ψ (inr ⟨j, a, x⟩)) (hH₀ q))
    exact ⟨GDj, fun z ↦ congrArg (fun u : closedBallCornerTarget k _ ↦ u.1.1)
      (congrFun hGDj_proj z),
      fun z ↦ congrArg (fun u : closedBallCornerTarget k _ ↦ u.1.2) (congrFun hGDj_proj z),
      hGDj_zero⟩
  choose GDj hGDj_att hGDj_proj hGDj_zero using hliftJ
  let GD : C(I × (Fin m → I), @EquivariantMap H DCell E _ _ smulD _) :=
    ⟨fun z ↦ (cellDHomeo A k E).symm fun j ↦ GDj j z,
      (cellDHomeo A k E).symm.continuous.comp (continuous_pi fun j ↦ (GDj j).continuous)⟩
  have hGpb_mem : ∀ z : I × (Fin m → I),
      (GPrev z).toContinuousMap.comp attach.toContinuousMap =
        (GD z).toContinuousMap.comp (cellInclSD A k) := fun z ↦ by
    ext ⟨j, a, x⟩
    change (GPrev z) (attach ⟨j, a, x⟩) = GDj j z (uliftSphereToBall k x) a
    exact (congrArg (fun ψ : C(ULift.{u} (StdSphere k), EquivariantMap H (A j) E) ↦ ψ x a)
      (hGDj_att j z)).symm
  let Gpb : C(I × (Fin m → I),
      { q : EquivariantMap H KPrev E × @EquivariantMap H DCell E _ _ smulD _ //
        q.1.toContinuousMap.comp attach.toContinuousMap =
          q.2.toContinuousMap.comp (cellInclSD A k) }) :=
    ⟨fun z ↦ ⟨(GPrev z, GD z), hGpb_mem z⟩,
      (GPrev.continuous.prodMk GD.continuous).subtype_mk hGpb_mem⟩
  let G : C(I × (Fin m → I), EquivariantMap H KNext E) :=
    ⟨fun z ↦ pbE.symm (Gpb z), pbE.symm.continuous.comp Gpb.continuous⟩
  have hG_inl : ∀ z x, G z (inl x) = GPrev z x := fun z x ↦
    congrArg (fun u ↦ u.1.1 x) (pbE.apply_symm_apply (Gpb z))
  have hG_inr : ∀ z d, G z (inr d) = GD z d := fun z d ↦
    congrArg (fun u ↦ u.1.2 d) (pbE.apply_symm_apply (Gpb z))
  refine ⟨G, ?_, fun q ↦ ?_⟩
  · funext z
    refine pbB.injective <| Subtype.ext <| Prod.ext
      (EquivariantMap.ext fun x ↦ by
        change p (G z (inl x)) = H₀ z (inl x)
        rw [hG_inl z x]
        exact congrArg (fun ψ : EquivariantMap H KPrev B ↦ ψ x) (congrFun hGPrev_proj z))
      (@EquivariantMap.ext H DCell B _ _ smulD _ _ _ fun ⟨j, a, x⟩ ↦ by
        change p (G z (inr ⟨j, a, x⟩)) = H₀ z (inr ⟨j, a, x⟩)
        rw [hG_inr z ⟨j, a, x⟩]
        exact congrArg (fun ψ : C(ULift.{u} (StdClosedBall k), EquivariantMap H (A j) B) ↦ ψ x a)
          (hGDj_proj j z))
  · refine pbE.injective <| Subtype.ext <| Prod.ext
      (EquivariantMap.ext fun x ↦ by
        change G (0, q) (inl x) = g₀ q (inl x)
        rw [hG_inl (0, q) x]
        exact congrArg (fun ψ : EquivariantMap H KPrev E ↦ ψ x) (hGPrev₀ q))
      (@EquivariantMap.ext H DCell E _ _ smulD _ _ _ fun ⟨j, a, x⟩ ↦ by
        change G (0, q) (inr ⟨j, a, x⟩) = g₀ q (inr ⟨j, a, x⟩)
        rw [hG_inr (0, q) ⟨j, a, x⟩]
        exact congrArg (fun ψ : C(ULift.{u} (StdClosedBall k), EquivariantMap H (A j) E) ↦ ψ x a)
          (hGDj_zero j q))

end CellularPushoutData

end PushoutSteps

/-! ### 4. Standard-Axiom Preservation for Finite `H`-CW Skeletons -/

section HFiniteCWSkeleton

private def equivariantMapHomeomorphOfEquiv
    {H : Type u} [Group H]
    {K₁ K₂ Z : Type u} [TopologicalSpace K₁] [TopologicalSpace K₂] [TopologicalSpace Z]
    [MulAction H K₁] [MulAction H K₂] [MulAction H Z]
    (e : K₁ ≃ₜ K₂) (he : ∀ (h : H) (x : K₁), e (h • x) = h • e x) :
    EquivariantMap H K₁ Z ≃ₜ EquivariantMap H K₂ Z where
  toFun φ :=
    { toContinuousMap := φ.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
      map_smul' := fun h y ↦ by
        have hinv : e.symm (h • y) = h • e.symm y := by
          apply e.injective; rw [e.apply_symm_apply, he, e.apply_symm_apply]
        change φ (e.symm (h • y)) = h • φ (e.symm y); rw [hinv, φ.map_smul] }
  invFun ψ :=
    { toContinuousMap := ψ.toContinuousMap.comp ⟨e, e.continuous⟩
      map_smul' := fun h x ↦ by change ψ (e (h • x)) = h • ψ (e x); rw [he, ψ.map_smul] }
  left_inv φ := EquivariantMap.ext fun x ↦ by simp
  right_inv ψ := EquivariantMap.ext fun y ↦ by simp
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact (ContinuousMap.continuous_precomp ⟨e.symm, e.symm.continuous⟩).comp
      continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng]
    exact (ContinuousMap.continuous_precomp ⟨e, e.continuous⟩).comp continuous_induced_dom

/-- **Serre fibration preservation for finite `H`-CW skeletons** (standard Lean axioms): if `H` is a
compact Hausdorff topological group, `K` admits a finite `H`-CW skeleton, and
`p : EquivariantMap H E B` induces Serre fibrations on all closed-subgroup fixed-point subspaces
`E^L → B^L`, then post-composition `EquivariantMap H K E → EquivariantMap H K B` is a Serre
fibration. -/
theorem serreFibrations_equivariantMap_postcomp_of_H_skeleton
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H]
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction H E] [MulAction H B] [ContinuousSMul H E] [ContinuousSMul H B]
    (p : EquivariantMap H E B)
    (hp : ∀ (L : Subgroup H),
      IsClosed (L : Set H) → TauCeti.TopCat.serreFibrations (TopCat.ofHom (p.fixedPointMap L))) :
    ∀ {d : ℕ} {K : Type u} [TopologicalSpace K] [MulAction H K],
      TopologicalSpace.EquivariantFiniteCWSkeleton H d K →
      TauCeti.TopCat.serreFibrations (TopCat.ofHom (equivariantMapPostcompH (K := K) p))
  | 0, K₀, _, _,
      @TopologicalSpace.EquivariantFiniteCWSkeleton.zero _ _ _ J _ L hL _ _ _ e he => by
    let _ : MulAction H (Σ j : J, H ⧸ L j) := EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ L j)
    have : ∀ j : J, CompactSpace (H ⧸ L j) := fun _ ↦ Quotient.compactSpace
    have : ∀ j : J, T2Space (H ⧸ L j) := fun _ ↦ inferInstance
    have : ∀ j : J, LocallyCompactSpace (H ⧸ L j) := fun _ ↦ inferInstance
    let eHomeo (Z : Type u) [TopologicalSpace Z] [MulAction H Z] [ContinuousSMul H Z] :
        EquivariantMap H K₀ Z ≃ₜ Π j : J, MulAction.fixedPoints (L j) Z :=
      (equivariantMapHomeomorphOfEquiv e he).trans
        ((equivariantMapSigmaHomeomorph H J (fun j ↦ H ⧸ L j) Z).trans
          (Homeomorph.piCongrRight fun j ↦ equivariantMapOrbitHomeomorph H (L j) Z))
    exact serreFibrations_of_homeomorph_comm (equivariantMapPostcompH (K := K₀) p)
      ⟨Pi.map fun j ↦ p.fixedPointMap (L j),
        continuous_pi fun j ↦ (p.fixedPointMap (L j)).continuous.comp (continuous_apply j)⟩
      (eHomeo E) (eHomeo B) (fun _ ↦ funext fun _ ↦ Subtype.ext rfl)
      (serreFibrations_pi (fun j ↦ p.fixedPointMap (L j)) fun j ↦ hp (L j) (hL j))
  | _ + 1, KNext, _, _,
      @TopologicalSpace.EquivariantFiniteCWSkeleton.succ _ _ _ _ KPrev _ _ prev
        J _ L hL _ _ _ attach inl inr hpo => by
    have : CompactSpace KPrev := prev.compactSpace
    have : T2Space KPrev := prev.t2Space
    have : T2Space KNext :=
      (TopologicalSpace.EquivariantFiniteCWSkeleton.succ
        prev J L KNext attach inl inr hpo).t2Space
    have : ∀ j : J, CompactSpace (H ⧸ L j) := fun _ ↦ Quotient.compactSpace
    have : ∀ j : J, T2Space (H ⧸ L j) := fun _ ↦ inferInstance
    exact serreFibrations_pushout_equivariantMap_step (fun j ↦ H ⧸ L j)
      attach inl inr hpo p
      (serreFibrations_equivariantMap_postcomp_of_H_skeleton p hp prev) fun j ↦
        serreFibrations_of_homeomorph_comm (equivariantMapPostcompH (K := H ⧸ L j) p)
          (p.fixedPointMap (L j))
          (equivariantMapOrbitHomeomorph H (L j) E) (equivariantMapOrbitHomeomorph H (L j) B)
          (fun _ ↦ Subtype.ext rfl) (hp (L j) (hL j))

/-- **Weak homotopy equivalence preservation for finite `H`-CW skeletons** (standard Lean axioms):
direct wrapper around `isWeakHomotopyEquivalence_postcomp_of_equivariantFiniteCWSkeleton` using
`equivariantMapPostcompH`. -/
theorem isWeakHomotopyEquivalence_equivariantMap_postcomp_of_H_skeleton
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H]
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [MulAction H A] [MulAction H B] [ContinuousSMul H A] [ContinuousSMul H B]
    (f : EquivariantMap H A B)
    (hf : ∀ (L : Subgroup H),
      IsClosed (L : Set H) → (f.fixedPointMap L).IsWeakHomotopyEquivalence)
    {d : ℕ} {K : Type u} [TopologicalSpace K] [MulAction H K]
    (sk : TopologicalSpace.EquivariantFiniteCWSkeleton H d K) :
    (equivariantMapPostcompH (K := K) f).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_postcomp_of_equivariantFiniteCWSkeleton f hf sk

end HFiniteCWSkeleton

/-! ### 5. Compact Lie Group `G`-CW Mapping-Space Preservation Theorems -/

section CompactLieGCWPreservation

private def restrictEquivariantMapWith {G : Type u} [Group G] (H : Subgroup G)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {sGX : SMul G X} {sGY : SMul G Y} {sHX : SMul H X} {sHY : SMul H Y}
    (f : @EquivariantMap G X Y _ _ sGX sGY)
    (hX : ∀ (h : H) (x : X), sHX.smul h x = sGX.smul (h : G) x)
    (hY : ∀ (h : H) (y : Y), sHY.smul h y = sGY.smul (h : G) y) :
    @EquivariantMap H X Y _ _ sHX sHY where
  toContinuousMap := f.toContinuousMap
  map_smul' h x := by
    change f.toContinuousMap (sHX.smul h x) = sHY.smul h (f.toContinuousMap x)
    rw [hX, hY]
    exact @EquivariantMap.map_smul G X Y _ _ sGX sGY f (h : G) x

private def fixedPointsSubgroupMapHomeomorph {G : Type u} [Group G]
    (H : Subgroup G) (L : Subgroup H)
    (X : Type u) [TopologicalSpace X] [MulAction G X] :
    MulAction.fixedPoints L X ≃ₜ MulAction.fixedPoints (L.map H.subtype) X where
  toFun x := ⟨x.1, fun m ↦ by rcases m with ⟨_, l, hl, rfl⟩; exact x.2 ⟨l, hl⟩⟩
  invFun x := ⟨x.1, fun l ↦ x.2 ⟨l, ⟨l, l.2, rfl⟩⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private lemma isClosed_subgroup_map_subtype {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {L : Subgroup H} (hL : IsClosed (L : Set H)) :
    IsClosed ((L.map H.subtype : Subgroup G) : Set G) := by
  have heq : ((L.map H.subtype : Subgroup G) : Set G) = Subtype.val '' (L : Set H) := by
    ext g; simp
  rw [heq]
  exact hH.isClosedMap_subtype_val _ hL

private lemma continuousSMul_subgroup {G : Type u} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    ContinuousSMul H X :=
  ⟨(continuous_smul (M := G) (X := X)).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

private theorem isWeakHomotopyEquivalence_equivariantMapPostcompH_of_finiteGCW
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f)
    {d : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K]
    (sk : TopologicalSpace.EquivariantFiniteCWSkeleton G d K) :
    (equivariantMapPostcompH (K := K)
      ((GCGWHHom.toEquivariantMap f).restrictSubgroup H)).IsWeakHomotopyEquivalence := by
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  have : T2Space G := hG.t2Space
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : T2Space H := inferInstance
  have : ContinuousSMul H A := continuousSMul_subgroup H A
  have : ContinuousSMul H B := continuousSMul_subgroup H B
  let fH : EquivariantMap H A B := (GCGWHHom.toEquivariantMap f).restrictSubgroup H
  have hfH : ∀ (L : Subgroup H),
      IsClosed (L : Set H) → (fH.fixedPointMap L).IsWeakHomotopyEquivalence := fun L hL ↦
    isWeakHomotopyEquivalence_of_homeomorph_comm (fH.fixedPointMap L)
      ((GCGWHHom.toEquivariantMap f).fixedPointMap (L.map H.subtype))
      (fixedPointsSubgroupMapHomeomorph H L A) (fixedPointsSubgroupMapHomeomorph H L B)
      (fun _ ↦ Subtype.ext rfl) (hf (L.map H.subtype) (isClosed_subgroup_map_subtype hH hL))
  have hOrbit : ∀ (L : Subgroup G), IsClosed (L : Set G) →
      (equivariantMapPostcompH (K := G ⧸ L) fH).IsWeakHomotopyEquivalence := fun L hL ↦ by
    obtain ⟨_, ⟨skH⟩⟩ :=
      TopologicalSpace.illman_homogeneous_space_equivariantFiniteCWSkeleton hG H L hH hL
    exact isWeakHomotopyEquivalence_equivariantMap_postcomp_of_H_skeleton fH hfH skH
  induction sk with
  | @zero J _ L hL K₀ _ _ e he =>
    let A₀ : J → Type u := fun j ↦ G ⧸ L j
    let _ : MulAction H (Σ j : J, A₀ j) := EquivariantCW.sigmaMulAction A₀
    have : ∀ j : J, CompactSpace (A₀ j) := fun _ ↦ Quotient.compactSpace
    have : ∀ j : J, T2Space (A₀ j) := fun _ ↦ inferInstance
    have : ∀ j : J, LocallyCompactSpace (A₀ j) := fun _ ↦ inferInstance
    let eH (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
        EquivariantMap H K₀ Z ≃ₜ Π j : J, EquivariantMap H (A₀ j) Z :=
      (equivariantMapHomeomorphOfEquiv (H := H) e (fun h x ↦ he (h : G) x)).trans
        (equivariantMapSigmaHomeomorph H J A₀ Z)
    exact isWeakHomotopyEquivalence_of_homeomorph_comm (equivariantMapPostcompH (K := K₀) fH)
      ⟨Pi.map fun j ↦ equivariantMapPostcompH (K := A₀ j) fH,
        continuous_pi fun j ↦
          (equivariantMapPostcompH (K := A₀ j) fH).continuous.comp (continuous_apply j)⟩
      (eH A) (eH B) (fun _ ↦ funext fun _ ↦ EquivariantMap.ext fun _ ↦ rfl)
      (isWeakHomotopyEquivalence_pi _ fun j ↦ hOrbit (L j) (hL j))
  | @succ k KPrev _ _ prev J _ L hL KNext _ _ attach inl inr hpo ih =>
    have := prev.compactSpace
    have := prev.t2Space
    have := (TopologicalSpace.EquivariantFiniteCWSkeleton.succ
      prev J L KNext attach inl inr hpo).t2Space
    have hCT : ∀ j : J, CompactSpace (G ⧸ L j) ∧ T2Space (G ⧸ L j) :=
      fun _ ↦ ⟨Quotient.compactSpace, inferInstance⟩
    have : ∀ j : J, CompactSpace (G ⧸ L j) := fun j ↦ (hCT j).1
    have : ∀ j : J, T2Space (G ⧸ L j) := fun j ↦ (hCT j).2
    exact isWeakHomotopyEquivalence_pushout_equivariantMap_step (fun j ↦ G ⧸ L j)
      (restrictEquivariantMapWith H attach (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      (restrictEquivariantMapWith H inl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      (restrictEquivariantMapWith H inr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      hpo fH ih fun j ↦ hOrbit (L j) (hL j)

private theorem serreFibrations_equivariantMapPostcompH_of_finiteGCW
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {E B : GCGWHObj.{u, u} G} (p : E ⟶ B) (hp : standardGFibrations G p)
    {d : ℕ} {K : Type u} [TopologicalSpace K] [MulAction G K]
    (sk : TopologicalSpace.EquivariantFiniteCWSkeleton G d K) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (equivariantMapPostcompH (K := K)
        ((GCGWHHom.toEquivariantMap p).restrictSubgroup H))) := by
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  have : T2Space G := hG.t2Space
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : T2Space H := inferInstance
  have : ContinuousSMul H E := continuousSMul_subgroup H E
  have : ContinuousSMul H B := continuousSMul_subgroup H B
  let pH : EquivariantMap H E B := (GCGWHHom.toEquivariantMap p).restrictSubgroup H
  have hpH : ∀ (L : Subgroup H),
      IsClosed (L : Set H) → TauCeti.TopCat.serreFibrations (TopCat.ofHom (pH.fixedPointMap L)) :=
    fun L hL ↦
      serreFibrations_of_homeomorph_comm (pH.fixedPointMap L)
        ((GCGWHHom.toEquivariantMap p).fixedPointMap (L.map H.subtype))
        (fixedPointsSubgroupMapHomeomorph H L E) (fixedPointsSubgroupMapHomeomorph H L B)
        (fun _ ↦ Subtype.ext rfl) (hp (L.map H.subtype) (isClosed_subgroup_map_subtype hH hL))
  have hOrbit : ∀ (L : Subgroup G), IsClosed (L : Set G) →
      TauCeti.TopCat.serreFibrations (TopCat.ofHom (equivariantMapPostcompH (K := G ⧸ L) pH)) :=
    fun L hL ↦ by
      obtain ⟨_, ⟨skH⟩⟩ :=
        TopologicalSpace.illman_homogeneous_space_equivariantFiniteCWSkeleton hG H L hH hL
      exact serreFibrations_equivariantMap_postcomp_of_H_skeleton pH hpH skH
  induction sk with
  | @zero J _ L hL K₀ _ _ e he =>
    let A₀ : J → Type u := fun j ↦ G ⧸ L j
    let _ : MulAction H (Σ j : J, A₀ j) := EquivariantCW.sigmaMulAction A₀
    have : ∀ j : J, CompactSpace (A₀ j) := fun _ ↦ Quotient.compactSpace
    have : ∀ j : J, T2Space (A₀ j) := fun _ ↦ inferInstance
    have : ∀ j : J, LocallyCompactSpace (A₀ j) := fun _ ↦ inferInstance
    let eH (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
        EquivariantMap H K₀ Z ≃ₜ Π j : J, EquivariantMap H (A₀ j) Z :=
      (equivariantMapHomeomorphOfEquiv (H := H) e (fun h x ↦ he (h : G) x)).trans
        (equivariantMapSigmaHomeomorph H J A₀ Z)
    exact serreFibrations_of_homeomorph_comm (equivariantMapPostcompH (K := K₀) pH)
      ⟨Pi.map fun j ↦ equivariantMapPostcompH (K := A₀ j) pH,
        continuous_pi fun j ↦
          (equivariantMapPostcompH (K := A₀ j) pH).continuous.comp (continuous_apply j)⟩
      (eH E) (eH B) (fun _ ↦ funext fun _ ↦ EquivariantMap.ext fun _ ↦ rfl)
      (serreFibrations_pi _ fun j ↦ hOrbit (L j) (hL j))
  | @succ k KPrev _ _ prev J _ L hL KNext _ _ attach inl inr hpo ih =>
    have _ : CompactSpace KPrev := prev.compactSpace
    have _ : T2Space KPrev := prev.t2Space
    have _ : T2Space KNext :=
      (TopologicalSpace.EquivariantFiniteCWSkeleton.succ
        prev J L KNext attach inl inr hpo).t2Space
    have _ : ∀ j : J, CompactSpace (G ⧸ L j) := fun _ ↦ Quotient.compactSpace
    have _ : ∀ j : J, T2Space (G ⧸ L j) := fun _ ↦ inferInstance
    exact serreFibrations_pushout_equivariantMap_step (fun j ↦ G ⧸ L j)
      (restrictEquivariantMapWith H attach (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      (restrictEquivariantMapWith H inl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      (restrictEquivariantMapWith H inr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      hpo pH ih fun j ↦ hOrbit (L j) (hL j)

/-- **Preservation of `G`-weak equivalences for finite `G`-CW complexes**: for a compact
finite-dimensional real Lie group `G`, a closed subgroup `H ≤ G`, a finite `G`-CW complex `K`, and
a standard `G`-weak homotopy equivalence `f : A ⟶ B` in `GCGWHObj.{u, u} G`, post-composition
`EquivariantMap H K A → EquivariantMap H K B` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_equivariantMap_postcomp_of_finiteGCW
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {K : Type u} [TopologicalSpace K] [MulAction G K]
    {d : ℕ} (sk : TopologicalSpace.EquivariantFiniteCWSkeleton G d K)
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f) :
    (equivariantMapPostcomp (K := K) H (GCGWHHom.toEquivariantMap f)).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_equivariantMapPostcompH_of_finiteGCW hG H hH f hf sk

/-- **Preservation of `G`-Serre fibrations for finite `G`-CW complexes**: for a compact
finite-dimensional real Lie group `G`, a closed subgroup `H ≤ G`, a finite `G`-CW complex `K`, and
a standard `G`-fibration `p : E ⟶ B` in `GCGWHObj.{u, u} G`, post-composition
`EquivariantMap H K E → EquivariantMap H K B` is a Serre fibration. -/
theorem serreFibrations_equivariantMap_postcomp_of_finiteGCW
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {K : Type u} [TopologicalSpace K] [MulAction G K]
    {d : ℕ} (sk : TopologicalSpace.EquivariantFiniteCWSkeleton G d K)
    {E B : GCGWHObj.{u, u} G} (p : E ⟶ B) (hp : standardGFibrations G p) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (equivariantMapPostcomp (K := K) H (GCGWHHom.toEquivariantMap p))) :=
  serreFibrations_equivariantMapPostcompH_of_finiteGCW hG H hH p hp sk

/-- **Preservation of `G`-weak equivalences for compact `G`-CW complexes**: for a compact
finite-dimensional real Lie group `G`, a closed subgroup `H ≤ G`, a compact `G`-CW complex `K`
given by `EquivariantCWPresentation G K`, and a standard `G`-weak homotopy equivalence `f : A ⟶ B`,
post-composition `EquivariantMap H K A → EquivariantMap H K B` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_equivariantMap_postcomp_of_compactGCW
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [MulAction G K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f) :
    (equivariantMapPostcomp (K := K) H
      (GCGWHHom.toEquivariantMap f)).IsWeakHomotopyEquivalence := by
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  obtain ⟨_, ⟨sk⟩⟩ := cw.equivariantFiniteCWSkeleton_of_compactSpace
  exact isWeakHomotopyEquivalence_equivariantMap_postcomp_of_finiteGCW hG H hH sk f hf

/-- **Preservation of `G`-Serre fibrations for compact `G`-CW complexes**: for a compact
finite-dimensional real Lie group `G`, a closed subgroup `H ≤ G`, a compact `G`-CW complex `K`
given by `EquivariantCWPresentation G K`, and a standard `G`-fibration `p : E ⟶ B`,
post-composition `EquivariantMap H K E → EquivariantMap H K B` is a Serre fibration. -/
theorem serreFibrations_equivariantMap_postcomp_of_compactGCW
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [MulAction G K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    {E B : GCGWHObj.{u, u} G} (p : E ⟶ B) (hp : standardGFibrations G p) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (equivariantMapPostcomp (K := K) H (GCGWHHom.toEquivariantMap p))) := by
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  obtain ⟨_, ⟨sk⟩⟩ := cw.equivariantFiniteCWSkeleton_of_compactSpace
  exact serreFibrations_equivariantMap_postcomp_of_finiteGCW hG H hH sk p hp

/-- For a compact finite-dimensional real Lie group `G` and a finite `G`-CW complex `K`,
`mappingSpaceFunctor K` preserves standard `G`-weak homotopy equivalences. -/
theorem mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_finiteGCW
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {d : ℕ} (sk : TopologicalSpace.EquivariantFiniteCWSkeleton G d K)
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f) :
    standardGWeakEquivalences G ((mappingSpaceFunctor K).map f) :=
  (mappingSpaceFunctor_map_mem_standardGWeakEquivalences_iff K f).2 fun H hH ↦
    isWeakHomotopyEquivalence_equivariantMap_postcomp_of_finiteGCW hG H hH sk f hf

/-- For a compact finite-dimensional real Lie group `G` and a finite `G`-CW complex `K`,
`mappingSpaceFunctor K` preserves standard `G`-Serre fibrations. -/
theorem mappingSpaceFunctor_map_mem_standardGFibrations_of_finiteGCW
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    {d : ℕ} (sk : TopologicalSpace.EquivariantFiniteCWSkeleton G d K)
    {E B : GCGWHObj.{u, u} G} (p : E ⟶ B) (hp : standardGFibrations G p) :
    standardGFibrations G ((mappingSpaceFunctor K).map p) :=
  (mappingSpaceFunctor_map_mem_standardGFibrations_iff K p).2 fun H hH ↦
    serreFibrations_equivariantMap_postcomp_of_finiteGCW hG H hH sk p hp

/-- For a compact finite-dimensional real Lie group `G` and a compact `G`-CW complex `K`,
`mappingSpaceFunctor K` preserves standard `G`-weak homotopy equivalences. -/
theorem mappingSpaceFunctor_map_mem_standardGWeakEquivalences_of_compactGCW
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f) :
    standardGWeakEquivalences G ((mappingSpaceFunctor K).map f) :=
  (mappingSpaceFunctor_map_mem_standardGWeakEquivalences_iff K f).2 fun H hH ↦
    isWeakHomotopyEquivalence_equivariantMap_postcomp_of_compactGCW hG H hH cw f hf

/-- For a compact finite-dimensional real Lie group `G` and a compact `G`-CW complex `K`,
`mappingSpaceFunctor K` preserves standard `G`-Serre fibrations. -/
theorem mappingSpaceFunctor_map_mem_standardGFibrations_of_compactGCW
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction G K] [ContinuousSMul G K]
    (cw : TopologicalSpace.EquivariantCWPresentation G K)
    {E B : GCGWHObj.{u, u} G} (p : E ⟶ B) (hp : standardGFibrations G p) :
    standardGFibrations G ((mappingSpaceFunctor K).map p) :=
  (mappingSpaceFunctor_map_mem_standardGFibrations_iff K p).2 fun H hH ↦
    serreFibrations_equivariantMap_postcomp_of_compactGCW hG H hH cw p hp

end CompactLieGCWPreservation

end Papers.arxiv_2508_19037
