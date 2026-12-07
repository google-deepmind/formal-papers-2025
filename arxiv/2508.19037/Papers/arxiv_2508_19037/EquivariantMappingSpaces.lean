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

public import Papers.arxiv_2508_19037.StandardModelStructure
public import Papers.arxiv_2508_19037.SequentialHomotopy
import Papers.arxiv_2508_19037.SerreFibrationPullback
public import Papers.arxiv_2508_19037.DiskSphereMappingSpaces

/-!
# Equivariant Mapping Spaces of Finite `G`-CW Complexes

This module formalizes the cellular mapping-space preservation theorem used in Corollary 3.13 of
`arXiv:2508.19037v1`: for a compact `G`-CW complex `K` and a `G`-weak homotopy equivalence
`f : A ⟶ B` between `G`-CGWH spaces, the post-composition functor `Map(K, -)` preserves `G`-weak
homotopy equivalences, i.e., `f_* : EquivariantMap H K A → EquivariantMap H K B` is a weak homotopy
equivalence for every closed subgroup `H ≤ G`.

## Main declarations

- `Papers.arxiv_2508_19037.equivariantMapOrbitHomeomorph`,
  `Papers.arxiv_2508_19037.equivariantMapOrbitProdHomeomorph`,
  `Papers.arxiv_2508_19037.equivariantMapSigmaHomeomorph`: mapping-space homeomorphisms for
  orbit spaces, cell products, and finite disjoint unions.
- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_postcomp_of_equivariantFiniteCWSkeleton`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_equivariantMap_postcomp`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_conjAct_fixedPoints_postcomp`: cellular
  induction on `TopologicalSpace.EquivariantFiniteCWSkeleton` proving that `EquivariantMap H K -`
  and `(C(K, -))^H` send `G`-weak homotopy equivalences to weak homotopy equivalences.
- `Papers.arxiv_2508_19037.equivariantMapTopNatTrans`: natural transformation between sequential
  mapping-space diagrams induced by post-composition.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology
open scoped Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

/-- Subspace topology on `EquivariantMap H K X` induced from `C(K, X)` for an arbitrary acting
type `H`, scoped to the paper namespace. -/
scoped instance instTopologicalSpaceEquivariantMapOfSMul (H K X : Type*)
    [TopologicalSpace K] [TopologicalSpace X] [SMul H K] [SMul H X] :
    TopologicalSpace (EquivariantMap H K X) :=
  TopologicalSpace.induced (fun f : EquivariantMap H K X ↦ f.toContinuousMap) inferInstance

/-! ### 1. Orbit, Product, and Finite Disjoint-Union Mapping Spaces -/

section OrbitAndSigmaMappingSpaces

/-- For a closed subgroup `L ≤ H` of a compact Hausdorff topological group `H` and a continuous
`H`-space `A`, `EquivariantMap H (H ⧸ L) A ≃ₜ MulAction.fixedPoints L A` via evaluation at `1 L`. -/
@[expose]
noncomputable def equivariantMapOrbitHomeomorph
    (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (L : Subgroup H)
    (A : Type u) [TopologicalSpace A] [MulAction H A] [ContinuousSMul H A] :
    EquivariantMap H (H ⧸ L) A ≃ₜ MulAction.fixedPoints L A where
  toFun φ :=
    ⟨φ (QuotientGroup.mk 1), fun l ↦ by
      have hl : (l : H) • (QuotientGroup.mk (1 : H) : H ⧸ L) = QuotientGroup.mk 1 :=
        Quotient.sound' (by simp [QuotientGroup.leftRel_apply, inv_mem l.2])
      rw [Subgroup.smul_def, ← φ.map_smul (l : H) (QuotientGroup.mk 1), hl]⟩
  invFun a :=
    { toContinuousMap :=
        ⟨Quotient.lift (fun h : H ↦ h • a.1) fun h₁ h₂ hrel ↦ by
          have hl : (h₁⁻¹ * h₂) • a.1 = a.1 := a.2 ⟨h₁⁻¹ * h₂, QuotientGroup.leftRel_apply.mp hrel⟩
          calc
            h₁ • a.1 = h₁ • ((h₁⁻¹ * h₂) • a.1) := by rw [hl]
            _ = (h₁ * (h₁⁻¹ * h₂)) • a.1 := (mul_smul _ _ _).symm
            _ = h₂ • a.1 := by rw [mul_inv_cancel_left],
         isQuotientMap_quotient_mk'.continuous_iff.mpr
           (continuous_id.smul continuous_const)⟩
      map_smul' := fun h q ↦ by
        induction q using QuotientGroup.induction_on with | _ g =>
        change (h * g) • a.1 = h • (g • a.1)
        exact mul_smul h g a.1 }
  left_inv φ := by
    refine EquivariantMap.ext fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | _ g =>
    have hq : g • (QuotientGroup.mk (1 : H) : H ⧸ L) = QuotientGroup.mk g :=
      Quotient.sound' (by simp)
    have hsmul := φ.map_smul g (QuotientGroup.mk 1)
    dsimp
    rw [← hq, hsmul]
  right_inv a := Subtype.ext (one_smul H a.1)
  continuous_toFun :=
    ((continuous_eval_const (QuotientGroup.mk (1 : H))).comp
      (continuous_induced_dom (f := fun f : EquivariantMap H (H ⧸ L) A ↦
        f.toContinuousMap))).subtype_mk _
  continuous_invFun := by
    rw [continuous_induced_rng]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hq : Topology.IsQuotientMap
        (Prod.map (id : MulAction.fixedPoints L A → MulAction.fixedPoints L A)
          (QuotientGroup.mk : H → H ⧸ L)) :=
      (IsOpenMap.id.prodMap QuotientGroup.isOpenMap_coe).isQuotientMap
        (continuous_id.prodMap continuous_quotient_mk')
        (Function.surjective_id.prodMap QuotientGroup.mk_surjective)
    rw [hq.continuous_iff]
    exact continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

/-- For a subgroup `L ≤ H` and a compact Hausdorff space `Y` with trivial `H`-action,
`EquivariantMap H ((H ⧸ L) × Y) A ≃ₜ C(Y, MulAction.fixedPoints L A)`. -/
noncomputable def equivariantMapOrbitProdHomeomorph
    (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H]
    (L : Subgroup H)
    (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (A : Type u) [TopologicalSpace A] [MulAction H A] [ContinuousSMul H A] :
    @EquivariantMap H ((H ⧸ L) × Y) A _ _
      (EquivariantCW.prodLeftMulAction H (H ⧸ L) Y).toSMul _ ≃ₜ
      C(Y, MulAction.fixedPoints L A) where
  toFun φ :=
    { toFun := fun y ↦
        ⟨φ (QuotientGroup.mk 1, y), fun l ↦ by
          have hl : (l : H) • (QuotientGroup.mk (1 : H) : H ⧸ L) = QuotientGroup.mk 1 :=
            Quotient.sound' (by simp [QuotientGroup.leftRel_apply, inv_mem l.2])
          have hsmul := @EquivariantMap.map_smul H ((H ⧸ L) × Y) A _ _
            (EquivariantCW.prodLeftMulAction H (H ⧸ L) Y).toSMul _
            φ (l : H) (QuotientGroup.mk 1, y)
          change (l : H) • φ (QuotientGroup.mk 1, y) = φ (QuotientGroup.mk 1, y)
          rw [← hsmul]
          exact congrArg (fun q ↦ φ (q, y)) hl⟩
      continuous_toFun :=
        ((@EquivariantMap.continuous _ _ _ _ _
          (EquivariantCW.prodLeftMulAction H (H ⧸ L) Y).toSMul _ φ).comp
          (continuous_const.prodMk continuous_id)).subtype_mk _ }
  invFun ψ := by
    let _ : MulAction H ((H ⧸ L) × Y) := EquivariantCW.prodLeftMulAction H (H ⧸ L) Y
    exact
      { toContinuousMap :=
          ⟨fun p : (H ⧸ L) × Y ↦
            Quotient.liftOn' p.1 (fun h : H ↦ h • (ψ p.2).1) fun h₁ h₂ hrel ↦ by
              have hl : (h₁⁻¹ * h₂) • (ψ p.2).1 = (ψ p.2).1 :=
                (ψ p.2).2 ⟨h₁⁻¹ * h₂, QuotientGroup.leftRel_apply.mp hrel⟩
              calc
                h₁ • (ψ p.2).1 = h₁ • ((h₁⁻¹ * h₂) • (ψ p.2).1) := by rw [hl]
                _ = (h₁ * (h₁⁻¹ * h₂)) • (ψ p.2).1 := (mul_smul _ _ _).symm
                _ = h₂ • (ψ p.2).1 := by rw [mul_inv_cancel_left],
           by
             let qmap : H × Y → (H ⧸ L) × Y := Prod.map QuotientGroup.mk id
             have hq_quot : Topology.IsQuotientMap qmap :=
               PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace
                 isQuotientMap_quotient_mk'
             rw [hq_quot.continuous_iff]
             exact continuous_fst.smul
               (continuous_subtype_val.comp (ψ.continuous.comp continuous_snd))⟩
        map_smul' := fun h p ↦ by
          rcases p with ⟨q, y⟩
          induction q using QuotientGroup.induction_on with | _ g =>
          change (h * g) • (ψ y).1 = h • (g • (ψ y).1)
          exact mul_smul h g (ψ y).1 }
  left_inv φ := by
    let _ : MulAction H ((H ⧸ L) × Y) := EquivariantCW.prodLeftMulAction H (H ⧸ L) Y
    refine EquivariantMap.ext fun ⟨q, y⟩ ↦ ?_
    induction q using QuotientGroup.induction_on with | _ g =>
    have hq : g • (QuotientGroup.mk (1 : H) : H ⧸ L) = QuotientGroup.mk g :=
      Quotient.sound' (by simp)
    have hsmul := @EquivariantMap.map_smul H ((H ⧸ L) × Y) A _ _
      (EquivariantCW.prodLeftMulAction H (H ⧸ L) Y).toSMul _
      φ g (QuotientGroup.mk 1, y)
    dsimp
    rw [← hq]
    exact hsmul.symm
  right_inv ψ := by
    ext y
    exact one_smul H (ψ y).1
  continuous_toFun := by
    let _ : MulAction H ((H ⧸ L) × Y) := EquivariantCW.prodLeftMulAction H (H ⧸ L) Y
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have heval : Continuous (fun p :
        (@EquivariantMap H ((H ⧸ L) × Y) A _ _
          (EquivariantCW.prodLeftMulAction H (H ⧸ L) Y).toSMul _) × Y ↦
        p.1.toContinuousMap (QuotientGroup.mk 1, p.2)) :=
      continuous_eval.comp
        (((continuous_induced_dom (f := fun f : (@EquivariantMap H ((H ⧸ L) × Y) A _ _
          (EquivariantCW.prodLeftMulAction H (H ⧸ L) Y).toSMul _) ↦ f.toContinuousMap)).comp
          continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd))
    exact heval.subtype_mk _
  continuous_invFun := by
    rw [continuous_induced_rng]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    let qmap : (C(Y, MulAction.fixedPoints L A) × H) × Y →
        C(Y, MulAction.fixedPoints L A) × ((H ⧸ L) × Y) :=
      fun p ↦ (p.1.1, (QuotientGroup.mk p.1.2, p.2))
    have hq2_eq : qmap =
        (Prod.map (id : C(Y, MulAction.fixedPoints L A) → C(Y, MulAction.fixedPoints L A))
          (Prod.map (QuotientGroup.mk : H → H ⧸ L) (id : Y → Y))) ∘
        (Homeomorph.prodAssoc _ _ _) :=
      rfl
    have hq2 : Topology.IsQuotientMap qmap := by
      rw [hq2_eq]
      exact ((IsOpenMap.id.prodMap (QuotientGroup.isOpenMap_coe.prodMap IsOpenMap.id)).isQuotientMap
        (continuous_id.prodMap (continuous_quotient_mk'.prodMap continuous_id))
        (Function.surjective_id.prodMap
          (QuotientGroup.mk_surjective.prodMap Function.surjective_id))).comp
        (Homeomorph.prodAssoc _ _ _).isQuotientMap
    rw [hq2.continuous_iff]
    exact (continuous_snd.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_eval.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

/-- For an index type `J` and locally compact `H`-spaces `F j`,
`EquivariantMap H (Σ j : J, F j) A ≃ₜ Π j : J, EquivariantMap H (F j) A`. -/
@[expose]
def equivariantMapSigmaHomeomorph
    (H : Type u) [Group H] (J : Type u)
    (F : J → Type u) [∀ j, TopologicalSpace (F j)] [∀ j, LocallyCompactSpace (F j)]
    [∀ j, MulAction H (F j)]
    (A : Type u) [TopologicalSpace A] [MulAction H A] :
    @EquivariantMap H (Σ j : J, F j) A _ _ (EquivariantCW.sigmaMulAction F).toSMul _ ≃ₜ
      Π j : J, EquivariantMap H (F j) A where
  toFun φ j :=
    { toContinuousMap := ⟨fun x ↦ φ ⟨j, x⟩, φ.continuous.comp continuous_sigmaMk⟩
      map_smul' := fun h x ↦ φ.map_smul h ⟨j, x⟩ }
  invFun ψ :=
    { toContinuousMap :=
        ⟨fun p ↦ (ψ p.1) p.2, continuous_sigma_iff.mpr fun j ↦ (ψ j).continuous⟩
      map_smul' := fun h ⟨j, x⟩ ↦ (ψ j).map_smul h x }
  left_inv _ := EquivariantMap.ext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun _ ↦ EquivariantMap.ext fun _ ↦ rfl
  continuous_toFun := continuous_pi fun j ↦ by
    rw [continuous_induced_rng]
    exact (ContinuousMap.continuous_precomp
      ⟨Sigma.mk j, continuous_sigmaMk⟩).comp continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    let e : (Π j : J, EquivariantMap H (F j) A) × (Σ j : J, F j) ≃ₜ
        Σ j : J, (Π i : J, EquivariantMap H (F i) A) × F j :=
      ((Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib).trans
        { toFun := fun q ↦ ⟨q.1, (q.2.2, q.2.1)⟩
          invFun := fun q ↦ ⟨q.1, (q.2.2, q.2.1)⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
          continuous_toFun := continuous_sigma_iff.mpr fun j ↦
            continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst)
          continuous_invFun := continuous_sigma_iff.mpr fun j ↦
            continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst) }
    have hcomp : (fun p : (Π j : J, EquivariantMap H (F j) A) × (Σ j : J, F j) ↦
        (p.1 p.2.1) p.2.2) =
        (fun q : Σ j : J, (Π i : J, EquivariantMap H (F i) A) × F j ↦ (q.2.1 q.1) q.2.2) ∘ e := by
      funext ⟨ψ, ⟨j, x⟩⟩
      dsimp [e]
      rfl
    change Continuous (fun p : (Π j : J, EquivariantMap H (F j) A) × (Σ j : J, F j) ↦
      (p.1 p.2.1) p.2.2)
    rw [hcomp]
    refine (continuous_sigma_iff.mpr fun j ↦ ?_).comp e.continuous
    exact continuous_eval.comp
      (((continuous_induced_dom (f := fun f : EquivariantMap H (F j) A ↦ f.toContinuousMap)).comp
        ((continuous_apply j).comp continuous_fst)).prodMk
        continuous_snd)

end OrbitAndSigmaMappingSpaces

/-! ### 2. Cellular Induction for `EquivariantMap H K -` -/

section CellularInduction

/-- **Cellular induction for `EquivariantMap H K -`**: if `K` has an equivariant finite `H`-CW
skeleton `TopologicalSpace.EquivariantFiniteCWSkeleton H d K` and `f : EquivariantMap H A B`
induces weak homotopy equivalences on all closed-subgroup fixed-point subspaces `A^L → B^L`, then
post-composition `EquivariantMap H K A → EquivariantMap H K B` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_postcomp_of_equivariantFiniteCWSkeleton
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H]
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [MulAction H A] [MulAction H B] [ContinuousSMul H A] [ContinuousSMul H B]
    (f : EquivariantMap H A B)
    (hf : ∀ (L : Subgroup H),
      IsClosed (L : Set H) → (f.fixedPointMap L).IsWeakHomotopyEquivalence) :
    ∀ {d : ℕ} {K : Type u} [TopologicalSpace K] [MulAction H K],
      TopologicalSpace.EquivariantFiniteCWSkeleton H d K →
      (⟨fun φ : EquivariantMap H K A ↦ f.comp φ, by
        rw [continuous_induced_rng]
        exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp
          continuous_induced_dom⟩ :
        C(EquivariantMap H K A, EquivariantMap H K B)).IsWeakHomotopyEquivalence
  | 0, K₀, _, _,
      @TopologicalSpace.EquivariantFiniteCWSkeleton.zero _ _ _ J _ L hL _ _ _ e he => by
    have : Fintype J := Fintype.ofFinite J
    let eHomeo (Z : Type u) [TopologicalSpace Z] [MulAction H Z] [ContinuousSMul H Z] :
        EquivariantMap H K₀ Z ≃ₜ Π j : J, MulAction.fixedPoints (L j) Z :=
      ({ toFun := fun φ ↦
          { toContinuousMap := φ.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
            map_smul' := fun h p ↦ by
              have hinv : e.symm (@SMul.smul H (Σ j : J, H ⧸ L j)
                  (EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ L j)).toSMul h p) = h • e.symm p := by
                apply e.injective
                rw [e.apply_symm_apply, he, e.apply_symm_apply]
              change φ (e.symm (@SMul.smul H (Σ j : J, H ⧸ L j)
                (EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ L j)).toSMul h p)) = h • φ (e.symm p)
              rw [hinv, φ.map_smul] }
         invFun := fun ψ ↦
          { toContinuousMap := ψ.toContinuousMap.comp ⟨e, e.continuous⟩
            map_smul' := fun h x ↦ by
              change ψ (e (h • x)) = h • ψ (e x)
              rw [he]
              exact @EquivariantMap.map_smul H (Σ j : J, H ⧸ L j) Z _ _
                (EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ L j)).toSMul _ ψ h (e x) }
         left_inv := fun φ ↦ EquivariantMap.ext fun x ↦ by simp
         right_inv := fun ψ ↦ EquivariantMap.ext fun p ↦ by simp
         continuous_toFun := by
           rw [continuous_induced_rng]
           exact (ContinuousMap.continuous_precomp ⟨e.symm, e.symm.continuous⟩).comp
             continuous_induced_dom
         continuous_invFun := by
           rw [continuous_induced_rng]
           exact (ContinuousMap.continuous_precomp ⟨e, e.continuous⟩).comp
             continuous_induced_dom } :
        EquivariantMap H K₀ Z ≃ₜ
          @EquivariantMap H (Σ j : J, H ⧸ L j) Z _ _
            (EquivariantCW.sigmaMulAction (fun j ↦ H ⧸ L j)).toSMul _).trans
        ((equivariantMapSigmaHomeomorph H J (fun j ↦ H ⧸ L j) Z).trans
          (Homeomorph.piCongrRight fun j ↦ equivariantMapOrbitHomeomorph H (L j) Z))
    have hsq : (⟨eHomeo B, (eHomeo B).continuous⟩ :
        C(EquivariantMap H K₀ B, Π j : J, MulAction.fixedPoints (L j) B)).comp
        ⟨fun φ : EquivariantMap H K₀ A ↦ f.comp φ, by
          rw [continuous_induced_rng]
          exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp continuous_induced_dom⟩ =
        (⟨Pi.map fun j ↦ f.fixedPointMap (L j),
          continuous_pi fun j ↦ (f.fixedPointMap (L j)).continuous.comp (continuous_apply j)⟩ :
          C(Π j, MulAction.fixedPoints (L j) A, Π j, MulAction.fixedPoints (L j) B)).comp
        ⟨eHomeo A, (eHomeo A).continuous⟩ := by
      refine ContinuousMap.ext fun φ ↦ funext fun j ↦ Subtype.ext ?_
      change f (φ (e.symm ⟨j, QuotientGroup.mk 1⟩)) = f (φ (e.symm ⟨j, QuotientGroup.mk 1⟩))
      rfl
    exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (eHomeo B).toHomotopyEquiv.isWeakHomotopyEquivalence
      (hsq ▸ (isWeakHomotopyEquivalence_pi (fun j ↦ f.fixedPointMap (L j))
        fun j ↦ hf (L j) (hL j)).comp
        (eHomeo A).toHomotopyEquiv.isWeakHomotopyEquivalence)
  | k + 1, KNext, _, _,
      @TopologicalSpace.EquivariantFiniteCWSkeleton.succ _ _ _ _ KPrev _ _
        prev J _ L hL _ _ _ attach inl inr hpo => by
    have : Fintype J := Fintype.ofFinite J
    have : T2Space KPrev := prev.t2Space
    have : T2Space KNext :=
      (TopologicalSpace.EquivariantFiniteCWSkeleton.succ
        prev J L KNext attach inl inr hpo).t2Space
    have ih := isWeakHomotopyEquivalence_postcomp_of_equivariantFiniteCWSkeleton f hf prev
    let SCell := Σ j : J, (H ⧸ L j) × ULift.{u} (StdSphere k)
    let DCell := Σ j : J, (H ⧸ L j) × ULift.{u} (StdClosedBall k)
    let smulS : SMul H SCell :=
      (@EquivariantCW.sigmaMulAction H _ J (fun j ↦ (H ⧸ L j) × ULift.{u} (StdSphere k))
        fun j ↦ EquivariantCW.prodLeftMulAction H (H ⧸ L j) (ULift.{u} (StdSphere k))).toSMul
    let smulD : SMul H DCell :=
      (@EquivariantCW.sigmaMulAction H _ J (fun j ↦ (H ⧸ L j) × ULift.{u} (StdClosedBall k))
        fun j ↦ EquivariantCW.prodLeftMulAction H (H ⧸ L j) (ULift.{u} (StdClosedBall k))).toSMul
    let inclSD : C(SCell, DCell) :=
      ⟨Sigma.map id fun _ ↦ Prod.map id (uliftSphereToBall k),
        Continuous.sigma_map fun _ ↦ continuous_id.prodMap (uliftSphereToBall k).continuous⟩
    let resMap (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
        TopCat.of (@EquivariantMap H DCell Z _ _ smulD _) ⟶
        TopCat.of (@EquivariantMap H SCell Z _ _ smulS _) :=
      TopCat.ofHom
        ⟨fun φ ↦
          { toContinuousMap := φ.toContinuousMap.comp inclSD
            map_smul' := fun h ⟨j, q, x⟩ ↦
              @EquivariantMap.map_smul _ _ _ _ _ smulD _ φ h
                ⟨j, q, uliftSphereToBall k x⟩ }, by
         rw [continuous_induced_rng]
         exact (ContinuousMap.continuous_precomp inclSD).comp continuous_induced_dom⟩
    let attMap (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
        TopCat.of (EquivariantMap H KPrev Z) ⟶
        TopCat.of (@EquivariantMap H SCell Z _ _ smulS _) :=
      TopCat.ofHom
        ⟨fun φ ↦ φ.comp attach, by
          rw [continuous_induced_rng]
          exact (ContinuousMap.continuous_precomp attach.toContinuousMap).comp
            continuous_induced_dom⟩
    let homeoD (Z : Type u) [TopologicalSpace Z] [MulAction H Z] [ContinuousSMul H Z] :
        @EquivariantMap H DCell Z _ _ smulD _ ≃ₜ
        Π j : J, C(ULift.{u} (StdClosedBall k), MulAction.fixedPoints (L j) Z) :=
      (@equivariantMapSigmaHomeomorph H _ J
        (fun j ↦ (H ⧸ L j) × ULift.{u} (StdClosedBall k)) _ _
        (fun j ↦ EquivariantCW.prodLeftMulAction H (H ⧸ L j) _) Z _ _).trans
        (Homeomorph.piCongrRight fun j ↦
          equivariantMapOrbitProdHomeomorph H (L j) (ULift.{u} (StdClosedBall k)) Z)
    let homeoS (Z : Type u) [TopologicalSpace Z] [MulAction H Z] [ContinuousSMul H Z] :
        @EquivariantMap H SCell Z _ _ smulS _ ≃ₜ
        Π j : J, C(ULift.{u} (StdSphere k), MulAction.fixedPoints (L j) Z) :=
      (@equivariantMapSigmaHomeomorph H _ J
        (fun j ↦ (H ⧸ L j) × ULift.{u} (StdSphere k)) _ _
        (fun j ↦ EquivariantCW.prodLeftMulAction H (H ⧸ L j) _) Z _ _).trans
        (Homeomorph.piCongrRight fun j ↦
          equivariantMapOrbitProdHomeomorph H (L j) (ULift.{u} (StdSphere k)) Z)
    have hres_serre : ∀ (Z : Type u) [TopologicalSpace Z] [MulAction H Z] [ContinuousSMul H Z],
        TauCeti.TopCat.serreFibrations (resMap Z) := by
      intro Z _ _ _
      rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
      intro m g₀ H₀ hH₀
      have hlift : ∀ j : J, ∃ Gj : C(unitInterval × (Fin m → unitInterval),
          C(ULift.{u} (StdClosedBall k), MulAction.fixedPoints (L j) Z)),
          (∀ (t : unitInterval) (q : Fin m → unitInterval),
            (Gj (t, q)).comp (uliftSphereToBall k) = homeoS Z (H₀ (t, q)) j) ∧
          (∀ q : Fin m → unitInterval, Gj (0, q) = homeoD Z (g₀ q) j) := by
        intro j
        have hserre_j := TauCeti.TopCat.mem_serreFibrations_iff_cube.1
          (serreFibrations_closedBall_sphere_precomp k
            (TopCat.of (MulAction.fixedPoints (L j) Z))) m
        let fj : C(Fin m → unitInterval,
            C(ULift.{u} (StdClosedBall k), MulAction.fixedPoints (L j) Z)) :=
          ⟨fun q ↦ homeoD Z (g₀ q) j,
            (continuous_apply j).comp ((homeoD Z).continuous.comp g₀.continuous)⟩
        let Hj : C(unitInterval × (Fin m → unitInterval),
            C(ULift.{u} (StdSphere k), MulAction.fixedPoints (L j) Z)) :=
          ⟨fun p ↦ homeoS Z (H₀ p) j,
            (continuous_apply j).comp ((homeoS Z).continuous.comp H₀.continuous)⟩
        obtain ⟨Gj, hG_proj, hG0⟩ := hserre_j fj Hj fun q ↦ by
          ext x
          exact DFunLike.congr_fun (hH₀ q) ⟨j, QuotientGroup.mk 1, x⟩
        exact ⟨Gj, fun t q ↦ congrArg (fun F ↦ F (t, q)) hG_proj, hG0⟩
      choose Gj hGj_proj hGj0 using hlift
      let G : C(unitInterval × (Fin m → unitInterval), @EquivariantMap H DCell Z _ _ smulD _) :=
        ⟨fun p ↦ (homeoD Z).symm fun j ↦ Gj j p,
          (homeoD Z).symm.continuous.comp (continuous_pi fun j ↦ (Gj j).continuous)⟩
      refine ⟨G, ?_, fun q ↦ ?_⟩
      · ext ⟨t, q⟩ ⟨j, qH, x⟩
        have h1 := hGj_proj j t q
        have h2 : homeoS Z (resMap Z (G (t, q))) j = (Gj j (t, q)).comp (uliftSphereToBall k) := by
          have heq : homeoD Z (G (t, q)) j = Gj j (t, q) := by
            have hD : homeoD Z (G (t, q)) = fun i ↦ Gj i (t, q) :=
              (homeoD Z).apply_symm_apply _
            exact congrFun hD j
          rw [← heq]
          refine ContinuousMap.ext fun y ↦ Subtype.ext ?_
          change (G (t, q)) ⟨j, QuotientGroup.mk 1, uliftSphereToBall k y⟩ =
            (G (t, q)) ⟨j, QuotientGroup.mk 1, uliftSphereToBall k y⟩
          rfl
        have h3 := congrArg (fun ψ ↦ (ψ x).1) (h2.trans h1)
        induction qH using QuotientGroup.induction_on with | _ g =>
        have hm1 := (resMap Z (G (t, q))).map_smul g ⟨j, QuotientGroup.mk 1, x⟩
        have hm2 := (H₀ (t, q)).map_smul g ⟨j, QuotientGroup.mk 1, x⟩
        have hq : g • (QuotientGroup.mk (1 : H) : H ⧸ L j) = QuotientGroup.mk g :=
          Quotient.sound' (by simp)
        dsimp [resMap] at hm1 ⊢
        rw [← hq]
        change (G (t, q)) (inclSD (g • ⟨j, QuotientGroup.mk 1, x⟩)) =
          (H₀ (t, q)) (g • ⟨j, QuotientGroup.mk 1, x⟩)
        rw [hm1, hm2]
        exact congrArg (fun z : Z ↦ g • z) h3
      · apply (homeoD Z).injective
        change homeoD Z ((homeoD Z).symm fun j ↦ Gj j (0, q)) = homeoD Z (g₀ q)
        rw [(homeoD Z).apply_symm_apply]
        funext j
        exact hGj0 j q
    let postD : C(@EquivariantMap H DCell A _ _ smulD _, @EquivariantMap H DCell B _ _ smulD _) :=
      ⟨fun φ ↦ f.comp φ, by
        rw [continuous_induced_rng]
        exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp continuous_induced_dom⟩
    let postS : C(@EquivariantMap H SCell A _ _ smulS _, @EquivariantMap H SCell B _ _ smulS _) :=
      ⟨fun φ ↦ f.comp φ, by
        rw [continuous_induced_rng]
        exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp continuous_induced_dom⟩
    have hpostD_we : postD.IsWeakHomotopyEquivalence := by
      have hsq : (⟨homeoD B, (homeoD B).continuous⟩ :
          C(_, Π j : J, C(ULift.{u} (StdClosedBall k), MulAction.fixedPoints (L j) B))).comp postD =
          (⟨Pi.map fun j ↦ postcompMap _ (f.fixedPointMap (L j)),
            continuous_pi fun j ↦
              (postcompMap _ (f.fixedPointMap (L j))).continuous.comp (continuous_apply j)⟩ :
            C(Π j, C(ULift.{u} (StdClosedBall k), MulAction.fixedPoints (L j) A),
              Π j, C(ULift.{u} (StdClosedBall k), MulAction.fixedPoints (L j) B))).comp
          ⟨homeoD A, (homeoD A).continuous⟩ := by
        ext φ j x
        rfl
      exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
        (homeoD B).toHomotopyEquiv.isWeakHomotopyEquivalence
        (hsq ▸ (isWeakHomotopyEquivalence_pi _ fun j ↦
          isWeakHomotopyEquivalence_closedBall_precomp k (hf (L j) (hL j))).comp
          (homeoD A).toHomotopyEquiv.isWeakHomotopyEquivalence)
    have hpostS_we : postS.IsWeakHomotopyEquivalence := by
      have hsq : (⟨homeoS B, (homeoS B).continuous⟩ :
          C(_, Π j : J, C(ULift.{u} (StdSphere k), MulAction.fixedPoints (L j) B))).comp postS =
          (⟨Pi.map fun j ↦ postcompMap _ (f.fixedPointMap (L j)),
            continuous_pi fun j ↦
              (postcompMap _ (f.fixedPointMap (L j))).continuous.comp (continuous_apply j)⟩ :
            C(Π j, C(ULift.{u} (StdSphere k), MulAction.fixedPoints (L j) A),
              Π j, C(ULift.{u} (StdSphere k), MulAction.fixedPoints (L j) B))).comp
          ⟨homeoS A, (homeoS A).continuous⟩ := by
        ext φ j x
        rfl
      exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
        (homeoS B).toHomotopyEquiv.isWeakHomotopyEquivalence
        (hsq ▸ (isWeakHomotopyEquivalence_pi _ fun j ↦
          isWeakHomotopyEquivalence_sphere_precomp k (hf (L j) (hL j))).comp
          (homeoS A).toHomotopyEquiv.isWeakHomotopyEquivalence)
    have hq_push : Topology.IsQuotientMap
        (Sum.elim (TopCat.ofHom inl.toContinuousMap) (TopCat.ofHom inr.toContinuousMap) :
          KPrev ⊕ DCell → KNext) :=
      isQuotientMap_pushout_sumElim hpo
    have : CompactSpace KPrev := prev.compactSpace
    have : CompactSpace KNext :=
      (TopologicalSpace.EquivariantFiniteCWSkeleton.succ
        prev J L KNext attach inl inr hpo).compactSpace
    have : ∀ j : J, CompactSpace (H ⧸ L j) := fun _ ↦ Quotient.compactSpace
    have : CompactSpace (StdClosedBall k) :=
      isCompact_iff_compactSpace.mp
        (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    have : CompactSpace DCell := inferInstance
    have : T2Space DCell := inferInstance
    have : LocallyCompactSpace KPrev := inferInstance
    have : LocallyCompactSpace DCell := inferInstance
    let pbObj (Z : Type u) [TopologicalSpace Z] [MulAction H Z] : TopCat.{u} :=
      TopCat.of.{u} { q : EquivariantMap H KPrev Z × @EquivariantMap H DCell Z _ _ smulD _ //
        attMap Z q.1 = resMap Z q.2 }
    let pbCoc (Z : Type u) [TopologicalSpace Z] [MulAction H Z] (q : pbObj Z) :
        PushoutCocone (TopCat.ofHom (@EquivariantMap.toContinuousMap H _ KPrev _ _
          (@EquivariantCW.sigmaMulAction H _ J (fun j ↦ (H ⧸ L j) × ULift.{u} (StdSphere k))
            fun j ↦ EquivariantCW.prodLeftMulAction H (H ⧸ L j)
              (ULift.{u} (StdSphere k))).toSMul _ attach))
          (TopCat.ofHom
            (⟨Sigma.map id fun _ ↦ Prod.map id (uliftSphereToBall k),
              Continuous.sigma_map fun _ ↦
                continuous_id.prodMap (uliftSphereToBall k).continuous⟩ :
              C(Σ j : J, (H ⧸ L j) × ULift.{u} (StdSphere k),
                Σ j : J, (H ⧸ L j) × ULift.{u} (StdClosedBall k)))) :=
      PushoutCocone.mk (TopCat.ofHom q.1.1.toContinuousMap)
        (TopCat.ofHom (@EquivariantMap.toContinuousMap H DCell Z _ _ smulD _ q.1.2))
        (by
          ext z
          exact DFunLike.congr_fun (congrArg EquivariantMap.toContinuousMap q.2) z)
    let pbHomeo (Z : Type u) [TopologicalSpace Z] [MulAction H Z] :
        EquivariantMap H KNext Z ≃ₜ pbObj Z :=
      { toFun := fun φ ↦
          ⟨(φ.comp inl, φ.comp inr), by
            ext ⟨j, q, x⟩
            exact congrArg φ (ConcreteCategory.congr_hom hpo.w ⟨j, q, x⟩)⟩
        invFun := fun q ↦
          { toContinuousMap := (hpo.isColimit.desc (pbCoc Z q)).hom
            map_smul' := fun h x ↦ by
              let descMap : C(KNext, Z) := (hpo.isColimit.desc (pbCoc Z q)).hom
              obtain ⟨z, rfl⟩ := hq_push.surjective x
              rcases z with (x₁ | x₂)
              · have h1 : descMap (inl x₁) = q.1.1 x₁ :=
                  ConcreteCategory.congr_hom
                    (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.left) x₁
                have h2 : descMap (inl (h • x₁)) = q.1.1 (h • x₁) :=
                  ConcreteCategory.congr_hom
                    (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.left) (h • x₁)
                have hpt1 : descMap (h • inl x₁) = descMap (inl (h • x₁)) :=
                  congrArg descMap (inl.map_smul h x₁).symm
                calc
                  descMap (h • inl x₁) = descMap (inl (h • x₁)) := hpt1
                  _ = q.1.1 (h • x₁) := h2
                  _ = h • q.1.1 x₁ := q.1.1.map_smul h x₁
                  _ = h • descMap (inl x₁) := congrArg (fun z : Z ↦ h • z) h1.symm
              · have h1 : descMap (inr x₂) = q.1.2 x₂ :=
                  ConcreteCategory.congr_hom
                    (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.right) x₂
                have h2 : descMap (inr (h • x₂)) = q.1.2 (h • x₂) :=
                  ConcreteCategory.congr_hom
                    (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.right) (h • x₂)
                have hpt2 : descMap (h • inr x₂) = descMap (inr (h • x₂)) :=
                  congrArg descMap (inr.map_smul h x₂).symm
                calc
                  descMap (h • inr x₂) = descMap (inr (h • x₂)) := hpt2
                  _ = q.1.2 (h • x₂) := h2
                  _ = h • q.1.2 x₂ := q.1.2.map_smul h x₂
                  _ = h • descMap (inr x₂) := congrArg (fun z : Z ↦ h • z) h1.symm }
        left_inv := fun φ ↦ EquivariantMap.ext fun x ↦
          (ConcreteCategory.congr_hom
            (hpo.isColimit.uniq
              (PushoutCocone.mk (TopCat.ofHom (φ.comp inl).toContinuousMap)
                (TopCat.ofHom (φ.comp inr).toContinuousMap) _)
              (TopCat.ofHom φ.toContinuousMap)
              fun s ↦ by rcases s with (_ | (_ | _)) <;> ext w <;> rfl) x).symm
        right_inv := fun q ↦ by
          apply Subtype.ext
          apply Prod.ext
          · refine EquivariantMap.ext fun x₁ ↦ ?_
            exact ConcreteCategory.congr_hom
              (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.left) x₁
          · refine EquivariantMap.ext fun x₂ ↦ ?_
            exact ConcreteCategory.congr_hom
              (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.right) x₂
        continuous_toFun :=
          ((by
              rw [continuous_induced_rng]
              exact (ContinuousMap.continuous_precomp inl.toContinuousMap).comp
                continuous_induced_dom :
              Continuous fun φ : EquivariantMap H KNext Z ↦ φ.comp inl).prodMk
            (by
              rw [continuous_induced_rng]
              exact (ContinuousMap.continuous_precomp inr.toContinuousMap).comp
                continuous_induced_dom :
              Continuous fun φ : EquivariantMap H KNext Z ↦ φ.comp inr)).subtype_mk
            (fun φ ↦ by
              ext ⟨j, q, x⟩
              exact congrArg φ (ConcreteCategory.congr_hom hpo.w ⟨j, q, x⟩))
        continuous_invFun := by
          rw [continuous_induced_rng]
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          have hq_prod : Topology.IsQuotientMap
              (Prod.map (id : pbObj Z → pbObj Z)
                (Sum.elim (TopCat.ofHom inl.toContinuousMap)
                  (TopCat.ofHom inr.toContinuousMap))) :=
            (isProperMap_id.prodMap hq_push.continuous.isProperMap).isClosedMap.isQuotientMap
              (continuous_id.prodMap hq_push.continuous)
              (Function.surjective_id.prodMap hq_push.surjective)
          rw [hq_prod.continuous_iff]
          let eSum : pbObj Z × (KPrev ⊕ DCell) ≃ₜ (pbObj Z × KPrev) ⊕ (pbObj Z × DCell) :=
            Homeomorph.prodSumDistrib
          have hcomp :
              ((fun p : pbObj Z × KNext ↦ (hpo.isColimit.desc (pbCoc Z p.1)).hom p.2) ∘
                Prod.map id
                  (Sum.elim (TopCat.ofHom inl.toContinuousMap)
                    (TopCat.ofHom inr.toContinuousMap))) =
              (Sum.elim
                (fun r : pbObj Z × KPrev ↦ r.1.1.1 r.2)
                (fun r : pbObj Z × DCell ↦ r.1.1.2 r.2)) ∘ eSum := by
            ext ⟨q, (x₁ | x₂)⟩
            · exact ConcreteCategory.congr_hom
                (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.left) x₁
            · exact ConcreteCategory.congr_hom
                (hpo.isColimit.fac (pbCoc Z q) WalkingSpan.right) x₂
          change Continuous
            ((fun p : pbObj Z × KNext ↦ (hpo.isColimit.desc (pbCoc Z p.1)).hom p.2) ∘
              Prod.map id
                (Sum.elim (TopCat.ofHom inl.toContinuousMap) (TopCat.ofHom inr.toContinuousMap)))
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
                continuous_snd)⟩).comp
            eSum.continuous }
    let postPrev : C(EquivariantMap H KPrev A, EquivariantMap H KPrev B) :=
      ⟨fun φ ↦ f.comp φ, by
        rw [continuous_induced_rng]
        exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp continuous_induced_dom⟩
    let pbMap : pbObj A ⟶ pbObj B :=
      TopCat.ofHom.{u}
        (⟨fun q : pbObj A ↦ ⟨(postPrev q.1.1, postD q.1.2), by
          ext z
          exact congrArg f (DFunLike.congr_fun q.2 z)⟩,
          ((postPrev.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (postD.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk
            (fun q : pbObj A ↦ by
              ext z
              exact congrArg f (DFunLike.congr_fun q.2 z))⟩ :
          C(pbObj A, pbObj B))
    have hpb_we : pbMap.hom.IsWeakHomotopyEquivalence :=
      isWeakHomotopyEquivalence_pullback_map
        (k' := attMap A) (p' := resMap A) (k := attMap B) (p := resMap B)
        (g₁ := TopCat.ofHom.{u} postPrev) (g := TopCat.ofHom.{u} postS)
        (f := TopCat.ofHom.{u} postD)
        (hres_serre A) (hres_serre B)
        ⟨by ext φ x; rfl⟩ ⟨by ext φ x; rfl⟩ ih hpostS_we hpostD_we
    have hsq : (⟨pbHomeo B, (pbHomeo B).continuous⟩ :
        C(EquivariantMap H KNext B, pbObj B)).comp
        ⟨fun φ : EquivariantMap H KNext A ↦ f.comp φ, by
          rw [continuous_induced_rng]
          exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp continuous_induced_dom⟩ =
        pbMap.hom.comp ⟨pbHomeo A, (pbHomeo A).continuous⟩ := by
      ext φ <;> rfl
    exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (pbHomeo B).toHomotopyEquiv.isWeakHomotopyEquivalence
      (hsq ▸ hpb_we.comp (pbHomeo A).toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- Restrict a `G`-equivariant continuous map to a subgroup `H ≤ G`. -/
def restrictSubgroupEquivariantMap {G : Type u} [Group G]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y]
    (H : Subgroup G) (f : EquivariantMap G X Y) :
    EquivariantMap H X Y where
  toContinuousMap := f.toContinuousMap
  map_smul' h x := f.map_smul (h : G) x

/-- For a closed subgroup `H ≤ G` of a compact Hausdorff topological group `G`, a `G`-weak homotopy
equivalence `f : A ⟶ B` in `GCGWHObj.{u, u} G`, and a compact `G`-CW complex `K` admitting an
equivariant finite `H`-CW skeleton `TopologicalSpace.EquivariantFiniteCWSkeleton H d K`,
post-composition `EquivariantMap H K A → EquivariantMap H K B` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_equivariantMap_postcomp
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {K : Type u} [TopologicalSpace K] [MulAction G K]
    {d : ℕ}
    (sk : @TopologicalSpace.EquivariantFiniteCWSkeleton H _ _ d K _
      (MulAction.compHom K H.subtype))
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f) :
    (@ContinuousMap.mk (EquivariantMap H K A) (EquivariantMap H K B) _ _
      (fun φ : EquivariantMap H K A ↦
        (restrictSubgroupEquivariantMap H (GCGWHHom.toEquivariantMap f)).comp φ)
      (by
        rw [continuous_induced_rng]
        exact (ContinuousMap.continuous_postcomp
          (GCGWHHom.toEquivariantMap f).toContinuousMap).comp
          continuous_induced_dom)).IsWeakHomotopyEquivalence := by
  have : IsClosed (H : Set G) := hH
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : T2Space H := inferInstance
  let fH : EquivariantMap H A B :=
    restrictSubgroupEquivariantMap H (GCGWHHom.toEquivariantMap f)
  refine isWeakHomotopyEquivalence_postcomp_of_equivariantFiniteCWSkeleton fH (fun L hL ↦ ?_) sk
  let LG : Subgroup G := L.map H.subtype
  have hLG_closed : IsClosed (LG : Set G) := by
    have heq : (LG : Set G) = Subtype.val '' (L : Set H) := by
      ext g
      simp [LG]
    rw [heq]
    exact hH.isClosedMap_subtype_val _ hL
  let eA : MulAction.fixedPoints L A ≃ₜ MulAction.fixedPoints LG A :=
    { toFun := fun a ↦ ⟨a.1, fun m ↦ by
        rcases m with ⟨_, l, hl, rfl⟩
        exact a.2 ⟨l, hl⟩⟩
      invFun := fun a ↦ ⟨a.1, fun l ↦ a.2 ⟨l, ⟨l, l.2, rfl⟩⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let eB : MulAction.fixedPoints L B ≃ₜ MulAction.fixedPoints LG B :=
    { toFun := fun b ↦ ⟨b.1, fun m ↦ by
        rcases m with ⟨_, l, hl, rfl⟩
        exact b.2 ⟨l, hl⟩⟩
      invFun := fun b ↦ ⟨b.1, fun l ↦ b.2 ⟨l, ⟨l, l.2, rfl⟩⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hsq : (⟨eB, eB.continuous⟩ :
      C(MulAction.fixedPoints L B, MulAction.fixedPoints LG B)).comp (fH.fixedPointMap L) =
      ((GCGWHHom.toEquivariantMap f).fixedPointMap LG).comp ⟨eA, eA.continuous⟩ := by
    ext a
    rfl
  exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
    eB.toHomotopyEquiv.isWeakHomotopyEquivalence
    (hsq ▸ (hf LG hLG_closed).comp eA.toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- Post-composition `C(K, A) → C(K, B)` with a `G`-weak homotopy equivalence `f : A ⟶ B`
induces a weak homotopy equivalence on `H`-fixed points of the conjugation action for every closed
subgroup `H ≤ G` when `K` admits an equivariant finite `H`-CW skeleton. -/
theorem isWeakHomotopyEquivalence_conjAct_fixedPoints_postcomp
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    {K : Type u} [TopologicalSpace K] [MulAction G K] [ContinuousConstSMul G K]
    {d : ℕ}
    (sk : @TopologicalSpace.EquivariantFiniteCWSkeleton H _ _ d K _
      (MulAction.compHom K H.subtype))
    {A B : GCGWHObj.{u, u} G} (f : A ⟶ B) (hf : standardGWeakEquivalences G f) :
    (@ContinuousMap.mk
      {φ : C(K, A) // ∀ h : H, conjAct (h : G) φ = φ}
      {ψ : C(K, B) // ∀ h : H, conjAct (h : G) ψ = ψ} _ _
      (fun φ ↦ ⟨(GCGWHHom.toEquivariantMap f).toContinuousMap.comp φ.1, fun h ↦ by
        ext k
        rw [conjAct_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
        change (h : G) • (GCGWHHom.toEquivariantMap f) (φ.1 ((h : G)⁻¹ • k)) =
          (GCGWHHom.toEquivariantMap f) (φ.1 k)
        rw [← EquivariantMap.map_smul (GCGWHHom.toEquivariantMap f) (h : G) (φ.1 ((h : G)⁻¹ • k)),
          ← conjAct_apply, φ.2 h]⟩)
      ((ContinuousMap.continuous_postcomp
        (GCGWHHom.toEquivariantMap f).toContinuousMap).comp continuous_subtype_val |>.subtype_mk
        _)).IsWeakHomotopyEquivalence := by
  let eA := fixedPointsConjContinuousMapHomeomorph (G := G) (K := K) (X := A) H
  let eB := fixedPointsConjContinuousMapHomeomorph (G := G) (K := K) (X := B) H
  have hsq : (⟨eB, eB.continuous⟩ :
      C({ψ : C(K, B) // ∀ h : H, conjAct (h : G) ψ = ψ}, EquivariantMap H K B)).comp
      ⟨fun φ ↦ ⟨(GCGWHHom.toEquivariantMap f).toContinuousMap.comp φ.1, fun h ↦ by
        ext k
        rw [conjAct_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
        change (h : G) • (GCGWHHom.toEquivariantMap f) (φ.1 ((h : G)⁻¹ • k)) =
          (GCGWHHom.toEquivariantMap f) (φ.1 k)
        rw [← EquivariantMap.map_smul (GCGWHHom.toEquivariantMap f) (h : G) (φ.1 ((h : G)⁻¹ • k)),
          ← conjAct_apply, φ.2 h]⟩,
        ((ContinuousMap.continuous_postcomp
          (GCGWHHom.toEquivariantMap f).toContinuousMap).comp continuous_subtype_val |>.subtype_mk
          _)⟩ =
      (@ContinuousMap.mk (EquivariantMap H K A) (EquivariantMap H K B) _ _
        (fun φ : EquivariantMap H K A ↦
          (restrictSubgroupEquivariantMap H (GCGWHHom.toEquivariantMap f)).comp φ)
        (by
          rw [continuous_induced_rng]
          exact (ContinuousMap.continuous_postcomp
            (GCGWHHom.toEquivariantMap f).toContinuousMap).comp
            continuous_induced_dom)).comp ⟨eA, eA.continuous⟩ := by
    ext φ k
    rfl
  exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
    eB.toHomotopyEquiv.isWeakHomotopyEquivalence
    (hsq ▸ (isWeakHomotopyEquivalence_equivariantMap_postcomp H hH sk f hf).comp
      eA.toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- Natural transformation between sequential mapping-space diagrams
`equivariantMapTopDiagram K (CX ⋙ gcgwhForgetToTop G) H ⟶`
`equivariantMapTopDiagram K (X ⋙ gcgwhForgetToTop G) H`
induced by post-composition with a natural transformation `w : CX ⟶ X`. -/
def equivariantMapTopNatTrans
    {G : Type u} [Group G] [TopologicalSpace G]
    (K : Type u) [TopologicalSpace K] [MulAction G K]
    {CX X : ℕ ⥤ GCGWHObj.{u, u} G} (w : CX ⟶ X) (H : Subgroup G) :
    @equivariantMapTopDiagram G _ K _ _ (CX ⋙ gcgwhForgetToTop G)
      (fun n ↦ (CX.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (CX.map (homOfLE (Nat.le_succ n)))) g x) H ⟶
    @equivariantMapTopDiagram G _ K _ _ (X ⋙ gcgwhForgetToTop G)
      (fun n ↦ (X.obj n).mulAction)
      (fun n g x ↦ EquivariantMap.map_smul
        (GCGWHHom.toEquivariantMap (X.map (homOfLE (Nat.le_succ n)))) g x) H where
  app n :=
    let instCX : MulAction G ((CX ⋙ gcgwhForgetToTop G).obj n) := (CX.obj n).mulAction
    let instX : MulAction G ((X ⋙ gcgwhForgetToTop G).obj n) := (X.obj n).mulAction
    let wnH : @EquivariantMap H ((CX ⋙ gcgwhForgetToTop G).obj n)
        ((X ⋙ gcgwhForgetToTop G).obj n) _ _
        (@Subgroup.instMulActionSubtypeMem G _ _ instCX).toSMul
        (@Subgroup.instMulActionSubtypeMem G _ _ instX).toSMul :=
      @restrictSubgroupEquivariantMap G _
        ((CX ⋙ gcgwhForgetToTop G).obj n) ((X ⋙ gcgwhForgetToTop G).obj n)
        _ _ instCX instX H (GCGWHHom.toEquivariantMap (w.app n))
    TopCat.ofHom
      ⟨fun φ : EquivariantMap H K ((CX ⋙ gcgwhForgetToTop G).obj n) ↦ wnH.comp φ,
       by
         rw [continuous_induced_rng]
         exact (ContinuousMap.continuous_postcomp
           (GCGWHHom.toEquivariantMap (w.app n)).toContinuousMap).comp
           continuous_induced_dom⟩
  naturality := fun {m n} f ↦ by
    ext φ
    let _ : MulAction G ((CX ⋙ gcgwhForgetToTop G).obj m) := (CX.obj m).mulAction
    let _ : MulAction G ((CX ⋙ gcgwhForgetToTop G).obj n) := (CX.obj n).mulAction
    let _ : MulAction G ((X ⋙ gcgwhForgetToTop G).obj m) := (X.obj m).mulAction
    let _ : MulAction G ((X ⋙ gcgwhForgetToTop G).obj n) := (X.obj n).mulAction
    let φ' : EquivariantMap H K ((CX ⋙ gcgwhForgetToTop G).obj m) := φ
    refine EquivariantMap.ext fun k ↦ ?_
    exact congrArg (fun u : CX.obj m ⟶ X.obj n ↦ GCGWHHom.toEquivariantMap u (φ' k))
      (w.naturality f)

end CellularInduction

end Papers.arxiv_2508_19037
