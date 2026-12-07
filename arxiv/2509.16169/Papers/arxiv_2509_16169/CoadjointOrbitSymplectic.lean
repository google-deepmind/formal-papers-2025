module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16169.SemidirectReduction
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint.LieGroup
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Descent

/-!
# Smooth Coadjoint-Orbit Symplectic Manifolds and Proposition 1 (`SympOfOrbs`)

This module upgrades the algebraic tangent-model KKS symplectomorphism in
`Papers/arxiv_2509_16169/SemidirectReduction.lean` to the full smooth-manifold level for
finite-dimensional Lie groups (using `TauCeti`'s homogeneous space charts
`Subgroup.quotientChartedSpaceOfIsClosed`, `Module.Dual.leftInvariantKirillovForm`, and
`TauCeti.SmoothForm.descendedForm`), formalizing Section 2.2 (`2.2_The_problem.tex`, Eqs.
(2.6)–(2.7)) and Section 2.3.1, Proposition 1 (`2.3.1_Intmed_res.tex`, `SympOfOrbs`,
lines 41–86) of Goncharov (`arXiv:2509.16169v2`).

## Main declarations

* `Papers.arxiv_2509_16169.coadjointOrbitSymplecticForm`: the descended KKS symplectic `2`-form on
  the homogeneous space `G ⧸ G_\nu`, proven symplectic in
  `Papers.arxiv_2509_16169.coadjointOrbitSymplecticForm_isSymplectic`.
* `Papers.arxiv_2509_16169.coadjointOrbitEquiv` and
  `Papers.arxiv_2509_16169.coadjointOrbitSymplectomorphism`: the smooth diffeomorphism
  `(H ⧸ H_{\nu_H}) \simeqₘ^\infty (G ⧸ G_{\nu_G})` induced by `h \mapsto \iota(h)` under
  factorization `G = \iota(H) G_{\nu_G}`, pulling back the KKS symplectic form on `G ⧸ G_{\nu_G}`
  to that on `H ⧸ H_{\nu_H}`.
* `Papers.arxiv_2509_16169.sympOfOrbs_coadjointOrbitSymplectomorphism`: central-extension
  formulation of Proposition 1 (`SympOfOrbs`) deriving the smooth orbit symplectomorphism from
  `\mathfrak{g}_{(\eta, a)} \oplus \mathfrak{h} = \mathfrak{g}` and
  `\gamma_{\mathfrak{g}}|_{\mathfrak{h} \times \mathfrak{h}} = \gamma_{\mathfrak{h}}`.
-/

public section

open Function LieModule.Cohomology Manifold Module TauCeti TauCeti.Lie
open scoped ContDiff LieGroup Manifold

namespace Papers.arxiv_2509_16169

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Helpers

private theorem mfderiv_mul_left_apply_of_eq_one
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (g x : G) (hx : x = 1) (w : E) :
    mfderiv I I (fun y : G ↦ g * y) x w = mfderiv I I (fun y : G ↦ g * y) 1 w := by
  subst hx
  rfl

private theorem mfderiv_monoidHom_mulInvariantVectorField'
    {E H G E' H' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    [CompleteSpace E] [CompleteSpace E']
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (g : G) (X : GroupLieAlgebra I G) :
    mfderiv I I' φ g (mulInvariantVectorField X g) =
      mulInvariantVectorField (φ.groupLieAlgebraLieHom X) (φ g) := by
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have : BoundarylessManifold I' G' := ContMDiffMul.boundarylessManifold
  simp only [mulInvariantVectorField]
  have hfun : (φ : G → G') ∘ (fun y : G ↦ g * y) = (fun z : G' ↦ φ g * z) ∘ φ := by
    funext y
    simp
  have h := congrArg (fun L : E →L[ℝ] E' ↦ L X)
    (mfderiv_congr (I := I) (I' := I') (x := (1 : G)) hfun)
  have hleft := mfderiv_comp (I := I) (I' := I) (I'' := I') (x := (1 : G))
    (g := (φ : G → G')) (f := fun y : G ↦ g * y)
    (φ.contMDiff_toFun.mdifferentiable (by simp)).mdifferentiableAt
    (mdifferentiableAt_mul_left (a := g))
  have hright := mfderiv_comp (I := I) (I' := I') (I'' := I') (x := (1 : G))
    (g := fun z : G' ↦ φ g * z) (f := (φ : G → G'))
    (mdifferentiableAt_mul_left (a := φ g))
    (φ.contMDiff_toFun.mdifferentiable (by simp)).mdifferentiableAt
  rw [hleft, hright, mul_one, map_one] at h
  rw [ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom,
    φ.toMonoidHom.groupLieAlgebraMap_apply I X]
  exact h

private theorem mfderiv_inv_mul_comp_monoidHom
    {E H G E' H' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    [CompleteSpace E] [CompleteSpace E']
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (h : G) (v : TangentSpace I h) :
    mfderiv I' I' ((φ h)⁻¹ * ·) (φ h) (mfderiv I I' φ h v) =
      φ.groupLieAlgebraLieHom (mfderiv I I (h⁻¹ * ·) h v) := by
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have : BoundarylessManifold I' G' := ContMDiffMul.boundarylessManifold
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) v
  rw [mfderiv_monoidHom_mulInvariantVectorField', mfderiv_inv_mul_mulInvariantVectorField,
    mfderiv_inv_mul_mulInvariantVectorField]

private noncomputable abbrev coadjointOrbitChartedSpace
    {E' H' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (ν : Dual ℝ (GroupLieAlgebra I' G')) :
    ChartedSpace (Subgroup.QuotientModelSpace I'
        ((TauCeti.Lie.coadjointRepresentation ℝ I' G').stabilizer ν))
      (G' ⧸ (TauCeti.Lie.coadjointRepresentation ℝ I' G').stabilizer ν) :=
  Subgroup.quotientChartedSpaceOfIsClosed I'
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation I' ν)

private theorem isManifold_coadjointOrbit
    {E' H' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (ν : Dual ℝ (GroupLieAlgebra I' G')) :
    let _ := coadjointOrbitChartedSpace I' ν
    IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace I'
        ((TauCeti.Lie.coadjointRepresentation ℝ I' G').stabilizer ν)) ∞
      (G' ⧸ (TauCeti.Lie.coadjointRepresentation ℝ I' G').stabilizer ν) :=
  Subgroup.isManifold_quotientOfIsClosed (I := I')
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation I' ν)

private theorem mpullback_injective_of_isSubmersion
    {E H M E' H' M' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f : M → M'} (hf : IsSubmersion I I' ∞ f) (hsurj : Surjective f)
    {β₁ β₂ : SmoothForm I' M' F k}
    (h : SmoothForm.mpullback f hf.contMDiff β₁ = SmoothForm.mpullback f hf.contMDiff β₂) :
    β₁ = β₂ := by
  have h1 := SmoothForm.descendedForm_mpullback (hf := hf) (hsurj := hsurj) β₁
  have h2 := (SmoothForm.eq_descendedForm_iff (hf := hf) (hsurj := hsurj)
    (α := SmoothForm.mpullback f hf.contMDiff β₁)
    (hα := by rw [SmoothForm.coe_mpullback]; exact RoughForm.isBasic_mpullback _)).2 h.symm
  exact h1.symm.trans h2.symm

end Helpers

/-! ### Smooth Coadjoint-Orbit Symplectic Manifolds -/

section CoadjointOrbitManifold

variable {EG HG G : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  (ν : Dual ℝ (GroupLieAlgebra IG G))

/-- The kernel of the left-invariant Kirillov `2`-form of `ν` at `g` equals the kernel of the
differential of the homogeneous-space projection `G → G ⧸ G_ν`. -/
theorem coadjointOrbit_ker_bilinFormAt_eq_ker_mfderiv (g : G) :
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    LinearMap.ker (ν.leftInvariantKirillovForm.bilinFormAt g) =
      (mfderiv IG
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν))
        (QuotientGroup.mk :
          G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) g).ker := by
  intro instCG
  classical
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let K := (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν
  have hK : IsClosed (K : Set G) :=
    TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := IG) hK
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG K) ∞ (G ⧸ K) :=
    Subgroup.isManifold_quotientOfIsClosed (I := IG) hK
  rw [ν.ker_bilinFormAt_leftInvariantKirillovForm g, Subgroup.ker_mfderiv_quotientMk (I := IG) hK g]
  have hcomp : (fun k : K ↦ g * (k : G)) = (fun x : G ↦ g * x) ∘ d.subtypeVal := by
    funext k
    simp
  have hd_sub : MDifferentiableAt 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule) IG
      (d.subtypeVal : K → G) 1 :=
    (d.subtypeVal.contMDiff_toFun.mdifferentiable (by simp)).mdifferentiableAt
  have hd_mul : MDifferentiableAt IG IG (fun x : G ↦ g * x) (d.subtypeVal (1 : K)) :=
    mdifferentiableAt_mul_left (a := g)
  have hmf_v (v : TangentSpace 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule) 1)
      (ξ : GroupLieAlgebra IG G)
      (hξ : (mfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule) IG
          (d.subtypeVal : K → G) 1 v : EG) = ξ) :
      mfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule) IG
          (fun k : K ↦ g * (k : G)) 1 v =
        mulInvariantVectorField ξ g := by
    have hmf := mfderiv_comp (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule))
      (I' := IG) (I'' := IG) (x := (1 : K)) hd_mul hd_sub
    have hmf' := DFunLike.congr_fun hmf v
    rw [ContinuousLinearMap.comp_apply, ← hcomp] at hmf'
    have hmf_eq (x : G) (hx : x = 1) (u : TangentSpace IG x) (hux : (u : EG) = ξ) :
        (mfderiv IG IG (fun y : G ↦ g * y) x u : EG) = mulInvariantVectorField ξ g := by
      subst hx
      have : u = ξ := hux
      subst this
      rfl
    exact hmf'.trans (hmf_eq (d.subtypeVal (1 : K)) (map_one d.subtypeVal) _ hξ)
  have h₁ : IG.IsInteriorPoint (1 : G) :=
    ContMDiffMul.isInteriorPoint (I := IG) (n := ∞) (by simp) 1
  have h₁K : (𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule)).IsInteriorPoint (1 : K) :=
    ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G) h₁
  let eK := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule)) (G := K) h₁K
  have hsub := lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation (I := IG) (ν := ν) h₁
  ext w
  simp only [mem_mulInvariantDistribution]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    have hmem : eG.symm ξ ∈ d.lieMapSubtypeVal.range := by
      rw [d.range_lieMapSubtypeVal_eq, hsub, LieSubalgebra.mem_comap,
        LieEquiv.coe_toLieHom, eG.apply_symm_apply]
      exact hξ
    obtain ⟨X, hX⟩ := hmem
    have hX' : lieMap d.subtypeVal X = eG.symm ξ := by
      rw [← d.lieMapSubtypeVal_apply]
      exact hX
    have hmap := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap d.subtypeVal X
    rw [hX', eG.apply_symm_apply] at hmap
    refine LinearMap.mem_range.2 ⟨eK X, ?_⟩
    exact hmf_v (eK X) ξ hmap.symm
  · intro hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
    have hX := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap d.subtypeVal (eK.symm v)
    rw [eK.apply_symm_apply, ← d.lieMapSubtypeVal_apply] at hX
    let ξ : GroupLieAlgebra IG G :=
      (mfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IG) K).toSubmodule) IG
        (d.subtypeVal : K → G) 1 v : EG)
    have hX' : eG (d.lieMapSubtypeVal (eK.symm v)) = ξ := hX
    have h1 : d.lieMapSubtypeVal (eK.symm v) ∈ lieSubalgebraOfSubgroup (I := IG) K :=
      d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup (eK.symm v)
    have h2 : d.lieMapSubtypeVal (eK.symm v) ∈
        (lieAnnihilator ℝ (GroupLieAlgebra IG G) ν).comap eG.toLieHom :=
      hsub ▸ h1
    rw [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, hX'] at h2
    exact ⟨ξ, h2, (hmf_v v ξ rfl).symm⟩

/-- The left-invariant Kirillov `2`-form `ν.leftInvariantKirillovForm` on `G` is basic for the
homogeneous-space projection `G → G ⧸ G_ν`. -/
theorem coadjointOrbit_isBasic_leftInvariantKirillovForm :
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    RoughForm.IsBasic (V := ℝ)
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν))
      (QuotientGroup.mk :
        G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
      ν.leftInvariantKirillovForm.1 := by
  let K := (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν
  have hK : IsClosed (K : Set G) :=
    TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IG hK
  have : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG K) ∞ (G ⧸ K) :=
    Subgroup.isManifold_quotientOfIsClosed (I := IG) hK
  have hq : ContMDiff IG 𝓘(ℝ, Subgroup.QuotientModelSpace IG K) ∞
      (QuotientGroup.mk : G → G ⧸ K) := Subgroup.contMDiff_quotientMk (I := IG) hK
  refine RoughForm.isBasic_of_mpullback_eq
    (σ := fun (k : K) (g : G) ↦ g * (k : G))
    (hq.mdifferentiable (by simp))
    (fun k ↦ (contMDiff_mul_right (I := IG) (n := ∞) (a := (k : G))).mdifferentiable (by simp))
    (fun k ↦ funext fun g ↦ QuotientGroup.eq.2 (by simp))
    (fun g₁ g₂ h ↦ Or.inr ⟨⟨g₁⁻¹ * g₂, QuotientGroup.eq.1 h⟩, by simp⟩)
    (fun g v j hv ↦ ?_)
    (fun k ↦ by
      have hk := congrArg Subtype.val
        (ν.mpullback_mul_right_leftInvariantKirillovForm_of_mem_stabilizer k.2)
      simpa only [SmoothForm.coe_mpullback] using hk)
  have hv_ker : v j ∈ LinearMap.ker (ν.leftInvariantKirillovForm.bilinFormAt g) := by
    rw [coadjointOrbit_ker_bilinFormAt_eq_ker_mfderiv ν g]
    exact hv
  have hv_eq : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv_eq]
  fin_cases j
  · exact (SmoothForm.mem_ker_bilinFormAt_iff.1 hv_ker) (v 1)
  · have h0 : ν.leftInvariantKirillovForm.1 g ![v 1, v 0] = 0 :=
      (SmoothForm.mem_ker_bilinFormAt_iff.1 hv_ker) (v 0)
    have halt := SmoothForm.isAlt_bilinFormAt ν.leftInvariantKirillovForm g
    have hadd := halt (v 0 + v 1)
    simp only [map_add, LinearMap.add_apply, SmoothForm.bilinFormAt_apply,
      SmoothBundleForm.eval₂_apply] at hadd
    have hs0 : ν.leftInvariantKirillovForm.1 g ![v 0, v 0] = 0 := by
      simpa only [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using halt (v 0)
    have hs1 : ν.leftInvariantKirillovForm.1 g ![v 1, v 1] = 0 := by
      simpa only [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using halt (v 1)
    linarith

/-- The Kirillov–Kostant–Souriau symplectic `2`-form on the coadjoint orbit homogeneous space
`G ⧸ G_ν`, obtained by descending `ν.leftInvariantKirillovForm` along `G → G ⧸ G_ν`
(`2.2_The_problem.tex`, Eqs. (2.6)–(2.7)). -/
noncomputable def coadjointOrbitSymplecticForm :
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)) ∞
        (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IG)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    SmoothTwoForm
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν))
      (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) :=
  let hK := TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IG hK
  have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
      ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)) ∞
      (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) :=
    Subgroup.isManifold_quotientOfIsClosed (I := IG) hK
  SmoothForm.descendedForm
    (Subgroup.isSubmersion_quotientMk (I := IG) hK)
    QuotientGroup.mk_surjective
    ν.leftInvariantKirillovForm
    (coadjointOrbit_isBasic_leftInvariantKirillovForm ν)

/-- `coadjointOrbitSymplecticForm` is closed and fiberwise nondegenerate on `G ⧸ G_ν`. -/
theorem coadjointOrbitSymplecticForm_isSymplectic :
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)) ∞
        (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IG)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    (coadjointOrbitSymplecticForm ν).IsSymplectic := by
  let hK := TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IG hK
  have : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
      ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)) ∞
      (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) :=
    Subgroup.isManifold_quotientOfIsClosed (I := IG) hK
  rw [coadjointOrbitSymplecticForm, SmoothTwoForm.isSymplectic_descendedForm_iff]
  exact ⟨ν.isClosed_leftInvariantKirillovForm,
    fun g ↦ coadjointOrbit_ker_bilinFormAt_eq_ker_mfderiv ν g⟩

/-- Pulling `coadjointOrbitSymplecticForm` back along the orbit projection `G → G ⧸ G_ν`
recovers `ν.leftInvariantKirillovForm`. -/
theorem mpullback_quotientMk_coadjointOrbitSymplecticForm :
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)) ∞
        (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IG)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν)
    SmoothForm.mpullback
        (QuotientGroup.mk : G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
        (Subgroup.contMDiff_quotientMk (I := IG)
          (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν))
        (coadjointOrbitSymplecticForm ν) =
      ν.leftInvariantKirillovForm := by
  let hK := TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG ν
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IG hK
  have : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
      ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν)) ∞
      (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer ν) :=
    Subgroup.isManifold_quotientOfIsClosed (I := IG) hK
  exact SmoothForm.mpullback_descendedForm

end CoadjointOrbitManifold

/-! ### Proposition 1 (`SympOfOrbs`): Smooth Symplectomorphism of Coadjoint Orbits -/

section OrbitSymplectomorphism

variable {EG HG G EH HH H : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [CompleteSpace EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  [CompleteSpace EH] [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH} [IH.Boundaryless]
  [TopologicalSpace H] [ChartedSpace HH H] [Group H] [LieGroup IH ∞ H]

private noncomputable def coadjointOrbitMap
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) :
    (H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) →
      (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) :=
  Quotient.lift
    (fun h : H ↦ (QuotientGroup.mk (ι h) :
      G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
    (fun h₁ h₂ hrel ↦ by
      rw [QuotientGroup.eq]
      have hh : h₁⁻¹ * h₂ ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH :=
        (QuotientGroup.leftRel_apply).1 hrel
      simpa only [map_mul, map_inv] using (hstab (h₁⁻¹ * h₂)).2 hh)

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [FiniteDimensional ℝ EH] [IH.Boundaryless]
  [CompleteSpace EG] [CompleteSpace EH] in
private theorem coadjointOrbitMap_comp_mk
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) :
    coadjointOrbitMap ι νG νH hstab ∘
        (QuotientGroup.mk : H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) =
      (QuotientGroup.mk : G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) ∘
        ι :=
  rfl

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [FiniteDimensional ℝ EH] [IH.Boundaryless]
  [CompleteSpace EG] [CompleteSpace EH] in
private theorem coadjointOrbitMap_bijective
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hfac : ∀ g : G, ∃ (h : H) (s : G),
      s ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ∧ g = ι h * s)
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) :
    Function.Bijective (coadjointOrbitMap ι νG νH hstab) := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · induction q₁ using Quotient.ind
    induction q₂ using Quotient.ind
    change (QuotientGroup.mk (ι _) :
      G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) =
        QuotientGroup.mk (ι _) at hq
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, hstab] at hq
    exact QuotientGroup.eq.2 hq
  · induction q using Quotient.ind with
    | _ g =>
      obtain ⟨h, s, hs, rfl⟩ := hfac g
      refine ⟨QuotientGroup.mk h, ?_⟩
      change (QuotientGroup.mk (ι h) :
        G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) =
          QuotientGroup.mk (ι h * s)
      rw [QuotientGroup.eq]
      simpa only [mul_assoc, inv_mul_cancel_left] using hs

omit [IG.Boundaryless] [IH.Boundaryless] in
private theorem mpullback_leftInvariantKirillovForm_eq
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hν : ∀ y : GroupLieAlgebra IH H, νH y = νG (ι.groupLieAlgebraLieHom y)) :
    SmoothForm.mpullback ι ι.contMDiff_toFun νG.leftInvariantKirillovForm =
      νH.leftInvariantKirillovForm := by
  refine SmoothBundleForm.ext_eval₂ fun h v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback]
  obtain ⟨ξ₀, rfl⟩ := exists_mulInvariantVectorField_eq (I := IH) v
  obtain ⟨ξ₁, rfl⟩ := exists_mulInvariantVectorField_eq (I := IH) w
  rw [mfderiv_monoidHom_mulInvariantVectorField', mfderiv_monoidHom_mulInvariantVectorField',
    νG.eval₂_leftInvariantKirillovForm_mulInvariantVectorField,
    νH.eval₂_leftInvariantKirillovForm_mulInvariantVectorField,
    ← LieHom.map_lie, ← hν]

omit [CompleteSpace EG] [CompleteSpace EH] in
private theorem coadjointOrbitMap_contMDiff
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) :
    let _ := coadjointOrbitChartedSpace IH νH
    let _ := coadjointOrbitChartedSpace IG νG
    ContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
      ∞ (coadjointOrbitMap ι νG νH hstab) := by
  intro instCH instCG
  have _ := isManifold_coadjointOrbit IH νH
  have _ := isManifold_coadjointOrbit IG νG
  have hqH := Subgroup.isSubmersion_quotientMk (I := IH)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
  have hqG := Subgroup.isSubmersion_quotientMk (I := IG)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
  exact (hqH.contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1
    (hqG.contMDiff.comp ι.contMDiff_toFun)

omit [CompleteSpace EG] [CompleteSpace EH] in
private theorem coadjointOrbitQuotient_mfderiv_comp
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (φ : (H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) →
      (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
    (hφ : let _ := coadjointOrbitChartedSpace IH νH
      let _ := coadjointOrbitChartedSpace IG νG
      ContMDiff
        𝓘(ℝ, Subgroup.QuotientModelSpace IH
          ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG)) ∞ φ)
    (hcomp : φ ∘
        (QuotientGroup.mk : H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) =
      (QuotientGroup.mk : G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) ∘
        ι)
    (h : H) (v : TangentSpace IH h) :
    let _ := coadjointOrbitChartedSpace IH νH
    let _ := coadjointOrbitChartedSpace IG νG
    mfderiv
        𝓘(ℝ, Subgroup.QuotientModelSpace IH
          ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
        φ (QuotientGroup.mk h)
        (mfderiv IH
          𝓘(ℝ, Subgroup.QuotientModelSpace IH
            ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
          (QuotientGroup.mk :
            H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) h v) =
      mfderiv IG
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
        (QuotientGroup.mk :
          G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) (ι h)
        (mfderiv IH IG ι h v) := by
  intro instCH instCG
  have _ := isManifold_coadjointOrbit IH νH
  have _ := isManifold_coadjointOrbit IG νG
  have h1 := mfderiv_comp
    (I := IH)
    (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace IH
      ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)))
    (I'' := 𝓘(ℝ, Subgroup.QuotientModelSpace IG
      ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG)))
    (x := h)
    (hφ.mdifferentiable (by simp) (QuotientGroup.mk h))
    ((Subgroup.contMDiff_quotientMk (I := IH)
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)).mdifferentiable
      (by simp) h)
  have h2 := mfderiv_comp
    (I := IH) (I' := IG)
    (I'' := 𝓘(ℝ, Subgroup.QuotientModelSpace IG
      ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG)))
    (x := h)
    ((Subgroup.contMDiff_quotientMk (I := IG)
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)).mdifferentiable
      (by simp) (ι h))
    (ι.contMDiff_toFun.mdifferentiable (by simp) h)
  have hmc := DFunLike.congr_fun
    (mfderiv_congr (I := IH)
      (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG)))
      (x := h) hcomp) v
  exact (DFunLike.congr_fun h1 v).symm.trans (hmc.trans (DFunLike.congr_fun h2 v))

private theorem coadjointOrbitMap_mfderiv_inj
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hν : ∀ y : GroupLieAlgebra IH H, νH y = νG (ι.groupLieAlgebraLieHom y))
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
    (h : H) :
    let _ := coadjointOrbitChartedSpace IH νH
    let _ := coadjointOrbitChartedSpace IG νG
    Function.Injective
      (mfderiv
        𝓘(ℝ, Subgroup.QuotientModelSpace IH
          ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
        (coadjointOrbitMap ι νG νH hstab) (QuotientGroup.mk h)) := by
  intro instCH instCG
  have _ := isManifold_coadjointOrbit IH νH
  have _ := isManifold_coadjointOrbit IG νG
  have hqH := Subgroup.isSubmersion_quotientMk (I := IH)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨v, rfl⟩ := hqH.surjective_mfderiv (by simp) h u
  have hv0 : mfderiv IG
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
      (QuotientGroup.mk :
        G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) (ι h)
      (mfderiv IH IG ι h v) = 0 :=
    (coadjointOrbitQuotient_mfderiv_comp ι νG νH (coadjointOrbitMap ι νG νH hstab)
      (coadjointOrbitMap_contMDiff ι νG νH hstab)
      (coadjointOrbitMap_comp_mk ι νG νH hstab) h v).symm.trans hu
  have hv_ker :
      mfderiv IH IG ι h v ∈
        LinearMap.ker (νG.leftInvariantKirillovForm.bilinFormAt (ι h)) := by
    rw [coadjointOrbit_ker_bilinFormAt_eq_ker_mfderiv νG (ι h)]
    exact hv0
  rw [νG.ker_bilinFormAt_leftInvariantKirillovForm, mem_mulInvariantDistribution_iff,
    mfderiv_inv_mul_comp_monoidHom] at hv_ker
  set ξH : GroupLieAlgebra IH H := mfderiv IH IH (h⁻¹ * ·) h v
  have hv_ker' : ι.groupLieAlgebraLieHom ξH ∈ lieAnnihilator ℝ (GroupLieAlgebra IG G) νG :=
    hv_ker
  have hv_mem : ξH ∈ lieAnnihilator ℝ (GroupLieAlgebra IH H) νH := by
    rw [mem_lieAnnihilator]
    ext w
    simp only [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero]
    rw [hν, LieHom.map_lie]
    rw [mem_lieAnnihilator] at hv_ker'
    have := LinearMap.congr_fun hv_ker' (ι.groupLieAlgebraLieHom w)
    simpa only [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero] using this
  have hv_q : v ∈ (mfderiv IH
      𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
      (QuotientGroup.mk :
        H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) h).ker := by
    rw [← coadjointOrbit_ker_bilinFormAt_eq_ker_mfderiv νH h,
      νH.ker_bilinFormAt_leftInvariantKirillovForm, mem_mulInvariantDistribution_iff]
    exact hv_mem
  exact hv_q

private theorem coadjointOrbitMap_mfderiv_surj
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
    (hcompl : ∀ ξ : GroupLieAlgebra IG G, ∃ (y : GroupLieAlgebra IH H) (s : GroupLieAlgebra IG G),
      s ∈ lieAnnihilator ℝ (GroupLieAlgebra IG G) νG ∧ ξ = ι.groupLieAlgebraLieHom y + s)
    (h : H) :
    let _ := coadjointOrbitChartedSpace IH νH
    let _ := coadjointOrbitChartedSpace IG νG
    Function.Surjective
      (mfderiv
        𝓘(ℝ, Subgroup.QuotientModelSpace IH
          ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
        (coadjointOrbitMap ι νG νH hstab) (QuotientGroup.mk h)) := by
  intro instCH instCG u
  have _ := isManifold_coadjointOrbit IH νH
  have _ := isManifold_coadjointOrbit IG νG
  have hqG := Subgroup.isSubmersion_quotientMk (I := IG)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
  obtain ⟨w, hw⟩ := hqG.surjective_mfderiv (by simp) (ι h) u
  set ξ : GroupLieAlgebra IG G := mfderiv IG IG ((ι h)⁻¹ * ·) (ι h) w
  obtain ⟨y, s, hs, hξ⟩ := hcompl ξ
  let v : TangentSpace IH h := mulInvariantVectorField y h
  refine ⟨mfderiv IH
    𝓘(ℝ, Subgroup.QuotientModelSpace IH
      ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
    (QuotientGroup.mk :
      H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) h v, ?_⟩
  have hw_eq : w = mfderiv IH IG ι h v + mulInvariantVectorField s (ι h) := by
    have hw' : w = mulInvariantVectorField ξ (ι h) :=
      (mulInvariantVectorField_mfderiv_inv_mul w).symm
    have hmul := mfderiv_monoidHom_mulInvariantVectorField' ι h y
    change w = mulInvariantVectorField ξ (ι h) at hw'
    rw [hw', hξ, GroupLieAlgebra.mulInvariantVectorField_apply, map_add]
    change (mfderiv IG IG (ι h * ·) 1) (ι.groupLieAlgebraLieHom y) +
        (mfderiv IG IG (ι h * ·) 1) s =
      mfderiv IH IG ι h (mulInvariantVectorField y h) + mulInvariantVectorField s (ι h)
    rw [← GroupLieAlgebra.mulInvariantVectorField_apply, hmul]
    rfl
  have hs_mem : mulInvariantVectorField s (ι h) ∈
      (mfderiv IG
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
        (QuotientGroup.mk :
          G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) (ι h)).ker := by
    rw [← coadjointOrbit_ker_bilinFormAt_eq_ker_mfderiv νG (ι h),
      νG.ker_bilinFormAt_leftInvariantKirillovForm]
    exact mulInvariantVectorField_mem_mulInvariantDistribution hs (ι h)
  have hs_ker : mfderiv IG
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
      (QuotientGroup.mk :
        G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) (ι h)
      (mulInvariantVectorField s (ι h)) = 0 :=
    hs_mem
  have hc := coadjointOrbitQuotient_mfderiv_comp ι νG νH (coadjointOrbitMap ι νG νH hstab)
    (coadjointOrbitMap_contMDiff ι νG νH hstab) (coadjointOrbitMap_comp_mk ι νG νH hstab) h v
  have hmk_w : mfderiv IG
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
      (QuotientGroup.mk :
        G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) (ι h) w =
      mfderiv IG
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
        (QuotientGroup.mk :
          G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) (ι h)
        (mfderiv IH IG ι h v) := by
    have h1 := congrArg
      (mfderiv IG
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
        (QuotientGroup.mk :
          G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) (ι h))
      hw_eq
    rw [map_add, hs_ker] at h1
    exact h1.trans (add_zero _)
  exact (hc.trans hmk_w.symm).trans hw

private theorem coadjointOrbitMap_isLocalDiffeomorph
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hν : ∀ y : GroupLieAlgebra IH H, νH y = νG (ι.groupLieAlgebraLieHom y))
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
    (hcompl : ∀ ξ : GroupLieAlgebra IG G, ∃ (y : GroupLieAlgebra IH H) (s : GroupLieAlgebra IG G),
      s ∈ lieAnnihilator ℝ (GroupLieAlgebra IG G) νG ∧ ξ = ι.groupLieAlgebraLieHom y + s) :
    let _ := coadjointOrbitChartedSpace IH νH
    let _ := coadjointOrbitChartedSpace IG νG
    IsLocalDiffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
      ∞ (coadjointOrbitMap ι νG νH hstab) := by
  intro instCH instCG
  have _ := isManifold_coadjointOrbit IH νH
  have _ := isManifold_coadjointOrbit IG νG
  refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq
    (coadjointOrbitMap_contMDiff ι νG νH hstab) (by simp) fun q ↦ ?_
  induction q using Quotient.ind with
  | _ h =>
    have hbij : Function.Bijective
        (mfderiv
          𝓘(ℝ, Subgroup.QuotientModelSpace IH
            ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
          𝓘(ℝ, Subgroup.QuotientModelSpace IG
            ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
          (coadjointOrbitMap ι νG νH hstab) (QuotientGroup.mk h)).toLinearMap :=
      ⟨coadjointOrbitMap_mfderiv_inj ι νG νH hν hstab h,
        coadjointOrbitMap_mfderiv_surj ι νG νH hstab hcompl h⟩
    have _ : FiniteDimensional ℝ (Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)) := inferInstance
    have _ : FiniteDimensional ℝ (Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG)) := inferInstance
    let e : TangentSpace
          𝓘(ℝ, Subgroup.QuotientModelSpace IH
            ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
          (QuotientGroup.mk h :
            H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) ≃L[ℝ]
        TangentSpace
          𝓘(ℝ, Subgroup.QuotientModelSpace IG
            ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
          (coadjointOrbitMap ι νG νH hstab (QuotientGroup.mk h)) :=
      (LinearEquiv.ofBijective
        (mfderiv
          𝓘(ℝ, Subgroup.QuotientModelSpace IH
            ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH))
          𝓘(ℝ, Subgroup.QuotientModelSpace IG
            ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))
          (coadjointOrbitMap ι νG νH hstab) (QuotientGroup.mk h)).toLinearMap
        hbij).toContinuousLinearEquiv
    exact ⟨e, ContinuousLinearMap.ext fun x ↦ rfl⟩

/-- **Section 2.3.1, Proposition 1 (`SympOfOrbs`)**: smooth diffeomorphism
`(H ⧸ H_{\nu_H}) \simeqₘ^\infty (G ⧸ G_{\nu_G})` between the coadjoint-orbit manifolds
sending `[h]` to `[ι h]`, constructed under `G = \iota(H) G_{\nu_G}` and
`\mathfrak{g} = d\iota_1(\mathfrak{h}) + \mathfrak{g}_{\nu_G}`. -/
noncomputable def coadjointOrbitEquiv
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hν : ∀ y : GroupLieAlgebra IH H, νH y = νG (ι.groupLieAlgebraLieHom y))
    (hfac : ∀ g : G, ∃ (h : H) (s : G),
      s ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ∧ g = ι h * s)
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
    (hcompl : ∀ ξ : GroupLieAlgebra IG G, ∃ (y : GroupLieAlgebra IH H) (s : GroupLieAlgebra IG G),
      s ∈ lieAnnihilator ℝ (GroupLieAlgebra IG G) νG ∧ ξ = ι.groupLieAlgebraLieHom y + s) :
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IH
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
    (H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) ≃ₘ^∞⟮
      𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)),
      𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG))⟯
      (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) :=
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IH
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
  have _ := Subgroup.isManifold_quotientOfIsClosed (I := IH)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
  have _ := Subgroup.isManifold_quotientOfIsClosed (I := IG)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
  (coadjointOrbitMap_isLocalDiffeomorph ι νG νH hν hstab hcompl).diffeomorphOfBijective
    (coadjointOrbitMap_bijective ι νG νH hfac hstab)

@[simp]
theorem coadjointOrbitEquiv_mk
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hν : ∀ y : GroupLieAlgebra IH H, νH y = νG (ι.groupLieAlgebraLieHom y))
    (hfac : ∀ g : G, ∃ (h : H) (s : G),
      s ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ∧ g = ι h * s)
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
    (hcompl : ∀ ξ : GroupLieAlgebra IG G, ∃ (y : GroupLieAlgebra IH H) (s : GroupLieAlgebra IG G),
      s ∈ lieAnnihilator ℝ (GroupLieAlgebra IG G) νG ∧ ξ = ι.groupLieAlgebraLieHom y + s)
    (h : H) :
    coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl (QuotientGroup.mk h) =
      QuotientGroup.mk (ι h) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IH
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
  exact congrFun
    (IsLocalDiffeomorph.coe_diffeomorphOfBijective
      (coadjointOrbitMap_isLocalDiffeomorph ι νG νH hν hstab hcompl)
      (coadjointOrbitMap_bijective ι νG νH hfac hstab))
    (QuotientGroup.mk h)

/-- **Section 2.3.1, Proposition 1 (`SympOfOrbs`)**: the smooth diffeomorphism
`coadjointOrbitEquiv : (H ⧸ H_{\nu_H}) \simeqₘ^\infty (G ⧸ G_{\nu_G})` pulls the KKS
symplectic form on `G ⧸ G_{\nu_G}` back to the KKS symplectic form on `H ⧸ H_{\nu_H}`. -/
theorem coadjointOrbitSymplectomorphism
    (ι : ContMDiffMonoidMorphism IH IG ∞ H G)
    (νG : Dual ℝ (GroupLieAlgebra IG G))
    (νH : Dual ℝ (GroupLieAlgebra IH H))
    (hν : ∀ y : GroupLieAlgebra IH H, νH y = νG (ι.groupLieAlgebraLieHom y))
    (hfac : ∀ g : G, ∃ (h : H) (s : G),
      s ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ∧ g = ι h * s)
    (hstab : ∀ h : H,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
    (hcompl : ∀ ξ : GroupLieAlgebra IG G, ∃ (y : GroupLieAlgebra IH H) (s : GroupLieAlgebra IG G),
      s ∈ lieAnnihilator ℝ (GroupLieAlgebra IG G) νG ∧ ξ = ι.groupLieAlgebraLieHom y + s) :
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IH
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)) ∞
        (H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IH)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG)) ∞
        (G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IG)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
    SmoothForm.mpullback
        (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl)
        (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl).contMDiff
        (coadjointOrbitSymplecticForm νG) =
      coadjointOrbitSymplecticForm νH := by
  intro instCH instCG instMH instMG
  have hpH := Subgroup.contMDiff_quotientMk (I := IH)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
  have hpG := Subgroup.contMDiff_quotientMk (I := IG)
    (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
  have hcomp :
      (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl) ∘
          (QuotientGroup.mk :
            H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH) =
        (QuotientGroup.mk :
          G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG) ∘ ι :=
    funext fun x ↦ coadjointOrbitEquiv_mk ι νG νH hν hfac hstab hcompl x
  have hpb :
      SmoothForm.mpullback
          (QuotientGroup.mk :
            H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
          hpH
          (SmoothForm.mpullback
            (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl)
            (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl).contMDiff
            (coadjointOrbitSymplecticForm νG)) =
        νH.leftInvariantKirillovForm := by
    calc
      SmoothForm.mpullback
          (QuotientGroup.mk :
            H → H ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH H).stabilizer νH)
          hpH
          (SmoothForm.mpullback
            (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl)
            (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl).contMDiff
            (coadjointOrbitSymplecticForm νG))
          = SmoothForm.mpullback ι ι.contMDiff_toFun
              (SmoothForm.mpullback
                (QuotientGroup.mk :
                  G → G ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG G).stabilizer νG)
                hpG (coadjointOrbitSymplecticForm νG)) :=
            SmoothForm.mpullback_mpullback_of_comp_eq hpH
              (coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl).contMDiff
              ι.contMDiff_toFun hpG hcomp (coadjointOrbitSymplecticForm νG)
      _ = SmoothForm.mpullback ι ι.contMDiff_toFun νG.leftInvariantKirillovForm := by
            rw [mpullback_quotientMk_coadjointOrbitSymplecticForm νG]
      _ = νH.leftInvariantKirillovForm := mpullback_leftInvariantKirillovForm_eq ι νG νH hν
  exact mpullback_injective_of_isSubmersion
    (Subgroup.isSubmersion_quotientMk (I := IH)
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH))
    QuotientGroup.mk_surjective
    (hpb.trans (mpullback_quotientMk_coadjointOrbitSymplecticForm νH).symm)

end OrbitSymplectomorphism

/-! ### Central-Extension Proposition 1 (`SympOfOrbs`) -/

section CentralExtensionSympOfOrbs

/-- **Section 2.3.1, Proposition 1 (`SympOfOrbs`, `2.3.1_Intmed_res.tex`, lines 41–86)** for
central-extension Lie groups `Ghat` and `Hhat`:
under `\mathfrak{g}_{(\eta, a)} \oplus \mathfrak{h} = \mathfrak{g}` and
`\gamma_{\mathfrak{g}}|_{\mathfrak{h} \times \mathfrak{h}} = \gamma_{\mathfrak{h}}`, the
coadjoint-orbit homogeneous spaces `Hhat ⧸ Hhat_{(η, a)}` and `Ghat ⧸ Ghat_{(η, a)}`,
equipped with their descended KKS symplectic `2`-forms, are smoothly symplectomorphic. -/
theorem sympOfOrbs_coadjointOrbitSymplectomorphism
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (𝔥 : LieIdeal ℝ 𝔤)
    (γg : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (γh : twoCocycle ℝ 𝔥 (TrivialLieModule ℝ 𝔥 ℝ))
    (η : Dual ℝ 𝔤) (a : ℝ)
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule)
    (_hres : CocycleRestrictsTo 𝔥 γg γh)
    {EG HG Ghat EH HH Hhat : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [CompleteSpace EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    [TopologicalSpace Ghat] [ChartedSpace HG Ghat] [Group Ghat] [LieGroup IG ∞ Ghat]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    [CompleteSpace EH] [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH} [IH.Boundaryless]
    [TopologicalSpace Hhat] [ChartedSpace HH Hhat] [Group Hhat] [LieGroup IH ∞ Hhat]
    (ι : ContMDiffMonoidMorphism IH IG ∞ Hhat Ghat)
    (eG : GroupLieAlgebra IG Ghat ≃ₗ⁅ℝ⁆ LieAlgebra.ofTwoCocycle γg)
    (eH : GroupLieAlgebra IH Hhat ≃ₗ⁅ℝ⁆ LieAlgebra.ofTwoCocycle γh)
    (hι : ∀ v : GroupLieAlgebra IH Hhat,
      eG (ι.groupLieAlgebraLieHom v) =
        LieAlgebra.ofProd γg
          ((((LieAlgebra.ofProd γh).symm (eH v)).1 : 𝔤),
            ((LieAlgebra.ofProd γh).symm (eH v)).2))
    (hfac : ∀ g : Ghat, ∃ (h : Hhat) (s : Ghat),
      s ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG Ghat).stabilizer
        ((extendedFunctional γg η a).comp eG.toLinearMap) ∧ g = ι h * s)
    (hstab : ∀ h : Hhat,
      ι h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG Ghat).stabilizer
          ((extendedFunctional γg η a).comp eG.toLinearMap) ↔
        h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH Hhat).stabilizer
          ((extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a).comp eH.toLinearMap)) :
    let νG : Dual ℝ (GroupLieAlgebra IG Ghat) := (extendedFunctional γg η a).comp eG.toLinearMap
    let νH : Dual ℝ (GroupLieAlgebra IH Hhat) :=
      (extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a).comp eH.toLinearMap
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IH
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH Hhat).stabilizer νH)) ∞
        (Hhat ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH Hhat).stabilizer νH) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IH)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG Ghat).stabilizer νG)) ∞
        (Ghat ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG Ghat).stabilizer νG) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IG)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
    ∃ φ : (Hhat ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH Hhat).stabilizer νH) ≃ₘ^∞⟮
        𝓘(ℝ, Subgroup.QuotientModelSpace IH
          ((TauCeti.Lie.coadjointRepresentation ℝ IH Hhat).stabilizer νH)),
        𝓘(ℝ, Subgroup.QuotientModelSpace IG
          ((TauCeti.Lie.coadjointRepresentation ℝ IG Ghat).stabilizer νG))⟯
        (Ghat ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IG Ghat).stabilizer νG),
      (∀ h : Hhat, φ (QuotientGroup.mk h) = QuotientGroup.mk (ι h)) ∧
      (coadjointOrbitSymplecticForm νG).IsSymplectic ∧
      (coadjointOrbitSymplecticForm νH).IsSymplectic ∧
      SmoothForm.mpullback φ φ.contMDiff (coadjointOrbitSymplecticForm νG) =
        coadjointOrbitSymplecticForm νH := by
  intro νG νH instCH instCG instMH instMG
  have hν : ∀ y : GroupLieAlgebra IH Hhat, νH y = νG (ι.groupLieAlgebraLieHom y) := by
    intro y
    change (extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a) (eH y) =
      (extendedFunctional γg η a) (eG (ι.groupLieAlgebraLieHom y))
    rcases hq : (LieAlgebra.ofProd γh).symm (eH y) with ⟨q1, q2⟩
    have hqy : eH y = LieAlgebra.ofProd γh (q1, q2) := by
      rw [← hq, (LieAlgebra.ofProd γh).apply_symm_apply]
    rw [hι, hq, hqy]
    let q2g : TrivialLieModule ℝ 𝔤 ℝ :=
      (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (TrivialLieModule.equiv ℝ ↥𝔥 ℝ q2)
    change (extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a)
        (LieAlgebra.ofProd γh (q1, q2)) =
      (extendedFunctional γg η a) (LieAlgebra.ofProd γg ((q1 : 𝔤), q2g))
    rw [extendedFunctional_ofProd, extendedFunctional_ofProd]
    rfl
  have hcompl_hat : ∀ ξ : GroupLieAlgebra IG Ghat,
      ∃ (y : GroupLieAlgebra IH Hhat) (s : GroupLieAlgebra IG Ghat),
        s ∈ lieAnnihilator ℝ (GroupLieAlgebra IG Ghat) νG ∧ ξ = ι.groupLieAlgebraLieHom y + s := by
    intro ξ
    set p := (LieAlgebra.ofProd γg).symm (eG ξ)
    have hp_top : p.1 ∈ (affineCoadjointStabilizer γg η a).toSubmodule ⊔ 𝔥.toSubmodule := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨s₀, hs₀, h₀, hh₀, hsum⟩ := Submodule.mem_sup.1 hp_top
    set p2h : TrivialLieModule ℝ ↥𝔥 ℝ :=
      (TrivialLieModule.equiv ℝ ↥𝔥 ℝ).symm (TrivialLieModule.equiv ℝ 𝔤 ℝ p.2)
    refine ⟨eH.symm (LieAlgebra.ofProd γh (⟨h₀, hh₀⟩, p2h)),
      eG.symm (LieAlgebra.ofProd γg (s₀, 0)), ?_, ?_⟩
    · rw [mem_lieAnnihilator]
      ext w
      simp only [νG, LinearMap.comp_apply, Module.Dual.lie_apply, LinearMap.zero_apply,
        neg_eq_zero]
      change (extendedFunctional γg η a)
          (eG ⁅eG.symm (LieAlgebra.ofProd γg (s₀, 0)), w⁆) = 0
      rw [LieEquiv.map_lie, eG.apply_symm_apply]
      have hmem : LieAlgebra.ofProd γg (s₀, (0 : TrivialLieModule ℝ 𝔤 ℝ)) ∈
          lieAnnihilator ℝ (LieAlgebra.ofTwoCocycle γg) (extendedFunctional γg η a) := by
        rw [mem_lieAnnihilator_extendedFunctional_iff]
        have hs₀' : s₀ ∈ affineCoadjointStabilizer γg η a := by
          rwa [← LieSubalgebra.mem_toSubmodule]
        simpa only [(LieAlgebra.ofProd γg).symm_apply_apply] using hs₀'
      rw [mem_lieAnnihilator] at hmem
      have := LinearMap.congr_fun hmem (eG w)
      simpa only [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero] using this
    · apply eG.injective
      change eG ξ = eG (ι.groupLieAlgebraLieHom (eH.symm (LieAlgebra.ofProd γh (⟨h₀, hh₀⟩, p2h))) +
          eG.symm (LieAlgebra.ofProd γg (s₀, 0)))
      rw [map_add, hι, eH.apply_symm_apply, eG.apply_symm_apply,
        (LieAlgebra.ofProd γh).symm_apply_apply]
      change eG ξ = cocycleProdLinearEquiv γg (h₀, p2h) + cocycleProdLinearEquiv γg (s₀, 0)
      have hp2 : (p2h : TrivialLieModule ℝ 𝔤 ℝ) = p.2 := rfl
      rw [hp2, ← map_add, Prod.mk_add_mk, add_zero, add_comm h₀ s₀, hsum]
      exact ((LieAlgebra.ofProd γg).apply_symm_apply (eG ξ)).symm
  refine ⟨coadjointOrbitEquiv ι νG νH hν hfac hstab hcompl_hat,
    fun h ↦ coadjointOrbitEquiv_mk ι νG νH hν hfac hstab hcompl_hat h,
    coadjointOrbitSymplecticForm_isSymplectic νG,
    coadjointOrbitSymplecticForm_isSymplectic νH,
    coadjointOrbitSymplectomorphism ι νG νH hν hfac hstab hcompl_hat⟩

end CentralExtensionSympOfOrbs

end Papers.arxiv_2509_16169
