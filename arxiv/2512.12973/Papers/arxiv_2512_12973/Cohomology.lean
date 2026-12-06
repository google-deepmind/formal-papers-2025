/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiang, "Deformations of crossed
   homomorphisms on Lie groups", arXiv:2512.12973, https://arxiv.org/abs/2512.12973, DOI:
   https://doi.org/10.4171/JNCG/695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.Cohomology.VanEstIso

/-!
# Cohomology of Crossed Homomorphisms and the Van Est Map on Lie Groups

This module formalizes Section 2 of Jun Jiang, *Deformations of crossed homomorphisms on Lie
groups* (`arXiv:2512.12973v1`), inside `namespace Papers.arxiv_2512_12973` on top of the canonical
shared carriers in `PaperLib.Geometry.Lie.Cohomology`:

- **Subsection 2.1**: crossed homomorphisms on Lie groups (`deficro`), the inversion example
  (`Ex1`), inversion of smooth relative Rota–Baxter operators (both in the smooth diffeomorphism
  setting and for arbitrary smooth bijections on equal-dimensional Lindelöf Lie groups, noted in
  `README.md#formalization-notes`), the induced representation
  $\Theta_D \colon G \to \mathrm{GL}(\mathfrak{h})$
  (`reptd`), the smooth cochain complex $(C^*(D), \mathrm{d}^D)$ and cohomology $\mathcal{H}^k(D)$,
  and Remark 2.6 identifying $\Theta_D$ for conjugation crossed homomorphisms $D \colon G \to G$.
- **Subsection 2.2**: crossed homomorphisms on Lie algebras, differentiation and integration of
  crossed homomorphisms on connected simply connected Lie groups, Chevalley–Eilenberg cohomology
  $\mathcal{H}^k(\mathfrak{d})$, the differential $d(\Theta_D)_{e_G} = \theta_{\mathfrak{d}}$
  (`thetadandT`), the Van Est cochain map $\mathsf{VE} \colon C^k(D) \to C^k(\mathfrak{d})$, and
  the Van Est isomorphism theorem $\mathcal{H}^k(D) \cong \mathcal{H}^k(\mathfrak{d})$ (`vanE`).

## Main declarations

- **Subsection 2.1**:
  `inv_isSmoothCrossedHom`, `crossedHom_of_relRotaBaxter_diffeomorph`,
  `crossedHom_of_bijective_relRotaBaxter`, `twistedRep_isRepresentation`,
  `crossedHomCohomology_coboundary_sq_eq_zero`, `twistedRep_conj_eq_ad_comp`.
- **Subsection 2.2 (The Van Est map)**:
  `lieCrossedHom_of_smoothCrossedHom`, `existsUnique_smoothCrossedHom_of_lieCrossedHom`,
  `twistedRep_tangent_eq_lieTwistedRep`, `vanEst_commutes_with_coboundary`,
  `vanEstCochainMap`, `vanEstCohomologyIso`.

## Source correspondence

- `deformation-crossed-morphism.tex` (Section 2):
  - Definition 2.1 (`\label{deficro}`, lines 413–423): `IsSmoothCrossedHom`, `SmoothCrossedHom`,
    `SmoothAutHom.conj`.
  - Example 2.2 (`\label{Ex1}`, lines 426–428): `inv_isSmoothCrossedHom`.
  - Example 2.3 (lines 430–435): `crossedHom_of_relRotaBaxter_diffeomorph`,
    `crossedHom_of_bijective_relRotaBaxter`.
  - Proposition 2.4 (`\label{reptd}`, lines 455–466): `twistedRep_isRepresentation`.
  - Definition 2.5 (lines 479–482): `crossedHomCohomology_coboundary_sq_eq_zero`,
    `SmoothCrossedHom.cochainComplex`, `SmoothCrossedHom.cohomology`.
  - Remark 2.6 (lines 483–485): `twistedRep_conj_eq_ad_comp`.
  - Definition 2.7 (lines 491–501): `IsLieCrossedHom`, `LieCrossedHom`.
  - Theorem 2.8 (lines 504–508): `lieCrossedHom_of_smoothCrossedHom`,
    `existsUnique_smoothCrossedHom_of_lieCrossedHom`.
  - Definition 2.9 (lines 516–518): `LieCrossedHom.TwistedModule`,
    `TauCeti.LieModule.Cohomology.cohomology`.
  - Proposition 2.10 (`\label{thetadandT}`, lines 525–536): `twistedRep_tangent_eq_lieTwistedRep`.
  - Proposition 2.11 (lines 543–560): `vanEst_commutes_with_coboundary`, `vanEstCochainMap`.
  - Theorem 2.12 (`\label{vanE}`, lines 564–572): `vanEstCohomologyIso`.
-/

public section

noncomputable section

open CategoryTheory Function Manifold TauCeti TauCeti.Lie LieCohomology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2512_12973

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Subsection 2.1: Crossed homomorphisms, examples, and smooth cohomology -/

section Subsection21

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- On any smooth Lie group `G`, the group inversion map `a ↦ a⁻¹` is a smooth crossed homomorphism
with respect to the conjugation action `SmoothAutHom.conj`. -/
theorem inv_isSmoothCrossedHom [LieGroup I ∞ G] :
    IsSmoothCrossedHom (SmoothAutHom.conj (I := I) (G := G)) (fun a : G ↦ a⁻¹) :=
  isSmoothCrossedHom_toFun (SmoothCrossedHom.inv (I := I) (G := G))

/-- If `B : H ≃ₘ^∞⟮J, I⟯ G` is an invertible smooth relative Rota–Baxter operator with respect to
`Θ`, then its inverse diffeomorphism `B.symm : G → H` is a smooth crossed homomorphism with respect
to `Θ`. -/
theorem crossedHom_of_relRotaBaxter_diffeomorph (Θ : SmoothAutHom I G J H) (B : H ≃ₘ^∞⟮J, I⟯ G)
    (hB : IsRelRotaBaxter Θ B) :
    IsSmoothCrossedHom Θ B.symm :=
  isSmoothCrossedHom_toFun (SmoothCrossedHom.ofRelRotaBaxterDiffeomorph Θ B hB.2)

/-- If `G` and `H` are finite-dimensional smooth real Lie groups of equal dimension with `H`
Lindelöf, and `B : H → G` is a set-theoretically bijective smooth relative Rota–Baxter operator
with respect to `Θ`, then there exists a smooth crossed homomorphism `D : SmoothCrossedHom Θ` which
is the two-sided inverse of `B`. -/
theorem crossedHom_of_bijective_relRotaBaxter [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [LindelofSpace H]
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E)
    (Θ : SmoothAutHom I G J H) {B : H → G} (hB : IsRelRotaBaxter Θ B)
    (hbij : Function.Bijective B) :
    ∃ D : SmoothCrossedHom Θ, (∀ a : G, B (D a) = a) ∧ (∀ h : H, D (B h) = h) :=
  SmoothCrossedHom.ofBijectiveRelRotaBaxter hdim Θ B hB hbij

/-- For a smooth crossed homomorphism `D : SmoothCrossedHom Θ`, the operator-valued map
`Θ_D(a)(u) = Ad_{D(a)}(Θ̃(a)(u))` defines a smooth linear representation of `G` on the Lie algebra
`𝔥 = LeftInvariantDerivation J H`: it preserves the identity and group multiplication and is
smooth. -/
theorem twistedRep_isRepresentation [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] {Θ : SmoothAutHom I G J H} (D : SmoothCrossedHom Θ) :
    D.twistedSmoothRep (1 : G) = 1 ∧
      (∀ a b : G, D.twistedSmoothRep (a * b) = D.twistedSmoothRep a * D.twistedSmoothRep b) ∧
      ContMDiff I 𝓘(ℝ, LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H) ∞
        D.twistedSmoothRep :=
  ⟨map_one D.twistedSmoothRep, map_mul D.twistedSmoothRep, D.twistedSmoothRep.contMDiff⟩

/-- In the smooth cochain complex of a crossed homomorphism `D : SmoothCrossedHom Θ`, the
simplicial coboundary operators satisfy `d^D ∘ d^D = 0` in every degree `k : ℕ`. -/
theorem crossedHomCohomology_coboundary_sq_eq_zero [FiniteDimensional ℝ E'] [ContMDiffMul I ∞ G]
    [LieGroup J ∞ H] [T2Space H] {Θ : SmoothAutHom I G J H} (D : SmoothCrossedHom Θ) (k : ℕ) :
    (D.twistedSmoothRep.coboundary (k + 1)).comp (D.twistedSmoothRep.coboundary k) = 0 :=
  D.twistedSmoothRep.coboundary_comp_coboundary k

/-- For a smooth crossed homomorphism `D` on `G` with respect to the conjugation action
`SmoothAutHom.conj`, the induced representation satisfies `Θ_D(a) = Ad_{D(a) * a}`. -/
theorem twistedRep_conj_eq_ad_comp [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
    (D : SmoothCrossedHom (SmoothAutHom.conj (I := I) (G := G))) (a : G)
    (u : LeftInvariantDerivation I G) :
    D.twistedSmoothRep a u = Ad (I := I) (D a * a) u := by
  rw [SmoothCrossedHom.twistedSmoothRep_apply,
    ← SmoothAutHom.toContRepresentation_apply, SmoothAutHom.toContRepresentation_conj_apply,
    Ad_mul, LieEquiv.trans_apply]

end Subsection21

/-! ### 2. Subsection 2.2: Differentiation, integration, and the Van Est isomorphism -/

section Subsection22

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H] [LieGroup J ∞ H]

/-- For any smooth crossed homomorphism `D : SmoothCrossedHom Θ` between finite-dimensional real
Lie groups, its tangent map at the identity defines a Lie algebra crossed homomorphism `𝔡 : 𝔤 → 𝔥`
with respect to the infinitesimal derivation action `θ = Θ.toLieDerivationHom`. -/
theorem lieCrossedHom_of_smoothCrossedHom {Θ : SmoothAutHom I G J H} (D : SmoothCrossedHom Θ)
    (X Y : LeftInvariantDerivation I G) :
    D.lieCrossedHom ⁅X, Y⁆ =
      Θ.toLieDerivationHom X (D.lieCrossedHom Y) -
        Θ.toLieDerivationHom Y (D.lieCrossedHom X) +
        ⁅D.lieCrossedHom X, D.lieCrossedHom Y⁆ :=
  D.lieCrossedHom.map_lie X Y

/-- If `G` is connected and simply connected, then every Lie algebra crossed homomorphism
`d : LieCrossedHom Θ.toLieDerivationHom` integrates to a unique smooth Lie group crossed
homomorphism `D : SmoothCrossedHom Θ` satisfying `D.lieCrossedHom = d`. -/
theorem existsUnique_smoothCrossedHom_of_lieCrossedHom [ConnectedSpace G] [SimplyConnectedSpace G]
    {Θ : SmoothAutHom I G J H} (d : LieCrossedHom Θ.toLieDerivationHom) :
    ∃! D : SmoothCrossedHom Θ, D.lieCrossedHom = d :=
  SmoothCrossedHom.existsUnique_of_lieCrossedHom Θ d

/-- The tangent map at `1_G` of the induced representation `Θ_D : G → GL(𝔥)` is the twisted Lie
algebra representation `θ_𝔡(X)(u) = θ(X)(u) + [𝔡(X), u]`: differentiating
`s ↦ Θ_D(exp_G(s X))(u)` at `s = 0` yields `θ_𝔡(X)(u)`. -/
theorem twistedRep_tangent_eq_lieTwistedRep [T2Space H] {Θ : SmoothAutHom I G J H}
    (D : SmoothCrossedHom Θ) (X : LeftInvariantDerivation I G) (u : LeftInvariantDerivation J H) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun s : ℝ ↦ D.twistedSmoothRep (lieExp (I := I) (s • X)) u)
      (Θ.toLieDerivationHom X u + ⁅D.lieCrossedHom X, u⁆) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞; dsimp only
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hd : HasDerivAt (fun s : ℝ ↦ D.twistedSmoothRep (lieExp (I := I) (s • X)) u)
      (D.twistedSmoothRep.lieRep X u) 0 := D.twistedSmoothRep.hasDerivAt_comp_lieExp X u
  have hlr := D.lieRep_twistedSmoothRep; dsimp only at hlr
  rwa [hlr, LieCrossedHom.ad_apply] at hd

private lemma compAlternatingMap_ce_d {L M₁ M₂ : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup M₁] [Module ℝ M₁] [LieRingModule L M₁] [LieModule ℝ L M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [LieRingModule L M₂] [LieModule ℝ L M₂]
    (e : M₁ ≃ₗ⁅ℝ,L⁆ M₂) :
    ∀ (k : ℕ) (η : L [⋀^Fin k]→ₗ[ℝ] M₁),
      e.toLinearEquiv.toLinearMap.compAlternatingMap
          (TauCeti.LieModule.Cohomology.d ℝ L M₁ k η) =
        TauCeti.LieModule.Cohomology.d ℝ L M₂ k
          (e.toLinearEquiv.toLinearMap.compAlternatingMap η)
  | 0, η => by
    ext v
    simp only [LinearMap.compAlternatingMap_apply, TauCeti.LieModule.Cohomology.d_zero_apply,
      LinearEquiv.coe_coe, LieModuleEquiv.coe_toLinearEquiv]
    exact e.toLieModuleHom.map_lie (v 0) (η ![])
  | k + 1, η => by
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    ext w
    have hlie : e.toLinearEquiv.toLinearMap.compAlternatingMap ⁅x, η⁆ =
        ⁅x, e.toLinearEquiv.toLinearMap.compAlternatingMap η⁆ := by
      ext u
      simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.lie_apply,
        LinearEquiv.coe_coe, LieModuleEquiv.coe_toLinearEquiv, map_sub, map_sum]
      congr 1
      exact e.toLieModuleHom.map_lie x (η u)
    rw [AlternatingMap.curryLeft_compAlternatingMap,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ,
      LinearMap.compAlternatingMap_apply, sub_apply, map_sub,
      ← LinearMap.compAlternatingMap_apply, ← LinearMap.compAlternatingMap_apply,
      hlie, compAlternatingMap_ce_d e k (η.curryLeft x),
      AlternatingMap.curryLeft_compAlternatingMap, sub_apply]

/-- For any smooth crossed homomorphism `D : SmoothCrossedHom Θ`, the Van Est map intertwines the
smooth coboundary `d^D` and the Chevalley–Eilenberg coboundary on `D.lieCrossedHom.TwistedModule`
in every degree `k : ℕ`. -/
theorem vanEst_commutes_with_coboundary [T2Space H] {Θ : SmoothAutHom I G J H}
    (D : SmoothCrossedHom Θ) (k : ℕ)
    (F : SmoothCochain I G (LeftInvariantDerivation J H) k) :
    D.vanEstMap (k + 1) (D.twistedSmoothRep.coboundary k F) =
      TauCeti.LieModule.Cohomology.d ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule k (D.vanEstMap k F) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hη : D.vanEstMap k F =
      D.twistedLieModuleEquiv.toLinearEquiv.toLinearMap.compAlternatingMap
        (D.twistedSmoothRep.vanEstMap k F) := by
    ext u
    apply D.lieCrossedHom.twistedModuleEquiv.injective
    rw [D.vanEstMap_apply, LinearMap.compAlternatingMap_apply]
    exact (D.twistedLieModuleEquiv_apply _).symm
  have hη1 : D.vanEstMap (k + 1) (D.twistedSmoothRep.coboundary k F) =
      D.twistedLieModuleEquiv.toLinearEquiv.toLinearMap.compAlternatingMap
        (D.twistedSmoothRep.vanEstMap (k + 1) (D.twistedSmoothRep.coboundary k F)) := by
    ext u
    apply D.lieCrossedHom.twistedModuleEquiv.injective
    rw [D.vanEstMap_apply, LinearMap.compAlternatingMap_apply]
    exact (D.twistedLieModuleEquiv_apply _).symm
  rw [hη1, D.twistedSmoothRep.vanEstMap_coboundary, hη,
    compAlternatingMap_ce_d D.twistedLieModuleEquiv k]

/-- The Van Est cochain map of a smooth crossed homomorphism `D` as a morphism of cochain
complexes `C^*(D) ⟶ C^*_{\mathrm{CE}}(𝔤; (𝔥, θ_𝔡))`, inducing `ℝ`-linear maps on cohomology in
every degree `k : ℕ`. -/
def vanEstCochainMap [T2Space H] {Θ : SmoothAutHom I G J H} (D : SmoothCrossedHom Θ) :
    D.cochainComplex ⟶
      TauCeti.LieModule.Cohomology.cochainComplex ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule :=
  D.vanEstCochainMap

/-- If `G` is connected and its homotopy groups `π_m(G, 1_G)` are trivial for `1 ≤ m ≤ n`, then for
every `0 ≤ k ≤ n` the cohomology group `H^k(D)` of the smooth crossed homomorphism `D` is
isomorphic in `ModuleCat ℝ` to the Chevalley–Eilenberg cohomology group `H^k(𝔤; (𝔥, θ_𝔡))` of its
Lie algebra crossed homomorphism `𝔡`. -/
def vanEstCohomologyIso [ConnectedSpace G] [T2Space H] {Θ : SmoothAutHom I G J H}
    (D : SmoothCrossedHom Θ) {n : ℕ}
    (hπ : ∀ m : ℕ, 1 ≤ m → m ≤ n → Subsingleton (HomotopyGroup.Pi m G (1 : G)))
    {k : ℕ} (hk : k ≤ n) :
    D.cohomology k ≅
      TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule k :=
  PaperLib.LieCohomology.SmoothCrossedHom.vanEstCohomologyIso D hπ hk

end Subsection22

end Papers.arxiv_2512_12973
