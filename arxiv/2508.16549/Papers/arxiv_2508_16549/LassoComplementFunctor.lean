module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjeza Krakulli, Elton Pasku, "A groupoid
   approach to the study of fuzzy topological spaces", arXiv:2508.16549,
   https://arxiv.org/abs/2508.16549v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.AlgebraicTopology.FundamentalGroup.FundamentalGroupoid.LassoTopology
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Papers.arxiv_2508_16549.ProductPathHomotopy

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Module.LocallyContractible

/-!
# Lasso Deformation Retraction and Fuzzy Complement Functors

This module formalizes the topological-groupoid consequences on $\pi^l(X \times [0, 1))$, the
strong deformation retraction of $\pi^l(X \times [0, 1))$ onto $\pi^l(X \times \{0\})$, the
continuous retraction $\pi^l \sigma$, and the groupoid-functorial interpretation of Zadeh fuzzy
complements $1 - F$ via the path-inversion functor $\pi(\boldsymbol{\iota})$ on
$\pi(\pi^l(X \times [0, 1)))$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16549.isTopologicalGroupoid_lasso_prodSpace`,
  `Papers.arxiv_2508_16549.isTopologicalGroupoid_lasso_zeroSlice`,
  `Papers.arxiv_2508_16549.nonempty_hom_lasso_prodSpace`:
  topological groupoid instances and hom-set nonemptiness transferred from
  $(X, \iota_X(\mathcal{T}))$ to $\pi^l(X \times [0, 1))$ and $\pi^l(X \times \{0\})$.
* `Papers.arxiv_2508_16549.lassoZeroSliceInclusion`,
  `Papers.arxiv_2508_16549.LassoZeroSliceRange`,
  `Papers.arxiv_2508_16549.isEmbedding_lassoZeroSliceInclusion`,
  `Papers.arxiv_2508_16549.lassoZeroSliceHomeomorphRange`,
  `Papers.arxiv_2508_16549.lassoRetractHomotopy`,
  `Papers.arxiv_2508_16549.exists_strong_deformation_retraction_lassoZeroSlice`,
  `Papers.arxiv_2508_16549.lassoSigmaMap`,
  `Papers.arxiv_2508_16549.lassoZeroSliceHomotopyEquiv`:
  the topological embedding $\pi^l(X \times \{0\}) \hookrightarrow \pi^l(X \times [0, 1))$, the
  homotopy $H^l(t, [\gamma]) = [H \circ \gamma_t]$, the strong deformation retraction of
  $\pi^l(X \times [0, 1))$ onto $\pi^l(X \times \{0\})$, the continuous retraction $\pi^l \sigma$,
  and the induced homotopy equivalence.
* `Papers.arxiv_2508_16549.ellRay`, `Papers.arxiv_2508_16549.affineSubpath`,
  `Papers.arxiv_2508_16549.affineSquareMap`, `Papers.arxiv_2508_16549.pointScalePath`,
  `Papers.arxiv_2508_16549.tildeChiMap`, `Papers.arxiv_2508_16549.tildeChi`:
  vertical evaluation rays $\ell_\eta$, affine subpaths $\gamma'(\eta) = \gamma(a + \eta(b - a))$,
  affine restriction compatibility of $\chi_{\gamma, \kappa(s, t)}$, and continuity of the Lasso
  path $\tilde{\chi}_{\gamma, \kappa(s, t)} : I \to \pi^l(X \times [0, 1))$.
* `Papers.arxiv_2508_16549.piLassoInvFunctor`, `Papers.arxiv_2508_16549.fuzzyObjPath`,
  `Papers.arxiv_2508_16549.fuzzySubsetFunctor`:
  the fundamental-groupoid inversion functor $\pi(\boldsymbol{\iota})$ and the covariant groupoid
  functor $[F] : X \times \pi^l(X \times [0, 1)) \to \pi(\pi^l(X \times [0, 1)))$ associated to a
  fuzzy subset $F \in [0, 1]^X$.
* `Papers.arxiv_2508_16549.fuzzySubsetFunctor_comp_piLassoInvFunctor_eq_iff`,
  `Papers.arxiv_2508_16549.fuzzySubsetFunctor_compl_obj_eq`,
  `Papers.arxiv_2508_16549.fuzzySubsetFunctor_compl_id_mapTotal_eq`,
  `Papers.arxiv_2508_16549.fuzzySubsetFunctor_compl_id_total_eq_inv_iff`,
  `Papers.arxiv_2508_16549.baseSpaceLowenOmegaHomeomorph`,
  `Papers.arxiv_2508_16549.lowenOmega_real_benchmark_and_compl_id_counterexample`:
  characterization $\pi(\boldsymbol{\iota}) \circ [F] = [G] \iff G = 1 - F$, repaired identity-arrow
  relations for $[1 - F]$, exact characterization of when literal equality with the groupoid inverse
  $([F](y, [c_{(z, \beta)}]))^{-1}$ holds in total arrows, the homeomorphism
  $(X, \iota_X(\omega(\tau))) \simeq (X, \tau)$, and the intended-domain Lowen benchmark and
  counterexample on $(\mathbb{R}, \omega(\tau_{\mathbb{R}}))$.

## Source correspondence

* Section 3, standing consequences (line 503): `isTopologicalGroupoid_lasso_prodSpace`,
  `isTopologicalGroupoid_lasso_zeroSlice`, `nonempty_hom_lasso_prodSpace`.
* Section 3, Theorem 3.1: `lassoZeroSliceInclusion`, `LassoZeroSliceRange`,
  `isEmbedding_lassoZeroSliceInclusion`, `lassoZeroSliceHomeomorphRange`, `lassoRetractHomotopy`,
  `lassoRetractHomotopy_mkTotal`, `lassoRetractHomotopy_zero`,
  `lassoRetractHomotopy_one_mem_range`, `lassoRetractHomotopy_of_mem_range`,
  `exists_strong_deformation_retraction_lassoZeroSlice`.
* Section 3, Corollary 3.1: `lassoSigmaMap`, `lassoSigmaMap_comp_inclusion`,
  `inclusion_comp_lassoSigmaMap_eq_retract_one`, `lassoZeroSliceHomotopyEquiv`.
* Section 4, Lemma 4.1: `ellRay`, `affineSubpath`,
  `affineSquareMap`, `affineSubpath_retractSlicePath`, `chiMap_comp_affineSquareMap`,
  `retractSliceHomotopy_affineSubpath_apply`, `chiLeftTrace_affineSubpath`,
  `coe_chiLeftTrace_affineSubpath`, `chiRightTrace_affineSubpath`,
  `coe_chiRightTrace_affineSubpath`.
* Section 4, Lemma 4.2: `pointScalePath`, `tildeChiMap`, `tildeChi`.
* Section 4, Lemma 4.3: `chiParamTrace_symm`, `pointScalePath_symm`,
  `lassoInvMap_tildeChi_apply`.
* Section 4, Lemma 4.4: `continuous_lassoInvMap`.
* Section 4, Lemma 4.5: `piLassoInvFunctor`.
* Section 4, Definition 4.1, Lemma 4.6, Proposition 4.1: `fuzzyObjPath`,
  `tildeChi_refl`, `tildeChi_fuzzyObjPath_refl`, `tildeChi_homotopic`, `tildeChi_trans`,
  `fuzzySubsetFunctor`.
* Section 4, Theorem 4.1: `fuzzySubsetFunctor_comp_piLassoInvFunctor_eq_iff`,
  `fuzzySubsetFunctor_compl_obj_eq`, `fuzzySubsetFunctor_compl_id_mapTotal_eq`,
  `fuzzySubsetFunctor_compl_id_total_eq_inv_iff`, `baseSpaceLowenOmegaHomeomorph`,
  `lowenOmega_real_benchmark_and_compl_id_counterexample`.

## Formalization Notes

In `arXiv:2508.16549v1`, Section 4, Theorem 4.1(ii) (`FT.tex`, lines 831 and 858–865),
the statement writes $[1 - F](x, [c_{(z, \beta)}]) = ([F](x, [c_{(z, \beta)}]))^{-1}$ (with $y$ in
place of $x$ in the proof). In the final step of the proof (lines 862–863),
$\pi(\boldsymbol{\iota})([c_{[p_{F, (y, (z, \beta))}]}])$ is rewritten as
$[c_{[p_{F, (y, (z, \beta))}]}]^{-1}$. Because $\pi(\boldsymbol{\iota})$ inverts the underlying
object $[p_0] \mapsto [p_0^{-1}]$ in $\pi^l(X \times [0, 1))$, the left-hand side is the identity
morphism at $[p_0^{-1}]$, whereas the groupoid inverse $([c_{[p_0]}])^{-1}$ in
$\pi(\pi^l(X \times [0, 1)))$ is the identity morphism $[c_{[p_0]}]$ at $[p_0]$ itself. Viewed in
the total arrow space of $\pi(\pi^l(X \times [0, 1)))$, the two arrows coincide if and only if
$\beta = 0$ or $F(y) = 1/2$ (`fuzzySubsetFunctor_compl_id_total_eq_inv_iff`), which fails for
$F \equiv 1/3$ at $\beta = 1/2$ on $(\mathbb{R}, \omega(\tau_{\mathbb{R}}))$
(`lowenOmega_real_benchmark_and_compl_id_counterexample`). The intended functorial relation
$[1 - F](y, [c_{(z, \beta)}]) = \pi(\boldsymbol{\iota})([F](y, [c_{(z, \beta)}]))$ holds
unconditionally (`fuzzySubsetFunctor_compl_obj_eq`, `fuzzySubsetFunctor_compl_id_mapTotal_eq`).
-/

public section

namespace Papers.arxiv_2508_16549

open CategoryTheory Function PaperLib Set Topology
open scoped ContinuousMap

/-! ### Standing topological-groupoid consequences, Lasso deformation retraction, and `π^l σ` -/

section LassoDeformationRetraction

variable {X : Type*} (𝒯 : Set (FuzzySubset X))

/-- When `(X, ι_X(𝒯))` is locally path-connected, the Lasso fundamental groupoid
`π^l(X × [0, 1))` is a topological groupoid. -/
theorem isTopologicalGroupoid_lasso_prodSpace [LocallyPathConnectedSpace (BaseSpace 𝒯)] :
    TauCeti.IsTopologicalGroupoid (FundamentalGroupoid.Lasso (ProdSpace 𝒯)) := by
  have hP : LocallyPathConnectedSpace (ProdSpace 𝒯) :=
    (locallyPathConnectedSpace_baseSpace_iff 𝒯).mp inferInstance
  exact FundamentalGroupoid.Lasso.instIsTopologicalGroupoid

/-- When `(X, ι_X(𝒯))` is locally path-connected, the Lasso fundamental groupoid
`π^l(X × {0})` is a topological groupoid. -/
theorem isTopologicalGroupoid_lasso_zeroSlice [LocallyPathConnectedSpace (BaseSpace 𝒯)] :
    TauCeti.IsTopologicalGroupoid (FundamentalGroupoid.Lasso (ZeroSlice 𝒯)) := by
  have hP : LocallyPathConnectedSpace (ProdSpace 𝒯) :=
    (locallyPathConnectedSpace_baseSpace_iff 𝒯).mp inferInstance
  have hZ : LocallyPathConnectedSpace (ZeroSlice 𝒯) :=
    (locallyPathConnectedSpace_zeroSlice_iff 𝒯).mpr hP
  exact FundamentalGroupoid.Lasso.instIsTopologicalGroupoid

/-- When `(X, ι_X(𝒯))` is path-connected, any two objects of `π^l(X × [0, 1))` are connected by a
morphism. -/
theorem nonempty_hom_lasso_prodSpace [PathConnectedSpace (BaseSpace 𝒯)]
    (a b : FundamentalGroupoid.Lasso (ProdSpace 𝒯)) : Nonempty (a ⟶ b) := by
  have hP : PathConnectedSpace (ProdSpace 𝒯) :=
    (pathConnectedSpace_baseSpace_iff 𝒯).mp inferInstance
  exact ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.as b.as)⟩

/-- Continuous map `π^l(X × {0}) → π^l(X × [0, 1))` on Lasso total-arrow spaces induced by the
subspace inclusion `X × {0} ↪ X × [0, 1)`. -/
@[expose] noncomputable def lassoZeroSliceInclusion :
    C(Quiver.Total (FundamentalGroupoid.Lasso (ZeroSlice 𝒯)),
      Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :=
  FundamentalGroupoid.Lasso.mapTotal (ContinuousMap.subtypeVal (ZeroSlice 𝒯))

/-- Image of `π^l(X × {0})` inside `π^l(X × [0, 1))` under `lassoZeroSliceInclusion 𝒯`. -/
@[expose] noncomputable def LassoZeroSliceRange :
    Set (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :=
  Set.range (lassoZeroSliceInclusion 𝒯)

/-- Continuous retraction `π^l σ : π^l(X × [0, 1)) → π^l(X × {0})` induced by `σ : X × J → X × {0}`
on Lasso total-arrow spaces. -/
@[expose] noncomputable def lassoSigmaMap :
    C(Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)),
      Quiver.Total (FundamentalGroupoid.Lasso (ZeroSlice 𝒯))) :=
  FundamentalGroupoid.Lasso.mapTotal (sigmaRetract 𝒯)

@[simp, grind =]
lemma lassoZeroSliceInclusion_mkTotal {a b : ZeroSlice 𝒯} (γ : Path a b) :
    lassoZeroSliceInclusion 𝒯 (FundamentalGroupoid.Lasso.mkTotal γ) =
      FundamentalGroupoid.Lasso.mkTotal (γ.map continuous_subtype_val) :=
  FundamentalGroupoid.Lasso.mapTotal_mkTotal _ γ

@[simp, grind =]
lemma lassoSigmaMap_mkTotal {p q : ProdSpace 𝒯} (γ : Path p q) :
    lassoSigmaMap 𝒯 (FundamentalGroupoid.Lasso.mkTotal γ) =
      FundamentalGroupoid.Lasso.mkTotal (γ.map (sigmaRetract 𝒯).continuous) :=
  FundamentalGroupoid.Lasso.mapTotal_mkTotal _ γ

/-- `π^l σ` is a left inverse to `lassoZeroSliceInclusion 𝒯`. -/
@[simp]
theorem lassoSigmaMap_comp_inclusion :
    (lassoSigmaMap 𝒯).comp (lassoZeroSliceInclusion 𝒯) = ContinuousMap.id _ := by
  rw [lassoSigmaMap, lassoZeroSliceInclusion, ← FundamentalGroupoid.Lasso.mapTotal_comp]
  have hleft : (sigmaRetract 𝒯).comp (ContinuousMap.subtypeVal (ZeroSlice 𝒯)) =
      ContinuousMap.id (ZeroSlice 𝒯) := ContinuousMap.ext (sigmaRetract_inclusion 𝒯)
  rw [hleft, FundamentalGroupoid.Lasso.mapTotal_id]

/-- The map `π^l(X × {0}) → π^l(X × [0, 1))` is a topological embedding. -/
theorem isEmbedding_lassoZeroSliceInclusion :
    Topology.IsEmbedding (lassoZeroSliceInclusion 𝒯) :=
  FundamentalGroupoid.Lasso.isEmbedding_mapTotal_of_leftInverse
    (g := sigmaRetract 𝒯) (ContinuousMap.ext (sigmaRetract_inclusion 𝒯))

/-- Homeomorphism between `π^l(X × {0})` and its embedded subspace `LassoZeroSliceRange 𝒯` inside
`π^l(X × [0, 1))`. -/
@[expose] noncomputable def lassoZeroSliceHomeomorphRange :
    Quiver.Total (FundamentalGroupoid.Lasso (ZeroSlice 𝒯)) ≃ₜ LassoZeroSliceRange 𝒯 where
  toFun a := ⟨lassoZeroSliceInclusion 𝒯 a, ⟨a, rfl⟩⟩
  invFun b := lassoSigmaMap 𝒯 b.1
  left_inv a := DFunLike.congr_fun (lassoSigmaMap_comp_inclusion 𝒯) a
  right_inv := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    apply Subtype.ext
    exact congrArg (lassoZeroSliceInclusion 𝒯)
      (DFunLike.congr_fun (lassoSigmaMap_comp_inclusion 𝒯) a)
  continuous_toFun := by
    exact (lassoZeroSliceInclusion 𝒯).continuous.subtype_mk fun a ↦ ⟨a, rfl⟩
  continuous_invFun := by
    exact (lassoSigmaMap 𝒯).continuous.comp continuous_subtype_val

@[simp, grind =]
lemma coe_lassoZeroSliceHomeomorphRange_apply
    (a : Quiver.Total (FundamentalGroupoid.Lasso (ZeroSlice 𝒯))) :
    (lassoZeroSliceHomeomorphRange 𝒯 a :
      Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) =
      lassoZeroSliceInclusion 𝒯 a := rfl

@[simp, grind =]
lemma lassoZeroSliceHomeomorphRange_symm_apply (b : LassoZeroSliceRange 𝒯) :
    (lassoZeroSliceHomeomorphRange 𝒯).symm b = lassoSigmaMap 𝒯 b.1 := rfl

/-- Continuous deformation homotopy `H^l : I × π^l(X × [0, 1)) → π^l(X × [0, 1))` sending
`(t, [γ]) ↦ [H ∘ γ_t]`. -/
@[expose] noncomputable def lassoRetractHomotopy :
    C(unitInterval × Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)),
      Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :=
  FundamentalGroupoid.Lasso.homotopyMap (retractHomotopy 𝒯)

/-- On any path class `mkTotal γ`, `H^l(t, [γ]) = [H ∘ γ_t]`. -/
@[simp, grind =]
theorem lassoRetractHomotopy_mkTotal (t : unitInterval) {p q : ProdSpace 𝒯} (γ : Path p q) :
    lassoRetractHomotopy 𝒯 (t, FundamentalGroupoid.Lasso.mkTotal γ) =
      FundamentalGroupoid.Lasso.mkTotal (retractSlicePath 𝒯 γ t) := by
  rw [lassoRetractHomotopy, FundamentalGroupoid.Lasso.homotopyMap_mkTotal]; rfl

/-- At `t = 0`, `H^l(0, a) = a` for every `a ∈ π^l(X × [0, 1))`. -/
@[simp]
theorem lassoRetractHomotopy_zero
    (a : Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :
    lassoRetractHomotopy 𝒯 (0, a) = a :=
  FundamentalGroupoid.Lasso.homotopyMap_zero (retractHomotopy 𝒯) (retractHomotopy_zero 𝒯) a

/-- Realization of `π^l σ` composed with the subspace inclusion as the `t = 1` slice of `H^l`. -/
theorem inclusion_comp_lassoSigmaMap_eq_retract_one :
    (lassoZeroSliceInclusion 𝒯).comp (lassoSigmaMap 𝒯) =
      (lassoRetractHomotopy 𝒯).comp (ContinuousMap.Prod.mk 1) := by
  rw [lassoZeroSliceInclusion, lassoSigmaMap, ← FundamentalGroupoid.Lasso.mapTotal_comp]
  have h1 : (ContinuousMap.subtypeVal (ZeroSlice 𝒯)).comp (sigmaRetract 𝒯) =
      (retractHomotopy 𝒯).comp (ContinuousMap.Prod.mk 1) :=
    ContinuousMap.ext (coe_sigmaRetract_eq_retractHomotopy_one 𝒯)
  rw [h1]
  rfl

/-- At `t = 1`, `H^l(1, a)` belongs to the embedded subspace `LassoZeroSliceRange 𝒯` for every
`a ∈ π^l(X × [0, 1))`. -/
theorem lassoRetractHomotopy_one_mem_range
    (a : Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :
    lassoRetractHomotopy 𝒯 (1, a) ∈ LassoZeroSliceRange 𝒯 := by
  refine ⟨lassoSigmaMap 𝒯 a, ?_⟩
  exact DFunLike.congr_fun (inclusion_comp_lassoSigmaMap_eq_retract_one 𝒯) a

/-- For every `t ∈ I`, `H^l(t, ·)` fixes `LassoZeroSliceRange 𝒯` pointwise. -/
theorem lassoRetractHomotopy_of_mem_range (t : unitInterval)
    {a : Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))}
    (ha : a ∈ LassoZeroSliceRange 𝒯) :
    lassoRetractHomotopy 𝒯 (t, a) = a := by
  obtain ⟨a₀, rfl⟩ := ha
  have hht : ((retractHomotopy 𝒯).comp (ContinuousMap.Prod.mk t)).comp
      (ContinuousMap.subtypeVal (ZeroSlice 𝒯)) = ContinuousMap.subtypeVal (ZeroSlice 𝒯) :=
    ContinuousMap.ext fun y ↦ retractHomotopy_of_mem_zeroSlice 𝒯 t y.2
  have h := DFunLike.congr_fun
    (FundamentalGroupoid.Lasso.mapTotal_comp (ContinuousMap.subtypeVal (ZeroSlice 𝒯))
      ((retractHomotopy 𝒯).comp (ContinuousMap.Prod.mk t))) a₀
  rw [hht] at h
  exact h.symm

/-- The Lasso total-arrow space `π^l(X × [0, 1))` admits a strong deformation retraction onto its
embedded subspace `π^l(X × {0})`. -/
theorem exists_strong_deformation_retraction_lassoZeroSlice :
    ∃ r : C(Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)), LassoZeroSliceRange 𝒯),
      (∀ a : LassoZeroSliceRange 𝒯, r a = a) ∧
      Nonempty ((ContinuousMap.id
        (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)))).HomotopyRel
        ((ContinuousMap.subtypeVal (LassoZeroSliceRange 𝒯)).comp r)
        (LassoZeroSliceRange 𝒯)) :=
  FundamentalGroupoid.Lasso.exists_strong_deformation_retraction_of_homotopy
    (retractHomotopy 𝒯) (retractHomotopy_zero 𝒯) (retractHomotopy_one_mem_zeroSlice 𝒯)
    (fun t _ hy ↦ retractHomotopy_of_mem_zeroSlice 𝒯 t hy)

/-- Homotopy equivalence `π^l(X × {0}) ≃ₕ π^l(X × [0, 1))` induced by the inclusion and `π^l σ`. -/
noncomputable def lassoZeroSliceHomotopyEquiv :
    Quiver.Total (FundamentalGroupoid.Lasso (ZeroSlice 𝒯)) ≃ₕ
      Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)) where
  toFun := lassoZeroSliceInclusion 𝒯
  invFun := lassoSigmaMap 𝒯
  left_inv := by rw [lassoSigmaMap_comp_inclusion]
  right_inv := by
    let H : (ContinuousMap.id _).Homotopy ((lassoZeroSliceInclusion 𝒯).comp (lassoSigmaMap 𝒯)) :=
      { toContinuousMap := lassoRetractHomotopy 𝒯
        map_zero_left := lassoRetractHomotopy_zero 𝒯
        map_one_left := fun a ↦
          (DFunLike.congr_fun (inclusion_comp_lassoSigmaMap_eq_retract_one 𝒯) a).symm }
    exact ⟨H.symm⟩

end LassoDeformationRetraction

/-! ### Evaluation rays, affine subpaths, and continuous Lasso paths `\tilde{\chi}` -/

section AffineSubpathsAndTildeChi

private theorem locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace unitInterval :=
  (Topology.IsQuotientMap.of_inverse continuous_subtype_val
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)) fun t ↦
      projIcc_of_mem zero_le_one t.2).locallyPathConnectedSpace

private theorem locallyPathConnectedSpace_unitInterval_prod :
    LocallyPathConnectedSpace (unitInterval × unitInterval) := by
  have hI : LocallyPathConnectedSpace unitInterval := locallyPathConnectedSpace_unitInterval
  infer_instance

private lemma mkTotal_eq_of_coe_eq {Y : Type*} [TopologicalSpace Y] {x₁ y₁ x₂ y₂ : Y}
    (α : Path x₁ y₁) (β : Path x₂ y₂) (h : (α : unitInterval → Y) = β) :
    FundamentalGroupoid.Lasso.mkTotal α = FundamentalGroupoid.Lasso.mkTotal β := by
  have hx : x₁ = x₂ := by rw [← α.source, ← β.source, congrFun h 0]
  have hy : y₁ = y₂ := by rw [← α.target, ← β.target, congrFun h 1]
  subst hx; subst hy
  exact congrArg FundamentalGroupoid.Lasso.mkTotal (Path.ext h)

/-- Vertical evaluation ray `ℓ_η : I → I × I` sending `x ↦ (η, x)`. -/
@[expose] def ellRay (η : unitInterval) : C(unitInterval, unitInterval × unitInterval) where
  toFun x := (η, x)
  continuous_toFun := by fun_prop

lemma ellRay_def (η x : unitInterval) : ellRay η x = (η, x) := rfl
@[simp, grind =] lemma ellRay_apply (η x : unitInterval) : ellRay η x = (η, x) := rfl

/-- Affine subpath `γ' : Path (γ a) (γ b)` reparametrizing `γ` over `[a, b]` via
`η ↦ γ(κ(a, b)(η)) = γ(a + η(b - a))`. -/
@[expose] def affineSubpath {Y : Type*} [TopologicalSpace Y] {p q : Y} (γ : Path p q)
    (a b : unitInterval) : Path (γ a) (γ b) :=
  (kappa a b).map γ.continuous

lemma affineSubpath_def {Y : Type*} [TopologicalSpace Y] {p q : Y} (γ : Path p q)
    (a b η : unitInterval) : affineSubpath γ a b η = γ (kappa a b η) := rfl
@[simp, grind =] lemma affineSubpath_apply {Y : Type*} [TopologicalSpace Y] {p q : Y}
    (γ : Path p q) (a b η : unitInterval) : affineSubpath γ a b η = γ (kappa a b η) := rfl

/-- Affine square reparametrization `σ : I × I → I × I` sending `(η, x) ↦ (κ(a, b)(η), x)`. -/
@[expose] def affineSquareMap (a b : unitInterval) :
    C(unitInterval × unitInterval, unitInterval × unitInterval) where
  toFun w := (kappa a b w.1, w.2)
  continuous_toFun := by fun_prop

lemma affineSquareMap_def (a b η x : unitInterval) :
    affineSquareMap a b (η, x) = (kappa a b η, x) := rfl
@[simp, grind =] lemma affineSquareMap_apply (a b η x : unitInterval) :
    affineSquareMap a b (η, x) = (kappa a b η, x) := rfl

section WithFuzzySet

variable {X : Type*} (𝒯 : Set (FuzzySubset X))

/-- Composing `chiMap 𝒯 γ s t` with `ellRay η` yields the cross-sectional path
`chiParamTrace 𝒯 γ s t η`. -/
theorem coe_chiMap_comp_ellRay {p q : ProdSpace 𝒯} (γ : Path p q) (s t η : unitInterval) :
    ((chiMap 𝒯 γ s t).comp (ellRay η) : unitInterval → ProdSpace 𝒯) =
      chiParamTrace 𝒯 γ s t η := rfl

/-- Affine subpath restriction commutes with `retractSlicePath`:
`(H ∘ γ_s)' = H ∘ (γ')_s`. -/
theorem affineSubpath_retractSlicePath {p q : ProdSpace 𝒯} (γ : Path p q)
    (s a b : unitInterval) :
    affineSubpath (retractSlicePath 𝒯 γ s) a b = retractSlicePath 𝒯 (affineSubpath γ a b) s :=
  Path.ext (funext fun _ ↦ rfl)

/-- Precomposing `χ_{γ, κ(s, t)}` with `affineSquareMap a b` coincides with
`χ_{γ', κ(s, t)}` for `γ' = affineSubpath γ a b`. -/
theorem chiMap_comp_affineSquareMap {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t a b : unitInterval) :
    (chiMap 𝒯 γ s t).comp (affineSquareMap a b) = chiMap 𝒯 (affineSubpath γ a b) s t :=
  ContinuousMap.ext fun ⟨_, _⟩ ↦ rfl

/-- The free homotopy from `H ∘ (γ')_s` to `H ∘ (γ')_t` coincides with the restriction of the free
homotopy `χ_{γ, κ(s, t)}` along `affineSquareMap a b`. -/
theorem retractSliceHomotopy_affineSubpath_apply {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t a b x η : unitInterval) :
    retractSliceHomotopy 𝒯 (affineSubpath γ a b) s t (x, η) =
      chiMap 𝒯 γ s t (affineSquareMap a b (η, x)) := rfl

/-- The left endpoint trace of `χ_{γ', κ(s, t)}` equals `chiParamTrace 𝒯 γ s t a`. -/
theorem chiLeftTrace_affineSubpath {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t a b : unitInterval) :
    chiLeftTrace 𝒯 (affineSubpath γ a b) s t = chiParamTrace 𝒯 γ s t a :=
  Path.ext (funext fun x ↦ chiLeftTrace_apply 𝒯 (affineSubpath γ a b) s t x)

/-- Underlying function of `chiLeftTrace 𝒯 (affineSubpath γ a b) s t` as
`(chiMap 𝒯 γ s t).comp (ellRay a)`. -/
theorem coe_chiLeftTrace_affineSubpath {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t a b : unitInterval) :
    (chiLeftTrace 𝒯 (affineSubpath γ a b) s t : unitInterval → ProdSpace 𝒯) =
      (chiMap 𝒯 γ s t).comp (ellRay a) :=
  congrArg DFunLike.coe (chiLeftTrace_affineSubpath 𝒯 γ s t a b)

/-- The right endpoint trace of `χ_{γ', κ(s, t)}` equals `chiParamTrace 𝒯 γ s t b`. -/
theorem chiRightTrace_affineSubpath {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t a b : unitInterval) :
    chiRightTrace 𝒯 (affineSubpath γ a b) s t = chiParamTrace 𝒯 γ s t b :=
  Path.ext (funext fun x ↦ chiRightTrace_apply 𝒯 (affineSubpath γ a b) s t x)

/-- Underlying function of `chiRightTrace 𝒯 (affineSubpath γ a b) s t` as
`(chiMap 𝒯 γ s t).comp (ellRay b)`. -/
theorem coe_chiRightTrace_affineSubpath {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t a b : unitInterval) :
    (chiRightTrace 𝒯 (affineSubpath γ a b) s t : unitInterval → ProdSpace 𝒯) =
      (chiMap 𝒯 γ s t).comp (ellRay b) :=
  congrArg DFunLike.coe (chiRightTrace_affineSubpath 𝒯 γ s t a b)

/-- Vertical scaling path `u ↦ H(κ(s, t)(u), p)` in `ProdSpace 𝒯` from `H(s, p)` to `H(t, p)`
depending only on `s, t ∈ I` and the point `p`. -/
@[expose] noncomputable def pointScalePath (s t : unitInterval) (p : ProdSpace 𝒯) :
    Path (retractHomotopy 𝒯 (s, p)) (retractHomotopy 𝒯 (t, p)) where
  toFun u := retractHomotopy 𝒯 (kappa s t u, p)
  continuous_toFun := by
    exact (retractHomotopy 𝒯).continuous.comp ((kappa s t).continuous.prodMk continuous_const)
  source' := by simp
  target' := by simp

lemma pointScalePath_def (s t : unitInterval) (p : ProdSpace 𝒯) (u : unitInterval) :
    pointScalePath 𝒯 s t p u = retractHomotopy 𝒯 (kappa s t u, p) := rfl
@[simp, grind =] lemma pointScalePath_apply (s t : unitInterval) (p : ProdSpace 𝒯)
    (u : unitInterval) : pointScalePath 𝒯 s t p u = retractHomotopy 𝒯 (kappa s t u, p) := rfl

lemma chiParamTrace_eq_pointScalePath {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t η : unitInterval) :
    chiParamTrace 𝒯 γ s t η = pointScalePath 𝒯 s t (γ η) :=
  Path.ext (funext fun _ ↦ rfl)

/-- Continuous map `χ̃_{γ, κ(s, t)} : I → π^l(X × [0, 1))` sending `η ↦ [χ_{γ, κ(s, t)} ∘ ℓ_η]`. -/
@[expose] noncomputable def tildeChiMap {p q : ProdSpace 𝒯} (γ : Path p q) (s t : unitInterval) :
    C(unitInterval, Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :=
  @FundamentalGroupoid.Lasso.sliceMap (ProdSpace 𝒯) _ unitInterval _
    (by exact locallyPathConnectedSpace_unitInterval) (chiMap 𝒯 γ s t)

/-- Continuous path `χ̃_{γ, κ(s, t)}` in `π^l(X × [0, 1))` from `[u ↦ H(κ(s, t)(u), p)]` to
`[u ↦ H(κ(s, t)(u), q)]` sending `η ↦ [χ_{γ, κ(s, t)} ∘ ℓ_η]`. -/
@[expose] noncomputable def tildeChi {p q : ProdSpace 𝒯} (γ : Path p q) (s t : unitInterval) :
    Path (FundamentalGroupoid.Lasso.mkTotal (pointScalePath 𝒯 s t p))
      (FundamentalGroupoid.Lasso.mkTotal (pointScalePath 𝒯 s t q)) where
  toFun := tildeChiMap 𝒯 γ s t
  continuous_toFun := by exact (tildeChiMap 𝒯 γ s t).continuous
  source' := by
    exact mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ by
      change retractHomotopy 𝒯 (kappa s t u, γ 0) = retractHomotopy 𝒯 (kappa s t u, p)
      rw [γ.source])
  target' := by
    exact mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ by
      change retractHomotopy 𝒯 (kappa s t u, γ 1) = retractHomotopy 𝒯 (kappa s t u, q)
      rw [γ.target])

@[simp, grind =]
theorem tildeChi_apply {p q : ProdSpace 𝒯} (γ : Path p q) (s t η : unitInterval) :
    tildeChi 𝒯 γ s t η = FundamentalGroupoid.Lasso.mkTotal (pointScalePath 𝒯 s t (γ η)) :=
  mkTotal_eq_of_coe_eq _ _ rfl

/-- Evaluation of `tildeChi` via `chiParamTrace`:
`χ̃_{γ, κ(s, t)}(η) = [χ_{γ, κ(s, t)} ∘ ℓ_η]`. -/
theorem tildeChi_eq_mkTotal_chiParamTrace {p q : ProdSpace 𝒯} (γ : Path p q)
    (s t η : unitInterval) :
    tildeChi 𝒯 γ s t η = FundamentalGroupoid.Lasso.mkTotal (chiParamTrace 𝒯 γ s t η) := by
  rw [tildeChi_apply]
  exact mkTotal_eq_of_coe_eq _ _ rfl

/-- Reversing `(χ_{γ, κ(t, s)} ∘ ℓ_η)` yields `χ_{γ, κ(s, t)} ∘ ℓ_η`. -/
@[simp]
theorem chiParamTrace_symm {p q : ProdSpace 𝒯} (γ : Path p q) (s t η : unitInterval) :
    (chiParamTrace 𝒯 γ t s η).symm = chiParamTrace 𝒯 γ s t η := by
  apply Path.ext; funext x
  change retractHomotopy 𝒯 ((kappa t s).symm x, γ η) = _
  rw [kappa_symm]; rfl

/-- Reversing `pointScalePath 𝒯 t s p` yields `pointScalePath 𝒯 s t p`. -/
@[simp]
theorem pointScalePath_symm (s t : unitInterval) (p : ProdSpace 𝒯) :
    (pointScalePath 𝒯 t s p).symm = pointScalePath 𝒯 s t p := by
  apply Path.ext; funext x
  change retractHomotopy 𝒯 ((kappa t s).symm x, p) = _
  rw [kappa_symm]; rfl

/-- Applying the Lasso arrow-inversion map `ι` pointwise to `χ̃_{γ, κ(s, t)}` swaps `s` and `t`. -/
theorem lassoInvMap_tildeChi_apply {p q : ProdSpace 𝒯} (γ : Path p q) (s t η : unitInterval) :
    FundamentalGroupoid.Lasso.invMap (tildeChi 𝒯 γ s t η) = tildeChi 𝒯 γ t s η := by
  rw [tildeChi_apply, tildeChi_apply, FundamentalGroupoid.Lasso.invMap_mkTotal,
    pointScalePath_symm]

end WithFuzzySet

end AffineSubpathsAndTildeChi

/-! ### Arrow inversion, fuzzy subset functors `[F]`, and characterization of fuzzy complements -/

section FuzzyComplementFunctor

/-- For any topological space `Y`, the arrow-inversion map `ι : π^l(Y) → π^l(Y)` sending
`[p] ↦ [p⁻¹]` is continuous with respect to the Lasso topology. -/
theorem continuous_lassoInvMap (Y : Type*) [TopologicalSpace Y] :
    Continuous (FundamentalGroupoid.Lasso.invMap (Y := Y)) :=
  FundamentalGroupoid.Lasso.invMap.continuous

section WithSpace

variable {X : Type*} (𝒯 : Set (FuzzySubset X))

/-- Covariant groupoid endofunctor `π(ι) : π(π^l(X × [0, 1))) ⥤ π(π^l(X × [0, 1)))` induced by the
continuous arrow-inversion map `ι : π^l(X × [0, 1)) → π^l(X × [0, 1))`. -/
@[expose] noncomputable def piLassoInvFunctor :
    FundamentalGroupoid (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) ⥤
      FundamentalGroupoid (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :=
  FundamentalGroupoid.map FundamentalGroupoid.Lasso.invMap

@[simp, grind =]
lemma piLassoInvFunctor_obj
    (a : FundamentalGroupoid (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)))) :
    (piLassoInvFunctor 𝒯).obj a = ⟨FundamentalGroupoid.Lasso.invMap a.as⟩ := rfl

@[simp, grind =]
lemma piLassoInvFunctor_map
    {a b : FundamentalGroupoid (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)))}
    (f : a ⟶ b) :
    (piLassoInvFunctor 𝒯).map f = f.map FundamentalGroupoid.Lasso.invMap := rfl

/-- Object path `p_{F, (y, p)}(u) = H(κ(F(y), 1 - F(y))(u), p)` in `X × [0, 1)` associated to a
fuzzy subset `F`, a base point `y : X`, and `p : ProdSpace 𝒯`. -/
noncomputable abbrev fuzzyObjPath (F : FuzzySubset X) (y : X) (p : ProdSpace 𝒯) :
    Path (retractHomotopy 𝒯 (F y, p)) (retractHomotopy 𝒯 (fuzzyCompl F y, p)) :=
  pointScalePath 𝒯 (F y) (fuzzyCompl F y) p

lemma fuzzyObjPath_def (F : FuzzySubset X) (y : X) (p : ProdSpace 𝒯) :
    fuzzyObjPath 𝒯 F y p = pointScalePath 𝒯 (F y) (fuzzyCompl F y) p := rfl

lemma fuzzyObjPath_apply (F : FuzzySubset X) (y : X) (p : ProdSpace 𝒯) (u : unitInterval) :
    fuzzyObjPath 𝒯 F y p u = retractHomotopy 𝒯 (kappa (F y) (fuzzyCompl F y) u, p) := rfl

/-- On a constant path `Path.refl p`, `χ̃_{c_p, κ(s, t)}` is the constant path at
`[pointScalePath 𝒯 s t p]`. -/
@[simp]
theorem tildeChi_refl (p : ProdSpace 𝒯) (s t : unitInterval) :
    tildeChi 𝒯 (Path.refl p) s t =
      Path.refl (FundamentalGroupoid.Lasso.mkTotal (pointScalePath 𝒯 s t p)) :=
  Path.ext (funext fun η ↦ tildeChi_apply 𝒯 (Path.refl p) s t η)

/-- For every fuzzy subset `G`, `y ∈ X`, and `p ∈ X × [0, 1)`, `χ̃_{c_p, κ(G(y), 1 - G(y))}` is the
constant path at `[p_{G, (y, p)}]`. -/
theorem tildeChi_fuzzyObjPath_refl (G : FuzzySubset X) (y : X) (p : ProdSpace 𝒯) :
    tildeChi 𝒯 (Path.refl p) (G y) (fuzzyCompl G y) =
      Path.refl (FundamentalGroupoid.Lasso.mkTotal (fuzzyObjPath 𝒯 G y p)) :=
  tildeChi_refl 𝒯 p (G y) (fuzzyCompl G y)

/-- Relative path homotopies `γ ∼ δ` in `X × [0, 1)` induce relative path homotopies
`χ̃_{γ, κ(s, t)} ∼ χ̃_{δ, κ(s, t)}` in `π^l(X × [0, 1))`. -/
theorem tildeChi_homotopic {p q : ProdSpace 𝒯} {γ δ : Path p q} (h : γ.Homotopic δ)
    (s t : unitInterval) :
    (tildeChi 𝒯 γ s t).Homotopic (tildeChi 𝒯 δ s t) := by
  let φ : γ.Homotopy δ := h.some
  let Φ : C((unitInterval × unitInterval) × unitInterval, ProdSpace 𝒯) :=
    { toFun := fun w ↦ retractHomotopy 𝒯 (kappa s t w.2, φ w.1)
      continuous_toFun := (retractHomotopy 𝒯).continuous.comp
        (((kappa s t).continuous.comp continuous_snd).prodMk
          (φ.continuous.comp continuous_fst)) }
  let Ψ : C(unitInterval × unitInterval,
      Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) :=
    @FundamentalGroupoid.Lasso.sliceMap (ProdSpace 𝒯) _ (unitInterval × unitInterval) _
      (by exact locallyPathConnectedSpace_unitInterval_prod) Φ
  refine ⟨{
    toFun := Ψ
    continuous_toFun := Ψ.continuous
    map_zero_left := fun η ↦ ?_
    map_one_left := fun η ↦ ?_
    prop' := fun τ η hη ↦ ?_ }⟩
  · change Ψ (0, η) = tildeChi 𝒯 γ s t η
    rw [tildeChi_apply]
    exact mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ by
      change retractHomotopy 𝒯 (kappa s t u, φ (0, η)) = _; rw [φ.apply_zero]; rfl)
  · change Ψ (1, η) = tildeChi 𝒯 δ s t η
    rw [tildeChi_apply]
    exact mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ by
      change retractHomotopy 𝒯 (kappa s t u, φ (1, η)) = _; rw [φ.apply_one]; rfl)
  · rcases hη with rfl | rfl
    · change Ψ (τ, 0) = tildeChi 𝒯 γ s t 0
      rw [(tildeChi 𝒯 γ s t).source]
      exact mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ by
        change retractHomotopy 𝒯 (kappa s t u, φ (τ, 0)) = _; rw [φ.source τ]; rfl)
    · change Ψ (τ, 1) = tildeChi 𝒯 γ s t 1
      rw [(tildeChi 𝒯 γ s t).target]
      exact mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ by
        change retractHomotopy 𝒯 (kappa s t u, φ (τ, 1)) = _; rw [φ.target τ]; rfl)

/-- Concatenating `χ̃_{γ, κ(s, t)}` and `χ̃_{δ, κ(s, t)}` equals `χ̃_{γ * δ, κ(s, t)}`. -/
@[simp]
theorem tildeChi_trans {p q r : ProdSpace 𝒯} (γ : Path p q) (δ : Path q r)
    (s t : unitInterval) :
    (tildeChi 𝒯 γ s t).trans (tildeChi 𝒯 δ s t) = tildeChi 𝒯 (γ.trans δ) s t := by
  apply Path.ext; funext η
  rw [Path.trans_apply, tildeChi_apply]
  split_ifs with hη
  · rw [tildeChi_apply]
    refine mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ ?_)
    rw [pointScalePath_apply, pointScalePath_apply, Path.trans_apply]
    split_ifs; rfl
  · rw [tildeChi_apply]
    refine mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ ?_)
    rw [pointScalePath_apply, pointScalePath_apply, Path.trans_apply]
    split_ifs; rfl

/-- Quotient lift of `tildeChi` to path-homotopy classes in `ProdSpace 𝒯`. -/
@[expose] noncomputable def tildeChiQuotient {p q : ProdSpace 𝒯} (m : Path.Homotopic.Quotient p q)
    (s t : unitInterval) :
    (⟨FundamentalGroupoid.Lasso.mkTotal (pointScalePath 𝒯 s t p)⟩ :
      FundamentalGroupoid (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯)))) ⟶
      ⟨FundamentalGroupoid.Lasso.mkTotal (pointScalePath 𝒯 s t q)⟩ :=
  Quotient.liftOn m (fun γ ↦ Path.Homotopic.Quotient.mk (tildeChi 𝒯 γ s t))
    (fun _ _ h ↦ Path.Homotopic.Quotient.eq.mpr (tildeChi_homotopic 𝒯 h s t))

@[simp]
lemma tildeChiQuotient_mk {p q : ProdSpace 𝒯} (γ : Path p q) (s t : unitInterval) :
    tildeChiQuotient 𝒯 (Path.Homotopic.Quotient.mk γ) s t =
      Path.Homotopic.Quotient.mk (tildeChi 𝒯 γ s t) := rfl

@[simp]
lemma tildeChiQuotient_refl (p : ProdSpace 𝒯) (s t : unitInterval) :
    tildeChiQuotient 𝒯 (Path.Homotopic.Quotient.refl p) s t = 𝟙 _ := by
  change tildeChiQuotient 𝒯 (Path.Homotopic.Quotient.mk (Path.refl p)) s t = _
  rw [tildeChiQuotient_mk, tildeChi_refl]; rfl

@[simp]
lemma tildeChiQuotient_trans {p q r : ProdSpace 𝒯} (m₁ : Path.Homotopic.Quotient p q)
    (m₂ : Path.Homotopic.Quotient q r) (s t : unitInterval) :
    tildeChiQuotient 𝒯 (m₁.trans m₂) s t =
      tildeChiQuotient 𝒯 m₁ s t ≫ tildeChiQuotient 𝒯 m₂ s t := by
  induction m₁ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction m₂ using Path.Homotopic.Quotient.ind with | mk δ =>
  rw [← Path.Homotopic.Quotient.mk_trans, tildeChiQuotient_mk, tildeChiQuotient_mk,
    tildeChiQuotient_mk, ← tildeChi_trans]
  rfl

/-- Covariant groupoid functor `[F] : X × π^l(X × [0, 1)) ⥤ π(π^l(X × [0, 1)))` associated to a
fuzzy subset `F : FuzzySubset X`. -/
@[expose] noncomputable def fuzzySubsetFunctor (F : FuzzySubset X) :
    Discrete X × FundamentalGroupoid.Lasso (ProdSpace 𝒯) ⥤
      FundamentalGroupoid (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))) where
  obj x := ⟨FundamentalGroupoid.Lasso.mkTotal (fuzzyObjPath 𝒯 F x.1.as x.2.as)⟩
  map {x x'} f :=
    tildeChiQuotient 𝒯 f.2 (F x.1.as) (fuzzyCompl F x.1.as) ≫
      eqToHom (by rw [Discrete.eq_of_hom f.1])
  map_id x := by
    change tildeChiQuotient 𝒯 (Path.Homotopic.Quotient.refl x.2.as) _ _ ≫ eqToHom _ = 𝟙 _
    rw [eqToHom_refl, Category.comp_id, tildeChiQuotient_refl]
  map_comp {x y z} f g := by
    rcases x with ⟨⟨x₁⟩, x₂⟩; rcases y with ⟨⟨y₁⟩, y₂⟩; rcases z with ⟨⟨z₁⟩, z₂⟩
    have hxy : x₁ = y₁ := Discrete.eq_of_hom f.1
    have hyz : y₁ = z₁ := Discrete.eq_of_hom g.1
    subst hxy; subst hyz
    change tildeChiQuotient 𝒯 (f.2 ≫ g.2) _ _ ≫ eqToHom _ =
      (tildeChiQuotient 𝒯 f.2 _ _ ≫ eqToHom _) ≫ (tildeChiQuotient 𝒯 g.2 _ _ ≫ eqToHom _)
    simp only [eqToHom_refl, Category.comp_id]
    exact tildeChiQuotient_trans 𝒯 f.2 g.2 (F x₁) (fuzzyCompl F x₁)

@[simp, grind =]
theorem fuzzySubsetFunctor_obj (F : FuzzySubset X) (y : X)
    (a : FundamentalGroupoid.Lasso (ProdSpace 𝒯)) :
    (fuzzySubsetFunctor 𝒯 F).obj (Discrete.mk y, a) =
      ⟨FundamentalGroupoid.Lasso.mkTotal (fuzzyObjPath 𝒯 F y a.as)⟩ := rfl

@[simp]
theorem fuzzySubsetFunctor_map_mk (F : FuzzySubset X) (y : X) {p q : ProdSpace 𝒯}
    (γ : Path p q) :
    (fuzzySubsetFunctor 𝒯 F).map
      ((𝟙 (Discrete.mk y), Path.Homotopic.Quotient.mk γ) :
        (Discrete.mk y, (⟨p⟩ : FundamentalGroupoid.Lasso (ProdSpace 𝒯))) ⟶
          (Discrete.mk y, ⟨q⟩)) =
      Path.Homotopic.Quotient.mk (tildeChi 𝒯 γ (F y) (fuzzyCompl F y)) := by
  change tildeChiQuotient 𝒯 (Path.Homotopic.Quotient.mk γ) (F y) (fuzzyCompl F y) ≫ eqToHom _ = _
  rw [eqToHom_refl, Category.comp_id, tildeChiQuotient_mk]

private lemma fg_mk_eq_eqToHom_of_coe_eq {Z : Type*} [TopologicalSpace Z]
    {z₁ w₁ z₂ w₂ : Z} (α : Path z₁ w₁) (β : Path z₂ w₂)
    (hz : (⟨z₁⟩ : FundamentalGroupoid Z) = ⟨z₂⟩)
    (hw : (⟨w₁⟩ : FundamentalGroupoid Z) = ⟨w₂⟩)
    (h : (α : unitInterval → Z) = β) :
    (Path.Homotopic.Quotient.mk α : (⟨z₁⟩ : FundamentalGroupoid Z) ⟶ ⟨w₁⟩) =
      eqToHom hz ≫
        (Path.Homotopic.Quotient.mk β : (⟨z₂⟩ : FundamentalGroupoid Z) ⟶ ⟨w₂⟩) ≫
          eqToHom hw.symm := by
  have hz' : z₁ = z₂ := congrArg FundamentalGroupoid.as hz
  have hw' : w₁ = w₂ := congrArg FundamentalGroupoid.as hw
  subst hz'; subst hw'
  have h1 : eqToHom hz = 𝟙 _ := eqToHom_refl _ _
  have h2 : eqToHom hw.symm = 𝟙 _ := eqToHom_refl _ _
  rw [h1, h2, Category.id_comp, Category.comp_id]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext h)

/-- Object-level complementation identity `[1 - F](y, a) = π(ι)([F](y, a))`. -/
theorem fuzzySubsetFunctor_compl_obj_eq (F : FuzzySubset X) (y : X)
    (a : FundamentalGroupoid.Lasso (ProdSpace 𝒯)) :
    (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).obj (Discrete.mk y, a) =
      (piLassoInvFunctor 𝒯).obj ((fuzzySubsetFunctor 𝒯 F).obj (Discrete.mk y, a)) := by
  simp only [fuzzySubsetFunctor_obj, piLassoInvFunctor_obj, fuzzyObjPath,
    FundamentalGroupoid.Lasso.invMap_mkTotal, pointScalePath_symm]
  rw [fuzzyCompl_fuzzyCompl]

/-- **Functorial characterization of Zadeh fuzzy complements.** For any two fuzzy subsets
`F, G : FuzzySubset X`, `π(ι) ∘ [F] = [G]` holds if and only if `G = 1 - F`. -/
theorem fuzzySubsetFunctor_comp_piLassoInvFunctor_eq_iff (F G : FuzzySubset X) :
    (fuzzySubsetFunctor 𝒯 F ⋙ piLassoInvFunctor 𝒯 = fuzzySubsetFunctor 𝒯 G) ↔
      G = fuzzyCompl F := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · ext y
    let half : HalfOpenUnit := ⟨1 / 2, by norm_num, by norm_num⟩
    let p : ProdSpace 𝒯 := ⟨y, half⟩
    have hobj := congrArg (fun Φ ↦ Φ.obj (Discrete.mk y, ⟨p⟩)) hEq
    simp only [Functor.comp_obj, fuzzySubsetFunctor_obj, piLassoInvFunctor_obj, fuzzyObjPath,
      FundamentalGroupoid.Lasso.invMap_mkTotal, pointScalePath_symm] at hobj
    have hsnd := congrArg (fun o ↦ (o.as.left.as.snd : ℝ)) hobj
    simp only [FundamentalGroupoid.Lasso.mkTotal_left, coe_retractHomotopy_snd,
      coe_fuzzyCompl_apply, half, p] at hsnd
    rw [coe_fuzzyCompl_apply]
    linarith
  · rintro rfl
    refine CategoryTheory.Functor.ext
      (fun ⟨⟨y⟩, a⟩ ↦ (fuzzySubsetFunctor_compl_obj_eq 𝒯 F y a).symm)
      fun ⟨⟨y₁⟩, ⟨p⟩⟩ ⟨⟨y₂⟩, ⟨q⟩⟩ f ↦ ?_
    have hy : y₁ = y₂ := Discrete.eq_of_hom f.1
    subst hy
    rcases f with ⟨f₁, m⟩
    dsimp only at f₁ m
    have hf₁ : f₁ = 𝟙 (Discrete.mk y₁) := Subsingleton.elim _ _
    subst hf₁
    induction m using Path.Homotopic.Quotient.ind with | mk γ =>
    let e : (Discrete.mk y₁, (⟨p⟩ : FundamentalGroupoid.Lasso (ProdSpace 𝒯))) ⟶
        (Discrete.mk y₁, ⟨q⟩) := (𝟙 (Discrete.mk y₁), Path.Homotopic.Quotient.mk γ)
    have hL : (fuzzySubsetFunctor 𝒯 F ⋙ piLassoInvFunctor 𝒯).map e =
        Path.Homotopic.Quotient.mk
          ((tildeChi 𝒯 γ (F y₁) (fuzzyCompl F y₁)).map
            FundamentalGroupoid.Lasso.invMap.continuous) :=
      (congrArg (fun u ↦ Path.Homotopic.Quotient.map u FundamentalGroupoid.Lasso.invMap)
        (fuzzySubsetFunctor_map_mk 𝒯 F y₁ γ)).trans (Path.Homotopic.Quotient.mk_map _ _).symm
    have hR : (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).map e =
        Path.Homotopic.Quotient.mk
          (tildeChi 𝒯 γ (fuzzyCompl F y₁) (fuzzyCompl (fuzzyCompl F) y₁)) :=
      fuzzySubsetFunctor_map_mk 𝒯 (fuzzyCompl F) y₁ γ
    refine hL.trans (Eq.trans ?_ (congrArg (fun u ↦ eqToHom _ ≫ u ≫ eqToHom _) hR.symm))
    refine fg_mk_eq_eqToHom_of_coe_eq _ _
      (fuzzySubsetFunctor_compl_obj_eq 𝒯 F y₁ ⟨p⟩).symm
      (fuzzySubsetFunctor_compl_obj_eq 𝒯 F y₁ ⟨q⟩).symm (funext fun η ↦ ?_)
    change FundamentalGroupoid.Lasso.invMap (tildeChi 𝒯 γ (F y₁) (fuzzyCompl F y₁) η) =
      tildeChi 𝒯 γ (fuzzyCompl F y₁) (fuzzyCompl (fuzzyCompl F) y₁) η
    rw [lassoInvMap_tildeChi_apply, fuzzyCompl_fuzzyCompl]

/-- Total-arrow identity `[1 - F](y, [c_p]) = π(ι)([F](y, [c_p]))` on identity morphisms, with both
sides equal to identity arrows in `π(π^l(X × [0, 1)))`. -/
theorem fuzzySubsetFunctor_compl_id_mapTotal_eq (F : FuzzySubset X) (y : X) (p : ProdSpace 𝒯) :
    let e : Quiver.Total (Discrete X × FundamentalGroupoid.Lasso (ProdSpace 𝒯)) :=
      ⟨(Discrete.mk y, ⟨p⟩), (Discrete.mk y, ⟨p⟩), 𝟙 _⟩
    (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).toPrefunctor.mapTotal e =
      (piLassoInvFunctor 𝒯).toPrefunctor.mapTotal
        ((fuzzySubsetFunctor 𝒯 F).toPrefunctor.mapTotal e) ∧
    (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).map (𝟙 (Discrete.mk y, (⟨p⟩ :
      FundamentalGroupoid.Lasso (ProdSpace 𝒯)))) = 𝟙 _ := by
  refine ⟨?_, (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).map_id _⟩
  have hcomp := (fuzzySubsetFunctor_comp_piLassoInvFunctor_eq_iff 𝒯 F (fuzzyCompl F)).mpr rfl
  exact congrFun (congrArg (fun Φ : _ ⥤ _ ↦ Φ.toPrefunctor.mapTotal) hcomp.symm) _

/-- **Sharp characterization of literal equality with the groupoid inverse on constant paths.**
In `Quiver.Total (π(π^l(X × [0, 1))))`, the total arrow of `[1 - F](y, [c_{(z, β)}])` equals the
total arrow of `([F](y, [c_{(z, β)}]))⁻¹` if and only if `β = 0` or `F(y) = 1 / 2`. -/
theorem fuzzySubsetFunctor_compl_id_total_eq_inv_iff (F : FuzzySubset X) (y z : X)
    (β : HalfOpenUnit) :
    (⟨_, _, (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).map
      (𝟙 (Discrete.mk y, (⟨⟨z, β⟩⟩ : FundamentalGroupoid.Lasso (ProdSpace 𝒯))))⟩ :
      Quiver.Total (FundamentalGroupoid
        (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))))) =
      ⟨_, _, CategoryTheory.inv ((fuzzySubsetFunctor 𝒯 F).map
        (𝟙 (Discrete.mk y, (⟨⟨z, β⟩⟩ : FundamentalGroupoid.Lasso (ProdSpace 𝒯)))))⟩ ↔
      ((β : ℝ) = 0 ∨ (F y : ℝ) = 1 / 2) := by
  let oC := (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).obj (Discrete.mk y, ⟨⟨z, β⟩⟩)
  let oF := (fuzzySubsetFunctor 𝒯 F).obj (Discrete.mk y, ⟨⟨z, β⟩⟩)
  rw [← CategoryTheory.Functor.map_inv, CategoryTheory.IsIso.inv_id,
    (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).map_id, (fuzzySubsetFunctor 𝒯 F).map_id]
  change (⟨oC, oC, 𝟙 oC⟩ : Quiver.Total _) = ⟨oF, oF, 𝟙 oF⟩ ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ho : oC = oF := congrArg Quiver.Total.left h
    have hsnd := congrArg (fun o ↦ (o.as.left.as.snd : ℝ)) ho
    simp only [oC, oF, fuzzySubsetFunctor_obj, fuzzyObjPath,
      FundamentalGroupoid.Lasso.mkTotal_left, coe_retractHomotopy_snd, coe_fuzzyCompl_apply] at hsnd
    have hmul : (2 * (F y : ℝ) - 1) * (β : ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hFy | hβ
    · exact Or.inr (by linarith)
    · exact Or.inl hβ
  · have ho : oC = oF := by
      simp only [oC, oF, fuzzySubsetFunctor_obj, fuzzyObjPath]
      congr 1
      refine mkTotal_eq_of_coe_eq _ _ (funext fun u ↦ ?_)
      ext
      · rfl
      · simp only [pointScalePath_apply, coe_retractHomotopy_snd, coe_kappa_apply,
          fuzzyCompl_fuzzyCompl, coe_fuzzyCompl_apply]
        rcases h with hβ | hFy
        · simp [hβ]
        · rw [hFy]; ring
    rw [ho]

end WithSpace

end FuzzyComplementFunctor

/-! ### Intended-domain Lowen benchmark `(ℝ, ω(τ_ℝ))` and counterexample to literal inversion -/

section LowenBenchmark

private lemma crispIndicator_mem_lowenOmega {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : crispIndicator U ∈ lowenOmega X := by
  rw [mem_lowenOmega_iff, continuous_into_unitIntervalRight_iff]
  intro γ h0 h1
  have hEq : {x : X | γ < (crispIndicator U x : ℝ)} = U := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx, h1]
    · simp [hx, not_lt.mpr h0]
  rwa [hEq]

/-- For any topological space `X`, the base space `(X, ι_X(ω(τ)))` associated to Lowen's fuzzy
topology `lowenOmega X` is homeomorphic to `X`. -/
@[expose] def baseSpaceLowenOmegaHomeomorph (X : Type*) [TopologicalSpace X] :
    BaseSpace (lowenOmega X) ≃ₜ X where
  toFun z := z.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_def.mpr fun U hU ↦ ?_
    have hpre : BaseSpace.val ⁻¹' U =
        baseEvalOpen (lowenOmega X) (crispIndicator U) 0 := by
      ext z
      by_cases hz : z.val ∈ U <;> simp [hz]
    rw [hpre]
    exact isOpen_baseEvalOpen (lowenOmega X) (crispIndicator_mem_lowenOmega hU) 0
  continuous_invFun := by
    rw [continuous_into_baseSpace_iff]
    intro T hT γ _ _
    exact (isOpen_Ioi_unitIntervalRight γ).preimage hT

@[simp, grind =]
lemma baseSpaceLowenOmegaHomeomorph_apply {X : Type*} [TopologicalSpace X]
    (z : BaseSpace (lowenOmega X)) : baseSpaceLowenOmegaHomeomorph X z = z.val := rfl

@[simp, grind =]
lemma baseSpaceLowenOmegaHomeomorph_symm_apply {X : Type*} [TopologicalSpace X] (x : X) :
    (baseSpaceLowenOmegaHomeomorph X).symm x = ⟨x⟩ := rfl

/-- **Intended-domain benchmark and counterexample on `(ℝ, ω(τ_ℝ))`.**
Simultaneously verifies that:
1. `lowenOmega ℝ` is a genuine non-crisp Chang fuzzy topology on `ℝ`;
2. `BaseSpace (lowenOmega ℝ)` is nontrivial, path-connected, and locally path-connected, and
   `π^l(ProdSpace (lowenOmega ℝ))` is a topological groupoid;
3. For `F ≡ 1/3`, `F ∈ lowenOmega ℝ`, `1 - F ≠ F`, `π(ι) ∘ [F] = [1 - F]`, and
   `π(ι) ∘ [F] ≠ [F]`;
4. At `y = 0`, `z = 0`, and `β = 1/2`, the total arrow of `[1 - F](0, [c_{(0, 1/2)}])` does not
   equal the total arrow of `([F](0, [c_{(0, 1/2)}]))⁻¹`. -/
theorem lowenOmega_real_benchmark_and_compl_id_counterexample :
    let 𝒯 := lowenOmega ℝ
    let F : FuzzySubset ℝ := constFuzzy ℝ oneThirdUnit
    let half : HalfOpenUnit := ⟨1 / 2, by norm_num, by norm_num⟩
    IsFuzzyTopology 𝒯 ∧
    (∃ G ∈ 𝒯, ∀ U : Set ℝ, G ≠ crispIndicator U) ∧
    Nontrivial (BaseSpace 𝒯) ∧
    PathConnectedSpace (BaseSpace 𝒯) ∧
    LocallyPathConnectedSpace (BaseSpace 𝒯) ∧
    TauCeti.IsTopologicalGroupoid (FundamentalGroupoid.Lasso (ProdSpace 𝒯)) ∧
    (F ∈ 𝒯 ∧ fuzzyCompl F ≠ F ∧
      (fuzzySubsetFunctor 𝒯 F ⋙ piLassoInvFunctor 𝒯 = fuzzySubsetFunctor 𝒯 (fuzzyCompl F)) ∧
      (fuzzySubsetFunctor 𝒯 F ⋙ piLassoInvFunctor 𝒯 ≠ fuzzySubsetFunctor 𝒯 F)) ∧
    ((⟨_, _, (fuzzySubsetFunctor 𝒯 (fuzzyCompl F)).map
        (𝟙 (Discrete.mk (0 : ℝ), (⟨⟨(0 : ℝ), half⟩⟩ : FundamentalGroupoid.Lasso (ProdSpace 𝒯))))⟩ :
        Quiver.Total (FundamentalGroupoid
          (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))))) ≠
      ⟨_, _, CategoryTheory.inv ((fuzzySubsetFunctor 𝒯 F).map
        (𝟙 (Discrete.mk (0 : ℝ),
          (⟨⟨(0 : ℝ), half⟩⟩ : FundamentalGroupoid.Lasso (ProdSpace 𝒯)))))⟩) := by
  intro 𝒯 F half
  have hF_mem : F ∈ 𝒯 :=
    show Continuous (fun _ : ℝ ↦ UnitIntervalRight.mk oneThirdUnit) from continuous_const
  have hF_not_crisp : ∀ U : Set ℝ, F ≠ crispIndicator U := fun U hU ↦ by
    have h0 : (F 0 : ℝ) = (crispIndicator U 0 : ℝ) := congrArg Subtype.val (congrFun hU 0)
    by_cases hm : (0 : ℝ) ∈ U <;> simp [F, hm] at h0
  have hnt : Nontrivial (BaseSpace 𝒯) :=
    ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg BaseSpace.val h)⟩
  have hpc : PathConnectedSpace (BaseSpace 𝒯) :=
    (baseSpaceLowenOmegaHomeomorph ℝ).symm.pathConnectedSpace
  have hlpc : LocallyPathConnectedSpace (BaseSpace 𝒯) :=
    (baseSpaceLowenOmegaHomeomorph ℝ).symm.locallyPathConnectedSpace
  have htg : TauCeti.IsTopologicalGroupoid (FundamentalGroupoid.Lasso (ProdSpace 𝒯)) :=
    isTopologicalGroupoid_lasso_prodSpace 𝒯
  have hcompl_ne : fuzzyCompl F ≠ F := fun h ↦ by
    have h0 : (fuzzyCompl F 0 : ℝ) = (F 0 : ℝ) := congrArg Subtype.val (congrFun h 0)
    simp [F] at h0
    norm_num at h0
  refine ⟨isFuzzyTopology_lowenOmega ℝ, ⟨F, hF_mem, hF_not_crisp⟩, hnt, hpc, hlpc, htg,
    ⟨hF_mem, hcompl_ne,
      (fuzzySubsetFunctor_comp_piLassoInvFunctor_eq_iff 𝒯 F (fuzzyCompl F)).mpr rfl,
      fun hEq ↦ hcompl_ne
        ((fuzzySubsetFunctor_comp_piLassoInvFunctor_eq_iff 𝒯 F F).mp hEq).symm⟩, ?_⟩
  rw [ne_eq, fuzzySubsetFunctor_compl_id_total_eq_inv_iff]
  simp only [half, F, constFuzzy_apply, coe_oneThirdUnit]
  norm_num

end LowenBenchmark

end Papers.arxiv_2508_16549
