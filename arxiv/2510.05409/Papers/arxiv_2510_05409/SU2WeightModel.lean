module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.RepresentationTheory.SU2.StandardBasis
public import Papers.arxiv_2510_05409.GreenfieldWallach

import PaperLib.RepresentationTheory.SU2.EulerDecomposition
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.RepresentationTheory.SU2.Exhaustion

/-!
# Lie Group Structure, Coordinate Derivations, and Bombieri Weight Skeleton on $SU(2)$

This module equips `TauCeti.SU2` with a smooth Lie group structure, constructs the canonical
Pauli left-invariant vector fields, and builds an explicit Bombieri-weighted unitary irreducible
skeleton `su2WeightModel : ℕ → TauCeti.IrrepModel ℂ TauCeti.SU2` in which the infinitesimal
symbol `lieVectorFieldSymbol su2WeightModel (su2LieVectorField α) d` evaluates to the explicit
tridiagonal symbol `su2RawSymbol α d` (`lieVectorFieldSymbol_su2LieVectorField`):

* Pulling back the embedded Lie subgroup structure of `TauCeti.GLSpecialUnitary (Fin 2) ℂ` gives
  `su2ChartedSpace`, `su2IsManifold`, `su2LieGroup`.
* `su2D : Fin 3 → LeftInvariantDerivation ... SU2` generates the Pauli one-parameter subgroups,
  and `su2LieVectorField α = ∑ a, α a • su2D a`.
* Rescaling `TauCeti.SU2.weightBasis d (Fin.rev k)` by `\sqrt{\binom{d}{k}}` yields
  `su2WeightModel d` and `isIrrepSkeleton_su2WeightModel`.

## Main declarations

* `Papers.arxiv_2510_05409.su2ChartedSpace`, `Papers.arxiv_2510_05409.su2IsManifold`,
  `Papers.arxiv_2510_05409.su2LieGroup`
* `Papers.arxiv_2510_05409.su2D`, `Papers.arxiv_2510_05409.su2LieVectorField`
* `Papers.arxiv_2510_05409.su2WeightModel`,
  `Papers.arxiv_2510_05409.isIrrepSkeleton_su2WeightModel`
* `Papers.arxiv_2510_05409.su2RawSymbol`,
  `Papers.arxiv_2510_05409.lieVectorFieldSymbol_su2LieVectorField`
-/

public section

open Matrix Complex Real Filter
open scoped BigOperators InnerProductSpace Manifold ContDiff Matrix.Norms.Operator

namespace Papers.arxiv_2510_05409

section SU2Lie

open TauCeti TauCeti.SU2

section Closed

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Embedded Lie subgroup data on `TauCeti.GLSpecialUnitary (Fin 2) ℂ`. -/
private noncomputable def su2EmbeddedData :
    TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ) TauCeti.SU2.lieAlgebra.toSubmodule :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (TauCeti.isClosed_GLSpecialUnitary (Fin 2) ℂ)

@[instance_reducible]
private noncomputable def closedSU2ChartedSpace_raw :
    ChartedSpace TauCeti.SU2.lieAlgebra.toSubmodule (TauCeti.GLSpecialUnitary (Fin 2) ℂ) :=
  su2EmbeddedData.chartedSpace

private theorem closedSU2LieGroup_raw :
    let _ := closedSU2ChartedSpace_raw
    LieGroup 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule) ∞ (TauCeti.GLSpecialUnitary (Fin 2) ℂ) :=
  su2EmbeddedData.lieGroup

end Closed

@[instance_reducible]
private noncomputable local instance closedSU2ChartedSpace :
    ChartedSpace TauCeti.SU2.lieAlgebra.toSubmodule (TauCeti.GLSpecialUnitary (Fin 2) ℂ) :=
  closedSU2ChartedSpace_raw

private noncomputable local instance closedSU2LieGroup :
    LieGroup 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule) ∞ (TauCeti.GLSpecialUnitary (Fin 2) ℂ) :=
  closedSU2LieGroup_raw

/-- Continuous multiplicative equivalence `SU2 ≃ₜ* TauCeti.GLSpecialUnitary (Fin 2) ℂ`. -/
def su2ContMulEquivGL : SU2 ≃ₜ* TauCeti.GLSpecialUnitary (Fin 2) ℂ where
  toFun g := ⟨SU2.toGL g, TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr
    (by rw [SU2.coe_toGL]; exact g.2)⟩
  invFun g :=
    ⟨(g.1 : Matrix (Fin 2) (Fin 2) ℂ),
      TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.2⟩
  left_inv x := Subtype.ext (SU2.coe_toGL x)
  right_inv _ := Subtype.ext (Units.ext (SU2.coe_toGL _))
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun := Continuous.subtype_mk
    (Units.continuous_iff.mpr
      ⟨continuous_subtype_val.congr (fun x => (SU2.coe_toGL x).symm),
       continuous_subtype_val.star.congr (fun x =>
         (by rw [← map_inv SU2.toGL x, SU2.coe_toGL]; rfl :
           star (x : Matrix (Fin 2) (Fin 2) ℂ) = ↑(SU2.toGL x)⁻¹))⟩) _
  continuous_invFun := Continuous.subtype_mk
    (Units.continuous_val.comp continuous_subtype_val) _

/-- Smooth charted-space structure on `TauCeti.SU2` pulled back from `GLSpecialUnitary (Fin 2) ℂ`.
-/
@[instance_reducible]
noncomputable def su2ChartedSpace : ChartedSpace TauCeti.SU2.lieAlgebra.toSubmodule SU2 :=
  su2ContMulEquivGL.toHomeomorph.pullbackChartedSpace (cM := closedSU2ChartedSpace)

/-- Smooth manifold instance on `TauCeti.SU2`. -/
theorem su2IsManifold :
    let _ := su2ChartedSpace
    IsManifold 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule) ∞ SU2 := by
  let _ := su2ChartedSpace
  exact su2ContMulEquivGL.toHomeomorph.pullback_isManifold
    (cM := closedSU2ChartedSpace)
    (manifoldM := closedSU2LieGroup.toContMDiffMul.toIsManifold)
    𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule) ∞

/-- Smooth Lie group instance on `TauCeti.SU2`. -/
theorem su2LieGroup :
    let _ := su2ChartedSpace
    LieGroup 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule) ∞ SU2 := by
  let _ := su2ChartedSpace
  exact su2ContMulEquivGL.lieGroup_pullbackChartedSpace

end SU2Lie

section SU2WeightModelSection

attribute [local instance] su2ChartedSpace su2IsManifold su2LieGroup

private noncomputable def su2AxisHom (a : Fin 3) :
    ContinuousMonoidHom (Multiplicative ℝ) TauCeti.SU2 where
  toFun t := match a with
    | 0 => _root_.SU2.rotX (-t.toAdd)
    | 1 => _root_.SU2.rotY (-t.toAdd)
    | 2 => _root_.SU2.rotZ (-t.toAdd)
  map_one' := by
    fin_cases a <;>
      simp [_root_.SU2.rotX_zero, _root_.SU2.rotY_zero, _root_.SU2.rotZ_zero]
  map_mul' s t := by
    fin_cases a
    · simp only [toAdd_mul, neg_add, _root_.SU2.rotX_add]
    · simp only [toAdd_mul, neg_add, _root_.SU2.rotY_add]
    · simp only [toAdd_mul, neg_add, _root_.SU2.rotZ_add]
  continuous_toFun := by
    fin_cases a
    · exact _root_.SU2.continuous_rotX.comp continuous_toAdd.neg
    · exact _root_.SU2.continuous_rotY.comp continuous_toAdd.neg
    · exact _root_.SU2.continuous_rotZ.comp continuous_toAdd.neg

/-- Canonical coordinate left-invariant vector fields `D_1, D_2, D_3` on `SU(2) \cong \mathbb{S}^3`
generating the Pauli one-parameter subgroups `t ↦ exp(t \cdot (i\sigma_a/2))`. -/
noncomputable def su2D (a : Fin 3) :
    LeftInvariantDerivation 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule) TauCeti.SU2 :=
  (oneParameterSubgroupEquiv
    (I := 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule)) (G := TauCeti.SU2)).symm (su2AxisHom a)

/-- Real left-invariant vector field `Y = \alpha_1 D_1 + \alpha_2 D_2 + \alpha_3 D_3` on
`SU(2) \cong \mathbb{S}^3`. -/
noncomputable def su2LieVectorField (α : Fin 3 → ℝ) :
    LeftInvariantDerivation 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule) TauCeti.SU2 :=
  ∑ a : Fin 3, α a • su2D a

private theorem lieExp_smul_su2D (a : Fin 3) (t : ℝ) :
    lieExp (I := 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule)) (t • su2D a) =
      su2AxisHom a (Multiplicative.ofAdd t) := by
  have h := DFunLike.congr_fun
    ((oneParameterSubgroupEquiv
      (I := 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule)) (G := TauCeti.SU2)).apply_symm_apply
      (su2AxisHom a)) (Multiplicative.ofAdd t)
  simpa only [su2D, oneParameterSubgroupEquiv_apply, oneParameterSubgroup_apply] using h

private noncomputable def bombieriScale (d : ℕ) (k : Fin (d + 1)) : ℝ :=
  Real.sqrt (Nat.choose d k : ℝ)

private theorem bombieriScale_pos (d : ℕ) (k : Fin (d + 1)) : 0 < bombieriScale d k :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))

private noncomputable def su2WeightLinEquiv (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) where
  toFun v := (WithLp.equiv 2 (Fin (d + 1) → ℂ)).symm
    fun k => ((bombieriScale d k)⁻¹ : ℂ) * v (Fin.rev k)
  invFun v := (WithLp.equiv 2 (Fin (d + 1) → ℂ)).symm
    fun i => (bombieriScale d (Fin.rev i) : ℂ) * v (Fin.rev i)
  map_add' u v := by ext k; simp [mul_add]
  map_smul' c v := by ext k; simp; ring
  left_inv v := by
    ext i
    have hb : (bombieriScale d (Fin.rev i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (bombieriScale_pos d (Fin.rev i)).ne'
    simp [hb]
  right_inv v := by
    ext k
    have hb : (bombieriScale d k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (bombieriScale_pos d k).ne'
    simp [hb]

/-- Continuous linear automorphism conjugating `TauCeti.SU2.symPowerModel d` into the
Bombieri-normalized unitary weight basis. -/
noncomputable def su2WeightEquiv (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) ≃L[ℂ] EuclideanSpace ℂ (Fin (d + 1)) where
  toLinearEquiv := su2WeightLinEquiv d
  continuous_toFun := (su2WeightLinEquiv d).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (su2WeightLinEquiv d).symm.toLinearMap.continuous_of_finiteDimensional

private theorem su2WeightEquiv_symm_single (d : ℕ) (k : Fin (d + 1)) :
    (su2WeightEquiv d).symm (EuclideanSpace.single k 1) =
      (bombieriScale d k : ℂ) • EuclideanSpace.single (Fin.rev k) 1 := by
  ext i
  change (bombieriScale d (Fin.rev i) : ℂ) *
      ((EuclideanSpace.single k (1 : ℂ)) (Fin.rev i)) =
    (bombieriScale d k : ℂ) * ((EuclideanSpace.single (Fin.rev k) (1 : ℂ)) i)
  simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hik : i = Fin.rev k
  · subst hik; simp [Fin.rev_rev]
  · have hki : Fin.rev i ≠ k := fun h => hik (by rw [← h, Fin.rev_rev])
    simp [hik, hki]

/-- Bombieri-normalized representation of `SU(2)` on `EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def su2WeightRep (d : ℕ) :
    ContRepresentation ℂ TauCeti.SU2 (EuclideanSpace ℂ (Fin (d + 1))) :=
  ContinuousLinearEquiv.congr (su2WeightEquiv d) (TauCeti.SU2.symPowerModel d)

theorem continuous_su2WeightRep (d : ℕ) : Continuous (su2WeightRep d) :=
  ContinuousLinearEquiv.continuous_congr _ (TauCeti.SU2.continuous_symPowerModel d)

theorem isIrreducible_su2WeightRep (d : ℕ) :
    Representation.IsIrreducible (su2WeightRep d).toRepresentation :=
  ContinuousLinearEquiv.isIrreducible_congr _ (TauCeti.SU2.isIrreducible_symPowerModel d)

private def weightBasisFn (d : ℕ) (k : Fin (d + 1)) : Fin d → Fin 2 :=
  fun m => if (m : ℕ) < d - (k : ℕ) then 0 else 1

private theorem sym_ofFn_weightBasisFn (d : ℕ) (k : Fin (d + 1)) :
    Sym.ofFn (weightBasisFn d k) = (TauCeti.symFinTwoEquiv d).symm (Fin.rev k) := by
  apply (TauCeti.symFinTwoEquiv d).injective
  ext
  rw [Equiv.apply_symm_apply, TauCeti.coe_symFinTwoEquiv_apply, Fin.val_rev,
    Sym.count_coe_ofFn]
  have hlt : ∀ m : Fin d, ((weightBasisFn d k m = 0) ↔ (m : ℕ) < d - (k : ℕ)) := by
    intro m; simp only [weightBasisFn]; split_ifs with h <;> simp [h]
  simp_rw [hlt]
  rw [show (Finset.univ.filter fun m : Fin d => (m : ℕ) < d - (k : ℕ)).card =
      (Finset.Iio (⟨d - (k : ℕ), by omega⟩ : Fin (d + 1))).card from ?_]
  · simp [Fin.card_Iio]
  · refine Finset.card_bij (fun m _ => ⟨m, by omega⟩) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simpa [Fin.lt_def] using hm
    · intro m₁ _ m₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) h)
    · intro x hx
      simp only [Finset.mem_Iio, Fin.lt_def] at hx
      exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩

private theorem su2WeightRep_single_apply (d : ℕ) (g : TauCeti.SU2) (j k : Fin (d + 1)) :
    (su2WeightRep d g (EuclideanSpace.single k 1)) j =
      ((bombieriScale d k / bombieriScale d j : ℝ) : ℂ) *
        ∑ p ∈ (Finset.univ : Finset (Fin d → Fin 2)).filter
            (fun p => Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm (Fin.rev j)),
          ∏ m : Fin d, (g : Matrix (Fin 2) (Fin 2) ℂ) (p m) (weightBasisFn d k m) := by
  rw [su2WeightRep, ContinuousLinearEquiv.congr_apply, su2WeightEquiv_symm_single,
    map_smul, TauCeti.SU2.symPowerModel_apply, map_smul]
  have hwt_step : ∀ v : EuclideanSpace ℂ (Fin (d + 1)),
      su2WeightEquiv d v j = ((bombieriScale d j)⁻¹ : ℂ) * v (Fin.rev j) := fun _ => rfl
  change (bombieriScale d k : ℂ) *
      (su2WeightEquiv d (TauCeti.SU2.weightEquiv d
        (TauCeti.SU2.symPower d g
          ((TauCeti.SU2.weightEquiv d).symm (EuclideanSpace.single (Fin.rev k) 1))))) j = _
  rw [hwt_step, TauCeti.SU2.weightEquiv_symm_single]
  have hwt_k : TauCeti.SU2.weightBasis d (Fin.rev k) =
      ⨂ₛ[ℂ] m : Fin d, Pi.basisFun ℂ (Fin 2) (weightBasisFn d k m) := by
    rw [TauCeti.SU2.weightBasis_apply, ← sym_ofFn_weightBasisFn,
      Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
  rw [hwt_k, TauCeti.SU2.symPower_apply_tprod]
  have hcoord :
      (TauCeti.SU2.weightEquiv d
        (⨂ₛ[ℂ] m : Fin d,
          (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.basisFun ℂ (Fin 2) (weightBasisFn d k m)))
          (Fin.rev j) =
        ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).repr
          (⨂ₛ[ℂ] m : Fin d,
            (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.basisFun ℂ (Fin 2) (weightBasisFn d k m))
          ((TauCeti.symFinTwoEquiv d).symm (Fin.rev j)) := by
    let y := ⨂ₛ[ℂ] m : Fin d,
      (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.basisFun ℂ (Fin 2) (weightBasisFn d k m)
    change (TauCeti.SU2.weightEquiv d y) (Fin.rev j) = _
    conv_lhs => rw [← (TauCeti.SU2.weightBasis d).sum_repr y]
    rw [map_sum]
    simp_rw [map_smul, TauCeti.SU2.weightEquiv_weightBasis]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hwb : TauCeti.SU2.weightBasis d =
        ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).reindex (TauCeti.symFinTwoEquiv d) :=
      DFunLike.coe_injective (funext fun i =>
        (TauCeti.SU2.weightBasis_apply d i).trans (Module.Basis.reindex_apply _ _ _).symm)
    rw [hwb, Module.Basis.repr_reindex_apply]
  rw [hcoord, Module.Basis.symmetricPower_repr_tprod_apply]
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [show (Set.toFinite {p : Fin d → Fin 2 |
        Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm (Fin.rev j)}).toFinset =
      (Finset.univ : Finset (Fin d → Fin 2)).filter fun p =>
        Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm (Fin.rev j) by
    ext p; simp]
  rw [show ((bombieriScale d k / bombieriScale d j : ℝ) : ℂ) =
      (bombieriScale d k : ℂ) * ((bombieriScale d j)⁻¹ : ℂ) by push_cast; rw [div_eq_mul_inv]]
  ring_nf

private theorem choose_ratio_eq_sqrt (d n : ℕ) (hn : n < d) :
    Real.sqrt (Nat.choose d (n + 1) : ℝ) / Real.sqrt (Nat.choose d n : ℝ) * ((n : ℝ) + 1) =
      Real.sqrt (((d : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) := by
  have h1 : (Nat.choose d (n + 1) : ℝ) * ((n : ℝ) + 1) =
      (Nat.choose d n : ℝ) * ((d : ℝ) - (n : ℝ)) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq d n)
    push_cast [hn.le] at hnat
    linarith
  have hc0 : 0 < (Nat.choose d n : ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have hdn : 0 < (d : ℝ) - (n : ℝ) := by
    have : (n : ℝ) < d := by exact_mod_cast hn
    linarith
  conv_lhs =>
    rw [← Real.sqrt_div (Nat.cast_nonneg _), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n + 1),
      ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff hc0.ne']
  linear_combination ((n : ℝ) + 1) * h1

private theorem choose_ratio_symm_eq_sqrt (d n : ℕ) (hn : n < d) :
    Real.sqrt (Nat.choose d n : ℝ) / Real.sqrt (Nat.choose d (n + 1) : ℝ) *
        ((d : ℝ) - (n : ℝ)) =
      Real.sqrt (((d : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) := by
  have h1 : (Nat.choose d (n + 1) : ℝ) * ((n : ℝ) + 1) =
      (Nat.choose d n : ℝ) * ((d : ℝ) - (n : ℝ)) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq d n)
    push_cast [hn.le] at hnat
    linarith
  have hc1 : 0 < (Nat.choose d (n + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hdn : 0 ≤ (d : ℝ) - (n : ℝ) := by
    have : (n : ℝ) ≤ d := by exact_mod_cast hn.le
    linarith
  conv_lhs =>
    rw [← Real.sqrt_div (Nat.cast_nonneg _), ← Real.sqrt_sq hdn, ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff hc1.ne']
  linear_combination -(((d : ℝ) - (n : ℝ)) * h1)

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s has ih =>
    have ha : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := ha.mul hs
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t; exact Finset.prod_insert has
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert has, Finset.erase_insert has]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => has (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [has])]
    ring

private theorem hasDerivAt_su2WeightRep_curve (d : ℕ)
    (M : ℝ → TauCeti.SU2) (hM0 : M 0 = 1) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hMA : ∀ r c : Fin 2,
      HasDerivAt (fun t : ℝ => (M t : Matrix (Fin 2) (Fin 2) ℂ) r c) (A r c) 0)
    (j k : Fin (d + 1)) :
    let B : ℂ :=
      if (j : ℕ) = (k : ℕ) then
        ((d : ℂ) - (k : ℂ)) * A 0 0 + (k : ℂ) * A 1 1
      else if (k : ℕ) = (j : ℕ) + 1 then
        (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ) * A 0 1
      else if (j : ℕ) = (k : ℕ) + 1 then
        (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ) * A 1 0
      else 0
    HasDerivAt (fun t : ℝ => (su2WeightRep d (M t) (EuclideanSpace.single k 1)) j) B 0 := by
  intro B
  let f := weightBasisFn d k
  let S_j : Finset (Fin d → Fin 2) :=
    Finset.univ.filter fun p => Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm (Fin.rev j)
  have hf0_card : (Finset.univ.filter fun m : Fin d => f m = 0).card = d - (k : ℕ) := by
    have hmem : ∀ m : Fin d, (f m = 0 ↔ (m : ℕ) < d - (k : ℕ)) := fun m => by
      simp only [f, weightBasisFn]; split_ifs with h <;> simp [h]
    simp_rw [hmem]
    rw [show (Finset.univ.filter fun m : Fin d => (m : ℕ) < d - (k : ℕ)).card =
        (Finset.Iio (⟨d - (k : ℕ), by omega⟩ : Fin (d + 1))).card from ?_]
    · simp [Fin.card_Iio]
    · refine Finset.card_bij (fun m _ => ⟨m, by omega⟩) ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        simpa [Fin.lt_def] using hm
      · intro m₁ _ m₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) h)
      · intro x hx; simp only [Finset.mem_Iio, Fin.lt_def] at hx
        exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩
  have hf1_card : (Finset.univ.filter fun m : Fin d => f m = 1).card = (k : ℕ) := by
    have hsplit : (Finset.univ.filter fun m : Fin d => f m = 0).card +
        (Finset.univ.filter fun m : Fin d => f m = 1).card = d := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_fin d; ext m
        rcases (by omega : f m = 0 ∨ f m = 1) with h | h <;> simp [h]
      · exact Finset.disjoint_filter.mpr fun m _ h0 h1 => absurd (h0.symm.trans h1) (by decide)
    omega
  have hprod : ∀ p ∈ S_j, HasDerivAt
      (fun t : ℝ => ∏ m : Fin d, (M t : Matrix (Fin 2) (Fin 2) ℂ) (p m) (f m))
      (∑ m : Fin d, A (p m) (f m) *
        if ∀ m' : Fin d, m' ≠ m → p m' = f m' then (1 : ℂ) else 0) 0 := by
    intro p _
    have h0 := hasDerivAt_finset_prod (Finset.univ : Finset (Fin d))
      (fun m (t : ℝ) => (M t : Matrix (Fin 2) (Fin 2) ℂ) (p m) (f m))
      (fun m => A (p m) (f m)) (0 : ℝ) (fun m _ => hMA (p m) (f m))
    convert h0 using 2 with m
    have hm0 : (M 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp [hM0]
    simp_rw [hm0, Matrix.one_apply]
    split_ifs with h
    · rw [mul_one]
      conv_lhs => rw [← mul_one (A (p m) (f m))]
      congr 1
      exact (Finset.prod_eq_one fun m' hm' =>
        ite_eq_left_of_eq_true _ _ (eq_true (h m' (Finset.mem_erase.mp hm').1))).symm
    · push Not at h
      obtain ⟨m', hm'_ne, hm'_diff⟩ := h
      rw [mul_zero]
      symm
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hm'_ne, Finset.mem_univ _⟩)
        (ite_eq_right_of_eq_false _ _ (eq_false hm'_diff)))
  have hsc : HasDerivAt
      (fun t : ℝ => ((bombieriScale d k / bombieriScale d j : ℝ) : ℂ) *
        ∑ p ∈ S_j, ∏ m : Fin d, (M t : Matrix (Fin 2) (Fin 2) ℂ) (p m) (f m))
      (((bombieriScale d k / bombieriScale d j : ℝ) : ℂ) *
        ∑ p ∈ S_j, ∑ m : Fin d, A (p m) (f m) *
          if ∀ m' : Fin d, m' ≠ m → p m' = f m' then (1 : ℂ) else 0) 0 := by
    have hs := HasDerivAt.sum fun p hp => hprod p hp
    have hsum_fun : (∑ p ∈ S_j, fun t : ℝ =>
        ∏ m : Fin d, (M t : Matrix (Fin 2) (Fin 2) ℂ) (p m) (f m)) =
        fun t : ℝ => ∑ p ∈ S_j,
          ∏ m : Fin d, (M t : Matrix (Fin 2) (Fin 2) ℂ) (p m) (f m) := by
      funext t; simp [Finset.sum_apply]
    rw [hsum_fun] at hs
    exact hs.const_mul ((bombieriScale d k / bombieriScale d j : ℝ) : ℂ)
  have hfun_eq : (fun t : ℝ => (su2WeightRep d (M t) (EuclideanSpace.single k 1)) j) =
      fun t => ((bombieriScale d k / bombieriScale d j : ℝ) : ℂ) *
        ∑ p ∈ S_j, ∏ m : Fin d, (M t : Matrix (Fin 2) (Fin 2) ℂ) (p m) (f m) := by
    funext t; exact su2WeightRep_single_apply d (M t) j k
  rw [← hfun_eq] at hsc
  convert hsc using 1
  have hp_iff : ∀ p : Fin d → Fin 2,
      p ∈ S_j ↔ (Finset.univ.filter fun m : Fin d => p m = 0).card = d - (j : ℕ) := by
    intro p; simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj_sub : d + 1 - ((j : ℕ) + 1) = d - (j : ℕ) := by omega
    constructor
    · intro h
      have h' := congrArg (fun s => (TauCeti.symFinTwoEquiv d s : ℕ)) h
      rw [Equiv.apply_symm_apply, Fin.val_rev, TauCeti.coe_symFinTwoEquiv_apply,
        Sym.count_coe_ofFn, hj_sub] at h'
      exact h'
    · intro h; apply (TauCeti.symFinTwoEquiv d).injective; ext
      rw [Equiv.apply_symm_apply, Fin.val_rev, TauCeti.coe_symFinTwoEquiv_apply,
        Sym.count_coe_ofFn, hj_sub]
      exact h
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin d,
      (∑ p ∈ S_j, A (p m) (f m) *
        if ∀ m' : Fin d, m' ≠ m → p m' = f m' then (1 : ℂ) else 0) =
      (if Function.update f m 0 ∈ S_j then A 0 (f m) else 0) +
      (if Function.update f m 1 ∈ S_j then A 1 (f m) else 0) := by
    intro m
    have hsplit : ∀ p ∈ S_j,
        (A (p m) (f m) * if ∀ m' : Fin d, m' ≠ m → p m' = f m' then (1 : ℂ) else 0) =
        (if p = Function.update f m 0 then A 0 (f m) else 0) +
        (if p = Function.update f m 1 then A 1 (f m) else 0) := by
      intro p _
      by_cases hall : ∀ m' : Fin d, m' ≠ m → p m' = f m'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), mul_one]
        rcases (by omega : p m = 0 ∨ p m = 1) with hpm | hpm
        · have hp0 : p = Function.update f m 0 := by
            ext m'; by_cases hm : m' = m
            · subst hm; simp [hpm]
            · rw [Function.update_of_ne hm, hall m' hm]
          have hp01 : Function.update f m 0 ≠ Function.update f m 1 := fun h => by
            have := congrFun h m; simp at this
          rw [ite_eq_left_of_eq_true _ _ (eq_true hp0),
            ite_eq_right_of_eq_false _ _ (eq_false fun h => hp01 (hp0.symm.trans h)),
            hpm, add_zero]
        · have hp1 : p = Function.update f m 1 := by
            ext m'; by_cases hm : m' = m
            · subst hm; simp [hpm]
            · rw [Function.update_of_ne hm, hall m' hm]
          have hp10 : Function.update f m 1 ≠ Function.update f m 0 := fun h => by
            have := congrFun h m; simp at this
          rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hp10 (hp1.symm.trans h)),
            ite_eq_left_of_eq_true _ _ (eq_true hp1), hpm, zero_add]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), mul_zero]
        push Not at hall; obtain ⟨m', hm', hne⟩ := hall
        have hn0 : p ≠ Function.update f m 0 := fun h =>
          hne (by rw [h, Function.update_of_ne hm'])
        have hn1 : p ≠ Function.update f m 1 := fun h =>
          hne (by rw [h, Function.update_of_ne hm'])
        simp [hn0, hn1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
  simp_rw [hinner]
  have hq0_mem : ∀ m : Fin d, Function.update f m 0 ∈ S_j ↔
      (f m = 0 → (j : ℕ) = (k : ℕ)) ∧ (f m = 1 → (k : ℕ) = (j : ℕ) + 1) := by
    intro m; rw [hp_iff]
    rcases (by omega : f m = 0 ∨ f m = 1) with hfm | hfm
    · have hupd : Function.update f m 0 = f := by
        ext m'; by_cases hm : m' = m <;> simp [hm, hfm, Function.update_of_ne]
      rw [hupd, hf0_card]; simp [hfm]; omega
    · have hfilt : (Finset.univ.filter fun m' : Fin d => Function.update f m 0 m' = 0) =
          insert m (Finset.univ.filter fun m' : Fin d => f m' = 0) := by
        ext m'; by_cases hm : m' = m <;> simp [hm, Function.update_of_ne]
      have hm_not : m ∉ Finset.univ.filter (fun m' : Fin d => f m' = 0) := by simp [hfm]
      rw [hfilt, Finset.card_insert_of_notMem hm_not, hf0_card]; simp [hfm]; omega
  have hq1_mem : ∀ m : Fin d, Function.update f m 1 ∈ S_j ↔
      (f m = 1 → (j : ℕ) = (k : ℕ)) ∧ (f m = 0 → (j : ℕ) = (k : ℕ) + 1) := by
    intro m; rw [hp_iff]
    rcases (by omega : f m = 0 ∨ f m = 1) with hfm | hfm
    · have hpos : 0 < d - (k : ℕ) := by
        rw [← hf0_card]; exact Finset.card_pos.mpr ⟨m, by simp [hfm]⟩
      have hfilt : (Finset.univ.filter fun m' : Fin d => Function.update f m 1 m' = 0) =
          (Finset.univ.filter fun m' : Fin d => f m' = 0).erase m := by
        ext m'; by_cases hm : m' = m <;> simp [hm, Function.update_of_ne]
      have hm_mem : m ∈ Finset.univ.filter (fun m' : Fin d => f m' = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hfm⟩
      rw [hfilt, Finset.card_erase_of_mem hm_mem, hf0_card]
      simp [hfm]; omega
    · have hupd : Function.update f m 1 = f := by
        ext m'; by_cases hm : m' = m <;> simp [hm, hfm, Function.update_of_ne]
      rw [hupd, hf0_card]; simp [hfm]; omega
  have hsum_const : ∀ (P : Fin d → Prop) [DecidablePred P] (c : ℂ),
      (∑ m : Fin d, if P m then c else 0) = ((Finset.univ.filter P).card : ℂ) * c := by
    intro P _ c; simp [Finset.sum_ite]
  dsimp only [B]
  by_cases hjk : (j : ℕ) = (k : ℕ)
  · simp only [hjk, ↓reduceIte]; obtain rfl : j = k := Fin.ext hjk
    have hm_eq : ∀ m : Fin d,
        (if Function.update f m 0 ∈ S_j then A 0 (f m) else 0) +
        (if Function.update f m 1 ∈ S_j then A 1 (f m) else 0) =
        (if f m = 0 then A 0 0 else 0) + (if f m = 1 then A 1 1 else 0) := by
      intro m; simp_rw [hq0_mem, hq1_mem]
      rcases (by omega : f m = 0 ∨ f m = 1) with hfm | hfm <;> simp [hfm]
    simp_rw [hm_eq]
    rw [Finset.sum_add_distrib, hsum_const, hsum_const, hf0_card, hf1_card,
      Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt), div_self (bombieriScale_pos d j).ne',
      Complex.ofReal_one, one_mul]
  · simp only [hjk, ↓reduceIte]
    by_cases hkj1 : (k : ℕ) = (j : ℕ) + 1
    · simp only [hkj1, ↓reduceIte]
      have hm_eq : ∀ m : Fin d,
          (if Function.update f m 0 ∈ S_j then A 0 (f m) else 0) +
          (if Function.update f m 1 ∈ S_j then A 1 (f m) else 0) =
          if f m = 1 then A 0 1 else 0 := by
        intro m; simp_rw [hq0_mem, hq1_mem]
        rcases (by omega : f m = 0 ∨ f m = 1) with hfm | hfm <;> simp [hfm, hkj1]; omega
      simp_rw [hm_eq]
      rw [hsum_const, hf1_card, hkj1]
      have hnorm : bombieriScale d k / bombieriScale d j * (((j : ℕ) + 1 : ℕ) : ℝ) =
          Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) := by
        simp only [bombieriScale, hkj1]; push_cast; exact choose_ratio_eq_sqrt d j (by omega)
      symm
      calc ((bombieriScale d k / bombieriScale d j : ℝ) : ℂ) *
              ((((j : ℕ) + 1 : ℕ) : ℂ) * A 0 1)
          = (((bombieriScale d k / bombieriScale d j *
              (((j : ℕ) + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * A 0 1 := by push_cast; ring
        _ = (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ) * A 0 1 := by rw [hnorm]
    · simp only [hkj1, ↓reduceIte]
      by_cases hjk1 : (j : ℕ) = (k : ℕ) + 1
      · simp only [hjk1, ↓reduceIte]
        have hm_eq : ∀ m : Fin d,
            (if Function.update f m 0 ∈ S_j then A 0 (f m) else 0) +
            (if Function.update f m 1 ∈ S_j then A 1 (f m) else 0) =
            if f m = 0 then A 1 0 else 0 := by
          intro m; simp_rw [hq0_mem, hq1_mem]
          rcases (by omega : f m = 0 ∨ f m = 1) with hfm | hfm <;> simp [hfm, hjk1]; omega
        simp_rw [hm_eq]
        rw [hsum_const, hf0_card]
        have hk_le : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hnorm : bombieriScale d k / bombieriScale d j * ((d - (k : ℕ) : ℕ) : ℝ) =
            Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) := by
          simp only [bombieriScale, hjk1]; rw [Nat.cast_sub hk_le]
          exact choose_ratio_symm_eq_sqrt d k (by omega)
        symm
        calc ((bombieriScale d k / bombieriScale d j : ℝ) : ℂ) *
                (((d - (k : ℕ) : ℕ) : ℂ) * A 1 0)
            = (((bombieriScale d k / bombieriScale d j *
                ((d - (k : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ) * A 1 0 := by push_cast; ring
          _ = (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ) * A 1 0 := by rw [hnorm]
      · simp only [hjk1, ↓reduceIte]
        have hm_eq : ∀ m : Fin d,
            (if Function.update f m 0 ∈ S_j then A 0 (f m) else 0) +
            (if Function.update f m 1 ∈ S_j then A 1 (f m) else 0) = 0 := by
          intro m; simp_rw [hq0_mem, hq1_mem]
          rcases (by omega : f m = 0 ∨ f m = 1) with hfm | hfm <;> simp [hfm, hjk, hkj1, hjk1]
        simp_rw [hm_eq, Finset.sum_const_zero, mul_zero]

private theorem hasDerivAt_su2AxisHom_entry (a : Fin 3) (r c : Fin 2) :
    HasDerivAt
      (fun t : ℝ => (su2AxisHom a (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℂ) r c)
      (((Complex.I / 2 : ℂ) • TauCeti.pauli (Pi.single a 1)) r c) 0 := by
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos ((-t) / 2) : ℂ)) 0 0 := by
    convert ((Real.hasDerivAt_cos ((-0 : ℝ) / 2)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).neg.div_const 2)).ofReal_comp using 1 <;> simp
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin ((-t) / 2) : ℂ)) (-(1 / 2 : ℂ)) 0 := by
    convert ((Real.hasDerivAt_sin ((-0 : ℝ) / 2)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).neg.div_const 2)).ofReal_comp using 1
    · simp
    · simp; norm_num
  fin_cases a
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    have hx : ∀ t : ℝ, (su2AxisHom 0 (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℂ) =
        ![![(Real.cos ((-t) / 2) : ℂ), -(Complex.I * (Real.sin ((-t) / 2) : ℂ))],
          ![-(Complex.I * (Real.sin ((-t) / 2) : ℂ)), (Real.cos ((-t) / 2) : ℂ)]] := by
      intro t
      change (_root_.SU2.rotX (-t) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [_root_.SU2.coe_rotX]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hxf :
        (fun t : ℝ => (su2AxisHom 0 (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℂ) r c) =
        fun t : ℝ => (![![(Real.cos ((-t) / 2) : ℂ), -(Complex.I * (Real.sin ((-t) / 2) : ℂ))],
          ![-(Complex.I * (Real.sin ((-t) / 2) : ℂ)), (Real.cos ((-t) / 2) : ℂ)]]) r c :=
      funext fun t => by rw [hx t]
    rw [hxf]
    fin_cases r <;> fin_cases c <;> dsimp only
    · simpa [TauCeti.pauli_apply, Fin.isValue] using hcos
    · convert (hsin.const_mul (-Complex.I)) using 1
      · funext t; simp
      · simp [TauCeti.pauli_apply, Fin.isValue]; ring
    · convert (hsin.const_mul (-Complex.I)) using 1
      · funext t; simp
      · simp [TauCeti.pauli_apply, Fin.isValue]; ring
    · simpa [TauCeti.pauli_apply, Fin.isValue] using hcos
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
    have hy : ∀ t : ℝ, (su2AxisHom 1 (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℂ) =
        ![![(Real.cos ((-t) / 2) : ℂ), -(Real.sin ((-t) / 2) : ℂ)],
          ![(Real.sin ((-t) / 2) : ℂ), (Real.cos ((-t) / 2) : ℂ)]] := by
      intro t
      change (_root_.SU2.rotY (-t) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [_root_.SU2.coe_rotY]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hyf :
        (fun t : ℝ => (su2AxisHom 1 (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℂ) r c) =
        fun t : ℝ => (![![(Real.cos ((-t) / 2) : ℂ), -(Real.sin ((-t) / 2) : ℂ)],
          ![(Real.sin ((-t) / 2) : ℂ), (Real.cos ((-t) / 2) : ℂ)]]) r c :=
      funext fun t => by rw [hy t]
    rw [hyf]
    fin_cases r <;> fin_cases c <;> dsimp only
    · simpa [TauCeti.pauli_apply, Fin.isValue] using hcos
    · convert hsin.neg using 1
      · funext t; simp
      · rw [Matrix.smul_apply, TauCeti.pauli_apply]
        simp [Fin.isValue]; ring_nf; simp [Complex.I_sq]; norm_num
    · convert hsin using 1
      · funext t; simp
      · rw [Matrix.smul_apply, TauCeti.pauli_apply]
        simp [Fin.isValue]; ring_nf; simp [Complex.I_sq]; norm_num
    · simpa [TauCeti.pauli_apply, Fin.isValue] using hcos
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
    have hz : ∀ t : ℝ, (su2AxisHom 2 (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp ((t : ℂ) * Complex.I / 2),
          Complex.exp (-((t : ℂ) * Complex.I / 2))] := by
      intro t
      change (_root_.SU2.rotZ (-t) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [_root_.SU2.coe_rotZ]
      ext i j; fin_cases i <;> fin_cases j <;> dsimp only
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Complex.ofReal_neg, neg_mul,
          Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
        congr 1; ring
      · simp [Fin.isValue]
      · simp [Fin.isValue]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Complex.ofReal_neg, neg_mul,
          Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        congr 1; ring
    have hzf :
        (fun t : ℝ => (su2AxisHom 2 (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℂ) r c) =
        fun t : ℝ => Matrix.diagonal ![Complex.exp ((t : ℂ) * Complex.I / 2),
          Complex.exp (-((t : ℂ) * Complex.I / 2))] r c :=
      funext fun t => by rw [hz t]
    rw [hzf]
    fin_cases r <;> fin_cases c <;> dsimp only
    · rw [Matrix.smul_apply, TauCeti.pauli_apply, smul_eq_mul,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
      have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I / 2) (Complex.I / 2) 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).div_const 2
      convert hd.cexp using 1
      · funext t; simp
      · simp [Fin.isValue]
    · simpa [TauCeti.pauli_apply, Fin.isValue] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [TauCeti.pauli_apply, Fin.isValue] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · rw [Matrix.smul_apply, TauCeti.pauli_apply, smul_eq_mul,
        show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      have hd : HasDerivAt (fun t : ℝ => -((t : ℂ) * Complex.I / 2)) (-(Complex.I / 2)) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).div_const 2).neg
          using 1
        · rfl
        · simp
      convert hd.cexp using 1
      · funext t; simp
      · simp [Fin.isValue]

/-- Explicit tridiagonal matrix formula for the `SU(2)` directional symbol. -/
noncomputable def su2RawSymbol (α : Fin 3 → ℝ) (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  let αStar : ℂ := (Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2
  Matrix.of fun j k =>
    if (j : ℕ) = (k : ℕ) then
      Complex.I * (α 2 : ℂ) * (((d : ℂ) - 2 * (j : ℂ)) / 2)
    else if (k : ℕ) = (j : ℕ) + 1 then
      -star αStar * (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ)
    else if (j : ℕ) = (k : ℕ) + 1 then
      αStar * (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ)
    else 0

/-- Definitional unfolding of `su2RawSymbol`. -/
theorem su2RawSymbol_def (α : Fin 3 → ℝ) (d : ℕ) :
    su2RawSymbol α d =
      let αStar : ℂ := (Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2
      Matrix.of fun j k : Fin (d + 1) =>
        if (j : ℕ) = (k : ℕ) then
          Complex.I * (α 2 : ℂ) * (((d : ℂ) - 2 * (j : ℂ)) / 2)
        else if (k : ℕ) = (j : ℕ) + 1 then
          -star αStar * (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ)
        else if (j : ℕ) = (k : ℕ) + 1 then
          αStar * (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ)
        else 0 := by
  unfold su2RawSymbol
  rfl

theorem su2RawSymbol_conjTranspose (α : Fin 3 → ℝ) (d : ℕ) :
    (su2RawSymbol α d)ᴴ = -su2RawSymbol α d := by
  ext j k
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, su2RawSymbol, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · simp [h1]
  · simp
  · simp
  · simp

private theorem hasDerivAt_su2WeightRep_axis (d : ℕ) (a : Fin 3)
    (v : EuclideanSpace ℂ (Fin (d + 1))) :
    HasDerivAt
      (fun t : ℝ => su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t)) v)
      (Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d) v) 0 := by
  have hbasis : ∀ k : Fin (d + 1),
      HasDerivAt
        (fun t : ℝ => su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t))
          (EuclideanSpace.single k 1))
        (Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d)
          (EuclideanSpace.single k 1)) 0 := by
    intro k
    have hcomp : ∀ j : Fin (d + 1),
        HasDerivAt
          (fun t : ℝ => (su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t))
            (EuclideanSpace.single k 1)) j)
          ((Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d)
            (EuclideanSpace.single k 1)) j) 0 := by
      intro j
      have hd := hasDerivAt_su2WeightRep_curve d
        (fun t => su2AxisHom a (Multiplicative.ofAdd t))
        (map_one (su2AxisHom a))
        ((Complex.I / 2 : ℂ) • TauCeti.pauli (Pi.single a 1))
        (hasDerivAt_su2AxisHom_entry a) j k
      convert hd using 1
      rw [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, EuclideanSpace.single,
        PiLp.ofLp_single, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      by_cases h1 : (j : ℕ) = (k : ℕ)
      · dsimp only [su2RawSymbol]
        simp only [Matrix.of_apply, h1, ↓reduceIte]
        fin_cases a <;> (dsimp only; simp [TauCeti.pauli_apply])
        ring
      · by_cases h2 : (k : ℕ) = (j : ℕ) + 1
        · dsimp only [su2RawSymbol]
          simp only [Matrix.of_apply, h2, ↓reduceIte]
          fin_cases a <;> (dsimp only; simp [TauCeti.pauli_apply])
          · ring
          · ring_nf; rw [Complex.I_sq]; ring
        · by_cases h3 : (j : ℕ) = (k : ℕ) + 1
          · dsimp only [su2RawSymbol]
            simp only [Matrix.of_apply, h3, ↓reduceIte,
              show (k : ℕ) ≠ (k : ℕ) + 1 + 1 by omega]
            fin_cases a <;> (dsimp only; simp [TauCeti.pauli_apply])
            · ring
            · ring_nf; rw [Complex.I_sq]; ring
          · dsimp only [su2RawSymbol]
            simp only [Matrix.of_apply, h1, h2, h3, ↓reduceIte]
    have hfun : (fun t : ℝ => su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t))
        (EuclideanSpace.single k 1)) =
        fun t => ∑ j : Fin (d + 1),
          (su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t))
            (EuclideanSpace.single k 1)) j • EuclideanSpace.single j (1 : ℂ) := by
      funext t; ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hrhs : Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d)
        (EuclideanSpace.single k 1) =
        ∑ j : Fin (d + 1),
          (Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d)
            (EuclideanSpace.single k 1)) j • EuclideanSpace.single j (1 : ℂ) := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hfun, hrhs]
    convert HasDerivAt.sum fun j _ =>
      (hcomp j).smul_const (EuclideanSpace.single j (1 : ℂ)) using 1
    funext t; simp [Finset.sum_apply]
  have hv : v = ∑ k : Fin (d + 1), v k • EuclideanSpace.single k 1 := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfun : (fun t : ℝ => su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t)) v) =
      fun t => ∑ k : Fin (d + 1), v k •
        su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t)) (EuclideanSpace.single k 1) := by
    funext t; conv_lhs => rw [hv]
    simp_rw [map_sum, map_smul]
  rw [hfun]
  nth_rw 2 [hv]
  rw [map_sum]
  simp_rw [map_smul]
  convert HasDerivAt.sum fun k _ => (hbasis k).const_smul (v k) using 1
  funext t; simp [Finset.sum_apply]

private theorem isUnitary_su2WeightRep_axis (d : ℕ) (a : Fin 3) (t : ℝ)
    (v w : EuclideanSpace ℂ (Fin (d + 1))) :
    ⟪su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t)) v,
      su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t)) w⟫_ℂ = ⟪v, w⟫_ℂ := by
  let B : EuclideanSpace ℂ (Fin (d + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
    (Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d)).toContinuousLinearMap
  have hB_skew : ∀ x y : EuclideanSpace ℂ (Fin (d + 1)),
      ⟪B x, y⟫_ℂ + ⟪x, B y⟫_ℂ = 0 := by
    intro x y
    have hspec : ⟪B x, y⟫_ℂ = ⟪x, (Matrix.toEuclideanLin
        ((su2RawSymbol (Pi.single a 1) d)ᴴ)).toContinuousLinearMap y⟫_ℂ := by
      have hadj := LinearMap.ext_iff.mp
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (su2RawSymbol (Pi.single a 1) d)) y
      calc ⟪B x, y⟫_ℂ = ⟪x, LinearMap.adjoint (Matrix.toEuclideanLin
            (su2RawSymbol (Pi.single a 1) d)) y⟫_ℂ := (LinearMap.adjoint_inner_right _ x y).symm
        _ = ⟪x, (Matrix.toEuclideanLin ((su2RawSymbol (Pi.single a 1) d)ᴴ)) y⟫_ℂ := by
            rw [hadj]
    rw [hspec, su2RawSymbol_conjTranspose]
    simp [B]
  let γ : (EuclideanSpace ℂ (Fin (d + 1))) → ℝ → EuclideanSpace ℂ (Fin (d + 1)) :=
    fun u s => su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd s)) u
  have hγ : ∀ u s, HasDerivAt (γ u) (B (γ u s)) s := by
    intro u s
    have hshift : (fun h : ℝ => γ u (s + h)) =
        fun h => su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd h)) (γ u s) := by
      funext h
      simp only [γ, add_comm s h, ofAdd_add, map_mul]
      rfl
    have h0 := hasDerivAt_su2WeightRep_axis d a (γ u s)
    rw [← hshift] at h0
    have hcomp := h0.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    convert hcomp using 1
    · funext r; simp
    · simp only [one_smul]; rfl
  let f : ℝ → ℂ := fun s => ⟪γ v s, γ w s⟫_ℂ
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have hd := (hγ v s).inner ℂ (hγ w s)
    have hzero : ⟪γ v s, B (γ w s)⟫_ℂ + ⟪B (γ v s), γ w s⟫_ℂ = 0 :=
      (add_comm _ _).trans (hB_skew (γ v s) (γ w s))
    rwa [hzero] at hd
  have hconst : f t = f 0 := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  simpa [f, γ] using hconst

theorem isUnitary_su2WeightRep (d : ℕ) :
    ContRepresentation.IsUnitary (su2WeightRep d) := by
  have hinner : ∀ g v w, ⟪su2WeightRep d g v, su2WeightRep d g w⟫_ℂ = ⟪v, w⟫_ℂ := by
    intro g v w
    obtain ⟨α₃, α₂, α₁, rfl⟩ := _root_.SU2.exists_euler_zxz g
    have hZ : ∀ θ u₁ u₂, ⟪su2WeightRep d (_root_.SU2.rotZ θ) u₁,
        su2WeightRep d (_root_.SU2.rotZ θ) u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ := by
      intro θ u₁ u₂
      simpa [su2AxisHom, toAdd_ofAdd, neg_neg] using isUnitary_su2WeightRep_axis d 2 (-θ) u₁ u₂
    have hX : ∀ θ u₁ u₂, ⟪su2WeightRep d (_root_.SU2.rotX θ) u₁,
        su2WeightRep d (_root_.SU2.rotX θ) u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ := by
      intro θ u₁ u₂
      simpa [su2AxisHom, toAdd_ofAdd, neg_neg] using isUnitary_su2WeightRep_axis d 0 (-θ) u₁ u₂
    simp only [map_mul]
    change ⟪su2WeightRep d (_root_.SU2.rotZ α₁)
        (su2WeightRep d (_root_.SU2.rotX α₂) (su2WeightRep d (_root_.SU2.rotZ α₃) v)),
      su2WeightRep d (_root_.SU2.rotZ α₁)
        (su2WeightRep d (_root_.SU2.rotX α₂) (su2WeightRep d (_root_.SU2.rotZ α₃) w))⟫_ℂ = ⟪v, w⟫_ℂ
    rw [hZ, hX, hZ]
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g v
  have h := congrArg Complex.re (hinner g v v)
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Bombieri-normalized unitary irreducible model `su2WeightModel d : IrrepModel ℂ SU2`. -/
@[expose] noncomputable def su2WeightModel (d : ℕ) : TauCeti.IrrepModel ℂ TauCeti.SU2 where
  dim := d + 1
  rep := su2WeightRep d
  continuous_rep := continuous_su2WeightRep d
  isUnitary := isUnitary_su2WeightRep d
  isIrreducible := isIrreducible_su2WeightRep d

@[simp]
theorem su2WeightModel_dim (d : ℕ) : (su2WeightModel d).dim = d + 1 := rfl

/-- Exhaustive unitary skeleton `su2WeightModel : ℕ → IrrepModel ℂ SU2` in the Bombieri-weighted
weight basis. -/
theorem isIrrepSkeleton_su2WeightModel : TauCeti.IsIrrepSkeleton su2WeightModel where
  pairwise_isEmpty_equiv := fun m n hmn =>
    ⟨fun φ => hmn <| (TauCeti.SU2.nonempty_equiv_symPower_iff m n).mp <| by
      have hcongr (d : ℕ) :
          (TauCeti.SU2.symPower d).Equiv (su2WeightModel d).rep.toRepresentation :=
        (TauCeti.SU2.symPowerModelEquiv d).trans
          (Representation.Equiv.mk (su2WeightEquiv d).toLinearEquiv fun g => LinearMap.ext
            fun x => by
              change su2WeightEquiv d (TauCeti.SU2.symPowerModel d g x) =
                su2WeightRep d g (su2WeightEquiv d x)
              rw [su2WeightRep, ContinuousLinearEquiv.congr_apply,
                ContinuousLinearEquiv.symm_apply_apply])
      obtain ⟨φ'⟩ := ContRepresentation.nonempty_equiv_iff.mp ⟨φ⟩
      exact ⟨(hcongr m).trans (φ'.trans (hcongr n).symm)⟩⟩
  exists_congr_eq := fun _ ρ hρ hu hirr => by
    obtain ⟨d, ⟨φ⟩⟩ := TauCeti.SU2.exists_nonempty_equiv_symPower ρ hρ hirr
    have ψd : (TauCeti.SU2.symPower d).Equiv (su2WeightModel d).rep.toRepresentation :=
      (TauCeti.SU2.symPowerModelEquiv d).trans
        (Representation.Equiv.mk (su2WeightEquiv d).toLinearEquiv fun g => LinearMap.ext
          fun x => by
            change su2WeightEquiv d (TauCeti.SU2.symPowerModel d g x) =
              su2WeightRep d g (su2WeightEquiv d x)
            rw [su2WeightRep, ContinuousLinearEquiv.congr_apply,
              ContinuousLinearEquiv.symm_apply_apply])
    obtain ⟨ξ⟩ := ContRepresentation.nonempty_equiv_iff.mpr ⟨φ.symm.trans ψd⟩
    obtain ⟨e, he⟩ := ContRepresentation.exists_linearIsometryEquiv_congr_eq hu
      (su2WeightModel d).isUnitary hirr ξ
    exact ⟨d, e, he⟩

private theorem lieVectorFieldSymbol_su2D (a : Fin 3) (d : ℕ) :
    lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule) su2WeightModel (su2D a) d =
      su2RawSymbol (Pi.single a 1) d := by
  ext j k
  rw [lieVectorFieldSymbol_apply]
  have hderiv :
      infinitesimalRep (su2WeightModel d).rep (su2D a) ((su2WeightModel d).basis k) =
        Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d) ((su2WeightModel d).basis k) := by
    have h1 := hasDerivAt_comp_lieExp_smul_apply (su2WeightModel d).rep
      (su2WeightModel d).continuous_rep (su2D a) ((su2WeightModel d).basis k)
    have h2 : (fun t : ℝ => (su2WeightModel d).rep
        (lieExp (I := 𝓘(ℝ, TauCeti.SU2.lieAlgebra.toSubmodule)) (t • su2D a))
        ((su2WeightModel d).basis k)) =
        fun t : ℝ => su2WeightRep d (su2AxisHom a (Multiplicative.ofAdd t))
          ((su2WeightModel d).basis k) := by
      funext t; rw [lieExp_smul_su2D]; rfl
    rw [h2] at h1
    exact h1.unique (hasDerivAt_su2WeightRep_axis d a ((su2WeightModel d).basis k))
  rw [hderiv, TauCeti.IrrepModel.basis_def]
  change (Matrix.toEuclideanLin (su2RawSymbol (Pi.single a 1) d)
    (EuclideanSpace.basisFun (Fin (d + 1)) ℂ ⟨k.1, k.2⟩)).ofLp ⟨j.1, j.2⟩ = _
  rw [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  simp only [EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, PiLp.ofLp_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Exact evaluation of `lieVectorFieldSymbol` on `su2LieVectorField α` in `su2WeightModel`. -/
theorem lieVectorFieldSymbol_su2LieVectorField (α : Fin 3 → ℝ) (d : ℕ) :
    lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
        su2WeightModel (su2LieVectorField α) d =
      su2RawSymbol α d := by
  unfold su2LieVectorField
  rw [Fin.sum_univ_three, lieVectorFieldSymbol_add, lieVectorFieldSymbol_add,
    lieVectorFieldSymbol_smul, lieVectorFieldSymbol_smul, lieVectorFieldSymbol_smul,
    lieVectorFieldSymbol_su2D, lieVectorFieldSymbol_su2D, lieVectorFieldSymbol_su2D]
  change ((α 0 : ℝ) • su2RawSymbol (Pi.single 0 1) d +
      (α 1 : ℝ) • su2RawSymbol (Pi.single 1 1) d) +
      (α 2 : ℝ) • su2RawSymbol (Pi.single 2 1) d = su2RawSymbol α d
  ext j k
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, su2RawSymbol,
    Matrix.of_apply, Pi.single_apply, Fin.isValue]
  by_cases h1 : (j : ℕ) = (k : ℕ)
  · simp only [h1, ↓reduceIte]; norm_num; ring
  · by_cases h2 : (k : ℕ) = (j : ℕ) + 1
    · simp only [h2, show (j : ℕ) ≠ (j : ℕ) + 1 by omega, ↓reduceIte]
      simp only [star_div₀, Complex.star_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
      norm_num; ring
    · by_cases h3 : (j : ℕ) = (k : ℕ) + 1
      · simp only [h3, show (k : ℕ) + 1 ≠ (k : ℕ) by omega,
          show (k : ℕ) ≠ (k : ℕ) + 1 + 1 by omega, ↓reduceIte]
        norm_num; ring
      · simp only [h1, h2, h3, ↓reduceIte]; ring

end SU2WeightModelSection

end Papers.arxiv_2510_05409
