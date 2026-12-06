module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15677.IwasawaModules
public import Papers.arxiv_2508_15677.ProjectiveLimits

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.PowerSeries.OneAddXPow
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Projective-Limit Equivalence for Picard and Jacobian Iwasawa Modules

This module constructs the canonical `ℤ_[p]⟦X⟧`-linear equivalences `picardProjLimEquiv` and
`jacobianProjLimEquiv` identifying the genuine projective-limit modules
`picardProjLim T = lim_n (ℤ_[p] ⊗[ℤ] Pic(X_n))` and
`jacobianProjLim T = lim_n (ℤ_[p] ⊗[ℤ] Jac(X_n))` with the cokernel presentation
`picardIwasawaModule T = Λ^{|V|} / (D' - B) Λ^{|V|}` and its degree-zero kernel
`jacobianIwasawaModule T` when `T.IsTotallyRamified` (`arXiv:2508.15677`, Proposition 6.11 and
Corollary 6.13, `main.tex:3230-3271`, `main.tex:3321-3351`).
-/

public section

open IsLocalRing Matrix PowerSeries TauCeti
open scoped Pointwise PowerSeries TensorProduct

namespace Papers.arxiv_2508_15677

section ProjLimEquiv

private noncomputable def mkLayerV {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (v : T.base.V) (g : Multiplicative (ZMod (p ^ n))) : (T.layerGraph n).V :=
  ⟨v, QuotientGroup.mk g⟩

private lemma layerGraph_src_eq_mkLayerV {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (d : T.base.E) (g : Multiplicative (ZMod (p ^ n))) :
    (T.layerGraph n).src (d, g) = mkLayerV T n (T.base.src d) g :=
  BranchedTower.layerGraph_src T n (d, g)

private lemma layerGraph_tgt_eq_mkLayerV {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (d : T.base.E) (g : Multiplicative (ZMod (p ^ n))) :
    (T.layerGraph n).tgt (d, g) =
      mkLayerV T n (T.base.tgt d) (g * (T.layerVoltage n).1 d) := by
  have htgt : (T.layerGraph n).tgt (d, g) =
      (T.layerGraph n).src ((T.layerGraph n).rev (d, g)) :=
    SerreGraph.tgt_def (T.layerGraph n) ((d, g) : (T.layerGraph n).E)
  exact htgt.trans ((congrArg (T.layerGraph n).src
    (BranchedTower.layerGraph_rev T n (d, g))).trans
    (BranchedTower.layerGraph_src T n _))

private lemma mkLayerV_eq_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    {u v : T.base.V} {g h : Multiplicative (ZMod (p ^ n))} (huv : u = v) :
    mkLayerV T n u g = mkLayerV T n v h ↔
      (g : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n u) = QuotientGroup.mk h := by
  subst huv
  exact ⟨fun hh ↦ eq_of_heq (Sigma.ext_iff.mp hh).2, fun hh ↦ Sigma.ext rfl (heq_of_eq hh)⟩

private noncomputable def augCoeffHom (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n))) →ₐ[ℤ_[p]] ℤ_[p] :=
  MonoidAlgebra.lift ℤ_[p] ℤ_[p] (Multiplicative (ZMod (p ^ n)))
    { toFun := fun _ ↦ (1 : ℤ_[p])
      map_one' := rfl
      map_mul' := fun _ _ ↦ (one_mul (1 : ℤ_[p])).symm }

private lemma augCoeffHom_single {p : ℕ} [Fact p.Prime] (n : ℕ)
    (g : Multiplicative (ZMod (p ^ n))) (a : ℤ_[p]) :
    augCoeffHom p n (MonoidAlgebra.single g a) = a := by
  have h1 : (MonoidAlgebra.single g a : MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n)))) =
      a • MonoidAlgebra.single g 1 := by simp [MonoidAlgebra.smul_single]
  rw [h1, map_smul, augCoeffHom, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    smul_eq_mul, one_smul, mul_one]

private lemma augCoeffHom_levelCoordinate {p : ℕ} [Fact p.Prime] (n : ℕ) (F : ℤ_[p]⟦X⟧) :
    augCoeffHom p n (TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n F) =
      PowerSeries.constantCoeff F := by
  have hfac : (augCoeffHom p 0).comp (TauCeti.Iwasawa.levelTransition p ℤ_[p] (Nat.zero_le n)) =
      augCoeffHom p n := by
    apply AlgHom.ext
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | single g a =>
      simp only [AlgHom.comp_apply, TauCeti.Iwasawa.levelTransition_single, augCoeffHom_single]
  rw [← hfac, AlgHom.comp_apply,
    TauCeti.Iwasawa.levelTransition_levelCoordinate _ (Nat.zero_le n) F,
    TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff, augCoeffHom_single]

private noncomputable def rawDivisorSmul {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (F : ℤ_[p]⟦X⟧) (t : TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n))) :
    TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n)) :=
  levelRepAlgHom p n (divisorRep (layerDeckAction T n)) F t

private lemma rawDivisorSmul_add {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (F : ℤ_[p]⟦X⟧) (t₁ t₂ : TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n))) :
    rawDivisorSmul T n F (t₁ + t₂) = rawDivisorSmul T n F t₁ + rawDivisorSmul T n F t₂ :=
  map_add _ _ _

private lemma rawDivisorSmul_mul {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (F G : ℤ_[p]⟦X⟧) (t : TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n))) :
    rawDivisorSmul T n (F * G) t = rawDivisorSmul T n F (rawDivisorSmul T n G t) := by
  simp only [rawDivisorSmul, map_mul, mul_apply_eq_comp]

private lemma rawDivisorSmul_one {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (t : TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n))) :
    rawDivisorSmul T n 1 t = t := by
  simp only [rawDivisorSmul, map_one, one_apply_eq_self]

private noncomputable def rawDivisorLevelMap {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] (n : ℕ) (f : T.base.V → ℤ_[p]⟦X⟧) :
    TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n)) :=
  ∑ v : T.base.V, rawDivisorSmul T n (f v)
    ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n v 1) (1 : ℤ))

private lemma rawDivisorLevelMap_add {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] (n : ℕ) (f g : T.base.V → ℤ_[p]⟦X⟧) :
    rawDivisorLevelMap T n (f + g) = rawDivisorLevelMap T n f + rawDivisorLevelMap T n g := by
  simp only [rawDivisorLevelMap, Pi.add_apply, rawDivisorSmul, map_add, LinearMap.add_apply,
    Finset.sum_add_distrib]

private lemma rawDivisorLevelMap_sub {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] (n : ℕ) (f g : T.base.V → ℤ_[p]⟦X⟧) :
    rawDivisorLevelMap T n (f - g) = rawDivisorLevelMap T n f - rawDivisorLevelMap T n g := by
  simp only [rawDivisorLevelMap, Pi.sub_apply, rawDivisorSmul, map_sub, LinearMap.sub_apply,
    Finset.sum_sub_distrib]

private lemma rawDivisorLevelMap_smul {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] (n : ℕ) (r : ℤ_[p]⟦X⟧) (f : T.base.V → ℤ_[p]⟦X⟧) :
    rawDivisorLevelMap T n (r • f) = rawDivisorSmul T n r (rawDivisorLevelMap T n f) := by
  simp only [rawDivisorLevelMap, Pi.smul_apply, smul_eq_mul, rawDivisorSmul_mul]
  simp only [rawDivisorSmul, map_sum]

private lemma rawDivisorLevelMap_sum_finset {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] (n : ℕ) {ι : Type*} (s : Finset ι) (g : ι → T.base.V → ℤ_[p]⟦X⟧) :
    rawDivisorLevelMap T n (∑ i ∈ s, g i) = ∑ i ∈ s, rawDivisorLevelMap T n (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, rawDivisorLevelMap, Pi.zero_apply, rawDivisorSmul, map_zero,
      LinearMap.zero_apply, Finset.sum_const_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, rawDivisorLevelMap_add, ih]

private lemma rawDivisorLevelMap_single {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] (n : ℕ) (v : T.base.V) (F : ℤ_[p]⟦X⟧) :
    rawDivisorLevelMap T n (Pi.single v F) =
      rawDivisorSmul T n F ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n v 1) (1 : ℤ)) := by
  rw [rawDivisorLevelMap, Finset.sum_eq_single v
    (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw, rawDivisorSmul])
    (fun hv ↦ absurd (Finset.mem_univ v) hv), Pi.single_eq_same]

private noncomputable def picardLevelMap {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Finite T.base.E] (n : ℕ) :
    (T.base.V → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] PicardPadic T n where
  toFun f := ∑ v : T.base.V, f v •
    (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] QuotientAddGroup.mk (Finsupp.single (mkLayerV T n v 1) (1 : ℤ))⟩ :
      PicardPadic T n)
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma picardLevelMap_eq_mk {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Finite T.base.E] (n : ℕ) (f : T.base.V → ℤ_[p]⟦X⟧) :
    (picardLevelMap T n f).val =
      LinearMap.lTensor ℤ_[p]
        (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).toIntLinearMap
        (rawDivisorLevelMap T n f) := by
  have hval : ∀ s : Finset T.base.V, ∀ g : T.base.V → PicardPadic T n,
      (∑ v ∈ s, g v).val = ∑ v ∈ s, (g v).val := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert v s hv ih =>
      rw [Finset.sum_insert hv, Finset.sum_insert hv, picardPadic_add_val, ih]
  change (∑ v : T.base.V, f v • (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] QuotientAddGroup.mk
    (Finsupp.single (mkLayerV T n v 1) (1 : ℤ))⟩ : PicardPadic T n)).val =
      LinearMap.lTensor ℤ_[p]
        (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).toIntLinearMap
        (rawDivisorLevelMap T n f)
  rw [hval, rawDivisorLevelMap, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [picardPadic_smul_val, rawDivisorSmul]
  symm
  refine lTensor_levelRepAlgHom_equivariant n (divisorRep (layerDeckAction T n))
    (picardRep (layerDeckAction T n)) (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n)))
    (fun g D ↦ ?_) (f v) _
  change QuotientAddGroup.mk (divisorRep (layerDeckAction T n) g D) =
    (divisorRep (layerDeckAction T n)).quotient
      (principalDivisors (T.layerGraph n)).toIntSubmodule _ g (Submodule.Quotient.mk D)
  rfl

private lemma rawDivisorLevelMap_surjective {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] (n : ℕ) (t : TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n))) :
    ∃ f : T.base.V → ℤ_[p]⟦X⟧, rawDivisorLevelMap T n f = t := by
  classical
  induction t using TensorProduct.inductionOn with
  | tmul c D =>
    induction D using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [TensorProduct.tmul_zero, rawDivisorLevelMap, Pi.zero_apply, rawDivisorSmul,
        map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
    | add d₁ d₂ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ + f₂, by rw [rawDivisorLevelMap_add, hf₁, hf₂, TensorProduct.tmul_add]⟩
    | single v a =>
      obtain ⟨u, q⟩ := v; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨Fg, hFg⟩ := TauCeti.Iwasawa.levelCoordinate_surjective
        (padicInt_p_mem_maximalIdeal p) n (MonoidAlgebra.single g (c * (a : ℤ_[p])))
      refine ⟨Pi.single u Fg, ?_⟩
      rw [rawDivisorLevelMap_single, rawDivisorSmul, levelRepAlgHom_apply, hFg,
        levelRepGroupAlgHom_single, mul_one]
      have hsingle : divisorRep (layerDeckAction T n) g
          (Finsupp.single (mkLayerV T n u 1) (1 : ℤ)) =
          Finsupp.single (mkLayerV T n u g) (1 : ℤ) := by
        rw [divisorRep_apply_single]
        exact congrArg (fun z ↦ Finsupp.single z (1 : ℤ))
          (Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (mul_one g))))
      rw [hsingle]
      change (c * ↑a) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n u g) (1 : ℤ) =
        c ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n u g) a
      have ha : Finsupp.single (mkLayerV T n u g) a =
          a • Finsupp.single (mkLayerV T n u g) (1 : ℤ) := by simp
      rw [ha, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
    exact ⟨f₁ + f₂, by rw [rawDivisorLevelMap_add, hf₁, hf₂]⟩

private lemma picardLevelMap_surjective {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Finite T.base.E] (n : ℕ) : Function.Surjective (picardLevelMap T n) := by
  intro ⟨t⟩
  have hmk : Function.Surjective
      (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).toIntLinearMap :=
    fun x ↦ QuotientAddGroup.mk_surjective x
  obtain ⟨D_t, rfl⟩ := LinearMap.lTensor_surjective ℤ_[p] hmk t
  obtain ⟨f, hf⟩ := rawDivisorLevelMap_surjective T n D_t
  exact ⟨f, by ext; rw [picardLevelMap_eq_mk, hf]⟩

private lemma rawDivisorLevelMap_unramified_mulVec {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E] (n : ℕ) (u : T.base.V)
    (hu : u ∉ T.ramified) :
    rawDivisorLevelMap T n ((modifiedIwasawaMatrix T).mulVecLin (Pi.single u 1)) =
      LinearMap.lTensor ℤ_[p] (divHom (T.layerGraph n)).toIntLinearMap
        ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n u 1) (1 : ℤ)) := by
  classical
  have hcol : ∀ i : T.base.V, (modifiedIwasawaMatrix T).mulVecLin (Pi.single u 1) i =
      (if i = u then (valency T.base u : ℤ_[p]⟦X⟧) else 0) -
        ∑ e ∈ (incidentDarts T.base u).filter (fun e ↦ T.base.tgt e = i),
          padicGroupToPowerSeries p (T.voltage.1 e) := fun i ↦ by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, modifiedIwasawaMatrix_apply, ramifiedVoltageAdj_apply_of_notMem T i hu]
    congr 1; by_cases hiu : i = u
    · subst hiu
      simp only [↓reduceIte, modifiedDegreeMatrix_apply_self_of_notMem T hu]
    · simp only [hiu, ↓reduceIte, modifiedDegreeMatrix_apply_of_ne T hiu]
  rw [rawDivisorLevelMap]
  simp_rw [hcol, rawDivisorSmul, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  have hdiag : ∑ i : T.base.V, levelRepAlgHom p n (divisorRep (layerDeckAction T n))
        (if i = u then (valency T.base u : ℤ_[p]⟦X⟧) else 0)
        ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n i 1) (1 : ℤ)) =
      (1 : ℤ_[p]) ⊗ₜ[ℤ] ((valency T.base u : ℤ) • Finsupp.single (mkLayerV T n u 1) (1 : ℤ)) := by
    rw [Finset.sum_eq_single u (fun _ _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_univ u) h)]
    simp only [↓reduceIte]
    have hC : (valency T.base u : ℤ_[p]⟦X⟧) = PowerSeries.C (valency T.base u : ℤ_[p]) := by simp
    rw [hC, levelRepAlgHom_C, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, mul_one]
  have hadj : ∑ i : T.base.V, levelRepAlgHom p n (divisorRep (layerDeckAction T n))
        (∑ e ∈ (incidentDarts T.base u).filter (fun e ↦ T.base.tgt e = i),
          padicGroupToPowerSeries p (T.voltage.1 e))
        ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n i 1) (1 : ℤ)) =
      (1 : ℤ_[p]) ⊗ₜ[ℤ] ∑ e ∈ incidentDarts T.base u,
        Finsupp.single (mkLayerV T n (T.base.tgt e) ((T.layerVoltage n).1 e)) (1 : ℤ) := by
    simp_rw [map_sum, LinearMap.sum_apply, levelRepAlgHom_padicGroup, LinearMap.lTensor_tmul,
      divisorRep_apply_single]
    have hstep : ∀ (i : T.base.V) (e : T.base.E),
        e ∈ (incidentDarts T.base u).filter (fun e ↦ T.base.tgt e = i) →
        (1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single
          (layerDeckAction T n (padicQuotientProj p n (T.voltage.1 e)) • mkLayerV T n i 1)
          (1 : ℤ) =
        (1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single
          (mkLayerV T n (T.base.tgt e) ((T.layerVoltage n).1 e)) (1 : ℤ) := by
      intro i e he
      have hi : T.base.tgt e = i := (Finset.mem_filter.mp he).2
      subst hi
      congr 2
      refine Sigma.ext rfl (heq_of_eq ?_)
      change QuotientGroup.mk (padicQuotientProj p n (T.voltage.1 e) * 1) =
        QuotientGroup.mk ((T.layerVoltage n).1 e)
      rw [mul_one]; rfl
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hstep i)]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), TensorProduct.tmul_sum]
  change (∑ i : T.base.V, levelRepAlgHom p n (divisorRep (layerDeckAction T n)) _ _) -
      (∑ i : T.base.V, levelRepAlgHom p n (divisorRep (layerDeckAction T n)) _ _) = _
  rw [hdiag, hadj, ← TensorProduct.tmul_sub, LinearMap.lTensor_tmul,
    AddMonoidHom.coe_toIntLinearMap, divHom_single_eq_sum_darts]
  congr 1
  have hbot : T.layerInertiaSubgroup n u = ⊥ :=
    by simp [BranchedTower.layerInertiaSubgroup_def, T.inertiaSubgroup_of_notMem hu]
  have hval : valency (T.layerGraph n) (mkLayerV T n u 1) = valency T.base u := by
    simp only [valency_def]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ mem_incidentDarts.mpr (congrArg Sigma.fst (mem_incidentDarts.mp he)))
      (fun e₁ h₁ e₂ h₂ (hd : e₁.1 = e₂.1) ↦ by
        rcases e₁ with ⟨d₁, g₁⟩; rcases e₂ with ⟨d₂, g₂⟩
        dsimp at hd; subst hd
        have hm₁ := mem_incidentDarts.mp h₁
        have hm₂ := mem_incidentDarts.mp h₂
        have hsrc1 : T.base.src d₁ = u := congrArg Sigma.fst hm₁
        rw [layerGraph_src_eq_mkLayerV, mkLayerV_eq_iff T n hsrc1, QuotientGroup.eq, mul_one,
          hsrc1, hbot, Subgroup.mem_bot, inv_eq_one] at hm₁ hm₂
        subst hm₁; subst hm₂; rfl)
      (fun d hd ↦ ⟨(d, 1), mem_incidentDarts.mpr
        ((layerGraph_src_eq_mkLayerV T n d 1).trans
          ((mkLayerV_eq_iff T n (mem_incidentDarts.mp hd)).mpr rfl)), rfl⟩)
  have hsum : ∑ e ∈ incidentDarts (T.layerGraph n) (mkLayerV T n u 1),
        Finsupp.single ((T.layerGraph n).tgt e) (1 : ℤ) =
      ∑ e ∈ incidentDarts T.base u,
        Finsupp.single (mkLayerV T n (T.base.tgt e) ((T.layerVoltage n).1 e)) (1 : ℤ) := by
    refine Finset.sum_bij (fun e _ ↦ e.1)
      (fun e he ↦ mem_incidentDarts.mpr (congrArg Sigma.fst (mem_incidentDarts.mp he)))
      (fun e₁ h₁ e₂ h₂ (hd : e₁.1 = e₂.1) ↦ by
        rcases e₁ with ⟨d₁, g₁⟩; rcases e₂ with ⟨d₂, g₂⟩
        dsimp at hd; subst hd
        have hm₁ := mem_incidentDarts.mp h₁
        have hm₂ := mem_incidentDarts.mp h₂
        have hsrc1 : T.base.src d₁ = u := congrArg Sigma.fst hm₁
        rw [layerGraph_src_eq_mkLayerV, mkLayerV_eq_iff T n hsrc1, QuotientGroup.eq, mul_one,
          hsrc1, hbot, Subgroup.mem_bot, inv_eq_one] at hm₁ hm₂
        subst hm₁; subst hm₂; rfl)
      (fun d hd ↦ ⟨(d, 1), mem_incidentDarts.mpr
        ((layerGraph_src_eq_mkLayerV T n d 1).trans
          ((mkLayerV_eq_iff T n (mem_incidentDarts.mp hd)).mpr rfl)), rfl⟩)
      (fun e he ↦ by
        rcases e with ⟨d, g⟩
        have hm := mem_incidentDarts.mp he
        have hsrc : T.base.src d = u := congrArg Sigma.fst hm
        rw [layerGraph_src_eq_mkLayerV, mkLayerV_eq_iff T n hsrc, QuotientGroup.eq, mul_one,
          hsrc, hbot, Subgroup.mem_bot, inv_eq_one] at hm
        subst hm
        rw [layerGraph_tgt_eq_mkLayerV, one_mul])
  rw [Finset.sum_sub_distrib, Finset.sum_const, natCast_zsmul, ← hval, valency_def, hsum]

private lemma nuSeries_mem_maximalIdeal_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Iwasawa.nuSeries p ℤ_[p] 0 n ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ n := by
  induction n with
  | zero => simp [Iwasawa.nuSeries_self]
  | succ k ih =>
    rw [Iwasawa.nuSeries_succ_right p ℤ_[p] (Nat.zero_le k), pow_succ]
    refine Ideal.mul_mem_mul ih ?_
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_zero_cyclotomic_prime_pow_comp_X_add_one]
    exact padicInt_p_mem_maximalIdeal p

private lemma omegaSeries_mem_maximalIdeal_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Iwasawa.omegaSeries p ℤ_[p] n ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ n := by
  rw [← Iwasawa.nuSeries_mul_omegaSeries p ℤ_[p] (Nat.zero_le n)]
  exact Ideal.mul_mem_right _ _ (nuSeries_mem_maximalIdeal_pow n)

private lemma rawDivisorLevelMap_ramified_single {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] (htot : T.IsTotallyRamified) (n : ℕ)
    {v : T.base.V} (hv : v ∈ T.ramified) (F : ℤ_[p]⟦X⟧) :
    rawDivisorLevelMap T n (Pi.single v F) =
      (PowerSeries.constantCoeff F) •
        ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n v 1) (1 : ℤ)) := by
  rw [rawDivisorLevelMap_single, rawDivisorSmul, levelRepAlgHom_apply]
  have htop : T.layerInertiaSubgroup n v = ⊤ :=
    T.layerInertiaSubgroup_eq_top_of_zero n hv (htot v hv)
  let r := TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n F
  have hr_sum : levelRepGroupAlgHom p n (divisorRep (layerDeckAction T n)) r
      ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n v 1) (1 : ℤ)) =
      (augCoeffHom p n r) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n v 1) (1 : ℤ)) := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_smul]
    | single g a =>
      rw [levelRepGroupAlgHom_single, mul_one, augCoeffHom_single, divisorRep_apply_single,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hv_eq : layerDeckAction T n g • mkLayerV T n v 1 = mkLayerV T n v 1 :=
        Sigma.ext rfl (heq_of_eq (by
          change (QuotientGroup.mk (g * 1) :
            Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) = QuotientGroup.mk 1
          rw [QuotientGroup.eq]; simp [htop]))
      rw [hv_eq]
  change levelRepGroupAlgHom p n (divisorRep (layerDeckAction T n)) r _ = _
  rw [hr_sum, augCoeffHom_levelCoordinate]

private noncomputable def ramLift {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [LocallyFinite T.base] [DecidableEq T.base.V] (n : ℕ) (u : T.base.V) :
    T.base.V → ℤ_[p]⟦X⟧ :=
  ∑ d ∈ incidentDarts T.base u,
    (Pi.single u (Iwasawa.nuSeries p ℤ_[p] 0 n) -
      Pi.single (T.base.tgt d) (Iwasawa.nuSeries p ℤ_[p] 0 n))

private lemma ramLift_mem_maximalIdeal_pow {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [LocallyFinite T.base] [DecidableEq T.base.V] (n : ℕ) (u v : T.base.V) :
    ramLift T n u v ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ n := by
  simp only [ramLift, Finset.sum_apply, Pi.sub_apply]
  refine Ideal.sum_mem _ fun d _ ↦ Ideal.sub_mem _ ?_ ?_
  · by_cases h : u = v <;> simp [h, nuSeries_mem_maximalIdeal_pow n]
  · by_cases h : T.base.tgt d = v <;> simp [h, nuSeries_mem_maximalIdeal_pow n]

private lemma rawDivisorLevelMap_ramLift {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Finite T.base.E] (htot : T.IsTotallyRamified)
    (n : ℕ) {u : T.base.V} (hv : u ∈ T.ramified) :
    rawDivisorLevelMap T n (ramLift T n u) =
      LinearMap.lTensor ℤ_[p] (divHom (T.layerGraph n)).toIntLinearMap
        ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n u 1) (1 : ℤ)) := by
  have hnu : ∀ v : T.base.V,
      rawDivisorLevelMap T n (Pi.single v (Iwasawa.nuSeries p ℤ_[p] 0 n)) =
        (1 : ℤ_[p]) ⊗ₜ[ℤ] ∑ g : Multiplicative (ZMod (p ^ n)),
          Finsupp.single (mkLayerV T n v g) (1 : ℤ) := fun v ↦ by
    rw [rawDivisorLevelMap_single, rawDivisorSmul, levelRepAlgHom_apply,
      Iwasawa.levelCoordinate_nuSeries (hp := padicInt_p_mem_maximalIdeal p) (Nat.zero_le n),
      map_sum, LinearMap.sum_apply, TensorProduct.tmul_sum]
    refine Finset.sum_bij (fun i _ ↦ Multiplicative.ofAdd ((i : ℕ) : ZMod (p ^ n)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_range, Nat.sub_zero] at hi₁ hi₂
        have hmod := congrArg Multiplicative.toAdd heq
        rw [toAdd_ofAdd, toAdd_ofAdd, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
          Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
        exact hmod)
      (fun g _ ↦ ⟨(Multiplicative.toAdd g).val, Finset.mem_range.mpr (by
        rw [Nat.sub_zero]; exact ZMod.val_lt _), by simp⟩)
      (fun i _ ↦ by
        simp only [pow_zero, mul_one, levelRepGroupAlgHom_single, divisorRep_apply_single]
        congr 2
        exact Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (mul_one _))))
  rw [ramLift, rawDivisorLevelMap_sum_finset]
  simp_rw [rawDivisorLevelMap_sub, hnu, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sum,
    LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap, divHom_single_eq_sum_darts]
  congr 1
  have htop : T.layerInertiaSubgroup n u = ⊤ :=
    T.layerInertiaSubgroup_eq_top_of_zero n hv (htot u hv)
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : (T.layerGraph n).E ↦ e.1)
    (fun e he ↦ mem_incidentDarts.mpr (congrArg Sigma.fst (mem_incidentDarts.mp he)))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hfib : ∑ e ∈ (incidentDarts (T.layerGraph n) (mkLayerV T n u 1)).filter
        (fun e ↦ e.1 = d),
        (Finsupp.single (mkLayerV T n u 1) (1 : ℤ) - Finsupp.single ((T.layerGraph n).tgt e) 1) =
      ∑ g : Multiplicative (ZMod (p ^ n)),
        (Finsupp.single (mkLayerV T n u 1) (1 : ℤ) -
          Finsupp.single (mkLayerV T n (T.base.tgt d) (g * (T.layerVoltage n).1 d)) 1) := by
    refine Finset.sum_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ h₁ e₂ h₂ (hg : e₁.2 = e₂.2) ↦ by
        rcases e₁ with ⟨d₁, g₁⟩; rcases e₂ with ⟨d₂, g₂⟩
        dsimp at hg; subst hg
        have hd1 : d₁ = d := (Finset.mem_filter.mp h₁).2
        have hd2 : d₂ = d := (Finset.mem_filter.mp h₂).2
        subst hd1; subst hd2; rfl)
      (fun g _ ↦ ⟨(d, g), Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr (by
        have hd_src : T.base.src d = u := mem_incidentDarts.mp hd
        rw [layerGraph_src_eq_mkLayerV, mkLayerV_eq_iff T n hd_src, QuotientGroup.eq,
          hd_src, htop]
        exact Subgroup.mem_top _), rfl⟩, rfl⟩)
      (fun e he ↦ by
        rcases e with ⟨d₁, g₁⟩
        have hd1 : d₁ = d := (Finset.mem_filter.mp he).2
        subst hd1
        rw [layerGraph_tgt_eq_mkLayerV])
  rw [hfib, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact congrArg (fun z ↦ Finsupp.single z (1 : ℤ))
      (Sigma.ext rfl (heq_of_eq (by
        change (QuotientGroup.mk g :
          Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n u) = QuotientGroup.mk 1
        rw [QuotientGroup.eq, htop]; exact Subgroup.mem_top _)))
  · refine Finset.sum_equiv (Equiv.mulRight ((T.layerVoltage n).1 d)).symm
      (fun _ ↦ by simp) (fun _ _ ↦ by simp)

private noncomputable def evalLayerDivisor {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (x : (T.layerGraph n).V) :
    TensorProduct ℤ ℤ_[p] (Divisor (T.layerGraph n)) →ₗ[ℤ_[p]] ℤ_[p] :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun D ↦ c * (D x : ℤ_[p])
          map_add' := fun D₁ D₂ ↦ by simp [mul_add]
          map_smul' := fun k D ↦ by simp [zsmul_eq_mul]; ring }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun D ↦ by simp [add_mul]
      map_smul' := fun r c ↦ LinearMap.ext fun D ↦ by simp [smul_eq_mul, mul_assoc] }

private lemma evalLayerDivisor_tmul {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (x : (T.layerGraph n).V) (c : ℤ_[p]) (D : Divisor (T.layerGraph n)) :
    evalLayerDivisor T n x (c ⊗ₜ[ℤ] D) = c * (D x : ℤ_[p]) := rfl

private lemma evalLayerDivisor_single_ne {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (w : T.base.V) (x : (T.layerGraph n).V)
    (r : MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n)))) (hne : w ≠ x.1) :
    evalLayerDivisor T n x (levelRepGroupAlgHom p n (divisorRep (layerDeckAction T n)) r
      ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n w 1) (1 : ℤ))) = 0 := by
  classical
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single k a =>
    rw [levelRepGroupAlgHom_single, mul_one, divisorRep_apply_single, evalLayerDivisor_tmul]
    have hne' : x ≠ layerDeckAction T n k • mkLayerV T n w 1 := fun heq ↦
      hne (congrArg Sigma.fst heq).symm
    rw [Finsupp.single_eq_of_ne hne', Int.cast_zero, mul_zero]

private lemma ker_rawDivisorLevelMap {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] (htot : T.IsTotallyRamified) (n : ℕ) {g : T.base.V → ℤ_[p]⟦X⟧}
    (hg : rawDivisorLevelMap T n g = 0) (v : T.base.V) :
    (v ∉ T.ramified → Iwasawa.omegaSeries p ℤ_[p] n ∣ g v) ∧
      (v ∈ T.ramified → PowerSeries.X ∣ g v) := by
  classical
  constructor
  · intro hv
    rw [← Iwasawa.levelCoordinate_eq_zero_iff_omegaSeries_dvd (hp := padicInt_p_mem_maximalIdeal p)]
    refine MonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    have h0 := congrArg (evalLayerDivisor T n (mkLayerV T n v k)) hg
    rw [map_zero, rawDivisorLevelMap, map_sum, Finset.sum_eq_single v
      (fun w _ hw ↦ by
        rw [rawDivisorSmul, levelRepAlgHom_apply]
        exact evalLayerDivisor_single_ne T n w (mkLayerV T n v k) _ hw)
      (fun h ↦ absurd (Finset.mem_univ v) h), rawDivisorSmul, levelRepAlgHom_apply] at h0
    have hbot : T.layerInertiaSubgroup n v = ⊥ :=
      by simp [BranchedTower.layerInertiaSubgroup_def, T.inertiaSubgroup_of_notMem hv]
    have hcoeff : ∀ r : MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n))),
        evalLayerDivisor T n (mkLayerV T n v k)
          (levelRepGroupAlgHom p n (divisorRep (layerDeckAction T n)) r
            ((1 : ℤ_[p]) ⊗ₜ[ℤ] Finsupp.single (mkLayerV T n v 1) (1 : ℤ))) = r.coeff k :=
      fun r ↦ by
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | single g' a =>
        rw [levelRepGroupAlgHom_single, mul_one, divisorRep_apply_single, evalLayerDivisor_tmul,
          MonoidAlgebra.coeff_single]
        by_cases hgk : g' = k
        · subst hgk
          have hveq : layerDeckAction T n g' • mkLayerV T n v 1 = mkLayerV T n v g' :=
            Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (mul_one g')))
          simp [hveq]
        · have hne : mkLayerV T n v k ≠
              layerDeckAction T n g' • mkLayerV T n v 1 := fun heq ↦ hgk <| by
            have h1 : QuotientGroup.mk k = QuotientGroup.mk (g' * 1) :=
              eq_of_heq (Sigma.ext_iff.mp heq).2
            rw [mul_one, QuotientGroup.eq, hbot, Subgroup.mem_bot] at h1
            exact (inv_mul_eq_one.mp h1).symm
          simp [Finsupp.single_eq_of_ne hne, Ne.symm hgk]
    change ((TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n
      (g v)).coeff k) = (0 : ℤ_[p])
    rw [← h0]
    exact (hcoeff _).symm
  · intro hv
    rw [PowerSeries.X_dvd_iff]
    have h0 := congrArg (evalLayerDivisor T n (mkLayerV T n v 1)) hg
    rw [map_zero, rawDivisorLevelMap, map_sum, Finset.sum_eq_single v
      (fun w _ hw ↦ by
        rw [rawDivisorSmul, levelRepAlgHom_apply]
        exact evalLayerDivisor_single_ne T n w (mkLayerV T n v 1) _ hw)
      (fun h ↦ absurd (Finset.mem_univ v) h), ← rawDivisorLevelMap_single T n v (g v),
      rawDivisorLevelMap_ramified_single T htot n hv (g v), TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, evalLayerDivisor_tmul] at h0
    simpa [Finsupp.single_eq_same] using h0

private lemma rawDivisorLevelMap_ram_col_mulVec {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E] {v : T.base.V}
    (hv : v ∈ T.ramified) (q : ℤ_[p]⟦X⟧) :
    (modifiedIwasawaMatrix T).mulVecLin (Pi.single v q) = Pi.single v (PowerSeries.X * q) := by
  funext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul,
    modifiedIwasawaMatrix_apply, ramifiedVoltageAdj_apply_of_mem T i hv, sub_zero]
  by_cases hiv : i = v
  · subst hiv; rw [modifiedDegreeMatrix_apply_self_of_mem T hv, Pi.single_eq_same, mul_comm]
  · rw [modifiedDegreeMatrix_apply_of_ne T hiv, Pi.single_eq_of_ne hiv, zero_mul]

private lemma divisorRep_divHom {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    [DecidableEq Γ.V] (φ : G →* Γ.Aut) (g : G) (D : Divisor Γ) :
    divisorRep φ g (divHom Γ D) = divHom Γ (divisorRep φ g D) := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add d₁ d₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single v c =>
    rw [show Finsupp.single v c = c • Finsupp.single v (1 : ℤ) by simp, map_zsmul, map_zsmul,
      map_zsmul, map_zsmul, divisorRep_apply_single, ← divisorRep_divHom_single]

private lemma picardLevelMap_mulVec_eq_zero {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified) (n : ℕ)
    (x : T.base.V → ℤ_[p]⟦X⟧) :
    picardLevelMap T n ((modifiedIwasawaMatrix T).mulVecLin x) = 0 := by
  classical
  ext
  rw [picardLevelMap_eq_mk]
  have hcol : ∀ u : T.base.V,
      LinearMap.lTensor ℤ_[p]
        (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).toIntLinearMap
        (rawDivisorLevelMap T n ((modifiedIwasawaMatrix T).mulVecLin (Pi.single u 1))) = 0 := by
    intro u
    by_cases hu : u ∈ T.ramified
    · rw [rawDivisorLevelMap_ram_col_mulVec T hu 1, mul_one,
        rawDivisorLevelMap_ramified_single T htot n hu PowerSeries.X,
        PowerSeries.constantCoeff_X, zero_smul, map_zero]
    · rw [rawDivisorLevelMap_unramified_mulVec T n u hu, ← LinearMap.comp_apply,
        ← LinearMap.lTensor_comp]
      have hc : (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).toIntLinearMap.comp
          (divHom (T.layerGraph n)).toIntLinearMap = 0 :=
        LinearMap.ext fun D ↦ (QuotientAddGroup.eq_zero_iff _).mpr ⟨D, rfl⟩
      rw [hc, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hx : x = ∑ u : T.base.V, x u • Pi.single u (1 : ℤ_[p]⟦X⟧) := by
    funext v; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum, rawDivisorLevelMap_sum_finset, map_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [LinearMap.map_smul, rawDivisorLevelMap_smul, rawDivisorSmul,
    lTensor_levelRepAlgHom_equivariant n (divisorRep (layerDeckAction T n))
      (picardRep (layerDeckAction T n))
      (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n)))
      (fun g D ↦ by
        change QuotientAddGroup.mk (divisorRep (layerDeckAction T n) g D) =
          (divisorRep (layerDeckAction T n)).quotient
            (principalDivisors (T.layerGraph n)).toIntSubmodule _ g (Submodule.Quotient.mk D)
        rfl),
    hcol u, map_zero]

private noncomputable def picardIwasawaLevelMap {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified) (n : ℕ) :
    picardIwasawaModule T →ₗ[ℤ_[p]⟦X⟧] PicardPadic T n :=
  Submodule.liftQ (LinearMap.range (modifiedIwasawaMatrix T).mulVecLin) (picardLevelMap T n)
    (by rintro _ ⟨x, rfl⟩; exact picardLevelMap_mulVec_eq_zero T htot n x)

private lemma picardIwasawaLevelMap_surjective {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified) (n : ℕ) :
    Function.Surjective (picardIwasawaLevelMap T htot n) := fun y ↦ by
  obtain ⟨f, hf⟩ := picardLevelMap_surjective T n y
  exact ⟨Submodule.Quotient.mk f, hf⟩

private lemma picardIwasawaLevelMap_comm {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified) {m n : ℕ} (h : m ≤ n)
    (x : picardIwasawaModule T) :
    picardPadicTransition T h (picardIwasawaLevelMap T htot n x) =
      picardIwasawaLevelMap T htot m x := by
  classical
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change picardPadicTransition T h (picardLevelMap T n f) = picardLevelMap T m f
  have hf : f = ∑ v : T.base.V, f v • Pi.single v (1 : ℤ_[p]⟦X⟧) := by
    funext w; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  ext
  rw [picardPadicTransition_val]
  have hsing : ∀ k : ℕ, (picardLevelMap T k (Pi.single v (1 : ℤ_[p]⟦X⟧))).val =
      (1 : ℤ_[p]) ⊗ₜ[ℤ] QuotientAddGroup.mk (Finsupp.single (mkLayerV T k v 1) (1 : ℤ)) :=
    fun k ↦ by
    change (∑ w : T.base.V, ((Pi.single v (1 : ℤ_[p]⟦X⟧) : T.base.V → ℤ_[p]⟦X⟧) w) •
      (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] QuotientAddGroup.mk (Finsupp.single (mkLayerV T k w 1) (1 : ℤ))⟩ :
        PicardPadic T k)).val = _
    rw [Finset.sum_eq_single v (fun _ _ hw ↦ by simp [Pi.single_eq_of_ne hw])
      (fun h' ↦ absurd (Finset.mem_univ v) h'), Pi.single_eq_same, one_smul]
  rw [hsing n, hsing m, LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
    picardTransition_mk, divPushforward_single]
  congr 3
  refine Sigma.ext rfl (heq_of_eq ?_)
  change QuotientGroup.map _ _ (padicQuotientTransition p h) _ (QuotientGroup.mk 1) =
    QuotientGroup.mk 1
  simp

private lemma mk_mem_pow_smul_top {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (n : ℕ) {w : T.base.V → ℤ_[p]⟦X⟧}
    (hw : ∀ v, w v ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ n) :
    (Submodule.Quotient.mk w : picardIwasawaModule T) ∈
      IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ n •
        (⊤ : Submodule ℤ_[p]⟦X⟧ (picardIwasawaModule T)) := by
  classical
  have hsum : w = ∑ v : T.base.V, w v • Pi.single v (1 : ℤ_[p]⟦X⟧) := by
    funext u; simp [Finset.sum_apply, Pi.single_apply]
  change Submodule.mkQ (LinearMap.range (modifiedIwasawaMatrix T).mulVecLin) w ∈ _
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  rw [LinearMap.map_smul]
  exact Submodule.smul_mem_smul (hw v) trivial

private lemma ker_picardIwasawaLevelMap_le {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified) (n : ℕ)
    {x : picardIwasawaModule T} (hx : picardIwasawaLevelMap T htot n x = 0) :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ n •
      (⊤ : Submodule ℤ_[p]⟦X⟧ (picardIwasawaModule T)) := by
  classical
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hval0 : LinearMap.lTensor ℤ_[p]
      (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).toIntLinearMap
      (rawDivisorLevelMap T n f) = 0 := by
    rw [← picardLevelMap_eq_mk]
    exact congrArg PicardPadic.val hx
  have hex : Function.Exact (divHom (T.layerGraph n)).toIntLinearMap
      (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).toIntLinearMap := by
    rw [LinearMap.exact_iff]
    ext D
    change D ∈ (QuotientAddGroup.mk' (principalDivisors (T.layerGraph n))).ker ↔
      D ∈ (divHom (T.layerGraph n)).range
    rw [QuotientAddGroup.ker_mk', range_divHom]
  have htors : Submodule.torsion ℤ ℤ_[p] = ⊥ := by
    ext c
    simp only [Submodule.mem_torsion_iff, Submodule.mem_bot]
    refine ⟨fun ⟨⟨a, ha⟩, hax⟩ ↦ ?_, fun hc ↦ ⟨1, by simp [hc]⟩⟩
    have ha0 : (a : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero ha)
    exact (mul_eq_zero.mp (by simpa [zsmul_eq_mul] using hax)).resolve_left ha0
  have hflat : Module.Flat ℤ ℤ_[p] := IsDedekindDomain.flat_iff_torsion_eq_bot.mpr htors
  have htex := Module.Flat.lTensor_exact ℤ_[p] hex
  obtain ⟨t, ht⟩ := (LinearMap.exact_iff.mp htex).le (LinearMap.mem_ker.mpr hval0)
  obtain ⟨h, rfl⟩ := rawDivisorLevelMap_surjective T n t
  let h_ur : T.base.V → ℤ_[p]⟦X⟧ := fun u ↦ if u ∉ T.ramified then h u else 0
  let ramPart : T.base.V → ℤ_[p]⟦X⟧ := ∑ u ∈ Finset.univ.filter (· ∈ T.ramified),
    PowerSeries.C (PowerSeries.constantCoeff (h u)) • ramLift T n u
  let g : T.base.V → ℤ_[p]⟦X⟧ := f - (modifiedIwasawaMatrix T).mulVecLin h_ur - ramPart
  have hg : rawDivisorLevelMap T n g = 0 := by
    have hur_eq : rawDivisorLevelMap T n ((modifiedIwasawaMatrix T).mulVecLin h_ur) =
        ∑ u ∈ Finset.univ.filter (· ∉ T.ramified), LinearMap.lTensor ℤ_[p]
          (divHom (T.layerGraph n)).toIntLinearMap
          (rawDivisorLevelMap T n (Pi.single u (h u))) := by
      have hur : h_ur = ∑ u ∈ Finset.univ.filter (· ∉ T.ramified),
          h u • (Pi.single u (1 : ℤ_[p]⟦X⟧) : T.base.V → ℤ_[p]⟦X⟧) := by
        funext v
        rw [Finset.sum_apply]
        by_cases hv : v ∉ T.ramified
        · rw [Finset.sum_eq_single v (fun w _ hne ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)])
            (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hm)]
          simp [h_ur, hv]
        · rw [Finset.sum_eq_zero fun w hw ↦ by
            have hvw : v ≠ w := fun h ↦ hv (h ▸ (Finset.mem_filter.mp hw).2)
            simp [Pi.single_eq_of_ne hvw]]
          simp [h_ur, hv]
      rw [hur, map_sum, rawDivisorLevelMap_sum_finset]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u ∉ T.ramified := (Finset.mem_filter.mp hu).2
      rw [LinearMap.map_smul, rawDivisorLevelMap_smul,
        rawDivisorLevelMap_unramified_mulVec T n u hu', rawDivisorSmul,
        ← lTensor_levelRepAlgHom_equivariant n (divisorRep (layerDeckAction T n))
          (divisorRep (layerDeckAction T n)) (divHom (T.layerGraph n))
          (fun g D ↦ (divisorRep_divHom (layerDeckAction T n) g D).symm)]
      congr 1
      rw [rawDivisorLevelMap_single, rawDivisorSmul]
    have hram_eq : rawDivisorLevelMap T n ramPart =
        ∑ u ∈ Finset.univ.filter (· ∈ T.ramified), LinearMap.lTensor ℤ_[p]
          (divHom (T.layerGraph n)).toIntLinearMap
          (rawDivisorLevelMap T n (Pi.single u (h u))) := by
      simp only [ramPart, rawDivisorLevelMap_sum_finset]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u ∈ T.ramified := (Finset.mem_filter.mp hu).2
      rw [rawDivisorLevelMap_smul, rawDivisorLevelMap_ramLift T htot n hu', rawDivisorSmul,
        ← lTensor_levelRepAlgHom_equivariant n (divisorRep (layerDeckAction T n))
          (divisorRep (layerDeckAction T n)) (divHom (T.layerGraph n))
          (fun g D ↦ (divisorRep_divHom (layerDeckAction T n) g D).symm),
        rawDivisorLevelMap_ramified_single T htot n hu' (h u)]
      congr 1
      exact levelRepAlgHom_C p n (divisorRep (layerDeckAction T n))
        (PowerSeries.constantCoeff (h u)) _
    have hsplit : rawDivisorLevelMap T n f =
        rawDivisorLevelMap T n ((modifiedIwasawaMatrix T).mulVecLin h_ur) +
          rawDivisorLevelMap T n ramPart := by
      rw [← ht, hur_eq, hram_eq]
      have hsum_h : h = ∑ u : T.base.V, Pi.single u (h u) := by
        funext w; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hsum_h, rawDivisorLevelMap_sum_finset, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ T.ramified), add_comm]
    simp only [g, rawDivisorLevelMap_sub, hsplit]
    abel
  have hker_g := ker_rawDivisorLevelMap T htot n hg
  have hX_ram : ∀ v ∈ T.ramified, ∃ q : ℤ_[p]⟦X⟧, g v = PowerSeries.X * q := fun v hv ↦
    (hker_g v).2 hv
  let q_ram : T.base.V → ℤ_[p]⟦X⟧ :=
    fun v ↦ if hv : v ∈ T.ramified then Classical.choose (hX_ram v hv) else 0
  let g_ur : T.base.V → ℤ_[p]⟦X⟧ := fun v ↦ if v ∉ T.ramified then g v else 0
  have hg_split : g = (modifiedIwasawaMatrix T).mulVecLin q_ram + g_ur := by
    have hq_sum : q_ram = ∑ v ∈ Finset.univ.filter (· ∈ T.ramified),
        Pi.single v (q_ram v) := by
      funext u
      rw [Finset.sum_apply]
      by_cases hu : u ∈ T.ramified
      · rw [Finset.sum_eq_single u (fun w _ hne ↦ by simp [Ne.symm hne])
          (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) hm),
          Pi.single_eq_same]
      · rw [Finset.sum_eq_zero fun w hw ↦ by
          have hne : u ≠ w := fun h ↦ hu (h ▸ (Finset.mem_filter.mp hw).2)
          simp [hne]]
        simp [q_ram, hu]
    rw [hq_sum, map_sum]
    have hcol_q : ∀ v ∈ Finset.univ.filter (· ∈ T.ramified),
        (modifiedIwasawaMatrix T).mulVecLin (Pi.single v (q_ram v)) = Pi.single v (g v) := by
      intro v hv
      have hv' : v ∈ T.ramified := (Finset.mem_filter.mp hv).2
      rw [rawDivisorLevelMap_ram_col_mulVec T hv' (q_ram v)]
      have hqeq : q_ram v = Classical.choose (hX_ram v hv') := by simp [q_ram, hv']
      rw [hqeq, ← Classical.choose_spec (hX_ram v hv')]
    rw [Finset.sum_congr rfl hcol_q]
    funext u
    rw [Pi.add_apply, Finset.sum_apply]
    by_cases hu : u ∈ T.ramified
    · rw [Finset.sum_eq_single u (fun w _ hne ↦ by simp [Ne.symm hne])
        (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) hm),
        Pi.single_eq_same]
      simp [g_ur, hu]
    · rw [Finset.sum_eq_zero fun w hw ↦ by
        have hne : u ≠ w := fun h ↦ hu (h ▸ (Finset.mem_filter.mp hw).2)
        simp [hne]]
      simp [g_ur, hu]
  have hf_eq : f = (modifiedIwasawaMatrix T).mulVecLin (h_ur + q_ram) + (ramPart + g_ur) := by
    have hfg : f = (modifiedIwasawaMatrix T).mulVecLin h_ur + ramPart + g := by
      simp only [g]; abel
    rw [hfg, hg_split, map_add]
    abel
  change Submodule.mkQ (LinearMap.range (modifiedIwasawaMatrix T).mulVecLin) f ∈ _
  rw [hf_eq, map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
    (LinearMap.mem_range_self _ _), zero_add]
  refine mk_mem_pow_smul_top T n fun v ↦ Ideal.add_mem _ ?_ ?_
  · simp only [ramPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Ideal.sum_mem _ fun u _ ↦ ?_
    exact Ideal.mul_mem_left _ _ (ramLift_mem_maximalIdeal_pow T n u v)
  · by_cases hv : v ∈ T.ramified
    · simp [g_ur, hv]
    · have hgur : g_ur v = g v := by simp [g_ur, hv]
      rw [hgur]
      obtain ⟨q, hq⟩ := (hker_g v).1 hv
      rw [hq]
      exact Ideal.mul_mem_right _ _ (omegaSeries_mem_maximalIdeal_pow n)

/-- The canonical `Λ`-linear isomorphism identifying the projective-limit Picard module
`lim_n (ℤ_[p] ⊗[ℤ] Pic(X_n))` with `picardIwasawaModule T` when `T` is totally ramified
(Proposition 6.11). -/
noncomputable def picardProjLimEquiv {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified) :
    picardProjLim T ≃ₗ[ℤ_[p]⟦X⟧] picardIwasawaModule T := by
  classical
  let Φ : picardIwasawaModule T →ₗ[ℤ_[p]⟦X⟧] picardProjLim T :=
    { toFun := fun x ↦ ⟨fun n ↦ picardIwasawaLevelMap T htot n x,
        (mem_picardProjLim_iff T).mpr fun _ _ h ↦ picardIwasawaLevelMap_comm T htot h x⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ map_add _ x y)
      map_smul' := fun F x ↦ Subtype.ext (funext fun n ↦ map_smul _ F x) }
  have hPhi_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hhaus : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧) (picardIwasawaModule T) :=
      inferInstance
    refine hhaus.haus' x fun n ↦ ?_
    rw [SModEq.zero]
    exact ker_picardIwasawaLevelMap_le T htot n (congrArg (fun z ↦ z.1 n) hx)
  have hPhi_surj : Function.Surjective Φ := by
    intro y
    let pick : ∀ n : ℕ, {x : picardIwasawaModule T // picardIwasawaLevelMap T htot n x = y.1 n} :=
      fun n ↦ ⟨Classical.choose (picardIwasawaLevelMap_surjective T htot n (y.1 n)),
        Classical.choose_spec (picardIwasawaLevelMap_surjective T htot n (y.1 n))⟩
    have hcauchy : ∀ {m n : ℕ}, m ≤ n →
        (pick m).1 ≡ (pick n).1
          [SMOD (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ m •
            (⊤ : Submodule ℤ_[p]⟦X⟧ (picardIwasawaModule T)))] := by
      intro m n hmn
      rw [SModEq.sub_mem]
      have hdiff : picardIwasawaLevelMap T htot m ((pick m).1 - (pick n).1) = 0 := by
        rw [map_sub, (pick m).2, ← picardIwasawaLevelMap_comm T htot hmn, (pick n).2,
          picardProjLim.compat y hmn, sub_self]
      exact ker_picardIwasawaLevelMap_le T htot m hdiff
    have hstep_ex : ∀ (k : ℕ) (prev : T.base.V → ℤ_[p]⟦X⟧),
        Submodule.Quotient.mk prev = (pick k).1 →
        ∃ d ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
            (⊤ : Submodule ℤ_[p]⟦X⟧ (T.base.V → ℤ_[p]⟦X⟧)),
          Submodule.Quotient.mk (prev + d) = (pick (k + 1)).1 := by
      intro k prev hprev
      have hdiff : (pick (k + 1)).1 - (pick k).1 ∈
          IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
            (⊤ : Submodule ℤ_[p]⟦X⟧ (picardIwasawaModule T)) := by
        have h := hcauchy (Nat.le_succ k)
        rw [SModEq.sub_mem] at h
        exact neg_mem_iff.mp (by simpa [neg_sub] using h)
      have hmap : IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
          (⊤ : Submodule ℤ_[p]⟦X⟧ (picardIwasawaModule T)) =
          (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
            (⊤ : Submodule ℤ_[p]⟦X⟧ (T.base.V → ℤ_[p]⟦X⟧))).map
            (Submodule.mkQ (LinearMap.range (modifiedIwasawaMatrix T).mulVecLin)) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [hmap, Submodule.mem_map] at hdiff
      obtain ⟨d, hd_mem, hd_eq⟩ := hdiff
      refine ⟨d, hd_mem, ?_⟩
      change Submodule.mkQ _ (prev + d) = _
      rw [map_add]
      change Submodule.Quotient.mk prev + Submodule.mkQ _ d = _
      rw [hprev, hd_eq, add_sub_cancel]
    let step : ∀ n : ℕ, {f : T.base.V → ℤ_[p]⟦X⟧ // Submodule.Quotient.mk f = (pick n).1} :=
      fun n ↦
        Nat.rec ⟨Classical.choose (Submodule.Quotient.mk_surjective _ (pick 0).1),
            Classical.choose_spec (Submodule.Quotient.mk_surjective _ (pick 0).1)⟩
          (fun k prev ↦
            ⟨prev.1 + Classical.choose (hstep_ex k prev.1 prev.2),
              (Classical.choose_spec (hstep_ex k prev.1 prev.2)).2⟩) n
    have hstep_diff : ∀ k : ℕ,
        (step (k + 1)).1 - (step k).1 ∈
          IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
            (⊤ : Submodule ℤ_[p]⟦X⟧ (T.base.V → ℤ_[p]⟦X⟧)) := fun k ↦ by
      change (step k).1 + Classical.choose (hstep_ex k (step k).1 (step k).2) - (step k).1 ∈ _
      rw [add_sub_cancel_left]
      exact (Classical.choose_spec (hstep_ex k (step k).1 (step k).2)).1
    have hstep_cauchy : ∀ (v : T.base.V) {m n : ℕ}, m ≤ n →
        (step m).1 v ≡ (step n).1 v [SMOD IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ m •
          (⊤ : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)] := by
      intro v m n hmn
      induction n with
      | zero => obtain rfl := Nat.le_zero.mp hmn; exact SModEq.refl _
      | succ k ih =>
        rcases eq_or_lt_of_le hmn with rfl | hlt
        · exact SModEq.refl _
        · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
          refine (ih hmk).trans ?_
          rw [SModEq.sub_mem]
          have hmem : (step k).1 - (step (k + 1)).1 ∈
              IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
                (⊤ : Submodule ℤ_[p]⟦X⟧ (T.base.V → ℤ_[p]⟦X⟧)) := by
            simpa [neg_sub] using (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
              (⊤ : Submodule ℤ_[p]⟦X⟧ (T.base.V → ℤ_[p]⟦X⟧))).neg_mem (hstep_diff k)
          have hle : IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k ≤
              IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ m := Ideal.pow_le_pow_right hmk
          have hpi : ∀ z ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
                (⊤ : Submodule ℤ_[p]⟦X⟧ (T.base.V → ℤ_[p]⟦X⟧)),
              z v ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ m •
                (⊤ : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧) := by
            intro z hz
            refine Submodule.smul_induction_on hz (fun r hr g _ ↦ ?_)
              (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
            exact Submodule.smul_mem_smul (hle hr) trivial
          exact hpi _ hmem
    have hpre : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧) ℤ_[p]⟦X⟧ := inferInstance
    let L_vec : T.base.V → ℤ_[p]⟦X⟧ := fun v ↦
      Classical.choose (hpre.prec' (fun n ↦ (step n).1 v) (hstep_cauchy v))
    have hL_vec : ∀ v n, (step n).1 v ≡ L_vec v [SMOD IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ n •
        (⊤ : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)] := fun v n ↦
      Classical.choose_spec (hpre.prec' (fun k ↦ (step k).1 v) (hstep_cauchy v)) n
    let L : picardIwasawaModule T := Submodule.Quotient.mk L_vec
    refine ⟨L, Subtype.ext (funext fun m ↦ ?_)⟩
    have hm_fin : Module.Finite ℤ_[p]⟦X⟧ (PicardPadic T m) :=
      Module.Finite.of_surjective (picardIwasawaLevelMap T htot m)
        (picardIwasawaLevelMap_surjective T htot m)
    have hm_haus : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧) (PicardPadic T m) :=
      inferInstance
    change picardIwasawaLevelMap T htot m L = y.1 m
    rw [← sub_eq_zero]
    refine hm_haus.haus' _ fun r ↦ ?_
    rw [SModEq.zero]
    let k := max r m
    have hkm : m ≤ k := le_max_right r m
    have hkr : r ≤ k := le_max_left r m
    have hdiff_k : (pick k).1 - L ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
        (⊤ : Submodule ℤ_[p]⟦X⟧ (picardIwasawaModule T)) := by
      rw [← (step k).2, ← Submodule.Quotient.mk_sub]
      refine mk_mem_pow_smul_top T k fun v ↦ ?_
      have hv := SModEq.sub_mem.mp (hL_vec v k)
      simpa [Ideal.smul_top_eq_map] using hv
    have hsurj_top : Submodule.map (picardIwasawaLevelMap T htot m) ⊤ = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr (picardIwasawaLevelMap_surjective T htot m)]
    have hmap_diff : picardIwasawaLevelMap T htot m ((pick k).1 - L) ∈
        IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k •
          (⊤ : Submodule ℤ_[p]⟦X⟧ (PicardPadic T m)) := by
      rw [← hsurj_top, ← Submodule.map_smul'', Submodule.mem_map]
      exact ⟨(pick k).1 - L, hdiff_k, rfl⟩
    have hval_diff : picardIwasawaLevelMap T htot m ((pick k).1 - L) =
        y.1 m - picardIwasawaLevelMap T htot m L := by
      rw [map_sub, ← picardIwasawaLevelMap_comm T htot hkm, (pick k).2,
        picardProjLim.compat y hkm]
    have hpow : IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ k ≤
        IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ r := Ideal.pow_le_pow_right hkr
    have hsub : y.1 m - picardIwasawaLevelMap T htot m L ∈
        IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ r •
          (⊤ : Submodule ℤ_[p]⟦X⟧ (PicardPadic T m)) :=
      (Submodule.smul_mono_left hpow) (hval_diff ▸ hmap_diff)
    simpa [neg_sub] using (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ ^ r •
      (⊤ : Submodule ℤ_[p]⟦X⟧ (PicardPadic T m))).neg_mem hsub
  exact (LinearEquiv.ofBijective Φ ⟨hPhi_inj, hPhi_surj⟩).symm

private noncomputable def picardPadicDegRaw {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) :
    TensorProduct ℤ ℤ_[p] (PicardGroup (T.layerGraph n)) →ₗ[ℤ_[p]] ℤ_[p] :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun x ↦ c * (picardDegHom (T.layerGraph n) x : ℤ_[p])
          map_add' := fun x₁ x₂ ↦ by simp [map_add, mul_add]
          map_smul' := fun k x ↦ by simp [zsmul_eq_mul]; ring }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ by simp [add_mul]
      map_smul' := fun r c ↦ LinearMap.ext fun x ↦ by simp [smul_eq_mul, mul_assoc] }

private lemma picardPadicDegRaw_levelRepAlgHom {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) (F : ℤ_[p]⟦X⟧)
    (t : TensorProduct ℤ ℤ_[p] (PicardGroup (T.layerGraph n))) :
    picardPadicDegRaw T n (levelRepAlgHom p n (picardRep (layerDeckAction T n)) F t) =
      PowerSeries.constantCoeff F * picardPadicDegRaw T n t := by
  rw [← augCoeffHom_levelCoordinate n F, levelRepAlgHom_apply]
  let r := TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n F
  change picardPadicDegRaw T n (levelRepGroupAlgHom p n (picardRep (layerDeckAction T n)) r t) =
    augCoeffHom p n r * picardPadicDegRaw T n t
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
  | single g a =>
    rw [augCoeffHom_single]
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      rw [levelRepGroupAlgHom_single]
      obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hdeg : picardDegHom (T.layerGraph n)
          (picardRep (layerDeckAction T n) g (QuotientAddGroup.mk D)) =
          picardDegHom (T.layerGraph n) (QuotientAddGroup.mk D) := by
        change picardDegHom (T.layerGraph n) (QuotientAddGroup.mk
          (divisorRep (layerDeckAction T n) g D)) = _
        rw [picardDegHom_mk, picardDegHom_mk, degHom_divisorRep]
      simp [picardPadicDegRaw, hdeg, mul_assoc]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]

private noncomputable def picardPadicAug {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) :
    PicardPadic T n →ₗ[ℤ_[p]⟦X⟧] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) where
  toFun x := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
    (PowerSeries.C (picardPadicDegRaw T n x.val))
  map_add' x y := by rw [picardPadic_add_val, map_add, map_add, map_add]
  map_smul' F x := by
    rw [RingHom.id_apply, picardPadic_smul_val, picardPadicDegRaw_levelRepAlgHom, map_mul]
    change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
        (PowerSeries.C (PowerSeries.constantCoeff F) *
          PowerSeries.C (picardPadicDegRaw T n x.val)) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
        (F * PowerSeries.C (picardPadicDegRaw T n x.val))
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hdiff : PowerSeries.C (PowerSeries.constantCoeff F) *
          PowerSeries.C (picardPadicDegRaw T n x.val) -
        F * PowerSeries.C (picardPadicDegRaw T n x.val) =
        -(F - PowerSeries.C (PowerSeries.constantCoeff F)) *
          PowerSeries.C (picardPadicDegRaw T n x.val) := by ring
    rw [hdiff]
    refine Ideal.mul_mem_right _ _ (Submodule.neg_mem _ ?_)
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      sub_self]

private noncomputable def picardProjLimAug {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] :
    picardProjLim T →ₗ[ℤ_[p]⟦X⟧] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) where
  toFun x := picardPadicAug T 0 (x.1 0)
  map_add' x y := map_add (picardPadicAug T 0) (x.1 0) (y.1 0)
  map_smul' F x := map_smul (picardPadicAug T 0) F (x.1 0)

private lemma picardProjLimAug_comp_symm {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified)
    (y : picardIwasawaModule T) :
    picardProjLimAug T ((picardProjLimEquiv T htot).symm y) = picardDegreeMap T y := by
  classical
  change picardPadicAug T 0 (picardIwasawaLevelMap T htot 0 y) = picardDegreeMap T y
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change picardPadicAug T 0 (picardLevelMap T 0 f) =
    picardDegreeMap T (Submodule.mkQ (LinearMap.range (modifiedIwasawaMatrix T).mulVecLin) f)
  have hf : f = ∑ v : T.base.V, f v • (Pi.single v (1 : ℤ_[p]⟦X⟧) : T.base.V → ℤ_[p]⟦X⟧) := by
    funext w; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp_rw [LinearMap.map_smul]
  congr 1
  have hsing : (picardLevelMap T 0 (Pi.single v (1 : ℤ_[p]⟦X⟧))).val =
      (1 : ℤ_[p]) ⊗ₜ[ℤ] QuotientAddGroup.mk (Finsupp.single (mkLayerV T 0 v 1) (1 : ℤ)) := by
    change (∑ w : T.base.V, ((Pi.single v (1 : ℤ_[p]⟦X⟧) : T.base.V → ℤ_[p]⟦X⟧) w) •
      (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] QuotientAddGroup.mk (Finsupp.single (mkLayerV T 0 w 1) (1 : ℤ))⟩ :
        PicardPadic T 0)).val = _
    rw [Finset.sum_eq_single v (fun _ _ hw ↦ by simp [Pi.single_eq_of_ne hw])
      (fun h' ↦ absurd (Finset.mem_univ v) h'), Pi.single_eq_same, one_smul]
  rw [Submodule.mkQ_apply, picardDegreeMap_mk_single]
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
      (PowerSeries.C (picardPadicDegRaw T 0 (picardLevelMap T 0 (Pi.single v 1)).val)) =
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) 1
  rw [hsing]
  simp [picardPadicDegRaw, picardDegHom_mk, degHom_apply]

private noncomputable def picardRetract {Γ : SerreGraph} [LocallyFinite Γ] (x₀ : Γ.V) :
    PicardGroup Γ →+ JacobianGroup Γ :=
  QuotientAddGroup.lift (principalDivisors Γ)
    { toFun := fun D ↦ QuotientAddGroup.mk ⟨D - (degHom Γ D) • Finsupp.single x₀ (1 : ℤ), by
        rw [mem_divisorZero_iff, map_sub, map_zsmul, degHom_single, smul_eq_mul, mul_one,
          sub_self]⟩
      map_zero' := by simp
      map_add' := fun D₁ D₂ ↦ by
        rw [← QuotientAddGroup.mk_add]
        congr 1; apply Subtype.ext
        simp only [AddSubgroup.coe_add, map_add, add_smul]
        abel }
    fun D hD ↦ by
      rw [AddMonoidHom.mem_ker]
      change (QuotientAddGroup.mk
        (⟨D - (degHom Γ D) • Finsupp.single x₀ (1 : ℤ), _⟩ : DivisorZero Γ) : JacobianGroup Γ) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have hdeg : degHom Γ D = 0 := principalDivisors_le_divisorZero Γ hD
      simpa [hdeg] using hD

private lemma picardRetract_jacobianToPicard {Γ : SerreGraph} [LocallyFinite Γ] (x₀ : Γ.V)
    (y : JacobianGroup Γ) :
    picardRetract x₀ (jacobianToPicard Γ y) = y := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y
  change QuotientAddGroup.mk ⟨D.1 - (degHom Γ D.1) • Finsupp.single x₀ (1 : ℤ), _⟩ =
    QuotientAddGroup.mk D
  congr 1; apply Subtype.ext
  have hdeg : degHom Γ D.1 = 0 := mem_divisorZero_iff.mp D.2
  simp [hdeg]

private lemma jacobianToPicard_picardRetract {Γ : SerreGraph} [LocallyFinite Γ] (x₀ : Γ.V)
    (z : PicardGroup Γ) :
    jacobianToPicard Γ (picardRetract x₀ z) =
      z - (picardDegHom Γ z) • QuotientAddGroup.mk (Finsupp.single x₀ (1 : ℤ)) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective z
  change QuotientAddGroup.mk (D - (degHom Γ D) • Finsupp.single x₀ (1 : ℤ)) =
    QuotientAddGroup.mk D - (degHom Γ D) • QuotientAddGroup.mk (Finsupp.single x₀ (1 : ℤ))
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul]

private lemma picardPadicDegRaw_transition {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (x : PicardPadic T n) :
    picardPadicDegRaw T m (picardPadicTransition T h x).val = picardPadicDegRaw T n x.val := by
  rw [picardPadicTransition_val]
  induction x.val using TensorProduct.inductionOn with
  | tmul c y =>
    simp [picardPadicDegRaw, LinearMap.lTensor_tmul, picardDegHom_picardTransition]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The canonical `Λ`-linear isomorphism identifying the projective-limit Jacobian module
`lim_n (ℤ_[p] ⊗[ℤ] Jac(X_n))` with `jacobianIwasawaModule T` when `T` is totally ramified
(Corollary 6.13 / Section 6.3). -/
noncomputable def jacobianProjLimEquiv {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] (htot : T.IsTotallyRamified) :
    jacobianProjLim T ≃ₗ[ℤ_[p]⟦X⟧] jacobianIwasawaModule T := by
  by_cases hV : IsEmpty T.base.V
  · have hE : ∀ n : ℕ, IsEmpty (T.layerGraph n).V := fun n ↦ ⟨fun v ↦ hV.false v.1⟩
    have hSubJac : Subsingleton (jacobianProjLim T) := by
      refine ⟨fun x y ↦ Subtype.ext (funext fun n ↦ ?_)⟩
      ext
      have := hE n
      have hsub : Subsingleton (JacobianGroup (T.layerGraph n)) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨D₁, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨D₂, rfl⟩ := QuotientAddGroup.mk_surjective b
        congr 1; apply Subtype.ext; ext v; exact False.elim ((hE n).false v)
      rw [Subsingleton.elim (x.1 n).val 0, Subsingleton.elim (y.1 n).val 0]
    have hSubMod : Subsingleton (jacobianIwasawaModule T) := by
      refine ⟨fun a b ↦ Subtype.ext (Submodule.Quotient.mk_surjective _ a.1 |>.elim fun f hf ↦
        Submodule.Quotient.mk_surjective _ b.1 |>.elim fun g hg ↦ ?_)⟩
      have hfg : f = g := funext fun v ↦ False.elim (hV.false v)
      rw [← hf, ← hg, hfg]
    exact
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun x ↦ Subsingleton.elim _ x
        right_inv := fun y ↦ Subsingleton.elim _ y }
  · rw [not_isEmpty_iff] at hV
    let v₀ : T.base.V := Classical.arbitrary T.base.V
    let ret : ∀ n : ℕ, TensorProduct ℤ ℤ_[p] (PicardGroup (T.layerGraph n)) →ₗ[ℤ_[p]]
        TensorProduct ℤ ℤ_[p] (JacobianGroup (T.layerGraph n)) :=
      fun n ↦ (picardRetract (mkLayerV T n v₀ 1)).toIntLinearMap.baseChange ℤ_[p]
    have hret_left : ∀ (n : ℕ) (z : JacobianPadic T n),
        ret n (jacobianToPicardPadic T n z).val = z.val := fun n z ↦ by
      rw [jacobianToPicardPadic_val]
      induction z.val using TensorProduct.inductionOn with
      | tmul c y =>
        simp [ret, LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
          picardRetract_jacobianToPicard]
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hj_inj_n : ∀ n : ℕ, Function.Injective (jacobianToPicardPadic T n) := fun n a b hab ↦ by
      ext
      have h := congrArg (fun x ↦ ret n x.val) hab
      rwa [hret_left n a, hret_left n b] at h
    have hj_inj : Function.Injective (jacobianProjLimToPicardProjLim T) := fun a b hab ↦ by
      refine Subtype.ext (funext fun n ↦ hj_inj_n n ?_)
      have h := congrArg (fun z ↦ z.1 n) hab
      rwa [jacobianProjLimToPicardProjLim_apply_val,
        jacobianProjLimToPicardProjLim_apply_val] at h
    have hker_aug : LinearMap.ker (picardProjLimAug T) =
        LinearMap.range (jacobianProjLimToPicardProjLim T) := by
      ext y
      constructor
      · intro hy
        have haug0 : picardPadicDegRaw T 0 (y.1 0).val = 0 := by
          have h0 : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
              (PowerSeries.C (picardPadicDegRaw T 0 (y.1 0).val)) = 0 := hy
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
            PowerSeries.constantCoeff_C] at h0
          exact h0
        have hdegn : ∀ n : ℕ, picardPadicDegRaw T n (y.1 n).val = 0 := fun n ↦ by
          rw [← picardPadicDegRaw_transition T (Nat.zero_le n) (y.1 n),
            picardProjLim.compat y (Nat.zero_le n), haug0]
        let zfun : ∀ n : ℕ, JacobianPadic T n := fun n ↦ ⟨ret n (y.1 n).val⟩
        have hz_eq : ∀ n : ℕ, jacobianToPicardPadic T n (zfun n) = y.1 n := fun n ↦ by
          ext
          rw [jacobianToPicardPadic_val]
          have hid : ∀ t : TensorProduct ℤ ℤ_[p] (PicardGroup (T.layerGraph n)),
              LinearMap.lTensor ℤ_[p] (jacobianToPicard (T.layerGraph n)).toIntLinearMap
                  (ret n t) =
                t - (picardPadicDegRaw T n t) ⊗ₜ[ℤ]
                  QuotientAddGroup.mk (Finsupp.single (mkLayerV T n v₀ 1) (1 : ℤ)) := by
            intro t
            induction t using TensorProduct.inductionOn with
            | tmul c q =>
              simp only [ret, LinearMap.baseChange_tmul, LinearMap.lTensor_tmul,
                AddMonoidHom.coe_toIntLinearMap, jacobianToPicard_picardRetract,
                TensorProduct.tmul_sub]
              rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm]
              rfl
            | add t₁ t₂ h₁ h₂ =>
              simp only [map_add, h₁, h₂, TensorProduct.add_tmul]
              abel
          rw [hid, hdegn n, TensorProduct.zero_tmul, sub_zero]
        refine ⟨⟨zfun, (mem_jacobianProjLim_iff T).mpr fun m n hmn ↦ hj_inj_n m ?_⟩,
          Subtype.ext (funext fun n ↦ ?_)⟩
        · have hcomm : jacobianToPicardPadic T m (jacobianPadicTransition T hmn (zfun n)) =
              picardPadicTransition T hmn (jacobianToPicardPadic T n (zfun n)) := by
            ext
            rw [jacobianToPicardPadic_val, jacobianPadicTransition_val, picardPadicTransition_val,
              jacobianToPicardPadic_val, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
              ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
            refine LinearMap.congr_fun (congrArg (LinearMap.lTensor ℤ_[p]) ?_) (zfun n).val
            ext D; exact (jacobianToPicard_picardTransition T hmn D).symm
          rw [hcomm, hz_eq n, hz_eq m, picardProjLim.compat y hmn]
        · rw [jacobianProjLimToPicardProjLim_apply_val]; exact hz_eq n
      · rintro ⟨z, rfl⟩
        rw [LinearMap.mem_ker]
        change picardPadicAug T 0 ((jacobianProjLimToPicardProjLim T z).1 0) = 0
        rw [jacobianProjLimToPicardProjLim_apply_val]
        have hdeg0 : picardPadicDegRaw T 0 (jacobianToPicardPadic T 0 (z.1 0)).val = 0 := by
          rw [jacobianToPicardPadic_val]
          induction (z.1 0).val using TensorProduct.inductionOn with
          | tmul c j =>
            obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective j
            have hd : picardDegHom (T.layerGraph 0)
                (jacobianToPicard (T.layerGraph 0) (QuotientAddGroup.mk D)) = 0 := by
              change picardDegHom (T.layerGraph 0) (QuotientAddGroup.mk D.1) = 0
              rw [picardDegHom_mk]
              exact mem_divisorZero_iff.mp D.2
            simp [picardPadicDegRaw, LinearMap.lTensor_tmul, hd]
          | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
            (PowerSeries.C (picardPadicDegRaw T 0 (jacobianToPicardPadic T 0 (z.1 0)).val)) = 0
        rw [hdeg0, map_zero, map_zero]
    let e₁ : jacobianProjLim T ≃ₗ[ℤ_[p]⟦X⟧] LinearMap.ker (picardProjLimAug T) :=
      (LinearEquiv.ofInjective (jacobianProjLimToPicardProjLim T) hj_inj).trans
        (LinearEquiv.ofEq _ _ hker_aug.symm)
    let e₂ : LinearMap.ker (picardProjLimAug T) ≃ₗ[ℤ_[p]⟦X⟧] jacobianIwasawaModule T :=
      { toFun := fun x ↦ ⟨picardProjLimEquiv T htot x.1, by
          rw [LinearMap.mem_ker, ← picardProjLimAug_comp_symm T htot,
            LinearEquiv.symm_apply_apply]
          exact x.2⟩
        invFun := fun y ↦ ⟨(picardProjLimEquiv T htot).symm y.1, by
          rw [LinearMap.mem_ker, picardProjLimAug_comp_symm T htot]
          exact y.2⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add (picardProjLimEquiv T htot) x₁.1 x₂.1)
        map_smul' := fun F x ↦ Subtype.ext (map_smul (picardProjLimEquiv T htot) F x.1)
        left_inv := fun x ↦ Subtype.ext ((picardProjLimEquiv T htot).symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext ((picardProjLimEquiv T htot).apply_symm_apply y.1) }
    exact e₁.trans e₂

end ProjLimEquiv

end Papers.arxiv_2508_15677
