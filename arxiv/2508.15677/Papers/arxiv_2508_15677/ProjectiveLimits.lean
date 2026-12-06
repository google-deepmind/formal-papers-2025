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

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2508_15677.TowerMatrices
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Projective-Limit Picard and Jacobian Modules for Branched `ℤ_p`-Towers

This module constructs the covering transition homomorphisms and projective-limit `Λ`-modules
`Pic_Λ(X_∞) = lim_n (ℤ_[p] ⊗[ℤ] Pic(X_n))` and `Jac_Λ(X_∞) = lim_n (ℤ_[p] ⊗[ℤ] Jac(X_n))`
attached to a branched `ℤ_p`-tower `T` of finite graphs:

1. **Divisor pushforward and covering transitions**: `divPushforward`, `divZeroPushforward`,
   `picardTransition`, and `jacobianTransition` along `layerTransition T h`.
2. **`Λ`-module structure at level `n`**: `levelRepAlgHom`, `PicardPadic`, `JacobianPadic`, and
   `Λ`-linear transitions `picardPadicTransition` and `jacobianPadicTransition`.
3. **Projective limits**: `picardProjLim`, `jacobianProjLim`, `jacobianToPicardPadic`, and
   `jacobianProjLimToPicardProjLim`.
-/

public section

open IsLocalRing PowerSeries TauCeti
open scoped PowerSeries TensorProduct

namespace Papers.arxiv_2508_15677

/-! ### 1. Divisor Pushforward and Covering Transitions -/

/-- Pushforward of divisors along a morphism of Serre graphs. -/
noncomputable def divPushforward {Γ Δ : SerreGraph} (f : Γ.Hom Δ) : Divisor Γ →+ Divisor Δ :=
  (Finsupp.lmapDomain ℤ ℤ f.mapV).toAddMonoidHom

@[simp] theorem divPushforward_single {Γ Δ : SerreGraph} (f : Γ.Hom Δ) (v : Γ.V) (c : ℤ) :
    divPushforward f (Finsupp.single v c) = Finsupp.single (f.mapV v) c := by
  simp [divPushforward]

theorem degHom_divPushforward {Γ Δ : SerreGraph} (f : Γ.Hom Δ) (D : Divisor Γ) :
    degHom Δ (divPushforward f D) = degHom Γ D := by
  rw [degHom_apply, degHom_apply, divPushforward, LinearMap.toAddMonoidHom_coe,
    Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

/-- Pushforward of degree-zero divisors along a morphism of Serre graphs. -/
noncomputable def divZeroPushforward {Γ Δ : SerreGraph} (f : Γ.Hom Δ) :
    DivisorZero Γ →+ DivisorZero Δ where
  toFun D := ⟨divPushforward f D.1, by rw [mem_divisorZero_iff, degHom_divPushforward]; exact D.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' D₁ D₂ := Subtype.ext (map_add _ _ _)

private lemma divPushforward_layerTransition_divHom_single {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (x : (T.layerGraph n).V) :
    divPushforward (layerTransition T h) (divHom (T.layerGraph n) (Finsupp.single x 1)) =
      (Nat.card ↑(T.layerInertiaSubgroup n x.1 ⊓ (padicQuotientTransition p h).ker) : ℤ) •
        divHom (T.layerGraph m) (Finsupp.single ((layerTransition T h).mapV x) 1) := by
  let f := layerTransition T h
  let y := f.mapV x
  let S := T.layerInertiaSubgroup n x.1 ⊓ (padicQuotientTransition p h).ker
  rw [divHom_single_eq_sum_darts (T.layerGraph n), divHom_single_eq_sum_darts (T.layerGraph m),
    map_sum, Finset.smul_sum]
  classical
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective x.2
  have hmaps : ∀ e ∈ incidentDarts (T.layerGraph n) x,
      f.mapE e ∈ incidentDarts (T.layerGraph m) y := fun e he ↦
    mem_incidentDarts.mpr ((f.map_src e).symm ▸ congrArg f.mapV (mem_incidentDarts.mp he))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have hsum : ∑ e ∈ (incidentDarts (T.layerGraph n) x).filter (fun e ↦ f.mapE e = e'),
        divPushforward f (Finsupp.single x 1 - Finsupp.single ((T.layerGraph n).tgt e) 1) =
      (((incidentDarts (T.layerGraph n) x).filter (fun e ↦ f.mapE e = e')).card : ℤ) •
        (Finsupp.single y 1 - Finsupp.single ((T.layerGraph m).tgt e') 1) := by
    have hconst : ∑ e ∈ (incidentDarts (T.layerGraph n) x).filter (fun e ↦ f.mapE e = e'),
          divPushforward f (Finsupp.single x 1 - Finsupp.single ((T.layerGraph n).tgt e) 1) =
        ∑ _e ∈ (incidentDarts (T.layerGraph n) x).filter (fun e ↦ f.mapE e = e'),
          (Finsupp.single y 1 - Finsupp.single ((T.layerGraph m).tgt e') 1) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hfe : f.mapE e = e' := (Finset.mem_filter.mp he).2
      rw [map_sub, divPushforward_single, divPushforward_single, ← hfe, f.map_tgt]
    rw [hconst, Finset.sum_const, natCast_zsmul]
  rw [hsum]
  congr 1
  rcases e' with ⟨d', g'⟩
  have hsrc' : (T.layerGraph m).src (d', g') = y := mem_incidentDarts.mp he'
  have hd' : T.base.src d' = x.1 := congrArg Sigma.fst hsrc'
  have hg'q : (g' : Multiplicative (ZMod (p ^ m)) ⧸ T.layerInertiaSubgroup m x.1) =
      QuotientGroup.mk (padicQuotientTransition p h g₀) := by
    have hheq : (QuotientGroup.mk g' :
        Multiplicative (ZMod (p ^ m)) ⧸ T.layerInertiaSubgroup m (T.base.src d')) ≍ y.2 :=
      (Sigma.ext_iff.mp hsrc').2
    rw [hd'] at hheq
    have hxmk : y.2 = QuotientGroup.mk (padicQuotientTransition p h g₀) := by
      change QuotientGroup.map _ _ (padicQuotientTransition p h) _ x.2 = _
      rw [← hg₀]; rfl
    exact (eq_of_heq hheq).trans hxmk
  have hk' : (padicQuotientTransition p h g₀)⁻¹ * g' ∈ T.layerInertiaSubgroup m x.1 :=
    QuotientGroup.eq.mp hg'q.symm
  rw [← T.map_layerInertiaSubgroup h x.1] at hk'
  obtain ⟨k₀, hk₀I, hk₀⟩ := Subgroup.mem_map.mp hk'
  let a := g₀ * k₀
  have ha_q : (a : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n x.1) = x.2 := by
    rw [← hg₀, QuotientGroup.eq]
    simpa [a, mul_assoc] using (T.layerInertiaSubgroup n x.1).inv_mem hk₀I
  have ha_t : padicQuotientTransition p h a = g' := by
    simp only [a, map_mul, hk₀, mul_inv_cancel_left]
  let fib := (incidentDarts (T.layerGraph n) x).filter (fun e ↦ f.mapE e = (d', g'))
  let _ : Fintype S := Fintype.ofFinite S
  rw [← Fintype.card_coe fib, Nat.card_eq_fintype_card]
  refine congrArg (Nat.cast : ℕ → ℤ) (Fintype.card_congr (α := fib) (β := S)
    { toFun := fun ⟨e, he⟩ ↦ by
        rw [Finset.mem_filter, mem_incidentDarts] at he
        have hdg : e.1 = d' ∧ padicQuotientTransition p h e.2 = g' := Prod.ext_iff.mp he.2
        have hq : (e.2 : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n x.1) =
            QuotientGroup.mk a := by
          have hheq : (QuotientGroup.mk e.2 :
              Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n (T.base.src e.1)) ≍ x.2 :=
            (Sigma.ext_iff.mp he.1).2
          rw [hdg.1, hd'] at hheq
          exact (eq_of_heq hheq).trans ha_q.symm
        refine ⟨a⁻¹ * e.2, QuotientGroup.eq.mp hq.symm, ?_⟩
        change a⁻¹ * e.2 ∈ (padicQuotientTransition p h).ker
        rw [MonoidHom.mem_ker, map_mul, map_inv, ha_t, hdg.2, inv_mul_cancel]
      invFun := fun ⟨c, hc⟩ ↦
        let e : (T.layerGraph n).E := (d', a * c)
        ⟨e, by
          rw [Finset.mem_filter, mem_incidentDarts]
          refine ⟨Sigma.ext hd' ?_, Prod.ext rfl ?_⟩
          · change (QuotientGroup.mk (a * c) :
              Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n (T.base.src d')) ≍ x.2
            rw [hd']
            exact heq_of_eq (((QuotientGroup.eq.mpr (by simpa using hc.1)).symm).trans ha_q)
          · dsimp only [f]; rw [layerTransition_mapE]
            dsimp only [e]; rw [map_mul, ha_t, MonoidHom.mem_ker.mp hc.2, mul_one]⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        rw [Finset.mem_filter] at he
        exact Subtype.ext (Prod.ext (Prod.ext_iff.mp he.2).1.symm (mul_inv_cancel_left a e.2))
      right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (inv_mul_cancel_left a c) })

private lemma divPushforward_layerTransition_mem_principalDivisors {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.E] {m n : ℕ} (h : m ≤ n) {D : Divisor (T.layerGraph n)}
    (hD : D ∈ principalDivisors (T.layerGraph n)) :
    divPushforward (layerTransition T h) D ∈ principalDivisors (T.layerGraph m) := by
  rw [← range_divHom] at hD ⊢
  obtain ⟨E, rfl⟩ := hD
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E₁ E₂ h₁ h₂ => simp only [map_add]; exact AddSubgroup.add_mem _ h₁ h₂
  | single x c =>
    rw [show Finsupp.single x c = c • Finsupp.single x 1 by simp, map_zsmul, map_zsmul,
      divPushforward_layerTransition_divHom_single]
    exact AddSubgroup.zsmul_mem _
      (AddSubgroup.zsmul_mem _ (AddMonoidHom.mem_range.mpr ⟨Finsupp.single _ 1, rfl⟩) _) _

/-- Covering transition homomorphism `Pic(X_n) →+ Pic(X_m)` for `m ≤ n`. -/
noncomputable def picardTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    {m n : ℕ} (h : m ≤ n) : PicardGroup (T.layerGraph n) →+ PicardGroup (T.layerGraph m) :=
  QuotientAddGroup.map (principalDivisors (T.layerGraph n)) (principalDivisors (T.layerGraph m))
    (divPushforward (layerTransition T h)) fun _ hD ↦
      divPushforward_layerTransition_mem_principalDivisors T h hD

@[simp] theorem picardTransition_mk {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    {m n : ℕ} (h : m ≤ n) (D : Divisor (T.layerGraph n)) :
    picardTransition T h (QuotientAddGroup.mk D) =
      QuotientAddGroup.mk (divPushforward (layerTransition T h) D) :=
  QuotientAddGroup.map_mk _ _ (divPushforward (layerTransition T h)) _ D

@[simp] theorem picardDegHom_picardTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (x : PicardGroup (T.layerGraph n)) :
    picardDegHom (T.layerGraph m) (picardTransition T h x) = picardDegHom (T.layerGraph n) x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [picardTransition_mk, picardDegHom_mk, picardDegHom_mk, degHom_divPushforward]

/-- Covering transition homomorphism `Jac(X_n) →+ Jac(X_m)` for `m ≤ n`. -/
noncomputable def jacobianTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    {m n : ℕ} (h : m ≤ n) : JacobianGroup (T.layerGraph n) →+ JacobianGroup (T.layerGraph m) :=
  QuotientAddGroup.map (principalDivisorsZero (T.layerGraph n))
    (principalDivisorsZero (T.layerGraph m)) (divZeroPushforward (layerTransition T h))
    fun _ hD ↦ divPushforward_layerTransition_mem_principalDivisors T h hD

@[simp] theorem jacobianTransition_mk {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (D : DivisorZero (T.layerGraph n)) :
    jacobianTransition T h (QuotientAddGroup.mk D) =
      QuotientAddGroup.mk (divZeroPushforward (layerTransition T h) D) :=
  QuotientAddGroup.map_mk _ _ (divZeroPushforward (layerTransition T h)) _ D

@[simp] theorem jacobianToPicard_picardTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (x : JacobianGroup (T.layerGraph n)) :
    picardTransition T h (jacobianToPicard (T.layerGraph n) x) =
      jacobianToPicard (T.layerGraph m) (jacobianTransition T h x) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  change picardTransition T h (QuotientAddGroup.mk D.1) =
    jacobianToPicard (T.layerGraph m) (jacobianTransition T h (QuotientAddGroup.mk D))
  rw [picardTransition_mk, jacobianTransition_mk]
  rfl

/-! ### 2. `Λ`-Module Actions and Projective-Limit Modules -/

/-- Level-`n` group-algebra representation `ℤ_[p][ℤ/pⁿ] →ₐ[ℤ_[p]] End_{ℤ_[p]}(ℤ_[p] ⊗[ℤ] M)`
induced by a `ℤ`-linear representation of `Multiplicative (ZMod (p ^ n))` on `M`. -/
noncomputable def levelRepGroupAlgHom (p : ℕ) [Fact p.Prime] (n : ℕ) {M : Type*} [AddCommGroup M]
    (ρ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M) :
    MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n))) →ₐ[ℤ_[p]]
      Module.End ℤ_[p] (TensorProduct ℤ ℤ_[p] M) :=
  MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] (TensorProduct ℤ ℤ_[p] M))
    (Multiplicative (ZMod (p ^ n)))
    { toFun := fun g ↦ (ρ g).baseChange ℤ_[p]
      map_one' := by rw [map_one, Module.End.one_eq_id, LinearMap.baseChange_id]; rfl
      map_mul' := fun g h ↦ by
        rw [map_mul, Module.End.mul_eq_comp, LinearMap.baseChange_comp]; rfl }

/-- Level-`n` Iwasawa algebra representation `ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] End_{ℤ_[p]}(ℤ_[p] ⊗[ℤ] M)`. -/
noncomputable def levelRepAlgHom (p : ℕ) [Fact p.Prime] (n : ℕ) {M : Type*} [AddCommGroup M]
    (ρ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M) :
    ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] Module.End ℤ_[p] (TensorProduct ℤ ℤ_[p] M) :=
  (levelRepGroupAlgHom p n ρ).comp
    (TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n)

theorem levelRepAlgHom_apply (p : ℕ) [Fact p.Prime] (n : ℕ) {M : Type*} [AddCommGroup M]
    (ρ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M) (F : ℤ_[p]⟦X⟧)
    (t : TensorProduct ℤ ℤ_[p] M) :
    levelRepAlgHom p n ρ F t =
      levelRepGroupAlgHom p n ρ
        (TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n F) t := by
  rfl

theorem levelRepGroupAlgHom_single (p : ℕ) [Fact p.Prime] (n : ℕ) {M : Type*} [AddCommGroup M]
    (ρ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M) (g : Multiplicative (ZMod (p ^ n)))
    (a c : ℤ_[p]) (m : M) :
    levelRepGroupAlgHom p n ρ (MonoidAlgebra.single g a) (c ⊗ₜ[ℤ] m) = (a * c) ⊗ₜ[ℤ] ρ g m := by
  have h1 : (MonoidAlgebra.single g a : MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n)))) =
      a • MonoidAlgebra.single g 1 := by simp [MonoidAlgebra.smul_single]
  rw [h1, map_smul, LinearMap.smul_apply, levelRepGroupAlgHom, MonoidAlgebra.lift_single,
    MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    one_smul, TensorProduct.smul_tmul', smul_eq_mul]

theorem levelRepAlgHom_C (p : ℕ) [Fact p.Prime] (n : ℕ) {M : Type*} [AddCommGroup M]
    (ρ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M) (a : ℤ_[p])
    (t : TensorProduct ℤ ℤ_[p] M) :
    levelRepAlgHom p n ρ (PowerSeries.C a) t = a • t := by
  rw [levelRepAlgHom, AlgHom.comp_apply, TauCeti.Iwasawa.levelCoordinate_C]
  induction t using TensorProduct.inductionOn with
  | tmul c m =>
    rw [levelRepGroupAlgHom_single, map_one, Module.End.one_eq_id, LinearMap.id_apply,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]

theorem levelRepAlgHom_padicGroup (p : ℕ) [Fact p.Prime] (n : ℕ) {M : Type*} [AddCommGroup M]
    (ρ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M) (g : Multiplicative ℤ_[p])
    (t : TensorProduct ℤ ℤ_[p] M) :
    levelRepAlgHom p n ρ (padicGroupToPowerSeries p g) t =
      LinearMap.lTensor ℤ_[p] (ρ (padicQuotientProj p n g)) t := by
  rw [levelRepAlgHom, AlgHom.comp_apply, levelCoordinate_padicGroupToPowerSeries]
  induction t using TensorProduct.inductionOn with
  | tmul c m => rw [levelRepGroupAlgHom_single, one_mul, LinearMap.lTensor_tmul]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem lTensor_levelRepAlgHom_comm {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n) {M₁ M₂ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] (ρ₁ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M₁)
    (ρ₂ : Representation ℤ (Multiplicative (ZMod (p ^ m))) M₂) (f : M₁ →+ M₂)
    (hf : ∀ g x, f (ρ₁ g x) = ρ₂ (padicQuotientTransition p h g) (f x)) (F : ℤ_[p]⟦X⟧)
    (t : TensorProduct ℤ ℤ_[p] M₁) :
    LinearMap.lTensor ℤ_[p] f.toIntLinearMap (levelRepAlgHom p n ρ₁ F t) =
      levelRepAlgHom p m ρ₂ F (LinearMap.lTensor ℤ_[p] f.toIntLinearMap t) := by
  let r := TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n F
  have hr : TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) m F =
      TauCeti.Iwasawa.levelTransition p ℤ_[p] h r :=
    (TauCeti.Iwasawa.levelTransition_levelCoordinate _ h F).symm
  change LinearMap.lTensor ℤ_[p] f.toIntLinearMap (levelRepGroupAlgHom p n ρ₁ r t) =
    levelRepGroupAlgHom p m ρ₂ (TauCeti.Iwasawa.levelCoordinate _ m F)
      (LinearMap.lTensor ℤ_[p] f.toIntLinearMap t)
  rw [hr]
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single g a =>
    rw [TauCeti.Iwasawa.levelTransition_single]
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [levelRepGroupAlgHom_single, LinearMap.lTensor_tmul,
        AddMonoidHom.coe_toIntLinearMap]
      congr 1
      have ht : (FiniteQuotientTower.padicTower p).t h g = padicQuotientTransition p h g := by
        ext1; rw [FiniteQuotientTower.padicTower_t_apply]; rfl
      rw [ht]
      exact hf g x
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem lTensor_levelRepAlgHom_equivariant {p : ℕ} [Fact p.Prime] (n : ℕ) {M₁ M₂ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] (ρ₁ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M₁)
    (ρ₂ : Representation ℤ (Multiplicative (ZMod (p ^ n))) M₂) (f : M₁ →+ M₂)
    (hf : ∀ g x, f (ρ₁ g x) = ρ₂ g (f x)) (F : ℤ_[p]⟦X⟧) (t : TensorProduct ℤ ℤ_[p] M₁) :
    LinearMap.lTensor ℤ_[p] f.toIntLinearMap (levelRepAlgHom p n ρ₁ F t) =
      levelRepAlgHom p n ρ₂ F (LinearMap.lTensor ℤ_[p] f.toIntLinearMap t) :=
  lTensor_levelRepAlgHom_comm (le_refl n) ρ₁ ρ₂ f (fun g x ↦ by
    rw [hf g x]; congr 2; ext1; simp) F t

/-- The `p`-adically tensored Picard group `ℤ_[p] ⊗[ℤ] Pic(X_n)` equipped with its `Λ`-module
structure via `TauCeti.Iwasawa.levelCoordinate`. -/
@[ext]
structure PicardPadic {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    (n : ℕ) where
  /-- The underlying tensor-product element. -/
  val : TensorProduct ℤ ℤ_[p] (PicardGroup (T.layerGraph n))

/-- The `p`-adically tensored Jacobian group `ℤ_[p] ⊗[ℤ] Jac(X_n)` equipped with its `Λ`-module
structure via `TauCeti.Iwasawa.levelCoordinate`. -/
@[ext]
structure JacobianPadic {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    (n : ℕ) where
  /-- The underlying tensor-product element. -/
  val : TensorProduct ℤ ℤ_[p] (JacobianGroup (T.layerGraph n))

noncomputable instance instAddCommGroupPicardPadic {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) : AddCommGroup (PicardPadic T n) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_smul _ _
  nsmul_succ k a := by ext; exact succ_nsmul _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' k a := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' k a := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

noncomputable instance instAddCommGroupJacobianPadic {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) : AddCommGroup (JacobianPadic T n) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_smul _ _
  nsmul_succ k a := by ext; exact succ_nsmul _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' k a := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' k a := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

noncomputable instance instModuleLambdaPicardPadic {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) : Module ℤ_[p]⟦X⟧ (PicardPadic T n) where
  smul F x := ⟨levelRepAlgHom p n (picardRep (layerDeckAction T n)) F x.val⟩
  one_smul x := by
    ext
    exact LinearMap.congr_fun
      (map_one (levelRepAlgHom p n (picardRep (layerDeckAction T n)))) x.val
  mul_smul F G x := by
    ext
    exact LinearMap.congr_fun
      (map_mul (levelRepAlgHom p n (picardRep (layerDeckAction T n))) F G) x.val
  smul_zero F := by ext; exact map_zero _
  smul_add F x y := by ext; exact map_add _ _ _
  add_smul F G x := by
    ext
    exact LinearMap.congr_fun
      (map_add (levelRepAlgHom p n (picardRep (layerDeckAction T n))) F G) x.val
  zero_smul x := by
    ext
    exact LinearMap.congr_fun
      (map_zero (levelRepAlgHom p n (picardRep (layerDeckAction T n)))) x.val

noncomputable instance instModuleLambdaJacobianPadic {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) : Module ℤ_[p]⟦X⟧ (JacobianPadic T n) where
  smul F x := ⟨levelRepAlgHom p n (jacobianRep (layerDeckAction T n)) F x.val⟩
  one_smul x := by
    ext
    exact LinearMap.congr_fun
      (map_one (levelRepAlgHom p n (jacobianRep (layerDeckAction T n)))) x.val
  mul_smul F G x := by
    ext
    exact LinearMap.congr_fun
      (map_mul (levelRepAlgHom p n (jacobianRep (layerDeckAction T n))) F G) x.val
  smul_zero F := by ext; exact map_zero _
  smul_add F x y := by ext; exact map_add _ _ _
  add_smul F G x := by
    ext
    exact LinearMap.congr_fun
      (map_add (levelRepAlgHom p n (jacobianRep (layerDeckAction T n))) F G) x.val
  zero_smul x := by
    ext
    exact LinearMap.congr_fun
      (map_zero (levelRepAlgHom p n (jacobianRep (layerDeckAction T n)))) x.val

@[simp] theorem picardPadic_add_val {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    (n : ℕ) (x y : PicardPadic T n) : (x + y).val = x.val + y.val := by
  change ((instAddCommGroupPicardPadic T n).add x y).val = _; rfl

@[simp] theorem picardPadic_smul_val {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    (n : ℕ) (F : ℤ_[p]⟦X⟧) (x : PicardPadic T n) :
    (F • x).val = levelRepAlgHom p n (picardRep (layerDeckAction T n)) F x.val := by
  change ((instModuleLambdaPicardPadic T n).smul F x).val = _; rfl

@[simp] theorem jacobianPadic_add_val {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    (n : ℕ) (x y : JacobianPadic T n) : (x + y).val = x.val + y.val := by
  change ((instAddCommGroupJacobianPadic T n).add x y).val = _; rfl

@[simp] theorem jacobianPadic_smul_val {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) (F : ℤ_[p]⟦X⟧) (x : JacobianPadic T n) :
    (F • x).val = levelRepAlgHom p n (jacobianRep (layerDeckAction T n)) F x.val := by
  change ((instModuleLambdaJacobianPadic T n).smul F x).val = _; rfl

private lemma layerTransition_deck_V {p : ℕ} [Fact p.Prime] (T : BranchedTower p) {m n : ℕ}
    (h : m ≤ n) (g : Multiplicative (ZMod (p ^ n))) (v : (T.layerGraph n).V) :
    (layerTransition T h).mapV (layerDeckAction T n g • v) =
      layerDeckAction T m (padicQuotientTransition p h g) • (layerTransition T h).mapV v := by
  obtain ⟨u, q⟩ := v; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk ?_))
  exact map_mul (padicQuotientTransition p h) g x

private lemma picardRep_mk {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    (φ : G →* Γ.Aut) (g : G) (D : Divisor Γ) :
    picardRep φ g (QuotientAddGroup.mk D) = QuotientAddGroup.mk (divisorRep φ g D) := by
  change (divisorRep φ).quotient (principalDivisors Γ).toIntSubmodule _ g
      (Submodule.Quotient.mk D) = _
  rfl

private lemma jacobianRep_mk {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    (φ : G →* Γ.Aut) (g : G) (D : DivisorZero Γ) :
    jacobianRep φ g (QuotientAddGroup.mk D) = QuotientAddGroup.mk (divisorZeroRep φ g D) := by
  change (divisorZeroRep φ).quotient (principalDivisorsZero Γ).toIntSubmodule _ g
      (Submodule.Quotient.mk D) = _
  rfl

private lemma picardTransition_deck {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E]
    {m n : ℕ} (h : m ≤ n) (g : Multiplicative (ZMod (p ^ n))) (x : PicardGroup (T.layerGraph n)) :
    picardTransition T h (picardRep (layerDeckAction T n) g x) =
      picardRep (layerDeckAction T m) (padicQuotientTransition p h g) (picardTransition T h x) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [picardRep_mk, picardTransition_mk, picardTransition_mk, picardRep_mk]
  refine congrArg QuotientAddGroup.mk ?_
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add d₁ d₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single v c => simp [divisorRep_apply_single, layerTransition_deck_V]

private lemma jacobianTransition_deck {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (g : Multiplicative (ZMod (p ^ n)))
    (x : JacobianGroup (T.layerGraph n)) :
    jacobianTransition T h (jacobianRep (layerDeckAction T n) g x) =
      jacobianRep (layerDeckAction T m) (padicQuotientTransition p h g)
        (jacobianTransition T h x) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [jacobianRep_mk, jacobianTransition_mk, jacobianTransition_mk, jacobianRep_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  change divPushforward (layerTransition T h) (divisorRep (layerDeckAction T n) g D.1) =
    divisorRep (layerDeckAction T m) (padicQuotientTransition p h g)
      (divPushforward (layerTransition T h) D.1)
  induction D.1 using Finsupp.induction_linear with
  | zero => simp
  | add d₁ d₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single v c => simp [divisorRep_apply_single, layerTransition_deck_V]

/-- `ℤ_[p]⟦X⟧`-linear transition map `PicardPadic T n →ₗ[ℤ_[p]⟦X⟧] PicardPadic T m` for
`m ≤ n`. -/
noncomputable def picardPadicTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) : PicardPadic T n →ₗ[ℤ_[p]⟦X⟧] PicardPadic T m where
  toFun x := ⟨LinearMap.lTensor ℤ_[p] (picardTransition T h).toIntLinearMap x.val⟩
  map_add' x y := by ext; rw [picardPadic_add_val, picardPadic_add_val, map_add]
  map_smul' F x := by
    ext
    rw [RingHom.id_apply, picardPadic_smul_val, picardPadic_smul_val]
    exact lTensor_levelRepAlgHom_comm h (picardRep (layerDeckAction T n))
      (picardRep (layerDeckAction T m)) (picardTransition T h) (picardTransition_deck T h) F x.val

/-- `ℤ_[p]⟦X⟧`-linear transition map `JacobianPadic T n →ₗ[ℤ_[p]⟦X⟧] JacobianPadic T m` for
`m ≤ n`. -/
noncomputable def jacobianPadicTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) :
    JacobianPadic T n →ₗ[ℤ_[p]⟦X⟧] JacobianPadic T m where
  toFun x := ⟨LinearMap.lTensor ℤ_[p] (jacobianTransition T h).toIntLinearMap x.val⟩
  map_add' x y := by ext; rw [jacobianPadic_add_val, jacobianPadic_add_val, map_add]
  map_smul' F x := by
    ext
    rw [RingHom.id_apply, jacobianPadic_smul_val, jacobianPadic_smul_val]
    exact lTensor_levelRepAlgHom_comm h (jacobianRep (layerDeckAction T n))
      (jacobianRep (layerDeckAction T m)) (jacobianTransition T h)
      (jacobianTransition_deck T h) F x.val

/-- The projective-limit Picard Iwasawa module `lim_n (ℤ_[p] ⊗[ℤ] Pic(X_n))` as the compatible
families in `∏_n PicardPadic T n`. -/
def picardProjLim {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E] :
    Submodule ℤ_[p]⟦X⟧ (∀ n : ℕ, PicardPadic T n) where
  carrier := {x | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), picardPadicTransition T h (x n) = x m}
  zero_mem' _ _ h := map_zero (picardPadicTransition T h)
  add_mem' hx hy _ _ h := by rw [Pi.add_apply, map_add, hx h, hy h, Pi.add_apply]
  smul_mem' F _ hx _ _ h := by rw [Pi.smul_apply, map_smul, hx h, Pi.smul_apply]

/-- The projective-limit Jacobian Iwasawa module `lim_n (ℤ_[p] ⊗[ℤ] Jac(X_n))` as the compatible
families in `∏_n JacobianPadic T n`. -/
def jacobianProjLim {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Finite T.base.E] :
    Submodule ℤ_[p]⟦X⟧ (∀ n : ℕ, JacobianPadic T n) where
  carrier := {x | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), jacobianPadicTransition T h (x n) = x m}
  zero_mem' _ _ h := map_zero (jacobianPadicTransition T h)
  add_mem' hx hy _ _ h := by rw [Pi.add_apply, map_add, hx h, hy h, Pi.add_apply]
  smul_mem' F _ hx _ _ h := by rw [Pi.smul_apply, map_smul, hx h, Pi.smul_apply]

/-- Level-`n` `ℤ_[p]⟦X⟧`-linear embedding `JacobianPadic T n →ₗ[ℤ_[p]⟦X⟧] PicardPadic T n`. -/
noncomputable def jacobianToPicardPadic {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) : JacobianPadic T n →ₗ[ℤ_[p]⟦X⟧] PicardPadic T n where
  toFun x := ⟨LinearMap.lTensor ℤ_[p] (jacobianToPicard (T.layerGraph n)).toIntLinearMap x.val⟩
  map_add' x y := by ext; rw [picardPadic_add_val, jacobianPadic_add_val, map_add]
  map_smul' F x := by
    ext
    rw [RingHom.id_apply, picardPadic_smul_val, jacobianPadic_smul_val]
    refine lTensor_levelRepAlgHom_equivariant n (jacobianRep (layerDeckAction T n))
      (picardRep (layerDeckAction T n)) (jacobianToPicard (T.layerGraph n)) ?_ F x.val
    intro g y
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y
    change jacobianToPicard (T.layerGraph n) (jacobianRep (layerDeckAction T n) g
      (QuotientAddGroup.mk D)) = _
    rw [jacobianRep_mk]
    change QuotientAddGroup.mk (divisorZeroRep (layerDeckAction T n) g D).1 =
      picardRep (layerDeckAction T n) g (QuotientAddGroup.mk D.1)
    rw [picardRep_mk]
    rfl

/-- Projective-limit `ℤ_[p]⟦X⟧`-linear embedding `jacobianProjLim T →ₗ[Λ] picardProjLim T`. -/
noncomputable def jacobianProjLimToPicardProjLim {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] : jacobianProjLim T →ₗ[ℤ_[p]⟦X⟧] picardProjLim T where
  toFun x := ⟨fun n ↦ jacobianToPicardPadic T n (x.1 n), fun _ _ h ↦ by
    ext
    change LinearMap.lTensor ℤ_[p] (picardTransition T h).toIntLinearMap
        (LinearMap.lTensor ℤ_[p] (jacobianToPicard (T.layerGraph _)).toIntLinearMap (x.1 _).val) =
      LinearMap.lTensor ℤ_[p] (jacobianToPicard (T.layerGraph _)).toIntLinearMap (x.1 _).val
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hcomm : (picardTransition T h).toIntLinearMap.comp
          (jacobianToPicard (T.layerGraph _)).toIntLinearMap =
        (jacobianToPicard (T.layerGraph _)).toIntLinearMap.comp
          (jacobianTransition T h).toIntLinearMap := by
      ext ⟨D, hD⟩
      exact jacobianToPicard_picardTransition T h (QuotientAddGroup.mk ⟨D, hD⟩)
    rw [hcomm, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact congrArg (LinearMap.lTensor ℤ_[p] (jacobianToPicard (T.layerGraph _)).toIntLinearMap)
      (congrArg JacobianPadic.val (x.2 h))⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (jacobianToPicardPadic T n) _ _)
  map_smul' F x := Subtype.ext (funext fun n ↦ map_smul (jacobianToPicardPadic T n) _ _)

@[simp] theorem picardPadicTransition_val {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (x : PicardPadic T n) :
    (picardPadicTransition T h x).val =
      LinearMap.lTensor ℤ_[p] (picardTransition T h).toIntLinearMap x.val := by rfl

@[simp] theorem jacobianPadicTransition_val {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {m n : ℕ} (h : m ≤ n) (x : JacobianPadic T n) :
    (jacobianPadicTransition T h x).val =
      LinearMap.lTensor ℤ_[p] (jacobianTransition T h).toIntLinearMap x.val := by rfl

@[simp] theorem jacobianToPicardPadic_val {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] (n : ℕ) (x : JacobianPadic T n) :
    (jacobianToPicardPadic T n x).val =
      LinearMap.lTensor ℤ_[p] (jacobianToPicard (T.layerGraph n)).toIntLinearMap x.val := by rfl

@[simp] theorem mem_picardProjLim_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {x : ∀ n : ℕ, PicardPadic T n} :
    x ∈ picardProjLim T ↔ ∀ ⦃m n : ℕ⦄ (h : m ≤ n), picardPadicTransition T h (x n) = x m := by rfl

@[simp] theorem mem_jacobianProjLim_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.E] {x : ∀ n : ℕ, JacobianPadic T n} :
    x ∈ jacobianProjLim T ↔ ∀ ⦃m n : ℕ⦄ (h : m ≤ n), jacobianPadicTransition T h (x n) = x m :=
  by rfl

theorem picardProjLim.compat {p : ℕ} [Fact p.Prime] {T : BranchedTower p} [Finite T.base.E]
    (x : picardProjLim T) {m n : ℕ} (h : m ≤ n) :
    picardPadicTransition T h (x.1 n) = x.1 m :=
  (mem_picardProjLim_iff T).mp x.2 h

theorem jacobianProjLim.compat {p : ℕ} [Fact p.Prime] {T : BranchedTower p} [Finite T.base.E]
    (x : jacobianProjLim T) {m n : ℕ} (h : m ≤ n) :
    jacobianPadicTransition T h (x.1 n) = x.1 m :=
  (mem_jacobianProjLim_iff T).mp x.2 h

@[simp] theorem jacobianProjLimToPicardProjLim_apply_val {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.E] (x : jacobianProjLim T) (n : ℕ) :
    (jacobianProjLimToPicardProjLim T x).1 n = jacobianToPicardPadic T n (x.1 n) := by rfl

end Papers.arxiv_2508_15677
