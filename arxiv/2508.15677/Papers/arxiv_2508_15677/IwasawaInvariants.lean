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
public import Papers.arxiv_2508_15677.LayerDeterminant
public import Papers.arxiv_2508_15677.ProjectiveLimitEquiv

import PaperLib.NumberTheory.Iwasawa.GrowthFormula
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Growth of Segmental Spanning Forests and Segment Decomposition of Iwasawa Invariants

This module proves the level-`n` quotient bridge, asymptotic growth formulas, and segment
decomposition of Iwasawa invariants from Sections 6.2 and 6.3, Corollary 5.14, and Introduction
Theorem C of `arXiv:2508.15677`:

1. **Level-`n` quotient bridge**: flat `ℤ_[p]`-base change for finite abelian groups and the
   canonical level-`n` isomorphism
   `QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (unramifiedIwasawaModule T) ≃+
     TensorProduct ℤ ℤ_[p] (UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n))`.
2. **Asymptotic growth formulas**: Theorem 6.8 for segmental spanning forests, Remark 6.10(1) for
   trivial voltages, and the GV24 spanning-tree Iwasawa growth formula for `ord_p(κ(X_n))` with
   uniqueness of `(towerMu T, towerLambda T, ν)`.
3. **Segment decomposition of characteristic ideals and invariants**: Proposition 6.11,
   Corollary 6.13, Introduction Theorem C, and Corollary 5.14, both for the cokernel presentations
   and directly for the genuine projective-limit modules `picardProjLim T` and `jacobianProjLim T`
   when `T.IsTotallyRamified`.

## Source correspondence

Debanjana Kundu and Katharina Mueller, "Understanding ramification of branched `ℤ_p`-covers"
(`arXiv:2508.15677`): Corollary 5.14 (`main.tex:2263-2273`), Introduction Theorem C
(`main.tex:310-325`), Theorem 6.8 (`main.tex:3103-3220`), Remark 6.10 (`main.tex:3179-3186`),
Proposition 6.11 (`main.tex:3230-3271`), and Corollary 6.13 (`main.tex:3321-3351`).
-/

public section

open Matrix PowerSeries TauCeti
open scoped Pointwise PowerSeries TensorProduct

namespace Papers.arxiv_2508_15677

/-! ### 1. Flat `ℤ_[p]`-Base Change and Level-`n` Quotient Bridge -/

section LevelQuotientBridge

private lemma finite_and_natCard_of_exact_addMonoidHom {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Finite A] [Finite C] :
    Finite B ∧ Nat.card B = Nat.card A * Nat.card C := by
  let s : C → B := Function.surjInv hg
  have hs : ∀ c, g (s c) = c := Function.surjInv_eq hg
  have hmem : ∀ b : B, ∃ a : A, f a = b - s (g b) := fun b ↦
    (hfg (b - s (g b))).mp (by rw [map_sub, hs, sub_self])
  let e : B ≃ A × C :=
    { toFun := fun b ↦ ((hmem b).choose, g b)
      invFun := fun p ↦ f p.1 + s p.2
      left_inv := fun b ↦ by dsimp only; rw [(hmem b).choose_spec, sub_add_cancel]
      right_inv := fun ⟨a, c⟩ ↦ by
        have hg' : g (f a + s c) = c := by rw [map_add, hfg.apply_apply_eq_zero, zero_add, hs]
        exact Prod.ext (hf (by dsimp only; rw [(hmem _).choose_spec, hg', add_sub_cancel_right]))
          hg' }
  exact ⟨Finite.of_equiv (A × C) e.symm, by rw [Nat.card_congr e, Nat.card_prod]⟩

private lemma finite_and_natCard_tensorProduct_padicInt_zmod {p : ℕ} [Fact p.Prime] {q : ℕ}
    (hq : q.Prime) :
    Finite (TensorProduct ℤ ℤ_[p] (ZMod q)) ∧
      Nat.card (TensorProduct ℤ ℤ_[p] (ZMod q)) = p ^ padicValNat p q := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne p q with rfl | hpq
  · let fwd : TensorProduct ℤ ℤ_[p] (ZMod p) →ₗ[ℤ] ZMod p :=
      TensorProduct.lift
        { toFun := fun c ↦
            { toFun := fun x ↦ PadicInt.toZMod c * x
              map_add' := fun x y ↦ mul_add _ x y
              map_smul' := fun n x ↦ by simp only [zsmul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ by simp [add_mul]
          map_smul' := fun n c ↦ LinearMap.ext fun x ↦ by
            change PadicInt.toZMod (n • c) * x = n • (PadicInt.toZMod c * x)
            simp only [zsmul_eq_mul, map_mul, map_intCast]; ring }
    let bwd : ZMod p →+ TensorProduct ℤ ℤ_[p] (ZMod p) :=
      { toFun := fun x ↦ (1 : ℤ_[p]) ⊗ₜ[ℤ] x
        map_zero' := TensorProduct.tmul_zero _ _
        map_add' := fun x y ↦ TensorProduct.tmul_add _ x y }
    have hleft : ∀ t : TensorProduct ℤ ℤ_[p] (ZMod p), bwd (fwd t) = t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul c x =>
        change (1 : ℤ_[p]) ⊗ₜ[ℤ] (PadicInt.toZMod c * x) = c ⊗ₜ[ℤ] x
        set k : ℕ := (PadicInt.toZMod c).val
        have hk : (k : ZMod p) = PadicInt.toZMod c := ZMod.natCast_zmod_val _
        have hker : PadicInt.toZMod (c - (k : ℤ_[p])) = 0 := by
          rw [map_sub, map_natCast, hk, sub_self]
        have hmem : c - (k : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
          (SetLike.ext_iff.mp (PadicInt.ker_toZMod (p := p)) _).mp (RingHom.mem_ker.mpr hker)
        obtain ⟨d, hd⟩ := PadicInt.not_isUnit_iff_dvd.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)
        have hc : c = (k : ℤ_[p]) + (p : ℤ_[p]) * d := eq_add_of_sub_eq' hd
        have hp_smul : ((p : ℤ) • x : ZMod p) = 0 := by simp [zsmul_eq_mul]
        calc (1 : ℤ_[p]) ⊗ₜ[ℤ] (PadicInt.toZMod c * x)
            = (1 : ℤ_[p]) ⊗ₜ[ℤ] ((k : ℤ) • x) := by rw [← hk]; simp [zsmul_eq_mul]
          _ = ((k : ℤ) • (1 : ℤ_[p])) ⊗ₜ[ℤ] x := (TensorProduct.smul_tmul _ _ _).symm
          _ = (k : ℤ_[p]) ⊗ₜ[ℤ] x + d ⊗ₜ[ℤ] ((p : ℤ) • x) := by
              rw [hp_smul, TensorProduct.tmul_zero, add_zero]; simp [zsmul_eq_mul]
          _ = (k : ℤ_[p]) ⊗ₜ[ℤ] x + ((p : ℤ) • d) ⊗ₜ[ℤ] x := by rw [TensorProduct.smul_tmul]
          _ = ((k : ℤ_[p]) + (p : ℤ_[p]) * d) ⊗ₜ[ℤ] x := by
              rw [← TensorProduct.add_tmul]; simp [zsmul_eq_mul]
          _ = c ⊗ₜ[ℤ] x := by rw [← hc]
      | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    let e : TensorProduct ℤ ℤ_[p] (ZMod p) ≃ ZMod p :=
      ⟨fwd, bwd, hleft, fun x ↦ by change PadicInt.toZMod 1 * x = x; simp⟩
    refine ⟨Finite.of_equiv (ZMod p) e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_zmod, Nat.padicValNat_def, Nat.Prime.multiplicity_self, pow_one]
  · have hndvd : ¬ p ∣ q := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_iff.mpr hndvd
    have hsub : Subsingleton (TensorProduct ℤ ℤ_[p] (ZMod q)) := by
      have h0 : ∀ t : TensorProduct ℤ ℤ_[p] (ZMod q), t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul c x =>
          have hq_smul : ((q : ℤ) • x : ZMod q) = 0 := by simp [zsmul_eq_mul]
          have hc : c = (q : ℤ) • ((u⁻¹ : ℤ_[p]ˣ).1 * c) := by
            simp only [zsmul_eq_mul, Int.cast_natCast, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
          calc c ⊗ₜ[ℤ] x
              = ((q : ℤ) • ((u⁻¹ : ℤ_[p]ˣ).1 * c)) ⊗ₜ[ℤ] x := by rw [← hc]
            _ = ((u⁻¹ : ℤ_[p]ˣ).1 * c) ⊗ₜ[ℤ] ((q : ℤ) • x) := TensorProduct.smul_tmul _ _ _
            _ = 0 := by rw [hq_smul, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact subsingleton_iff.mpr fun t₁ t₂ ↦ (h0 t₁).trans (h0 t₂).symm
    have hval : padicValNat p q = 0 := by
      rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hndvd
    exact ⟨Finite.of_subsingleton, by rw [Nat.card_unique, hval, pow_zero]⟩

private noncomputable def zmodLinearEquivSpanSingleton {G : Type*} [AddCommGroup G] {g : G}
    {q : ℕ} (hg : addOrderOf g = q) :
    ZMod q ≃ₗ[ℤ] Submodule.span ℤ ({g} : Set G) := by
  let f : ℤ →+ Submodule.span ℤ ({g} : Set G) :=
    { toFun := fun n ↦ ⟨n • g, Submodule.smul_mem _ n (Submodule.subset_span rfl)⟩
      map_zero' := Subtype.ext (zero_zsmul g)
      map_add' := fun a b ↦ Subtype.ext (add_zsmul g a b) }
  have hf_q : f q = 0 := Subtype.ext <| by
    change (q : ℤ) • g = 0; rw [natCast_zsmul, ← hg, addOrderOf_nsmul_eq_zero]
  let φ : ZMod q →ₗ[ℤ] Submodule.span ℤ ({g} : Set G) := (ZMod.lift q ⟨f, hf_q⟩).toIntLinearMap
  refine LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    have h1 : f a = f b := by simpa [φ, ZMod.lift_coe] using hxy
    have hab : (a - b) • g = 0 := by
      rw [sub_zsmul, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr (by simpa [f] using congrArg Subtype.val h1)
    have hdvd : (q : ℤ) ∣ a - b := hg ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hab
    exact sub_eq_zero.mp <| by
      rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨(a : ZMod q), by simp [φ, f, ZMod.lift_coe]⟩

/-- Flat `ℤ_[p]`-base change for finite abelian groups: for every finite abelian group `G`,
`ℤ_[p] ⊗[ℤ] G` is finite of cardinality `p ^ padicValNat p (Nat.card G)`. -/
theorem finite_and_natCard_tensorProduct_padicInt {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Finite G] :
    Finite (TensorProduct ℤ ℤ_[p] G) ∧
      Nat.card (TensorProduct ℤ ℤ_[p] G) = p ^ padicValNat p (Nat.card G) := by
  have htors : Submodule.torsion ℤ ℤ_[p] = ⊥ := by
    ext x
    simp only [Submodule.mem_torsion_iff, Submodule.mem_bot]
    refine ⟨fun ⟨⟨a, ha⟩, hax⟩ ↦ ?_, fun hx ↦ ⟨1, by simp [hx]⟩⟩
    have ha0 : (a : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero ha)
    exact (mul_eq_zero.mp (by simpa [zsmul_eq_mul] using hax)).resolve_left ha0
  have hflat : Module.Flat ℤ ℤ_[p] := IsDedekindDomain.flat_iff_torsion_eq_bot.mpr htors
  suffices h : ∀ (n : ℕ) (H : Type _) [AddCommGroup H] [Finite H], Nat.card H = n →
      Finite (TensorProduct ℤ ℤ_[p] H) ∧
        Nat.card (TensorProduct ℤ ℤ_[p] H) = p ^ padicValNat p n from
    h (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard
    by_cases hn1 : n = 1
    · subst hn1
      have hsubH : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hcard).1
      have hsubT : Subsingleton (TensorProduct ℤ ℤ_[p] H) := by
        have h0 : ∀ t : TensorProduct ℤ ℤ_[p] H, t = 0 := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul c x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
          | add a b ha hb => rw [ha, hb, add_zero]
        exact subsingleton_iff.mpr fun t₁ t₂ ↦ (h0 t₁).trans (h0 t₂).symm
      exact ⟨Finite.of_subsingleton, by rw [Nat.card_unique, Nat.padicValNat_def]; simp⟩
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
      have : Fact q.Prime := ⟨hq⟩
      have : NeZero q := ⟨hq.ne_zero⟩
      let _ : Fintype H := Fintype.ofFinite H
      obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card q
        (show q ∣ Fintype.card H by rwa [← Nat.card_eq_fintype_card, hcard])
      let K : Submodule ℤ H := Submodule.span ℤ ({g} : Set H)
      let eK : ZMod q ≃ₗ[ℤ] K := zmodLinearEquivSpanSingleton hg
      have hcardK : Nat.card K = q := by rw [← Nat.card_congr eK.toEquiv, Nat.card_zmod]
      have hcard_mul : Nat.card H = Nat.card K * Nat.card (H ⧸ K) :=
        (finite_and_natCard_of_exact_addMonoidHom (f := K.subtype.toAddMonoidHom)
          (g := K.mkQ.toAddMonoidHom) (Submodule.subtype_injective K)
          (LinearMap.exact_subtype_mkQ K) (Submodule.mkQ_surjective K)).2
      have hcardQ_pos : 0 < Nat.card (H ⧸ K) := Nat.card_pos
      have hcardQ_lt : Nat.card (H ⧸ K) < n := by
        rw [← hcard, hcard_mul, hcardK]; exact lt_mul_of_one_lt_left hcardQ_pos hq.one_lt
      obtain ⟨hfinQ, hcardTQ⟩ := ih (Nat.card (H ⧸ K)) hcardQ_lt (H ⧸ K) rfl
      obtain ⟨hfinZ, hcardTZ⟩ := finite_and_natCard_tensorProduct_padicInt_zmod (p := p) hq
      let eTK : TensorProduct ℤ ℤ_[p] (ZMod q) ≃ₗ[ℤ] TensorProduct ℤ ℤ_[p] K :=
        LinearEquiv.lTensor ℤ_[p] eK
      have hfinTK : Finite (TensorProduct ℤ ℤ_[p] K) := Finite.of_equiv _ eTK.toEquiv
      have hcardTK : Nat.card (TensorProduct ℤ ℤ_[p] K) = p ^ padicValNat p q := by
        rw [← Nat.card_congr eTK.toEquiv, hcardTZ]
      obtain ⟨hfinT, hcardT⟩ := finite_and_natCard_of_exact_addMonoidHom
        (f := (K.subtype.lTensor ℤ_[p]).toAddMonoidHom)
        (g := (K.mkQ.lTensor ℤ_[p]).toAddMonoidHom)
        (Module.Flat.lTensor_preserves_injective_linearMap K.subtype
          (Submodule.subtype_injective K))
        (Module.Flat.lTensor_exact ℤ_[p] (LinearMap.exact_subtype_mkQ K))
        (LinearMap.lTensor_surjective ℤ_[p] (Submodule.mkQ_surjective K))
      refine ⟨hfinT, ?_⟩
      rw [hcardT, hcardTK, hcardTQ, ← pow_add, Nat.padicValNat_def, Nat.padicValNat_def,
        Nat.padicValNat_def, ← Nat.multiplicity_mul hq.ne_zero hcardQ_pos.ne', ← hcardK,
        ← hcard_mul, hcard]

/-- Right-exactness of `ℤ_[p] ⊗[ℤ] -` on integer matrix cokernels:
`ℤ_[p] ⊗[ℤ] Matrix.intCokernel A ≃+ (ι → ℤ_[p]) ⧸ range (A.map (Int.castRingHom ℤ_[p]))`. -/
noncomputable def tensorProductIntCokernelEquiv {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) :
    TensorProduct ℤ ℤ_[p] (Matrix.intCokernel A) ≃+
      ((ι → ℤ_[p]) ⧸ LinearMap.range (A.map (Int.castRingHom ℤ_[p])).mulVecLin) := by
  let Ap : Matrix ι ι ℤ_[p] := A.map (Int.castRingHom ℤ_[p])
  let Qp := (ι → ℤ_[p]) ⧸ LinearMap.range Ap.mulVecLin
  let mkA : (ι → ℤ) →ₗ[ℤ] Matrix.intCokernel A := Submodule.mkQ (LinearMap.range A.mulVecLin)
  let mkAp : (ι → ℤ_[p]) →ₗ[ℤ_[p]] Qp := Submodule.mkQ (LinearMap.range Ap.mulVecLin)
  let fwdBilin : ℤ_[p] →ₗ[ℤ] Matrix.intCokernel A →ₗ[ℤ] Qp :=
    { toFun := fun c ↦
        Submodule.liftQ (LinearMap.range A.mulVecLin)
          ((mkAp.restrictScalars ℤ).comp
            ({ toFun := fun v i ↦ c * (v i : ℤ_[p])
               map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add]
               map_smul' := fun n v ↦ funext fun i ↦ by simp [zsmul_eq_mul]; ring } :
              (ι → ℤ) →ₗ[ℤ] (ι → ℤ_[p])))
          (by
            rintro _ ⟨x, rfl⟩
            change mkAp (fun i ↦ c * ((A.mulVecLin x) i : ℤ_[p])) = 0
            rw [show mkAp _ = Submodule.Quotient.mk _ from rfl, Submodule.Quotient.mk_eq_zero]
            refine ⟨fun j ↦ c * (x j : ℤ_[p]), funext fun i ↦ ?_⟩
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Ap, Matrix.map_apply,
              eq_intCast, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring)
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
        change mkAp (fun i ↦ (c₁ + c₂) * (v i : ℤ_[p])) =
          mkAp (fun i ↦ c₁ * (v i : ℤ_[p])) + mkAp (fun i ↦ c₂ * (v i : ℤ_[p]))
        rw [← map_add]
        exact congrArg mkAp (funext fun i ↦ by simp only [Pi.add_apply]; ring)
      map_smul' := fun n c ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
        change mkAp (fun i ↦ ((n : ℤ) • c) * (v i : ℤ_[p])) =
          (n : ℤ) • mkAp (fun i ↦ c * (v i : ℤ_[p]))
        rw [← map_zsmul]
        exact congrArg mkAp (funext fun i ↦ by simp [zsmul_eq_mul]; ring) }
  let fwd : TensorProduct ℤ ℤ_[p] (Matrix.intCokernel A) →ₗ[ℤ] Qp := TensorProduct.lift fwdBilin
  let bwdLin : (ι → ℤ_[p]) →ₗ[ℤ] TensorProduct ℤ ℤ_[p] (Matrix.intCokernel A) :=
    { toFun := fun w ↦ ∑ i : ι, (w i) ⊗ₜ[ℤ] mkA (Pi.single i (1 : ℤ))
      map_add' := fun u v ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun n w ↦ by simp [TensorProduct.smul_tmul', Finset.smul_sum] }
  have hbwd_ker : (LinearMap.range Ap.mulVecLin).restrictScalars ℤ ≤ LinearMap.ker bwdLin := by
    rintro _ ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, bwdLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Ap, Matrix.map_apply, eq_intCast]
    have hswap : ∑ i : ι, (∑ j : ι, (A i j : ℤ_[p]) * y j) ⊗ₜ[ℤ] mkA (Pi.single i (1 : ℤ)) =
        ∑ j : ι, (y j) ⊗ₜ[ℤ] mkA (A.mulVecLin (Pi.single j (1 : ℤ))) := by
      simp_rw [TensorProduct.sum_tmul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∀ i : ι, ((A i j : ℤ_[p]) * y j) ⊗ₜ[ℤ] mkA (Pi.single i (1 : ℤ)) =
          (y j) ⊗ₜ[ℤ] ((A i j : ℤ) • mkA (Pi.single i (1 : ℤ))) := fun i ↦ by
        rw [← TensorProduct.smul_tmul, zsmul_eq_mul]
      simp_rw [hterm, ← TensorProduct.tmul_sum]
      congr 1
      have hvec : ∑ i : ι, (A i j : ℤ) • mkA (Pi.single i (1 : ℤ)) =
          mkA (∑ i : ι, (A i j : ℤ) • Pi.single i (1 : ℤ)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul mkA _ _).symm
      rw [hvec]; congr 1; funext i
      simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [hswap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hz : mkA (A.mulVecLin (Pi.single j (1 : ℤ))) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range A.mulVecLin)).mpr ⟨Pi.single j 1, rfl⟩
    rw [hz, TensorProduct.tmul_zero]
  let bwd : Qp →+ TensorProduct ℤ ℤ_[p] (Matrix.intCokernel A) :=
    (Submodule.liftQ ((LinearMap.range Ap.mulVecLin).restrictScalars ℤ) bwdLin
      hbwd_ker).toAddMonoidHom
  refine { toFun := fwd, invFun := bwd, map_add' := fwd.map_add, left_inv := ?_, right_inv := ?_ }
  · intro t
    induction t using TensorProduct.inductionOn with
    | tmul c q =>
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      change ∑ i : ι, (c * (v i : ℤ_[p])) ⊗ₜ[ℤ] mkA (Pi.single i (1 : ℤ)) = c ⊗ₜ[ℤ] mkA v
      have hterm : ∀ i : ι, (c * (v i : ℤ_[p])) ⊗ₜ[ℤ] mkA (Pi.single i (1 : ℤ)) =
          c ⊗ₜ[ℤ] ((v i : ℤ) • mkA (Pi.single i (1 : ℤ))) := fun i ↦ by
        rw [← TensorProduct.smul_tmul]; congr 1; simp [zsmul_eq_mul, mul_comm]
      simp_rw [hterm, ← TensorProduct.tmul_sum]
      congr 1
      have hsum : ∑ i : ι, (v i : ℤ) • mkA (Pi.single i (1 : ℤ)) =
          mkA (∑ i : ι, (v i : ℤ) • Pi.single i (1 : ℤ)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul mkA _ _).symm
      rw [hsum]; congr 1; funext k; simp [Finset.sum_apply, Pi.single_apply]
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · intro q
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
    change fwd (∑ i : ι, (w i) ⊗ₜ[ℤ] mkA (Pi.single i (1 : ℤ))) = mkAp w
    rw [map_sum]
    have hterm : ∀ i : ι, fwd ((w i) ⊗ₜ[ℤ] mkA (Pi.single i (1 : ℤ))) =
        mkAp (Pi.single i (w i)) := fun i ↦ by
      change mkAp (fun k ↦ w i * (((Pi.single i (1 : ℤ) : ι → ℤ) k) : ℤ_[p])) = _
      exact congrArg mkAp (funext fun k ↦ by by_cases hik : k = i <;> simp [hik])
    simp_rw [hterm, ← map_sum]
    congr 1; funext k; simp [Finset.sum_apply, Pi.single_apply]

section LevelCoordinateMap

private lemma layer_quotient_mk_eq_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    {v : T.base.V} (hv : v ∉ T.ramified) (g₁ g₂ : Multiplicative (ZMod (p ^ n))) :
    (QuotientGroup.mk g₁ : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) =
      QuotientGroup.mk g₂ ↔ g₁ = g₂ := by
  have hbot : T.layerInertiaSubgroup n v = ⊥ := by
    change (T.inertiaSubgroup v).map (padicQuotientProj p n) = ⊥
    rw [T.inertiaSubgroup_of_notMem hv, Subgroup.map_bot]
  rw [QuotientGroup.eq, hbot, Subgroup.mem_bot, inv_mul_eq_one]

private noncomputable def unramifiedLayerEquiv {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) :
    {v : T.base.V // v ∉ T.ramified} × Multiplicative (ZMod (p ^ n)) ≃
      {x : (T.layerGraph n).V // x ∉ layerRamified T n} :=
  Equiv.ofBijective
    (fun ug ↦ ⟨⟨ug.1.1, QuotientGroup.mk ug.2⟩,
      fun h ↦ ug.1.2 ((mem_layerRamified_iff T n _).mp h)⟩)
    ⟨fun ⟨⟨v₁, hv₁⟩, g₁⟩ ⟨⟨v₂, _⟩, g₂⟩ h ↦ by
      obtain rfl : v₁ = v₂ := congrArg (fun x ↦ x.1.1) h
      exact Prod.ext rfl ((layer_quotient_mk_eq_iff T n hv₁ g₁ g₂).mp
        (eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2)),
     fun ⟨⟨v, q⟩, hv⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
      exact ⟨⟨⟨v, fun h ↦ hv ((mem_layerRamified_iff T n _).mpr h)⟩, g⟩, rfl⟩⟩

private noncomputable def levelCoordMap {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    UnramifiedIwasawaDivisor T →+
      ({x : (T.layerGraph n).V // x ∉ layerRamified T n} → ℤ_[p]) where
  toFun x z :=
    (TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n
      (x ((unramifiedLayerEquiv T n).symm z).1)).coeff ((unramifiedLayerEquiv T n).symm z).2
  map_zero' := funext fun z ↦ by simp
  map_add' x y := funext fun z ↦ by simp [MonoidAlgebra.coeff_add]

private lemma levelCoordMap_apply_equiv {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (x : UnramifiedIwasawaDivisor T) (u : {v : T.base.V // v ∉ T.ramified})
    (h : Multiplicative (ZMod (p ^ n))) :
    levelCoordMap T n x (unramifiedLayerEquiv T n (u, h)) =
      (TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n (x u)).coeff h := by
  change (TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n
      (x ((unramifiedLayerEquiv T n).symm (unramifiedLayerEquiv T n (u, h))).1)).coeff
    ((unramifiedLayerEquiv T n).symm (unramifiedLayerEquiv T n (u, h))).2 = _
  rw [(unramifiedLayerEquiv T n).symm_apply_apply]

private lemma levelCoordMap_surjective {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    Function.Surjective (levelCoordMap T n) := fun f ↦ by
  let eU := unramifiedLayerEquiv T n
  have hpre : ∀ u : {v : T.base.V // v ∉ T.ramified}, ∃ s : ℤ_[p]⟦X⟧,
      TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n s =
        MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun g ↦ f (eU (u, g)))) :=
    fun u ↦ TauCeti.Iwasawa.levelCoordinate_surjective (padicInt_p_mem_maximalIdeal p) n _
  refine ⟨fun u ↦ (hpre u).choose, funext fun z ↦ ?_⟩
  obtain ⟨⟨u, g⟩, rfl⟩ := eU.surjective z
  rw [levelCoordMap_apply_equiv, (hpre u).choose_spec, MonoidAlgebra.coeff_ofCoeff]; rfl

private lemma levelCoordMap_ker {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    AddMonoidHom.ker (levelCoordMap T n) =
      (Iwasawa.omegaSeries p ℤ_[p] n •
        (⊤ : Submodule ℤ_[p]⟦X⟧ (UnramifiedIwasawaDivisor T))).toAddSubgroup := by
  let lc := TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n
  ext x
  simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · intro hx
    have hdiv : ∀ u, Iwasawa.omegaSeries p ℤ_[p] n ∣ x u := fun u ↦ by
      have hlc0 : lc (x u) = 0 := MonoidAlgebra.coeff_eq_zero.mp <| Finsupp.ext fun g ↦ by
        have h := congrFun hx (unramifiedLayerEquiv T n (u, g))
        rwa [levelCoordMap_apply_equiv] at h
      have hmem : x u ∈ RingHom.ker lc := RingHom.mem_ker.mpr hlc0
      rwa [Iwasawa.ker_levelCoordinate_eq_span_omegaSeries (padicInt_p_mem_maximalIdeal p) n,
        Ideal.mem_span_singleton] at hmem
    exact ⟨fun u ↦ (hdiv u).choose, funext fun u ↦ (hdiv u).choose_spec.symm⟩
  · rintro ⟨y, rfl⟩
    funext z
    obtain ⟨⟨u, g⟩, rfl⟩ := (unramifiedLayerEquiv T n).surjective z
    rw [levelCoordMap_apply_equiv, Pi.smul_apply, smul_eq_mul, map_mul,
      Iwasawa.levelCoordinate_omegaSeries_eq_zero (padicInt_p_mem_maximalIdeal p) n, zero_mul]
    simp

private lemma layerGraph_eq_mk_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (d : T.base.E) (g : Multiplicative (ZMod (p ^ n))) (v : T.base.V)
    (k : Multiplicative (ZMod (p ^ n))) :
    (⟨T.base.src d, QuotientGroup.mk g⟩ : (T.layerGraph n).V) = ⟨v, QuotientGroup.mk k⟩ ↔
      T.base.src d = v ∧
        (QuotientGroup.mk g :
          Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) =
          QuotientGroup.mk k := by
  constructor
  · intro heq
    have hv : T.base.src d = v := congrArg Sigma.fst heq
    subst hv
    exact ⟨rfl, eq_of_heq (Sigma.ext_iff.mp heq).2⟩
  · rintro ⟨rfl, hq⟩
    exact Sigma.ext rfl (heq_of_eq hq)

private lemma levelCoordMap_comm {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (n : ℕ) (x : UnramifiedIwasawaDivisor T) :
    levelCoordMap T n ((iwasawaUnramifiedMatrix T).mulVecLin x) =
      ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).map
        (Int.castRingHom ℤ_[p])).mulVecLin (levelCoordMap T n x) := by
  classical
  let U := {v : T.base.V // v ∉ T.ramified}
  let G := Multiplicative (ZMod (p ^ n))
  let Un := {x : (T.layerGraph n).V // x ∉ layerRamified T n}
  let Ln : Matrix Un Un ℤ_[p] :=
    (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).map (Int.castRingHom ℤ_[p])
  let eU := unramifiedLayerEquiv T n
  let lc := TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n
  let coeffEquiv : MonoidAlgebra ℤ_[p] G ≃+ (G →₀ ℤ_[p]) := MonoidAlgebra.coeffAddEquiv
  funext z
  obtain ⟨⟨w, h⟩, rfl⟩ := eU.surjective z
  rw [levelCoordMap_apply_equiv]
  change (lc (∑ u : U, iwasawaUnramifiedMatrix T w u * x u)).coeff h =
    ∑ z' : Un, Ln (eU (w, h)) z' * levelCoordMap T n x z'
  have hsum_coeff : (lc (∑ u : U, iwasawaUnramifiedMatrix T w u * x u)).coeff h =
      ∑ u : U, (lc (iwasawaUnramifiedMatrix T w u * x u)).coeff h := by
    rw [map_sum]
    have hcoe : ∀ (s : Finset U) (f : U → MonoidAlgebra ℤ_[p] G),
        (∑ u ∈ s, f u).coeff h = ∑ u ∈ s, (f u).coeff h := fun s f ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    exact hcoe Finset.univ _
  rw [hsum_coeff]
  rw [← Fintype.sum_equiv eU (fun ug ↦ Ln (eU (w, h)) (eU ug) * levelCoordMap T n x (eU ug))
    (fun z' ↦ Ln (eU (w, h)) z' * levelCoordMap T n x z') (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hlevel : ∀ k : G, levelCoordMap T n x (eU (u, k)) = (lc (x u)).coeff k := fun k ↦
    levelCoordMap_apply_equiv T n x u k
  simp_rw [hlevel]
  have hval_layer :
      ∀ k : G, valency (T.layerGraph n) (eU (u, k)).1 = valency T.base u.1 := fun k ↦ by
    rw [valency_def, valency_def]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun ⟨d, g⟩ he ↦ mem_incidentDarts.mpr
        ((layerGraph_eq_mk_iff T n d g u.1 k).mp (mem_incidentDarts.mp he)).1)
      (fun ⟨d₁, g₁⟩ he₁ ⟨d₂, g₂⟩ he₂ heq ↦ by
        dsimp only at heq; subst heq
        have hq₁ := ((layerGraph_eq_mk_iff T n d₁ g₁ u.1 k).mp (mem_incidentDarts.mp he₁)).2
        have hq₂ := ((layerGraph_eq_mk_iff T n d₁ g₂ u.1 k).mp (mem_incidentDarts.mp he₂)).2
        exact Prod.ext rfl (((layer_quotient_mk_eq_iff T n u.2 g₁ k).mp hq₁).trans
          ((layer_quotient_mk_eq_iff T n u.2 g₂ k).mp hq₂).symm))
      (fun d hd ↦ ⟨(d, k),
        mem_incidentDarts.mpr ((layerGraph_eq_mk_iff T n d k u.1 k).mpr
          ⟨mem_incidentDarts.mp hd, rfl⟩), rfl⟩)
  have hL_entry : ∀ k : G,
      Ln (eU (w, h)) (eU (u, k)) =
        (if w = u ∧ h = k then (valency T.base u.1 : ℤ_[p]) else 0) -
          ∑ e ∈ (incidentDarts T.base u.1).filter (fun e ↦ T.base.tgt e = w.1),
            if k * padicQuotientProj p n (T.voltage.1 e) = h then (1 : ℤ_[p]) else 0 := fun k ↦ by
    have hlap : unramifiedLaplacian (T.layerGraph n) (layerRamified T n) (eU (w, h)) (eU (u, k)) =
        (if (eU (w, h)).1 = (eU (u, k)).1 then (valency (T.layerGraph n) (eU (u, k)).1 : ℤ)
          else 0) -
        (((incidentDarts (T.layerGraph n) (eU (u, k)).1).filter
          fun e ↦ (T.layerGraph n).tgt e = (eU (w, h)).1).card : ℤ) := by
      rw [unramifiedLaplacian_apply, laplacianMatrix_def, Matrix.sub_apply, valencyMatrix_apply]
      by_cases heq : (eU (w, h)).1 = (eU (u, k)).1
      · rw [heq, adjMatrix_apply_self]; simp only [↓reduceIte, valency_def]
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := incidentDarts (T.layerGraph n) (eU (u, k)).1)
          (p := fun e ↦ (T.layerGraph n).tgt e = (eU (u, k)).1)
        have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops (T.layerGraph n)
          (eU (u, k)).1
        change _ + ((incidentDarts (T.layerGraph n) (eU (u, k)).1).filter
          fun e ↦ (T.layerGraph n).tgt e ≠ (eU (u, k)).1).card = _ at hsplit
        omega
      · simp only [heq, ↓reduceIte, adjMatrix_apply_of_ne (T.layerGraph n) heq, zero_sub,
          neg_inj, Nat.cast_inj]
        rw [card_darts_between_eq_undirectedEdgesBetween (T.layerGraph n) (Ne.symm heq),
          undirectedEdgesBetween_symm]
    have hcard_darts :
        ((incidentDarts (T.layerGraph n) (eU (u, k)).1).filter
            fun e ↦ (T.layerGraph n).tgt e = (eU (w, h)).1).card =
          ((incidentDarts T.base u.1).filter
            fun e ↦ T.base.tgt e = w.1 ∧ k * padicQuotientProj p n (T.voltage.1 e) = h).card :=
      Finset.card_bij (fun e _ ↦ e.1)
        (fun ⟨d, g⟩ he ↦ by
          have he' := Finset.mem_filter.mp he
          have hs := (layerGraph_eq_mk_iff T n d g u.1 k).mp (mem_incidentDarts.mp he'.1)
          have ht : (⟨T.base.src (T.base.rev d),
              QuotientGroup.mk (g * (T.layerVoltage n).1 d)⟩ : (T.layerGraph n).V) =
              ⟨w.1, QuotientGroup.mk h⟩ := he'.2
          have ht' := (layerGraph_eq_mk_iff T n (T.base.rev d)
            (g * (T.layerVoltage n).1 d) w.1 h).mp ht
          have hg : g = k := (layer_quotient_mk_eq_iff T n u.2 g k).mp hs.2
          have htg : g * (T.layerVoltage n).1 d = h :=
            (layer_quotient_mk_eq_iff T n w.2 (g * (T.layerVoltage n).1 d) h).mp ht'.2
          exact Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr hs.1, ht'.1, hg ▸ htg⟩)
        (fun ⟨d₁, g₁⟩ he₁ ⟨d₂, g₂⟩ he₂ heq ↦ by
          dsimp only at heq; subst heq
          have hq₁ := ((layerGraph_eq_mk_iff T n d₁ g₁ u.1 k).mp
            (mem_incidentDarts.mp (Finset.mem_filter.mp he₁).1)).2
          have hq₂ := ((layerGraph_eq_mk_iff T n d₁ g₂ u.1 k).mp
            (mem_incidentDarts.mp (Finset.mem_filter.mp he₂).1)).2
          exact Prod.ext rfl (((layer_quotient_mk_eq_iff T n u.2 g₁ k).mp hq₁).trans
            ((layer_quotient_mk_eq_iff T n u.2 g₂ k).mp hq₂).symm))
        (fun d hd ↦ by
          simp only [Finset.mem_filter, mem_incidentDarts] at hd
          refine ⟨(d, k), Finset.mem_filter.mpr
            ⟨mem_incidentDarts.mpr ((layerGraph_eq_mk_iff T n d k u.1 k).mpr ⟨hd.1, rfl⟩),
             (layerGraph_eq_mk_iff T n (T.base.rev d)
               (k * (T.layerVoltage n).1 d) w.1 h).mpr
               ⟨hd.2.1, congrArg QuotientGroup.mk hd.2.2⟩⟩, rfl⟩)
    have heq_iff : (eU (w, h)).1 = (eU (u, k)).1 ↔ w = u ∧ h = k :=
      ⟨fun heq ↦
        let p' := eU.injective (Subtype.ext heq)
        ⟨congrArg Prod.fst p', congrArg Prod.snd p'⟩,
       fun ⟨hwu, hhk⟩ ↦ by subst hwu hhk; rfl⟩
    simp only [Ln, Matrix.map_apply, eq_intCast, hlap, hval_layer, heq_iff, hcard_darts,
      Int.cast_sub, Int.cast_natCast]
    congr 1
    · split_ifs <;> simp
    · rw [← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum_dart_coeff :
      (∑ e ∈ (incidentDarts T.base u.1).filter (fun e ↦ T.base.tgt e = w.1),
        lc (padicGroupToPowerSeries p (T.voltage.1 e)) * lc (x u)).coeff h =
      ∑ e ∈ (incidentDarts T.base u.1).filter (fun e ↦ T.base.tgt e = w.1),
        (lc (padicGroupToPowerSeries p (T.voltage.1 e)) * lc (x u)).coeff h := by
    generalize ((incidentDarts T.base u.1).filter (fun e ↦ T.base.tgt e = w.1)) = s
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [map_mul, iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
    ramifiedVoltageAdj_apply_of_notMem T w.1 u.2, map_sub, map_sum, sub_mul,
    show ∀ a b : MonoidAlgebra ℤ_[p] G, (a - b).coeff h = a.coeff h - b.coeff h from
      fun a b ↦ by
        rw [sub_eq_add_neg, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_neg,
          Finsupp.add_apply, Finsupp.neg_apply, ← sub_eq_add_neg],
    Finset.sum_mul, hsum_dart_coeff]
  simp only [hL_entry, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · by_cases hwu : w = u
    · subst hwu
      rw [ramifiedValencyMatrix_apply_self_of_notMem T w.2, map_natCast,
        show ((valency T.base w.1 : MonoidAlgebra ℤ_[p] G) * lc (x w)).coeff h =
          (valency T.base w.1 : ℤ_[p]) * (lc (x w)).coeff h by
          rw [← nsmul_eq_mul]
          change (coeffEquiv (valency T.base w.1 • lc (x w))) h = _
          rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
          rfl]
      rw [Finset.sum_eq_single h]
      · simp
      · intro k _ hkh; simp [Ne.symm hkh]
      · intro hh; exact absurd (Finset.mem_univ h) hh
    · rw [ramifiedValencyMatrix_apply_of_ne T (fun heq ↦ hwu (Subtype.ext heq)),
        map_zero, zero_mul, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp [hwu]).symm
  · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [levelCoordinate_padicGroupToPowerSeries p n (T.voltage.1 e),
      MonoidAlgebra.coeff_single_mul_apply, one_mul]
    rw [Finset.sum_eq_single ((padicQuotientProj p n (T.voltage.1 e))⁻¹ * h)]
    · simp [mul_comm]
    · intro k _ hk
      have hne : k * padicQuotientProj p n (T.voltage.1 e) ≠ h := fun heq ↦
        hk (by rw [← heq, mul_comm k, inv_mul_cancel_left])
      simp [hne]
    · intro hh; exact absurd (Finset.mem_univ _) hh

end LevelCoordinateMap

/-- Level-`n` quotient isomorphism between `ℱ(T) / ω_n ℱ(T)` and the `ℤ_[p]`-cokernel of
`unramifiedLaplacian (T.layerGraph n) (layerRamified T n)`. -/
noncomputable def quotSMulTopUnramifiedEquivLayerCoker {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] (n : ℕ) :
    QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (unramifiedIwasawaModule T) ≃+
      (({x : (T.layerGraph n).V // x ∉ layerRamified T n} → ℤ_[p]) ⧸
        LinearMap.range
          ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).map
            (Int.castRingHom ℤ_[p])).mulVecLin) := by
  let Un := {x : (T.layerGraph n).V // x ∉ layerRamified T n}
  let Ln : Matrix Un Un ℤ_[p] :=
    (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).map (Int.castRingHom ℤ_[p])
  let ψ : UnramifiedIwasawaDivisor T →+ ((Un → ℤ_[p]) ⧸ LinearMap.range Ln.mulVecLin) :=
    (Submodule.mkQ (LinearMap.range Ln.mulVecLin)).toAddMonoidHom.comp (levelCoordMap T n)
  have hψ_surj : Function.Surjective ψ :=
    (Submodule.mkQ_surjective _).comp (levelCoordMap_surjective T n)
  have hψ_ker : AddMonoidHom.ker ψ = (iwasawaLevelSubmodule T n).toAddSubgroup := by
    rw [iwasawaLevelSubmodule_def, iwasawaPrincipalSubmodule_eq_range T]
    ext x
    simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
      Submodule.mem_toAddSubgroup, Submodule.mem_sup]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := levelCoordMap_surjective T n w
      have hdiff : x - (iwasawaUnramifiedMatrix T).mulVecLin y ∈
          AddMonoidHom.ker (levelCoordMap T n) := by
        rw [AddMonoidHom.mem_ker, map_sub, levelCoordMap_comm, hw, sub_self]
      rw [levelCoordMap_ker] at hdiff
      exact ⟨x - (iwasawaUnramifiedMatrix T).mulVecLin y, hdiff,
        (iwasawaUnramifiedMatrix T).mulVecLin y, ⟨y, rfl⟩, sub_add_cancel _ _⟩
    · rintro ⟨a, ha, b, ⟨y, rfl⟩, rfl⟩
      have ha0 : levelCoordMap T n a = 0 :=
        AddMonoidHom.mem_ker.mp ((levelCoordMap_ker T n).symm ▸ ha)
      exact ⟨levelCoordMap T n y, by rw [map_add, ha0, zero_add, levelCoordMap_comm]⟩
  exact (levelSubmoduleQuotEquivQuotSMulTop T n).symm.toAddEquiv.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)

/-- Level-`n` quotient isomorphism (`main.tex:3213`):
`ℱ(T) / ω_n ℱ(T) ≃+ ℤ_[p] ⊗[ℤ] UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n)`. -/
noncomputable def quotSMulTopUnramifiedEquivTensorDivQuot {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] (n : ℕ) :
    QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (unramifiedIwasawaModule T) ≃+
      TensorProduct ℤ ℤ_[p] (UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n)) :=
  (quotSMulTopUnramifiedEquivLayerCoker T n).trans <|
    (tensorProductIntCokernelEquiv (p := p)
      (unramifiedLaplacian (T.layerGraph n) (layerRamified T n))).symm.trans <|
      (LinearEquiv.lTensor ℤ_[p]
        (unramifiedDivisorQuotientEquivIntCokernel (T.layerGraph n)
          (layerRamified T n)).toIntLinearEquiv.symm).toAddEquiv

/-- Finiteness and `p`-part cardinality of `ℱ(T) / ω_n ℱ(T)` at every layer `n`. -/
theorem finite_and_padicValNat_quotSMulTop_unramifiedIwasawaModule {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified) (n : ℕ) :
    Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (unramifiedIwasawaModule T)) ∧
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (unramifiedIwasawaModule T))) =
        padicValNat p (Nat.card (UnramifiedDivisorQuotient (T.layerGraph n)
          (layerRamified T n))) ∧
      padicValNat p (Nat.card (UnramifiedDivisorQuotient (T.layerGraph n)
          (layerRamified T n))) =
        padicValNat p ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det.natAbs) := by
  classical
  have ⟨v₀, hv₀⟩ := hR
  have hconn_n : (T.layerGraph n).Connected :=
    layerGraph_connected T hconn ⟨v₀, hv₀, htot v₀ hv₀⟩ n
  have hR_n : (layerRamified T n).Nonempty :=
    ⟨⟨v₀, 1⟩, (mem_layerRamified_iff T n _).mpr hv₀⟩
  have hdet_pos := det_unramifiedLaplacian_pos (T.layerGraph n) (layerRamified T n) hconn_n hR_n
  have hcard_eq : Nat.card (UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n)) =
      (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det.natAbs := by
    have h1 : (Nat.card (UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n)) : ℤ) =
        ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det.natAbs : ℤ) := by
      rw [natCard_unramifiedDivisorQuotient_eq_det_unramifiedLaplacian _ _ hconn_n hR_n,
        Int.natAbs_of_nonneg hdet_pos.le]
    exact_mod_cast h1
  have : Finite (UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact Int.natAbs_ne_zero.mpr hdet_pos.ne')
  obtain ⟨hfinT, hcardT⟩ := finite_and_natCard_tensorProduct_padicInt (p := p)
    (G := UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n))
  let e := quotSMulTopUnramifiedEquivTensorDivQuot T n
  refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_, congrArg (padicValNat p) hcard_eq⟩
  rw [Nat.card_congr e.toEquiv, hcardT, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

end LevelQuotientBridge

/-! ### 2. Theorem 6.8, Remark 6.10, and GV24 Spanning-Tree Growth -/

section GrowthFormulas

/-- **Theorem 6.8**: for a finite connected totally ramified
branched `ℤ_p`-tower with `1 ≤ |R| ≤ 2` ramified vertices, the `p`-adic valuation of the
segmental spanning forest count `F_t(X_n)` satisfies Iwasawa's asymptotic formula with
`μ = μ(ℱ(T))` and `λ = λ(ℱ(T))`. -/
theorem segmentalForestCount_growth_iwasawa {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR1 : 1 ≤ T.ramified.ncard) (hR2 : T.ramified.ncard ≤ 2)
    (htot : T.IsTotallyRamified) :
    ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      (padicValNat p (segmentalForestCount (T.layerGraph n) (layerRamified T n)) : ℤ) =
        (TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) : ℤ) * (p : ℤ) ^ n +
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) : ℤ) * (n : ℤ) +
          ν := by
  have hR : T.ramified.Nonempty := (Set.ncard_pos (Set.toFinite T.ramified)).mp (by omega)
  have hfin : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (unramifiedIwasawaModule T)) :=
    fun n ↦ (finite_and_padicValNat_quotSMulTop_unramifiedIwasawaModule T hconn hR htot n).1
  obtain ⟨_, N, ν, hgrowth⟩ :=
    Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries_padicInt (p := p) hfin
  refine ⟨N, ν, fun n hn ↦ ?_⟩
  have ⟨v₀, hv₀⟩ := hR
  have hconn_n : (T.layerGraph n).Connected :=
    layerGraph_connected T hconn ⟨v₀, hv₀, htot v₀ hv₀⟩ n
  have hcard_n : Nat.card (layerRamified T n) = T.ramified.ncard := by
    rw [card_layerRamified_of_isTotallyRamified T htot n, Nat.card_coe_set_eq]
  have hF : segmentalForestCount (T.layerGraph n) (layerRamified T n) =
      Nat.card (UnramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n)) :=
    segmentalForestCount_eq_natCard_unramifiedDivisorQuotient (T.layerGraph n) (layerRamified T n)
      hconn_n (hcard_n ▸ hR1) (hcard_n ▸ hR2)
  rw [hF, ← (finite_and_padicValNat_quotSMulTop_unramifiedIwasawaModule T hconn hR htot n).2.1]
  exact (hgrowth n hn).2

/-- **Remark 6.10(1)**: when the voltage assignment is trivial, `λ(ℱ(T)) = 0`,
`μ(ℱ(T)) = ord_p(F_t(X))`, and `ord_p(F_t(X_n)) = μ(ℱ(T)) * p ^ n` holds for all `n ≥ 0`. -/
theorem segmentalForestCount_growth_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR1 : 1 ≤ T.ramified.ncard) (hR2 : T.ramified.ncard ≤ 2)
    (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1) :
    TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) =
        padicValNat p (segmentalForestCount T.base T.ramified) ∧
      ∀ n : ℕ, padicValNat p (segmentalForestCount (T.layerGraph n) (layerRamified T n)) =
        TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) * p ^ n := by
  classical
  have hR : T.ramified.Nonempty := (Set.ncard_pos (Set.toFinite T.ramified)).mp (by omega)
  have hF_det : (segmentalForestCount T.base T.ramified : ℤ) =
      (unramifiedLaplacian T.base T.ramified).det :=
    segmentalForestCount_eq_det_unramifiedLaplacian T.base T.ramified hconn
      (by rwa [Nat.card_coe_set_eq]) (by rwa [Nat.card_coe_set_eq])
  have hF_ne : segmentalForestCount T.base T.ramified ≠ 0 := by
    have hpos := det_unramifiedLaplacian_pos T.base T.ramified hconn hR; omega
  have hdet_C : (iwasawaMatrix T).det =
      PowerSeries.C (segmentalForestCount T.base T.ramified : ℤ_[p]) := by
    rw [det_iwasawaMatrix_of_trivial_voltage T htriv, ← hF_det]; simp
  obtain ⟨_, _, hmu, hlam⟩ := unramifiedIwasawaModule_torsion_and_charIdeal T hconn hR
  have hlam0 : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) = 0 := by
    rw [hlam, hdet_C, PowerSeries.lambdaInvariant_C]
  have hmu_eq : TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) =
      padicValNat p (segmentalForestCount T.base T.ramified) := by
    rw [hdet_C, PowerSeries.muInvariant_C, addVal_padicInt_natCast hF_ne] at hmu
    exact_mod_cast hmu
  refine ⟨hlam0, hmu_eq, fun n ↦ ?_⟩
  rw [segmentalForestCount_layerGraph_of_trivial_voltage T htot htriv n,
    Nat.padicValNat_def, Nat.multiplicity_pow, ← Nat.padicValNat_def, hmu_eq, mul_comm]

/-- The Iwasawa `μ`-invariant `μ(T)` of a branched `ℤ_p`-tower `T`. -/
noncomputable def towerMu {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] : ℕ :=
  TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T)

/-- Unfolded definition of `towerMu`. -/
theorem towerMu_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] :
    towerMu T = TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) := by rfl

/-- The Iwasawa `λ`-invariant `λ(T) = λ(ℱ(T)) + (|R| - 1)` of a branched `ℤ_p`-tower `T`. -/
noncomputable def towerLambda {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] : ℕ :=
  TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) + (T.ramified.ncard - 1)

/-- Unfolded definition of `towerLambda`. -/
theorem towerLambda_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] :
    towerLambda T =
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) +
        (T.ramified.ncard - 1) := by rfl

/-- `towerMu T` equals `TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianIwasawaModule T)`. -/
theorem towerMu_eq_jacobianIwasawaModule {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) :
    towerMu T = TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianIwasawaModule T) := by
  classical
  rw [towerMu_def, (jacobianIwasawaModule_charIdeal_and_invariants T hconn hR).2.2.1]

/-- `towerLambda T` equals `TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (jacobianIwasawaModule T)`. -/
theorem towerLambda_eq_jacobianIwasawaModule {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) :
    towerLambda T = TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (jacobianIwasawaModule T) := by
  classical
  rw [towerLambda_def, (jacobianIwasawaModule_charIdeal_and_invariants T hconn hR).2.2.2]

/-- **GV24 Spanning-Tree Iwasawa Growth Formula** (Section 6.3, `main.tex:3223-3228`): for every
finite connected totally ramified branched `ℤ_p`-tower with nonempty ramified set,
`ord_p(κ(X_n)) = towerMu T * p ^ n + towerLambda T * n + ν` for all sufficiently large `n`. -/
theorem spanningTreeCount_growth_iwasawa {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified) :
    ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      (padicValNat p (T.layerGraph n).toGraph.spanningTreeCount : ℤ) =
        (towerMu T : ℤ) * (p : ℤ) ^ n + (towerLambda T : ℤ) * (n : ℤ) + ν := by
  classical
  have hp : p.Prime := Fact.out
  have hfin : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (unramifiedIwasawaModule T)) :=
    fun n ↦ (finite_and_padicValNat_quotSMulTop_unramifiedIwasawaModule T hconn hR htot n).1
  obtain ⟨_, N, ν₀, hgrowth⟩ :=
    Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries_padicInt (p := p) hfin
  let ν : ℤ := ν₀ + (padicValNat p T.base.toGraph.spanningTreeCount : ℤ) -
    (padicValNat p (unramifiedLaplacian T.base T.ramified).det.natAbs : ℤ)
  refine ⟨N, ν, fun n hn ↦ ?_⟩
  have ⟨v₀, hv₀⟩ := hR
  have hconn_n : (T.layerGraph n).Connected :=
    layerGraph_connected T hconn ⟨v₀, hv₀, htot v₀ hv₀⟩ n
  have hR_n : (layerRamified T n).Nonempty := ⟨⟨v₀, 1⟩, (mem_layerRamified_iff T n _).mpr hv₀⟩
  have hdet0_pos := det_unramifiedLaplacian_pos T.base T.ramified hconn hR
  have hdetn_pos := det_unramifiedLaplacian_pos (T.layerGraph n) (layerRamified T n) hconn_n hR_n
  have hκ0_pos : 0 < T.base.toGraph.spanningTreeCount := by
    let _ : Finite T.base.Edge := Finite.of_surjective T.base.edge T.base.edge_surjective
    let _ : Finite T.base.toGraph.edgeSet := Subtype.finite
    exact (T.base.connected_toGraph_iff.mpr hconn).spanningTreeCount_pos
  have hκn_pos : 0 < (T.layerGraph n).toGraph.spanningTreeCount := by
    let _ : Finite (T.layerGraph n).Edge :=
      Finite.of_surjective (T.layerGraph n).edge (T.layerGraph n).edge_surjective
    let _ : Finite (T.layerGraph n).toGraph.edgeSet := Subtype.finite
    exact ((T.layerGraph n).connected_toGraph_iff.mpr hconn_n).spanningTreeCount_pos
  have hmul_nat : (unramifiedLaplacian T.base T.ramified).det.natAbs *
        (T.layerGraph n).toGraph.spanningTreeCount =
      p ^ (n * (T.ramified.ncard - 1)) * T.base.toGraph.spanningTreeCount *
        (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det.natAbs := by
    have h1 : (((unramifiedLaplacian T.base T.ramified).det.natAbs *
        (T.layerGraph n).toGraph.spanningTreeCount : ℕ) : ℤ) =
        (((p ^ (n * (T.ramified.ncard - 1)) * T.base.toGraph.spanningTreeCount *
          (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det.natAbs : ℕ)) : ℤ) := by
      push_cast
      rw [abs_of_nonneg hdet0_pos.le, abs_of_nonneg hdetn_pos.le, ← Nat.card_coe_set_eq]
      exact det_unramifiedLaplacian_mul_spanningTreeCount_layerGraph T hR htot n
    exact_mod_cast h1
  have hval_eq : padicValNat p (unramifiedLaplacian T.base T.ramified).det.natAbs +
        padicValNat p (T.layerGraph n).toGraph.spanningTreeCount =
      n * (T.ramified.ncard - 1) + padicValNat p T.base.toGraph.spanningTreeCount +
        padicValNat p (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det.natAbs := by
    have h := congrArg (multiplicity p) hmul_nat
    rw [Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr hdet0_pos.ne') hκn_pos.ne',
      Nat.multiplicity_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hκ0_pos.ne')
        (Int.natAbs_ne_zero.mpr hdetn_pos.ne'),
      Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hκ0_pos.ne',
      Nat.multiplicity_prime_pow] at h
    simpa only [Nat.padicValNat_def] using h
  have hbridge :=
    (finite_and_padicValNat_quotSMulTop_unramifiedIwasawaModule T hconn hR htot n).2
  have hg := (hgrowth n hn).2
  rw [hbridge.1, hbridge.2] at hg
  have hval_int : (padicValNat p (unramifiedLaplacian T.base T.ramified).det.natAbs : ℤ) +
        (padicValNat p (T.layerGraph n).toGraph.spanningTreeCount : ℤ) =
      (n : ℤ) * ((T.ramified.ncard - 1 : ℕ) : ℤ) +
        (padicValNat p T.base.toGraph.spanningTreeCount : ℤ) +
        (padicValNat p (unramifiedLaplacian (T.layerGraph n)
          (layerRamified T n)).det.natAbs : ℤ) := by exact_mod_cast hval_eq
  rw [towerMu_def, towerLambda_def]; push_cast; linarith

/-- Uniqueness of `(towerMu T, towerLambda T)` from the asymptotic growth of `ord_p(κ(X_n))`. -/
theorem towerMu_towerLambda_unique {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified)
    {μ l ν : ℤ} {N : ℕ}
    (h : ∀ n ≥ N,
      (padicValNat p (T.layerGraph n).toGraph.spanningTreeCount : ℤ) =
        μ * (p : ℤ) ^ n + l * (n : ℤ) + ν) :
    μ = (towerMu T : ℤ) ∧ l = (towerLambda T : ℤ) := by
  obtain ⟨N₀, ν₀, h0⟩ := spanningTreeCount_growth_iwasawa T hconn hR htot
  have hEq := Iwasawa.eq_of_forall_ge_pow_mul_add_mul_add_eq (Fact.out : p.Prime).two_le
    (N := max N N₀) fun n hn ↦
      (h n (le_trans (le_max_left _ _) hn)).symm.trans (h0 n (le_trans (le_max_right _ _) hn))
  exact ⟨hEq.1, hEq.2.1⟩

end GrowthFormulas

/-! ### 3. Proposition 6.11, Corollary 6.13, Theorem C, and Corollary 5.14 -/

section SegmentDecompositionInvariants

private lemma segmentIdTower_connected {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified) (s : SegmentId T.base T.ramified) :
    (segmentIdTower T hweak s).base.Connected :=
  (Segment.ofId T.base T.ramified hweak s).connected

private lemma segmentIdTower_ramified_ncard {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) :
    (segmentIdTower T hweak s).ramified.ncard =
      (Segment.ofId T.base T.ramified hweak s).ramifiedCount := by
  rw [← Nat.card_coe_set_eq, ← (Segment.ofId T.base T.ramified hweak s).card_ramifiedVerts]
  exact Nat.card_congr
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma segmentIdTower_ramified_bounds {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) :
    1 ≤ (segmentIdTower T hweak s).ramified.ncard ∧
      (segmentIdTower T hweak s).ramified.ncard ≤ 2 := by
  rw [segmentIdTower_ramified_ncard T hweak s]
  rcases (Segment.ofId T.base T.ramified hweak s).ramifiedCount_mem with h1 | h2 <;> omega

private lemma segmentIdTower_ramified_nonempty {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.V] (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) : (segmentIdTower T hweak s).ramified.Nonempty :=
  (Set.ncard_pos (Set.toFinite _)).mp <| by
    have := (segmentIdTower_ramified_bounds T hweak s).1; omega

private lemma segmentIdTower_isTotallyRamified {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified) (s : SegmentId T.base T.ramified)
    (htot : T.IsTotallyRamified) : (segmentIdTower T hweak s).IsTotallyRamified :=
  fun u hu ↦ htot u.1 hu

/-- The segmental forest `μ`-invariant `μ_s^{(t_s)}` of a segment `s`. -/
noncomputable def segmentForestMu {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E]
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) : ℕ :=
  TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule (segmentIdTower T hweak s))

/-- Unfolded definition of `segmentForestMu`. -/
theorem segmentForestMu_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E]
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) :
    segmentForestMu T hweak s =
      TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule (segmentIdTower T hweak s)) :=
  by rfl

/-- The segmental forest `λ`-invariant `λ_s^{(t_s)}` of a segment `s`. -/
noncomputable def segmentForestLambda {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E]
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) : ℕ :=
  TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule (segmentIdTower T hweak s))

/-- Unfolded definition of `segmentForestLambda`. -/
theorem segmentForestLambda_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E]
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) :
    segmentForestLambda T hweak s =
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
        (unramifiedIwasawaModule (segmentIdTower T hweak s)) := by rfl

/-- **Proposition 6.11** (cokernel presentation, `main.tex:3230-3258`): under a segment
decomposition, `Char_Λ(Pic_Λ(T)) = (X ^ |R|) * ∏ s, Char_Λ(ℱ(S^s))`. -/
theorem charIdeal_picardIwasawaModule_eq_X_pow_mul_prod_segments {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardIwasawaModule T) =
      Ideal.span {PowerSeries.X ^ T.ramified.ncard} *
        ∏ s : SegmentId T.base T.ramified,
          TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧
            (unramifiedIwasawaModule (segmentIdTower T hweak s)) := by
  classical
  intro hweak
  rw [(picardIwasawaModule_torsion_and_charIdeal T hconn hR).2.1,
    det_modifiedIwasawaMatrix_eq_X_pow_mul_prod_segments T hconn hR hseg,
    Nat.card_coe_set_eq, ← Ideal.span_singleton_mul_span_singleton, ideal_span_singleton_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦
    ((unramifiedIwasawaModule_torsion_and_charIdeal (segmentIdTower T hweak s)
      (segmentIdTower_connected T hweak s) (segmentIdTower_ramified_nonempty T hweak s)).2.1).symm

/-- **Corollary 6.13** (`main.tex:3321-3351`): per-segment and global relationships between tower
Iwasawa invariants and segmental forest invariants. -/
theorem iwasawa_invariants_segment_decomposition {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (∀ s : SegmentId T.base T.ramified,
        towerMu (segmentIdTower T hweak s) = segmentForestMu T hweak s ∧
        towerLambda (segmentIdTower T hweak s) =
          segmentForestLambda T hweak s + ((segmentIdTower T hweak s).ramified.ncard - 1)) ∧
      towerMu T = ∑ s : SegmentId T.base T.ramified, towerMu (segmentIdTower T hweak s) ∧
      towerLambda T =
        (∑ s : SegmentId T.base T.ramified, segmentForestLambda T hweak s) +
          (T.ramified.ncard - 1) := by
  classical
  intro hweak
  have hseg_mu_lam : ∀ s : SegmentId T.base T.ramified,
      (segmentForestMu T hweak s : ℕ∞) =
          (iwasawaMatrix (segmentIdTower T hweak s)).det.muInvariant ∧
        segmentForestLambda T hweak s =
          (iwasawaMatrix (segmentIdTower T hweak s)).det.lambdaInvariant := fun s ↦ by
    have h := unramifiedIwasawaModule_torsion_and_charIdeal (segmentIdTower T hweak s)
      (segmentIdTower_connected T hweak s) (segmentIdTower_ramified_nonempty T hweak s)
    exact ⟨by rw [segmentForestMu_def]; exact h.2.2.1,
      by rw [segmentForestLambda_def]; exact h.2.2.2⟩
  obtain ⟨_, _, hTmu, hTlam⟩ := unramifiedIwasawaModule_torsion_and_charIdeal T hconn hR
  have hdet_prod := det_iwasawaMatrix_eq_prod_segments T hconn hR hseg
  have hmu_global : towerMu T =
      ∑ s : SegmentId T.base T.ramified, segmentForestMu T hweak s := by
    have h1 : (towerMu T : ℕ∞) =
        ((∑ s : SegmentId T.base T.ramified, segmentForestMu T hweak s : ℕ) : ℕ∞) := by
      rw [towerMu_def, hTmu, hdet_prod, powerSeries_muInvariant_prod, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ ↦ (hseg_mu_lam s).1.symm
    exact_mod_cast h1
  have hlam_global :
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) =
        ∑ s : SegmentId T.base T.ramified, segmentForestLambda T hweak s := by
    rw [hTlam, hdet_prod, powerSeries_lambdaInvariant_prod _ _ fun s _ ↦
      det_iwasawaMatrix_ne_zero (segmentIdTower T hweak s)
        (segmentIdTower_connected T hweak s) (segmentIdTower_ramified_nonempty T hweak s)]
    exact Finset.sum_congr rfl fun s _ ↦ (hseg_mu_lam s).2.symm
  refine ⟨fun s ↦ ⟨by rw [towerMu_def, segmentForestMu_def],
      by rw [towerLambda_def, segmentForestLambda_def]⟩, ?_, by rw [towerLambda_def, hlam_global]⟩
  rw [hmu_global]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [towerMu_def, segmentForestMu_def]

/-- When `T.base` is connected, `T.ramified` is nonempty, and `T` is totally ramified, the
projective-limit Picard module `picardProjLim T = lim_n (ℤ_[p] ⊗[ℤ] Pic(X_n))` is `Λ`-torsion
with characteristic ideal `(det(D' - B)) = (X ^ |R| * det(M_α))` (`main.tex:3235, 3257`). -/
theorem picardProjLim_torsion_and_charIdeal {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (picardProjLim T) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardProjLim T) =
        Ideal.span {(modifiedIwasawaMatrix T).det} ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardProjLim T) =
        Ideal.span {PowerSeries.X ^ T.ramified.ncard * (iwasawaMatrix T).det} := by
  let e := picardProjLimEquiv T htot
  obtain ⟨hPicTors, hdet, hprod⟩ := picardIwasawaModule_torsion_and_charIdeal T hconn hR
  have hTors : Module.IsTorsion ℤ_[p]⟦X⟧ (picardProjLim T) := fun x ↦ by
    obtain ⟨⟨a, ha⟩, ha0⟩ := @hPicTors (e x)
    refine ⟨⟨a, ha⟩, e.injective ?_⟩
    change e ((a : ℤ_[p]⟦X⟧) • x) = e 0
    rw [LinearEquiv.map_smul, map_zero]
    exact ha0
  refine ⟨hTors, ?_, ?_⟩
  · rw [e.charIdeal_eq]; exact hdet
  · rw [e.charIdeal_eq]; exact hprod

/-- Exact relation `Char_Λ(Pic_Λ(X_∞)) = (X) * Char_Λ(Jac_Λ(X_∞))` and Iwasawa invariants of
`jacobianProjLim T = lim_n (ℤ_[p] ⊗[ℤ] Jac(X_n))` (`main.tex:3346`). -/
theorem jacobianProjLim_charIdeal_and_invariants {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified) :
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardProjLim T) =
        Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} *
          TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (jacobianProjLim T) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (jacobianProjLim T) =
        Ideal.span {PowerSeries.X ^ (T.ramified.ncard - 1) * (iwasawaMatrix T).det} ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianProjLim T) =
        TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (jacobianProjLim T) =
        TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) +
          (T.ramified.ncard - 1) := by
  rw [(picardProjLimEquiv T htot).charIdeal_eq, (jacobianProjLimEquiv T htot).charIdeal_eq,
    (jacobianProjLimEquiv T htot).muInvariant_eq, (jacobianProjLimEquiv T htot).lambdaInvariant_eq]
  exact jacobianIwasawaModule_charIdeal_and_invariants T hconn hR

/-- **Proposition 6.11** (projective-limit form, `main.tex:3230-3238`): for a finite connected
totally ramified branched `ℤ_p`-tower with a segment decomposition,
`Char_Λ(lim_n (ℤ_p ⊗ Pic(X_n))) = (X ^ |R|) * ∏ s, Char_Λ(ℱ(S^s))`. -/
theorem charIdeal_picardProjLim_eq_X_pow_mul_prod_segments {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardProjLim T) =
      Ideal.span {PowerSeries.X ^ T.ramified.ncard} *
        ∏ s : SegmentId T.base T.ramified,
          TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧
            (unramifiedIwasawaModule (segmentIdTower T hweak s)) := by
  let _ : Fintype T.base.V := Fintype.ofFinite T.base.V
  rw [(picardProjLimEquiv T htot).charIdeal_eq]
  exact charIdeal_picardIwasawaModule_eq_X_pow_mul_prod_segments T hconn hR hseg

/-- **Corollary 6.13** (projective-limit form, `main.tex:3321-3351`): per-segment and global
Iwasawa invariants of the projective-limit Jacobian modules `jacobianProjLim` in terms of
segmental forest invariants. -/
theorem iwasawa_invariants_segment_decomposition_projLim {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (∀ s : SegmentId T.base T.ramified,
        TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianProjLim (segmentIdTower T hweak s)) =
          segmentForestMu T hweak s ∧
        TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (jacobianProjLim (segmentIdTower T hweak s)) =
          segmentForestLambda T hweak s + ((segmentIdTower T hweak s).ramified.ncard - 1)) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianProjLim T) =
        ∑ s : SegmentId T.base T.ramified,
          TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianProjLim (segmentIdTower T hweak s)) ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (jacobianProjLim T) =
        (∑ s : SegmentId T.base T.ramified, segmentForestLambda T hweak s) +
          (T.ramified.ncard - 1) := by
  classical
  intro hweak
  obtain ⟨hseg_eq, hmu, hlam⟩ := iwasawa_invariants_segment_decomposition T hconn hR hseg
  have hsegJ : ∀ s : SegmentId T.base T.ramified,
      TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianProjLim (segmentIdTower T hweak s)) =
        towerMu (segmentIdTower T hweak s) ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (jacobianProjLim (segmentIdTower T hweak s)) =
        towerLambda (segmentIdTower T hweak s) := fun s ↦ by
    have hJ := jacobianProjLim_charIdeal_and_invariants (segmentIdTower T hweak s)
      (segmentIdTower_connected T hweak s) (segmentIdTower_ramified_nonempty T hweak s)
      (segmentIdTower_isTotallyRamified T hweak s htot)
    exact ⟨hJ.2.2.1.trans (towerMu_def _).symm, hJ.2.2.2.trans (towerLambda_def _).symm⟩
  have hTJ := jacobianProjLim_charIdeal_and_invariants T hconn hR htot
  refine ⟨fun s ↦ ⟨(hsegJ s).1.trans (hseg_eq s).1, (hsegJ s).2.trans (hseg_eq s).2⟩, ?_,
    hTJ.2.2.2.trans ((towerLambda_def T).symm.trans hlam)⟩
  rw [hTJ.2.2.1, ← towerMu_def T, hmu]
  exact Finset.sum_congr rfl fun s _ ↦ (hsegJ s).1.symm

/-- **Introduction Theorem C** (`main.tex:310-325`): combining Theorem 6.8 on every segment with
Corollary 6.13 for a finite connected totally ramified branched `ℤ_p`-tower admitting a segment
decomposition. -/
theorem theorem_C_segment_growth_and_invariants {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (∀ s : SegmentId T.base T.ramified,
        ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
          (padicValNat p (segmentalForestCount ((segmentIdTower T hweak s).layerGraph n)
              (layerRamified (segmentIdTower T hweak s) n)) : ℤ) =
            (segmentForestMu T hweak s : ℤ) * (p : ℤ) ^ n +
              (segmentForestLambda T hweak s : ℤ) * (n : ℤ) + ν) ∧
      towerMu T = ∑ s : SegmentId T.base T.ramified, segmentForestMu T hweak s ∧
      towerLambda T =
        (∑ s : SegmentId T.base T.ramified, segmentForestLambda T hweak s) +
          (T.ramified.ncard - 1) := by
  intro hweak
  obtain ⟨hseg_eq, hmu, hlam⟩ := iwasawa_invariants_segment_decomposition T hconn hR hseg
  refine ⟨fun s ↦ ?_, by rw [hmu]; exact Finset.sum_congr rfl fun s _ ↦ (hseg_eq s).1, hlam⟩
  obtain ⟨h1, h2⟩ := segmentIdTower_ramified_bounds T hweak s
  simpa only [← segmentForestMu_def, ← segmentForestLambda_def] using
    segmentalForestCount_growth_iwasawa (segmentIdTower T hweak s)
      (segmentIdTower_connected T hweak s) h1 h2 (segmentIdTower_isTotallyRamified T hweak s htot)

/-- **Corollary 5.14** (`main.tex:2263-2273`): under trivial voltage assignment and a segment
decomposition, `det(D' - B) = (∏_s F_{t_s}(S^s)) * X ^ |R|`, `λ(T) = |R| - 1`, and
`μ(T) = ∑_s ord_p(F_{t_s}(S^s))`. -/
theorem det_modifiedIwasawaMatrix_and_invariants_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified)
    (htriv : ∀ e, T.voltage.1 e = 1) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (modifiedIwasawaMatrix T).det =
        (∏ s : SegmentId T.base T.ramified,
          (segmentalForestCount (segmentIdTower T hweak s).base
            (segmentIdTower T hweak s).ramified : ℤ_[p]⟦X⟧)) *
          PowerSeries.X ^ T.ramified.ncard ∧
      towerLambda T = T.ramified.ncard - 1 ∧
      towerMu T =
        ∑ s : SegmentId T.base T.ramified,
          padicValNat p (segmentalForestCount (segmentIdTower T hweak s).base
            (segmentIdTower T hweak s).ramified) := by
  intro hweak
  have hseg_F : ∀ s : SegmentId T.base T.ramified,
      (segmentalForestCount (segmentIdTower T hweak s).base
          (segmentIdTower T hweak s).ramified : ℤ) =
        (unramifiedLaplacian (segmentIdTower T hweak s).base
          (segmentIdTower T hweak s).ramified).det := fun s ↦ by
    obtain ⟨h1, h2⟩ := segmentIdTower_ramified_bounds T hweak s
    exact segmentalForestCount_eq_det_unramifiedLaplacian _ _
      (segmentIdTower_connected T hweak s) (by rwa [Nat.card_coe_set_eq])
      (by rwa [Nat.card_coe_set_eq])
  have hseg_F_ne : ∀ s : SegmentId T.base T.ramified,
      segmentalForestCount (segmentIdTower T hweak s).base
        (segmentIdTower T hweak s).ramified ≠ 0 := fun s ↦ by
    have hpos := det_unramifiedLaplacian_pos (segmentIdTower T hweak s).base
      (segmentIdTower T hweak s).ramified (segmentIdTower_connected T hweak s)
      (segmentIdTower_ramified_nonempty T hweak s)
    have hEq := hseg_F s; omega
  have hseg_det : ∀ s : SegmentId T.base T.ramified,
      (iwasawaMatrix (segmentIdTower T hweak s)).det =
        PowerSeries.C (segmentalForestCount (segmentIdTower T hweak s).base
          (segmentIdTower T hweak s).ramified : ℤ_[p]) := fun s ↦ by
    rw [det_iwasawaMatrix_of_trivial_voltage (segmentIdTower T hweak s) (fun e ↦ htriv e.1),
      ← hseg_F s]; simp
  have hdet_mod : (modifiedIwasawaMatrix T).det =
      (∏ s : SegmentId T.base T.ramified,
        (segmentalForestCount (segmentIdTower T hweak s).base
          (segmentIdTower T hweak s).ramified : ℤ_[p]⟦X⟧)) *
        PowerSeries.X ^ T.ramified.ncard := by
    rw [det_modifiedIwasawaMatrix_eq_X_pow_mul_prod_segments T hconn hR hseg,
      Nat.card_coe_set_eq, mul_comm]
    exact congrArg (· * _) (Finset.prod_congr rfl fun s _ ↦ by rw [hseg_det s]; simp)
  obtain ⟨hseg_eq, hmu, hlam⟩ := iwasawa_invariants_segment_decomposition T hconn hR hseg
  have hseg_lam0 : ∀ s : SegmentId T.base T.ramified,
      segmentForestLambda T hweak s = 0 := fun s ↦ by
    have h := (unramifiedIwasawaModule_torsion_and_charIdeal (segmentIdTower T hweak s)
      (segmentIdTower_connected T hweak s) (segmentIdTower_ramified_nonempty T hweak s)).2.2.2
    rw [segmentForestLambda_def, h, hseg_det s, PowerSeries.lambdaInvariant_C]
  have hseg_mu : ∀ s : SegmentId T.base T.ramified,
      segmentForestMu T hweak s =
        padicValNat p (segmentalForestCount (segmentIdTower T hweak s).base
          (segmentIdTower T hweak s).ramified) := fun s ↦ by
    have h := (unramifiedIwasawaModule_torsion_and_charIdeal (segmentIdTower T hweak s)
      (segmentIdTower_connected T hweak s) (segmentIdTower_ramified_nonempty T hweak s)).2.2.1
    rw [hseg_det s, PowerSeries.muInvariant_C, addVal_padicInt_natCast (hseg_F_ne s)] at h
    rw [segmentForestMu_def]; exact_mod_cast h
  refine ⟨hdet_mod, by rw [hlam]; simp [hseg_lam0], ?_⟩
  rw [hmu]; exact Finset.sum_congr rfl fun s _ ↦ (hseg_eq s).1.trans (hseg_mu s)

end SegmentDecompositionInvariants

end Papers.arxiv_2508_15677
