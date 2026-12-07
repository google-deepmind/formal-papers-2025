module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, "Computing the Elementary
   Symmetric Polynomials in Positive Characteristics", arXiv:2509.05009v3,
   https://arxiv.org/abs/2509.05009v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2509_05009.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Affine Dimension, Degeneration, and Kumar's Lemma

Commutative-algebra and affine-variety dimension machinery supporting Section 1, Section 2, and
Section 3.2 of Ian Orzel, *"Computing the Elementary Symmetric Polynomials in Positive
Characteristics"* (`arXiv:2509.05009v3`):

* Bridges between classical affine dimension `affineDim (orderTwoZeroSet f)` over algebraically
  closed fields and Krull dimension `orderTwoDim f`, plus base-change invariance.
* Dimension bounds for finite unions, partition subspaces, and coordinate subspaces.
* Homogeneity of minimal primes of homogeneous ideals.
* A unified `RatFunc F`-to-`F` specialization theorem (`ringKrullDim_spec_zero_ge`) proving both
  CKSV22 Lemma 5.8 (`orderTwoDim_sub_low_degree_le`) and border specialization for Section 3.2.
* Lemma 1.5 (`lem:kumar_lemma`, `kumar_lemma`, `kumar_lemma_affineDim`).
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial

/-! ### Basic Krull and affine dimension lemmas -/

section BasicDim

/-- Replacing an ideal by its radical preserves the Krull dimension of the quotient ring. -/
theorem ringKrullDim_quotient_radical {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  rw [← Ideal.topologicalKrullDim_zeroLocus, ← Ideal.topologicalKrullDim_zeroLocus]
  have h : PrimeSpectrum.zeroLocus (I.radical : Set R) = PrimeSpectrum.zeroLocus (I : Set R) :=
    PrimeSpectrum.zeroLocus_eq_iff.mpr I.radical_idem
  rw [h]

/-- Over an algebraically closed field, the affine dimension of `MvPolynomial.zeroLocus F I`
equals `ringKrullDim (MvPolynomial (Fin n) F ⧸ I)`. -/
theorem affineDim_zeroLocus_eq_ringKrullDim {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) F)) :
    affineDim (MvPolynomial.zeroLocus F I) = ringKrullDim (MvPolynomial (Fin n) F ⧸ I) := by
  rw [affineDim_eq_ringKrullDim_quotient, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
    ringKrullDim_quotient_radical]

/-- Over an algebraically closed field, `affineDim (orderTwoZeroSet f) = orderTwoDim f`. -/
theorem affineDim_orderTwoZeroSet_eq_orderTwoDim {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) :
    affineDim (orderTwoZeroSet f) = orderTwoDim f :=
  affineDim_zeroLocus_eq_ringKrullDim (orderTwoIdeal f)

/-- Over any field, `affineDim (orderTwoZeroSet f) ≤ orderTwoDim f`. -/
theorem affineDim_orderTwoZeroSet_le_orderTwoDim {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) :
    affineDim (orderTwoZeroSet f) ≤ orderTwoDim f := by
  have hle : orderTwoIdeal f ≤ MvPolynomial.vanishingIdeal F (orderTwoZeroSet f) :=
    MvPolynomial.le_vanishingIdeal_zeroLocus (orderTwoIdeal f)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)

/-- `affineDim` is monotone with respect to subset inclusion. -/
theorem affineDim_mono {F : Type*} [Field F] {n : ℕ} {V₁ V₂ : Set (Fin n → F)}
    (h : V₁ ⊆ V₂) : affineDim V₁ ≤ affineDim V₂ := by
  have hle : MvPolynomial.vanishingIdeal F V₂ ≤ MvPolynomial.vanishingIdeal F V₁ :=
    MvPolynomial.vanishingIdeal_anti_mono h
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)

/-- `ringKrullDim (R ⧸ I)` is antitone in the ideal `I`. -/
theorem ringKrullDim_quotient_anti {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

/-- Over a field `F`, `MvPolynomial (Fin n) F` has Krull dimension `n`. -/
theorem ringKrullDim_mvPolynomial_fin (F : Type*) [Field F] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) F) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Base change of `MvPolynomial (Fin n) F ⧸ I` along a field extension `F → K` preserves Krull
dimension. -/
theorem ringKrullDim_mvPolynomial_quotient_map {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (I : Ideal (MvPolynomial (Fin n) F)) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ I.map (MvPolynomial.map (algebraMap F K))) =
      ringKrullDim (MvPolynomial (Fin n) F ⧸ I) := by
  open TensorProduct in
  have h1 := TauCeti.ringKrullDim_tensorProduct_field_of_finiteType (k := F) K
    (MvPolynomial (Fin n) F ⧸ I)
  rw [← h1]
  let J : Ideal (MvPolynomial (Fin n) K) := I.map (MvPolynomial.map (algebraMap F K))
  -- Forward `F`-algebra hom `K ⊗[F] (F[x] ⧸ I) →ₐ[F] K[x] ⧸ J`.
  let fK : K →ₐ[F] (MvPolynomial (Fin n) K ⧸ J) :=
    (Ideal.Quotient.mkₐ F J).comp
      { toRingHom := C
        commutes' := fun r ↦ by simp }
  let fQ : (MvPolynomial (Fin n) F ⧸ I) →ₐ[F] (MvPolynomial (Fin n) K ⧸ J) :=
    Ideal.Quotient.liftₐ I
      ((Ideal.Quotient.mkₐ F J).comp (MvPolynomial.mapAlgHom (Algebra.ofId F K)))
      fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
  let fwd : K ⊗[F] (MvPolynomial (Fin n) F ⧸ I) →ₐ[F] (MvPolynomial (Fin n) K ⧸ J) :=
    Algebra.TensorProduct.lift fK fQ (fun _ _ ↦ Commute.all _ _)
  -- Backward ring hom `K[x] ⧸ J →+* K ⊗[F] (F[x] ⧸ I)`.
  let evalBwd : MvPolynomial (Fin n) K →+* K ⊗[F] (MvPolynomial (Fin n) F ⧸ I) :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := K)
        (B := MvPolynomial (Fin n) F ⧸ I)).toRingHom
      fun i ↦ (1 : K) ⊗ₜ[F] Ideal.Quotient.mk I (X i)
  have hevalBwd_map : ∀ p : MvPolynomial (Fin n) F,
      evalBwd (MvPolynomial.map (algebraMap F K) p) = (1 : K) ⊗ₜ[F] Ideal.Quotient.mk I p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [evalBwd, map_C, eval₂Hom_C]
      change (algebraMap F K a) ⊗ₜ[F] (1 : MvPolynomial (Fin n) F ⧸ I) =
        1 ⊗ₜ[F] Ideal.Quotient.mk I (C a)
      rw [Algebra.algebraMap_eq_smul_one (R := F) (A := K), TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n) F)]
      rfl
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, map_add, TensorProduct.tmul_add]
    | mul_X p₁ i ih =>
      rw [map_mul, map_X, map_mul, ih]
      simp [evalBwd, Algebra.TensorProduct.tmul_mul_tmul]
  have hker_bwd : ∀ p ∈ J, evalBwd p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ ⟨q, hq, rfl⟩
    rw [hevalBwd_map, Ideal.Quotient.eq_zero_iff_mem.mpr hq, TensorProduct.tmul_zero]
  let bwd : (MvPolynomial (Fin n) K ⧸ J) →+* K ⊗[F] (MvPolynomial (Fin n) F ⧸ I) :=
    Ideal.Quotient.lift J evalBwd hker_bwd
  have hleft : ∀ x : MvPolynomial (Fin n) K ⧸ J, fwd (bwd x) = x := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fwd (evalBwd p) = Ideal.Quotient.mk J p
    induction p using MvPolynomial.induction_on with
    | C k =>
      simp [evalBwd, fwd, fK, fQ]
      rfl
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, map_add]
    | mul_X p₁ i ih =>
      rw [map_mul, map_mul, ih]
      simp only [evalBwd, eval₂Hom_X', fwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul, fQ]
      change Ideal.Quotient.mk J p₁ *
          Ideal.Quotient.mk J (MvPolynomial.map (algebraMap F K) (X i)) = _
      rw [map_X, ← map_mul]
  have hright : ∀ y : K ⊗[F] (MvPolynomial (Fin n) F ⧸ I), bwd (fwd y) = y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul k q =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      change bwd (Ideal.Quotient.mk J (C k) *
          Ideal.Quotient.mk J (MvPolynomial.map (algebraMap F K) p)) =
        k ⊗ₜ[F] Ideal.Quotient.mk I p
      rw [map_mul]
      change evalBwd (C k) * evalBwd (MvPolynomial.map (algebraMap F K) p) = _
      rw [hevalBwd_map]
      simp [evalBwd, Algebra.TensorProduct.tmul_mul_tmul]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  let e : (MvPolynomial (Fin n) K ⧸ J) ≃+* K ⊗[F] (MvPolynomial (Fin n) F ⧸ I) :=
    { toFun := bwd
      invFun := fwd
      left_inv := hleft
      right_inv := hright
      map_mul' := bwd.map_mul
      map_add' := bwd.map_add }
  exact ringKrullDim_eq_of_ringEquiv e

/-- `orderTwoDim` is invariant under field extensions `F → K`. -/
theorem orderTwoDim_map_eq {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (f : MvPolynomial (Fin n) F) :
    orderTwoDim (MvPolynomial.map (algebraMap F K) f) = orderTwoDim f := by
  rw [orderTwoDim_eq_ringKrullDim_quotient, ← map_orderTwoIdeal,
    ringKrullDim_mvPolynomial_quotient_map, orderTwoDim_eq_ringKrullDim_quotient]

/-- Over any field `F`, `orderTwoDim f` equals the classical affine dimension of the order-2 zero
set of `f` over `AlgebraicClosure F`. -/
theorem orderTwoDim_eq_affineDim_algebraicClosure {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) :
    orderTwoDim f =
      affineDim (orderTwoZeroSet (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)) := by
  rw [affineDim_orderTwoZeroSet_eq_orderTwoDim, orderTwoDim_map_eq]

/-- For a finite family of subsets `V i ⊆ Fⁿ`, `affineDim (⋃ i, V i) ≤ ⨆ i, affineDim (V i)`. -/
theorem affineDim_iUnion_le {F ι : Type*} [Field F] [Finite ι] {n : ℕ}
    (V : ι → Set (Fin n → F)) :
    affineDim (⋃ i, V i) ≤ ⨆ i, affineDim (V i) := by
  classical
  have hvan : MvPolynomial.vanishingIdeal F (⋃ i, V i) =
      ⨅ i, MvPolynomial.vanishingIdeal F (V i) := by
    ext p
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_iUnion, aeval_eq_eval,
      forall_exists_index, Submodule.mem_iInf]
    exact ⟨fun h i a ha ↦ h a i ha, fun h a i ha ↦ h i a ha⟩
  rw [affineDim_eq_ringKrullDim_quotient, hvan, ← Ideal.topologicalKrullDim_zeroLocus]
  let Z : ι → Set (PrimeSpectrum (MvPolynomial (Fin n) F)) :=
    fun i ↦ PrimeSpectrum.zeroLocus (MvPolynomial.vanishingIdeal F (V i) : Set _)
  have hZ_closed : ∀ i, IsClosed (Z i) := fun i ↦ PrimeSpectrum.isClosed_zeroLocus _
  have hzl : PrimeSpectrum.zeroLocus
      ((⨅ i, MvPolynomial.vanishingIdeal F (V i) : Ideal _) : Set _) = ⋃ i, Z i := by
    ext x
    simp only [Z, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_iUnion]
    constructor
    · intro hx
      by_contra hno
      push Not at hno
      choose p hp hpx using fun i ↦ IsConcreteLE.not_le_iff_exists.mp (hno i)
      let F_fin : Fintype ι := Fintype.ofFinite ι
      have hprod_mem : (∏ i : ι, p i) ∈ ⨅ i, MvPolynomial.vanishingIdeal F (V i) := by
        rw [Ideal.mem_iInf]
        intro j
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        exact Ideal.mul_mem_right _ _ (hp j)
      have hprod_x : (∏ i : ι, p i) ∈ x.asIdeal := hx hprod_mem
      obtain ⟨j, -, hj⟩ := x.isPrime.prod_mem_iff.mp hprod_x
      exact hpx j hj
    · rintro ⟨i, hi⟩
      exact (iInf_le _ i).trans hi
  rw [hzl]
  let W : ι → Set ↥(⋃ i, Z i) := fun i ↦ ((↑) : ↥(⋃ i, Z i) → _) ⁻¹' (Z i)
  have hW_closed : ∀ i, IsClosed (W i) := fun i ↦ (hZ_closed i).preimage continuous_subtype_val
  have hW_cover : ∀ x : ↥(⋃ i, Z i), ∃ i, x ∈ W i := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed W hW_closed hW_cover]
  refine iSup_le fun i ↦ ?_
  have hW_eq : topologicalKrullDim (W i) = topologicalKrullDim (Z i) := by
    rw [Topology.IsEmbedding.subtypeVal.topologicalKrullDim_preimage (Z i)]
    have hinter : Z i ∩ Set.range ((↑) : ↥(⋃ j, Z j) → _) = Z i := by
      rw [Subtype.range_coe]
      exact Set.inter_eq_left.mpr (Set.subset_iUnion Z i)
    rw [hinter]
  rw [hW_eq, Ideal.topologicalKrullDim_zeroLocus]
  exact le_iSup (fun j ↦ affineDim (V j)) i

/-- Over an algebraically closed field, if `zeroLocus F I ⊆ V`, then
`ringKrullDim (F[x] ⧸ I) ≤ affineDim V`. -/
theorem ringKrullDim_quotient_le_affineDim_of_zeroLocus_subset {F : Type*} [Field F]
    [IsAlgClosed F] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) F)} {V : Set (Fin n → F)}
    (hsub : MvPolynomial.zeroLocus F I ⊆ V) :
    ringKrullDim (MvPolynomial (Fin n) F ⧸ I) ≤ affineDim V := by
  rw [← affineDim_zeroLocus_eq_ringKrullDim]
  exact affineDim_mono hsub

/-- If `φ : F[x₁,…,xₙ] →+* F[y₁,…,yₖ]` is surjective and vanishes on `I`, then
`k ≤ ringKrullDim (F[x₁,…,xₙ] ⧸ I)`. -/
theorem natCast_le_ringKrullDim_quotient_of_surjective {F : Type*} [Field F] {n k : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)} (φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin k) F)
    (hsurj : Function.Surjective φ) (hker : I ≤ RingHom.ker φ) :
    (k : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) F ⧸ I) := by
  rw [← ringKrullDim_mvPolynomial_fin F k]
  let ψ : MvPolynomial (Fin n) F ⧸ I →+* MvPolynomial (Fin k) F := Ideal.Quotient.lift I φ hker
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk I x, rfl⟩
  exact ringKrullDim_le_of_surjective ψ hψ

/-- Upper bound `affineDim (partitionSubspace π) ≤ k` for any partition `π` of `Fin n` into `k`
nonempty blocks. -/
theorem affineDim_partitionSubspace_le {F : Type*} [Field F] {n k : ℕ}
    {π : Finset (Finset (Fin n))} (hπ : IsPartitionOf k π) :
    affineDim (partitionSubspace (F := F) π) ≤ k := by
  classical
  obtain ⟨hcard, hne, hcover, hdisj⟩ := hπ
  -- Map `F[x₁,…,xₙ]` to `F[y_S | S ∈ π]` sending each `x_i` to `y_S` where `i ∈ S`.
  have hmem : ∀ i : Fin n, ∃ S ∈ π, i ∈ S := fun i ↦ by
    have hi : i ∈ π.biUnion id := by rw [hcover]; exact Finset.mem_univ i
    exact Finset.mem_biUnion.mp hi
  let blockOf : Fin n → {S : Finset (Fin n) // S ∈ π} :=
    fun i ↦ ⟨(hmem i).choose, (hmem i).choose_spec.1⟩
  have hmem_blockOf : ∀ i : Fin n, i ∈ (blockOf i).1 := fun i ↦ (hmem i).choose_spec.2
  have hblock_eq : ∀ i : Fin n, ∀ S ∈ π, i ∈ S → (blockOf i).1 = S := by
    intro i S hS hiS
    by_contra hneS
    exact Finset.disjoint_left.mp (hdisj (blockOf i).2 hS hneS) (hmem_blockOf i) hiS
  let φ : MvPolynomial (Fin n) F →+* MvPolynomial {S : Finset (Fin n) // S ∈ π} F :=
    (MvPolynomial.rename blockOf).toRingHom
  have hker_le : RingHom.ker φ ≤ MvPolynomial.vanishingIdeal F (partitionSubspace (F := F) π) := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    -- Choose a representative element in each nonempty block `S ∈ π`.
    have hnonempty : ∀ S : {S : Finset (Fin n) // S ∈ π}, S.1.Nonempty := fun S ↦
      Finset.nonempty_iff_ne_empty.mpr fun he ↦ hne (he ▸ S.2)
    let rep : {S : Finset (Fin n) // S ∈ π} → F := fun S ↦ a (hnonempty S).choose
    have ha_eq : a = rep ∘ blockOf := by
      funext i
      exact ha (blockOf i).1 (blockOf i).2 i (hmem_blockOf i)
        (hnonempty (blockOf i)).choose (hnonempty (blockOf i)).choose_spec
    rw [ha_eq]
    have hcomp : aeval (rep ∘ blockOf) p = aeval rep (MvPolynomial.rename blockOf p) := by
      rw [aeval_rename]
    rw [hcomp]
    change aeval rep (φ p) = 0
    rw [hp, map_zero]
  have hsurj : Function.Surjective φ := by
    have hblock_surj : Function.Surjective blockOf := by
      intro S
      have hneS : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ hne (he ▸ S.2)
      refine ⟨hneS.choose, Subtype.ext ?_⟩
      exact hblock_eq hneS.choose S.1 S.2 hneS.choose_spec
    exact MvPolynomial.rename_surjective blockOf hblock_surj
  calc affineDim (partitionSubspace (F := F) π)
      ≤ ringKrullDim (MvPolynomial (Fin n) F ⧸ RingHom.ker φ) := ringKrullDim_quotient_anti hker_le
    _ = ringKrullDim (MvPolynomial {S : Finset (Fin n) // S ∈ π} F) :=
        ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
    _ = k := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

/-- `affineDim (distinctCoordSet F n k) ≤ k`. -/
theorem affineDim_distinctCoordSet_le (F : Type*) [Field F] (n k : ℕ) :
    affineDim (distinctCoordSet F n k) ≤ k := by
  classical
  have hunion : distinctCoordSet F n k =
      ⋃ π : {π : Finset (Finset (Fin n)) // IsPartitionOf k π},
        partitionSubspace (F := F) π.1 := by
    ext a
    simp [mem_distinctCoordSet_iff]
  rw [hunion]
  refine (affineDim_iUnion_le _).trans (iSup_le fun π ↦ ?_)
  exact affineDim_partitionSubspace_le π.2

/-- Upper bound `affineDim {a | ∀ i ∈ I, a i = 0} ≤ n - I.card` for a coordinate subspace. -/
theorem affineDim_coordSubspace_le {F : Type*} [Field F] {n : ℕ} (I : Finset (Fin n)) :
    affineDim {a : Fin n → F | ∀ i ∈ I, a i = 0} ≤ (n - I.card : ℕ) := by
  classical
  let φ : MvPolynomial (Fin n) F →+* MvPolynomial {i : Fin n // i ∉ I} F :=
    (MvPolynomial.aeval fun i : Fin n ↦ if h : i ∉ I then X ⟨i, h⟩ else 0).toRingHom
  have hsurj : Function.Surjective φ := by
    intro q
    refine ⟨MvPolynomial.rename Subtype.val q, ?_⟩
    change aeval (fun i : Fin n ↦ if h : i ∉ I then X ⟨i, h⟩ else 0)
      (MvPolynomial.rename Subtype.val q) = q
    rw [aeval_rename]
    have hfun : ((fun i : Fin n ↦ if h : i ∉ I then (X ⟨i, h⟩ : MvPolynomial _ F) else 0) ∘
        Subtype.val) = X := by
      funext ⟨i, hi⟩
      simp [hi]
    rw [hfun, aeval_X_left]
    rfl
  have hker_le : RingHom.ker φ ≤
      MvPolynomial.vanishingIdeal F {a : Fin n → F | ∀ i ∈ I, a i = 0} := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    have hcomp : aeval a p = aeval (fun i : {i : Fin n // i ∉ I} ↦ a i.1) (φ p) := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p₁ i ih =>
        rw [map_mul, map_mul, map_mul, ih]
        congr 1
        by_cases hi : i ∉ I
        · simp [φ, hi]
        · push Not at hi
          simp [φ, hi, ha i hi]
    rw [hcomp, hp, map_zero]
  calc affineDim {a : Fin n → F | ∀ i ∈ I, a i = 0}
      ≤ ringKrullDim (MvPolynomial (Fin n) F ⧸ RingHom.ker φ) := ringKrullDim_quotient_anti hker_le
    _ = ringKrullDim (MvPolynomial {i : Fin n // i ∉ I} F) :=
        ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
    _ = (n - I.card : ℕ) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card]
        have hcard : Fintype.card {i : Fin n // i ∉ I} = n - I.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        rw [hcard]

/-- Coordinate subspace with coordinates in `I` zero and coordinates outside `I` constant on
blocks of a partition `π` of `Iᶜ` of size `k` has affine dimension at most `k`. -/
theorem affineDim_coordPartitionSubspace_le {F : Type*} [Field F] {n k : ℕ} (I : Finset (Fin n))
    (π : Finset (Finset (Fin n))) (hcard : π.card = k) (hne : ∅ ∉ π)
    (hcover : π.biUnion id = Iᶜ)
    (hdisj : (π : Set (Finset (Fin n))).PairwiseDisjoint id) :
    affineDim {a : Fin n → F | (∀ i ∈ I, a i = 0) ∧
        ∀ S ∈ π, ∀ i ∈ S, ∀ j ∈ S, a i = a j} ≤ k := by
  classical
  have hmem : ∀ i : Fin n, i ∉ I → ∃ S ∈ π, i ∈ S := fun i hi ↦ by
    have hi' : i ∈ π.biUnion id := by rw [hcover]; exact Finset.mem_compl.mpr hi
    exact Finset.mem_biUnion.mp hi'
  have hblock_eq : ∀ i : Fin n, ∀ S₁ ∈ π, ∀ S₂ ∈ π, i ∈ S₁ → i ∈ S₂ → S₁ = S₂ := by
    intro i S₁ hS₁ S₂ hS₂ hi₁ hi₂
    by_contra hneS
    exact Finset.disjoint_left.mp (hdisj hS₁ hS₂ hneS) hi₁ hi₂
  let φ : MvPolynomial (Fin n) F →+* MvPolynomial {S : Finset (Fin n) // S ∈ π} F :=
    (MvPolynomial.aeval fun i : Fin n ↦
      if hi : i ∉ I then X ⟨(hmem i hi).choose, (hmem i hi).choose_spec.1⟩ else 0).toRingHom
  have hsurj : Function.Surjective φ := by
    have hnonempty : ∀ S : {S : Finset (Fin n) // S ∈ π}, S.1.Nonempty := fun S ↦
      Finset.nonempty_iff_ne_empty.mpr fun he ↦ hne (he ▸ S.2)
    let pick : {S : Finset (Fin n) // S ∈ π} → Fin n := fun S ↦ (hnonempty S).choose
    have hpick_nmem : ∀ S : {S : Finset (Fin n) // S ∈ π}, pick S ∉ I := by
      intro S
      have h1 : pick S ∈ π.biUnion id :=
        Finset.mem_biUnion.mpr ⟨S.1, S.2, (hnonempty S).choose_spec⟩
      rw [hcover] at h1
      exact Finset.mem_compl.mp h1
    intro q
    refine ⟨MvPolynomial.rename pick q, ?_⟩
    change aeval _ (MvPolynomial.rename pick q) = q
    rw [aeval_rename]
    have hfun : ((fun i : Fin n ↦
        if hi : i ∉ I then (X ⟨(hmem i hi).choose, (hmem i hi).choose_spec.1⟩ :
          MvPolynomial _ F) else 0) ∘ pick) = X := by
      funext S
      simp only [Function.comp_apply, hpick_nmem S, not_false_eq_true, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      exact hblock_eq (pick S) _ (hmem (pick S) (hpick_nmem S)).choose_spec.1 S.1 S.2
        (hmem (pick S) (hpick_nmem S)).choose_spec.2 (hnonempty S).choose_spec
    rw [hfun, aeval_X_left]
    rfl
  have hker_le : RingHom.ker φ ≤ MvPolynomial.vanishingIdeal F
      {a : Fin n → F | (∀ i ∈ I, a i = 0) ∧ ∀ S ∈ π, ∀ i ∈ S, ∀ j ∈ S, a i = a j} := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ⟨ha0, hap⟩
    have hnonempty : ∀ S : {S : Finset (Fin n) // S ∈ π}, S.1.Nonempty := fun S ↦
      Finset.nonempty_iff_ne_empty.mpr fun he ↦ hne (he ▸ S.2)
    let rep : {S : Finset (Fin n) // S ∈ π} → F := fun S ↦ a (hnonempty S).choose
    have hcomp : aeval a p = aeval rep (φ p) := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p₁ i ih =>
        rw [map_mul, map_mul, map_mul, ih]
        congr 1
        by_cases hi : i ∉ I
        · simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, dite_eq_left hi, rep]
          exact hap _ (hmem i hi).choose_spec.1 i (hmem i hi).choose_spec.2 _
            (hnonempty ⟨(hmem i hi).choose, (hmem i hi).choose_spec.1⟩).choose_spec
        · push Not at hi
          simp [φ, hi, ha0 i hi]
    rw [hcomp, hp, map_zero]
  calc affineDim {a : Fin n → F | (∀ i ∈ I, a i = 0) ∧
          ∀ S ∈ π, ∀ i ∈ S, ∀ j ∈ S, a i = a j}
      ≤ ringKrullDim (MvPolynomial (Fin n) F ⧸ RingHom.ker φ) := ringKrullDim_quotient_anti hker_le
    _ = ringKrullDim (MvPolynomial {S : Finset (Fin n) // S ∈ π} F) :=
        ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
    _ = k := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

end BasicDim

/-! ### Homogeneous ideals and minimal primes -/

section HomogeneousMinimalPrimes

/-- If `P` is a prime ideal of `MvPolynomial σ R`, then the ideal of polynomials all of whose
homogeneous components lie in `P` is a homogeneous prime ideal contained in `P`. -/
private def homogeneousCore {σ R : Type*} [CommRing R] (P : Ideal (MvPolynomial σ R)) :
    Ideal (MvPolynomial σ R) where
  carrier := {p | ∀ d : ℕ, homogeneousComponent d p ∈ P}
  add_mem' ha hb d := by rw [map_add]; exact P.add_mem (ha d) (hb d)
  zero_mem' d := by simp
  smul_mem' c p hp d := by
    classical
    have hsum : c = ∑ i ∈ Finset.range (c.totalDegree + 1), homogeneousComponent i c :=
      (sum_homogeneousComponent c).symm
    have hsum_p : p = ∑ j ∈ Finset.range (p.totalDegree + 1), homogeneousComponent j p :=
      (sum_homogeneousComponent p).symm
    change homogeneousComponent d (c * p) ∈ P
    rw [hsum, hsum_p, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    refine P.sum_mem fun i _ ↦ P.sum_mem fun j _ ↦ ?_
    have hmul : (homogeneousComponent i c * homogeneousComponent j p).IsHomogeneous (i + j) :=
      (homogeneousComponent_isHomogeneous i c).mul (homogeneousComponent_isHomogeneous j p)
    rw [homogeneousComponent_of_mem hmul]
    split_ifs
    · exact P.mul_mem_left _ (hp j)
    · exact P.zero_mem

private theorem homogeneousCore_le {σ R : Type*} [CommRing R] (P : Ideal (MvPolynomial σ R)) :
    homogeneousCore P ≤ P := by
  intro p hp
  rw [← sum_homogeneousComponent p]
  exact P.sum_mem fun d _ ↦ hp d

private theorem homogeneousCore_isPrime {σ R : Type*} [CommRing R]
    (P : Ideal (MvPolynomial σ R)) [hP : P.IsPrime] : (homogeneousCore P).IsPrime := by
  classical
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ R) ∈ homogeneousCore P := htop ▸ Submodule.mem_top
    have h10 := h1 0
    rw [homogeneousComponent_zero] at h10
    simp only [AddMonoidAlgebra.coeff_one_zero, map_one] at h10
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h10 isUnit_one)
  · intro a b hab
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨ha, hb⟩ := hnot
    have hex_a : ∃ d, homogeneousComponent d a ∉ P := by
      by_contra h; push Not at h; exact ha h
    have hex_b : ∃ d, homogeneousComponent d b ∉ P := by
      by_contra h; push Not at h; exact hb h
    let r := Nat.find hex_a
    let s := Nat.find hex_b
    have hr : homogeneousComponent r a ∉ P := Nat.find_spec hex_a
    have hs : homogeneousComponent s b ∉ P := Nat.find_spec hex_b
    have hr_lt : ∀ i < r, homogeneousComponent i a ∈ P := fun i hi ↦
      by_contra fun h ↦ Nat.find_min hex_a hi h
    have hs_lt : ∀ j < s, homogeneousComponent j b ∈ P := fun j hj ↦
      by_contra fun h ↦ Nat.find_min hex_b hj h
    have hab_rs : homogeneousComponent (r + s) (a * b) ∈ P := hab (r + s)
    -- Expand `homogeneousComponent (r + s) (a * b)` into `(a_r * b_s)` plus terms in `P`.
    have hexp : homogeneousComponent (r + s) (a * b) =
        ∑ i ∈ Finset.range (a.totalDegree + 1),
          ∑ j ∈ Finset.range (b.totalDegree + 1),
            if r + s = i + j then homogeneousComponent i a * homogeneousComponent j b else 0 := by
      nth_rw 1 [← sum_homogeneousComponent a, ← sum_homogeneousComponent b, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b))
    have hr_le : r ≤ a.totalDegree := by
      by_contra hgt
      push Not at hgt
      exact hr (by rw [homogeneousComponent_eq_zero r a hgt]; exact P.zero_mem)
    have hs_le : s ≤ b.totalDegree := by
      by_contra hgt
      push Not at hgt
      exact hs (by rw [homogeneousComponent_eq_zero s b hgt]; exact P.zero_mem)
    have hdiff : homogeneousComponent (r + s) (a * b) -
        homogeneousComponent r a * homogeneousComponent s b ∈ P := by
      rw [hexp]
      have hterm : ∑ i ∈ Finset.range (a.totalDegree + 1),
          ∑ j ∈ Finset.range (b.totalDegree + 1),
            (if r + s = i + j then homogeneousComponent i a * homogeneousComponent j b else 0) =
          homogeneousComponent r a * homogeneousComponent s b +
          ∑ ij ∈ (Finset.range (a.totalDegree + 1) ×ˢ Finset.range (b.totalDegree + 1)).erase
            (r, s),
            (if r + s = ij.1 + ij.2 then
              homogeneousComponent ij.1 a * homogeneousComponent ij.2 b else 0) := by
        rw [← Finset.sum_product']
        have hmem_rs : (r, s) ∈ Finset.range (a.totalDegree + 1) ×ˢ
            Finset.range (b.totalDegree + 1) :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le),
            Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le)⟩
        rw [← Finset.add_sum_erase _ _ hmem_rs]
        simp
      rw [hterm, add_sub_cancel_left]
      refine P.sum_mem fun ij hij ↦ ?_
      split_ifs with heq
      · have hne : ij ≠ (r, s) := Finset.ne_of_mem_erase hij
        by_cases hi : ij.1 < r
        · exact P.mul_mem_right _ (hr_lt ij.1 hi)
        · have hj : ij.2 < s := by
            rcases eq_or_lt_of_le (not_lt.mp hi) with h1 | h1
            · have h2 : ij.2 ≠ s := fun h2 ↦ hne (Prod.ext h1.symm h2)
              omega
            · omega
          exact P.mul_mem_left _ (hs_lt ij.2 hj)
      · exact P.zero_mem
    have hmul_mem : homogeneousComponent r a * homogeneousComponent s b ∈ P := by
      have := P.sub_mem hab_rs hdiff
      simpa using this
    rcases hP.mem_or_mem hmul_mem with h1 | h2
    · exact hr h1
    · exact hs h2

/-- Every minimal prime of an ideal generated by homogeneous elements of positive degree is
contained in the irrelevant maximal ideal `ker (MvPolynomial.eval 0)`. -/
theorem mem_minimalPrimes_le_ker_eval_zero {σ F : Type*} [Field F]
    {S : Set (MvPolynomial σ F)} (hS : ∀ p ∈ S, ∃ d : ℕ, 1 ≤ d ∧ p.IsHomogeneous d)
    {P : Ideal (MvPolynomial σ F)} (hP : P ∈ (Ideal.span S).minimalPrimes) :
    P ≤ RingHom.ker (MvPolynomial.eval (0 : σ → F)) := by
  have : P.IsPrime := hP.1.1
  have hle_core : Ideal.span S ≤ homogeneousCore P := by
    rw [Ideal.span_le]
    intro p hpS d
    obtain ⟨e, _, he⟩ := hS p hpS
    rw [homogeneousComponent_of_mem he]
    split_ifs
    · exact hP.1.2 (Ideal.subset_span hpS)
    · exact P.zero_mem
  have hcore_eq : homogeneousCore P = P :=
    le_antisymm (homogeneousCore_le P) (hP.2 ⟨homogeneousCore_isPrime P, hle_core⟩
      (homogeneousCore_le P))
  intro p hp
  rw [RingHom.mem_ker]
  have h0 : homogeneousComponent 0 p ∈ P := (hcore_eq ▸ hp) 0
  rw [homogeneousComponent_zero] at h0
  have heval0 : eval (0 : σ → F) p = p.coeff 0 := by
    rw [eval_zero, constantCoeff_eq]
  rw [heval0]
  by_contra hne
  have hu : IsUnit (C (p.coeff 0) : MvPolynomial σ F) := (Ne.isUnit hne).map C
  exact ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P h0 hu)

end HomogeneousMinimalPrimes

/-! ### Unified `RatFunc F` specialization theorem and CKSV22 Lemma 5.8 -/

section Specialization

/-- The ring homomorphism `ψ_w : F[x₁,…,xₙ, t] →+* F(ε)[x₁,…,xₙ]` sending `t ↦ ε` and
`xᵢ ↦ ε^w · xᵢ` (`w = 0` for border specialization, `w = 1` for projective homogenization). -/
noncomputable def specMap (F : Type*) [Field F] (n w : ℕ) :
    MvPolynomial (Option (Fin n)) F →+* MvPolynomial (Fin n) (RatFunc F) :=
  (MvPolynomial.eval₂Hom (C.comp (algebraMap F (RatFunc F)))
    (Option.elim' (C RatFunc.X) fun i ↦ C (RatFunc.X ^ w) * X i))

/-- Evaluation at `t = 0`: `F[x₁,…,xₙ, t] →+* F[x₁,…,xₙ]` sending `t ↦ 0` and `xᵢ ↦ xᵢ`. -/
noncomputable def evalZeroVar (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Option (Fin n)) F →+* MvPolynomial (Fin n) F :=
  MvPolynomial.eval₂Hom C (Option.elim' 0 X)

@[simp] theorem specMap_X_none (F : Type*) [Field F] (n w : ℕ) :
    specMap F n w (X none) = C RatFunc.X := by
  simp [specMap]

@[simp] theorem specMap_X_some (F : Type*) [Field F] (n w : ℕ) (i : Fin n) :
    specMap F n w (X (some i)) = C (RatFunc.X ^ w) * X i := by
  simp [specMap]

@[simp] theorem specMap_C (F : Type*) [Field F] (n w : ℕ) (a : F) :
    specMap F n w (C a) = C (algebraMap F (RatFunc F) a) := by
  simp [specMap]

@[simp] theorem evalZeroVar_X_none (F : Type*) [CommSemiring F] (n : ℕ) :
    evalZeroVar F n (X none) = 0 := by
  simp [evalZeroVar]

@[simp] theorem evalZeroVar_X_some (F : Type*) [CommSemiring F] (n : ℕ) (i : Fin n) :
    evalZeroVar F n (X (some i)) = X i := by
  simp [evalZeroVar]

@[simp] theorem evalZeroVar_C (F : Type*) [CommSemiring F] (n : ℕ) (a : F) :
    evalZeroVar F n (C a) = C a := by
  simp [evalZeroVar]

/-- Every element `p ∈ F(ε)[x]` can be scaled by a nonzero `u ∈ F[ε]` into the image of
`specMap F n w`. -/
private theorem exists_mul_mem_range_specMap {F : Type*} [Field F] {n w : ℕ}
    (p : MvPolynomial (Fin n) (RatFunc F)) :
    ∃ (u : Polynomial F) (_ : u ≠ 0) (r : MvPolynomial (Option (Fin n)) F),
      specMap F n w r = C (algebraMap (Polynomial F) (RatFunc F) u) * p := by
  classical
  -- First clear denominators of all coefficients of `p`.
  have hden : ∀ m ∈ p.support,
      ∃ (num den : Polynomial F), den ≠ 0 ∧
        p.coeff m = algebraMap (Polynomial F) (RatFunc F) num /
          algebraMap (Polynomial F) (RatFunc F) den := fun m _ ↦
    RatFunc.induction_on
      (P := fun x ↦ ∃ num den : Polynomial F, den ≠ 0 ∧
        x = algebraMap (Polynomial F) (RatFunc F) num /
          algebraMap (Polynomial F) (RatFunc F) den)
      (p.coeff m) fun a b hb ↦ ⟨a, b, hb, rfl⟩
  choose num den hden_ne hcoeff using hden
  let D : Polynomial F := ∏ m ∈ p.support.attach, den m.1 m.2
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m.1 m.2
  -- Build the polynomial `q ∈ F[ε][x]` with `map (algebraMap F[ε] F(ε)) q = C(D) * p`.
  let q_coeff : (Fin n →₀ ℕ) → Polynomial F := fun m ↦
    if hm : m ∈ p.support then
      num m hm * ∏ m' ∈ p.support.attach.erase ⟨m, hm⟩, den m'.1 m'.2
    else 0
  have hDq : ∀ m : Fin n →₀ ℕ,
      algebraMap (Polynomial F) (RatFunc F) (q_coeff m) =
        algebraMap (Polynomial F) (RatFunc F) D * p.coeff m := by
    intro m
    by_cases hm : m ∈ p.support
    · simp only [q_coeff, hm, ↓reduceDIte, map_mul]
      rw [hcoeff m hm]
      have hD_split : D = den m hm * ∏ m' ∈ p.support.attach.erase ⟨m, hm⟩, den m'.1 m'.2 := by
        dsimp [D]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨m, hm⟩)]
      rw [hD_split, map_mul]
      have hden0 : algebraMap (Polynomial F) (RatFunc F) (den m hm) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (hden_ne m hm)
      field_simp [hden0]
    · simp only [q_coeff, hm, ↓reduceDIte, map_zero,
        MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  -- Now multiply by `ε^(w * p.totalDegree)` to absorb `X (some i) ↦ ε^w * X i`.
  let d := p.totalDegree
  let u : Polynomial F := Polynomial.X ^ (w * d) * D
  have hu_ne : u ≠ 0 := mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hD_ne
  -- Lift each univariate polynomial `g ∈ F[ε]` into `F[x, t]` via `ε ↦ X none`.
  let liftPoly : Polynomial F →+* MvPolynomial (Option (Fin n)) F :=
    Polynomial.eval₂RingHom C (X none)
  have hspec_lift : ∀ g : Polynomial F,
      specMap F n w (liftPoly g) = C (algebraMap (Polynomial F) (RatFunc F) g) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, map_mul, map_pow]
      simp [liftPoly, RatFunc.algebraMap_X]
  let r : MvPolynomial (Option (Fin n)) F :=
    ∑ m ∈ p.support, liftPoly (q_coeff m) *
      X none ^ (w * (d - m.degree)) *
      ∏ i ∈ m.support, X (some i) ^ (m i)
  refine ⟨u, hu_ne, r, ?_⟩
  rw [map_sum]
  have hp_sum : p = ∑ m ∈ p.support, C (p.coeff m) * ∏ i ∈ m.support, X i ^ (m i) := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [monomial_eq, Finsupp.prod]
  conv_rhs => rw [hp_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, map_mul, map_pow, map_prod, hspec_lift, specMap_X_none, ← map_pow]
  simp_rw [map_pow, specMap_X_some, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← pow_mul]
  have hprod_pow : ∏ i ∈ m.support,
        (C (RatFunc.X ^ (w * m i)) : MvPolynomial (Fin n) (RatFunc F)) =
      C (RatFunc.X ^ (w * m.degree)) := by
    rw [← map_prod, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    rfl
  rw [hprod_pow]
  have hdeg_le : m.degree ≤ d := le_totalDegree hm
  have hadd : w * (d - m.degree) + w * m.degree = w * d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hdeg_le]
  have hC_eq : (C (algebraMap (Polynomial F) (RatFunc F) (q_coeff m)) :
        MvPolynomial (Fin n) (RatFunc F)) *
      C (RatFunc.X ^ (w * (d - m.degree))) * C (RatFunc.X ^ (w * m.degree)) =
      C (algebraMap (Polynomial F) (RatFunc F) u) * C (p.coeff m) := by
    rw [← map_mul, ← map_mul, ← map_mul, hDq m, mul_assoc, ← pow_add, hadd]
    congr 1
    simp only [u, map_mul, map_pow, RatFunc.algebraMap_X]
    ring
  calc C (algebraMap (Polynomial F) (RatFunc F) (q_coeff m)) *
        C (RatFunc.X ^ (w * (d - m.degree))) *
        (C (RatFunc.X ^ (w * m.degree)) * ∏ i ∈ m.support, X i ^ m i)
      = (C (algebraMap (Polynomial F) (RatFunc F) (q_coeff m)) *
        C (RatFunc.X ^ (w * (d - m.degree))) * C (RatFunc.X ^ (w * m.degree))) *
        ∏ i ∈ m.support, X i ^ m i := by ring
    _ = C (algebraMap (Polynomial F) (RatFunc F) u) * (C (p.coeff m) *
        ∏ i ∈ m.support, X i ^ m i) := by rw [hC_eq, mul_assoc]

/-- Pulling back a prime ideal `P₀` of `F(ε)[x]` along `specMap F n w` increases Krull dimension
by at least `1`. -/
private theorem ringKrullDim_quotient_comap_specMap_ge {F : Type*} [Field F] {n w : ℕ}
    (P₀ : Ideal (MvPolynomial (Fin n) (RatFunc F))) [hP₀ : P₀.IsPrime] :
    ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) + 1 ≤
      ringKrullDim (MvPolynomial (Option (Fin n)) F ⧸ P₀.comap (specMap F n w)) := by
  classical
  -- Use `Order.krullDim` directly via chains of primes in `PrimeSpectrum`.
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  -- Every strict chain `Q₀ < Q₁ < … < Qᵣ` above `P₀` in `F(ε)[x]` pulls back to a strict chain
  -- above `P₀.comap (specMap F n w)` whose top prime is non-maximal by Zariski's lemma.
  have hstrict : ∀ {Q₁ Q₂ : Ideal (MvPolynomial (Fin n) (RatFunc F))},
      Q₁ < Q₂ → Q₁.comap (specMap F n w) < Q₂.comap (specMap F n w) := by
    intro Q₁ Q₂ hlt
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ ?_
    obtain ⟨p, hp₂, hp₁⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨u, hu, r, hr⟩ := exists_mul_mem_range_specMap (w := w) p
    have hr₂ : r ∈ Q₂.comap (specMap F n w) := by
      rw [Ideal.mem_comap, hr]
      exact Q₂.mul_mem_left _ hp₂
    have hr₁ : r ∈ Q₁.comap (specMap F n w) := heq ▸ hr₂
    rw [Ideal.mem_comap, hr] at hr₁
    have hu_unit : IsUnit (C (algebraMap (Polynomial F) (RatFunc F) u) :
        MvPolynomial (Fin n) (RatFunc F)) :=
      (Ne.isUnit (RatFunc.algebraMap_ne_zero hu)).map C
    obtain ⟨v, hv⟩ := hu_unit
    have hp₁' : p ∈ Q₁ := by
      have := Q₁.mul_mem_left (v⁻¹ : (MvPolynomial (Fin n) (RatFunc F))ˣ) hr₁
      simpa [← mul_assoc, ← hv] using this
    exact hp₁ hp₁'
  have hnot_max : ∀ Q : Ideal (MvPolynomial (Fin n) (RatFunc F)), Q.IsPrime →
      ¬ (Q.comap (specMap F n w)).IsMaximal := by
    intro Q hQ hmax
    have : (Q.comap (specMap F n w)).IsMaximal := hmax
    let _ : Field (MvPolynomial (Option (Fin n)) F ⧸ Q.comap (specMap F n w)) :=
      Ideal.Quotient.field (Q.comap (specMap F n w))
    have hfin : Module.Finite F (MvPolynomial (Option (Fin n)) F ⧸ Q.comap (specMap F n w)) :=
      finite_of_finite_type_of_isJacobsonRing F _
    have hint : IsIntegral F (Ideal.Quotient.mk (Q.comap (specMap F n w)) (X none)) :=
      IsIntegral.of_finite F _
    obtain ⟨g, hg_monic, hg_eval⟩ := hint
    have hg_ne : g ≠ 0 := hg_monic.ne_zero
    let liftPoly : Polynomial F →+* MvPolynomial (Option (Fin n)) F :=
      Polynomial.eval₂RingHom C (X none)
    have hmem : liftPoly g ∈ Q.comap (specMap F n w) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hcomm : (Ideal.Quotient.mk (Q.comap (specMap F n w))).comp liftPoly =
          Polynomial.eval₂RingHom (algebraMap F _)
            (Ideal.Quotient.mk (Q.comap (specMap F n w)) (X none)) := by
        ext a
        · change Ideal.Quotient.mk (Q.comap (specMap F n w))
              (Polynomial.eval₂ C (X none) (Polynomial.C a)) =
            Polynomial.eval₂ (algebraMap F _)
              (Ideal.Quotient.mk (Q.comap (specMap F n w)) (X none)) (Polynomial.C a)
          rw [Polynomial.eval₂_C, Polynomial.eval₂_C,
            IsScalarTower.algebraMap_apply F (MvPolynomial (Option (Fin n)) F)]
          rfl
        · simp [liftPoly]
      have := RingHom.congr_fun hcomm g
      simpa [Polynomial.aeval_def] using this.trans hg_eval
    rw [Ideal.mem_comap] at hmem
    have hspec_lift : ∀ r : Polynomial F,
        specMap F n w (liftPoly r) = C (algebraMap (Polynomial F) (RatFunc F) r) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow, map_mul, map_pow]
        simp [liftPoly, RatFunc.algebraMap_X]
    rw [hspec_lift g] at hmem
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem
      ((Ne.isUnit (RatFunc.algebraMap_ne_zero hg_ne)).map C))
  -- Lift every strict series of length `r` in `zeroLocus P₀` to length `r + 1` in
  -- `zeroLocus (P₀.comap (specMap F n w))`.
  let Z₀ : Set (PrimeSpectrum (MvPolynomial (Fin n) (RatFunc F))) :=
    PrimeSpectrum.zeroLocus (P₀ : Set (MvPolynomial (Fin n) (RatFunc F)))
  let P₁ : Ideal (MvPolynomial (Option (Fin n)) F) := P₀.comap (specMap F n w)
  let Z₁ : Set (PrimeSpectrum (MvPolynomial (Option (Fin n)) F)) :=
    PrimeSpectrum.zeroLocus (P₁ : Set (MvPolynomial (Option (Fin n)) F))
  have hne1 : Nonempty Z₀ := ⟨⟨⟨P₀, hP₀⟩, by simp [Z₀, PrimeSpectrum.mem_zeroLocus]⟩⟩
  have hne2 : Nonempty Z₁ := ⟨⟨⟨P₁, hP₀.comap _⟩, by simp [Z₁, PrimeSpectrum.mem_zeroLocus]⟩⟩
  change Order.krullDim Z₀ + 1 ≤ Order.krullDim Z₁
  rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
  have hstep : ∀ l : LTSeries Z₀,
      (l.length : ℕ∞) + 1 ≤ ⨆ s : LTSeries Z₁, (s.length : ℕ∞) := by
    intro l
    let topQ : Ideal (MvPolynomial (Fin n) (RatFunc F)) := l.last.1.asIdeal
    have htop_prime : topQ.IsPrime := l.last.1.isPrime
    have htop_not_max : ¬ (topQ.comap (specMap F n w)).IsMaximal := hnot_max topQ htop_prime
    have htop_ne : topQ.comap (specMap F n w) ≠ ⊤ :=
      (Ideal.IsPrime.comap (specMap F n w)).ne_top
    obtain ⟨M, hM_max, hle_M⟩ := Ideal.exists_le_maximal _ htop_ne
    have hlt_M : topQ.comap (specMap F n w) < M := lt_of_le_of_ne hle_M fun heq ↦
      htop_not_max (heq ▸ hM_max)
    let f : Z₀ → Z₁ := fun q ↦
      ⟨⟨q.1.asIdeal.comap (specMap F n w), q.1.isPrime.comap _⟩, by
        have hq : P₀ ≤ q.1.asIdeal := by
          have h := q.2
          simp only [Z₀, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at h
          exact h
        simp only [Z₁, P₁, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
        exact Ideal.comap_mono hq⟩
    have hf_strict : StrictMono f := fun q₁ q₂ hlt ↦ hstrict hlt
    let l' : LTSeries Z₁ :=
      (l.map f hf_strict).snoc ⟨⟨M, hM_max.isPrime⟩, by
        have hfl : P₁ ≤ (f l.last).1.asIdeal := by
          have h := (f l.last).2
          simp only [Z₁, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at h
          exact h
        simp only [Z₁, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
        exact hfl.trans hle_M⟩ hlt_M
    have hlen : (l.length : ℕ∞) + 1 = (l'.length : ℕ∞) := by
      have hnat : l'.length = l.length + 1 := rfl
      rw [hnat, Nat.cast_add, Nat.cast_one]
    rw [hlen]
    exact le_iSup (fun s : LTSeries Z₁ ↦ (s.length : ℕ∞)) l'
  by_cases hR : (⨆ s : LTSeries Z₁, (s.length : ℕ∞)) = ⊤
  · rw [hR]; exact le_top
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hR
    rw [← hr] at hstep ⊢
    have hpos : 1 ≤ r := by
      have := hstep (RelSeries.singleton _ (Classical.arbitrary Z₀))
      have hnat : 0 + 1 ≤ r := by exact_mod_cast this
      omega
    have hle_sub : (⨆ l : LTSeries Z₀, (l.length : ℕ∞)) ≤ ((r - 1 : ℕ) : ℕ∞) := by
      refine iSup_le fun l ↦ ?_
      have hnat : l.length + 1 ≤ r := by exact_mod_cast hstep l
      exact_mod_cast (by omega : l.length ≤ r - 1)
    calc (⨆ l : LTSeries Z₀, (l.length : ℕ∞)) + 1
        ≤ ((r - 1 : ℕ) : ℕ∞) + 1 := add_le_add hle_sub le_rfl
      _ = (r : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hpos

/-- **Unified `RatFunc F` Specialization Theorem**:
Let `J ⊆ F[x₁,…,xₙ, t]` be an ideal and `P₁ ∈ Spec F[x₁,…,xₙ, t]` a prime ideal with
`J ≤ P₁ ≤ ker (eval 0)` and `X none ∉ P₁`, such that `P₁ ≤ P₀.comap (specMap F n w)` for a prime
`P₀ ∈ Spec F(ε)[x]`. Then
`ringKrullDim (F(ε)[x] ⧸ P₀) ≤ ringKrullDim (F[x] ⧸ J.map (evalZeroVar F n))`. -/
theorem ringKrullDim_spec_zero_ge {F : Type*} [Field F] {n w : ℕ}
    {J P₁ : Ideal (MvPolynomial (Option (Fin n)) F)} [hP₁ : P₁.IsPrime]
    (hJP₁ : J ≤ P₁)
    (hP₁_zero : P₁ ≤ RingHom.ker (MvPolynomial.eval (0 : Option (Fin n) → F)))
    (ht_nmem : (X none : MvPolynomial (Option (Fin n)) F) ∉ P₁)
    {P₀ : Ideal (MvPolynomial (Fin n) (RatFunc F))} [hP₀ : P₀.IsPrime]
    (hP₁_le : P₁ ≤ P₀.comap (specMap F n w)) :
    ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) ≤
      ringKrullDim (MvPolynomial (Fin n) F ⧸ J.map (evalZeroVar F n)) := by
  -- Work inside the finitely generated `F`-domain `A = F[x, t] ⧸ P₁`.
  let A := MvPolynomial (Option (Fin n)) F ⧸ P₁
  have : IsDomain A := Ideal.Quotient.isDomain P₁
  let tbar : A := Ideal.Quotient.mk P₁ (X none)
  have htbar_ne : tbar ≠ 0 := fun h ↦ ht_nmem (Ideal.Quotient.eq_zero_iff_mem.mp h)
  -- The image of `ker (eval 0)` in `A` is a proper prime ideal containing `tbar`.
  let m₀ : Ideal (MvPolynomial (Option (Fin n)) F) :=
    RingHom.ker (MvPolynomial.eval (0 : Option (Fin n) → F))
  have hm₀_surj : Function.Surjective (MvPolynomial.eval (0 : Option (Fin n) → F)) :=
    fun a ↦ ⟨C a, eval_C a⟩
  have hm₀_max : m₀.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hm₀_surj
  have : m₀.IsPrime := hm₀_max.isPrime
  let mA : Ideal A := m₀.map (Ideal.Quotient.mk P₁)
  have : mA.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hP₁_zero
  have htbar_mem : tbar ∈ mA := Ideal.mem_map_of_mem _ (by simp [m₀])
  have hspan_le : Ideal.span {tbar} ≤ mA := (Ideal.span_singleton_le_iff_mem mA).mpr htbar_mem
  obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le hspan_le
  have : Q.IsPrime := hQ_min.1.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  have hQ_ht : Q.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {tbar}) Q hQ_min
  -- Dimension formula in the finitely generated domain `A`: `ht Q + dim (A ⧸ Q) = dim A`.
  have hdim_eq : (Q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) = ringKrullDim A :=
    Ideal.height_add_ringKrullDim_quotient_of_finiteType F Q
  have hdim_A_ge : ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) + 1 ≤
      ringKrullDim A :=
    (ringKrullDim_quotient_comap_specMap_ge P₀).trans (ringKrullDim_quotient_anti hP₁_le)
  have hdim_AQ : ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) ≤
      ringKrullDim (A ⧸ Q) := by
    have h1 : ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) + 1 ≤
        ringKrullDim (A ⧸ Q) + 1 := by
      calc ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) + 1
          ≤ ringKrullDim A := hdim_A_ge
        _ = (Q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) := hdim_eq.symm
        _ ≤ (1 : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) := by
            gcongr
            exact_mod_cast hQ_ht
        _ = ringKrullDim (A ⧸ Q) + 1 := add_comm _ _
    have hfin : ringKrullDim (A ⧸ Q) ≠ ⊤ :=
      (TauCeti.ringKrullDim_lt_top_of_finiteType (k := F) (A ⧸ Q)).ne
    have hfin0 : ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) ≠ ⊤ :=
      (TauCeti.ringKrullDim_lt_top_of_finiteType (k := RatFunc F) _).ne
    cases hA : ringKrullDim (A ⧸ Q) with
    | bot =>
      exfalso
      exact (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ Q)).not_gt
        (by rw [hA]; exact WithBot.bot_lt_coe 0)
    | coe a =>
      rw [hA] at h1 hfin
      cases hB : ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀) with
      | bot => exact bot_le
      | coe b =>
        rw [hB] at h1 hfin0
        have ha : a ≠ ⊤ := fun h ↦ hfin (by simp [h])
        have hb : b ≠ ⊤ := fun h ↦ hfin0 (by simp [h])
        lift a to ℕ using ha
        lift b to ℕ using hb
        have hnat : b + 1 ≤ a + 1 := by exact_mod_cast h1
        exact_mod_cast Nat.le_of_add_le_add_right hnat
  -- Finally, `F[x] ⧸ J.map evalZeroVar ≃+* F[x, t] ⧸ (J ⊔ span {X none}) →+* A ⧸ Q`.
  let Qtilde : Ideal (MvPolynomial (Option (Fin n)) F) := Q.comap (Ideal.Quotient.mk P₁)
  have hP₁_le_Qt : P₁ ≤ Qtilde := fun x hx ↦ by
    change Ideal.Quotient.mk P₁ x ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q.zero_mem
  have hXnone_Qt : (X none : MvPolynomial (Option (Fin n)) F) ∈ Qtilde :=
    hQ_min.1.2 (Ideal.subset_span (Set.mem_singleton tbar))
  have hsup_le : J ⊔ Ideal.span {X none} ≤ Qtilde :=
    sup_le (hJP₁.trans hP₁_le_Qt) ((Ideal.span_singleton_le_iff_mem Qtilde).mpr hXnone_Qt)
  have hQ_eq : Q = Qtilde.map (Ideal.Quotient.mk P₁) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q).symm
  have hAQ_eq : ringKrullDim (A ⧸ Q) =
      ringKrullDim (MvPolynomial (Option (Fin n)) F ⧸ Qtilde) := by
    rw [hQ_eq]
    exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hP₁_le_Qt)
  -- Show `ker (evalZeroVar F n) = Ideal.span {X none}`.
  have hker_ez : RingHom.ker (evalZeroVar F n) = Ideal.span {X none} := by
    refine le_antisymm ?_
      ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [RingHom.mem_ker]))
    intro p hp
    rw [RingHom.mem_ker] at hp
    have hsplit : ∀ r : MvPolynomial (Option (Fin n)) F,
        r - MvPolynomial.rename some (evalZeroVar F n r) ∈ Ideal.span {X none} := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        have heq : (p₁ + p₂) - (rename some (evalZeroVar F n p₁) +
            rename some (evalZeroVar F n p₂)) =
            (p₁ - rename some (evalZeroVar F n p₁)) +
            (p₂ - rename some (evalZeroVar F n p₂)) := by ring
        rw [heq]
        exact Ideal.add_mem _ ih₁ ih₂
      | mul_X p₁ j ih =>
        cases j with
        | none =>
          simp only [map_mul, evalZeroVar_X_none, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
        | some i =>
          simp only [map_mul, evalZeroVar_X_some, rename_X]
          have heq : p₁ * X (some i) - rename some (evalZeroVar F n p₁) * X (some i) =
              (p₁ - rename some (evalZeroVar F n p₁)) * X (some i) := by ring
          rw [heq]
          exact Ideal.mul_mem_right _ _ ih
    have hp_sp := hsplit p
    rw [hp, map_zero, sub_zero] at hp_sp
    exact hp_sp
  have hez_surj : Function.Surjective (evalZeroVar F n) := fun q ↦ by
    refine ⟨MvPolynomial.rename some q, ?_⟩
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul_X p₁ i ih => rw [map_mul, rename_X, map_mul, evalZeroVar_X_some, ih]
  -- Induced isomorphism `F[x, t] ⧸ (J ⊔ span {X none}) ≃+* F[x] ⧸ J.map (evalZeroVar F n)`.
  let compHom : MvPolynomial (Option (Fin n)) F →+*
      MvPolynomial (Fin n) F ⧸ J.map (evalZeroVar F n) :=
    (Ideal.Quotient.mk (J.map (evalZeroVar F n))).comp (evalZeroVar F n)
  have hcomp_surj : Function.Surjective compHom :=
    Ideal.Quotient.mk_surjective.comp hez_surj
  have hcomp_ker : RingHom.ker compHom = J ⊔ Ideal.span {X none} := by
    refine le_antisymm ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hp
      have hmem : p ∈ (J.map (evalZeroVar F n)).comap (evalZeroVar F n) := hp
      rw [Ideal.comap_map_of_surjective (evalZeroVar F n) hez_surj] at hmem
      change p ∈ J ⊔ RingHom.ker (evalZeroVar F n) at hmem
      rwa [hker_ez] at hmem
    · refine sup_le ?_ ?_
      · intro p hp
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hp
      · rw [← hker_ez]
        intro p hp
        rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  have hdim_iso : ringKrullDim (MvPolynomial (Option (Fin n)) F ⧸ (J ⊔ Ideal.span {X none})) =
      ringKrullDim (MvPolynomial (Fin n) F ⧸ J.map (evalZeroVar F n)) := by
    rw [← hcomp_ker]
    exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hcomp_surj)
  calc ringKrullDim (MvPolynomial (Fin n) (RatFunc F) ⧸ P₀)
      ≤ ringKrullDim (A ⧸ Q) := hdim_AQ
    _ = ringKrullDim (MvPolynomial (Option (Fin n)) F ⧸ Qtilde) := hAQ_eq
    _ ≤ ringKrullDim (MvPolynomial (Option (Fin n)) F ⧸ (J ⊔ Ideal.span {X none})) :=
        ringKrullDim_quotient_anti hsup_le
    _ = ringKrullDim (MvPolynomial (Fin n) F ⧸ J.map (evalZeroVar F n)) := hdim_iso

/-- Homogenization of a polynomial `p : MvPolynomial (Fin n) F` of total degree `≤ d` into
degree `d` in `MvPolynomial (Option (Fin n)) F` (with `none` as the homogenizing variable). -/
noncomputable def homogenize {F : Type*} [CommSemiring F] {n : ℕ} (d : ℕ)
    (p : MvPolynomial (Fin n) F) : MvPolynomial (Option (Fin n)) F :=
  ∑ m ∈ p.support,
    monomial (Finsupp.single none (d - m.degree) + m.mapDomain some) (p.coeff m)

private theorem isHomogeneous_homogenize {F : Type*} [CommSemiring F] {n : ℕ} {d : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ d) :
    (homogenize d p).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hmap_deg : ∀ m : Fin n →₀ ℕ, (m.mapDomain some).degree = m.degree := by
    intro m
    induction m using Finsupp.induction with
    | zero => simp
    | single_add a b f _ _ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add,
        Finsupp.degree_single, Finsupp.degree_single, ih]
  have hdeg : (Finsupp.single none (d - m.degree) + m.mapDomain some).degree = d := by
    rw [map_add, Finsupp.degree_single, hmap_deg m]
    exact Nat.sub_add_cancel ((le_totalDegree hm).trans hp)
  exact isHomogeneous_monomial (R := F) _ hdeg

private theorem specMap_one_homogenize {F : Type*} [Field F] {n : ℕ} {d : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ d) :
    specMap F n 1 (homogenize d p) =
      C (RatFunc.X ^ d) * MvPolynomial.map (algebraMap F (RatFunc F)) p := by
  classical
  rw [homogenize, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [specMap, eval₂Hom_monomial,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp only [RingHom.comp_apply, Finsupp.prod_single_index, pow_zero, Option.elim'_none]
  rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp only [Option.elim'_some, pow_one, mul_pow]
  rw [Finsupp.prod_mul]
  have hprod_C : (m.prod fun _ k ↦ (C RatFunc.X : MvPolynomial (Fin n) (RatFunc F)) ^ k) =
      C (RatFunc.X ^ m.degree) := by
    rw [Finsupp.prod]
    simp_rw [← map_pow (C : RatFunc F →+* MvPolynomial (Fin n) (RatFunc F))]
    rw [← map_prod]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_C, map_monomial, monomial_eq]
  have hle : m.degree ≤ d := (le_totalDegree hm).trans hp
  have hC : (C (algebraMap F (RatFunc F) (p.coeff m)) : MvPolynomial (Fin n) (RatFunc F)) *
        (C RatFunc.X) ^ (d - m.degree) * C (RatFunc.X ^ m.degree) =
      C (RatFunc.X ^ d) * C (algebraMap F (RatFunc F) (p.coeff m)) := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [mul_comm (algebraMap F (RatFunc F) _), mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]
  calc C (algebraMap F (RatFunc F) (p.coeff m)) *
        ((C RatFunc.X) ^ (d - m.degree) * (C (RatFunc.X ^ m.degree) * m.prod fun i k ↦ X i ^ k))
      = (C (algebraMap F (RatFunc F) (p.coeff m)) * (C RatFunc.X) ^ (d - m.degree) *
        C (RatFunc.X ^ m.degree)) * m.prod fun i k ↦ X i ^ k := by ring
    _ = C (RatFunc.X ^ d) * (C (algebraMap F (RatFunc F) (p.coeff m)) *
        m.prod fun i k ↦ X i ^ k) := by rw [hC, mul_assoc]

private theorem evalZeroVar_homogenize {F : Type*} [CommRing F] {n : ℕ} {d : ℕ}
    {f h : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d)
    (hh : ∀ m ∈ h.support, m.degree < d) :
    evalZeroVar F n (homogenize d (f - h)) = f := by
  classical
  rw [homogenize, map_sum]
  have hterm : ∀ m ∈ (f - h).support,
      evalZeroVar F n (monomial (Finsupp.single none (d - m.degree) + m.mapDomain some)
        ((f - h).coeff m)) =
        if m.degree = d then monomial m (f.coeff m) else 0 := by
    intro m hm
    rw [evalZeroVar, eval₂Hom_monomial,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero, Option.elim'_none]
    rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp only [Option.elim'_some]
    have hdeg_le : m.degree ≤ d := by
      have hsub := Finset.mem_of_subset (MvPolynomial.support_sub (p := f) (q := h)) hm
      rcases Finset.mem_union.mp hsub with hmf | hmh
      · have hwf : m.degree = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hmf)
        exact hwf.le
      · exact (hh m hmh).le
    by_cases hmd : m.degree = d
    · have hmh : h.coeff m = 0 := by
        by_contra hne
        exact (hh m (MvPolynomial.mem_support_iff.mpr hne)).ne hmd
      simp only [hmd, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, coeff_sub, hmh, sub_zero,
        monomial_eq]
    · have hpos : 0 < d - m.degree := by omega
      simp only [hmd, ↓reduceIte, zero_pow (Nat.ne_of_gt hpos), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_bij (fun m _ ↦ m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm
    have hmh : h.coeff m = 0 := by
      by_contra hne
      exact (hh m (MvPolynomial.mem_support_iff.mpr hne)).ne hm.2
    have hne : (f - h).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm.1
    rw [coeff_sub, hmh, sub_zero] at hne
    exact MvPolynomial.mem_support_iff.mpr hne
  · intro _ _ _ _ h; exact h
  · intro m hm
    have hmd : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hm)
    have hmh : h.coeff m = 0 := by
      by_contra hne
      exact (hh m (MvPolynomial.mem_support_iff.mpr hne)).ne hmd
    refine ⟨m, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ?_, hmd⟩, rfl⟩
    rw [coeff_sub, hmh, sub_zero]
    exact MvPolynomial.mem_support_iff.mp hm
  · intro _ _; rfl

/-- **CKSV22 Lemma 5.8** (`main.tex`, L231–233): if `f` is homogeneous of degree `d` and every
monomial in `h` has degree strictly less than `d`, then `orderTwoDim (f - h) ≤ orderTwoDim f`. -/
theorem orderTwoDim_sub_low_degree_le {F : Type*} [Field F] {n d : ℕ}
    {f h : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d)
    (hh : ∀ m ∈ h.support, m.degree < d) :
    orderTwoDim (f - h) ≤ orderTwoDim f := by
  classical
  -- Handle `d = 0` directly: `h` has empty support so `h = 0`.
  rcases d with _ | d'
  · have hh0 : h = 0 := by
      ext m
      by_contra hne
      exact Nat.not_lt_zero _ (hh m (MvPolynomial.mem_support_iff.mpr hne))
    simp [hh0]
  rcases d' with _ | d''
  · -- `d = 1`: `f` is homogeneous of degree 1, `h` has degree < 1 (constant).
    by_cases hf0 : f = 0
    · rw [hf0, orderTwoDim_eq_ringKrullDim_quotient, orderTwoDim_eq_ringKrullDim_quotient,
        orderTwoIdeal_zero]
      exact ringKrullDim_quotient_anti bot_le
    · -- Since `f ≠ 0` is linear, some `pderiv i f` is a nonzero constant `C a`!
      have hex : ∃ i : Fin n, pderiv i f ≠ 0 := by
        by_contra hall
        push Not at hall
        have hlin : f = ∑ i : Fin n, C (f.coeff (Finsupp.single i 1)) * X i :=
          IsLinearForm.eq_sum_X hf
        apply hf0
        rw [hlin]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hpi := hall i
        have hc : (pderiv i f).coeff 0 = f.coeff (Finsupp.single i 1) := by
          rw [coeff_pderiv]
          simp
        rw [hpi] at hc
        have hc0 : f.coeff (Finsupp.single i 1) = 0 := by
          simpa [AddMonoidAlgebra.coeff_zero] using hc.symm
        rw [hc0, map_zero, zero_mul]
      obtain ⟨i, hi⟩ := hex
      have hph0 : pderiv i h = 0 := by
        ext m
        rw [coeff_pderiv]
        have hnot : m + Finsupp.single i 1 ∉ h.support := by
          intro hmem
          have hlt := hh _ hmem
          rw [map_add, Finsupp.degree_single] at hlt
          omega
        simp [MvPolynomial.notMem_support_iff.mp hnot]
      have hpf_const : pderiv i f = C (f.coeff (Finsupp.single i 1)) := by
        have hlin : f = ∑ j : Fin n, C (f.coeff (Finsupp.single j 1)) * X j :=
          IsLinearForm.eq_sum_X hf
        nth_rw 1 [hlin]
        rw [map_sum]
        simp_rw [pderiv_C_mul, pderiv_X]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · simp
      have hunit : IsUnit (pderiv i (f - h)) := by
        rw [map_sub, hph0, sub_zero, hpf_const]
        have hne : f.coeff (Finsupp.single i 1) ≠ 0 := fun hc ↦ by
          rw [hc, map_zero] at hpf_const; exact hi hpf_const
        exact (Ne.isUnit hne).map C
      have htop : orderTwoIdeal (f - h) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (pderiv_mem_orderTwoIdeal (f - h) i) hunit
      rw [orderTwoDim_eq_bot_of_orderTwoIdeal_eq_top htop]
      exact bot_le
  -- Now `d = d'' + 2 ≥ 2`, so both `d ≥ 1` and `d - 1 = d'' + 1 ≥ 1`!
  set d := d'' + 2 with hd_def
  set Fpoly := f - h
  -- Check if `orderTwoIdeal Fpoly = ⊤`: if so, `orderTwoDim Fpoly = ⊥ ≤ orderTwoDim f`.
  by_cases htop : orderTwoIdeal Fpoly = ⊤
  · rw [orderTwoDim_eq_bot_of_orderTwoIdeal_eq_top htop]
    exact bot_le
  -- Total degree bounds for `Fpoly` and `pderiv i Fpoly`.
  have hF_deg : Fpoly.totalDegree ≤ d := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    rcases Finset.mem_union.mp
        (Finset.mem_of_subset (MvPolynomial.support_sub (p := f) (q := h)) hm) with hmf | hmh
    · have hwf : m.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hmf)
      exact hwf.le
    · exact (hh m hmh).le
  have hpderiv_f_hom : ∀ i : Fin n, (pderiv i f).IsHomogeneous (d'' + 1) := by
    intro i m hm
    rw [coeff_pderiv] at hm
    have hfne : f.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
    have hdeg : (m + Finsupp.single i 1).degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hf hfne
    rw [map_add, Finsupp.degree_single] at hdeg
    have hmw : m.degree = d'' + 1 := by omega
    rw [← hmw, Finsupp.degree_eq_weight_one]
    rfl
  have hpderiv_h_lt : ∀ (i : Fin n) (m : Fin n →₀ ℕ), m ∈ (pderiv i h).support →
      m.degree < d'' + 1 := by
    intro i m hm
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hhne : h.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hne
    have hlt := hh _ (MvPolynomial.mem_support_iff.mpr hhne)
    rw [map_add, Finsupp.degree_single] at hlt
    omega
  have hpderiv_F_deg : ∀ i : Fin n, (pderiv i Fpoly).totalDegree ≤ d'' + 1 := by
    intro i
    rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [map_sub] at hm
    have hsub := MvPolynomial.support_sub (p := pderiv i f) (q := pderiv i h)
    rcases Finset.mem_union.mp (Finset.mem_of_subset hsub hm) with hmf | hmh
    · have hwf : m.degree = d'' + 1 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hpderiv_f_hom i (MvPolynomial.mem_support_iff.mp hmf)
      exact hwf.le
    · exact (hpderiv_h_lt i m hmh).le
  -- Form the homogenized ideal `J ⊆ F[x, t]`.
  let S : Set (MvPolynomial (Option (Fin n)) F) :=
    insert (homogenize d Fpoly) (Set.range fun i : Fin n ↦ homogenize (d'' + 1) (pderiv i Fpoly))
  let J : Ideal (MvPolynomial (Option (Fin n)) F) := Ideal.span S
  have hS_hom : ∀ p ∈ S, ∃ e : ℕ, 1 ≤ e ∧ p.IsHomogeneous e := by
    rintro p (rfl | ⟨i, rfl⟩)
    · exact ⟨d, by omega, isHomogeneous_homogenize hF_deg⟩
    · exact ⟨d'' + 1, by omega, isHomogeneous_homogenize (hpderiv_F_deg i)⟩
  -- Under `specMap F n 1`, `J` maps to `orderTwoIdeal (map (algebraMap F (RatFunc F)) Fpoly)`.
  have hJ_spec : J.map (specMap F n 1) =
      orderTwoIdeal (MvPolynomial.map (algebraMap F (RatFunc F)) Fpoly) := by
    rw [Ideal.map_span, orderTwoIdeal_eq_span]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨p, (rfl | ⟨i, rfl⟩), rfl⟩
      · rw [specMap_one_homogenize hF_deg]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · rw [specMap_one_homogenize (hpderiv_F_deg i), ← pderiv_map]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    · rw [Ideal.span_le]
      rintro _ (rfl | ⟨i, rfl⟩)
      · have hmem : C (RatFunc.X ^ d) * MvPolynomial.map (algebraMap F (RatFunc F)) Fpoly ∈
            Ideal.span (specMap F n 1 '' S) := by
          rw [← specMap_one_homogenize hF_deg]
          exact Ideal.subset_span ⟨homogenize d Fpoly, Or.inl rfl, rfl⟩
        have hu : IsUnit (C (RatFunc.X ^ d) : MvPolynomial (Fin n) (RatFunc F)) :=
          (Ne.isUnit (pow_ne_zero d RatFunc.X_ne_zero)).map C
        obtain ⟨u, hu⟩ := hu
        have := Ideal.mul_mem_left _ (↑u⁻¹ : MvPolynomial (Fin n) (RatFunc F)) hmem
        simpa [← mul_assoc, ← hu] using this
      · have hmem : C (RatFunc.X ^ (d'' + 1)) *
            MvPolynomial.map (algebraMap F (RatFunc F)) (pderiv i Fpoly) ∈
            Ideal.span (specMap F n 1 '' S) := by
          rw [← specMap_one_homogenize (hpderiv_F_deg i)]
          exact Ideal.subset_span ⟨homogenize (d'' + 1) (pderiv i Fpoly), Or.inr ⟨i, rfl⟩, rfl⟩
        have hu : IsUnit (C (RatFunc.X ^ (d'' + 1)) : MvPolynomial (Fin n) (RatFunc F)) :=
          (Ne.isUnit (pow_ne_zero (d'' + 1) RatFunc.X_ne_zero)).map C
        obtain ⟨u, hu⟩ := hu
        have := Ideal.mul_mem_left _ (↑u⁻¹ : MvPolynomial (Fin n) (RatFunc F)) hmem
        rw [← pderiv_map] at this
        simpa [← mul_assoc, ← hu] using this
  -- Under `evalZeroVar F n`, `J` maps to `orderTwoIdeal f`.
  have hJ_zero : J.map (evalZeroVar F n) = orderTwoIdeal f := by
    rw [Ideal.map_span, orderTwoIdeal_eq_span]
    congr 1
    ext p
    simp only [Set.mem_image, S, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨q, rfl | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl (evalZeroVar_homogenize hf hh)
      · exact Or.inr ⟨i, by rw [map_sub]; exact (evalZeroVar_homogenize (hpderiv_f_hom i)
          (hpderiv_h_lt i)).symm⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨homogenize d Fpoly, Or.inl rfl, evalZeroVar_homogenize hf hh⟩
      · exact ⟨homogenize (d'' + 1) (pderiv i Fpoly), Or.inr ⟨i, rfl⟩, by
          rw [map_sub]; exact evalZeroVar_homogenize (hpderiv_f_hom i) (hpderiv_h_lt i)⟩
  -- Express `orderTwoDim Fpoly` over `RatFunc F` as the sup over minimal primes `P₀` of `J.map ψ`.
  rw [← orderTwoDim_map_eq (K := RatFunc F) Fpoly, orderTwoDim_eq_ringKrullDim_quotient, ← hJ_spec,
    ← Ideal.topologicalKrullDim_zeroLocus,
    TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
  -- Bound every irreducible component (i.e. every prime `P₀` containing `J.map (specMap F n 1)`).
  refine iSup_le fun C_comp ↦ ?_
  let K := RatFunc F
  let R_K := MvPolynomial (Fin n) K
  let Z : Set (PrimeSpectrum R_K) := PrimeSpectrum.zeroLocus (J.map (specMap F n 1) : Set R_K)
  -- Transfer the irreducible component `C_comp` of the subtype `Z` into `PrimeSpectrum R_K`.
  let P₀ : Ideal R_K := PrimeSpectrum.vanishingIdeal (((↑) : Z → PrimeSpectrum R_K) '' C_comp.1)
  have hC_irred : IsIrreducible (((↑) : Z → PrimeSpectrum R_K) '' C_comp.1) :=
    C_comp.2.1.image _ continuous_subtype_val.continuousOn
  have hP₀_prime : P₀.IsPrime := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hC_irred
  have hJ_le_P₀ : J.map (specMap F n 1) ≤ P₀ := by
    rw [← PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal]
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  have hdim_C_le : topologicalKrullDim C_comp.1 ≤ ringKrullDim (R_K ⧸ P₀) := by
    rw [← Ideal.topologicalKrullDim_zeroLocus]
    have hsub : ((↑) : Z → PrimeSpectrum R_K) '' C_comp.1 ⊆ PrimeSpectrum.zeroLocus (P₀ : Set _) :=
      PrimeSpectrum.subset_zeroLocus_vanishingIdeal _
    have h1 : topologicalKrullDim C_comp.1 =
        topologicalKrullDim (((↑) : Z → PrimeSpectrum R_K) '' C_comp.1) := by
      let e : C_comp.1 ≃ₜ (((↑) : Z → PrimeSpectrum R_K) '' C_comp.1) :=
        Topology.IsEmbedding.homeomorphImage Topology.IsEmbedding.subtypeVal C_comp.1
      exact le_antisymm e.isInducing.topologicalKrullDim_le
        e.symm.isInducing.topologicalKrullDim_le
    rw [h1]
    exact (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  -- Choose a minimal prime `P₁` of `J` contained in `P₀.comap (specMap F n 1)`.
  have hJ_le_comap : J ≤ P₀.comap (specMap F n 1) := Ideal.map_le_iff_le_comap.mp hJ_le_P₀
  have : (P₀.comap (specMap F n 1)).IsPrime := hP₀_prime.comap _
  obtain ⟨P₁, hP₁_min, hP₁_le⟩ := Ideal.exists_minimalPrimes_le hJ_le_comap
  have : P₁.IsPrime := hP₁_min.1.1
  have hP₁_zero : P₁ ≤ RingHom.ker (MvPolynomial.eval (0 : Option (Fin n) → F)) :=
    mem_minimalPrimes_le_ker_eval_zero hS_hom hP₁_min
  have ht_nmem : (X none : MvPolynomial (Option (Fin n)) F) ∉ P₁ := by
    intro ht
    have ht' : C RatFunc.X ∈ P₀ := by
      have := hP₁_le ht
      rwa [Ideal.mem_comap, specMap_X_none] at this
    exact hP₀_prime.ne_top (Ideal.eq_top_of_isUnit_mem P₀ ht'
      ((Ne.isUnit RatFunc.X_ne_zero).map C))
  calc topologicalKrullDim C_comp.1
      ≤ ringKrullDim (R_K ⧸ P₀) := hdim_C_le
    _ ≤ ringKrullDim (MvPolynomial (Fin n) F ⧸ J.map (evalZeroVar F n)) :=
        ringKrullDim_spec_zero_ge hP₁_min.1.2 hP₁_zero ht_nmem hP₁_le
    _ = orderTwoDim f := by rw [hJ_zero, orderTwoDim_eq_ringKrullDim_quotient]

end Specialization

/-! ### Lemma 1.5 (`lem:kumar_lemma`) and Remark on algebraic closure -/

section KumarLemma

/-- **Lemma 1.5** (`lem:kumar_lemma`, `main.tex`, L220–234; Kumar 2019 Lemma 1.7 / CKSV22
Lemma 3.4): if `f ∈ F[x₁,…,xₙ]` is homogeneous of degree `d` and
`f = ∑_{i=1}^k fᵢ gᵢ + h` with `fᵢ, gᵢ` constant-free and every monomial in `h` of degree `< d`,
then `n ≤ orderTwoDim f + 2 * k`. -/
theorem kumar_lemma {F : Type*} [Field F] {n d k : ℕ}
    {f h : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d)
    (hh : ∀ m ∈ h.support, m.degree < d)
    (fᵢ gᵢ : Fin k → MvPolynomial (Fin n) F)
    (hfᵢ : ∀ i, constantCoeff (fᵢ i) = 0)
    (hgᵢ : ∀ i, constantCoeff (gᵢ i) = 0)
    (heq : f = (∑ i : Fin k, fᵢ i * gᵢ i) + h) :
    (n : WithBot ℕ∞) ≤ orderTwoDim f + (2 * k : ℕ) := by
  classical
  have hsub : f - h = ∑ i : Fin k, fᵢ i * gᵢ i := by rw [heq, add_sub_cancel_right]
  let S : Set (MvPolynomial (Fin n) F) := Set.range fᵢ ∪ Set.range gᵢ
  let I : Ideal (MvPolynomial (Fin n) F) := Ideal.span S
  -- Step 1: `orderTwoIdeal (f - h) ≤ I`.
  have hI_ge : orderTwoIdeal (f - h) ≤ I := by
    rw [orderTwoIdeal_le_iff, hsub]
    refine ⟨?_, fun j ↦ ?_⟩
    · refine I.sum_mem fun i _ ↦ ?_
      exact I.mul_mem_right _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    · rw [map_sum]
      refine I.sum_mem fun i _ ↦ ?_
      rw [pderiv_mul]
      exact I.add_mem (I.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩)))
        (I.mul_mem_right _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
  -- Step 2: `S ⊆ ker (eval 0)` (which is a maximal ideal of height `n`).
  let m₀ : Ideal (MvPolynomial (Fin n) F) := RingHom.ker (MvPolynomial.eval (0 : Fin n → F))
  have hm₀_max : m₀.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, eval_C a⟩
  have : m₀.IsPrime := hm₀_max.isPrime
  have hS_sub : S ⊆ m₀ := by
    rintro p (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, eval_zero, hfᵢ i]
    · rw [SetLike.mem_coe, RingHom.mem_ker, eval_zero, hgᵢ i]
  -- Step 3: Krull's height theorem at `m₀` gives `n = ht m₀ ≤ dim (F[x] ⧸ I) + S.encard`.
  have hm₀_ht : m₀.height = n := by
    rw [MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard_S : S.encard ≤ (2 * k : ℕ) := by
    calc S.encard
        ≤ (Set.range fᵢ).encard + (Set.range gᵢ).encard := Set.encard_union_le _ _
      _ ≤ (Set.univ : Set (Fin k)).encard + (Set.univ : Set (Fin k)).encard := by
          rw [← Set.image_univ (f := fᵢ), ← Set.image_univ (f := gᵢ)]
          exact add_le_add (Set.encard_image_le fᵢ _) (Set.encard_image_le gᵢ _)
      _ = (2 * k : ℕ) := by
          simp [Set.encard_univ, ENat.card_eq_coe_fintype_card, two_mul]
  have hkrull := Ideal.height_le_ringKrullDim_quotient_add_encard (p := m₀) S hS_sub
  rw [hm₀_ht] at hkrull
  -- Step 4: Chain with CKSV22 Lemma 5.8 (`orderTwoDim_sub_low_degree_le`).
  calc (n : WithBot ℕ∞)
      ≤ ringKrullDim (MvPolynomial (Fin n) F ⧸ I) + S.encard := hkrull
    _ ≤ orderTwoDim (f - h) + (2 * k : ℕ) := by
        gcongr
        · exact ringKrullDim_quotient_anti hI_ge
        · exact WithBot.coe_le_coe.mpr hcard_S
    _ ≤ orderTwoDim f + (2 * k : ℕ) := by
        gcongr
        exact orderTwoDim_sub_low_degree_le hf hh

/-- **Lemma 1.5** (`lem:kumar_lemma`, `main.tex`, L220–234) stated directly for the classical
affine dimension `affineDim (orderTwoZeroSet f)` over an algebraically closed field `F`. -/
theorem kumar_lemma_affineDim {F : Type*} [Field F] [IsAlgClosed F] {n d k : ℕ}
    {f h : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d)
    (hh : ∀ m ∈ h.support, m.degree < d)
    (fᵢ gᵢ : Fin k → MvPolynomial (Fin n) F)
    (hfᵢ : ∀ i, constantCoeff (fᵢ i) = 0)
    (hgᵢ : ∀ i, constantCoeff (gᵢ i) = 0)
    (heq : f = (∑ i : Fin k, fᵢ i * gᵢ i) + h) :
    (n : WithBot ℕ∞) ≤ affineDim (orderTwoZeroSet f) + (2 * k : ℕ) := by
  rw [affineDim_orderTwoZeroSet_eq_orderTwoDim]
  exact kumar_lemma hf hh fᵢ gᵢ hfᵢ hgᵢ heq

end KumarLemma

end Papers.arxiv_2509_05009
