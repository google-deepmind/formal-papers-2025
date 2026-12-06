module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2507_22386.MainBasisTheorem
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Tensor-Power Annihilators and Tuple Rook Sums in `k[S_n]`

Formalization of Section 2.8 and the tuple rook-sum span results of Section 2.9.4 from
Darij Grinberg, *Rook sums in the symmetric group algebra* (`arXiv:2507.22386`), identifying
`J_{k₀}` with the annihilator of the place-permutation action on `V_{k₀}^{⊗ n}` and
`T_sign(I_{n - k₀ - 1})` with the annihilator of the diagonal action on `N_n^{⊗ k₀}`, together
with the quotient algebra isomorphisms, avoidance bases, sign-twist annihilator law, and tuple
rook-sum spans.

## Main declarations

* **Representation annihilators**: `repAnn`, `mem_repAnn`, `repAnn_iSup`,
  `repAnn_eq_iInf_of_iSup_eq_top`, `repAnn_eq_of_equiv`, `leftMulRep`,
  `repAnn_leftMulRep_eq_lAnn`, `lAnn_iSup`.
* **Place-permutation annihilator (`thm.AnnVkn`, `cor.actonVkn`, `eq.harterich.AnnMsign`)**:
  `EqualShaped`, `setDecompIdeal`, `setDecompIdealBasis`, `idealI_eq_iSup_setDecompIdeal`,
  `setDecompIdealToTensor`, `idealJ_eq_repAnn_permTensorAction`,
  `permTensorActionQuotientAlgEquiv`, `permTensorActionRangeBasis`,
  `permTensorActionRangeBasisTwin`, `repAnn_charTwist_signLinearCharacter`.
* **Diagonal action and tuple rook sums (`lem.AnnNnk.1`, `lem.AnnNnk.2`, `thm.AnnNnk`,
  `cor.actonNnk`, `prop.Nabbaspan`)**: `diagTensorAction`, `diagTensorActionAlgHom`,
  `idealIInt`, `idealJInt`, `avIncInt`, `avDecInt`, `signTwistIdealIIntTwoSided`,
  `tupleNabla`, `tupleNabla_self_eq_signTwist_antisymmetrizerOn`, `signTwist_idealJ_int_eq`,
  `signTwist_idealI_int_eq_repAnn_diagTensorAction`, `diagTensorActionQuotientAlgEquiv`,
  `diagTensorActionRangeBasis`, `diagTensorActionRangeBasisTwin`,
  `signTwist_idealJ_int_eq_span_tupleNabla`, `counterexample_*_zero`.

## Source correspondence

* `rooksn.tex`:
  - Section 2.8.1 (`lines 4890–5262`): `thm.AnnVkn`, `cor.actonVkn`, `eq.harterich.AnnMsign`.
  - Section 2.8.2 (`lines 5264–5762`): `thm.AnnNnk`, `lem.AnnNnk.1`, `lem.AnnNnk.2`, `cor.actonNnk`.
  - Section 2.9.4 (`lines 6518–6592`): `eq.Nabba`, `prop.Nabbaspan`.

## Formalization Notes

* In `rooksn.tex` (`arXiv:2507.22386`, Sections 2.8.2 and
  2.9.4), `lem.AnnNnk.2`, `thm.AnnNnk`, `cor.actonNnk`, and `prop.Nabbaspan` omit the exclusion
  of `n = 0` with `k₀ ≥ 1`. When `n = 0` and `k₀ ≥ 1`, `(Fin k₀ → Fin 0)` is empty, so
  `N_0^{⊗ k₀} = 0` has annihilator `k[S_0] = ⊤` and tuple rook-sum spans vanish (`⊥`), whereas
  `T_sign(I_{-k₀-1}) = ⊥` and `T_sign(J_{-k₀-1}) = ⊤` (and `S_0 \ Av_0(-k₀) = S_0` has size `1`,
  contradicting linear independence in `End_k(0)`). Adding `0 < n ∨ k₀ = 0` repairs all four
  results over every commutative ring `k`. Counterexamples over `ℤ` at `(0, 1)` are formalized in
  `counterexample_annNnk_zero`, `counterexample_lem_annNnk2_zero`,
  `counterexample_actonNnk_zero`, and `counterexample_nabbaspan_zero`.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators MonoidAlgebra TensorProduct

section RepAnnihilators

/-- The annihilator of a `k`-linear `G`-representation `ρ` in the monoid algebra `k[G]`. -/
noncomputable def repAnn {k G M : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid M]
    [Module k M] (ρ : Representation k G M) : Submodule k (MonoidAlgebra k G) :=
  LinearMap.ker ρ.asAlgebraHom.toLinearMap

theorem repAnn_def {k G M : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid M] [Module k M]
    (ρ : Representation k G M) : repAnn ρ = LinearMap.ker ρ.asAlgebraHom.toLinearMap := (rfl)

@[simp]
theorem mem_repAnn {k G M : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid M] [Module k M]
    {ρ : Representation k G M} {a : MonoidAlgebra k G} :
    a ∈ repAnn ρ ↔ ∀ v : M, ρ.asAlgebraHom a v = 0 := by
  rw [repAnn_def, LinearMap.mem_ker, AlgHom.toLinearMap_apply, LinearMap.ext_iff]; rfl

private lemma subrepresentation_asAlgebraHom_coe {k G M : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid M] [Module k M] (ρ : Representation k G M) (U : Submodule k M)
    (hU : ∀ g : G, U ≤ U.comap (ρ g)) (a : MonoidAlgebra k G) (u : U) :
    ((ρ.subrepresentation U hU).asAlgebraHom a u : M) = ρ.asAlgebraHom a u := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hx, hy]
  | single _ _ => simp

/-- Membership in the annihilator of a subrepresentation `U` means killing all vectors in `U`. -/
theorem repAnn_subrepresentation_iff {k G M : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid M] [Module k M] (ρ : Representation k G M) (U : Submodule k M)
    (hU : ∀ g : G, U ≤ U.comap (ρ g)) {a : MonoidAlgebra k G} :
    a ∈ repAnn (ρ.subrepresentation U hU) ↔ ∀ v ∈ U, ρ.asAlgebraHom a v = 0 := by
  rw [mem_repAnn, Subtype.forall]
  exact forall₂_congr fun v _ ↦ by
    rw [← Subtype.coe_inj, subrepresentation_asAlgebraHom_coe, ZeroMemClass.coe_zero]

/-- The annihilator of a supremum of subrepresentations is the infimum of their annihilators. -/
theorem repAnn_iSup {k G M : Type*} {ι : Sort*} [CommSemiring k] [Monoid G] [AddCommMonoid M]
    [Module k M] (ρ : Representation k G M) (W : ι → Submodule k M)
    (hW : ∀ i (g : G), W i ≤ (W i).comap (ρ g)) :
    repAnn (ρ.subrepresentation (⨆ i, W i)
        fun g ↦ iSup_le fun i ↦ (hW i g).trans (Submodule.comap_mono (le_iSup W i))) =
      ⨅ i, repAnn (ρ.subrepresentation (W i) (hW i)) := by
  ext a; rw [repAnn_subrepresentation_iff, Submodule.mem_iInf]
  simp_rw [repAnn_subrepresentation_iff]
  change (∀ v ∈ ⨆ i, W i, v ∈ LinearMap.ker (ρ.asAlgebraHom a)) ↔
    ∀ i, ∀ v ∈ W i, v ∈ LinearMap.ker (ρ.asAlgebraHom a)
  simp_rw [← IsConcreteLE.le_iff, iSup_le_iff]

/-- If a family of subrepresentations spans `M`, `repAnn ρ` is the infimum of their
annihilators. -/
theorem repAnn_eq_iInf_of_iSup_eq_top {k G M : Type*} {ι : Sort*} [CommSemiring k] [Monoid G]
    [AddCommMonoid M] [Module k M] (ρ : Representation k G M) (W : ι → Submodule k M)
    (hW : ∀ i (g : G), W i ≤ (W i).comap (ρ g)) (hTop : (⨆ i, W i) = ⊤) :
    repAnn ρ = ⨅ i, repAnn (ρ.subrepresentation (W i) (hW i)) := by
  rw [← repAnn_iSup ρ W hW]; ext a; rw [repAnn_subrepresentation_iff, mem_repAnn, hTop]; simp

private lemma equiv_asAlgebraHom_apply {k G M₁ M₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid M₁] [Module k M₁] [AddCommMonoid M₂] [Module k M₂]
    {ρ₁ : Representation k G M₁} {ρ₂ : Representation k G M₂} (e : ρ₁.Equiv ρ₂)
    (a : MonoidAlgebra k G) (v : M₁) : e (ρ₁.asAlgebraHom a v) = ρ₂.asAlgebraHom a (e v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [map_add, hx, hy]
  | single g _ =>
    have hg : e (ρ₁ g v) = ρ₂ g (e v) := congr($(e.isIntertwining' g) v)
    simp [Representation.asAlgebraHom_single, hg]

/-- Equivalent representations have the same annihilator in `k[G]`. -/
theorem repAnn_eq_of_equiv {k G M₁ M₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid M₁] [Module k M₁] [AddCommMonoid M₂] [Module k M₂]
    {ρ₁ : Representation k G M₁} {ρ₂ : Representation k G M₂} (e : ρ₁.Equiv ρ₂) :
    repAnn ρ₁ = repAnn ρ₂ := by
  ext a; rw [mem_repAnn, mem_repAnn]; constructor
  · intro h w; have h1 : e (ρ₁.asAlgebraHom a (e.symm w)) = 0 := by rw [h, map_zero]
    rwa [equiv_asAlgebraHom_apply, e.apply_symm_apply] at h1
  · intro h v; apply e.toLinearEquiv.injective
    change e (ρ₁.asAlgebraHom a v) = e 0; rw [equiv_asAlgebraHom_apply, h, map_zero]

/-- The annihilator of the range of an injective intertwining map equals the annihilator of its
domain representation. -/
theorem repAnn_eq_of_injective_intertwining {k G M₁ M₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid M₁] [Module k M₁] [AddCommMonoid M₂] [Module k M₂]
    {ρ₁ : Representation k G M₁} {ρ₂ : Representation k G M₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (hf : Function.Injective f) :
    repAnn (ρ₂.subrepresentation f.range.toSubmodule f.range.apply_mem_toSubmodule) =
      repAnn ρ₁ := by
  have hbij : Function.Bijective (LinearMap.rangeRestrict f.toLinearMap) :=
    ⟨fun _ _ hxy ↦ hf (Subtype.ext_iff.mp hxy), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let e : ρ₁.Equiv (ρ₂.subrepresentation f.range.toSubmodule f.range.apply_mem_toSubmodule) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective _ hbij) fun g ↦
      LinearMap.ext fun v ↦ Subtype.ext (congr($(f.isIntertwining' g) v))
  exact (repAnn_eq_of_equiv e).symm

/-- The left `S_n`-representation on a left ideal `I ≤ k[S_n]` by left multiplication. -/
noncomputable def leftMulRep {k : Type*} [CommRing k] {n : ℕ}
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) : Representation k (Equiv.Perm (Fin n)) I where
  toFun w := (LinearMap.mulLeft k (MonoidAlgebra.single w (1 : k))).restrict fun b hb ↦ hIL _ b hb
  map_one' := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
    change MonoidAlgebra.single 1 (1 : k) * x = x; rw [← MonoidAlgebra.one_def, one_mul]
  map_mul' u v := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
    change MonoidAlgebra.single (u * v) (1 : k) * x =
      MonoidAlgebra.single u (1 : k) * (MonoidAlgebra.single v (1 : k) * x)
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]

@[simp]
theorem leftMulRep_apply_coe {k : Type*} [CommRing k] {n : ℕ}
    {I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))}
    {hIL : ∀ a b, b ∈ I → a * b ∈ I} (w : Equiv.Perm (Fin n)) (x : I) :
    (leftMulRep I hIL w x : MonoidAlgebra k (Equiv.Perm (Fin n))) =
      MonoidAlgebra.single w (1 : k) * x := (rfl)

theorem leftMulRep_asAlgebraHom_apply_coe {k : Type*} [CommRing k] {n : ℕ}
    {I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))}
    {hIL : ∀ a b, b ∈ I → a * b ∈ I} (a : MonoidAlgebra k (Equiv.Perm (Fin n))) (x : I) :
    ((leftMulRep I hIL).asAlgebraHom a x : MonoidAlgebra k (Equiv.Perm (Fin n))) = a * x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hu, hv, add_mul]
  | single w r =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, SetLike.val_smul,
      leftMulRep_apply_coe, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The representation annihilator of a left ideal `I ≤ k[S_n]` equals its left annihilator
`lAnn k I`. -/
theorem repAnn_leftMulRep_eq_lAnn {k : Type*} [CommRing k] {n : ℕ}
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) (hIL : ∀ a b, b ∈ I → a * b ∈ I) :
    repAnn (leftMulRep I hIL) = lAnn k (I : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  ext a; simp only [mem_repAnn, mem_lAnn, Subtype.forall, SetLike.mem_coe, ← Subtype.coe_inj,
    leftMulRep_asAlgebraHom_apply_coe, ZeroMemClass.coe_zero]

/-- The left annihilator of a supremum of submodules is the infimum of their left annihilators. -/
theorem lAnn_iSup {k : Type*} {ι : Sort*} [CommRing k] {n : ℕ}
    (W : ι → Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) :
    lAnn k ((⨆ i, W i : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) :
        Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) =
      ⨅ i, lAnn k (W i : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  ext a; simp only [mem_lAnn, SetLike.mem_coe, Submodule.mem_iInf]
  change (∀ b ∈ ⨆ i, W i, b ∈ LinearMap.ker (LinearMap.mulLeft k a)) ↔
    ∀ i, ∀ b ∈ W i, b ∈ LinearMap.ker (LinearMap.mulLeft k a)
  simp_rw [← IsConcreteLE.le_iff, iSup_le_iff]

end RepAnnihilators

section PlaceActionAnnihilator

/-- Two set decompositions `A, B` of `[n]` of length `m` are equal-shaped if corresponding
blocks have the same cardinality. -/
def EqualShaped {n m : ℕ} (A B : SetDecomp n m) : Prop :=
  ∀ i : Fin m, (A.blocks i).card = (B.blocks i).card

theorem equalShaped_def {n m : ℕ} (A B : SetDecomp n m) :
    EqualShaped A B ↔ ∀ i : Fin m, (A.blocks i).card = (B.blocks i).card := Iff.rfl

/-- Two set decompositions are equal-shaped iff one is a permutation image of the other. -/
theorem equalShaped_iff_exists_smul {n m : ℕ} (A B : SetDecomp n m) :
    EqualShaped A B ↔ ∃ w : Equiv.Perm (Fin n), w • A = B := by
  classical
  constructor
  · intro h
    let e : ∀ i : Fin m, { x : Fin n // x ∈ A.blocks i } ≃ { y : Fin n // y ∈ B.blocks i } :=
      fun i ↦ Fintype.equivOfCardEq (by simp [h i])
    have hfun : ∀ {i₁ i₂ : Fin m}, i₁ = i₂ → ∀ x h₁ h₂, (e i₁ ⟨x, h₁⟩).1 = (e i₂ ⟨x, h₂⟩).1 := by
      rintro i₁ _ rfl _ _ _; rfl
    have hsym : ∀ {i₁ i₂ : Fin m}, i₁ = i₂ → ∀ y h₁ h₂,
        ((e i₁).symm ⟨y, h₁⟩).1 = ((e i₂).symm ⟨y, h₂⟩).1 := by
      rintro i₁ _ rfl _ _ _; rfl
    let w : Equiv.Perm (Fin n) :=
      { toFun := fun x ↦ (e (A.blockOf x) ⟨x, A.mem_blocks_blockOf x⟩).1
        invFun := fun y ↦ ((e (B.blockOf y)).symm ⟨y, B.mem_blocks_blockOf y⟩).1
        left_inv := fun x ↦ by
          dsimp only; have hy := (e (A.blockOf x) ⟨x, A.mem_blocks_blockOf x⟩).2
          rw [hsym (B.blockOf_eq_iff.mpr hy) _ _ hy]
          exact congrArg Subtype.val ((e (A.blockOf x)).symm_apply_apply _)
        right_inv := fun y ↦ by
          dsimp only; have hx := ((e (B.blockOf y)).symm ⟨y, B.mem_blocks_blockOf y⟩).2
          rw [hfun (A.blockOf_eq_iff.mpr hx) _ _ hx]
          exact congrArg Subtype.val ((e (B.blockOf y)).apply_symm_apply _) }
    refine ⟨w, ?_⟩
    ext i y; rw [SetDecomp.blocks_smul, Finset.mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [w, A.blockOf_eq_iff.mpr hx] using (e (A.blockOf x) ⟨x, A.mem_blocks_blockOf x⟩).2
    · intro hy; refine ⟨w⁻¹ y, ?_, by simp⟩
      have hw : w⁻¹ y = ((e i).symm ⟨y, hy⟩).1 := hsym (B.blockOf_eq_iff.mpr hy) _ _ hy
      simp [hw, ((e i).symm ⟨y, hy⟩).2]
  · rintro ⟨w, rfl⟩ i; rw [SetDecomp.blocks_smul, Finset.card_image_of_injective _ w.injective]

theorem equalShaped_smul {n m : ℕ} (w : Equiv.Perm (Fin n)) {A B : SetDecomp n m} :
    EqualShaped A (w • B) ↔ EqualShaped A B := by
  simp [equalShaped_def, SetDecomp.blocks_smul, Finset.card_image_of_injective _ w.injective]

/-- The left ideal `I_A` spanned by row-to-row sums `∇_{B,A}` with target decomposition `A`. -/
@[expose]
noncomputable def setDecompIdeal (k : Type*) [CommRing k] {n m : ℕ} (A : SetDecomp n m) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span k { x | ∃ B : SetDecomp n m, x = rowNabla k B A }

theorem setDecompIdeal_def (k : Type*) [CommRing k] {n m : ℕ} (A : SetDecomp n m) :
    setDecompIdeal k A = Submodule.span k { x | ∃ B : SetDecomp n m, x = rowNabla k B A } := rfl

theorem mul_mem_setDecompIdeal_left {k : Type*} [CommRing k] {n m : ℕ} {A : SetDecomp n m}
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) {x : MonoidAlgebra k (Equiv.Perm (Fin n))}
    (hx : x ∈ setDecompIdeal k A) : a * x ∈ setDecompIdeal k A := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨B, rfl⟩
    induction a using MonoidAlgebra.induction_on with
    | of w =>
      rw [MonoidAlgebra.of_apply, single_mul_rowNabla]; exact Submodule.subset_span ⟨w • B, rfl⟩
    | add _ _ h₁ h₂ => rw [add_mul]; exact (setDecompIdeal k A).add_mem h₁ h₂
    | smul r _ ha => rw [smul_mul_assoc]; exact (setDecompIdeal k A).smul_mem r ha
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact (setDecompIdeal k A).add_mem h₁ h₂
  | smul r _ _ h => rw [mul_smul_comm]; exact (setDecompIdeal k A).smul_mem r h

theorem setDecompIdeal_eq_span_equalShaped (k : Type*) [CommRing k] {n m : ℕ} (A : SetDecomp n m) :
    setDecompIdeal k A = Submodule.span k
      (Set.range fun B : { B : SetDecomp n m // EqualShaped A B } ↦ rowNabla k B.1 A) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [setDecompIdeal_def, Submodule.span_le]; rintro _ ⟨B, rfl⟩
    by_cases hAB : EqualShaped A B
    · exact Submodule.subset_span ⟨⟨B, hAB⟩, rfl⟩
    · have hne : ∃ i : Fin m, (A.blocks i).card ≠ (B.blocks i).card := by
        simpa [EqualShaped] using hAB
      rw [SetLike.mem_coe, rowNabla_eq_zero_of_exists_card_ne hne]; exact Submodule.zero_mem _
  · rintro _ ⟨B, rfl⟩; exact Submodule.subset_span ⟨B.1, rfl⟩

/-- The canonical basis of `I_A` given by `∇_{B,A}` as `B` ranges over decompositions
equal-shaped to `A`. -/
noncomputable def setDecompIdealBasis (k : Type*) [CommRing k] {n m : ℕ} (A : SetDecomp n m) :
    Module.Basis { B : SetDecomp n m // EqualShaped A B } k (setDecompIdeal k A) := by
  refine Module.Basis.mk
    (v := fun B ↦ ⟨rowNabla k B.1 A, Submodule.subset_span ⟨B.1, rfl⟩⟩) ?_ ?_
  · rw [linearIndependent_iff']; intro s c hc B₀ hB₀
    obtain ⟨w, hw⟩ := (equalShaped_iff_exists_smul A B₀.1).mp B₀.2
    have hcoe : (∑ B ∈ s, c B • rowNabla k B.1 A) = 0 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hc
    have hcoeff : (∑ B ∈ s, c B • rowNabla k B.1 A).coeff w = 0 := by simp [hcoe]
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
    have hsum : (∑ B ∈ s, (c B • rowNabla k B.1 A).coeff w) = c B₀ := by
      rw [Finset.sum_eq_single_of_mem B₀ hB₀]
      · simp [hw]
      · intro B _ hne
        have hne' : w • A ≠ B.1 := fun heq ↦ hne (Subtype.ext (heq.symm.trans hw))
        simp [hne']
    exact hsum.symm.trans hcoeff
  · have hrange : Submodule.map (setDecompIdeal k A).subtype (Submodule.span k
        (Set.range fun B : { B : SetDecomp n m // EqualShaped A B } ↦
          (⟨rowNabla k B.1 A, Submodule.subset_span ⟨B.1, rfl⟩⟩ : setDecompIdeal k A))) =
        setDecompIdeal k A := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact (setDecompIdeal_eq_span_equalShaped k A).symm
    intro x _
    have hmem : (x : MonoidAlgebra k (Equiv.Perm (Fin n))) ∈ Submodule.map
        (setDecompIdeal k A).subtype (Submodule.span k (Set.range fun B :
          { B : SetDecomp n m // EqualShaped A B } ↦
          (⟨rowNabla k B.1 A, Submodule.subset_span ⟨B.1, rfl⟩⟩ : setDecompIdeal k A))) := by
      rw [hrange]; exact x.2
    rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyx⟩; rwa [← Subtype.coe_inj.mp hyx]

@[simp]
theorem coe_setDecompIdealBasis_apply (k : Type*) [CommRing k] {n m : ℕ} (A : SetDecomp n m)
    (B : { B : SetDecomp n m // EqualShaped A B }) :
    (setDecompIdealBasis k A B : MonoidAlgebra k (Equiv.Perm (Fin n))) = rowNabla k B.1 A := by
  suffices h : setDecompIdealBasis k A B = ⟨rowNabla k B.1 A, Submodule.subset_span ⟨B.1, rfl⟩⟩ from
    congrArg Subtype.val h
  rw [setDecompIdealBasis, Module.Basis.coe_mk]

/-- `I_{k₀}` decomposes as the sum of the left ideals `I_A` over all decompositions `A` of length
at most `k₀`. -/
theorem idealI_eq_iSup_setDecompIdeal (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ = ⨆ m ≤ k₀, ⨆ A : SetDecomp n m, setDecompIdeal k A := by
  refine le_antisymm ?_ ?_
  · rw [idealI_eq_span_setDecomp_le, Submodule.span_le]; rintro _ ⟨m, hm, A, B, rfl⟩
    exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm
      (Submodule.mem_iSup_of_mem A (Submodule.subset_span ⟨B, rfl⟩)))
  · refine iSup₂_le fun m hm ↦ iSup_le fun A ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨B, rfl⟩; exact rowNabla_mem_idealI_of_le hm A B

/-- Left action by `w` shifts block membership inversely: `(w • B).blockOf p = B.blockOf (w⁻¹ p)`.
-/
theorem blockOf_smul {n m : ℕ} (w : Equiv.Perm (Fin n)) (B : SetDecomp n m) (p : Fin n) :
    (w • B).blockOf p = B.blockOf (w⁻¹ p) := by
  rw [SetDecomp.blockOf_eq_iff, SetDecomp.blocks_smul, Finset.mem_image]
  exact ⟨w⁻¹ p, B.mem_blocks_blockOf (w⁻¹ p), by simp⟩

/-- The injective `S_n`-equivariant map `ψ_A : I_A → V_{k₀}^{⊗ n}` sending `∇_{B,A}` to the
monomial tensor encoding the block indices of `B`. -/
noncomputable def setDecompIdealToTensor (k : Type*) [CommRing k] {n k₀ m : ℕ} (hm : m ≤ k₀)
    (A : SetDecomp n m) : Representation.IntertwiningMap
      (leftMulRep (setDecompIdeal k A) (fun _ _ hb ↦ mul_mem_setDecompIdeal_left _ hb))
      (TauCeti.permTensorAction k k₀ n) where
  toLinearMap := (setDecompIdealBasis k A).constr k fun B ↦
    TauCeti.tensorPowerBasis k k₀ n (fun p ↦ Fin.castLE hm (B.1.blockOf p))
  isIntertwining' w := (setDecompIdealBasis k A).ext fun B ↦ by
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis]
    have hsmul : leftMulRep (setDecompIdeal k A)
        (fun _ _ hb ↦ mul_mem_setDecompIdeal_left _ hb) w (setDecompIdealBasis k A B) =
        setDecompIdealBasis k A ⟨w • B.1, (equalShaped_smul w).mpr B.2⟩ :=
      Subtype.ext (by simp [single_mul_rowNabla])
    rw [hsmul, Module.Basis.constr_basis, TauCeti.permTensorAction_tensorPowerBasis]
    congr 1; ext p; simp [blockOf_smul]

@[simp]
theorem setDecompIdealToTensor_apply_basis (k : Type*) [CommRing k] {n k₀ m : ℕ} (hm : m ≤ k₀)
    (A : SetDecomp n m) (B : { B : SetDecomp n m // EqualShaped A B }) :
    setDecompIdealToTensor k hm A (setDecompIdealBasis k A B) =
      TauCeti.tensorPowerBasis k k₀ n (fun p ↦ Fin.castLE hm (B.1.blockOf p)) := by
  change (setDecompIdealToTensor k hm A).toLinearMap (setDecompIdealBasis k A B) = _
  simp [setDecompIdealToTensor]

/-- The equivariant map `ψ_A : I_A → V_{k₀}^{⊗ n}` is injective. -/
theorem setDecompIdealToTensor_injective (k : Type*) [CommRing k] {n k₀ m : ℕ} (hm : m ≤ k₀)
    (A : SetDecomp n m) : Function.Injective (setDecompIdealToTensor k hm A) := by
  change Function.Injective (setDecompIdealToTensor k hm A).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro x hx
  have hinj : Function.Injective (fun B : { B : SetDecomp n m // EqualShaped A B } ↦
      fun p : Fin n ↦ Fin.castLE hm (B.1.blockOf p)) := fun B₁ B₂ hB ↦ by
    apply Subtype.ext; ext i p
    rw [← SetDecomp.blockOf_eq_iff, ← SetDecomp.blockOf_eq_iff,
      Fin.castLE_injective hm (congrFun hB p)]
  have hli := (TauCeti.tensorPowerBasis k k₀ n).linearIndependent.comp _ hinj
  have hlc : Finsupp.linearCombination k (fun B : { B : SetDecomp n m // EqualShaped A B } ↦
      TauCeti.tensorPowerBasis k k₀ n (fun p ↦ Fin.castLE hm (B.1.blockOf p)))
      ((setDecompIdealBasis k A).repr x) = 0 := by
    have hsum := congrArg (setDecompIdealToTensor k hm A).toLinearMap
      ((setDecompIdealBasis k A).linearCombination_repr x)
    rw [hx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hsum
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simpa [map_smul, setDecompIdealToTensor_apply_basis] using hsum
  exact (setDecompIdealBasis k A).repr.injective (by simp [(linearIndependent_iff.mp hli) _ hlc])

/-- The images `ψ_A(I_A)` jointly span `V_{k₀}^{⊗ n}`. -/
theorem iSup_range_setDecompIdealToTensor_eq_top (k : Type*) [CommRing k] (n k₀ : ℕ) :
    (⨆ (m : ℕ) (hm : m ≤ k₀) (A : SetDecomp n m),
        LinearMap.range (setDecompIdealToTensor k hm A).toLinearMap) = ⊤ := by
  classical
  rw [eq_top_iff, ← (TauCeti.tensorPowerBasis k k₀ n).span_eq, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  let A : SetDecomp n k₀ :=
    { blocks := fun j ↦ Finset.univ.filter fun p : Fin n ↦ f p = j
      pairwise_disjoint := fun i j hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpi hpj
        exact hij (hpi.symm.trans hpj)
      biUnion_eq_univ := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          iff_true]; exact ⟨f p, rfl⟩ }
  have hblk : ∀ p : Fin n, A.blockOf p = f p := fun p ↦
    A.blockOf_eq_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
  refine Submodule.mem_iSup_of_mem k₀ (Submodule.mem_iSup_of_mem le_rfl
    (Submodule.mem_iSup_of_mem A ⟨setDecompIdealBasis k A ⟨A, fun _ ↦ rfl⟩, ?_⟩))
  change setDecompIdealToTensor k le_rfl A (setDecompIdealBasis k A ⟨A, fun _ ↦ rfl⟩) = _
  rw [setDecompIdealToTensor_apply_basis]; congr 1; ext p; simp [hblk p]

/-- Theorem `thm.AnnVkn`: `J_{k₀}` equals the annihilator of the place-permutation
representation `V_{k₀}^{⊗ n}`. -/
theorem idealJ_eq_repAnn_permTensorAction (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ = repAnn (TauCeti.permTensorAction k k₀ n) := by
  let idx := Σ m : { m : ℕ // m ≤ k₀ }, SetDecomp n m.1
  let W : idx → Submodule k (⨂[k] _ : Fin n, Fin k₀ → k) :=
    fun p ↦ (setDecompIdealToTensor k p.1.2 p.2).range.toSubmodule
  have hWidx : ∀ p : idx, ∀ g : Equiv.Perm (Fin n),
      W p ≤ (W p).comap (TauCeti.permTensorAction k k₀ n g) :=
    fun p g ↦ (setDecompIdealToTensor k p.1.2 p.2).range.apply_mem_toSubmodule g
  have hTop : (⨆ p : idx, W p) = ⊤ := by
    rw [← iSup_range_setDecompIdealToTensor_eq_top k n k₀]
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun m ↦ iSup_le fun hm ↦ iSup_le fun A ↦ ?_)
    · exact le_trans (le_iSup (fun A ↦ (setDecompIdealToTensor k p.1.2 A).range.toSubmodule) p.2)
        (le_trans (le_iSup (fun h : p.1.1 ≤ k₀ ↦
          ⨆ A, (setDecompIdealToTensor k h A).range.toSubmodule) p.1.2)
          (le_iSup (fun m ↦ ⨆ (h : m ≤ k₀) (A : SetDecomp n m),
            (setDecompIdealToTensor k h A).range.toSubmodule) p.1.1))
    · exact le_iSup W ⟨⟨m, hm⟩, A⟩
  have hAnnV := repAnn_eq_iInf_of_iSup_eq_top (TauCeti.permTensorAction k k₀ n) W hWidx hTop
  have hPiece : ∀ p : idx,
      lAnn k (setDecompIdeal k p.2 : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) =
        repAnn ((TauCeti.permTensorAction k k₀ n).subrepresentation (W p) (hWidx p)) := fun p ↦ by
    dsimp only [W]
    rw [repAnn_eq_of_injective_intertwining (setDecompIdealToTensor k p.1.2 p.2)
      (setDecompIdealToTensor_injective k p.1.2 p.2), repAnn_leftMulRep_eq_lAnn]
  have hI : idealI k n k₀ = ⨆ p : idx, setDecompIdeal k p.2 := by
    rw [idealI_eq_iSup_setDecompIdeal]
    refine le_antisymm (iSup₂_le fun m hm ↦ iSup_le fun A ↦
      le_iSup (f := fun p : idx ↦ setDecompIdeal k p.2) ⟨⟨m, hm⟩, A⟩) (iSup_le fun p ↦ ?_)
    exact le_trans (le_iSup (setDecompIdeal k) p.2) (le_trans (le_iSup (fun _ : p.1.1 ≤ k₀ ↦
      ⨆ A : SetDecomp n p.1.1, setDecompIdeal k A) p.1.2)
      (le_iSup (fun m ↦ ⨆ (_ : m ≤ k₀) (A : SetDecomp n m), setDecompIdeal k A) p.1.1))
  rw [idealJ_eq_lAnn_idealI, hI, lAnn_iSup, hAnnV]; exact iInf_congr hPiece

private noncomputable def quotientEquivTwoSided (k : Type*) [CommRing k] {n : ℕ}
    (e : MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₗ[k] MonoidAlgebra k (Equiv.Perm (Fin n)))
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (J : TwoSidedIdeal (MonoidAlgebra k (Equiv.Perm (Fin n)))) (hIJ : ∀ x, x ∈ I ↔ e x ∈ J) :
    (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ I) ≃ₗ[k]
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ J.asIdeal) :=
  let f := Submodule.liftQ I ((Ideal.Quotient.mkₐ k J.asIdeal).toLinearMap.comp e.toLinearMap)
    fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact (hIJ x).mp hx
  LinearEquiv.ofBijective f
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
      obtain ⟨a, rfl⟩ := I.mkQ_surjective q; rw [LinearMap.mem_ker] at hq
      change Ideal.Quotient.mk J.asIdeal (e a) = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, ← hIJ] at hq
      exact (Submodule.Quotient.mk_eq_zero I).mpr hq,
    fun q ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨I.mkQ (e.symm a), by change Ideal.Quotient.mk J.asIdeal (e (e.symm a)) = _; simp⟩⟩

private lemma quotientEquivTwoSided_mk (k : Type*) [CommRing k] {n : ℕ}
    (e : MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₗ[k] MonoidAlgebra k (Equiv.Perm (Fin n)))
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (J : TwoSidedIdeal (MonoidAlgebra k (Equiv.Perm (Fin n)))) (hIJ : ∀ x, x ∈ I ↔ e x ∈ J)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    quotientEquivTwoSided k e I J hIJ (Submodule.Quotient.mk a) =
      Ideal.Quotient.mk J.asIdeal (e a) := (rfl)

/-- The two-sided ideal `idealJTwoSided k n k₀` equals the kernel of `permTensorActionAlgHom`. -/
theorem asIdeal_idealJTwoSided_eq_ker_permTensorAction (k : Type*) [CommRing k] (n k₀ : ℕ) :
    (idealJTwoSided k n k₀).asIdeal =
      RingHom.ker (TauCeti.permTensorActionAlgHom k k₀ n :
        MonoidAlgebra k (Equiv.Perm (Fin n)) →+* Module.End k (⨂[k] _ : Fin n, Fin k₀ → k)) := by
  ext x; rw [TwoSidedIdeal.mem_asIdeal, mem_idealJTwoSided, RingHom.mem_ker,
    idealJ_eq_repAnn_permTensorAction, mem_repAnn]
  simp [TauCeti.permTensorActionAlgHom_def, LinearMap.ext_iff]

/-- Corollary `cor.actonVkn` (algebra isomorphism): `k[S_n] ⧸ J_{k₀}` is isomorphic as a
`k`-algebra to the image of `k[S_n]` in `End_k(V_{k₀}^{⊗ n})`. -/
noncomputable def permTensorActionQuotientAlgEquiv (k : Type*) [CommRing k] (n k₀ : ℕ) :
    (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ (idealJTwoSided k n k₀).asIdeal) ≃ₐ[k]
      (TauCeti.permTensorActionAlgHom k k₀ n).range :=
  (Ideal.quotientEquivAlgOfEq k (asIdeal_idealJTwoSided_eq_ker_permTensorAction k n k₀)).trans
    (Ideal.quotientKerEquivRange (TauCeti.permTensorActionAlgHom k k₀ n))

@[simp]
theorem permTensorActionQuotientAlgEquiv_mk (k : Type*) [CommRing k] (n k₀ : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    (permTensorActionQuotientAlgEquiv k n k₀
      (Ideal.Quotient.mk (idealJTwoSided k n k₀).asIdeal a) :
        Module.End k (⨂[k] _ : Fin n, Fin k₀ → k)) =
      TauCeti.permTensorActionAlgHom k k₀ n a := (rfl)

private noncomputable def permTensorActionRangeBasisOf (k : Type*) [CommRing k] (n k₀ : ℕ)
    (S : Finset (Equiv.Perm (Fin n)))
    (b : Module.Basis { w : Equiv.Perm (Fin n) // w ∈ S } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealJ k n k₀)) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ S } k
      (TauCeti.permTensorActionAlgHom k k₀ n).range :=
  b.map <| (quotientEquivTwoSided k (LinearEquiv.refl k _) (idealJ k n k₀)
    (idealJTwoSided k n k₀) (fun _ ↦ mem_idealJTwoSided.symm)).trans
    (permTensorActionQuotientAlgEquiv k n k₀).toLinearEquiv

/-- Corollary `cor.actonVkn` (first basis): the image of `k[S_n]` in `End_k(V_{k₀}^{⊗ n})` is a
free `k`-module with basis `(ρ_{k₀}(w))_{w ∈ Av_n(k₀ + 1)}`. -/
noncomputable def permTensorActionRangeBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } k
      (TauCeti.permTensorActionAlgHom k k₀ n).range :=
  permTensorActionRangeBasisOf k n k₀ (avInc n (k₀ + 1)) (quotientIdealJBasis k n k₀)

@[simp]
theorem coe_permTensorActionRangeBasis_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) }) :
    (permTensorActionRangeBasis k n k₀ w : Module.End k (⨂[k] _ : Fin n, Fin k₀ → k)) =
      TauCeti.permTensorActionAlgHom k k₀ n (MonoidAlgebra.single w.1 (1 : k)) := by
  simp only [permTensorActionRangeBasis, permTensorActionRangeBasisOf, Module.Basis.map_apply,
    LinearEquiv.trans_apply, quotientIdealJBasis_apply, Submodule.mkQ_apply,
    AlgEquiv.toLinearEquiv_apply]; rfl

/-- Corollary `cor.actonVkn` (twin basis): the image of `k[S_n]` in `End_k(V_{k₀}^{⊗ n})` is a
free `k`-module with basis `(ρ_{k₀}(w))_{w ∈ Av'_n(k₀ + 1)}`. -/
noncomputable def permTensorActionRangeBasisTwin (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ avDec n (k₀ + 1) } k
      (TauCeti.permTensorActionAlgHom k k₀ n).range :=
  permTensorActionRangeBasisOf k n k₀ (avDec n (k₀ + 1)) (quotientIdealJBasisTwin k n k₀)

@[simp]
theorem coe_permTensorActionRangeBasisTwin_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (w : { w : Equiv.Perm (Fin n) // w ∈ avDec n (k₀ + 1) }) :
    (permTensorActionRangeBasisTwin k n k₀ w : Module.End k (⨂[k] _ : Fin n, Fin k₀ → k)) =
      TauCeti.permTensorActionAlgHom k k₀ n (MonoidAlgebra.single w.1 (1 : k)) := by
  simp only [permTensorActionRangeBasisTwin, permTensorActionRangeBasisOf, Module.Basis.map_apply,
    LinearEquiv.trans_apply, quotientIdealJBasisTwin_apply, Submodule.mkQ_apply,
    AlgEquiv.toLinearEquiv_apply]; rfl

private lemma charTwist_sign_eq_signTwist {k : Type*} [CommRing k] {n : ℕ}
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    MonoidAlgebra.charTwist (TauCeti.signLinearCharacter k (Fin n)) a =
      TauCeti.signTwist k (Fin n) a := by
  ext w; rw [MonoidAlgebra.coeff_charTwist, TauCeti.coeff_signTwist,
    TauCeti.coe_signLinearCharacter_apply]

/-- Sign-twist annihilator law (`eq.harterich.AnnMsign`): twisting a representation of `S_n` by
the sign character transforms its annihilator via `TauCeti.signTwist`. -/
theorem repAnn_charTwist_signLinearCharacter (k : Type*) [CommRing k] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module k M] (ρ : Representation k (Equiv.Perm (Fin n)) M) :
    repAnn (Representation.charTwist (TauCeti.signLinearCharacter k (Fin n)) ρ) =
      Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (repAnn ρ) := by
  ext a; rw [mem_repAnn, Submodule.mem_map]; constructor
  · intro ha
    refine ⟨TauCeti.signTwist k (Fin n) a, mem_repAnn.mpr fun v ↦ ?_,
      TauCeti.signTwist_signTwist a⟩
    have hact := ha v; rw [Representation.asAlgebraHom_charTwist, AlgHom.comp_apply] at hact
    simpa [charTwist_sign_eq_signTwist] using hact
  · rintro ⟨b, hb, rfl⟩ v
    rw [Representation.asAlgebraHom_charTwist, AlgHom.comp_apply]
    change ρ.asAlgebraHom (MonoidAlgebra.charTwist (TauCeti.signLinearCharacter k (Fin n))
      (TauCeti.signTwist k (Fin n) b)) v = 0
    rw [charTwist_sign_eq_signTwist, TauCeti.signTwist_signTwist]; exact mem_repAnn.mp hb v

end PlaceActionAnnihilator

section DiagonalActionAndTupleNabla

/-- The diagonal action of `S_n` on `N_n^{⊗ k₀} = (Fin n → k)^{⊗ k₀}` (action on entries). -/
noncomputable def diagTensorAction (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Representation k (Equiv.Perm (Fin n)) (⨂[k] _ : Fin k₀, Fin n → k) where
  toFun σ := PiTensorProduct.map fun _ : Fin k₀ ↦
    (LinearEquiv.funCongrLeft k k (σ⁻¹ : Equiv.Perm (Fin n))).toLinearMap
  map_one' := by apply PiTensorProduct.ext; ext v; simp
  map_mul' σ τ := by
    apply PiTensorProduct.ext; ext v
    change PiTensorProduct.map _ (PiTensorProduct.tprod k v) =
      PiTensorProduct.map _ (PiTensorProduct.map _ (PiTensorProduct.tprod k v))
    simp only [PiTensorProduct.map_tprod, LinearEquiv.coe_toLinearMap,
      LinearEquiv.funCongrLeft_apply, mul_inv_rev]; rfl

theorem diagTensorAction_def (k : Type*) [CommRing k] (n k₀ : ℕ) (σ : Equiv.Perm (Fin n)) :
    diagTensorAction k n k₀ σ = PiTensorProduct.map fun _ : Fin k₀ ↦
      (LinearEquiv.funCongrLeft k k (σ⁻¹ : Equiv.Perm (Fin n))).toLinearMap := (rfl)

@[simp]
theorem diagTensorAction_apply (k : Type*) [CommRing k] (n k₀ : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ⨂[k] _ : Fin k₀, Fin n → k) :
    diagTensorAction k n k₀ σ x = PiTensorProduct.map (fun _ : Fin k₀ ↦
      (LinearEquiv.funCongrLeft k k (σ⁻¹ : Equiv.Perm (Fin n))).toLinearMap) x := (rfl)

/-- `σ ∈ S_n` acts diagonally on a monomial basis vector `e_a` of `N_n^{⊗ k₀}` as `e_{σ ∘ a}`. -/
theorem diagTensorAction_tensorPowerBasis (k : Type*) [CommRing k] {n k₀ : ℕ}
    (σ : Equiv.Perm (Fin n)) (a : Fin k₀ → Fin n) :
    diagTensorAction k n k₀ σ (TauCeti.tensorPowerBasis k n k₀ a) =
      TauCeti.tensorPowerBasis k n k₀ (fun i ↦ σ (a i)) := by
  rw [TauCeti.tensorPowerBasis_apply, TauCeti.tensorPowerBasis_apply, diagTensorAction_apply,
    PiTensorProduct.map_tprod]
  congr 1; ext i j
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.Perm.coe_inv]
  by_cases h : j = σ (a i)
  · subst h; simp
  · have h' : σ.symm j ≠ a i := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]

/-- The `k`-algebra homomorphism `k[S_n] →ₐ[k] End_k(N_n^{⊗ k₀})` induced by `diagTensorAction`. -/
noncomputable def diagTensorActionAlgHom (k : Type*) [CommRing k] (n k₀ : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k] Module.End k (⨂[k] _ : Fin k₀, Fin n → k) :=
  (diagTensorAction k n k₀).asAlgebraHom

theorem diagTensorActionAlgHom_def (k : Type*) [CommRing k] (n k₀ : ℕ) :
    diagTensorActionAlgHom k n k₀ = (diagTensorAction k n k₀).asAlgebraHom := (rfl)

theorem diagTensorActionAlgHom_single_tensorPowerBasis (k : Type*) [CommRing k] {n k₀ : ℕ}
    (σ : Equiv.Perm (Fin n)) (r : k) (a : Fin k₀ → Fin n) :
    diagTensorActionAlgHom k n k₀ (MonoidAlgebra.single σ r)
        (TauCeti.tensorPowerBasis k n k₀ a) =
      r • TauCeti.tensorPowerBasis k n k₀ (fun i ↦ σ (a i)) := by
  rw [diagTensorActionAlgHom_def, Representation.asAlgebraHom_single, LinearMap.smul_apply,
    diagTensorAction_tensorPowerBasis]

theorem diagTensorActionAlgHom_apply_tensorPowerBasis (k : Type*) [CommRing k] {n k₀ : ℕ}
    (x : MonoidAlgebra k (Equiv.Perm (Fin n))) (a : Fin k₀ → Fin n) :
    diagTensorActionAlgHom k n k₀ x (TauCeti.tensorPowerBasis k n k₀ a) =
      ∑ σ : Equiv.Perm (Fin n),
        x.coeff σ • TauCeti.tensorPowerBasis k n k₀ (fun i ↦ σ (a i)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  | single σ r =>
    rw [diagTensorActionAlgHom_single_tensorPowerBasis, Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ σ) hnot

/-- The `ℤ`-indexed extension of `I_m`, defined as `⊥` for `m < 0`. -/
noncomputable def idealIInt (k : Type*) [CommRing k] (n : ℕ) (m : ℤ) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) := if 0 ≤ m then idealI k n m.toNat else ⊥

/-- The `ℤ`-indexed extension of `J_m`, defined as `⊤ = k[S_n]` for `m < 0`. -/
noncomputable def idealJInt (k : Type*) [CommRing k] (n : ℕ) (m : ℤ) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) := if 0 ≤ m then idealJ k n m.toNat else ⊤

/-- The `ℤ`-indexed extension of `Av_n(m)`, defined as `∅` for `m < 0`. -/
noncomputable def avIncInt (n : ℕ) (m : ℤ) : Finset (Equiv.Perm (Fin n)) :=
  if 0 ≤ m then avInc n m.toNat else ∅

/-- The `ℤ`-indexed extension of `Av'_n(m)`, defined as `∅` for `m < 0`. -/
noncomputable def avDecInt (n : ℕ) (m : ℤ) : Finset (Equiv.Perm (Fin n)) :=
  if 0 ≤ m then avDec n m.toNat else ∅

theorem idealI_int_ofNat (k : Type*) [CommRing k] (n m : ℕ) :
    idealIInt k n (m : ℤ) = idealI k n m := by simp [idealIInt]

theorem idealI_int_of_neg (k : Type*) [CommRing k] (n : ℕ) {m : ℤ} (hm : m < 0) :
    idealIInt k n m = ⊥ := by simp [idealIInt, not_le.mpr hm]

theorem idealJ_int_ofNat (k : Type*) [CommRing k] (n m : ℕ) :
    idealJInt k n (m : ℤ) = idealJ k n m := by simp [idealJInt]

theorem idealJ_int_of_neg (k : Type*) [CommRing k] (n : ℕ) {m : ℤ} (hm : m < 0) :
    idealJInt k n m = ⊤ := by simp [idealJInt, not_le.mpr hm]

theorem avInc_int_ofNat (n m : ℕ) : avIncInt n (m : ℤ) = avInc n m := by simp [avIncInt]

theorem avInc_int_of_neg (n : ℕ) {m : ℤ} (hm : m < 0) : avIncInt n m = ∅ := by
  simp [avIncInt, not_le.mpr hm]

theorem avDec_int_ofNat (n m : ℕ) : avDecInt n (m : ℤ) = avDec n m := by simp [avDecInt]

theorem avDec_int_of_neg (n : ℕ) {m : ℤ} (hm : m < 0) : avDecInt n m = ∅ := by
  simp [avDecInt, not_le.mpr hm]

theorem mul_mem_idealI_int_left {k : Type*} [CommRing k] {n : ℕ} {m : ℤ}
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) {x : MonoidAlgebra k (Equiv.Perm (Fin n))}
    (hx : x ∈ idealIInt k n m) : a * x ∈ idealIInt k n m := by
  by_cases hm : 0 ≤ m
  · simp only [idealIInt, hm, ↓reduceIte] at hx ⊢; exact mul_mem_idealI_left a hx
  · simp only [idealIInt, hm, ↓reduceIte, Submodule.mem_bot] at hx ⊢; simp [hx]

theorem mul_mem_idealI_int_right {k : Type*} [CommRing k] {n : ℕ} {m : ℤ}
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} (b : MonoidAlgebra k (Equiv.Perm (Fin n)))
    (hx : x ∈ idealIInt k n m) : x * b ∈ idealIInt k n m := by
  by_cases hm : 0 ≤ m
  · simp only [idealIInt, hm, ↓reduceIte] at hx ⊢; exact mul_mem_idealI_right b hx
  · simp only [idealIInt, hm, ↓reduceIte, Submodule.mem_bot] at hx ⊢; simp [hx]

theorem idealI_int_eq_lAnn_idealJ_int (k : Type*) [CommRing k] (n : ℕ) (m : ℤ) :
    idealIInt k n m = lAnn k (idealJInt k n m : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  by_cases hm : 0 ≤ m
  · simp only [idealIInt, idealJInt, hm, ↓reduceIte]; exact idealI_eq_lAnn_idealJ k n m.toNat
  · rw [idealI_int_of_neg k n (not_le.mp hm), idealJ_int_of_neg k n (not_le.mp hm)]
    ext a; simp only [Submodule.mem_bot, mem_lAnn, Submodule.top_coe, Set.mem_univ, forall_const]
    exact ⟨fun ha _ ↦ by simp [ha], fun h ↦ by simpa using h 1⟩

/-- The two-sided ideal `T_sign(I_m)` of `k[S_n]` for `m : ℤ`. -/
noncomputable def signTwistIdealIIntTwoSided (k : Type*) [CommRing k] (n : ℕ) (m : ℤ) :
    TwoSidedIdeal (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  TwoSidedIdeal.mk' (Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealIInt k n m))
    (Submodule.zero_mem _) (fun ha hb ↦ Submodule.add_mem _ ha hb) (fun ha ↦ Submodule.neg_mem _ ha)
    (fun {a _} hb ↦ by
      rcases Submodule.mem_map.mp hb with ⟨y, hy, rfl⟩
      exact Submodule.mem_map.mpr ⟨TauCeti.signTwist k (Fin n) a * y,
        mul_mem_idealI_int_left _ hy, by simp⟩)
    (fun {_ b} ha ↦ by
      rcases Submodule.mem_map.mp ha with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨x * TauCeti.signTwist k (Fin n) b,
        mul_mem_idealI_int_right _ hx, by simp⟩)

@[simp]
theorem mem_signTwistIdealI_intTwoSided {k : Type*} [CommRing k] {n : ℕ} {m : ℤ}
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} :
    x ∈ signTwistIdealIIntTwoSided k n m ↔
      x ∈ Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealIInt k n m) := by
  rw [signTwistIdealIIntTwoSided, TwoSidedIdeal.mem_mk', SetLike.mem_coe]

/-- The tuple rook sum `∇_{b, a} = ∑_{w ∈ S_n, w ∘ a = b} w` in `k[S_n]`. -/
noncomputable def tupleNabla (k : Type*) [Semiring k] {n k₀ : ℕ} (b a : Fin k₀ → Fin n) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ (fun i ↦ w (a i)) = b),
    MonoidAlgebra.single w (1 : k)

theorem tupleNabla_def (k : Type*) [Semiring k] {n k₀ : ℕ} (b a : Fin k₀ → Fin n) :
    tupleNabla k b a = ∑ w ∈ Finset.univ.filter
      (fun w : Equiv.Perm (Fin n) ↦ (fun i ↦ w (a i)) = b),
      MonoidAlgebra.single w (1 : k) := (rfl)

@[simp]
theorem coeff_tupleNabla (k : Type*) [Semiring k] {n k₀ : ℕ} (b a : Fin k₀ → Fin n)
    (w : Equiv.Perm (Fin n)) :
    (tupleNabla k b a).coeff w = if (fun i ↦ w (a i)) = b then 1 else 0 := by
  classical
  rw [tupleNabla_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter,
    Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · simp [MonoidAlgebra.coeff_single]
  · intro u _ hu; simp [MonoidAlgebra.coeff_single, hu]

/-- Identity (`eq.Nabba.0`): `∇_{b, a} = 0` unless `b` lies in the `S_n`-orbit of `a`. -/
theorem tupleNabla_eq_zero_of_not_exists_perm (k : Type*) [Semiring k] {n k₀ : ℕ}
    {b a : Fin k₀ → Fin n} (h : ¬ ∃ w : Equiv.Perm (Fin n), (fun i ↦ w (a i)) = b) :
    tupleNabla k b a = 0 := by
  ext w; simp [show (fun i ↦ w (a i)) ≠ b from fun hw ↦ h ⟨w, hw⟩]

/-- Left multiplication on tuple rook sums: `u * ∇_{b, a} = ∇_{u ∘ b, a}`. -/
theorem single_mul_tupleNabla {k : Type*} [Semiring k] {n k₀ : ℕ} (u : Equiv.Perm (Fin n))
    (b a : Fin k₀ → Fin n) :
    MonoidAlgebra.single u (1 : k) * tupleNabla k b a = tupleNabla k (fun i ↦ u (b i)) a := by
  ext w; rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_tupleNabla, coeff_tupleNabla]
  simp only [show (fun i ↦ (u⁻¹ * w) (a i)) = b ↔ (fun i ↦ w (a i)) = fun i ↦ u (b i) by
    simp [funext_iff, Equiv.Perm.coe_mul, Equiv.eq_symm_apply, eq_comm]]

/-- Lemma `lem.AnnNnk.1`: `∇_{a, a} = T_sign(∇_{[n] \ {a_1, ..., a_{k₀}}}^-)`. -/
theorem tupleNabla_self_eq_signTwist_antisymmetrizerOn (k : Type*) [CommRing k] {n k₀ : ℕ}
    (a : Fin k₀ → Fin n) : tupleNabla k a a = TauCeti.signTwist k (Fin n)
      (TauCeti.antisymmetrizerOn k (Finset.image a Finset.univ)ᶜ) := by
  ext w; rw [coeff_tupleNabla, TauCeti.coeff_signTwist, TauCeti.antisymmetrizerOn_coeff]
  have hfix : (∀ j ∉ (Finset.image a Finset.univ)ᶜ, w j = j) ↔ (fun i ↦ w (a i)) = a := by
    simp only [Finset.mem_compl, not_not, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, funext_iff]
  simp only [hfix]; split_ifs with h
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · simp

private lemma map_signTwist_mul {k : Type*} [CommRing k] {n : ℕ}
    (P Q : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (P * Q) =
      Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap P *
        Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap Q := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro p hp q hq
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, map_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hp) (Submodule.mem_map_of_mem hq)
  · rw [Submodule.mul_le]; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, ← map_mul]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hp hq)

private lemma map_signTwist_top (k : Type*) [CommRing k] (n : ℕ) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ ⟨TauCeti.signTwist k (Fin n) x, trivial, TauCeti.signTwist_signTwist x⟩

/-- Lemma `lem.AnnNnk.2`: under `0 < n ∨ k₀ = 0`, `T_sign(J_{n - k₀ - 1}) = A · span {∇_{a, a}}`.
-/
theorem signTwist_idealJ_int_eq (k : Type*) [CommRing k] {n k₀ : ℕ} (hnk : 0 < n ∨ k₀ = 0) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (idealJInt k n ((n : ℤ) - k₀ - 1)) =
      (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) *
        Submodule.span k { x | ∃ a : Fin k₀ → Fin n, x = tupleNabla k a a } := by
  by_cases hkn : k₀ < n
  · have hsucc : n - k₀ - 1 + 1 = n - k₀ := by omega
    have hm_eq : (n : ℤ) - k₀ - 1 = ((n - k₀ - 1 : ℕ) : ℤ) := by omega
    rw [hm_eq, idealJ_int_ofNat]
    let S_tup : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
      Submodule.span k { x | ∃ a : Fin k₀ → Fin n, x = tupleNabla k a a }
    refine le_antisymm ?_ ?_
    · rw [idealJ_eq_top_mul_span, map_signTwist_mul, map_signTwist_top]
      refine Submodule.mul_le.mpr fun _ _ y hy ↦ Submodule.mul_mem_mul trivial ?_
      rcases Submodule.mem_map.mp hy with ⟨z, hz, rfl⟩
      have hsub : Submodule.span k { x | ∃ U : Finset (Fin n), U.card = n - k₀ - 1 + 1 ∧
          x = TauCeti.antisymmetrizerOn k U } ≤
          Submodule.comap (TauCeti.signTwist k (Fin n)).toLinearMap S_tup := by
        rw [Submodule.span_le]; rintro _ ⟨U, hU, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, AlgEquiv.toLinearMap_apply]
        have hUc : Uᶜ.card = k₀ := by rw [Finset.card_compl, Fintype.card_fin, hU, hsucc]; omega
        let e : Fin k₀ ≃ { x : Fin n // x ∈ Uᶜ } :=
          Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hUc])
        let a : Fin k₀ → Fin n := fun i ↦ (e i).1
        have himg : (Finset.image a Finset.univ)ᶜ = U := by
          rw [← compl_compl U]; congr 1; ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, a]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
        rw [← himg, ← tupleNabla_self_eq_signTwist_antisymmetrizerOn]
        exact Submodule.subset_span ⟨a, rfl⟩
      exact hsub hz
    · rw [idealJ_eq_top_mul_span_gt, map_signTwist_mul, map_signTwist_top]
      refine Submodule.mul_le.mpr fun _ _ y hy ↦ Submodule.mul_mem_mul trivial ?_
      have hsub : S_tup ≤ Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
          (Submodule.span k { x | ∃ U : Finset (Fin n), n - k₀ - 1 < U.card ∧
            x = TauCeti.antisymmetrizerOn k U }) := by
        rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_map]
        let U : Finset (Fin n) := (Finset.image a Finset.univ)ᶜ
        have hUcard : n - k₀ - 1 < U.card := by
          have hle := (Finset.card_image_le (f := a)).trans
            (by simp : (Finset.univ : Finset (Fin k₀)).card ≤ k₀)
          have hUc : U.card = n - (Finset.image a Finset.univ).card := by
            simp [U, Finset.card_compl]
          omega
        exact ⟨TauCeti.antisymmetrizerOn k U, Submodule.subset_span ⟨U, hUcard, rfl⟩,
          (tupleNabla_self_eq_signTwist_antisymmetrizerOn k a).symm⟩
      exact hsub hy
  · have hnk₀ : n ≤ k₀ := not_lt.mp hkn
    rw [idealJ_int_of_neg k n (by omega), map_signTwist_top]; symm; rw [eq_top_iff]; intro x _
    have h1 : (1 : MonoidAlgebra k (Equiv.Perm (Fin n))) ∈
        Submodule.span k { x | ∃ a : Fin k₀ → Fin n, x = tupleNabla k a a } := by
      rcases hnk with hn | hk0
      · let a₀ : Fin k₀ → Fin n := fun i ↦
          if hi : (i : ℕ) < n then ⟨i, hi⟩ else ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        have hsurj : Function.Surjective a₀ := fun j ↦
          ⟨⟨j.1, lt_of_lt_of_le j.isLt hnk₀⟩, by simp [a₀, j.isLt]⟩
        have hnab : tupleNabla k a₀ a₀ = 1 := by
          ext w; rw [coeff_tupleNabla, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          have heq : (fun i ↦ w (a₀ i)) = a₀ ↔ w = 1 :=
            ⟨fun h ↦ DFunLike.ext _ _ fun j ↦ by obtain ⟨i, rfl⟩ := hsurj j; exact congrFun h i,
              by rintro rfl; rfl⟩
          simp [heq, eq_comm]
        exact hnab ▸ Submodule.subset_span ⟨a₀, rfl⟩
      · subst hk0; have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk₀; subst hn0
        have hnab : tupleNabla k (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 = 1 := by
          apply MonoidAlgebra.ext; refine DFunLike.ext _ _ fun w ↦ ?_
          have hw : w = 1 := Equiv.ext fun j ↦ Fin.elim0 j
          subst hw; simp [MonoidAlgebra.one_def]
        exact hnab ▸ Submodule.subset_span ⟨Fin.elim0, rfl⟩
    simpa using Submodule.mul_mem_mul (show x ∈ (⊤ : Submodule k _) from trivial) h1

private lemma map_signTwist_lAnn {k : Type*} [CommRing k] {n : ℕ}
    (B : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (lAnn k (B : Set (MonoidAlgebra k (Equiv.Perm (Fin n))))) =
      lAnn k (Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap B :
        Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  ext a; rw [Submodule.mem_map, mem_lAnn]; constructor
  · rintro ⟨x, hx, rfl⟩ y hy; rcases Submodule.mem_map.mp hy with ⟨b, hb, rfl⟩
    rw [AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, ← map_mul,
      mem_lAnn.mp hx b hb, map_zero]
  · intro ha; refine ⟨TauCeti.signTwist k (Fin n) a, mem_lAnn.mpr fun b hb ↦ ?_,
      TauCeti.signTwist_signTwist a⟩
    have hmap := congrArg (TauCeti.signTwist k (Fin n))
      (ha (TauCeti.signTwist k (Fin n) b) (Submodule.mem_map_of_mem hb))
    simpa [map_mul, TauCeti.signTwist_signTwist] using hmap

private noncomputable def tupleActionMap (k : Type*) [CommRing k] {n k₀ : ℕ}
    (a : Fin k₀ → Fin n) :
    (⨂[k] _ : Fin k₀, Fin n → k) →ₗ[k] MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  (TauCeti.tensorPowerBasis k n k₀).constr k fun c ↦ tupleNabla k c a

private lemma tupleActionMap_apply_basis (k : Type*) [CommRing k] {n k₀ : ℕ}
    (a c : Fin k₀ → Fin n) :
    tupleActionMap k a (TauCeti.tensorPowerBasis k n k₀ c) = tupleNabla k c a := by
  rw [tupleActionMap, Module.Basis.constr_basis]

private noncomputable def tupleActionIntertwining (k : Type*) [CommRing k] {n k₀ : ℕ}
    (a : Fin k₀ → Fin n) : Representation.IntertwiningMap (diagTensorAction k n k₀)
      (leftMulRep (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
        (fun _ _ _ ↦ trivial)) where
  toLinearMap := (tupleActionMap k a).codRestrict ⊤ (fun _ ↦ trivial)
  isIntertwining' w := (TauCeti.tensorPowerBasis k n k₀).ext fun c ↦ Subtype.ext <| by
    change tupleActionMap k a (diagTensorAction k n k₀ w (TauCeti.tensorPowerBasis k n k₀ c)) =
      MonoidAlgebra.single w (1 : k) * tupleActionMap k a (TauCeti.tensorPowerBasis k n k₀ c)
    rw [diagTensorAction_tensorPowerBasis, tupleActionMap_apply_basis,
      tupleActionMap_apply_basis, single_mul_tupleNabla]

private lemma tupleActionIntertwining_asAlgebraHom (k : Type*) [CommRing k] {n k₀ : ℕ}
    (a : Fin k₀ → Fin n) (x : MonoidAlgebra k (Equiv.Perm (Fin n)))
    (v : ⨂[k] _ : Fin k₀, Fin n → k) :
    (tupleActionMap k a) (diagTensorActionAlgHom k n k₀ x v) = x * tupleActionMap k a v := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
  | single w r =>
    have hw := congrArg Subtype.val (congr($((tupleActionIntertwining k a).isIntertwining' w) v))
    change tupleActionMap k a (diagTensorAction k n k₀ w v) =
      MonoidAlgebra.single w (1 : k) * tupleActionMap k a v at hw
    rw [diagTensorActionAlgHom_def, Representation.asAlgebraHom_single, LinearMap.smul_apply,
      map_smul, hw, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma orbit_cyclic_equiv (k : Type*) [CommRing k] {n k₀ : ℕ} (a : Fin k₀ → Fin n) :
    let V_a := LinearMap.range
      ((diagTensorActionAlgHom k n k₀).toLinearMap.flip (TauCeti.tensorPowerBasis k n k₀ a))
    let I_a := LinearMap.range (LinearMap.mulRight k (tupleNabla k a a))
    have hVa : ∀ w : Equiv.Perm (Fin n), V_a ≤ V_a.comap (diagTensorAction k n k₀ w) := by
      rintro w _ ⟨x, rfl⟩
      exact ⟨MonoidAlgebra.single w (1 : k) * x, by simp [diagTensorActionAlgHom_def, map_mul]⟩
    have hIa : ∀ c b, b ∈ I_a → c * b ∈ I_a := by
      rintro c _ ⟨x, rfl⟩; exact ⟨c * x, by simp [mul_assoc]⟩
    repAnn ((diagTensorAction k n k₀).subrepresentation V_a hVa) = repAnn (leftMulRep I_a hIa) := by
  intro V_a I_a hVa hIa
  let φ : Representation.IntertwiningMap ((diagTensorAction k n k₀).subrepresentation V_a hVa)
      (leftMulRep I_a hIa) :=
    { toLinearMap := ((tupleActionMap k a).comp V_a.subtype).codRestrict I_a fun ⟨_, hy⟩ ↦ by
        rcases hy with ⟨x, rfl⟩
        exact ⟨x, by
          change x * tupleNabla k a a = tupleActionMap k a _
          dsimp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype]
          rw [tupleActionIntertwining_asAlgebraHom, tupleActionMap_apply_basis]⟩
      isIntertwining' := fun w ↦ LinearMap.ext fun ⟨y, _⟩ ↦ by
        have hw := congrArg Subtype.val
          (LinearMap.congr_fun ((tupleActionIntertwining k a).isIntertwining' w) y)
        exact Subtype.ext hw }
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · change Function.Injective φ.toLinearMap
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨y, x, rfl⟩ hker
      have h0 : tupleActionMap k a
          (diagTensorActionAlgHom k n k₀ x (TauCeti.tensorPowerBasis k n k₀ a)) = 0 :=
        congrArg Subtype.val hker
      apply Subtype.ext
      dsimp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, ZeroMemClass.coe_zero] at h0 ⊢
      let z := diagTensorActionAlgHom k n k₀ x (TauCeti.tensorPowerBasis k n k₀ a)
      let coeff := (TauCeti.tensorPowerBasis k n k₀).repr z
      have hzero : ∀ c : Fin k₀ → Fin n, coeff c = 0 := fun c ↦ by
        by_cases h : ∃ u : Equiv.Perm (Fin n), (fun i ↦ u (a i)) = c
        · rcases h with ⟨u, rfl⟩
          have hcu := congrArg (fun m : MonoidAlgebra k (Equiv.Perm (Fin n)) ↦ m.coeff u) h0
          have hexp : z = ∑ c : Fin k₀ → Fin n, coeff c • TauCeti.tensorPowerBasis k n k₀ c := by
            simpa [coeff] using ((TauCeti.tensorPowerBasis k n k₀).sum_repr z).symm
          change (tupleActionMap k a z).coeff u = 0 at hcu
          rw [hexp, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcu
          simp only [map_smul, tupleActionMap_apply_basis, MonoidAlgebra.coeff_smul_apply,
            smul_eq_mul, coeff_tupleNabla] at hcu
          rw [Finset.sum_eq_single (fun i ↦ u (a i))] at hcu
          · simpa using hcu
          · intro c' _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · dsimp [coeff, z]; rw [diagTensorActionAlgHom_apply_tensorPowerBasis, map_sum,
            Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun u _ ↦ by
            rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
            simp [show (fun i ↦ u (a i)) ≠ c from fun he ↦ h ⟨u, he⟩]
      change z = 0; rw [← (TauCeti.tensorPowerBasis k n k₀).sum_repr z]
      exact Finset.sum_eq_zero fun c _ ↦ by rw [show coeff c = 0 from hzero c, zero_smul]
    · rintro ⟨_, x, rfl⟩
      refine ⟨⟨diagTensorActionAlgHom k n k₀ x (TauCeti.tensorPowerBasis k n k₀ a), x, rfl⟩,
        Subtype.ext ?_⟩
      change tupleActionMap k a (diagTensorActionAlgHom k n k₀ x
        (TauCeti.tensorPowerBasis k n k₀ a)) = x * tupleNabla k a a
      rw [tupleActionIntertwining_asAlgebraHom, tupleActionMap_apply_basis]
  exact repAnn_eq_of_equiv (φ.ofBijective hbij)

/-- Theorem `thm.AnnNnk`: under `0 < n ∨ k₀ = 0`, `T_sign(I_{n - k₀ - 1})` equals the annihilator
of the diagonal representation `N_n^{⊗ k₀}`. -/
theorem signTwist_idealI_int_eq_repAnn_diagTensorAction (k : Type*) [CommRing k] {n k₀ : ℕ}
    (hnk : 0 < n ∨ k₀ = 0) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealIInt k n ((n : ℤ) - k₀ - 1)) =
      repAnn (diagTensorAction k n k₀) := by
  rw [idealI_int_eq_lAnn_idealJ_int, map_signTwist_lAnn, signTwist_idealJ_int_eq k hnk]
  let I_a : (Fin k₀ → Fin n) → Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
    fun a ↦ LinearMap.range (LinearMap.mulRight k (tupleNabla k a a))
  have hIa : ∀ a (c b : MonoidAlgebra k (Equiv.Perm (Fin n))), b ∈ I_a a → c * b ∈ I_a a := by
    rintro a c _ ⟨x, rfl⟩; exact ⟨c * x, by simp [mul_assoc]⟩
  have hJ : (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) *
      Submodule.span k { x | ∃ a : Fin k₀ → Fin n, x = tupleNabla k a a } =
      ⨆ a : Fin k₀ → Fin n, I_a a := by
    refine le_antisymm ?_ (iSup_le fun a _ ⟨x, hx⟩ ↦ hx ▸
      Submodule.mul_mem_mul trivial (Submodule.subset_span ⟨a, rfl⟩))
    rw [Submodule.mul_le]; intro c hc y hy; clear hc
    induction hy using Submodule.span_induction with
    | mem z hz => rcases hz with ⟨a, rfl⟩; exact le_iSup I_a a ⟨c, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  let V_a : (Fin k₀ → Fin n) → Submodule k (⨂[k] _ : Fin k₀, Fin n → k) :=
    fun a ↦ LinearMap.range
      ((diagTensorActionAlgHom k n k₀).toLinearMap.flip (TauCeti.tensorPowerBasis k n k₀ a))
  have hVa : ∀ a (w : Equiv.Perm (Fin n)), V_a a ≤ (V_a a).comap (diagTensorAction k n k₀ w) := by
    rintro a w _ ⟨x, rfl⟩
    exact ⟨MonoidAlgebra.single w (1 : k) * x, by simp [diagTensorActionAlgHom_def, map_mul]⟩
  have hTop : (⨆ a : Fin k₀ → Fin n, V_a a) = ⊤ := by
    rw [eq_top_iff, ← (TauCeti.tensorPowerBasis k n k₀).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩; exact le_iSup V_a a ⟨1, by simp [diagTensorActionAlgHom_def]⟩
  rw [hJ, lAnn_iSup, repAnn_eq_iInf_of_iSup_eq_top (diagTensorAction k n k₀) V_a hVa hTop]
  refine iInf_congr fun a ↦ ?_
  rw [← repAnn_leftMulRep_eq_lAnn (I_a a) (hIa a)]; exact (orbit_cyclic_equiv k a).symm

/-- The two-sided ideal `signTwistIdealIIntTwoSided k n (n - k₀ - 1)` equals the kernel of
`diagTensorActionAlgHom` when `0 < n ∨ k₀ = 0`. -/
theorem asIdeal_signTwistIdealI_intTwoSided_eq_ker_diagTensorAction (k : Type*) [CommRing k]
    {n k₀ : ℕ} (hnk : 0 < n ∨ k₀ = 0) :
    (signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1)).asIdeal =
      RingHom.ker (diagTensorActionAlgHom k n k₀ :
        MonoidAlgebra k (Equiv.Perm (Fin n)) →+* Module.End k (⨂[k] _ : Fin k₀, Fin n → k)) := by
  ext x; rw [TwoSidedIdeal.mem_asIdeal, mem_signTwistIdealI_intTwoSided,
    signTwist_idealI_int_eq_repAnn_diagTensorAction k hnk, RingHom.mem_ker, mem_repAnn]
  simp [diagTensorActionAlgHom_def, LinearMap.ext_iff]

/-- Corollary `cor.actonNnk` (algebra isomorphism): under `0 < n ∨ k₀ = 0`,
`k[S_n] ⧸ T_sign(I_{n - k₀ - 1})` is isomorphic as a `k`-algebra to the image of `k[S_n]` in
`End_k(N_n^{⊗ k₀})`. -/
noncomputable def diagTensorActionQuotientAlgEquiv (k : Type*) [CommRing k] (n k₀ : ℕ)
    (hnk : 0 < n ∨ k₀ = 0) :
    (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸
        (signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1)).asIdeal) ≃ₐ[k]
      (diagTensorActionAlgHom k n k₀).range :=
  (Ideal.quotientEquivAlgOfEq k
    (asIdeal_signTwistIdealI_intTwoSided_eq_ker_diagTensorAction k hnk)).trans
    (Ideal.quotientKerEquivRange (diagTensorActionAlgHom k n k₀))

@[simp]
theorem diagTensorActionQuotientAlgEquiv_mk (k : Type*) [CommRing k] (n k₀ : ℕ)
    (hnk : 0 < n ∨ k₀ = 0) (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    (diagTensorActionQuotientAlgEquiv k n k₀ hnk
      (Ideal.Quotient.mk (signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1)).asIdeal a) :
        Module.End k (⨂[k] _ : Fin k₀, Fin n → k)) =
      diagTensorActionAlgHom k n k₀ a := (rfl)

private lemma avInc_zero (n : ℕ) : avInc n 0 = ∅ := by ext w; simp [StrictMonoOn]

private lemma avDec_zero (n : ℕ) : avDec n 0 = ∅ := by ext w; simp [StrictAntiOn]

private noncomputable def quotientSignTwistBasisOf (k : Type*) [CommRing k] (n k₀ : ℕ)
    (Av : ℕ → Finset (Equiv.Perm (Fin n))) (Av_int : ℤ → Finset (Equiv.Perm (Fin n)))
    (hAvNat : ∀ m : ℕ, Av_int (m : ℤ) = Av m)
    (hAvNeg : ∀ m : ℤ, m < 0 → Av_int m = ∅) (hAv0 : Av 0 = ∅)
    (b : (m : ℕ) → Module.Basis { w : Equiv.Perm (Fin n) // w ∉ Av (m + 1) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealI k n m)) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∉ Av_int ((n : ℤ) - k₀) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸
        (signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1)).asIdeal) := by
  by_cases hkn : k₀ < n
  · have hIeq : (n : ℤ) - k₀ - 1 = ((n - k₀ - 1 : ℕ) : ℤ) := by omega
    have hAveq : (n : ℤ) - k₀ = ((n - k₀ : ℕ) : ℤ) := by omega
    have hsucc : n - k₀ - 1 + 1 = n - k₀ := by omega
    have hAv : Av_int ((n : ℤ) - k₀) = Av (n - k₀ - 1 + 1) := by rw [hAveq, hAvNat, hsucc]
    let eQ := quotientEquivTwoSided k (TauCeti.signTwist k (Fin n)).toLinearEquiv
      (idealI k n (n - k₀ - 1)) (signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1))
      fun x ↦ by
        rw [mem_signTwistIdealI_intTwoSided, hIeq, idealI_int_ofNat]
        refine ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun hx ↦ ?_⟩
        rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
        have hy' := congrArg (TauCeti.signTwist k (Fin n)) hyx
        simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearEquiv_apply,
          TauCeti.signTwist_signTwist] at hy'
        exact hy'.symm ▸ hy
    exact (((b (n - k₀ - 1)).map eQ).unitsSMul
      (fun w ↦ TauCeti.signLinearCharacter k (Fin n) w.1)).reindex
      { toFun := fun w ↦ ⟨w.1, by simpa [hAv] using w.2⟩
        invFun := fun w ↦ ⟨w.1, by simpa [hAv] using w.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  · have hI : signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1) = ⊥ := by
      ext x; rw [mem_signTwistIdealI_intTwoSided, idealI_int_of_neg k n (by omega),
        Submodule.map_bot, Submodule.mem_bot, TwoSidedIdeal.mem_bot]
    have hAv : Av_int ((n : ℤ) - k₀) = ∅ := by
      by_cases hlt : (n : ℤ) - k₀ < 0
      · exact hAvNeg _ hlt
      · have heq : n = k₀ := by omega
        subst heq; simpa using (hAvNat 0).trans hAv0
    let eBot := (Submodule.quotEquivOfEqBot (⊥ : Submodule k _) rfl).symm.trans
      (quotientEquivTwoSided k (LinearEquiv.refl k _) ⊥
        (signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1)) fun x ↦ by simp [hI])
    exact ((MonoidAlgebra.basis (Equiv.Perm (Fin n)) k).map eBot).reindex
      { toFun := fun w ↦ ⟨w, by simp [hAv]⟩, invFun := fun w ↦ w.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma quotientSignTwistBasisOf_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (Av : ℕ → Finset (Equiv.Perm (Fin n))) (Av_int : ℤ → Finset (Equiv.Perm (Fin n)))
    (hAvNat : ∀ m : ℕ, Av_int (m : ℤ) = Av m)
    (hAvNeg : ∀ m : ℤ, m < 0 → Av_int m = ∅) (hAv0 : Av 0 = ∅)
    (b : (m : ℕ) → Module.Basis { w : Equiv.Perm (Fin n) // w ∉ Av (m + 1) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealI k n m))
    (hb : ∀ m w, b m w = (idealI k n m).mkQ (MonoidAlgebra.single w.1 (1 : k)))
    (w : { w : Equiv.Perm (Fin n) // w ∉ Av_int ((n : ℤ) - k₀) }) :
    quotientSignTwistBasisOf k n k₀ Av Av_int hAvNat hAvNeg hAv0 b w =
      Ideal.Quotient.mk (signTwistIdealIIntTwoSided k n ((n : ℤ) - k₀ - 1)).asIdeal
        (MonoidAlgebra.single w.1 (1 : k)) := by
  dsimp only [quotientSignTwistBasisOf]
  split_ifs with hkn
  · simp only [Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply, Module.Basis.map_apply,
      Equiv.coe_fn_symm_mk, hb, Submodule.mkQ_apply, quotientEquivTwoSided_mk,
      AlgEquiv.toLinearEquiv_apply, TauCeti.signTwist_single, mul_one]
    have hsm : MonoidAlgebra.single w.1 ((Equiv.Perm.sign w.1 : ℤ) : k) =
        ((Equiv.Perm.sign w.1 : ℤ) : k) • MonoidAlgebra.single w.1 (1 : k) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsm, Units.smul_def, ← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, smul_smul,
      Ideal.Quotient.mkₐ_eq_mk, TauCeti.coe_signLinearCharacter_apply, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  · simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.trans_apply,
      Equiv.coe_fn_symm_mk, MonoidAlgebra.basis_apply, Submodule.quotEquivOfEqBot_symm_apply,
      quotientEquivTwoSided_mk, LinearEquiv.refl_apply]

/-- Corollary `cor.actonNnk` (first basis): under `0 < n ∨ k₀ = 0`, the image of `k[S_n]` in
`End_k(N_n^{⊗ k₀})` is a free `k`-module with basis `(ρ_{k₀}(w))_{w ∉ Av_n(n - k₀)}`. -/
noncomputable def diagTensorActionRangeBasis (k : Type*) [CommRing k] (n k₀ : ℕ)
    (hnk : 0 < n ∨ k₀ = 0) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∉ avIncInt n ((n : ℤ) - k₀) } k
      (diagTensorActionAlgHom k n k₀).range :=
  (quotientSignTwistBasisOf k n k₀ (avInc n) (avIncInt n) (avInc_int_ofNat n)
    (fun _ hm ↦ avInc_int_of_neg n hm) (avInc_zero n) (quotientIdealIBasis k n)).map
    (diagTensorActionQuotientAlgEquiv k n k₀ hnk).toLinearEquiv

@[simp]
theorem coe_diagTensorActionRangeBasis_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (hnk : 0 < n ∨ k₀ = 0)
    (w : { w : Equiv.Perm (Fin n) // w ∉ avIncInt n ((n : ℤ) - k₀) }) :
    (diagTensorActionRangeBasis k n k₀ hnk w : Module.End k (⨂[k] _ : Fin k₀, Fin n → k)) =
      diagTensorActionAlgHom k n k₀ (MonoidAlgebra.single w.1 (1 : k)) := by
  simp only [diagTensorActionRangeBasis, Module.Basis.map_apply,
    quotientSignTwistBasisOf_apply k n k₀ (avInc n) (avIncInt n) (avInc_int_ofNat n)
      (fun _ hm ↦ avInc_int_of_neg n hm) (avInc_zero n) (quotientIdealIBasis k n)
      (fun m u ↦ quotientIdealIBasis_apply k n m u),
    AlgEquiv.toLinearEquiv_apply, diagTensorActionQuotientAlgEquiv_mk]

/-- Corollary `cor.actonNnk` (twin basis): under `0 < n ∨ k₀ = 0`, the image of `k[S_n]` in
`End_k(N_n^{⊗ k₀})` is a free `k`-module with basis `(ρ_{k₀}(w))_{w ∉ Av'_n(n - k₀)}`. -/
noncomputable def diagTensorActionRangeBasisTwin (k : Type*) [CommRing k] (n k₀ : ℕ)
    (hnk : 0 < n ∨ k₀ = 0) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∉ avDecInt n ((n : ℤ) - k₀) } k
      (diagTensorActionAlgHom k n k₀).range :=
  (quotientSignTwistBasisOf k n k₀ (avDec n) (avDecInt n) (avDec_int_ofNat n)
    (fun _ hm ↦ avDec_int_of_neg n hm) (avDec_zero n) (quotientIdealIBasisTwin k n)).map
    (diagTensorActionQuotientAlgEquiv k n k₀ hnk).toLinearEquiv

@[simp]
theorem coe_diagTensorActionRangeBasisTwin_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (hnk : 0 < n ∨ k₀ = 0)
    (w : { w : Equiv.Perm (Fin n) // w ∉ avDecInt n ((n : ℤ) - k₀) }) :
    (diagTensorActionRangeBasisTwin k n k₀ hnk w : Module.End k (⨂[k] _ : Fin k₀, Fin n → k)) =
      diagTensorActionAlgHom k n k₀ (MonoidAlgebra.single w.1 (1 : k)) := by
  simp only [diagTensorActionRangeBasisTwin, Module.Basis.map_apply,
    quotientSignTwistBasisOf_apply k n k₀ (avDec n) (avDecInt n) (avDec_int_ofNat n)
      (fun _ hm ↦ avDec_int_of_neg n hm) (avDec_zero n) (quotientIdealIBasisTwin k n)
      (fun m u ↦ quotientIdealIBasisTwin_apply k n m u),
    AlgEquiv.toLinearEquiv_apply, diagTensorActionQuotientAlgEquiv_mk]

/-- Proposition `prop.Nabbaspan`: under `0 < n ∨ k₀ = 0`, `T_sign(J_{n - k₀ - 1})` equals the
`k`-linear span of all tuple rook sums `∇_{b, a}` for `a, b ∈ [n]^{k₀}`. -/
theorem signTwist_idealJ_int_eq_span_tupleNabla (k : Type*) [CommRing k] {n k₀ : ℕ}
    (hnk : 0 < n ∨ k₀ = 0) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJInt k n ((n : ℤ) - k₀ - 1)) =
      Submodule.span k { x | ∃ a b : Fin k₀ → Fin n, x = tupleNabla k b a } := by
  rw [signTwist_idealJ_int_eq k hnk]; refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [Submodule.mul_le]; intro r hr y hy; clear hr
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨a, rfl⟩
      induction r using MonoidAlgebra.induction_on with
      | of u =>
        rw [MonoidAlgebra.of_apply, single_mul_tupleNabla]
        exact Submodule.subset_span ⟨a, fun i ↦ u (a i), rfl⟩
      | add _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
      | smul s _ hr => rw [smul_mul_assoc]; exact Submodule.smul_mem _ s hr
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul s _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ s h
  · rintro _ ⟨a, b, rfl⟩
    by_cases horb : ∃ w : Equiv.Perm (Fin n), (fun i ↦ w (a i)) = b
    · rcases horb with ⟨w, rfl⟩; rw [SetLike.mem_coe, ← single_mul_tupleNabla]
      exact Submodule.mul_mem_mul trivial (Submodule.subset_span ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, tupleNabla_eq_zero_of_not_exists_perm k horb]
      exact Submodule.zero_mem _

private lemma subsingleton_tensor_one_zero : Subsingleton (⨂[ℤ] _ : Fin 1, Fin 0 → ℤ) :=
  ⟨fun x y ↦ (TauCeti.tensorPowerBasis ℤ 0 1).repr.injective <| by ext f; exact Fin.elim0 (f 0)⟩

private lemma one_ne_zero_monoidAlgebra_fin0
    (h : (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin 0))) = 0) : False := by
  have hc := congrArg (fun z : MonoidAlgebra ℤ (Equiv.Perm (Fin 0)) ↦ z.coeff 1) h
  simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc

private lemma one_mem_signTwist_idealJ_zero :
    (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin 0))) ∈
      Submodule.map (TauCeti.signTwist ℤ (Fin 0)).toLinearMap
        (idealJInt ℤ 0 ((0 : ℤ) - (1 : ℕ) - 1)) := by
  rw [idealJ_int_of_neg ℤ 0 (by omega), map_signTwist_top]; trivial

/-- Counterexample at `n = 0, k₀ = 1, k = ℤ` to the unguarded statement of `thm.AnnNnk`:
`T_sign(I_{-2}) = ⊥` whereas `Ann(N_0^{⊗ 1}) = ⊤`. -/
theorem counterexample_annNnk_zero :
    Submodule.map (TauCeti.signTwist ℤ (Fin 0)).toLinearMap
        (idealIInt ℤ 0 ((0 : ℤ) - (1 : ℕ) - 1)) ≠
      repAnn (diagTensorAction ℤ 0 1) := by
  intro heq
  have h1 : (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin 0))) ∈ repAnn (diagTensorAction ℤ 0 1) :=
    mem_repAnn.mpr fun _ ↦ @Subsingleton.elim _ subsingleton_tensor_one_zero _ 0
  rw [← heq, idealI_int_of_neg ℤ 0 (by omega), Submodule.map_bot, Submodule.mem_bot] at h1
  exact one_ne_zero_monoidAlgebra_fin0 h1

/-- Counterexample at `n = 0, k₀ = 1, k = ℤ` to the unguarded statement of `lem.AnnNnk.2`:
`T_sign(J_{-2}) = ⊤` whereas `A · span {∇_{a, a} | a : Fin 1 → Fin 0} = ⊥`. -/
theorem counterexample_lem_annNnk2_zero :
    Submodule.map (TauCeti.signTwist ℤ (Fin 0)).toLinearMap
        (idealJInt ℤ 0 ((0 : ℤ) - (1 : ℕ) - 1)) ≠
      (⊤ : Submodule ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 0)))) *
        Submodule.span ℤ { x | ∃ a : Fin 1 → Fin 0, x = tupleNabla ℤ a a } := by
  intro heq
  have h1 := one_mem_signTwist_idealJ_zero
  have hspan : Submodule.span ℤ { x : MonoidAlgebra ℤ (Equiv.Perm (Fin 0)) |
      ∃ a : Fin 1 → Fin 0, x = tupleNabla ℤ a a } = ⊥ :=
    Submodule.span_eq_bot.mpr fun _ ⟨a, _⟩ ↦ Fin.elim0 (a 0)
  rw [heq, hspan, Submodule.mul_bot, Submodule.mem_bot] at h1
  exact one_ne_zero_monoidAlgebra_fin0 h1

/-- Counterexample at `n = 0, k₀ = 1, k = ℤ` to the unguarded statement of `cor.actonNnk`:
`S_0 \ Av_0(-1) = S_0` is nonempty (`1 ∈ S_0`), while `(diagTensorActionAlgHom ℤ 0 1).range` is
trivial (`0`), so the family `(ρ_1(w))_{w ∉ Av_0(-1)}` is not `ℤ`-linearly independent. -/
theorem counterexample_actonNnk_zero :
    ¬ LinearIndependent ℤ
        (fun w : { w : Equiv.Perm (Fin 0) // w ∉ avIncInt 0 ((0 : ℤ) - (1 : ℕ)) } ↦
          (⟨diagTensorActionAlgHom ℤ 0 1 (MonoidAlgebra.single w.1 (1 : ℤ)),
            AlgHom.mem_range_self _ _⟩ : (diagTensorActionAlgHom ℤ 0 1).range)) := by
  intro hli
  have hnot : (1 : Equiv.Perm (Fin 0)) ∉ avIncInt 0 ((0 : ℤ) - (1 : ℕ)) := by
    rw [avInc_int_of_neg 0 (by omega)]; exact Finset.notMem_empty 1
  have hsub : Subsingleton (diagTensorActionAlgHom ℤ 0 1).range :=
    ⟨fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦
      @Subsingleton.elim _ subsingleton_tensor_one_zero _ _)⟩
  let i₀ : { w : Equiv.Perm (Fin 0) // w ∉ avIncInt 0 ((0 : ℤ) - (1 : ℕ)) } := ⟨1, hnot⟩
  have heq : Finsupp.single i₀ (1 : ℤ) = 0 := hli (@Subsingleton.elim _ hsub _ _)
  have h10 : (1 : ℤ) = 0 := by simpa using congrArg (fun f : _ →₀ ℤ ↦ f i₀) heq
  exact one_ne_zero h10

/-- Counterexample at `n = 0, k₀ = 1, k = ℤ` to the unguarded statement of `prop.Nabbaspan`:
`T_sign(J_{-2}) = ⊤` whereas `span {∇_{b, a} | a, b : Fin 1 → Fin 0} = ⊥`. -/
theorem counterexample_nabbaspan_zero :
    Submodule.map (TauCeti.signTwist ℤ (Fin 0)).toLinearMap
        (idealJInt ℤ 0 ((0 : ℤ) - (1 : ℕ) - 1)) ≠
      Submodule.span ℤ { x | ∃ a b : Fin 1 → Fin 0, x = tupleNabla ℤ b a } := by
  intro heq
  have h1 := one_mem_signTwist_idealJ_zero
  have hspan : Submodule.span ℤ { x : MonoidAlgebra ℤ (Equiv.Perm (Fin 0)) |
      ∃ a b : Fin 1 → Fin 0, x = tupleNabla ℤ b a } = ⊥ :=
    Submodule.span_eq_bot.mpr fun _ ⟨a, _, _⟩ ↦ Fin.elim0 (a 0)
  rw [heq, hspan, Submodule.mem_bot] at h1
  exact one_ne_zero_monoidAlgebra_fin0 h1

end DiagonalActionAndTupleNabla

end Papers.arxiv_2507_22386
