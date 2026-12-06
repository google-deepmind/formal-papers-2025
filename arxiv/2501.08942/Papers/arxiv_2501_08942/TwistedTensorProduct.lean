module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Bazlov, Runyang Chen, "Quantum Segre
   maps via cocycle twists", arXiv:2501.08942 (v1), https://arxiv.org/abs/2501.08942v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Papers.arxiv_2501_08942.GradedTwists
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

open scoped GradedAlgebra

/-!
# Twisted Tensor Products of Graded Algebras and Yamazaki Decomposition

This module develops under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
`(S × T)`-grading on tensor products of graded associative algebras, graded algebra factorizations,
the `α`-twisted tensor product `B ⊗_α C` parameterized by a bimultiplicative pairing
`α ∈ P(S, T, Fˣ)`, its unique characterization under the factorization normalization
`(b ⊗ 1_C) * (1_B ⊗ c) = b ⊗ c`, a concrete counterexample over `ℚ` when that normalization is
omitted, and the Yamazaki decomposition `(B ⊗ C)_μ ≃ₐᵍ[F] B_ν ⊗_α C_ξ` together with its
factorizable specialization.

## Main declarations

* `tensorGrading`, `tmul_mem_tensorGrading`, `tensorGrading_le`, `isInternal_tensorGrading`,
  `instGradedAlgebraTensorGrading`, `tensorGrading_linearMap_ext`: The `(S × T)`-grading on
  `B ⊗[F] C` with `(s, t)`-component `ℬ s ⊗ 𝒞 t` and homogeneous pure-tensor extensionality.
* `GradedAlgebraFactorization`, `GradedAlgebraFactorization.mulLinearMap`,
  `GradedAlgebraFactorization.mulLinearEquiv`, `GradedAlgebraFactorization.map`,
  `classicalTensorFactorization`: Graded algebra factorizations `B ⊗ C ≃ₗ[F] X` into homogeneous
  subalgebras and pushforward along graded algebra equivalences.
* `TwistedTensorProduct`, `TwistedTensorProduct.tmul`, `TwistedTensorProduct.grade`,
  `TwistedTensorProduct.tmul_mul_tmul`, `TwistedTensorProduct.includeLeft`,
  `TwistedTensorProduct.includeRight`, `TwistedTensorProduct.includeLeft_mul_includeRight`,
  `TwistedTensorProduct.includeRight_mul_includeLeft`,
  `TwistedTensorProduct.gradedAlgebraFactorization`, `twistedTensorProductOneGradedAlgEquiv`:
  The `α`-twisted tensor product `B ⊗_α C` realized as `(B ⊗ C)_τ` for `τ = pairingRightCocycle α`.
* `existsUnique_twistedTensorMul`, `twistedTensorMul_not_unique_without_factorization`: Uniqueness
  of the `(S × T)`-graded associative algebra product on `B ⊗[F] C` with factorization
  normalization, and a `ℚ`-algebra counterexample when that normalization is omitted.
* `cocycleTwistProdGradedAlgEquiv`, `cocycleTwistTensorGradedAlgEquiv`,
  `cocycleTwistTensorGradedAlgEquivOfCohomology`,
  `nonempty_gradedAlgEquiv_tensorGrading_of_isCohomologous_cocycleProd`,
  `exists_gradedAlgEquiv_tensorGrading_of_isFactorizable`: Graded isomorphism
  `(B ⊗ C)_μ ≃ₐᵍ[F] B_ν ⊗_α C_ξ` when `Y(μ) = (ν, ξ, α⁻¹)`, and factorizable specialization.

## Source correspondence (`arXiv:2501.08942v1`)

* Section 3.3 & Definition 3.6 (`Segre_maps_via_twists.tex:630–649`) — `tensorGrading`,
  `isInternal_tensorGrading`, `GradedAlgebraFactorization`, `classicalTensorFactorization`.
* Lemma 3.7 (`Segre_maps_via_twists.tex:653–660`) — `TwistedTensorProduct`,
  `existsUnique_twistedTensorMul`, `twistedTensorMul_not_unique_without_factorization`,
  `TwistedTensorProduct.tmul_mul_tmul`, `TwistedTensorProduct.includeRight_mul_includeLeft`,
  `twistedTensorProductOneGradedAlgEquiv`.
* Section 3.3 Remark & Definition 3.8 (`B ⊗_α C`, `Segre_maps_via_twists.tex:675–686`) —
  `TwistedTensorProduct`, `TwistedTensorProduct.gradedAlgebraFactorization`,
  `yamazakiMap_pairingRightCocycle`.
* Section 3.3 Proposition 3.9 & Remark (`Segre_maps_via_twists.tex:692–714`) —
  `cocycleTwistProdGradedAlgEquiv`, `cocycleTwistTensorGradedAlgEquiv`,
  `cocycleTwistTensorGradedAlgEquivOfCohomology`,
  `nonempty_gradedAlgEquiv_tensorGrading_of_isCohomologous_cocycleProd`,
  `exists_gradedAlgEquiv_tensorGrading_of_isFactorizable`.

## Formalization Notes

* In `arXiv:2501.08942v1`, Lemma 3.7 states uniqueness of
  an `(S × T)`-graded associative algebra product `*` on `B ⊗ C` making `B ⊗ {1_C}` and
  `{1_B} ⊗ C` subalgebras with `c * b = α(s, t) b ⊗ c` for `b ∈ B_s`, `c ∈ C_t`, omitting the
  factorization normalization `(b ⊗ 1_C) * (1_B ⊗ c) = b ⊗ c` used implicitly in its proof.
  Without that normalization, twisting by `pairingLeftCocycle β` for a nontrivial pairing `β`
  preserves all stated conditions while rescaling `(b ⊗ 1_C) * (1_B ⊗ c)` by `β(s, t)`
  (`twistedTensorMul_not_unique_without_factorization`); the repaired uniqueness statement is
  proved in `existsUnique_twistedTensorMul`.
-/

public section

open DirectSum TensorProduct

namespace Papers.arxiv_2501_08942

/-! ### Classical `(S × T)`-graded tensor product and graded algebra factorizations -/

section TensorGradingAndFactorizations

section TensorGrading

variable {F B C S T : Type*} [CommSemiring F] [Semiring B] [Semiring C]
  [Algebra F B] [Algebra F C]

/-- The `(S × T)`-grading on `B ⊗[F] C` with `(s, t)`-component `ℬ s ⊗ 𝒞 t` via `Submodule.map₂`. -/
@[expose]
def tensorGrading (ℬ : Additive S → Submodule F B)
    (𝒞 : Additive T → Submodule F C) (p : Additive (S × T)) : Submodule F (B ⊗[F] C) :=
  Submodule.map₂ (TensorProduct.mk F B C)
    (ℬ (Additive.ofMul p.toMul.1)) (𝒞 (Additive.ofMul p.toMul.2))

/-- Definitional unfolding of `tensorGrading`. -/
theorem tensorGrading_def (ℬ : Additive S → Submodule F B) (𝒞 : Additive T → Submodule F C)
    (p : Additive (S × T)) :
    tensorGrading ℬ 𝒞 p = Submodule.map₂ (TensorProduct.mk F B C)
      (ℬ (Additive.ofMul p.toMul.1)) (𝒞 (Additive.ofMul p.toMul.2)) := rfl

/-- Homogeneous pure tensors `b ⊗ₜ c` lie in `tensorGrading ℬ 𝒞 (ofMul (s, t))`. -/
theorem tmul_mem_tensorGrading {ℬ : Additive S → Submodule F B} {𝒞 : Additive T → Submodule F C}
    {s : S} {t : T} {b : B} {c : C}
    (hb : b ∈ ℬ (Additive.ofMul s)) (hc : c ∈ 𝒞 (Additive.ofMul t)) :
    b ⊗ₜ[F] c ∈ tensorGrading ℬ 𝒞 (Additive.ofMul (s, t)) :=
  Submodule.apply_mem_map₂ (TensorProduct.mk F B C) hb hc

/-- Span universal property of `tensorGrading ℬ 𝒞 p`. -/
theorem tensorGrading_le {ℬ : Additive S → Submodule F B} {𝒞 : Additive T → Submodule F C}
    {p : Additive (S × T)} {N : Submodule F (B ⊗[F] C)} :
    tensorGrading ℬ 𝒞 p ≤ N ↔
      ∀ b ∈ ℬ (Additive.ofMul p.toMul.1), ∀ c ∈ 𝒞 (Additive.ofMul p.toMul.2),
        b ⊗ₜ[F] c ∈ N :=
  Submodule.map₂_le

/-- `SetLike.GradedMonoid` instance on `tensorGrading ℬ 𝒞`. -/
instance instGradedMonoidTensorGrading [Monoid S] [Monoid T] (ℬ : Additive S → Submodule F B)
    (𝒞 : Additive T → Submodule F C) [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞] :
    SetLike.GradedMonoid (tensorGrading ℬ 𝒞) where
  one_mem := by
    exact Submodule.apply_mem_map₂ (TensorProduct.mk F B C)
      (SetLike.one_mem_graded ℬ) (SetLike.one_mem_graded 𝒞)
  mul_mem p q x y hx hy := by
    have h₁ : tensorGrading ℬ 𝒞 p ≤ (tensorGrading ℬ 𝒞 (p + q)).comap (LinearMap.mulRight F y) := by
      refine tensorGrading_le.mpr fun b₁ hb₁ c₁ hc₁ ↦ ?_
      have h₂ : tensorGrading ℬ 𝒞 q ≤
          (tensorGrading ℬ 𝒞 (p + q)).comap (LinearMap.mulLeft F (b₁ ⊗ₜ[F] c₁)) := by
        refine tensorGrading_le.mpr fun b₂ hb₂ c₂ hc₂ ↦ ?_
        change (b₁ ⊗ₜ[F] c₁) * (b₂ ⊗ₜ[F] c₂) ∈ tensorGrading ℬ 𝒞 (p + q)
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.apply_mem_map₂ (TensorProduct.mk F B C)
          (SetLike.GradedMul.mul_mem hb₁ hb₂) (SetLike.GradedMul.mul_mem hc₁ hc₂)
      exact h₂ hy
    exact h₁ hx

section InternalTensorGrading

variable [DecidableEq S] [DecidableEq T] [Monoid S] [Monoid T]
  (ℬ : Additive S → Submodule F B) (𝒞 : Additive T → Submodule F C)
  [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- `tensorGrading ℬ 𝒞` forms an internal direct sum decomposition of `B ⊗[F] C`. -/
theorem isInternal_tensorGrading : DirectSum.IsInternal (tensorGrading ℬ 𝒞) := by
  let ℳ : Additive S × Additive T → Submodule F (B ⊗[F] C) :=
    fun q ↦ Submodule.map₂ (TensorProduct.mk F B C) (ℬ q.1) (𝒞 q.2)
  have hℳ : DirectSum.IsInternal ℳ := DirectSum.IsInternal.tensorProduct ℬ 𝒞
    (DirectSum.Decomposition.isInternal ℬ) (DirectSum.Decomposition.isInternal 𝒞)
  let toPair (p : Additive (S × T)) : Additive S × Additive T :=
    (Additive.ofMul p.toMul.1, Additive.ofMul p.toMul.2)
  let ofPair (q : Additive S × Additive T) : Additive (S × T) :=
    Additive.ofMul (q.1.toMul, q.2.toMul)
  let fwd : (⨁ p, ↥(tensorGrading ℬ 𝒞 p)) →+ ⨁ q, ↥(ℳ q) := DirectSum.toAddMonoid fun p ↦
    { toFun := fun x : ↥(tensorGrading ℬ 𝒞 p) ↦ DirectSum.of (fun q ↦ ↥(ℳ q)) (toPair p) ⟨x.1, x.2⟩
      map_zero' := map_zero (DirectSum.of (fun q ↦ ↥(ℳ q)) (toPair p))
      map_add' := fun x y ↦
        map_add (DirectSum.of (fun q ↦ ↥(ℳ q)) (toPair p)) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  let bwd : (⨁ q, ↥(ℳ q)) →+ ⨁ p, ↥(tensorGrading ℬ 𝒞 p) := DirectSum.toAddMonoid fun q ↦
    { toFun := fun y : ↥(ℳ q) ↦ DirectSum.of (fun p ↦ ↥(tensorGrading ℬ 𝒞 p)) (ofPair q) ⟨y.1, y.2⟩
      map_zero' := map_zero (DirectSum.of (fun p ↦ ↥(tensorGrading ℬ 𝒞 p)) (ofPair q))
      map_add' := fun x y ↦
        map_add (DirectSum.of (fun p ↦ ↥(tensorGrading ℬ 𝒞 p)) (ofPair q)) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  let reindex : (⨁ p, ↥(tensorGrading ℬ 𝒞 p)) ≃+ ⨁ q, ↥(ℳ q) :=
    { toFun := fwd, invFun := bwd, map_add' := map_add _,
      left_inv := fun x ↦ by
        have hc : bwd.comp fwd = .id _ := DirectSum.addHom_ext fun p y ↦ by
          obtain ⟨⟨s, t⟩, rfl⟩ := Additive.ofMul.surjective p
          simp [fwd, bwd, toPair, ofPair]
        exact congr($hc x)
      right_inv := fun y ↦ by
        have hc : fwd.comp bwd = .id _ := DirectSum.addHom_ext fun q y ↦ by
          simp [fwd, bwd, toPair, ofPair]
        exact congr($hc y) }
  have hcoe : ⇑(DirectSum.coeAddMonoidHom (tensorGrading ℬ 𝒞)) =
      ⇑(DirectSum.coeAddMonoidHom ℳ) ∘ ⇑reindex := by
    have hhom : DirectSum.coeAddMonoidHom (tensorGrading ℬ 𝒞) =
        (DirectSum.coeAddMonoidHom ℳ).comp reindex.toAddMonoidHom :=
      DirectSum.addHom_ext fun p y ↦ by simp [reindex, fwd, toPair]
    exact congrArg DFunLike.coe hhom
  rw [DirectSum.IsInternal, hcoe]; exact hℳ.comp reindex.bijective

/-- Internally `(S × T)`-graded `F`-algebra instance on `B ⊗[F] C` via `tensorGrading ℬ 𝒞`. -/
noncomputable instance instGradedAlgebraTensorGrading : GradedAlgebra (tensorGrading ℬ 𝒞) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_tensorGrading ℬ 𝒞)

/-- Two `F`-linear maps out of `B ⊗[F] C` agree if they agree on all homogeneous pure tensors. -/
theorem tensorGrading_linearMap_ext {N : Type*} [AddCommMonoid N] [Module F N]
    {f g : (B ⊗[F] C) →ₗ[F] N}
    (h : ∀ (s : S) (t : T) ⦃b : B⦄ ⦃c : C⦄,
      b ∈ ℬ (Additive.ofMul s) → c ∈ 𝒞 (Additive.ofMul t) → f (b ⊗ₜ[F] c) = g (b ⊗ₜ[F] c)) :
    f = g :=
  TensorProduct.ext <| gradedLinearMap_ext ℬ fun s _ hb ↦ gradedLinearMap_ext 𝒞 fun t _ hc ↦
    h s t hb hc

end InternalTensorGrading

end TensorGrading

section GradedAlgebraFactorization

variable {F X Y ι : Type*} [CommSemiring F] [Semiring X] [Semiring Y] [Algebra F X] [Algebra F Y]
  [DecidableEq ι] [AddMonoid ι]

/-- A graded algebra factorization of `(X, 𝒳)` consists of two homogeneous `F`-subalgebras whose
restricted multiplication `leftSubalg ⊗[F] rightSubalg →ₗ[F] X` is bijective. -/
structure GradedAlgebraFactorization (𝒳 : ι → Submodule F X) [GradedAlgebra 𝒳] where
  /-- The left graded subalgebra factor `B ⊆ X`. -/
  leftSubalg : Subalgebra F X
  /-- The right graded subalgebra factor `C ⊆ X`. -/
  rightSubalg : Subalgebra F X
  /-- Homogeneity of `leftSubalg` with respect to `𝒳`. -/
  isHomogeneous_left : DirectSum.SetLike.IsHomogeneous 𝒳 leftSubalg
  /-- Homogeneity of `rightSubalg` with respect to `𝒳`. -/
  isHomogeneous_right : DirectSum.SetLike.IsHomogeneous 𝒳 rightSubalg
  /-- Bijectivity of the restricted multiplication map `leftSubalg ⊗[F] rightSubalg →ₗ[F] X`. -/
  mul_bijective : Function.Bijective (TensorProduct.lift
    ((LinearMap.mul F X).compl₂ rightSubalg.val.toLinearMap ∘ₗ leftSubalg.val.toLinearMap))

namespace GradedAlgebraFactorization

variable {𝒳 : ι → Submodule F X} {𝒴 : ι → Submodule F Y} [GradedAlgebra 𝒳] [GradedAlgebra 𝒴]

/-- The restricted multiplication `F`-linear map `leftSubalg ⊗[F] rightSubalg →ₗ[F] X`. -/
@[expose]
def mulLinearMap (fact : GradedAlgebraFactorization 𝒳) :
    fact.leftSubalg ⊗[F] fact.rightSubalg →ₗ[F] X :=
  TensorProduct.lift ((LinearMap.mul F X).compl₂ fact.rightSubalg.val.toLinearMap ∘ₗ
    fact.leftSubalg.val.toLinearMap)

/-- `mulLinearMap` sends `u ⊗ₜ v` to `(u : X) * (v : X)`. -/
@[simp, grind =] theorem mulLinearMap_tmul (fact : GradedAlgebraFactorization 𝒳)
    (u : fact.leftSubalg) (v : fact.rightSubalg) :
    fact.mulLinearMap (u ⊗ₜ[F] v) = (u : X) * (v : X) := rfl

/-- The `F`-linear isomorphism `leftSubalg ⊗[F] rightSubalg ≃ₗ[F] X` induced by multiplication. -/
@[expose]
noncomputable def mulLinearEquiv (fact : GradedAlgebraFactorization 𝒳) :
    fact.leftSubalg ⊗[F] fact.rightSubalg ≃ₗ[F] X :=
  LinearEquiv.ofBijective fact.mulLinearMap fact.mul_bijective

/-- `mulLinearEquiv` sends `u ⊗ₜ v` to `(u : X) * (v : X)`. -/
@[simp, grind =] theorem mulLinearEquiv_tmul (fact : GradedAlgebraFactorization 𝒳)
    (u : fact.leftSubalg) (v : fact.rightSubalg) :
    fact.mulLinearEquiv (u ⊗ₜ[F] v) = (u : X) * (v : X) := rfl

/-- Push a graded algebra factorization forward along a graded `F`-algebra equivalence. -/
@[expose]
def map (fact : GradedAlgebraFactorization 𝒳) (e : 𝒳 ≃ₐᵍ[F] 𝒴) :
    GradedAlgebraFactorization 𝒴 where
  leftSubalg := fact.leftSubalg.map e.toAlgEquiv.toAlgHom
  rightSubalg := fact.rightSubalg.map e.toAlgEquiv.toAlgHom
  isHomogeneous_left := by
    rintro p _ ⟨x, hx, rfl⟩
    have hdec := (e.toGradedRingEquiv.map_directSumDecompose x p).symm
    simp only [GradedAlgEquiv.toGradedRingEquiv_apply] at hdec
    change (DirectSum.decompose 𝒴 (e x) p : Y) ∈ fact.leftSubalg.map e.toAlgEquiv.toAlgHom
    rw [hdec]; exact ⟨_, fact.isHomogeneous_left p hx, rfl⟩
  isHomogeneous_right := by
    rintro p _ ⟨y, hy, rfl⟩
    have hdec := (e.toGradedRingEquiv.map_directSumDecompose y p).symm
    simp only [GradedAlgEquiv.toGradedRingEquiv_apply] at hdec
    change (DirectSum.decompose 𝒴 (e y) p : Y) ∈ fact.rightSubalg.map e.toAlgEquiv.toAlgHom
    rw [hdec]; exact ⟨_, fact.isHomogeneous_right p hy, rfl⟩
  mul_bijective := by
    let eSub (S : Subalgebra F X) : S ≃ₗ[F] Subalgebra.toSubmodule (S.map e.toAlgEquiv.toAlgHom) :=
      { toFun := fun u ↦ ⟨e u.1, ⟨u.1, u.2, rfl⟩⟩
        invFun := fun u ↦ ⟨GradedAlgEquiv.symm e u.1, by
          rcases u.2 with ⟨x, hx, hxe⟩
          exact (hxe ▸ GradedAlgEquiv.symm_apply_apply e x).symm ▸ hx⟩
        map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add e u₁.1 u₂.1)
        map_smul' := fun r u ↦ Subtype.ext (map_smul e.toAlgEquiv r u.1)
        left_inv := fun u ↦ Subtype.ext (GradedAlgEquiv.symm_apply_apply e u.1)
        right_inv := fun u ↦ Subtype.ext (GradedAlgEquiv.apply_symm_apply e u.1) }
    let E := TensorProduct.congr (eSub fact.leftSubalg) (eSub fact.rightSubalg)
    let m' := TensorProduct.lift ((LinearMap.mul F Y).compl₂
      (fact.rightSubalg.map e.toAlgEquiv.toAlgHom).val.toLinearMap ∘ₗ
      (fact.leftSubalg.map e.toAlgEquiv.toAlgHom).val.toLinearMap)
    have hcomm : m' ∘ₗ E.toLinearMap =
        e.toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ fact.mulLinearMap :=
      TensorProduct.ext' fun u v ↦ (map_mul e u.1 v.1).symm
    have hm' : ⇑m' = ⇑e.toAlgEquiv.toLinearEquiv ∘ ⇑fact.mulLinearMap ∘ ⇑E.symm := by
      ext w; have hw := congr($hcomm (E.symm w))
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, E.apply_symm_apply] at hw; exact hw
    change Function.Bijective m'; rw [hm']
    exact e.toAlgEquiv.toLinearEquiv.bijective.comp (fact.mul_bijective.comp E.symm.bijective)

end GradedAlgebraFactorization
end GradedAlgebraFactorization
end TensorGradingAndFactorizations

/-! ### `α`-twisted tensor product and Lemma 3.7 -/

section TwistedTensorProductSection

/-- The `α`-twisted tensor product `B ⊗_α C` of `(B, ℬ)` and `(C, 𝒞)` with respect to
`α ∈ P(S, T, Fˣ)`, realized as `CocycleTwist (tensorGrading ℬ 𝒞) (pairingRightCocycle α)`. -/
abbrev TwistedTensorProduct {F B C S T : Type*} [CommSemiring F] [Semiring B] [Semiring C]
    [Algebra F B] [Algebra F C] [DecidableEq S] [DecidableEq T] [Monoid S] [Monoid T]
    (ℬ : Additive S → Submodule F B) (𝒞 : Additive T → Submodule F C)
    (α : BimultPairing S T Fˣ) : Type _ :=
  CocycleTwist (tensorGrading ℬ 𝒞) (pairingRightCocycle α)

namespace TwistedTensorProduct

variable {F B C S T : Type*} [CommSemiring F] [Semiring B] [Semiring C]
  [Algebra F B] [Algebra F C] [DecidableEq S] [DecidableEq T] [Monoid S] [Monoid T]
  (ℬ : Additive S → Submodule F B) (𝒞 : Additive T → Submodule F C)
  (α : BimultPairing S T Fˣ)

/-- Canonical `F`-linear isomorphism `TwistedTensorProduct ℬ 𝒞 α ≃ₗ[F] B ⊗[F] C`. -/
@[expose]
def toTensorLinearEquiv : TwistedTensorProduct ℬ 𝒞 α ≃ₗ[F] B ⊗[F] C :=
  (CocycleTwist.twistLinearEquiv (tensorGrading ℬ 𝒞) (pairingRightCocycle α)).symm
/-- Pure tensor constructor `b ⊗_α c` in `TwistedTensorProduct ℬ 𝒞 α`. -/
@[expose]
def tmul (b : B) (c : C) : TwistedTensorProduct ℬ 𝒞 α :=
  CocycleTwist.ofUntwisted (b ⊗ₜ[F] c)
/-- The `F`-bilinear pure tensor map `B →ₗ[F] C →ₗ[F] TwistedTensorProduct ℬ 𝒞 α`. -/
@[expose]
def tmulBil : B →ₗ[F] C →ₗ[F] TwistedTensorProduct ℬ 𝒞 α :=
  LinearMap.compr₂ (TensorProduct.mk F B C)
    (CocycleTwist.twistLinearEquiv (tensorGrading ℬ 𝒞) (pairingRightCocycle α)).toLinearMap

/-- Applying `tmulBil ℬ 𝒞 α` evaluates `tmul ℬ 𝒞 α`. -/
@[simp, grind =] theorem tmulBil_apply (b : B) (c : C) : tmulBil ℬ 𝒞 α b c = tmul ℬ 𝒞 α b c := rfl
/-- Applying `toTensorLinearEquiv` to `tmul ℬ 𝒞 α b c` recovers `b ⊗ₜ[F] c`. -/
@[simp, grind =] theorem toTensorLinearEquiv_tmul (b : B) (c : C) :
    toTensorLinearEquiv ℬ 𝒞 α (tmul ℬ 𝒞 α b c) = b ⊗ₜ[F] c := rfl
/-- Applying `(toTensorLinearEquiv ℬ 𝒞 α).symm` to `b ⊗ₜ[F] c` gives `tmul ℬ 𝒞 α b c`. -/
@[simp, grind =] theorem toTensorLinearEquiv_symm_tmul (b : B) (c : C) :
    (toTensorLinearEquiv ℬ 𝒞 α).symm (b ⊗ₜ[F] c) = tmul ℬ 𝒞 α b c := rfl
/-- Right zero property of `tmul`. -/
@[simp, grind =] theorem tmul_zero (b : B) : tmul ℬ 𝒞 α b 0 = 0 := map_zero (tmulBil ℬ 𝒞 α b)
/-- Left zero property of `tmul`. -/
@[simp, grind =] theorem zero_tmul (c : C) : tmul ℬ 𝒞 α 0 c = 0 :=
  LinearMap.map_zero₂ (tmulBil ℬ 𝒞 α) c
/-- Right additivity of `tmul`. -/
theorem tmul_add (b : B) (c₁ c₂ : C) :
    tmul ℬ 𝒞 α b (c₁ + c₂) = tmul ℬ 𝒞 α b c₁ + tmul ℬ 𝒞 α b c₂ := map_add (tmulBil ℬ 𝒞 α b) c₁ c₂
/-- Left additivity of `tmul`. -/
theorem add_tmul (b₁ b₂ : B) (c : C) :
    tmul ℬ 𝒞 α (b₁ + b₂) c = tmul ℬ 𝒞 α b₁ c + tmul ℬ 𝒞 α b₂ c :=
  LinearMap.map_add₂ (tmulBil ℬ 𝒞 α) b₁ b₂ c
/-- Left `F`-linearity of `tmul`. -/
theorem smul_tmul (r : F) (b : B) (c : C) :
    tmul ℬ 𝒞 α (r • b) c = r • tmul ℬ 𝒞 α b c := LinearMap.map_smul₂ (tmulBil ℬ 𝒞 α) r b c
/-- Right `F`-linearity of `tmul`. -/
theorem tmul_smul (r : F) (b : B) (c : C) :
    tmul ℬ 𝒞 α b (r • c) = r • tmul ℬ 𝒞 α b c := map_smul (tmulBil ℬ 𝒞 α b) r c

/-- The `(S × T)`-grading on `TwistedTensorProduct ℬ 𝒞 α`. -/
abbrev grade : Additive (S × T) → Submodule F (TwistedTensorProduct ℬ 𝒞 α) :=
  CocycleTwist.grade (tensorGrading ℬ 𝒞) (pairingRightCocycle α)
/-- Homogeneous pure tensors `tmul ℬ 𝒞 α b c` lie in `grade ℬ 𝒞 α (ofMul (s, t))`. -/
theorem tmul_mem_grade {s : S} {t : T} {b : B} {c : C}
    (hb : b ∈ ℬ (Additive.ofMul s)) (hc : c ∈ 𝒞 (Additive.ofMul t)) :
    tmul ℬ 𝒞 α b c ∈ grade ℬ 𝒞 α (Additive.ofMul (s, t)) := tmul_mem_tensorGrading hb hc

section GradedAlgebraAPI

variable [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- `tmul ℬ 𝒞 α 1 1` is the multiplicative identity of `TwistedTensorProduct ℬ 𝒞 α`. -/
@[simp, grind =] theorem one_tmul_one : tmul ℬ 𝒞 α (1 : B) (1 : C) = 1 := rfl

/-- Multiplication of pure tensors in `TwistedTensorProduct ℬ 𝒞 α`: whenever `b' ∈ ℬ (ofMul s)`
and `c ∈ 𝒞 (ofMul t)`, `(b ⊗_α c) * (b' ⊗_α c') = α(s, t) • ((b * b') ⊗_α (c * c'))`. -/
theorem tmul_mul_tmul {s : S} {t : T} (b : B) {b' : B} {c : C} (c' : C)
    (hb' : b' ∈ ℬ (Additive.ofMul s)) (hc : c ∈ 𝒞 (Additive.ofMul t)) :
    tmul ℬ 𝒞 α b c * tmul ℬ 𝒞 α b' c' = (α s t : F) • tmul ℬ 𝒞 α (b * b') (c * c') := by
  let L : B →ₗ[F] C →ₗ[F] TwistedTensorProduct ℬ 𝒞 α :=
    { toFun := fun b₀ ↦ LinearMap.mulLeft F (tmul ℬ 𝒞 α b₀ c) ∘ₗ tmulBil ℬ 𝒞 α b'
      map_add' := fun _ _ ↦ by
        ext; simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
          tmulBil_apply, add_tmul, add_mul]
      map_smul' := fun _ _ ↦ by
        ext; simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, RingHom.id_apply,
          LinearMap.smul_apply, tmulBil_apply, smul_tmul, smul_mul_assoc] }
  let R : B →ₗ[F] C →ₗ[F] TwistedTensorProduct ℬ 𝒞 α :=
    { toFun := fun b₀ ↦ (α s t : F) • (tmulBil ℬ 𝒞 α (b₀ * b') ∘ₗ LinearMap.mulLeft F c)
      map_add' := fun _ _ ↦ by
        ext; simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.add_apply, tmulBil_apply, add_mul, add_tmul, smul_add]
      map_smul' := fun r _ ↦ by
        ext; simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          RingHom.id_apply, tmulBil_apply, smul_mul_assoc, smul_tmul, smul_comm (α s t : F) r] }
  suffices hLR : L = R from congr($hLR b c')
  refine gradedLinearMap_ext ℬ fun _ b₀ hb₀ ↦ gradedLinearMap_ext 𝒞 fun _ c₀ hc₀ ↦ ?_
  change (CocycleTwist.ofUntwisted (b₀ ⊗ₜ[F] c) :
      CocycleTwist (tensorGrading ℬ 𝒞) (pairingRightCocycle α)) *
    CocycleTwist.ofUntwisted (b' ⊗ₜ[F] c₀) =
    (α s t : F) • CocycleTwist.ofUntwisted ((b₀ * b') ⊗ₜ[F] (c * c₀))
  rw [ofUntwisted_mul_ofUntwisted (tmul_mem_tensorGrading hb₀ hc) (tmul_mem_tensorGrading hb' hc₀),
    pairingRightCocycle_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Canonical `F`-algebra homomorphism `B →ₐ[F] TwistedTensorProduct ℬ 𝒞 α` (`b ↦ b ⊗_α 1`). -/
@[expose]
noncomputable def includeLeft : B →ₐ[F] TwistedTensorProduct ℬ 𝒞 α where
  toFun b := tmul ℬ 𝒞 α b 1
  map_one' := rfl; map_zero' := by exact zero_tmul ℬ 𝒞 α 1
  map_add' b₁ b₂ := by exact add_tmul ℬ 𝒞 α b₁ b₂ 1
  commutes' r := by
    apply CocycleTwist.ext; change algebraMap F B r ⊗ₜ[F] (1 : C) = algebraMap F (B ⊗[F] C) r; rfl
  map_mul' b₁ b₂ := by
    let f₁ := (tmulBil ℬ 𝒞 α).flip 1 ∘ₗ LinearMap.mulLeft F b₁
    let f₂ := LinearMap.mulLeft F (tmul ℬ 𝒞 α b₁ 1) ∘ₗ (tmulBil ℬ 𝒞 α).flip 1
    suffices hf : f₁ = f₂ from congr($hf b₂)
    refine gradedLinearMap_ext ℬ fun s x hx ↦ ?_
    have h1 : (1 : C) ∈ 𝒞 (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded 𝒞
    change tmul ℬ 𝒞 α (b₁ * x) 1 = tmul ℬ 𝒞 α b₁ 1 * tmul ℬ 𝒞 α x 1
    rw [tmul_mul_tmul ℬ 𝒞 α b₁ 1 hx h1, α.map_one_right, Units.val_one, one_smul, one_mul]

/-- `includeLeft` sends `b` to `tmul ℬ 𝒞 α b 1`. -/
@[simp, grind =] theorem includeLeft_apply (b : B) : includeLeft ℬ 𝒞 α b = tmul ℬ 𝒞 α b 1 := rfl
/-- `includeLeft` is compatible with `MonoidHom.inl S T : S →* S × T`. -/
theorem isGradeCompatible_includeLeft :
    IsGradeCompatible ℬ (grade ℬ 𝒞 α) (MonoidHom.inl S T) (includeLeft ℬ 𝒞 α) := fun _ _ hb ↦ by
  have h1 : (1 : C) ∈ 𝒞 (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded 𝒞
  exact tmul_mem_grade ℬ 𝒞 α hb h1

/-- Canonical `F`-algebra homomorphism `C →ₐ[F] TwistedTensorProduct ℬ 𝒞 α` (`c ↦ 1 ⊗_α c`). -/
@[expose]
noncomputable def includeRight : C →ₐ[F] TwistedTensorProduct ℬ 𝒞 α where
  toFun c := tmul ℬ 𝒞 α 1 c
  map_one' := rfl; map_zero' := by exact tmul_zero ℬ 𝒞 α 1
  map_add' c₁ c₂ := by exact tmul_add ℬ 𝒞 α 1 c₁ c₂
  commutes' r := by
    apply CocycleTwist.ext; change (1 : B) ⊗ₜ[F] algebraMap F C r = algebraMap F (B ⊗[F] C) r
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← Algebra.algebraMap_eq_smul_one]; rfl
  map_mul' c₁ c₂ := by
    let f₁ := tmulBil ℬ 𝒞 α 1 ∘ₗ LinearMap.mulRight F c₂
    let f₂ := LinearMap.mulRight F (tmul ℬ 𝒞 α 1 c₂) ∘ₗ tmulBil ℬ 𝒞 α 1
    suffices hf : f₁ = f₂ from congr($hf c₁)
    refine gradedLinearMap_ext 𝒞 fun t x hx ↦ ?_
    have h1 : (1 : B) ∈ ℬ (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded ℬ
    change tmul ℬ 𝒞 α 1 (x * c₂) = tmul ℬ 𝒞 α 1 x * tmul ℬ 𝒞 α 1 c₂
    rw [tmul_mul_tmul ℬ 𝒞 α 1 c₂ h1 hx, α.map_one_left, Units.val_one, one_smul, mul_one]

/-- `includeRight` sends `c` to `tmul ℬ 𝒞 α 1 c`. -/
@[simp, grind =] theorem includeRight_apply (c : C) : includeRight ℬ 𝒞 α c = tmul ℬ 𝒞 α 1 c := rfl
/-- `includeRight` is compatible with `MonoidHom.inr S T : T →* S × T`. -/
theorem isGradeCompatible_includeRight :
    IsGradeCompatible 𝒞 (grade ℬ 𝒞 α) (MonoidHom.inr S T) (includeRight ℬ 𝒞 α) := fun _ _ hc ↦ by
  have h1 : (1 : B) ∈ ℬ (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded ℬ
  exact tmul_mem_grade ℬ 𝒞 α h1 hc

/-- Factorization identity `(b ⊗_α 1) * (1 ⊗_α c) = b ⊗_α c` for all `b : B` and `c : C`. -/
@[grind =] theorem includeLeft_mul_includeRight (b : B) (c : C) :
    includeLeft ℬ 𝒞 α b * includeRight ℬ 𝒞 α c = tmul ℬ 𝒞 α b c := by
  have hb1 : (1 : B) ∈ ℬ (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded ℬ
  have hc1 : (1 : C) ∈ 𝒞 (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded 𝒞
  rw [includeLeft_apply, includeRight_apply, tmul_mul_tmul ℬ 𝒞 α b c hb1 hc1,
    α.map_one_left, Units.val_one, one_smul, mul_one, one_mul]

/-- Twisted commutation law `(1 ⊗_α c) * (b ⊗_α 1) = α(s, t) • (b ⊗_α c)`. -/
theorem includeRight_mul_includeLeft {s : S} {t : T} {b : B} {c : C}
    (hb : b ∈ ℬ (Additive.ofMul s)) (hc : c ∈ 𝒞 (Additive.ofMul t)) :
    includeRight ℬ 𝒞 α c * includeLeft ℬ 𝒞 α b = (α s t : F) • tmul ℬ 𝒞 α b c := by
  rw [includeRight_apply, includeLeft_apply, tmul_mul_tmul ℬ 𝒞 α 1 1 hb hc, one_mul, mul_one]

/-- Canonical graded algebra factorization of `TwistedTensorProduct ℬ 𝒞 α`. -/
@[expose] noncomputable def gradedAlgebraFactorization :
    GradedAlgebraFactorization (grade ℬ 𝒞 α) where
  leftSubalg := (includeLeft ℬ 𝒞 α).range
  rightSubalg := (includeRight ℬ 𝒞 α).range
  isHomogeneous_left := (isGradeCompatible_includeLeft ℬ 𝒞 α).isHomogeneous_range
  isHomogeneous_right := (isGradeCompatible_includeRight ℬ 𝒞 α).isHomogeneous_range
  mul_bijective := by
    let Lsub := (includeLeft ℬ 𝒞 α).range; let Rsub := (includeRight ℬ 𝒞 α).range
    let qL : B →ₗ[F] Lsub :=
      { toFun := fun b ↦ ⟨includeLeft ℬ 𝒞 α b, ⟨b, rfl⟩⟩
        map_add' := fun b₁ b₂ ↦ Subtype.ext (map_add (includeLeft ℬ 𝒞 α) b₁ b₂)
        map_smul' := fun r b ↦ Subtype.ext (AlgHom.map_smul_of_tower (includeLeft ℬ 𝒞 α) r b) }
    let qR : C →ₗ[F] Rsub :=
      { toFun := fun c ↦ ⟨includeRight ℬ 𝒞 α c, ⟨c, rfl⟩⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (map_add (includeRight ℬ 𝒞 α) c₁ c₂)
        map_smul' := fun r c ↦ Subtype.ext (AlgHom.map_smul_of_tower (includeRight ℬ 𝒞 α) r c) }
    let m : Lsub ⊗[F] Rsub →ₗ[F] TwistedTensorProduct ℬ 𝒞 α := TensorProduct.lift
      ((LinearMap.mul F (TwistedTensorProduct ℬ 𝒞 α)).compl₂ Rsub.val.toLinearMap ∘ₗ
        Lsub.val.toLinearMap)
    let g : B ⊗[F] C →ₗ[F] Lsub ⊗[F] Rsub := TensorProduct.map qL qR
    let f : Lsub ⊗[F] Rsub →ₗ[F] B ⊗[F] C := (toTensorLinearEquiv ℬ 𝒞 α).toLinearMap ∘ₗ m
    have hg_surj : Function.Surjective g := fun w ↦ TensorProduct.inductionOn w
      (fun u v ↦ by
        obtain ⟨b, hb⟩ := u.2; obtain ⟨c, hc⟩ := v.2
        exact ⟨b ⊗ₜ[F] c, congrArg₂ (· ⊗ₜ[F] ·) (Subtype.ext hb) (Subtype.ext hc)⟩)
      (fun _ _ ihx ihy ↦ by
        obtain ⟨z₁, rfl⟩ := ihx; obtain ⟨z₂, rfl⟩ := ihy; exact ⟨z₁ + z₂, map_add g z₁ z₂⟩)
    have hfg : f ∘ₗ g = LinearMap.id := TensorProduct.ext' fun b c ↦ by
      change toTensorLinearEquiv ℬ 𝒞 α (includeLeft ℬ 𝒞 α b * includeRight ℬ 𝒞 α c) = b ⊗ₜ[F] c
      rw [includeLeft_mul_includeRight, toTensorLinearEquiv_tmul]
    have hgf : Function.LeftInverse g f := fun w ↦ by
      obtain ⟨z, rfl⟩ := hg_surj w; exact congrArg g congr($hfg z)
    have hf_bij : Function.Bijective f :=
      ⟨hgf.injective, Function.RightInverse.surjective (fun z ↦ congr($hfg z))⟩
    have hm : ⇑m = ⇑(toTensorLinearEquiv ℬ 𝒞 α).symm ∘ ⇑f :=
      funext fun w ↦ ((toTensorLinearEquiv ℬ 𝒞 α).symm_apply_apply (m w)).symm
    change Function.Bijective m; rw [hm]
    exact (toTensorLinearEquiv ℬ 𝒞 α).symm.bijective.comp hf_bij

end GradedAlgebraAPI
end TwistedTensorProduct

section ClassicalSpecializationAndUniqueness

variable {F B C S T : Type*} [CommSemiring F] [Semiring B] [Semiring C]
  [Algebra F B] [Algebra F C] [DecidableEq S] [DecidableEq T] [Monoid S] [Monoid T]
  (ℬ : Additive S → Submodule F B) (𝒞 : Additive T → Submodule F C)
  [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- When `α = 1`, `TwistedTensorProduct ℬ 𝒞 1` is canonically isomorphic to `tensorGrading ℬ 𝒞`. -/
@[expose]
noncomputable def twistedTensorProductOneGradedAlgEquiv :
    TwistedTensorProduct.grade ℬ 𝒞 (1 : BimultPairing S T Fˣ) ≃ₐᵍ[F] tensorGrading ℬ 𝒞 :=
  cocycleTwistOneGradedAlgEquiv (tensorGrading ℬ 𝒞)
/-- `twistedTensorProductOneGradedAlgEquiv` maps `tmul ℬ 𝒞 1 b c` to `b ⊗ₜ[F] c`. -/
@[simp, grind =] theorem twistedTensorProductOneGradedAlgEquiv_tmul (b : B) (c : C) :
    twistedTensorProductOneGradedAlgEquiv ℬ 𝒞 (TwistedTensorProduct.tmul ℬ 𝒞 1 b c) =
      b ⊗ₜ[F] c := rfl
/-- The inverse of `twistedTensorProductOneGradedAlgEquiv` maps `b ⊗ₜ[F] c` to `tmul ℬ 𝒞 1 b c`. -/
@[simp, grind =] theorem twistedTensorProductOneGradedAlgEquiv_symm_tmul (b : B) (c : C) :
    GradedAlgEquiv.symm (twistedTensorProductOneGradedAlgEquiv ℬ 𝒞) (b ⊗ₜ[F] c) =
      TwistedTensorProduct.tmul ℬ 𝒞 1 b c := rfl
/-- Canonical graded algebra factorization of `(B ⊗[F] C, tensorGrading ℬ 𝒞)`. -/
@[expose] noncomputable def classicalTensorFactorization :
    GradedAlgebraFactorization (tensorGrading ℬ 𝒞) :=
  (TwistedTensorProduct.gradedAlgebraFactorization ℬ 𝒞 1).map
    (twistedTensorProductOneGradedAlgEquiv ℬ 𝒞)

/-- Existence and uniqueness of the `α`-twisted `(S × T)`-graded associative unital `F`-algebra
product on `B ⊗[F] C` with `mul (b ⊗ₜ 1) (1 ⊗ₜ c) = b ⊗ₜ c` and `mul (1 ⊗ₜ c) (b ⊗ₜ 1) =
α(s, t) • (b ⊗ₜ c)` for `b ∈ ℬ (ofMul s)` and `c ∈ 𝒞 (ofMul t)`. -/
theorem existsUnique_twistedTensorMul (α : BimultPairing S T Fˣ) :
    ∃! mul : (B ⊗[F] C) →ₗ[F] (B ⊗[F] C) →ₗ[F] (B ⊗[F] C),
      (∀ x y z : B ⊗[F] C, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x : B ⊗[F] C, mul (1 ⊗ₜ[F] 1) x = x ∧ mul x (1 ⊗ₜ[F] 1) = x) ∧
      (∀ (p q : Additive (S × T)) ⦃x y : B ⊗[F] C⦄,
        x ∈ tensorGrading ℬ 𝒞 p → y ∈ tensorGrading ℬ 𝒞 q → mul x y ∈ tensorGrading ℬ 𝒞 (p + q)) ∧
      (∀ b₁ b₂ : B, mul (b₁ ⊗ₜ[F] 1) (b₂ ⊗ₜ[F] 1) = (b₁ * b₂) ⊗ₜ[F] 1) ∧
      (∀ c₁ c₂ : C, mul (1 ⊗ₜ[F] c₁) (1 ⊗ₜ[F] c₂) = 1 ⊗ₜ[F] (c₁ * c₂)) ∧
      (∀ (b : B) (c : C), mul (b ⊗ₜ[F] 1) (1 ⊗ₜ[F] c) = b ⊗ₜ[F] c) ∧
      (∀ (s : S) (t : T), ∀ b ∈ ℬ (Additive.ofMul s), ∀ c ∈ 𝒞 (Additive.ofMul t),
        mul (1 ⊗ₜ[F] c) (b ⊗ₜ[F] 1) = (α s t : F) • (b ⊗ₜ[F] c)) := by
  let mul₀ := twistMulLinear (tensorGrading ℬ 𝒞) (pairingRightCocycle α)
  have hmul₀_eq : ∀ x y : B ⊗[F] C, mul₀ x y = TwistedTensorProduct.toTensorLinearEquiv ℬ 𝒞 α
      ((CocycleTwist.ofUntwisted x : TwistedTensorProduct ℬ 𝒞 α) * CocycleTwist.ofUntwisted y) :=
    fun _ _ ↦ rfl
  refine ⟨mul₀, ⟨CocycleTwist.twistMulLinear_assoc _ _,
    fun x ↦ ⟨CocycleTwist.twistMulLinear_one_left _ _ x,
      CocycleTwist.twistMulLinear_one_right _ _ x⟩,
    fun _ _ _ _ hx hy ↦ SetLike.GradedMul.mul_mem (A := TwistedTensorProduct.grade ℬ 𝒞 α) hx hy,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b₁ b₂; rw [hmul₀_eq]
    change TwistedTensorProduct.toTensorLinearEquiv ℬ 𝒞 α (TwistedTensorProduct.includeLeft ℬ 𝒞 α b₁
      * TwistedTensorProduct.includeLeft ℬ 𝒞 α b₂) = (b₁ * b₂) ⊗ₜ[F] 1
    rw [← map_mul, TwistedTensorProduct.includeLeft_apply,
      TwistedTensorProduct.toTensorLinearEquiv_tmul]
  · intro c₁ c₂; rw [hmul₀_eq]
    change TwistedTensorProduct.toTensorLinearEquiv ℬ 𝒞 α
      (TwistedTensorProduct.includeRight ℬ 𝒞 α c₁ *
        TwistedTensorProduct.includeRight ℬ 𝒞 α c₂) = 1 ⊗ₜ[F] (c₁ * c₂)
    rw [← map_mul, TwistedTensorProduct.includeRight_apply,
      TwistedTensorProduct.toTensorLinearEquiv_tmul]
  · intro b c; rw [hmul₀_eq]
    change TwistedTensorProduct.toTensorLinearEquiv ℬ 𝒞 α (TwistedTensorProduct.includeLeft ℬ 𝒞 α b
      * TwistedTensorProduct.includeRight ℬ 𝒞 α c) = b ⊗ₜ[F] c
    rw [TwistedTensorProduct.includeLeft_mul_includeRight,
      TwistedTensorProduct.toTensorLinearEquiv_tmul]
  · intro s t b hb c hc; rw [hmul₀_eq]
    change TwistedTensorProduct.toTensorLinearEquiv ℬ 𝒞 α (TwistedTensorProduct.includeRight ℬ 𝒞 α c
      * TwistedTensorProduct.includeLeft ℬ 𝒞 α b) = (α s t : F) • (b ⊗ₜ[F] c)
    rw [TwistedTensorProduct.includeRight_mul_includeLeft ℬ 𝒞 α hb hc, map_smul,
      TwistedTensorProduct.toTensorLinearEquiv_tmul]
  · rintro mul ⟨hassoc, -, -, hB, hC, hfact, hexch⟩
    refine tensorGrading_linearMap_ext ℬ 𝒞 fun s t b c hb hc ↦
      tensorGrading_linearMap_ext ℬ 𝒞 fun s' t' b' c' hb' hc' ↦ ?_
    calc mul (b ⊗ₜ[F] c) (b' ⊗ₜ[F] c')
        = mul (mul (b ⊗ₜ[F] 1) (1 ⊗ₜ[F] c)) (mul (b' ⊗ₜ[F] 1) (1 ⊗ₜ[F] c')) := by
            rw [hfact b c, hfact b' c']
      _ = mul (b ⊗ₜ[F] 1) (mul (mul (1 ⊗ₜ[F] c) (b' ⊗ₜ[F] 1)) (1 ⊗ₜ[F] c')) := by
            rw [hassoc, ← hassoc (1 ⊗ₜ[F] c) (b' ⊗ₜ[F] 1) (1 ⊗ₜ[F] c')]
      _ = mul (b ⊗ₜ[F] 1) (mul ((α s' t : F) • mul (b' ⊗ₜ[F] 1) (1 ⊗ₜ[F] c)) (1 ⊗ₜ[F] c')) := by
            rw [hexch s' t b' hb' c hc, hfact b' c]
      _ = (α s' t : F) • mul (b ⊗ₜ[F] 1) (mul (b' ⊗ₜ[F] 1) (mul (1 ⊗ₜ[F] c) (1 ⊗ₜ[F] c'))) := by
            rw [LinearMap.map_smul₂, map_smul, hassoc (b' ⊗ₜ[F] 1)]
      _ = (α s' t : F) • mul (mul (b ⊗ₜ[F] 1) (b' ⊗ₜ[F] 1)) (1 ⊗ₜ[F] (c * c')) := by
            rw [hC c c', hassoc (b ⊗ₜ[F] 1)]
      _ = (α s' t : F) • ((b * b') ⊗ₜ[F] (c * c')) := by rw [hB b b', hfact (b * b') (c * c')]
      _ = mul₀ (b ⊗ₜ[F] c) (b' ⊗ₜ[F] c') := by
            rw [hmul₀_eq]
            change _ = TwistedTensorProduct.toTensorLinearEquiv ℬ 𝒞 α
              (TwistedTensorProduct.tmul ℬ 𝒞 α b c * TwistedTensorProduct.tmul ℬ 𝒞 α b' c')
            rw [TwistedTensorProduct.tmul_mul_tmul ℬ 𝒞 α b c' hb' hc, map_smul,
              TwistedTensorProduct.toTensorLinearEquiv_tmul]

end ClassicalSpecializationAndUniqueness

end TwistedTensorProductSection

/-! ### Counterexample to uniqueness without factorization normalization -/

section CounterexampleWithoutFactorization

/-- Canonical additive monoid homomorphism `ℕ →+ Additive (Multiplicative ℕ)`. -/
@[expose] def natToAddMulNat : ℕ →+ Additive (Multiplicative ℕ) :=
  { toFun := fun n ↦ Additive.ofMul (Multiplicative.ofAdd n),
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- The standard `Multiplicative ℕ`-grading on `AddMonoidAlgebra ℚ ℕ` (`ℚ[x]`). -/
abbrev ratPolyMulNatGrading :
    Additive (Multiplicative ℕ) → Submodule ℚ (AddMonoidAlgebra ℚ ℕ) :=
  AddMonoidAlgebra.gradeBy ℚ natToAddMulNat

/-- Without the factorization normalization `mul (b ⊗ₜ 1) (1 ⊗ₜ c) = b ⊗ₜ c`, the conditions
stated in the twisted tensor product uniqueness lemma over `ℚ` with `S = T = Multiplicative ℕ`,
`B = C = AddMonoidAlgebra ℚ ℕ`, and `α = 1` do not determine a unique graded algebra product. -/
theorem twistedTensorMul_not_unique_without_factorization :
    let S := Multiplicative ℕ; let B := AddMonoidAlgebra ℚ ℕ
    let ℬ := ratPolyMulNatGrading; let α : BimultPairing S S ℚˣ := 1
    ∃ mul₁ mul₂ : (B ⊗[ℚ] B) →ₗ[ℚ] (B ⊗[ℚ] B) →ₗ[ℚ] (B ⊗[ℚ] B), mul₁ ≠ mul₂ ∧
      ((∀ x y z : B ⊗[ℚ] B, mul₁ (mul₁ x y) z = mul₁ x (mul₁ y z)) ∧
        (∀ x : B ⊗[ℚ] B, mul₁ (1 ⊗ₜ[ℚ] 1) x = x ∧ mul₁ x (1 ⊗ₜ[ℚ] 1) = x) ∧
        (∀ (p q : Additive (S × S)) ⦃x y : B ⊗[ℚ] B⦄,
          x ∈ tensorGrading ℬ ℬ p → y ∈ tensorGrading ℬ ℬ q →
            mul₁ x y ∈ tensorGrading ℬ ℬ (p + q)) ∧
        (∀ b₁ b₂ : B, mul₁ (b₁ ⊗ₜ[ℚ] 1) (b₂ ⊗ₜ[ℚ] 1) = (b₁ * b₂) ⊗ₜ[ℚ] 1) ∧
        (∀ c₁ c₂ : B, mul₁ (1 ⊗ₜ[ℚ] c₁) (1 ⊗ₜ[ℚ] c₂) = 1 ⊗ₜ[ℚ] (c₁ * c₂)) ∧
        (∀ (s t : S), ∀ b ∈ ℬ (Additive.ofMul s), ∀ c ∈ ℬ (Additive.ofMul t),
          mul₁ (1 ⊗ₜ[ℚ] c) (b ⊗ₜ[ℚ] 1) = (α s t : ℚ) • (b ⊗ₜ[ℚ] c))) ∧
      ((∀ x y z : B ⊗[ℚ] B, mul₂ (mul₂ x y) z = mul₂ x (mul₂ y z)) ∧
        (∀ x : B ⊗[ℚ] B, mul₂ (1 ⊗ₜ[ℚ] 1) x = x ∧ mul₂ x (1 ⊗ₜ[ℚ] 1) = x) ∧
        (∀ (p q : Additive (S × S)) ⦃x y : B ⊗[ℚ] B⦄,
          x ∈ tensorGrading ℬ ℬ p → y ∈ tensorGrading ℬ ℬ q →
            mul₂ x y ∈ tensorGrading ℬ ℬ (p + q)) ∧
        (∀ b₁ b₂ : B, mul₂ (b₁ ⊗ₜ[ℚ] 1) (b₂ ⊗ₜ[ℚ] 1) = (b₁ * b₂) ⊗ₜ[ℚ] 1) ∧
        (∀ c₁ c₂ : B, mul₂ (1 ⊗ₜ[ℚ] c₁) (1 ⊗ₜ[ℚ] c₂) = 1 ⊗ₜ[ℚ] (c₁ * c₂)) ∧
        (∀ (s t : S), ∀ b ∈ ℬ (Additive.ofMul s), ∀ c ∈ ℬ (Additive.ofMul t),
          mul₂ (1 ⊗ₜ[ℚ] c) (b ⊗ₜ[ℚ] 1) = (α s t : ℚ) • (b ⊗ₜ[ℚ] c))) := by
  intro S B ℬ α
  let twoUnit : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let β : BimultPairing S S ℚˣ :=
    { toFun := fun s t ↦ twoUnit ^ (Multiplicative.toAdd s * Multiplicative.toAdd t)
      map_mul_left' := fun _ _ _ ↦ by rw [toAdd_mul, add_mul, pow_add]
      map_mul_right' := fun _ _ _ ↦ by rw [toAdd_mul, mul_add, pow_add] }
  let σ : MonoidTwoCocycle (S × S) ℚˣ := pairingLeftCocycle β
  let mul₂ := twistMulLinear (tensorGrading ℬ ℬ) σ
  have h1B : (1 : B) ∈ ℬ (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded ℬ
  obtain ⟨mul₁, ⟨h1_assoc, h1_one, h1_grad, h1_B, h1_C, h1_fact, h1_exch⟩, -⟩ :=
    existsUnique_twistedTensorMul ℬ ℬ α
  refine ⟨mul₁, mul₂, ?_, ⟨h1_assoc, h1_one, h1_grad, h1_B, h1_C, h1_exch⟩,
    ⟨CocycleTwist.twistMulLinear_assoc _ _,
      fun z ↦ ⟨CocycleTwist.twistMulLinear_one_left _ _ z,
        CocycleTwist.twistMulLinear_one_right _ _ z⟩,
      fun _ _ _ _ hz₁ hz₂ ↦ SetLike.GradedMul.mul_mem
        (A := CocycleTwist.grade (tensorGrading ℬ ℬ) σ) hz₁ hz₂, ?_, ?_, ?_⟩⟩
  · intro hEq
    let x : B := AddMonoidAlgebra.single 1 1
    have hx : x ∈ ℬ (Additive.ofMul (Multiplicative.ofAdd 1)) :=
      AddMonoidAlgebra.single_mem_gradeBy natToAddMulNat 1 1
    have hval2 : mul₂ (x ⊗ₜ[ℚ] 1) (1 ⊗ₜ[ℚ] x) = (2 : ℚ) • (x ⊗ₜ[ℚ] x) := by
      rw [CocycleTwist.twistMulLinear_of_mem (tensorGrading ℬ ℬ) σ
        (tmul_mem_tensorGrading hx h1B) (tmul_mem_tensorGrading h1B hx)]
      simp [σ, β, twoUnit, Algebra.TensorProduct.tmul_mul_tmul]
    have heq_xx : x ⊗ₜ[ℚ] x = (2 : ℚ) • (x ⊗ₜ[ℚ] x) :=
      calc x ⊗ₜ[ℚ] x = mul₁ (x ⊗ₜ[ℚ] 1) (1 ⊗ₜ[ℚ] x) := (h1_fact x x).symm
        _ = mul₂ (x ⊗ₜ[ℚ] 1) (1 ⊗ₜ[ℚ] x) := congr($hEq (x ⊗ₜ[ℚ] 1) (1 ⊗ₜ[ℚ] x))
        _ = (2 : ℚ) • (x ⊗ₜ[ℚ] x) := hval2
    let coeff1 : B →ₗ[ℚ] ℚ :=
      { toFun := fun p ↦ p.coeff 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eval11 : B ⊗[ℚ] B →ₗ[ℚ] ℚ :=
      (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map coeff1 coeff1
    have hx1 : coeff1 x = 1 := by
      change (AddMonoidAlgebra.single (1 : ℕ) (1 : ℚ)).coeff 1 = 1; simp
    have heval := congrArg eval11 heq_xx
    simp only [eval11, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, TensorProduct.map_tmul,
      TensorProduct.lid_tmul, hx1, smul_eq_mul, mul_one] at heval; norm_num at heval
  · intro b₁ b₂
    let L := mul₂.compl₂ ((TensorProduct.mk ℚ B B).flip 1) ∘ₗ (TensorProduct.mk ℚ B B).flip 1
    let R := LinearMap.compr₂ (LinearMap.mul ℚ B) ((TensorProduct.mk ℚ B B).flip 1)
    suffices hLR : L = R from congr($hLR b₁ b₂)
    refine gradedBilinear_ext ℬ fun s₁ s₂ u₁ u₂ hu₁ hu₂ ↦ ?_
    change mul₂ (u₁ ⊗ₜ[ℚ] 1) (u₂ ⊗ₜ[ℚ] 1) = (u₁ * u₂) ⊗ₜ[ℚ] 1
    rw [CocycleTwist.twistMulLinear_of_mem (tensorGrading ℬ ℬ) σ
      (tmul_mem_tensorGrading hu₁ h1B) (tmul_mem_tensorGrading hu₂ h1B)]
    simp [σ, Algebra.TensorProduct.tmul_mul_tmul]
  · intro c₁ c₂
    let L := mul₂.compl₂ (TensorProduct.mk ℚ B B 1) ∘ₗ TensorProduct.mk ℚ B B 1
    let R := LinearMap.compr₂ (LinearMap.mul ℚ B) (TensorProduct.mk ℚ B B 1)
    suffices hLR : L = R from congr($hLR c₁ c₂)
    refine gradedBilinear_ext ℬ fun t₁ t₂ v₁ v₂ hv₁ hv₂ ↦ ?_
    change mul₂ (1 ⊗ₜ[ℚ] v₁) (1 ⊗ₜ[ℚ] v₂) = 1 ⊗ₜ[ℚ] (v₁ * v₂)
    rw [CocycleTwist.twistMulLinear_of_mem (tensorGrading ℬ ℬ) σ
      (tmul_mem_tensorGrading h1B hv₁) (tmul_mem_tensorGrading h1B hv₂)]
    simp [σ, Algebra.TensorProduct.tmul_mul_tmul]
  · intro s t b hb c hc
    change mul₂ (1 ⊗ₜ[ℚ] c) (b ⊗ₜ[ℚ] 1) = (α s t : ℚ) • (b ⊗ₜ[ℚ] c)
    rw [CocycleTwist.twistMulLinear_of_mem (tensorGrading ℬ ℬ) σ
      (tmul_mem_tensorGrading h1B hc) (tmul_mem_tensorGrading hb h1B)]
    simp [σ, α, Algebra.TensorProduct.tmul_mul_tmul]

end CounterexampleWithoutFactorization

/-! ### Yamazaki decomposition of cocycle twists of tensor products -/

section YamazakiTensorDecomposition

variable {F B C S T : Type*} [CommSemiring F] [Semiring B] [Semiring C]
  [Algebra F B] [Algebra F C] [DecidableEq S] [DecidableEq T] [Monoid S] [Monoid T]
  (ℬ : Additive S → Submodule F B) (𝒞 : Additive T → Submodule F C)
  [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- Twisting `B ⊗[F] C` by `cocycleProd ν ξ` is canonically isomorphic as an `(S × T)`-graded
`F`-algebra to the classical tensor product `B_ν ⊗[F] C_ξ`. -/
@[expose]
noncomputable def cocycleTwistProdGradedAlgEquiv
    (ν : MonoidTwoCocycle S Fˣ) (ξ : MonoidTwoCocycle T Fˣ) :
    CocycleTwist.grade (tensorGrading ℬ 𝒞) (cocycleProd ν ξ) ≃ₐᵍ[F]
      tensorGrading (CocycleTwist.grade ℬ ν) (CocycleTwist.grade 𝒞 ξ) := by
  let linE : CocycleTwist (tensorGrading ℬ 𝒞) (cocycleProd ν ξ) ≃ₗ[F]
      CocycleTwist ℬ ν ⊗[F] CocycleTwist 𝒞 ξ :=
    (twistLinearEquiv (tensorGrading ℬ 𝒞) (cocycleProd ν ξ)).symm ≪≫ₗ
      TensorProduct.congr (twistLinearEquiv ℬ ν) (twistLinearEquiv 𝒞 ξ)
  have hmul : ∀ x y : CocycleTwist (tensorGrading ℬ 𝒞) (cocycleProd ν ξ),
      linE (x * y) = linE x * linE y := by
    let Φ := (TensorProduct.congr (twistLinearEquiv ℬ ν) (twistLinearEquiv 𝒞 ξ)).toLinearMap
    let L := LinearMap.compr₂ (twistMulLinear (tensorGrading ℬ 𝒞) (cocycleProd ν ξ)) Φ
    let R := (LinearMap.mul F (CocycleTwist ℬ ν ⊗[F] CocycleTwist 𝒞 ξ)).compl₂ Φ ∘ₗ Φ
    suffices hLR : L = R from fun x y ↦ congr($hLR x.toUntwisted y.toUntwisted)
    refine tensorGrading_linearMap_ext ℬ 𝒞 fun s₁ t₁ b₁ c₁ hb₁ hc₁ ↦
      tensorGrading_linearMap_ext ℬ 𝒞 fun s₂ t₂ b₂ c₂ hb₂ hc₂ ↦ ?_
    change Φ (twistMulLinear (tensorGrading ℬ 𝒞) (cocycleProd ν ξ) (b₁ ⊗ₜ[F] c₁) (b₂ ⊗ₜ[F] c₂)) =
      (CocycleTwist.ofUntwisted b₁ ⊗ₜ[F] CocycleTwist.ofUntwisted c₁ :
          CocycleTwist ℬ ν ⊗[F] CocycleTwist 𝒞 ξ) *
        (CocycleTwist.ofUntwisted b₂ ⊗ₜ[F] CocycleTwist.ofUntwisted c₂)
    rw [CocycleTwist.twistMulLinear_of_mem (tensorGrading ℬ 𝒞) (cocycleProd ν ξ)
        (tmul_mem_tensorGrading hb₁ hc₁) (tmul_mem_tensorGrading hb₂ hc₂),
      map_smul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ofUntwisted_mul_ofUntwisted hb₁ hb₂, ofUntwisted_mul_ofUntwisted hc₁ hc₂,
      cocycleProd_apply, Units.val_mul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul]; rfl
  refine
    { toFun := linE, invFun := linE.symm, left_inv := linE.left_inv, right_inv := linE.right_inv,
      map_one' := rfl, map_zero' := map_zero linE, map_add' := linE.map_add, map_mul' := hmul,
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]; rfl
      map_mem := ?_ }
  intro p x hx
  have hle : tensorGrading ℬ 𝒞 p ≤
      (tensorGrading (CocycleTwist.grade ℬ ν) (CocycleTwist.grade 𝒞 ξ) p).comap
        (TensorProduct.congr (twistLinearEquiv ℬ ν) (twistLinearEquiv 𝒞 ξ)).toLinearMap :=
    tensorGrading_le.mpr fun _ hb _ hc ↦
      Submodule.apply_mem_map₂ (TensorProduct.mk F (CocycleTwist ℬ ν) (CocycleTwist 𝒞 ξ)) hb hc
  exact hle hx

/-- `cocycleTwistProdGradedAlgEquiv` sends `ofUntwisted (b ⊗ₜ c)` to
`ofUntwisted b ⊗ₜ ofUntwisted c`. -/
@[simp, grind =] theorem cocycleTwistProdGradedAlgEquiv_ofUntwisted_tmul
    (ν : MonoidTwoCocycle S Fˣ) (ξ : MonoidTwoCocycle T Fˣ) (b : B) (c : C) :
    cocycleTwistProdGradedAlgEquiv ℬ 𝒞 ν ξ (CocycleTwist.ofUntwisted (b ⊗ₜ[F] c)) =
      CocycleTwist.ofUntwisted b ⊗ₜ[F] CocycleTwist.ofUntwisted c := rfl
/-- The inverse of `cocycleTwistProdGradedAlgEquiv` sends `ofUntwisted b ⊗ₜ ofUntwisted c` to
`ofUntwisted (b ⊗ₜ c)`. -/
@[simp, grind =] theorem cocycleTwistProdGradedAlgEquiv_symm_tmul
    (ν : MonoidTwoCocycle S Fˣ) (ξ : MonoidTwoCocycle T Fˣ) (b : B) (c : C) :
    GradedAlgEquiv.symm (cocycleTwistProdGradedAlgEquiv ℬ 𝒞 ν ξ)
      (CocycleTwist.ofUntwisted b ⊗ₜ[F] CocycleTwist.ofUntwisted c) =
      CocycleTwist.ofUntwisted (b ⊗ₜ[F] c) := rfl

/-- Yamazaki decomposition of `(B ⊗[F] C)_μ`: if `yamazakiMap μ = (ν, ξ, α⁻¹)`, then
`(B ⊗[F] C)_μ` is isomorphic as an `(S × T)`-graded `F`-algebra to `B_ν ⊗_α C_ξ`. -/
@[expose]
noncomputable def cocycleTwistTensorGradedAlgEquiv
    (μ : MonoidTwoCocycle (S × T) Fˣ) (ν : MonoidTwoCocycle S Fˣ)
    (ξ : MonoidTwoCocycle T Fˣ) (α : BimultPairing S T Fˣ) (hY : yamazakiMap μ = (ν, ξ, α⁻¹)) :
    CocycleTwist.grade (tensorGrading ℬ 𝒞) μ ≃ₐᵍ[F]
      TwistedTensorProduct.grade (CocycleTwist.grade ℬ ν) (CocycleTwist.grade 𝒞 ξ) α := by
  have hν : restrictLeft μ = ν := congrArg Prod.fst hY
  have hξ : restrictRight μ = ξ := congrArg (Prod.fst ∘ Prod.snd) hY
  have hα : (yamazakiPairing μ)⁻¹ = α :=
    inv_inv α ▸ congrArg Inv.inv (congrArg (Prod.snd ∘ Prod.snd) hY)
  have hcob : ∀ p q : S × T, μ p q = ((μ (p.1, 1) (1, p.2))⁻¹ * (μ (q.1, 1) (1, q.2))⁻¹ /
      (μ ((p * q).1, 1) (1, (p * q).2))⁻¹) * (cocycleProd ν ξ * pairingRightCocycle α) p q :=
    fun p q ↦ by
      have h := congr($(eq_coboundary_mul_pairingRightCocycle μ) p q); rwa [hν, hξ, hα] at h
  exact GradedAlgEquiv.trans
    (GradedAlgEquiv.trans
      (coboundaryGradedAlgEquiv (tensorGrading ℬ 𝒞) (fun p ↦ (μ (p.1, 1) (1, p.2))⁻¹) hcob)
      (GradedAlgEquiv.symm (iteratedCocycleTwistGradedAlgEquiv (tensorGrading ℬ 𝒞)
        (cocycleProd ν ξ) (pairingRightCocycle α))))
    (twistGradedAlgEquiv (cocycleTwistProdGradedAlgEquiv ℬ 𝒞 ν ξ) (pairingRightCocycle α))

/-- Evaluation of `cocycleTwistTensorGradedAlgEquiv` on a homogeneous pure tensor `b ⊗ₜ c`. -/
theorem cocycleTwistTensorGradedAlgEquiv_ofUntwisted_tmul
    (μ : MonoidTwoCocycle (S × T) Fˣ) (ν : MonoidTwoCocycle S Fˣ)
    (ξ : MonoidTwoCocycle T Fˣ) (α : BimultPairing S T Fˣ) (hY : yamazakiMap μ = (ν, ξ, α⁻¹))
    {s : S} {t : T} {b : B} {c : C}
    (hb : b ∈ ℬ (Additive.ofMul s)) (hc : c ∈ 𝒞 (Additive.ofMul t)) :
    cocycleTwistTensorGradedAlgEquiv ℬ 𝒞 μ ν ξ α hY (CocycleTwist.ofUntwisted (b ⊗ₜ[F] c)) =
      (((μ (s, 1) (1, t))⁻¹ : Fˣ) : F) •
        TwistedTensorProduct.tmul (CocycleTwist.grade ℬ ν) (CocycleTwist.grade 𝒞 ξ) α
          (CocycleTwist.ofUntwisted b) (CocycleTwist.ofUntwisted c) := by
  simp only [cocycleTwistTensorGradedAlgEquiv, GradedAlgEquiv.trans_apply]
  rw [coboundaryGradedAlgEquiv_ofUntwisted _ _ (tmul_mem_tensorGrading hb hc),
    map_smul, map_smul, iteratedCocycleTwistGradedAlgEquiv_symm_ofUntwisted,
    twistGradedAlgEquiv_ofUntwisted, cocycleTwistProdGradedAlgEquiv_ofUntwisted_tmul]; rfl

/-- Cohomology-level Yamazaki decomposition: if `yamazakiCohomologyEquiv [μ] = ([ν], [ξ], α⁻¹)`,
then `(B ⊗[F] C)_μ` is isomorphic as an `(S × T)`-graded `F`-algebra to `B_ν ⊗_α C_ξ`. -/
@[expose]
noncomputable def cocycleTwistTensorGradedAlgEquivOfCohomology
    (μ : MonoidTwoCocycle (S × T) Fˣ) (ν : MonoidTwoCocycle S Fˣ) (ξ : MonoidTwoCocycle T Fˣ)
    (α : BimultPairing S T Fˣ)
    (hY : yamazakiCohomologyEquiv (cohomologyMk μ) = (cohomologyMk ν, cohomologyMk ξ, α⁻¹)) :
    CocycleTwist.grade (tensorGrading ℬ 𝒞) μ ≃ₐᵍ[F]
      TwistedTensorProduct.grade (CocycleTwist.grade ℬ ν) (CocycleTwist.grade 𝒞 ξ) α := by
  have hcoh₁ : IsCohomologous μ (cocycleProd ν ξ * pairingLeftCocycle α⁻¹) := by
    have hsymm := congrArg yamazakiCohomologyEquiv.symm hY
    rwa [MulEquiv.symm_apply_apply, yamazakiCohomologyEquiv_symm_mk] at hsymm
  have hcoh₂ : IsCohomologous (cocycleProd ν ξ * pairingLeftCocycle α⁻¹)
      (cocycleProd ν ξ * pairingRightCocycle α) := by
    change cohomologyMk (cocycleProd ν ξ * pairingLeftCocycle α⁻¹) =
      cohomologyMk (cocycleProd ν ξ * pairingRightCocycle α)
    rw [pairingLeftCocycle_eq_coboundary_mul_pairingRightCocycle α⁻¹, inv_inv,
      ← mul_assoc (cocycleProd ν ξ), mul_comm (cocycleProd ν ξ), mul_assoc]
    simp [map_mul]
  have hcoh := hcoh₁.trans hcoh₂
  exact GradedAlgEquiv.trans
    (GradedAlgEquiv.trans
      (coboundaryGradedAlgEquiv (tensorGrading ℬ 𝒞)
        (isCohomologous_iff_exists.mp hcoh).choose (isCohomologous_iff_exists.mp hcoh).choose_spec)
      (GradedAlgEquiv.symm (iteratedCocycleTwistGradedAlgEquiv (tensorGrading ℬ 𝒞)
        (cocycleProd ν ξ) (pairingRightCocycle α))))
    (twistGradedAlgEquiv (cocycleTwistProdGradedAlgEquiv ℬ 𝒞 ν ξ) (pairingRightCocycle α))

/-- Factorizable specialization: if `μ ∈ Z²(S × T, Fˣ)` is cohomologous to `cocycleProd ν ξ`, then
`(B ⊗[F] C)_μ` is isomorphic as an `(S × T)`-graded `F`-algebra to `B_ν ⊗[F] C_ξ`. -/
theorem nonempty_gradedAlgEquiv_tensorGrading_of_isCohomologous_cocycleProd
    {μ : MonoidTwoCocycle (S × T) Fˣ} {ν : MonoidTwoCocycle S Fˣ} {ξ : MonoidTwoCocycle T Fˣ}
    (h : IsCohomologous μ (cocycleProd ν ξ)) :
    Nonempty (CocycleTwist.grade (tensorGrading ℬ 𝒞) μ ≃ₐᵍ[F]
      tensorGrading (CocycleTwist.grade ℬ ν) (CocycleTwist.grade 𝒞 ξ)) := by
  obtain ⟨e⟩ := nonempty_gradedAlgEquiv_of_isCohomologous (tensorGrading ℬ 𝒞) h
  exact ⟨GradedAlgEquiv.trans e (cocycleTwistProdGradedAlgEquiv ℬ 𝒞 ν ξ)⟩

/-- Every twist of `B ⊗[F] C` by a factorizable cocycle `μ ∈ Z²(S × T, Fˣ)` is isomorphic as an
`(S × T)`-graded `F`-algebra to a classical tensor product `B_ν ⊗[F] C_ξ`. -/
theorem exists_gradedAlgEquiv_tensorGrading_of_isFactorizable
    {μ : MonoidTwoCocycle (S × T) Fˣ} (hμ : IsFactorizable μ) :
    ∃ (ν : MonoidTwoCocycle S Fˣ) (ξ : MonoidTwoCocycle T Fˣ),
      Nonempty (CocycleTwist.grade (tensorGrading ℬ 𝒞) μ ≃ₐᵍ[F]
        tensorGrading (CocycleTwist.grade ℬ ν) (CocycleTwist.grade 𝒞 ξ)) := by
  obtain ⟨ν, ξ, h⟩ := hμ
  exact ⟨ν, ξ, nonempty_gradedAlgEquiv_tensorGrading_of_isCohomologous_cocycleProd ℬ 𝒞 h⟩

end YamazakiTensorDecomposition

end Papers.arxiv_2501_08942
