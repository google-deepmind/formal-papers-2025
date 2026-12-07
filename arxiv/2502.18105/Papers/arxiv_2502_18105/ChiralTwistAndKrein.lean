module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.TwistedSpectralTriple
public import Mathlib.Algebra.Star.Prod
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Chiral Twist by Grading, `B(H)`-Regularity, and Krein Inner Products

Formalization of the chiral twist construction (end of §2.1) and Section 2.2 of Gaston
Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative twisted spectral triple*
(`arXiv:2502.18105v3`):

1. Chiral projections `p₊, p₋`, chiral representation `chiralRep`, canonical isomorphism
   `B ⊗[ℂ] (ℂ × ℂ) ≃⋆ₐ[ℂ] B × B`, and `twistByGrading` on `(A × A, H, D, ρ)`.
2. `B(H)`-regularity `IsBRegular`, involutivity for `⋆`-automorphisms, Schur's lemma on `B(H)`,
   and the characterization `isBRegular_innerConjAut_iff`: `O ↦ K O K†` is `B(H)`-regular iff
   `K = exp(i θ) K†`.
3. Krein inner product `⟨x, y⟩_K := ⟨x, K y⟩`, `K`-adjoint `O^{+_K} := K O† K†`, fundamental
   twists `IsFundamentalTwist`, and `K`-unitarity `IsKUnitary`.

## Main declarations

* `Papers.arxiv_2502_18105.chiralProjPos`, `Papers.arxiv_2502_18105.chiralProjNeg`,
  `Papers.arxiv_2502_18105.chiralRep`, `Papers.arxiv_2502_18105.tensorProdTwoEquivProd`,
  `Papers.arxiv_2502_18105.twistByGrading`
* `Papers.arxiv_2502_18105.IsBRegular`, `Papers.arxiv_2502_18105.innerConjAut`,
  `Papers.arxiv_2502_18105.isBRegular_innerConjAut_iff`
* `Papers.arxiv_2502_18105.kreinInner`, `Papers.arxiv_2502_18105.twistAdjoint`,
  `Papers.arxiv_2502_18105.IsFundamentalTwist`, `Papers.arxiv_2502_18105.IsKUnitary`,
  `Papers.arxiv_2502_18105.kreinInner_conj_kUnitary`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §2.1 and §2.2
  (`\label{subsecFromTwToIndef}`,
  Definition Fundamental twist).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex Filter
open scoped InnerProductSpace ComplexStarModule TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 1. Twist by Grading on `A ⊗ ℂ² ≃ A × A` (§2.1 `EqactionRho`) -/

section TwistByGrading

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Chiral projection `p₊ = (1 + Γ) / 2` of an even spectral triple. -/
@[expose] def chiralProjPos (E : TauCeti.EvenSpectralTriple A H) : H →L[ℂ] H :=
  ((2 : ℂ)⁻¹) • (1 + E.grading)

/-- Chiral projection `p₋ = (1 - Γ) / 2` of an even spectral triple. -/
@[expose] def chiralProjNeg (E : TauCeti.EvenSpectralTriple A H) : H →L[ℂ] H :=
  ((2 : ℂ)⁻¹) • (1 - E.grading)

/-- Definitional unfolding of `chiralProjPos`. -/
theorem chiralProjPos_def (E : TauCeti.EvenSpectralTriple A H) :
    chiralProjPos E = ((2 : ℂ)⁻¹) • (1 + E.grading) := rfl

/-- Definitional unfolding of `chiralProjNeg`. -/
theorem chiralProjNeg_def (E : TauCeti.EvenSpectralTriple A H) :
    chiralProjNeg E = ((2 : ℂ)⁻¹) • (1 - E.grading) := rfl

@[simp] theorem chiralProjPos_add_chiralProjNeg (E : TauCeti.EvenSpectralTriple A H) :
    chiralProjPos E + chiralProjNeg E = 1 := by
  rw [chiralProjPos_def, chiralProjNeg_def, ← smul_add]
  have h : (1 + E.grading) + (1 - E.grading) = (2 : ℂ) • (1 : H →L[ℂ] H) := by
    rw [two_smul]; abel
  rw [h, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

@[simp] theorem chiralProjPos_mul_self (E : TauCeti.EvenSpectralTriple A H) :
    chiralProjPos E * chiralProjPos E = chiralProjPos E := by
  rw [chiralProjPos_def, smul_mul_smul_comm, add_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, E.grading_mul_grading]
  have h : ((1 : H →L[ℂ] H) + E.grading) + (E.grading + 1) = (2 : ℂ) • (1 + E.grading) := by
    rw [two_smul]; abel
  rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]

@[simp] theorem chiralProjNeg_mul_self (E : TauCeti.EvenSpectralTriple A H) :
    chiralProjNeg E * chiralProjNeg E = chiralProjNeg E := by
  rw [chiralProjNeg_def, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub]
  simp only [one_mul, mul_one, E.grading_mul_grading]
  have h : ((1 : H →L[ℂ] H) - E.grading) - (E.grading - 1) = (2 : ℂ) • (1 - E.grading) := by
    rw [two_smul]; abel
  rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]

@[simp] theorem chiralProjPos_mul_chiralProjNeg (E : TauCeti.EvenSpectralTriple A H) :
    chiralProjPos E * chiralProjNeg E = 0 := by
  rw [chiralProjPos_def, chiralProjNeg_def, smul_mul_smul_comm, add_mul, mul_sub, mul_sub]
  simp only [one_mul, mul_one, E.grading_mul_grading]
  have h : ((1 : H →L[ℂ] H) - E.grading) + (E.grading - 1) = 0 := by abel
  rw [h, smul_zero]

@[simp] theorem chiralProjNeg_mul_chiralProjPos (E : TauCeti.EvenSpectralTriple A H) :
    chiralProjNeg E * chiralProjPos E = 0 := by
  rw [chiralProjPos_def, chiralProjNeg_def, smul_mul_smul_comm, sub_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, E.grading_mul_grading]
  have h : ((1 : H →L[ℂ] H) + E.grading) - (E.grading + 1) = 0 := by abel
  rw [h, smul_zero]

@[simp] theorem star_chiralProjPos (E : TauCeti.EvenSpectralTriple A H) :
    star (chiralProjPos E) = chiralProjPos E := by
  rw [chiralProjPos_def, star_smul, star_add, star_one, E.star_grading, Complex.star_def,
    map_inv₀, map_ofNat]

@[simp] theorem star_chiralProjNeg (E : TauCeti.EvenSpectralTriple A H) :
    star (chiralProjNeg E) = chiralProjNeg E := by
  rw [chiralProjNeg_def, star_smul, star_sub, star_one, E.star_grading, Complex.star_def,
    map_inv₀, map_ofNat]

private theorem commute_chiralProjPos_rep (E : TauCeti.EvenSpectralTriple A H) (a : A) :
    Commute (chiralProjPos E) (E.rep a) := by
  rw [chiralProjPos_def]
  exact ((Commute.one_left _).add_left (E.commute_grading_rep a)).smul_left _

private theorem commute_chiralProjNeg_rep (E : TauCeti.EvenSpectralTriple A H) (a : A) :
    Commute (chiralProjNeg E) (E.rep a) := by
  rw [chiralProjNeg_def]
  exact ((Commute.one_left _).sub_left (E.commute_grading_rep a)).smul_left _

/-- The **chiral representation** `π(a₁, a₂) := p₊ π₀(a₁) + p₋ π₀(a₂)` (`EqRhogen`). -/
@[expose] def chiralRep (E : TauCeti.EvenSpectralTriple A H) : A × A →⋆ₙₐ[ℂ] H →L[ℂ] H where
  toFun p := chiralProjPos E * E.rep p.1 + chiralProjNeg E * E.rep p.2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; abel
  map_smul' c p := by
    change chiralProjPos E * E.rep (c • p.1) + chiralProjNeg E * E.rep (c • p.2) =
      c • (chiralProjPos E * E.rep p.1 + chiralProjNeg E * E.rep p.2)
    simp only [map_smul, mul_smul_comm, smul_add]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    have h1 : (chiralProjPos E * E.rep p.1) * (chiralProjPos E * E.rep q.1) =
        chiralProjPos E * (E.rep p.1 * E.rep q.1) := by
      calc (chiralProjPos E * E.rep p.1) * (chiralProjPos E * E.rep q.1)
          = chiralProjPos E * (E.rep p.1 * chiralProjPos E) * E.rep q.1 := by
            simp only [mul_assoc]
        _ = chiralProjPos E * (chiralProjPos E * E.rep p.1) * E.rep q.1 := by
            rw [(commute_chiralProjPos_rep E p.1).eq]
        _ = (chiralProjPos E * chiralProjPos E) * (E.rep p.1 * E.rep q.1) := by
            simp only [mul_assoc]
        _ = chiralProjPos E * (E.rep p.1 * E.rep q.1) := by rw [chiralProjPos_mul_self]
    have h2 : (chiralProjPos E * E.rep p.1) * (chiralProjNeg E * E.rep q.2) = 0 := by
      calc (chiralProjPos E * E.rep p.1) * (chiralProjNeg E * E.rep q.2)
          = chiralProjPos E * (E.rep p.1 * chiralProjNeg E) * E.rep q.2 := by
            simp only [mul_assoc]
        _ = chiralProjPos E * (chiralProjNeg E * E.rep p.1) * E.rep q.2 := by
            rw [(commute_chiralProjNeg_rep E p.1).eq]
        _ = (chiralProjPos E * chiralProjNeg E) * (E.rep p.1 * E.rep q.2) := by
            simp only [mul_assoc]
        _ = 0 := by rw [chiralProjPos_mul_chiralProjNeg, zero_mul]
    have h3 : (chiralProjNeg E * E.rep p.2) * (chiralProjPos E * E.rep q.1) = 0 := by
      calc (chiralProjNeg E * E.rep p.2) * (chiralProjPos E * E.rep q.1)
          = chiralProjNeg E * (E.rep p.2 * chiralProjPos E) * E.rep q.1 := by
            simp only [mul_assoc]
        _ = chiralProjNeg E * (chiralProjPos E * E.rep p.2) * E.rep q.1 := by
            rw [(commute_chiralProjPos_rep E p.2).eq]
        _ = (chiralProjNeg E * chiralProjPos E) * (E.rep p.2 * E.rep q.1) := by
            simp only [mul_assoc]
        _ = 0 := by rw [chiralProjNeg_mul_chiralProjPos, zero_mul]
    have h4 : (chiralProjNeg E * E.rep p.2) * (chiralProjNeg E * E.rep q.2) =
        chiralProjNeg E * (E.rep p.2 * E.rep q.2) := by
      calc (chiralProjNeg E * E.rep p.2) * (chiralProjNeg E * E.rep q.2)
          = chiralProjNeg E * (E.rep p.2 * chiralProjNeg E) * E.rep q.2 := by
            simp only [mul_assoc]
        _ = chiralProjNeg E * (chiralProjNeg E * E.rep p.2) * E.rep q.2 := by
            rw [(commute_chiralProjNeg_rep E p.2).eq]
        _ = (chiralProjNeg E * chiralProjNeg E) * (E.rep p.2 * E.rep q.2) := by
            simp only [mul_assoc]
        _ = chiralProjNeg E * (E.rep p.2 * E.rep q.2) := by rw [chiralProjNeg_mul_self]
    rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add]
  map_star' p := by
    simp only [Prod.fst_star, Prod.snd_star, star_add, star_mul,
      star_chiralProjPos, star_chiralProjNeg]
    rw [← map_star E.rep, ← map_star E.rep, (commute_chiralProjPos_rep E (star p.1)).eq,
      (commute_chiralProjNeg_rep E (star p.2)).eq]

/-- Evaluation of `chiralRep E` at `(a₁, a₂)`. -/
@[simp] theorem chiralRep_apply (E : TauCeti.EvenSpectralTriple A H) (a₁ a₂ : A) :
    chiralRep E (a₁, a₂) = chiralProjPos E * E.rep a₁ + chiralProjNeg E * E.rep a₂ := rfl

private theorem chiralProjPos_mem_domain (E : TauCeti.EvenSpectralTriple A H)
    (x : E.dirac.domain) : chiralProjPos E x ∈ E.dirac.domain := by
  rw [chiralProjPos_def]
  change ((2 : ℂ)⁻¹) • ((x : H) + E.grading x) ∈ E.dirac.domain
  exact E.dirac.domain.smul_mem _ (E.dirac.domain.add_mem x.2 (E.grading_mem_domain x))

private theorem chiralProjNeg_mem_domain (E : TauCeti.EvenSpectralTriple A H)
    (x : E.dirac.domain) : chiralProjNeg E x ∈ E.dirac.domain := by
  rw [chiralProjNeg_def]
  change ((2 : ℂ)⁻¹) • ((x : H) - E.grading x) ∈ E.dirac.domain
  exact E.dirac.domain.smul_mem _ (E.dirac.domain.sub_mem x.2 (E.grading_mem_domain x))

private theorem dirac_chiralProjPos (E : TauCeti.EvenSpectralTriple A H) (x : E.dirac.domain) :
    E.dirac ⟨chiralProjPos E x, chiralProjPos_mem_domain E x⟩ =
      chiralProjNeg E (E.dirac x) := by
  have hsub : (⟨chiralProjPos E x, chiralProjPos_mem_domain E x⟩ : E.dirac.domain) =
      ((2 : ℂ)⁻¹) • (x + ⟨E.grading x, E.grading_mem_domain x⟩) := by
    ext; simp [chiralProjPos_def]
  rw [hsub, E.dirac.map_smul, E.dirac.map_add, E.dirac_grading x, chiralProjNeg_def]
  simp [sub_eq_add_neg]

private theorem dirac_chiralProjNeg (E : TauCeti.EvenSpectralTriple A H) (x : E.dirac.domain) :
    E.dirac ⟨chiralProjNeg E x, chiralProjNeg_mem_domain E x⟩ =
      chiralProjPos E (E.dirac x) := by
  have hsub : (⟨chiralProjNeg E x, chiralProjNeg_mem_domain E x⟩ : E.dirac.domain) =
      ((2 : ℂ)⁻¹) • (x - ⟨E.grading x, E.grading_mem_domain x⟩) := by
    ext; simp [chiralProjNeg_def]
  rw [hsub, E.dirac.map_smul, E.dirac.map_sub, E.dirac_grading x, chiralProjPos_def]
  simp [sub_neg_eq_add]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Swap endomorphism `(a₁, a₂) ↦ (a₂, a₁)` on `B × B` (`EqactionRho`). -/
@[expose] def prodSwapNonUnitalAlgHom (R : Type*) {B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring B] [Module R B] : B × B →ₙₐ[R] B × B where
  toFun := Prod.swap
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem prodSwapNonUnitalAlgHom_apply {R B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring B] [Module R B] (a b : B) :
    prodSwapNonUnitalAlgHom R (B := B) (a, b) = (b, a) := rfl

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Swap automorphism `(a₁, a₂) ↦ (a₂, a₁)` on a unital algebra `B × B` (`EqactionRho`). -/
@[expose] def prodSwapAlgEquiv (R : Type*) {B : Type*} [CommSemiring R]
    [Semiring B] [Algebra R B] : (B × B) ≃ₐ[R] (B × B) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := Prod.swap_swap _
  right_inv _ := Prod.swap_swap _
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem prodSwapAlgEquiv_apply {R B : Type*} [CommSemiring R]
    [Semiring B] [Algebra R B] (a b : B) :
    prodSwapAlgEquiv R (B := B) (a, b) = (b, a) := rfl

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Canonical identification `B ⊗[ℂ] (ℂ × ℂ) ≃⋆ₐ[ℂ] B × B` for unital `ℂ`-algebras (`EqRhogen`). -/
@[expose] def tensorProdTwoEquivProd (B : Type*) [Semiring B] [Algebra ℂ B] [StarRing B]
    [StarModule ℂ B] :
    (B ⊗[ℂ] (ℂ × ℂ)) ≃⋆ₐ[ℂ] (B × B) :=
  let toAlg : B ⊗[ℂ] (ℂ × ℂ) →ₐ[ℂ] B × B :=
    Algebra.TensorProduct.lift
      (AlgHom.prod (AlgHom.id ℂ B) (AlgHom.id ℂ B))
      (AlgHom.prod (Algebra.ofId ℂ B |>.comp (AlgHom.fst ℂ ℂ ℂ))
        (Algebra.ofId ℂ B |>.comp (AlgHom.snd ℂ ℂ ℂ)))
      fun b z ↦ by
        ext <;> simp [Algebra.commutes]
  { toFun := toAlg
    invFun p := p.1 ⊗ₜ[ℂ] (1, 0) + p.2 ⊗ₜ[ℂ] (0, 1)
    left_inv x := by
      induction x using TensorProduct.inductionOn with
      | tmul b z =>
          rcases z with ⟨z₁, z₂⟩
          have hz : (z₁, z₂) = z₁ • ((1 : ℂ), (0 : ℂ)) + z₂ • ((0 : ℂ), (1 : ℂ)) := by
            ext <;> simp
          conv_rhs =>
            rw [hz, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul', TensorProduct.smul_tmul']
          simp only [toAlg, Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply,
            AlgHom.coe_comp, Function.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply,
            AlgHom.coe_id, id_eq, Algebra.ofId_apply, Prod.fst_mul, Prod.snd_mul]
          rw [← Algebra.commutes z₁ b, ← Algebra.commutes z₂ b,
            ← Algebra.smul_def, ← Algebra.smul_def]
      | add x y hx hy =>
          rw [map_add]
          dsimp only at hx hy
          change ((toAlg x).1 + (toAlg y).1) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ)) +
              ((toAlg x).2 + (toAlg y).2) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ)) = x + y
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul, add_add_add_comm, hx, hy]
    right_inv p := by
      rcases p with ⟨b₁, b₂⟩
      ext <;> simp [toAlg, Algebra.TensorProduct.lift_tmul]
    map_mul' := toAlg.map_mul
    map_add' := toAlg.map_add
    map_smul' c x := map_smul toAlg c x
    map_star' x := by
      induction x using TensorProduct.inductionOn with
      | tmul b z =>
          rcases z with ⟨z₁, z₂⟩
          ext <;> simp [toAlg, Algebra.TensorProduct.lift_tmul, Algebra.algebraMap_eq_smul_one,
            star_smul]
      | add x y hx hy => simp [map_add, hx, hy] }

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
@[simp] theorem tensorProdTwoEquivProd_tmul (B : Type*) [Semiring B] [Algebra ℂ B]
    [StarRing B] [StarModule ℂ B] (b : B) (z₁ z₂ : ℂ) :
    tensorProdTwoEquivProd B (b ⊗ₜ[ℂ] (z₁, z₂)) = (z₁ • b, z₂ • b) := by
  ext <;> simp [tensorProdTwoEquivProd, Algebra.TensorProduct.lift_tmul,
    Algebra.algebraMap_eq_smul_one]

/-- **Twist by grading** (`EqactionRho`): from a compact graded spectral triple
`(A, H, D, Γ)`, build the twisted spectral triple `(A × A, H, D, ρ)` using the chiral
representation and `ρ(a₁, a₂) = (a₂, a₁)`. -/
@[expose] def twistByGrading (E : TauCeti.EvenSpectralTriple A H) (hC : E.IsCompact) :
    TwistedSpectralTriple (A × A) H where
  rep := chiralRep E
  dirac := E.dirac
  isSelfAdjoint_dirac := E.isSelfAdjoint_dirac
  hasCompactResolvent_dirac := hC
  twist := prodSwapNonUnitalAlgHom ℂ
  twistSymm := prodSwapNonUnitalAlgHom ℂ
  twist_twistSymm p := by rcases p with ⟨a₁, a₂⟩; rfl
  twistSymm_twist p := by rcases p with ⟨a₁, a₂⟩; rfl
  regular_twist p := by rcases p with ⟨a₁, a₂⟩; exact map_star (chiralRep E) (a₂, a₁)
  isTwistedOperatorLipschitz_rep p := by
    have hdom1 (x : E.dirac.domain) : E.rep p.1 x ∈ E.dirac.domain := E.rep_mem_domain p.1 x
    have hdom2 (x : E.dirac.domain) : E.rep p.2 x ∈ E.dirac.domain := E.rep_mem_domain p.2 x
    have hdom (x : E.dirac.domain) : chiralRep E p x ∈ E.dirac.domain := by
      change (chiralProjPos E * E.rep p.1 + chiralProjNeg E * E.rep p.2) (x : H) ∈ E.dirac.domain
      exact E.dirac.domain.add_mem (chiralProjPos_mem_domain E ⟨E.rep p.1 x, hdom1 x⟩)
        (chiralProjNeg_mem_domain E ⟨E.rep p.2 x, hdom2 x⟩)
    let K : H →L[ℂ] H :=
      chiralProjNeg E * E.commutator p.1 + chiralProjPos E * E.commutator p.2
    refine ⟨hdom, ‖K‖, norm_nonneg _, fun x ↦ ?_⟩
    have hid : E.dirac ⟨chiralRep E p x, hdom x⟩ -
        chiralRep E (prodSwapNonUnitalAlgHom ℂ p) (E.dirac x) = K (x : H) := by
      have hxsplit : (⟨chiralRep E p x, hdom x⟩ : E.dirac.domain) =
          ⟨chiralProjPos E (E.rep p.1 x), chiralProjPos_mem_domain E ⟨E.rep p.1 x, hdom1 x⟩⟩ +
          ⟨chiralProjNeg E (E.rep p.2 x), chiralProjNeg_mem_domain E ⟨E.rep p.2 x, hdom2 x⟩⟩ :=
        Subtype.ext rfl
      rw [hxsplit, E.dirac.map_add,
        dirac_chiralProjPos E ⟨E.rep p.1 x, hdom1 x⟩,
        dirac_chiralProjNeg E ⟨E.rep p.2 x, hdom2 x⟩]
      change chiralProjNeg E (E.dirac ⟨E.rep p.1 x, hdom1 x⟩) +
          chiralProjPos E (E.dirac ⟨E.rep p.2 x, hdom2 x⟩) -
          (chiralProjPos E (E.rep p.2 (E.dirac x)) + chiralProjNeg E (E.rep p.1 (E.dirac x))) =
        chiralProjNeg E (E.commutator p.1 (x : H)) + chiralProjPos E (E.commutator p.2 (x : H))
      rw [E.apply_commutator_domain p.1 x, E.apply_commutator_domain p.2 x,
        map_sub, map_sub]
      abel
    rw [hid]
    exact K.le_opNorm (x : H)

@[simp] theorem twistByGrading_rep (E : TauCeti.EvenSpectralTriple A H) (hC : E.IsCompact) :
    (twistByGrading E hC).rep = chiralRep E := rfl

@[simp] theorem twistByGrading_dirac (E : TauCeti.EvenSpectralTriple A H) (hC : E.IsCompact) :
    (twistByGrading E hC).dirac = E.dirac := rfl

@[simp] theorem twistByGrading_twist (E : TauCeti.EvenSpectralTriple A H) (hC : E.IsCompact) :
    (twistByGrading E hC).twist = prodSwapNonUnitalAlgHom ℂ := rfl

end TwistByGrading

/-! ### 2. `B(H)`-Regularity, Inner Twists, Krein Product, and `K`-Unitaries (§2.2) -/

section KreinAndFundamentalTwist

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An automorphism `ρ` of `B(H)` is **`B(H)`-regular** if `ρ(O*) = (ρ⁻¹(O))*` for all
`O : H →L[ℂ] H`. -/
@[expose] def IsBRegular [CompleteSpace H] (ρ : (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ O : H →L[ℂ] H, ρ (star O) = star (ρ.symm O)

/-- Definitional unfolding of `IsBRegular`. -/
theorem isBRegular_iff [CompleteSpace H] {ρ : (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H)} :
    IsBRegular ρ ↔ ∀ O : H →L[ℂ] H, ρ (star O) = star (ρ.symm O) := Iff.rfl

/-- If `ρ` is a `B(H)`-regular `⋆`-automorphism, then `ρ² = id` (§2.2). -/
theorem involutive_of_isBRegular_of_isStar [CompleteSpace H]
    (ρ : (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H))
    (hreg : IsBRegular ρ) (hstar : ∀ O, ρ (star O) = star (ρ O)) (O : H →L[ℂ] H) :
    ρ (ρ O) = O := by
  have h1 : star (ρ.symm O) = star (ρ O) := (hreg O).symm.trans (hstar O)
  have h2 : ρ.symm O = ρ O := star_injective h1
  calc ρ (ρ O) = ρ (ρ.symm O) := congrArg ρ h2.symm
    _ = O := ρ.apply_symm_apply O

/-- The inner `⋆`-automorphism `ρ(O) := K * O * star K` implemented by a unitary `K`. -/
@[expose] def innerConjAut [CompleteSpace H] (K : unitary (H →L[ℂ] H)) :
    (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H) :=
  (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) K).toAlgEquiv

@[simp] theorem innerConjAut_apply [CompleteSpace H] (K : unitary (H →L[ℂ] H))
    (O : H →L[ℂ] H) :
    innerConjAut K O = (K : H →L[ℂ] H) * O * star (K : H →L[ℂ] H) := rfl

@[simp] theorem innerConjAut_symm_apply [CompleteSpace H] (K : unitary (H →L[ℂ] H))
    (O : H →L[ℂ] H) :
    (innerConjAut K).symm O = star (K : H →L[ℂ] H) * O * (K : H →L[ℂ] H) := rfl

theorem innerConjAut_star [CompleteSpace H] (K : unitary (H →L[ℂ] H))
    (O : H →L[ℂ] H) :
    innerConjAut K (star O) = star (innerConjAut K O) :=
  map_star (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) K) O

/-- Schur's lemma on `B(H)`: an operator commuting with every bounded operator is a complex
scalar multiple of the identity. -/
theorem commute_all_iff_exists_smul_one [Nontrivial H] (A : H →L[ℂ] H) :
    (∀ T : H →L[ℂ] H, Commute A T) ↔ ∃ c : ℂ, A = c • 1 := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨c, hc⟩ T ↦ by rw [hc]; exact Algebra.commutes c T⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let r : ℂ := ⟪v₀, v₀⟫_ℂ
  have hr : r ≠ 0 := by rw [ne_eq, inner_self_eq_zero]; exact hv₀
  refine ⟨⟪v₀, A v₀⟫_ℂ / r, ContinuousLinearMap.ext fun w ↦ ?_⟩
  let T : H →L[ℂ] H := ContinuousLinearMap.smulRight (innerSL ℂ v₀) w
  have h := congrArg (fun L : H →L[ℂ] H ↦ L v₀) (hcomm T).eq
  change A (r • w) = ⟪v₀, A v₀⟫_ℂ • w at h
  rw [A.map_smul] at h
  calc A w = (r⁻¹ * r) • A w := by rw [inv_mul_cancel₀ hr, one_smul]
    _ = r⁻¹ • (r • A w) := (smul_smul _ _ _).symm
    _ = r⁻¹ • (⟪v₀, A v₀⟫_ℂ • w) := by rw [h]
    _ = ((⟪v₀, A v₀⟫_ℂ / r) • (1 : H →L[ℂ] H)) w := by
        rw [smul_smul, div_eq_inv_mul, mul_comm]; rfl

/-- For a unitary `K` on a nontrivial Hilbert space, `innerConjAut K` is `B(H)`-regular if and
only if `K = exp(i θ) K†` for some `θ : ℝ` (`EqFormTw`). -/
theorem isBRegular_innerConjAut_iff [CompleteSpace H] [Nontrivial H]
    (K : unitary (H →L[ℂ] H)) :
    IsBRegular (innerConjAut K) ↔
      ∃ θ : ℝ, (K : H →L[ℂ] H) = Complex.exp (θ * Complex.I) • star (K : H →L[ℂ] H) := by
  have hK1 : (K : H →L[ℂ] H) * star (K : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self K
  have hK2 : star (K : H →L[ℂ] H) * (K : H →L[ℂ] H) = 1 := Unitary.coe_star_mul_self K
  constructor
  · intro hreg
    have hcomm : ∀ T : H →L[ℂ] H, Commute ((K : H →L[ℂ] H) * (K : H →L[ℂ] H)) T := by
      intro T
      have h := hreg (star T)
      simp only [innerConjAut_apply, innerConjAut_symm_apply, star_mul, star_star, mul_assoc] at h
      have h' : (K : H →L[ℂ] H) * (T * star (K : H →L[ℂ] H)) =
          star (K : H →L[ℂ] H) * (T * (K : H →L[ℂ] H)) := h
      calc ((K : H →L[ℂ] H) * (K : H →L[ℂ] H)) * T
          = (K : H →L[ℂ] H) * ((K : H →L[ℂ] H) * T * (star (K : H →L[ℂ] H) *
              (K : H →L[ℂ] H))) := by rw [hK2, mul_one, mul_assoc]
        _ = (K : H →L[ℂ] H) * (((K : H →L[ℂ] H) * (T * star (K : H →L[ℂ] H))) *
              (K : H →L[ℂ] H)) := by simp only [mul_assoc]
        _ = (K : H →L[ℂ] H) * ((star (K : H →L[ℂ] H) * (T * (K : H →L[ℂ] H))) *
              (K : H →L[ℂ] H)) := by rw [h']
        _ = T * ((K : H →L[ℂ] H) * (K : H →L[ℂ] H)) := by
            simp only [← mul_assoc, hK1, one_mul]
    obtain ⟨α, hα⟩ := (commute_all_iff_exists_smul_one _).mp hcomm
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have hnorm : ‖α‖ = 1 := by
      have h1 : ‖((K : H →L[ℂ] H) * (K : H →L[ℂ] H)) v₀‖ = ‖v₀‖ := by
        change ‖(K : H →L[ℂ] H) ((K : H →L[ℂ] H) v₀)‖ = ‖v₀‖
        rw [Unitary.norm_map, Unitary.norm_map]
      have h2 : ‖(α • (1 : H →L[ℂ] H)) v₀‖ = ‖α‖ * ‖v₀‖ := by simp [norm_smul]
      rw [hα, h2] at h1
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv₀) (h1.trans (one_mul _).symm)
    refine ⟨Complex.arg α, ?_⟩
    have hexp : Complex.exp (Complex.arg α * Complex.I) = α := by
      have h := Complex.norm_mul_exp_arg_mul_I α
      rw [hnorm, Complex.ofReal_one, one_mul] at h
      exact h
    calc (K : H →L[ℂ] H) = ((K : H →L[ℂ] H) * (K : H →L[ℂ] H)) * star (K : H →L[ℂ] H) := by
          rw [mul_assoc, hK1, mul_one]
      _ = (α • (1 : H →L[ℂ] H)) * star (K : H →L[ℂ] H) := by rw [hα]
      _ = α • star (K : H →L[ℂ] H) := by simp
      _ = Complex.exp (Complex.arg α * Complex.I) • star (K : H →L[ℂ] H) := by rw [hexp]
  · rintro ⟨θ, hθ⟩ O
    simp only [innerConjAut_apply, innerConjAut_symm_apply, star_mul, star_star]
    have hstarK : star (K : H →L[ℂ] H) =
        Complex.exp (-(θ * Complex.I)) • (K : H →L[ℂ] H) := by
      conv_lhs => rw [hθ]
      rw [star_smul, star_star, Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    calc (K : H →L[ℂ] H) * star O * star (K : H →L[ℂ] H)
        = (Complex.exp (θ * Complex.I) • star (K : H →L[ℂ] H)) * star O *
            (Complex.exp (-(θ * Complex.I)) • (K : H →L[ℂ] H)) := by
          conv_lhs => lhs; lhs; rw [hθ]
          conv_lhs => rhs; rw [hstarK]
      _ = (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I))) •
            (star (K : H →L[ℂ] H) * star O * (K : H →L[ℂ] H)) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (Complex.exp _)]
      _ = star (K : H →L[ℂ] H) * (star O * (K : H →L[ℂ] H)) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul, mul_assoc]

/-- The **`K`-inner product** `⟨x, y⟩_K := ⟨x, K y⟩` (`Eqtwprod`). -/
@[expose] def kreinInner (K : H →L[ℂ] H) (x y : H) : ℂ := ⟪x, K y⟫_ℂ

/-- Definitional unfolding of `kreinInner`. -/
theorem kreinInner_def (K : H →L[ℂ] H) (x y : H) : kreinInner K x y = ⟪x, K y⟫_ℂ := rfl

@[simp] theorem kreinInner_add_left (K : H →L[ℂ] H) (x₁ x₂ y : H) :
    kreinInner K (x₁ + x₂) y = kreinInner K x₁ y + kreinInner K x₂ y :=
  inner_add_left x₁ x₂ (K y)

@[simp] theorem kreinInner_add_right (K : H →L[ℂ] H) (x y₁ y₂ : H) :
    kreinInner K x (y₁ + y₂) = kreinInner K x y₁ + kreinInner K x y₂ := by
  simp [kreinInner_def, inner_add_right]

@[simp] theorem kreinInner_smul_left (K : H →L[ℂ] H) (c : ℂ) (x y : H) :
    kreinInner K (c • x) y = starRingEnd ℂ c * kreinInner K x y :=
  inner_smul_left x (K y) c

@[simp] theorem kreinInner_smul_right (K : H →L[ℂ] H) (c : ℂ) (x y : H) :
    kreinInner K x (c • y) = c * kreinInner K x y := by
  simp [kreinInner_def, inner_smul_right]

section CompleteKrein

variable [CompleteSpace H]

/-- The **`K`-adjoint** `O^{+_K} := K O† K† = ρ(O)†`. -/
@[expose] def twistAdjoint (K O : H →L[ℂ] H) : H →L[ℂ] H := K * star O * star K

/-- Definitional unfolding of `twistAdjoint`. -/
theorem twistAdjoint_def (K O : H →L[ℂ] H) : twistAdjoint K O = K * star O * star K := rfl

/-- Adjoint relation `⟨x, O y⟩_K = ⟨O^{+_K} x, y⟩_K` for unitary `K`. -/
theorem kreinInner_apply_right (K : unitary (H →L[ℂ] H)) (O : H →L[ℂ] H) (x y : H) :
    kreinInner (K : H →L[ℂ] H) x (O y) =
      kreinInner (K : H →L[ℂ] H) (twistAdjoint (K : H →L[ℂ] H) O x) y := by
  rw [kreinInner_def, kreinInner_def, twistAdjoint_def]
  calc ⟪x, (K : H →L[ℂ] H) (O y)⟫_ℂ
      = ⟪x, ((K : H →L[ℂ] H) * O) y⟫_ℂ := rfl
    _ = ⟪ContinuousLinearMap.adjoint ((K : H →L[ℂ] H) * O) x, y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ y x).symm
    _ = ⟪(star O * star (K : H →L[ℂ] H)) x, y⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_mul]
    _ = ⟪(K : H →L[ℂ] H) ((star O * star (K : H →L[ℂ] H)) x), (K : H →L[ℂ] H) y⟫_ℂ :=
        (Unitary.inner_map_map K _ y).symm
    _ = ⟪((K : H →L[ℂ] H) * star O * star (K : H →L[ℂ] H)) x, (K : H →L[ℂ] H) y⟫_ℂ := by
        simp only [mul_assoc]; rfl

/-- Left and right `K`-adjoints coincide on `B(H)` iff `innerConjAut K` is `B(H)`-regular
(for unitary `K`). -/
theorem twistAdjoint_left_right_iff (K : unitary (H →L[ℂ] H)) :
    (∀ O x y, kreinInner (K : H →L[ℂ] H) (O x) y =
        kreinInner (K : H →L[ℂ] H) x (twistAdjoint (K : H →L[ℂ] H) O y)) ↔
      IsBRegular (innerConjAut K) := by
  have hK1 : (K : H →L[ℂ] H) * star (K : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self K
  have hK2 : star (K : H →L[ℂ] H) * (K : H →L[ℂ] H) = 1 := Unitary.coe_star_mul_self K
  constructor
  · intro h O
    simp only [innerConjAut_apply, innerConjAut_symm_apply, star_mul, star_star]
    have hxy := fun x y ↦ h O x y
    have hop : star O * (K : H →L[ℂ] H) =
        (K : H →L[ℂ] H) * twistAdjoint (K : H →L[ℂ] H) O := by
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
      have hx := hxy x y
      rw [kreinInner_def, kreinInner_def] at hx
      calc ⟪x, (star O * (K : H →L[ℂ] H)) y⟫_ℂ
          = ⟪x, (star O) ((K : H →L[ℂ] H) y)⟫_ℂ := rfl
        _ = ⟪O x, (K : H →L[ℂ] H) y⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right O x ((K : H →L[ℂ] H) y)
        _ = ⟪x, (K : H →L[ℂ] H) (twistAdjoint (K : H →L[ℂ] H) O y)⟫_ℂ := hx
        _ = ⟪x, ((K : H →L[ℂ] H) * twistAdjoint (K : H →L[ℂ] H) O) y⟫_ℂ := rfl
    have hmul := congrArg (fun T ↦ star (K : H →L[ℂ] H) * T) hop
    rw [← mul_assoc (star (K : H →L[ℂ] H)) (K : H →L[ℂ] H), hK2, one_mul,
      twistAdjoint_def] at hmul
    simpa only [mul_assoc] using hmul.symm
  · intro hreg O x y
    have hsym := hreg O
    simp only [innerConjAut_apply, innerConjAut_symm_apply, star_mul, star_star] at hsym
    have hop : star O * (K : H →L[ℂ] H) =
        (K : H →L[ℂ] H) * twistAdjoint (K : H →L[ℂ] H) O := by
      rw [twistAdjoint_def]
      calc star O * (K : H →L[ℂ] H)
          = ((K : H →L[ℂ] H) * star (K : H →L[ℂ] H)) * (star O * (K : H →L[ℂ] H)) := by
            rw [hK1, one_mul]
        _ = (K : H →L[ℂ] H) * (star (K : H →L[ℂ] H) * (star O * (K : H →L[ℂ] H))) := by
            simp only [mul_assoc]
        _ = (K : H →L[ℂ] H) * ((K : H →L[ℂ] H) * star O * star (K : H →L[ℂ] H)) := by
            rw [← hsym]
    calc kreinInner (K : H →L[ℂ] H) (O x) y
        = ⟪O x, (K : H →L[ℂ] H) y⟫_ℂ := rfl
      _ = ⟪x, (star O) ((K : H →L[ℂ] H) y)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint]
          exact (ContinuousLinearMap.adjoint_inner_right O x ((K : H →L[ℂ] H) y)).symm
      _ = ⟪x, (star O * (K : H →L[ℂ] H)) y⟫_ℂ := rfl
      _ = ⟪x, ((K : H →L[ℂ] H) * twistAdjoint (K : H →L[ℂ] H) O) y⟫_ℂ := by rw [hop]
      _ = kreinInner (K : H →L[ℂ] H) x (twistAdjoint (K : H →L[ℂ] H) O y) := rfl

/-- The `K`-inner product is Hermitian if and only if `K` is self-adjoint (`L684`). -/
theorem isHermitian_kreinInner_iff (K : H →L[ℂ] H) :
    (∀ x y : H, kreinInner K x y = starRingEnd ℂ (kreinInner K y x)) ↔ IsSelfAdjoint K := by
  constructor
  · intro h
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc ⟪K x, y⟫_ℂ = starRingEnd ℂ ⟪y, K x⟫_ℂ := (inner_conj_symm (K x) y).symm
      _ = starRingEnd ℂ (kreinInner K y x) := rfl
      _ = kreinInner K x y := (h x y).symm
      _ = ⟪x, K y⟫_ℂ := rfl
  · intro hK x y
    calc kreinInner K x y = ⟪x, K y⟫_ℂ := rfl
      _ = ⟪x, (star K) y⟫_ℂ := by rw [hK.star_eq]
      _ = ⟪K x, y⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = starRingEnd ℂ ⟪y, K x⟫_ℂ := (inner_conj_symm (K x) y).symm
      _ = starRingEnd ℂ (kreinInner K y x) := rfl

/-- A **fundamental twist** (`Def` Fundamental twist, `L687–689`) is a unitary operator
`K : H →L[ℂ] H` satisfying `K = K†` (hence `K² = 1`). -/
@[expose] def IsFundamentalTwist (K : H →L[ℂ] H) : Prop :=
  K ∈ unitary (H →L[ℂ] H) ∧ IsSelfAdjoint K

/-- Definitional characterization of `IsFundamentalTwist`. -/
theorem isFundamentalTwist_iff {K : H →L[ℂ] H} :
    IsFundamentalTwist K ↔ K ∈ unitary (H →L[ℂ] H) ∧ IsSelfAdjoint K := Iff.rfl

/-- A fundamental twist satisfies `K * K = 1`. -/
theorem IsFundamentalTwist.mul_self {K : H →L[ℂ] H} (hK : IsFundamentalTwist K) :
    K * K = 1 := by
  have hm := Unitary.mem_iff.mp hK.1
  rw [hK.2.star_eq] at hm
  exact hm.1

/-- A fundamental twist gives `twistAdjoint K O = K * star O * K`. -/
theorem IsFundamentalTwist.twistAdjoint_eq {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (O : H →L[ℂ] H) : twistAdjoint K O = K * star O * K := by
  rw [twistAdjoint_def, hK.2.star_eq]

/-- `twistAdjoint K` is an involution when `K` is a fundamental twist (`L656`). -/
@[simp] theorem IsFundamentalTwist.twistAdjoint_twistAdjoint {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (O : H →L[ℂ] H) :
    twistAdjoint K (twistAdjoint K O) = O := by
  rw [hK.twistAdjoint_eq, hK.twistAdjoint_eq, star_mul, star_mul, star_star, hK.2.star_eq]
  simp only [mul_assoc, hK.mul_self, mul_one]
  rw [← mul_assoc, hK.mul_self, one_mul]

/-- For a fundamental twist `K ≠ ±1`, the Krein inner product is indefinite (`L684`). -/
theorem IsFundamentalTwist.exists_pos_and_neg_of_ne_pm_one {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (hne1 : K ≠ 1) (hneneg1 : K ≠ -1) :
    (∃ x : H, 0 < (kreinInner K x x).re) ∧ (∃ y : H, (kreinInner K y y).re < 0) := by
  constructor
  · have hnz : (1 : H →L[ℂ] H) + K ≠ 0 := by
      intro h0
      exact hneneg1 (eq_neg_of_add_eq_zero_right h0)
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hnz
    set x := ((1 : H →L[ℂ] H) + K) v
    have hKx : K x = x := by
      change (K * (1 + K)) v = (1 + K) v
      rw [mul_add, mul_one, hK.mul_self, add_comm]
    refine ⟨x, ?_⟩
    rw [kreinInner_def, hKx, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · have hnz : (1 : H →L[ℂ] H) - K ≠ 0 := by
      intro h0
      exact hne1 (sub_eq_zero.mp h0).symm
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hnz
    set y := ((1 : H →L[ℂ] H) - K) v
    have hKy : K y = -y := by
      change (K * (1 - K)) v = -((1 - K) v)
      rw [mul_sub, mul_one, hK.mul_self]
      change K v - (1 : H →L[ℂ] H) v = -(v - K v)
      abel
    refine ⟨y, ?_⟩
    rw [kreinInner_def, hKy, inner_neg_right, Complex.neg_re,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- A bounded operator `U` is **`K`-unitary** (`U U^{+_K} = U^{+_K} U = 1`, `L677`). -/
@[expose] def IsKUnitary (K U : H →L[ℂ] H) : Prop :=
  U * twistAdjoint K U = 1 ∧ twistAdjoint K U * U = 1

/-- Definitional unfolding of `IsKUnitary`. -/
theorem isKUnitary_iff {K U : H →L[ℂ] H} :
    IsKUnitary K U ↔ U * twistAdjoint K U = 1 ∧ twistAdjoint K U * U = 1 := Iff.rfl

/-- For a fundamental twist `K`, `U` is `K`-unitary iff `U K U† = K` and `U† K U = K`
(`L847–854`), i.e., `U` and `U†` preserve `⟨·, ·⟩_K`. -/
theorem isKUnitary_iff_star_mul_K_mul {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (U : H →L[ℂ] H) :
    IsKUnitary K U ↔ U * K * star U = K ∧ star U * K * U = K := by
  rw [isKUnitary_iff, hK.twistAdjoint_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · calc U * K * star U = (U * (K * star U * K)) * K := by
            simp only [mul_assoc, hK.mul_self, mul_one]
        _ = K := by rw [h1, one_mul]
    · calc star U * K * U = K * ((K * star U * K) * U) := by
            simp only [← mul_assoc, hK.mul_self, one_mul]
        _ = K := by rw [h2, mul_one]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · calc U * (K * star U * K) = (U * K * star U) * K := by simp only [mul_assoc]
        _ = 1 := by rw [h1, hK.mul_self]
    · calc (K * star U * K) * U = K * (star U * K * U) := by simp only [mul_assoc]
        _ = 1 := by rw [h2, hK.mul_self]

/-- A `K`-unitary operator `U` preserves the Krein form under `ψ ↦ U ψ` and `O ↦ U O U^{+_K}`
(`L841`). -/
theorem kreinInner_conj_kUnitary {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    {U : H →L[ℂ] H} (hU : IsKUnitary K U) (O : H →L[ℂ] H) (x y : H) :
    kreinInner K (U x) ((U * O * twistAdjoint K U) (U y)) = kreinInner K x (O y) := by
  have hU' := (isKUnitary_iff_star_mul_K_mul hK U).mp hU
  rw [kreinInner_def, kreinInner_def]
  calc ⟪U x, K ((U * O * twistAdjoint K U) (U y))⟫_ℂ
      = ⟪x, ContinuousLinearMap.adjoint U (K ((U * O * twistAdjoint K U) (U y)))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right U x _).symm
    _ = ⟪x, ((star U * K * U) * O * (twistAdjoint K U * U)) y⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; simp only [mul_assoc]; rfl
    _ = ⟪x, K (O y)⟫_ℂ := by rw [hU'.2, hU.2, mul_one]; rfl

/-- Conversely, `U` preserves `kreinInner K` iff `star U * K * U = K` (`L848`). -/
theorem preserves_kreinInner_iff (K U : H →L[ℂ] H) :
    (∀ x y : H, kreinInner K (U x) (U y) = kreinInner K x y) ↔ star U * K * U = K := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    have hxy := h x y
    rw [kreinInner_def, kreinInner_def] at hxy
    calc ⟪x, (star U * K * U) y⟫_ℂ
        = ⟪x, ContinuousLinearMap.adjoint U (K (U y))⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint]; simp only [mul_assoc]; rfl
      _ = ⟪U x, K (U y)⟫_ℂ := ContinuousLinearMap.adjoint_inner_right U x _
      _ = ⟪x, K y⟫_ℂ := hxy
  · intro h x y
    rw [kreinInner_def, kreinInner_def, ← ContinuousLinearMap.adjoint_inner_right U,
      ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪x, (star U * K * U) y⟫_ℂ = ⟪x, K y⟫_ℂ
    rw [h]

end CompleteKrein

end KreinAndFundamentalTwist

end Papers.arxiv_2502_18105
