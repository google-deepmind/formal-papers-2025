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
public import Papers.arxiv_2502_18105.ChiralTwistAndKrein
public import Papers.arxiv_2502_18105.TwistedRealAndClifford
public import Papers.arxiv_2502_18105.PseudoRiemannianTriple
public import Papers.arxiv_2502_18105.KreinMorphism
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic

import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Almost-Commutative Product of Twisted Spectral Triples and Emergence of the `K`-Morphism

Formalization of §5.1–5.2 (`L2133–2409`) of Gaston Nieuviarts, *Emergence of Lorentz symmetry
from an almost-commutative twisted spectral triple* (`arXiv:2502.18105v3`), under standard Lean
axioms: KO-dimension 6 sign tuples, `tensorAntiunitary`, product grading/twist/Dirac operators;
parity
decoupling and coupling constraints; product twisted derivations, twist-fixed `K`-unitaries,
`{D_p, Γ_p}_{ρ_p}`;
`K`-morphism factorization, preservation of `K ⊗ D_F`, independent
fluctuations, and Krein evaluations. Source discrepancies: None for this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2502_18105
open Complex UniformSpace HilbertTensor TauCeti.SpectralTriple
open scoped InnerProductSpace ComplexStarModule TensorProduct

/-! ### 1. KO-Dimension 6 Sign Parameters and Product Hilbert/Operator Infrastructure (§5.1) -/

/-- Standard algebraic sign quadruple `(ε₀, ε₁, ε₂, ε₃) = (1, 1, -1, -1)` of KO-dimension 6. -/
@[expose] def koDimSixParams : ℤ × ℤ × ℤ × ℤ := (1, 1, -1, -1)
theorem koDimSixParams_def : koDimSixParams = (1, 1, -1, -1) := rfl
/-- First three signs of `koDimSixParams` agree with `koDimSignParams m n` for `2*(n-m) ≡ 6`. -/
theorem koDimSixParams_fst_three_eq {m n : ℕ} (h : (2 * ((n : ℤ) - (m : ℤ))) % 8 = 6) :
    (koDimSixParams.1, koDimSixParams.2.1, koDimSixParams.2.2.1) =
      PseudoRiemannianSpectralTriple.koDimSignParams m n := by
  rw [PseudoRiemannianSpectralTriple.koDimSignParams_mod_six h]; rfl
/-- Twisted sign quadruple `(1, ε, -1, -ε')` induced from KO-dimension 6 by parity `(ε, ε')`. -/
@[expose] def twistedKoDimSixParams (ε ε' : ℤ) : ℤ × ℤ × ℤ × ℤ := (1, ε, -1, -ε')
theorem twistedKoDimSixParams_def (ε ε' : ℤ) : twistedKoDimSixParams ε ε' = (1, ε, -1, -ε') := rfl
@[simp] theorem koDimSixParams_scale_eq_twisted (ε ε' : ℤ) :
    (koDimSixParams.1, ε * koDimSixParams.2.1, koDimSixParams.2.2.1, ε' * koDimSixParams.2.2.2) =
      twistedKoDimSixParams ε ε' := by simp [koDimSixParams_def, twistedKoDimSixParams_def]
/-- Product sign quadruple `(ε₀^p, ε₁^p, ε₂^p, ε₃^p) = (1, ε, 1, -ε')` of the product triple. -/
@[expose] def productKoDimSixParams (ε ε' : ℤ) : ℤ × ℤ × ℤ × ℤ := (1, ε, 1, -ε')
theorem productKoDimSixParams_def (ε ε' : ℤ) : productKoDimSixParams ε ε' = (1, ε, 1, -ε') := rfl
/-- Standard even-dimensional KO-dimension sign quadruple `(ε₀, ε₁, ε₂, ε₃)` modulo 8. -/
@[expose] def evenKoDimSignTuple (d : ℕ) : ℤ × ℤ × ℤ × ℤ := match d % 8 with
  | 2 => (-1, 1, -1, -1) | 4 => (-1, 1, 1, -1) | 6 => (1, 1, -1, -1) | _ => (1, 1, 1, -1)
theorem evenKoDimSignTuple_def (d : ℕ) : evenKoDimSignTuple d = match d % 8 with
    | 2 => (-1, 1, -1, -1) | 4 => (-1, 1, 1, -1) | 6 => (1, 1, -1, -1) | _ => (1, 1, 1, -1) := rfl
@[simp] theorem evenKoDimSignTuple_six : evenKoDimSignTuple 6 = koDimSixParams := rfl
/-- At `(ε, ε') = (-1, -1)`, the twisted and product sign tuples negate KO-dimensions 4 and 2. -/
theorem twisted_and_product_koDimSix_neg_one :
    twistedKoDimSixParams (-1) (-1) = (1, -1, -1, 1) ∧ twistedKoDimSixParams (-1) (-1) =
      -evenKoDimSignTuple 4 ∧ productKoDimSixParams (-1) (-1) = (1, -1, 1, 1) ∧
      productKoDimSixParams (-1) (-1) = -evenKoDimSignTuple 2 := by decide

section TensorAntiunitary
variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [NormedAddCommGroup F₁]
  [InnerProductSpace ℂ F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
private theorem inner_congr_antiunitary (J : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J_F : F₁ ≃ₗᵢ⋆[ℂ] F₂)
    (x y : E₁ ⊗[ℂ] F₁) : ⟪TensorProduct.congr J.toLinearEquiv J_F.toLinearEquiv x,
      TensorProduct.congr J.toLinearEquiv J_F.toLinearEquiv y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ b₁ => induction y using TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      simpa [TensorProduct.congr_tmul, TensorProduct.inner_tmul] using congrArg₂ (· * ·)
        (J.toLinearIsometry.inner_map_map_eq_conj a₁ a₂)
        (J_F.toLinearIsometry.inner_map_map_eq_conj b₁ b₂)
    | add _ _ hu hv => rw [map_add, inner_add_right, inner_add_right, map_add, hu, hv]
  | add _ _ hu hv => rw [map_add, inner_add_left, inner_add_left, map_add, hu, hv]
private def algebraicTensorAntiunitary (J : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J_F : F₁ ≃ₗᵢ⋆[ℂ] F₂) :
    (E₁ ⊗[ℂ] F₁) ≃ₗᵢ⋆[ℂ] (E₂ ⊗[ℂ] F₂) where
  toLinearEquiv := TensorProduct.congr J.toLinearEquiv J_F.toLinearEquiv
  norm_map' x := by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    inner_congr_antiunitary, RCLike.conj_re]
/-- Completed tensor product `J ⊗̂ J_F` of antiunitary equivalences on `HilbertTensor ℂ`. -/
def tensorAntiunitary (J : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J_F : F₁ ≃ₗᵢ⋆[ℂ] F₂) :
    HilbertTensor ℂ E₁ F₁ ≃ₗᵢ⋆[ℂ] HilbertTensor ℂ E₂ F₂ :=
  (algebraicTensorAntiunitary J J_F).completion
theorem tensorAntiunitary_def (J : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J_F : F₁ ≃ₗᵢ⋆[ℂ] F₂) (t : E₁ ⊗[ℂ] F₁) :
    tensorAntiunitary J J_F (t : HilbertTensor ℂ E₁ F₁) =
      (TensorProduct.congr J.toLinearEquiv J_F.toLinearEquiv t : HilbertTensor ℂ E₂ F₂) :=
  (algebraicTensorAntiunitary J J_F).completion_apply_coe t
@[simp] theorem tensorAntiunitary_tmul (J : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J_F : F₁ ≃ₗᵢ⋆[ℂ] F₂) (x : E₁)
    (y : F₁) : tensorAntiunitary J J_F (tmul ℂ x y) = tmul ℂ (J x) (J_F y) := by
  rw [tmul_def, tmul_def, tensorAntiunitary_def]; rfl
@[simp] theorem tensorAntiunitary_symm (J : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J_F : F₁ ≃ₗᵢ⋆[ℂ] F₂) :
    (tensorAntiunitary J J_F).symm = tensorAntiunitary J.symm J_F.symm :=
  isometryEquiv_ext fun _ _ ↦ (tensorAntiunitary J J_F).injective (by simp)
end TensorAntiunitary

section ProductAndEmergence
variable {H H_F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H_F] [InnerProductSpace ℂ H_F]
private theorem sub_tmul (a b : H) (y : H_F) : tmul ℂ (a - b) y = tmul ℂ a y - tmul ℂ b y := by
  rw [sub_eq_add_neg, add_tmul, neg_tmul, ← sub_eq_add_neg]
private theorem tmul_sub (x : H) (a b : H_F) : tmul ℂ x (a - b) = tmul ℂ x a - tmul ℂ x b := by
  rw [sub_eq_add_neg, tmul_add, tmul_neg, ← sub_eq_add_neg]
private theorem zsmul_tmul (n : ℤ) (x : H) (y : H_F) : tmul ℂ (n • x) y = n • tmul ℂ x y := by
  rw [← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_tmul']
/-- Square law `(J ⊗̂ J_F)² = (ε₀ * ε₀_F) • id` from `J² = ε₀ • id` and `J_F² = ε₀_F • id`. -/
theorem tensorAntiunitary_apply_apply (J : H ≃ₗᵢ⋆[ℂ] H) (J_F : H_F ≃ₗᵢ⋆[ℂ] H_F) {ε₀ ε₀_F : ℤ}
    (hJ : ∀ x, J (J x) = ε₀ • x) (hJF : ∀ y, J_F (J_F y) = ε₀_F • y) (u : HilbertTensor ℂ H H_F) :
    tensorAntiunitary J J_F (tensorAntiunitary J J_F u) = (ε₀ * ε₀_F) • u := by
  let Jp := (tensorAntiunitary J J_F).toLinearIsometry.toContinuousLinearMap
  rw [← Int.cast_smul_eq_zsmul ℂ]; exact DFunLike.congr_fun (f := Jp.comp Jp)
    (g := ((ε₀ * ε₀_F : ℤ) : ℂ) • .id ℂ _)
    (hom_ext fun _ _ ↦ by simp [Jp, hJ, hJF, smul_smul, mul_comm, ← Int.cast_smul_eq_zsmul ℂ]) u
@[simp] theorem antiunitaryConjCLM_tensorAntiunitary_mapL (J : H ≃ₗᵢ⋆[ℂ] H)
    (J_F : H_F ≃ₗᵢ⋆[ℂ] H_F) (S : H →L[ℂ] H) (T : H_F →L[ℂ] H_F) :
    antiunitaryConjCLM (tensorAntiunitary J J_F) (mapL S T) =
      mapL (antiunitaryConjCLM J S) (antiunitaryConjCLM J_F T) :=
  hom_ext fun _ _ ↦ by simp [antiunitaryConjCLM_apply]
/-- Commutation relation `(J ⊗̂ J_F) (Γ ⊗̂ Γ_F) = (ε₂ * ε₂_F) • (Γ ⊗̂ Γ_F) (J ⊗̂ J_F)`. -/
theorem tensorAntiunitary_mapL_comm (J : H ≃ₗᵢ⋆[ℂ] H) (J_F : H_F ≃ₗᵢ⋆[ℂ] H_F) (Γ : H →L[ℂ] H)
    (Γ_F : H_F →L[ℂ] H_F) {ε₂ ε₂_F : ℤ} (hJΓ : ∀ x, J (Γ x) = ε₂ • Γ (J x))
    (hJFΓ : ∀ y, J_F (Γ_F y) = ε₂_F • Γ_F (J_F y)) (u : HilbertTensor ℂ H H_F) :
    tensorAntiunitary J J_F (mapL Γ Γ_F u) =
      (ε₂ * ε₂_F) • mapL Γ Γ_F (tensorAntiunitary J J_F u) := by
  let Jp := (tensorAntiunitary J J_F).toLinearIsometry.toContinuousLinearMap
  rw [← Int.cast_smul_eq_zsmul ℂ]; exact DFunLike.congr_fun (f := Jp.comp (mapL Γ Γ_F))
    (g := (((ε₂ * ε₂_F : ℤ) : ℂ) • mapL Γ Γ_F).comp Jp)
    (hom_ext fun _ _ ↦ by simp [Jp, hJΓ, hJFΓ, smul_smul, mul_comm, ← Int.cast_smul_eq_zsmul ℂ]) u
/-- KO-dimension 6 product signs: `ε₀ = ε₀_F = 1` and `ε₂ = ε₂_F = -1` yield `ε₀^p = ε₂^p = 1`. -/
theorem productRealGrading_koDimSix_signs (J : H ≃ₗᵢ⋆[ℂ] H) (J_F : H_F ≃ₗᵢ⋆[ℂ] H_F)
    (Γ : H →L[ℂ] H) (Γ_F : H_F →L[ℂ] H_F) (hJ : ∀ x, J (J x) = x) (hJF : ∀ y, J_F (J_F y) = y)
    (hJΓ : ∀ x, J (Γ x) = (-1 : ℤ) • Γ (J x)) (hJFΓ : ∀ y, J_F (Γ_F y) = (-1 : ℤ) • Γ_F (J_F y))
    (u : HilbertTensor ℂ H H_F) : tensorAntiunitary J J_F (tensorAntiunitary J J_F u) = u ∧
      tensorAntiunitary J J_F (mapL Γ Γ_F u) = mapL Γ Γ_F (tensorAntiunitary J J_F u) :=
  ⟨by simpa using tensorAntiunitary_apply_apply J J_F (ε₀ := 1) (ε₀_F := 1)
        (fun x ↦ by simpa using hJ x) (fun y ↦ by simpa using hJF y) u,
    by simpa using tensorAntiunitary_mapL_comm J J_F Γ Γ_F hJΓ hJFΓ u⟩
/-- Self-adjointness and involution properties of the product grading `Γ ⊗̂ Γ_F`. -/
theorem productGrading_isSelfAdjoint_and_sq [CompleteSpace H] [CompleteSpace H_F] {Γ : H →L[ℂ] H}
    {Γ_F : H_F →L[ℂ] H_F} (hΓ : IsSelfAdjoint Γ) (hΓF : IsSelfAdjoint Γ_F) (hΓ2 : Γ * Γ = 1)
    (hΓF2 : Γ_F * Γ_F = 1) : IsSelfAdjoint (mapL Γ Γ_F) ∧ mapL Γ Γ_F * mapL Γ Γ_F = 1 :=
  ⟨by rw [IsSelfAdjoint, star_mapL, hΓ.star_eq, hΓF.star_eq], by rw [← mapL_mul, hΓ2, hΓF2,
    mapL_one_one]⟩
/-- A fundamental twist `K` on `H` induces a fundamental twist `K ⊗̂ 1_F` on `H ⊗̂ H_F`. -/
theorem IsFundamentalTwist.mapL_one [CompleteSpace H] [CompleteSpace H_F] {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) : IsFundamentalTwist (mapL K (1 : H_F →L[ℂ] H_F)) := by
  have hsq : mapL K (1 : H_F →L[ℂ] H_F) * mapL K 1 = 1 := by
    rw [← mapL_mul, hK.mul_self, one_mul, mapL_one_one]
  rw [isFundamentalTwist_iff, Unitary.mem_iff, IsSelfAdjoint, star_mapL, hK.2.star_eq, star_one]
  exact ⟨⟨hsq, hsq⟩, rfl⟩
@[simp] theorem mapL_one_conj_mapL (K a₁ : H →L[ℂ] H) (a₂ : H_F →L[ℂ] H_F) :
    mapL K (1 : H_F →L[ℂ] H_F) * mapL a₁ a₂ * mapL K 1 = mapL (K * a₁ * K) a₂ := by
  rw [← mapL_mul, ← mapL_mul, one_mul, mul_one]
@[simp] theorem twistAdjoint_mapL_one [CompleteSpace H] [CompleteSpace H_F] (K S : H →L[ℂ] H)
    (T : H_F →L[ℂ] H_F) :
    twistAdjoint (mapL K (1 : H_F →L[ℂ] H_F)) (mapL S T) = mapL (twistAdjoint K S) (star T) := by
  rw [twistAdjoint_def, twistAdjoint_def, star_mapL, star_mapL, star_one, ← mapL_mul, ← mapL_mul,
    one_mul, mul_one]
/-- The tensor product of a `K`-unitary on `H` and a unitary on `H_F` is `(K ⊗̂ 1_F)`-unitary. -/
theorem IsKUnitary.mapL [CompleteSpace H] [CompleteSpace H_F] {K U₁ : H →L[ℂ] H}
    {U₂ : H_F →L[ℂ] H_F} (hU₁ : IsKUnitary K U₁) (hU₂ : U₂ ∈ unitary (H_F →L[ℂ] H_F)) :
    IsKUnitary (mapL K (1 : H_F →L[ℂ] H_F)) (mapL U₁ U₂) := by
  rw [isKUnitary_iff, twistAdjoint_mapL_one, ← mapL_mul, ← mapL_mul, hU₁.1, hU₁.2,
    Unitary.mul_star_self_of_mem hU₂, Unitary.star_mul_self_of_mem hU₂, mapL_one_one]
  exact ⟨rfl, rfl⟩
/-- Bounded almost-commutative product Dirac operator `D_p := D ⊗̂ 1_F + O ⊗̂ D_F`. -/
@[expose] def productDiracCLM (D O : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) :
    HilbertTensor ℂ H H_F →L[ℂ] HilbertTensor ℂ H H_F := mapL D 1 + mapL O D_F
theorem productDiracCLM_def (D O : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) :
    productDiracCLM D O D_F = mapL D 1 + mapL O D_F := rfl
@[simp] theorem productDiracCLM_tmul (D O : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) (x : H) (y : H_F) :
    productDiracCLM D O D_F (tmul ℂ x y) = tmul ℂ (D x) y + tmul ℂ (O x) (D_F y) := by
  simp [productDiracCLM_def]

section ProductDiracPMap
variable (D : H →ₗ.[ℂ] H) (O : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F)
/-- Unbounded product Dirac operator `D ⊗ 1_F + O ⊗ D_F` on `D.domain ⊗[ℂ] H_F ↪ H ⊗̂ H_F`. -/
@[expose] def productDiracPMap : HilbertTensor ℂ H H_F →ₗ.[ℂ] HilbertTensor ℂ H H_F :=
  let incl := Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry D.domain.subtypeₗᵢ
    (.id : H_F →ₗᵢ[ℂ] H_F))
  { domain := LinearMap.range incl.toLinearMap
    toFun := (Completion.toComplₗᵢ.toLinearMap.comp (TensorProduct.map D.toFun LinearMap.id +
        TensorProduct.map (O.toLinearMap.comp D.domain.subtype) D_F.toLinearMap)).comp
      (LinearEquiv.ofInjective incl.toLinearMap incl.injective).symm.toLinearMap }
theorem productDiracPMap_domain_def : (productDiracPMap D O D_F).domain = LinearMap.range
    (Completion.toComplₗᵢ.comp
      (TensorProduct.mapIsometry D.domain.subtypeₗᵢ (.id : H_F →ₗᵢ[ℂ] H_F))).toLinearMap := rfl
@[simp] theorem mem_productDiracPMap_domain_iff {u : HilbertTensor ℂ H H_F} :
    u ∈ (productDiracPMap D O D_F).domain ↔ ∃ t : D.domain ⊗[ℂ] H_F,
      (TensorProduct.map D.domain.subtype LinearMap.id t : HilbertTensor ℂ H H_F) = u :=
  LinearMap.mem_range
/-- Pure tensors `tmul ℂ x y` (`x ∈ D.domain`) lie in `(productDiracPMap D O D_F).domain`. -/
theorem tmul_mem_productDiracPMap_domain (x : D.domain) (y : H_F) :
    tmul ℂ (x : H) y ∈ (productDiracPMap D O D_F).domain := ⟨x ⊗ₜ[ℂ] y, by rw [tmul_def]; rfl⟩
/-- Pure tensor `tmul ℂ x y` (`x ∈ D.domain`) bundled in `(productDiracPMap D O D_F).domain`. -/
@[expose] def productDiracPure (x : D.domain) (y : H_F) : (productDiracPMap D O D_F).domain :=
  ⟨tmul ℂ (x : H) y, tmul_mem_productDiracPMap_domain D O D_F x y⟩
theorem productDiracPure_def (x : D.domain) (y : H_F) : productDiracPure D O D_F x y =
    ⟨tmul ℂ (x : H) y, tmul_mem_productDiracPMap_domain D O D_F x y⟩ := rfl
@[simp] theorem productDiracPure_coe (x : D.domain) (y : H_F) :
    (productDiracPure D O D_F x y : HilbertTensor ℂ H H_F) = tmul ℂ (x : H) y := rfl
@[simp] theorem productDiracPMap_tmul (x : D.domain) (y : H_F) :
    productDiracPMap D O D_F (productDiracPure D O D_F x y) =
      tmul ℂ (D x) y + tmul ℂ (O x) (D_F y) := by
  let incl := Completion.toComplₗᵢ.comp
    (TensorProduct.mapIsometry D.domain.subtypeₗᵢ (.id : H_F →ₗᵢ[ℂ] H_F))
  let e := LinearEquiv.ofInjective incl.toLinearMap incl.injective
  let v : incl.toLinearMap.range := productDiracPure D O D_F x y
  have he : e.symm v = x ⊗ₜ[ℂ] y := e.injective <| (e.apply_symm_apply v).trans <|
    Subtype.ext (by dsimp only [v, productDiracPure]; rw [tmul_def]; rfl)
  change Completion.toComplₗᵢ (𝕜 := ℂ) (((TensorProduct.map D.toFun .id :
    D.domain ⊗[ℂ] H_F →ₗ[ℂ] H ⊗[ℂ] H_F) + TensorProduct.map (O.toLinearMap.comp D.domain.subtype)
      D_F.toLinearMap) (e.symm v)) = _
  rw [he]; change Completion.toComplₗᵢ (𝕜 := ℂ) (D x ⊗ₜ[ℂ] y + O x ⊗ₜ[ℂ] D_F y) = _
  rw [map_add, tmul_def, tmul_def]; rfl
/-- Induction principle on `(productDiracPMap D O D_F).domain` reducing to pure tensors. -/
theorem productDiracPMap_domain_induction {P : (productDiracPMap D O D_F).domain → Prop}
    (htmul : ∀ (x : D.domain) (y : H_F), P (productDiracPure D O D_F x y))
    (hadd : ∀ u v, P u → P v → P (u + v)) (u : (productDiracPMap D O D_F).domain) : P u := by
  let incl := Completion.toComplₗᵢ.comp
    (TensorProduct.mapIsometry D.domain.subtypeₗᵢ (.id : H_F →ₗᵢ[ℂ] H_F))
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp u.2
  let f : D.domain ⊗[ℂ] H_F → (productDiracPMap D O D_F).domain :=
    fun s ↦ ⟨incl.toLinearMap s, ⟨s, rfl⟩⟩
  suffices h : ∀ s, P (f s) from (Subtype.ext ht.symm : u = f t) ▸ h t
  intro s; induction s using TensorProduct.inductionOn with
  | tmul x y => exact (Subtype.ext (by dsimp only [f, productDiracPure]; rw [tmul_def]; rfl) :
      f (x ⊗ₜ[ℂ] y) = productDiracPure D O D_F x y) ▸ htmul x y
  | add _ _ h₁ h₂ => exact (Subtype.ext (map_add incl.toLinearMap _ _) :
      f (_ + _) = f _ + f _) ▸ hadd _ _ h₁ h₂
/-- If `D.domain` is dense in `H`, then `(productDiracPMap D O D_F).domain` is dense. -/
theorem dense_productDiracPMap_domain (hd : Dense (D.domain : Set H)) :
    Dense ((productDiracPMap D O D_F).domain : Set (HilbertTensor ℂ H H_F)) := by
  have hdr := denseRange_mapIsometry (show DenseRange D.domain.subtypeₗᵢ by
      rwa [DenseRange, show Set.range D.domain.subtypeₗᵢ = _ from Subtype.range_coe_subtype])
    (show DenseRange (LinearIsometry.id : H_F →ₗᵢ[ℂ] H_F) from denseRange_id)
  dsimp only [productDiracPMap]; rwa [LinearMap.coe_range]
end ProductDiracPMap

private theorem productDiracPMap_ext_pure (D : H →ₗ.[ℂ] H) (O : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F)
    (f g : (productDiracPMap D O D_F).domain → HilbertTensor ℂ H H_F)
    (hf : ∀ u v, f (u + v) = f u + f v) (hg : ∀ u v, g (u + v) = g u + g v)
    (hp : ∀ x y, f (productDiracPure D O D_F x y) = g (productDiracPure D O D_F x y))
    (u : (productDiracPMap D O D_F).domain) : f u = g u :=
  productDiracPMap_domain_induction D O D_F (P := fun v ↦ f v = g v) hp
    (fun _ _ hu hv ↦ by rw [hf, hg, hu, hv]) u
/-- Tensor operator `S ⊗̂ T` preserves `(productDiracPMap D O D_F).domain` when `S` preserves
`D.domain`. -/
theorem mapL_mem_productDiracPMap_domain {D : H →ₗ.[ℂ] H} {O S : H →L[ℂ] H}
    {D_F T : H_F →L[ℂ] H_F} (hS : ∀ x : D.domain, S x ∈ D.domain)
    (u : (productDiracPMap D O D_F).domain) : mapL S T u ∈ (productDiracPMap D O D_F).domain :=
  productDiracPMap_domain_induction D O D_F (P := fun v ↦ mapL S T v ∈ _) (fun x y ↦ by
    rw [productDiracPure_coe, mapL_tmul]
    exact tmul_mem_productDiracPMap_domain _ _ _ ⟨_, hS x⟩ _)
    (fun _ _ hu hv ↦ by rw [Submodule.coe_add, map_add]; exact Submodule.add_mem _ hu hv) u
private theorem productDiracPMap_comp_mapL_add {D : H →ₗ.[ℂ] H} {O S : H →L[ℂ] H}
    {D_F T : H_F →L[ℂ] H_F} (hdom : ∀ u : (productDiracPMap D O D_F).domain,
      mapL S T u ∈ (productDiracPMap D O D_F).domain) (u v : (productDiracPMap D O D_F).domain) :
    productDiracPMap D O D_F ⟨mapL S T (u + v : _), hdom (u + v)⟩ =
      productDiracPMap D O D_F ⟨mapL S T u, hdom u⟩ +
        productDiracPMap D O D_F ⟨mapL S T v, hdom v⟩ := by
  rw [show (⟨mapL S T (u + v : _), hdom (u + v)⟩ : (productDiracPMap D O D_F).domain) =
      ⟨mapL S T u, hdom u⟩ + ⟨mapL S T v, hdom v⟩ from Subtype.ext (by simp),
    (productDiracPMap D O D_F).map_add]

/-! ### 2. Grading Decoupling and Coupling Operator Constraints (`propCstO`, §5.1) -/

private theorem eq_zero_of_tmul_eq_zero {u : H} {y : H_F} (hy : y ≠ 0) (h : tmul ℂ u y = 0) :
    u = 0 := by
  have hn : ‖tmul ℂ u y‖ = 0 := by rw [h, norm_zero]
  rw [norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hn; exact hn.resolve_right hy
/-- Parity decoupling: if `D_F ≠ 0` anticommutes with `Γ_F` (`Γ_F^2 = 1`),
`u₁ ⊗̂ y + u₂ ⊗̂ D_F y = 0` for all `y` forces `u₁ = 0 ∧ u₂ = 0`. -/
theorem decouple_tmul_of_grading {Γ_F D_F : H_F →L[ℂ] H_F} (hDF : D_F ≠ 0)
    (hΓF2 : Γ_F * Γ_F = 1) (hanti : Γ_F * D_F = -(D_F * Γ_F)) {u₁ u₂ : H}
    (h : ∀ y : H_F, tmul ℂ u₁ y + tmul ℂ u₂ (D_F y) = 0) : u₁ = 0 ∧ u₂ = 0 := by
  have hΓΓ z : Γ_F (Γ_F z) = z := by simpa using DFunLike.congr_fun hΓF2 z
  have hDFΓ z : D_F (Γ_F z) = -Γ_F (D_F z) := by
    simpa [eq_neg_iff_add_eq_zero, add_comm] using DFunLike.congr_fun hanti z
  have hminus y : tmul ℂ u₁ y - tmul ℂ u₂ (D_F y) = 0 := by
    have h1 := congrArg (mapL (1 : H →L[ℂ] H) Γ_F) (h (Γ_F y))
    rwa [map_add, map_zero, mapL_tmul, mapL_tmul, one_apply_eq_self, hDFΓ, map_neg, hΓΓ, hΓΓ,
      tmul_neg, ← sub_eq_add_neg] at h1
  obtain ⟨y₀, hy₀DF⟩ := ContinuousLinearMap.exists_ne_zero hDF
  have h1 : tmul ℂ u₁ y₀ = 0 := (smul_eq_zero.mp ((show (2 : ℂ) • tmul ℂ u₁ y₀ = 0 by
    rw [two_smul]; exact (by abel : tmul ℂ u₁ y₀ + tmul ℂ u₁ y₀ = (tmul ℂ u₁ y₀ +
      tmul ℂ u₂ (D_F y₀)) + (tmul ℂ u₁ y₀ - tmul ℂ u₂ (D_F y₀))).trans
      (by rw [h y₀, hminus y₀, add_zero])))).resolve_left two_ne_zero
  exact ⟨eq_zero_of_tmul_eq_zero (fun h0 ↦ hy₀DF (by rw [h0, map_zero])) h1,
    eq_zero_of_tmul_eq_zero hy₀DF (by have hs := h y₀; rwa [h1, zero_add] at hs)⟩
/-- Injectivity of `T ↦ T ⊗̂ S_F` in the left factor whenever `S_F ≠ 0`. -/
theorem mapL_left_inj_of_ne_zero {S_F : H_F →L[ℂ] H_F} (hSF : S_F ≠ 0) {S T : H →L[ℂ] H} :
    mapL S S_F = mapL T S_F ↔ S = T := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨y₀, hy₀⟩ := ContinuousLinearMap.exists_ne_zero hSF
  have hx := congrArg (fun L ↦ L (tmul ℂ x y₀)) (sub_eq_zero.mpr h)
  rw [sub_apply, mapL_tmul, mapL_tmul, ← sub_tmul, ← sub_apply] at hx
  exact sub_eq_zero.mp (eq_zero_of_tmul_eq_zero hy₀ hx)
/-- Unbounded coupling operator constraints on `productDiracPMap D O D_F`: `IsSelfAdjoint O`,
`ε₁^p = ε`, `J O = ε O J`, `ε₃^p = -ε'`, and `Γ O = ε' O Γ`. -/
theorem productDiracPMap_coupling_constraints [CompleteSpace H] [CompleteSpace H_F]
    {D : H →ₗ.[ℂ] H} {O Γ : H →L[ℂ] H} {J : H ≃ₗᵢ⋆[ℂ] H} {D_F Γ_F : H_F →L[ℂ] H_F}
    {J_F : H_F ≃ₗᵢ⋆[ℂ] H_F} {ε ε' ε₁p ε₃p : ℤ} (hd : Dense (D.domain : Set H))
    (hD_ne : ∃ x : D.domain, D x ≠ 0) (hDF_ne : D_F ≠ 0) (hD_sym : ∀ x₁ x₂ : D.domain,
      ⟪D x₁, (x₂ : H)⟫_ℂ = ⟪(x₁ : H), D x₂⟫_ℂ) (hDF_sa : IsSelfAdjoint D_F)
    (hJsymm : ∀ x : D.domain, J.symm x ∈ D.domain) (hJdom : ∀ x : D.domain, J x ∈ D.domain)
    (hJD : ∀ x : D.domain, J (D x) = ε • D ⟨J x, hJdom x⟩) (hΓdom : ∀ x : D.domain,
      Γ x ∈ D.domain) (hΓ2 : Γ * Γ = 1) (hΓD : ∀ x : D.domain, Γ (D x) = (-ε') • D ⟨Γ x, hΓdom x⟩)
    (hJF_DF : ∀ y, J_F (D_F y) = D_F (J_F y)) (hΓF2 : Γ_F * Γ_F = 1)
    (hΓF_DF : Γ_F * D_F = -(D_F * Γ_F)) (hDp_sym : ∀ u v : (productDiracPMap D O D_F).domain,
      ⟪productDiracPMap D O D_F u, (v : HilbertTensor ℂ H H_F)⟫_ℂ =
        ⟪(u : HilbertTensor ℂ H H_F), productDiracPMap D O D_F v⟫_ℂ)
    (hJp_Dp : ∀ (x : D.domain) (y : H_F), tensorAntiunitary J J_F (productDiracPMap D O D_F
      (productDiracPure D O D_F x y)) = ε₁p • productDiracPMap D O D_F
        (productDiracPure D O D_F ⟨J x, hJdom x⟩ (J_F y))) (hΓp_Dp : ∀ (x : D.domain) (y : H_F),
      mapL Γ Γ_F (productDiracPMap D O D_F (productDiracPure D O D_F x y)) =
        ε₃p • productDiracPMap D O D_F (productDiracPure D O D_F ⟨Γ x, hΓdom x⟩ (Γ_F y))) :
    IsSelfAdjoint O ∧ ε₁p = ε ∧ (∀ x : H, J (O x) = ε • O (J x)) ∧ ε₃p = -ε' ∧
      Γ * O = ε' • (O * Γ) := by
  have hdr := hd.denseRange_val
  have z_eq {a b : ℤ} {v : H} (hv : v ≠ 0) (h : (a - b) • v = 0) : b = a := by
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_zero] at h
    exact (sub_eq_zero.mp (Int.cast_eq_zero.mp (h.resolve_right hv))).symm
  have hO_sa : IsSelfAdjoint O := by
    obtain ⟨y₀, hy₀⟩ := ContinuousLinearMap.exists_ne_zero hDF_ne
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ hdr.induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x₁ ↦ hdr.induction_on w (isClosed_eq
      (by fun_prop) (by fun_prop)) fun x₂ ↦ ?_
    have hsym := hDp_sym (productDiracPure D O D_F x₁ (D_F y₀)) (productDiracPure D O D_F x₂ y₀)
    simp only [productDiracPMap_tmul, productDiracPure_coe, inner_add_left, inner_add_right,
      inner_tmul, hD_sym x₁ x₂, add_right_inj, ← ContinuousLinearMap.adjoint_inner_right D_F
      (D_F y₀) y₀, ← ContinuousLinearMap.star_eq_adjoint, hDF_sa.star_eq] at hsym
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hy₀) hsym
  have hJ_dec (x : D.domain) : (ε - ε₁p) • D ⟨J x, hJdom x⟩ = 0 ∧ J (O x) - ε₁p • O (J x) = 0 :=
    decouple_tmul_of_grading hDF_ne hΓF2 hΓF_DF fun z ↦ by
      have hz := sub_eq_zero.mpr (hJp_Dp x (J_F.symm z))
      rw [productDiracPMap_tmul, productDiracPMap_tmul, map_add, tensorAntiunitary_tmul,
        tensorAntiunitary_tmul, J_F.apply_symm_apply, hJF_DF, J_F.apply_symm_apply, hJD x,
        smul_add, ← zsmul_tmul, ← zsmul_tmul] at hz
      rw [← Int.cast_smul_eq_zsmul ℂ (ε - ε₁p), Int.cast_sub, sub_smul,
        Int.cast_smul_eq_zsmul ℂ ε, Int.cast_smul_eq_zsmul ℂ ε₁p, sub_tmul, sub_tmul]
      simpa only [add_sub_add_comm] using hz
  obtain ⟨x₀, hx₀⟩ := hD_ne
  have hε₁p : ε₁p = ε := z_eq hx₀ <| (show (⟨J (J.symm x₀), hJdom ⟨_, hJsymm x₀⟩⟩ : D.domain) = x₀
    from Subtype.ext (J.apply_symm_apply _)) ▸ (hJ_dec ⟨J.symm x₀, hJsymm x₀⟩).1
  have hJO : ∀ x : H, J (O x) = ε • O (J x) := by
    simp only [← Int.cast_smul_eq_zsmul ℂ ε]
    exact fun x ↦ hdr.induction_on x (isClosed_eq (J.continuous.comp O.continuous)
      ((O.continuous.comp J.continuous).const_smul (ε : ℂ))) fun z ↦ by
      have h0 := (hJ_dec z).2; rwa [hε₁p, ← Int.cast_smul_eq_zsmul ℂ ε, sub_eq_zero] at h0
  have hΓΓF z : Γ_F (Γ_F z) = z := by simpa using DFunLike.congr_fun hΓF2 z
  have hDFΓ z : Γ_F (D_F (Γ_F z)) = -D_F z := by
    simpa [hΓΓF] using DFunLike.congr_fun hΓF_DF (Γ_F z)
  have hΓ_dec (x : D.domain) : ((-ε') - ε₃p) • D ⟨Γ x, hΓdom x⟩ = 0 ∧
      Γ (O x) + ε₃p • O (Γ x) = 0 := decouple_tmul_of_grading hDF_ne hΓF2 hΓF_DF fun z ↦ by
    have hz := congrArg (mapL (1 : H →L[ℂ] H) Γ_F) (sub_eq_zero.mpr (hΓp_Dp x z))
    simp only [productDiracPMap_tmul, map_zero, map_sub, map_zsmul, map_add, mapL_tmul,
      one_apply_eq_self, hΓΓF, hDFΓ, hΓD x, tmul_neg, smul_add, ← zsmul_tmul] at hz
    rw [← Int.cast_smul_eq_zsmul ℂ ((-ε') - ε₃p), Int.cast_sub, sub_smul,
      Int.cast_smul_eq_zsmul ℂ (-ε'), Int.cast_smul_eq_zsmul ℂ ε₃p, sub_tmul, add_tmul]
    exact Eq.trans (by abel) hz
  have hΓx₀ : (⟨Γ (Γ x₀), hΓdom ⟨Γ x₀, hΓdom x₀⟩⟩ : D.domain) = x₀ := Subtype.ext <| by
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x₀) hΓ2
  have hε₃p : ε₃p = -ε' := z_eq hx₀ (hΓx₀ ▸ (hΓ_dec ⟨Γ x₀, hΓdom x₀⟩).1)
  refine ⟨hO_sa, hε₁p, hJO, hε₃p, ContinuousLinearMap.ext fun x ↦ hdr.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_⟩
  have h0 := (hΓ_dec z).2; rwa [hε₃p, neg_smul, add_neg_eq_zero] at h0
/-- Bounded coupling operator constraints on `productDiracCLM D O D_F = D ⊗̂ 1_F + O ⊗̂ D_F`. -/
theorem productDiracCLM_coupling_constraints [CompleteSpace H] [CompleteSpace H_F]
    {D O Γ : H →L[ℂ] H} {J : H ≃ₗᵢ⋆[ℂ] H} {D_F Γ_F : H_F →L[ℂ] H_F} {J_F : H_F ≃ₗᵢ⋆[ℂ] H_F}
    {ε ε' ε₁p ε₃p : ℤ} (hD_ne : D ≠ 0) (hDF_ne : D_F ≠ 0) (hD_sa : IsSelfAdjoint D)
    (hDF_sa : IsSelfAdjoint D_F) (hJD : ∀ x, J (D x) = ε • D (J x)) (hΓ2 : Γ * Γ = 1)
    (hΓD : Γ * D = (-ε') • (D * Γ)) (hJF_DF : ∀ y, J_F (D_F y) = D_F (J_F y)) (hΓF2 :
      Γ_F * Γ_F = 1) (hΓF_DF : Γ_F * D_F = -(D_F * Γ_F)) (hDp_sa : IsSelfAdjoint
      (productDiracCLM D O D_F)) (hJp_Dp : ∀ u, tensorAntiunitary J J_F
        (productDiracCLM D O D_F u) = ε₁p • productDiracCLM D O D_F (tensorAntiunitary J J_F u))
    (hΓp_Dp : mapL Γ Γ_F * productDiracCLM D O D_F = ε₃p • (productDiracCLM D O D_F *
      mapL Γ Γ_F)) : IsSelfAdjoint O ∧ ε₁p = ε ∧ (∀ x : H, J (O x) = ε • O (J x)) ∧
      ε₃p = -ε' ∧ Γ * O = ε' • (O * Γ) := by
  let D' : H →ₗ.[ℂ] H := D.toLinearMap.toPMap ⊤
  have hP : ∀ u : (productDiracPMap D' O D_F).domain, productDiracPMap D' O D_F u =
      productDiracCLM D O D_F u := productDiracPMap_ext_pure D' O D_F _ _
    (productDiracPMap D' O D_F).map_add (fun _ _ ↦ by rw [Submodule.coe_add, map_add])
    (fun _ _ ↦ by simp [D']; rfl)
  obtain ⟨x₀, hx₀⟩ := ContinuousLinearMap.exists_ne_zero hD_ne
  refine productDiracPMap_coupling_constraints (D := D') (by simp [D']) ⟨⟨x₀, trivial⟩, hx₀⟩
    hDF_ne (fun x₁ x₂ ↦ by rw [show D' x₁ = D x₁ from rfl, show D' x₂ = D x₂ from rfl,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hD_sa.star_eq])
    hDF_sa (fun _ ↦ trivial) (fun _ ↦ trivial) (fun x ↦ hJD x) (fun _ ↦ trivial) hΓ2 (fun x ↦ by
      change Γ (D x) = (-ε') • D (Γ x); simpa [ContinuousLinearMap.mul_def] using
      congrArg (fun T ↦ T (x : H)) hΓD) hJF_DF hΓF2 hΓF_DF (fun u v ↦ by rw [hP u, hP v,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hDp_sa.star_eq])
    (fun x y ↦ (congrArg (tensorAntiunitary J J_F) (hP _)).trans <| (hJp_Dp _).trans <| by
      rw [productDiracPure_coe, tensorAntiunitary_tmul]
      exact congrArg (ε₁p • ·) (hP (productDiracPure D' O D_F ⟨J x, trivial⟩ (J_F y))).symm)
    (fun x y ↦ (congrArg (mapL Γ Γ_F) (hP _)).trans (by
      rw [productDiracPure_coe]; refine (congrArg (· (tmul ℂ (x : H) y)) hΓp_Dp).trans ?_
      change ε₃p • productDiracCLM D O D_F (mapL Γ Γ_F (tmul ℂ (x : H) y)) = _; rw [mapL_tmul]
      exact congrArg (ε₃p • ·) (hP (productDiracPure D' O D_F ⟨Γ x, trivial⟩ (Γ_F y))).symm))

/-! ### 3. Twisted Derivations (`PropTwistInAC`), Twist-Fixed Unitaries, `{D_p, Γ_p}` (§5.1) -/

/-- For `K' * K' = 1`, `K' * a₁ = ρa₁ * K'` holds if and only if `ρa₁ = K' * a₁ * K'`. -/
theorem mul_eq_mul_iff_eq_conj_of_mul_self_eq_one {K' a₁ ρa₁ : H →L[ℂ] H} (hK' : K' * K' = 1) :
    K' * a₁ = ρa₁ * K' ↔ ρa₁ = K' * a₁ * K' :=
  ⟨fun h ↦ by rw [← mul_one ρa₁, ← hK', ← mul_assoc, ← h],
   fun h ↦ by rw [h, mul_assoc, hK', mul_one]⟩
/-- Exact expansion of `[D_p, a₁ ⊗̂ a₂]_{ρ_p}` for `D_p = D ⊗̂ 1_F + K' ⊗̂ D_F`. -/
theorem productDiracCLM_twistedCommutator (D K' a₁ ρa₁ : H →L[ℂ] H) (D_F a₂ : H_F →L[ℂ] H_F) :
    productDiracCLM D K' D_F * mapL a₁ a₂ - mapL ρa₁ a₂ * productDiracCLM D K' D_F =
      mapL (D * a₁ - ρa₁ * D) a₂ + mapL (K' * a₁) (D_F * a₂) - mapL (ρa₁ * K') (a₂ * D_F) :=
  hom_ext fun _ _ ↦ by simp only [sub_apply, add_apply, mul_apply_eq_comp, productDiracCLM_tmul,
    mapL_tmul, map_add, sub_tmul]; abel
private theorem mapL_sub_right_eq (S : H →L[ℂ] H) (T₁ T₂ : H_F →L[ℂ] H_F) :
    mapL S (T₁ - T₂) = mapL S T₁ - mapL S T₂ := hom_ext fun _ _ ↦ by simp [tmul_sub]
/-- Decoupling of `[D_p, a₁ ⊗̂ a₂]_{ρ_p}` when `K' * a₁ = ρa₁ * K'`. -/
theorem productDiracCLM_deriv_of_twist (D K' a₁ ρa₁ : H →L[ℂ] H) (D_F a₂ : H_F →L[ℂ] H_F)
    (htw : K' * a₁ = ρa₁ * K') : productDiracCLM D K' D_F * mapL a₁ a₂ - mapL ρa₁ a₂ *
      productDiracCLM D K' D_F = mapL (D * a₁ - ρa₁ * D) a₂ + mapL (K' * a₁) (D_F * a₂ - a₂ * D_F)
    := by rw [productDiracCLM_twistedCommutator, mapL_sub_right_eq, ← htw]; abel
/-- For `K' * K' = 1` and `a₂ * D_F ≠ 0`, `[D_p, a₁ ⊗̂ a₂]_{ρ_p}` decouples iff
`ρa₁ = K' * a₁ * K'`. -/
theorem productDiracCLM_deriv_decouples_iff {D K' a₁ ρa₁ : H →L[ℂ] H} {D_F a₂ : H_F →L[ℂ] H_F}
    (hK' : K' * K' = 1) (ha₂ : a₂ * D_F ≠ 0) :
    productDiracCLM D K' D_F * mapL a₁ a₂ - mapL ρa₁ a₂ * productDiracCLM D K' D_F =
      mapL (D * a₁ - ρa₁ * D) a₂ + mapL (K' * a₁) (D_F * a₂ - a₂ * D_F) ↔ ρa₁ = K' * a₁ * K' := by
  rw [← mul_eq_mul_iff_eq_conj_of_mul_self_eq_one hK']
  refine ⟨fun h ↦ ?_, productDiracCLM_deriv_of_twist D K' a₁ ρa₁ D_F a₂⟩
  rw [productDiracCLM_twistedCommutator, mapL_sub_right_eq, ← add_sub_assoc] at h
  have h0 : mapL (K' * a₁ - ρa₁ * K') (a₂ * D_F) = 0 := by
    rw [hom_ext (f := mapL (K' * a₁ - ρa₁ * K') (a₂ * D_F))
      (g := mapL (K' * a₁) (a₂ * D_F) - mapL (ρa₁ * K') (a₂ * D_F)) fun _ _ ↦ by simp [sub_tmul]]
    exact sub_eq_zero.mpr (sub_right_inj.mp h.symm)
  exact sub_eq_zero.mp ((mapL_left_inj_of_ne_zero ha₂).mp (h0.trans (mapL_zero_left _).symm))
private theorem productDiracPMap_comm_aux [CompleteSpace H] (D : H →ₗ.[ℂ] H) (K' : H →L[ℂ] H)
    (D_F a₂ : H_F →L[ℂ] H_F) {a₁ ρa₁ : H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hlip : IsTwistedOperatorLipschitz D a₁ ρa₁) (hdom : ∀ u : (productDiracPMap D K' D_F).domain,
      mapL a₁ a₂ u ∈ (productDiracPMap D K' D_F).domain)
    (u : (productDiracPMap D K' D_F).domain) : productDiracPMap D K' D_F ⟨mapL a₁ a₂ u, hdom u⟩ -
      mapL ρa₁ a₂ (productDiracPMap D K' D_F u) = (mapL (twistedCommutatorCLM D hd hlip) a₂ +
        mapL (K' * a₁) (D_F * a₂) - mapL (ρa₁ * K') (a₂ * D_F)) u := by
  refine productDiracPMap_ext_pure D K' D_F (fun v ↦ productDiracPMap D K' D_F
      ⟨mapL a₁ a₂ v, hdom v⟩ - mapL ρa₁ a₂ (productDiracPMap D K' D_F v))
    (fun v ↦ (mapL (twistedCommutatorCLM D hd hlip) a₂ + mapL (K' * a₁) (D_F * a₂) -
      mapL (ρa₁ * K') (a₂ * D_F)) v) (fun _ _ ↦ by rw [productDiracPMap_comp_mapL_add hdom,
      (productDiracPMap D K' D_F).map_add, map_add]; abel)
    (fun _ _ ↦ by rw [Submodule.coe_add, map_add]) (fun x y ↦ ?_) u
  rw [show (⟨mapL a₁ a₂ (productDiracPure D K' D_F x y), _⟩ : (productDiracPMap D K' D_F).domain)
      = productDiracPure D K' D_F ⟨a₁ x, hlip.map_mem_domain x⟩ (a₂ y) from
      Subtype.ext (mapL_tmul a₁ a₂ x y), productDiracPMap_tmul, productDiracPMap_tmul, map_add,
    mapL_tmul, mapL_tmul, productDiracPure_coe, sub_apply, add_apply, mapL_tmul, mapL_tmul,
    mapL_tmul, twistedCommutatorCLM_apply_coe, sub_tmul]; simp only [mul_apply_eq_comp]; abel
/-- Twisted `D`-Lipschitz pairs lift to `(productDiracPMap D K' D_F)`-Lipschitz tensor pairs. -/
theorem isTwistedOperatorLipschitz_productDiracPMap [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    (K' : H →L[ℂ] H) (D_F a₂ : H_F →L[ℂ] H_F) {a₁ ρa₁ : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hlip : IsTwistedOperatorLipschitz D a₁ ρa₁) :
    IsTwistedOperatorLipschitz (productDiracPMap D K' D_F) (mapL a₁ a₂) (mapL ρa₁ a₂) :=
  let M := mapL (twistedCommutatorCLM D hd hlip) a₂ + mapL (K' * a₁) (D_F * a₂) -
    mapL (ρa₁ * K') (a₂ * D_F)
  ⟨mapL_mem_productDiracPMap_domain hlip.map_mem_domain, ‖M‖, norm_nonneg M, fun u ↦ by
    rw [productDiracPMap_comm_aux D K' D_F a₂ hd hlip _ u]; exact M.le_opNorm u⟩
/-- Extended bounded twisted commutator `[D_p, a₁ ⊗̂ a₂]_{ρ_p}` for unbounded `D`. -/
theorem twistedCommutatorCLM_productDiracPMap [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    (K' : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) {a₁ ρa₁ : H →L[ℂ] H} (a₂ : H_F →L[ℂ] H_F)
    (hd : Dense (D.domain : Set H)) (hlip : IsTwistedOperatorLipschitz D a₁ ρa₁)
    (hlip_p : IsTwistedOperatorLipschitz (productDiracPMap D K' D_F) (mapL a₁ a₂) (mapL ρa₁ a₂)) :
    twistedCommutatorCLM (productDiracPMap D K' D_F) (dense_productDiracPMap_domain D K' D_F hd)
      hlip_p = mapL (twistedCommutatorCLM D hd hlip) a₂ + mapL (K' * a₁) (D_F * a₂) -
        mapL (ρa₁ * K') (a₂ * D_F) := twistedCommutatorCLM_unique (productDiracPMap D K' D_F)
  (dense_productDiracPMap_domain D K' D_F hd) hlip_p fun u ↦
  (productDiracPMap_comm_aux D K' D_F a₂ hd hlip hlip_p.map_mem_domain u).symm
/-- For `K' * K' = 1` and `a₂ * D_F ≠ 0`, the extended commutator decouples iff
`ρa₁ = K' * a₁ * K'`. -/
theorem twistedCommutatorCLM_productDiracPMap_decouples_iff [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    {K' a₁ ρa₁ : H →L[ℂ] H} {D_F a₂ : H_F →L[ℂ] H_F} (hK' : K' * K' = 1) (ha₂ : a₂ * D_F ≠ 0)
    (hd : Dense (D.domain : Set H)) (hlip : IsTwistedOperatorLipschitz D a₁ ρa₁)
    (hlip_p : IsTwistedOperatorLipschitz (productDiracPMap D K' D_F) (mapL a₁ a₂) (mapL ρa₁ a₂)) :
    twistedCommutatorCLM (productDiracPMap D K' D_F) (dense_productDiracPMap_domain D K' D_F hd)
      hlip_p = mapL (twistedCommutatorCLM D hd hlip) a₂ + mapL (K' * a₁) (D_F * a₂ - a₂ * D_F) ↔
      ρa₁ = K' * a₁ * K' := by
  rw [twistedCommutatorCLM_productDiracPMap D K' D_F a₂ hd hlip hlip_p,
    ← mul_eq_mul_iff_eq_conj_of_mul_self_eq_one hK', mapL_sub_right_eq, ← add_sub_assoc]
  refine ⟨fun h ↦ ?_, fun htw ↦ by rw [← htw]⟩
  have h0 : mapL (K' * a₁ - ρa₁ * K') (a₂ * D_F) = 0 := by
    rw [hom_ext (f := mapL (K' * a₁ - ρa₁ * K') (a₂ * D_F))
      (g := mapL (K' * a₁) (a₂ * D_F) - mapL (ρa₁ * K') (a₂ * D_F)) fun _ _ ↦ by simp [sub_tmul]]
    exact sub_eq_zero.mpr (sub_right_inj.mp h.symm)
  exact sub_eq_zero.mp ((mapL_left_inj_of_ne_zero ha₂).mp (h0.trans (mapL_zero_left _).symm))
/-- On twist-fixed operators (`K * a * K = a`, `IsFundamentalTwist K`), `K`-unitarity coincides
with Hilbert-space unitarity. -/
theorem isKUnitary_iff_mem_unitary_of_conj_eq [CompleteSpace H] {K a : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (ha : K * a * K = a) : IsKUnitary K a ↔ a ∈ unitary (H →L[ℂ] H)
    := by
  have hstar : twistAdjoint K a = star a := by
    rw [hK.twistAdjoint_eq]; have hst := congrArg star ha
    rwa [star_mul, star_mul, hK.2.star_eq, ← mul_assoc] at hst
  rw [isKUnitary_iff, hstar, Unitary.mem_iff, and_comm]
/-- Bounded product twisted anticommutator `{D_p, Γ_p}_{ρ_p} = D_p Γ_p + ρ_p(Γ_p) D_p = 0`. -/
theorem productDiracCLM_twistedAnticommutator_grading {D K Γ : H →L[ℂ] H}
    {D_F Γ_F : H_F →L[ℂ] H_F} {ε' : ℤ} (hK2 : K * K = 1) (hKΓ : K * Γ = ε' • (Γ * K))
    (hDΓ : D * Γ = (-ε') • (Γ * D)) (hΓF_DF : Γ_F * D_F = -(D_F * Γ_F)) :
    let Γ_p := mapL Γ Γ_F; let K_p := mapL K (1 : _ →L[ℂ] _)
    productDiracCLM D K D_F * Γ_p + (K_p * Γ_p * K_p) * productDiracCLM D K D_F = 0 := by
  intro Γ_p K_p; dsimp only [Γ_p, K_p]
  have hKΓK : K * Γ * K = ε' • Γ := by rw [hKΓ, smul_mul_assoc, mul_assoc, hK2, mul_one]
  rw [mapL_one_conj_mapL, productDiracCLM_def, add_mul, mul_add]
  simp only [← mapL_mul, one_mul, mul_one]; rw [add_add_add_comm, mul_assoc (K * Γ) K K, hK2,
    mul_one, ← mapL_add_left, hDΓ, hKΓK, smul_mul_assoc, neg_zsmul, neg_add_cancel,
    mapL_zero_left, zero_add, ← mapL_add_right, hΓF_DF, add_neg_cancel, mapL_zero_right]
/-- Unbounded domain-level product twisted anticommutator `{D_p, Γ_p}_{ρ_p} = 0`. -/
theorem productDiracPMap_twistedAnticommutator_grading {D : H →ₗ.[ℂ] H} {K Γ : H →L[ℂ] H}
    {D_F Γ_F : H_F →L[ℂ] H_F} {ε' : ℤ} (hK2 : K * K = 1) (hKΓ : K * Γ = ε' • (Γ * K))
    (hΓdom : ∀ x : D.domain, Γ x ∈ D.domain) (hDΓ : ∀ x : D.domain, D ⟨Γ x, hΓdom x⟩ = (-ε') • Γ
      (D x)) (hΓF_DF : Γ_F * D_F = -(D_F * Γ_F)) (u : (productDiracPMap D K D_F).domain) :
    let K_p := mapL K (1 : H_F →L[ℂ] H_F)
    ∃ hdom : mapL Γ Γ_F u ∈ (productDiracPMap D K D_F).domain, productDiracPMap D K D_F
      ⟨mapL Γ Γ_F u, hdom⟩ + (K_p * mapL Γ Γ_F * K_p) (productDiracPMap D K D_F u) = 0 := by
  intro K_p; have hdom := mapL_mem_productDiracPMap_domain (O := K) (D_F := D_F) (T := Γ_F) hΓdom
  refine ⟨hdom u, productDiracPMap_ext_pure D K D_F (fun v ↦ productDiracPMap D K D_F
      ⟨mapL Γ Γ_F v, hdom v⟩ + (K_p * mapL Γ Γ_F * K_p) (productDiracPMap D K D_F v)) (fun _ ↦ 0)
    (fun _ _ ↦ by rw [productDiracPMap_comp_mapL_add hdom, (productDiracPMap D K D_F).map_add,
      map_add, add_add_add_comm]) (fun _ _ ↦ (add_zero 0).symm) (fun x y ↦ ?_) u⟩
  have hKΓK : K * Γ * K = ε' • Γ := by rw [hKΓ, smul_mul_assoc, mul_assoc, hK2, mul_one]
  have hKK z : K (K z) = z := by simpa using DFunLike.congr_fun hK2 z
  have hDF_sum : D_F (Γ_F y) + Γ_F (D_F y) = 0 := by
    simpa [ContinuousLinearMap.mul_def, add_comm] using
      eq_neg_iff_add_eq_zero.mp (congrArg (fun T : H_F →L[ℂ] H_F ↦ T y) hΓF_DF)
  dsimp only [K_p]
  rw [show (⟨mapL Γ Γ_F (productDiracPure D K D_F x y), _⟩ : (productDiracPMap D K D_F).domain) =
      productDiracPure D K D_F ⟨Γ x, hΓdom x⟩ (Γ_F y) from Subtype.ext (mapL_tmul Γ Γ_F x y),
    mapL_one_conj_mapL, productDiracPMap_tmul, productDiracPMap_tmul, map_add, mapL_tmul,
    mapL_tmul, hDΓ x, zsmul_tmul, show (K * Γ * K) (D x) = ε' • Γ (D x) by rw [hKΓK]; rfl,
    show (K * Γ * K) (K x) = K (Γ x) by simp [ContinuousLinearMap.mul_def, hKK], zsmul_tmul,
    neg_zsmul, add_add_add_comm, neg_add_cancel, zero_add, ← tmul_add, hDF_sum, tmul_zero]

/-! ### 4. Emergence of the `K`-Morphism, Independent Fluctuations, and Krein Evaluation (§5.2) -/

/-- Bounded pseudo-Riemannian product Dirac operator `D^K_p := D^K ⊗̂ 1_F + 1 ⊗̂ D_F`. -/
@[expose] def kreinProductDiracCLM (DK : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) :
    HilbertTensor ℂ H H_F →L[ℂ] HilbertTensor ℂ H H_F := mapL DK 1 + mapL 1 D_F
theorem kreinProductDiracCLM_def (DK : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) :
    kreinProductDiracCLM DK D_F = mapL DK 1 + mapL 1 D_F := rfl
@[simp] theorem kreinProductDiracCLM_tmul (DK : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) (x : H)
    (y : H_F) : kreinProductDiracCLM DK D_F (tmul ℂ x y) = tmul ℂ (DK x) y + tmul ℂ x (D_F y) :=
  by simp [kreinProductDiracCLM_def]
/-- Factorization `D_p = (K ⊗̂ 1_F) (D^K ⊗̂ 1_F + 1 ⊗̂ D_F)` for `D^K = K * D` when `K² = 1`. -/
theorem productDiracCLM_eq_mul_kreinProductDiracCLM {D K : H →L[ℂ] H} (hK2 : K * K = 1)
    (D_F : H_F →L[ℂ] H_F) : productDiracCLM D K D_F = mapL K 1 * kreinProductDiracCLM (K * D) D_F
    := by rw [productDiracCLM_def, kreinProductDiracCLM_def, mul_add, ← mapL_mul, ← mapL_mul,
  ← mul_assoc, hK2, one_mul, mul_one, mul_one, one_mul]
/-- Unbounded factorization `D_p = (K ⊗̂ 1_F) ∘ (D^K ⊗ 1_F + 1 ⊗ D_F)` on `productDiracPMap`. -/
theorem productDiracPMap_eq_compLeftCLM_kreinProductDiracPMap {D : H →ₗ.[ℂ] H} {K : H →L[ℂ] H}
    (hK2 : K * K = 1) (D_F : H_F →L[ℂ] H_F) : productDiracPMap D K D_F =
      compLeftCLM (mapL K 1) (productDiracPMap (compLeftCLM K D) 1 D_F) := by
  have hKK z : K (K z) = z := by simpa using DFunLike.congr_fun hK2 z
  refine LinearPMap.ext rfl fun u hu _ ↦ productDiracPMap_ext_pure D K D_F
    (productDiracPMap D K D_F) (fun v ↦ mapL K (1 : H_F →L[ℂ] H_F)
      (productDiracPMap (compLeftCLM K D) 1 D_F ⟨v.1, v.2⟩)) (productDiracPMap D K D_F).map_add
    (fun v₁ v₂ ↦ by rw [show (⟨(v₁ + v₂).1, (v₁ + v₂).2⟩ :
      (productDiracPMap (compLeftCLM K D) 1 D_F).domain) = ⟨v₁.1, v₁.2⟩ + ⟨v₂.1, v₂.2⟩ from rfl,
      (productDiracPMap (compLeftCLM K D) 1 D_F).map_add, map_add]) (fun x y ↦ by
      rw [productDiracPMap_tmul]; change _ = mapL K 1 (productDiracPMap (compLeftCLM K D) 1 D_F
        (productDiracPure (compLeftCLM K D) 1 D_F ⟨x.1, x.2⟩ y))
      rw [productDiracPMap_tmul, map_add, mapL_tmul, mapL_tmul, one_apply_eq_self]
      change _ = tmul ℂ (K (K (D x))) y + tmul ℂ (K x) (D_F y); rw [hKK]) ⟨u, hu⟩
/-- Factorization of the bounded product twisted derivation for `K * K = 1` and `ρa₁ = K a₁ K`. -/
theorem productDiracCLM_deriv_factorization {D K a₁ ρa₁ : H →L[ℂ] H} (D_F a₂ : H_F →L[ℂ] H_F)
    (hK2 : K * K = 1) (htw : ρa₁ = K * a₁ * K) :
    productDiracCLM D K D_F * mapL a₁ a₂ - mapL ρa₁ a₂ * productDiracCLM D K D_F =
      mapL K 1 * (mapL ((K * D) * a₁ - a₁ * (K * D)) a₂ + mapL a₁ (D_F * a₂ - a₂ * D_F)) := by
  have htw' : K * a₁ = ρa₁ * K := by rw [htw, mul_assoc, hK2, mul_one]
  rw [productDiracCLM_deriv_of_twist D K a₁ ρa₁ D_F a₂ htw', mul_add, ← mapL_mul, ← mapL_mul,
    one_mul, one_mul]; congr 2; rw [mul_sub, ← mul_assoc K (K * D) a₁, ← mul_assoc K K D, hK2,
    one_mul, ← mul_assoc K a₁ (K * D), htw', mul_assoc ρa₁ K (K * D), ← mul_assoc K K D, hK2,
    one_mul]
/-- Unbounded factorization of the extended product twisted commutator. -/
theorem twistedCommutatorCLM_productDiracPMap_factorization [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    {K a₁ : H →L[ℂ] H} (hK : IsFundamentalTwist K) (D_F a₂ : H_F →L[ℂ] H_F)
    (hd : Dense (D.domain : Set H)) (hlip : IsTwistedOperatorLipschitz D a₁ (K * a₁ * K))
    (hT : (compLeftCLM K D).IsOperatorLipschitz a₁) (hlip_p : IsTwistedOperatorLipschitz
      (productDiracPMap D K D_F) (mapL a₁ a₂) (mapL (K * a₁ * K) a₂)) :
    twistedCommutatorCLM (productDiracPMap D K D_F) (dense_productDiracPMap_domain D K D_F hd)
      hlip_p = mapL K 1 * (mapL ((compLeftCLM K D).commutatorCLM hd hT) a₂ +
        mapL a₁ (D_F * a₂ - a₂ * D_F)) := by
  have htw : (K * a₁ * K) * K = K * a₁ := by rw [mul_assoc, hK.mul_self, mul_one]
  rw [twistedCommutatorCLM_productDiracPMap D K D_F a₂ hd hlip hlip_p, htw,
    twistedCommutatorCLM_eq_mul_commutatorCLM_compLeftCLM hK D hd hlip hT, mul_add,
    ← mapL_mul, ← mapL_mul, one_mul, one_mul, mapL_sub_right_eq, add_sub_assoc]
/-- Conjugations by `Ũ ⊗̂ 1_F` and `Ũ† ⊗̂ 1_F` preserve `K ⊗̂ D_F` (`D_F ≠ 0`) iff
`IsKUnitary K Ũ`. -/
theorem preserves_finiteMassTerm_iff_isKUnitary [CompleteSpace H] {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) {D_F : H_F →L[ℂ] H_F} (hDF : D_F ≠ 0) (Utilde : H →L[ℂ] H) :
    let P_pres := mapL Utilde 1 * mapL K D_F * mapL (star Utilde) 1 = mapL K D_F ∧
      mapL (star Utilde) 1 * mapL K D_F * mapL Utilde 1 = mapL K D_F
    (P_pres ↔ Utilde * K * star Utilde = K ∧ star Utilde * K * Utilde = K) ∧
      (P_pres ↔ IsKUnitary K Utilde) := by
  intro P_pres
  have heqv : P_pres ↔ Utilde * K * star Utilde = K ∧ star Utilde * K * Utilde = K := by
    dsimp only [P_pres]; simp only [← mapL_mul, one_mul, mul_one, mapL_left_inj_of_ne_zero hDF]
  exact ⟨heqv, heqv.trans (isKUnitary_iff_star_mul_K_mul hK Utilde).symm⟩
private theorem twistAdjoint_conj_twist [CompleteSpace H] {K T : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) : twistAdjoint K (K * T * K) = star T := by
  rw [hK.twistAdjoint_eq, star_mul, star_mul, hK.2.star_eq]
  calc K * (K * star T * K) * K = (K * K) * star T * (K * K) := by simp only [mul_assoc]
    _ = star T := by rw [hK.mul_self, one_mul, mul_one]
private theorem unitary_bimodule_fluctuation_finite [CompleteSpace H_F] {D_F u : H_F →L[ℂ] H_F}
    {J_F : H_F ≃ₗᵢ⋆[ℂ] H_F} {ε₁F : ℤ} (hu : u ∈ unitary (H_F →L[ℂ] H_F)) (hJDF : ∀ y, D_F
      (J_F y) = ε₁F • J_F (D_F y)) (hc₀ : Commute u (antiunitaryConjCLM J_F u)) (hc₀s : Commute
      (star u) (antiunitaryConjCLM J_F (star u))) (hc₁ : Commute (D_F * star u - star u * D_F)
      (antiunitaryConjCLM J_F (star u))) :
    let U := u * antiunitaryConjCLM J_F u; let AF := u * (D_F * star u - star u * D_F)
    U ∈ unitary (H_F →L[ℂ] H_F) ∧
      U * D_F * star U = D_F + AF + ε₁F • antiunitaryConjCLM J_F AF := by
  intro U AF; let Ju := antiunitaryConjCLM J_F u; let Jsu := antiunitaryConjCLM J_F (star u)
  have hJu : Ju * Jsu = 1 ∧ Jsu * Ju = 1 := by
    have h1 : antiunitaryConjCLM J_F (1 : H_F →L[ℂ] H_F) = 1 := by
      ext y; simp [antiunitaryConjCLM_apply]
    exact ⟨by dsimp [Ju, Jsu]; rw [← antiunitaryConjCLM_mul, Unitary.mul_star_self_of_mem hu, h1],
      by dsimp [Ju, Jsu]; rw [← antiunitaryConjCLM_mul, Unitary.star_mul_self_of_mem hu, h1]⟩
  have hstU : star U = star u * Jsu := by
    dsimp [U, Jsu]; rw [star_mul, star_antiunitaryConjCLM]; exact hc₀s.symm.eq
  have huDF : u * D_F * star u = AF + D_F := by
    symm; dsimp [AF]; rw [mul_sub, ← mul_assoc u _ D_F, Unitary.mul_star_self_of_mem hu, one_mul,
      sub_add_cancel, mul_assoc]
  have hp1 : Ju * AF * Jsu = AF := by
    change Ju * (u * (D_F * star u - star u * D_F)) * Jsu = _
    calc Ju * (u * (D_F * star u - star u * D_F)) * Jsu
        = (Ju * u) * ((D_F * star u - star u * D_F) * Jsu) := by simp only [mul_assoc]
      _ = u * ((Ju * Jsu) * (D_F * star u - star u * D_F)) := by
          rw [hc₀.symm.eq, hc₁.eq]; simp only [mul_assoc]; rfl
      _ = u * (D_F * star u - star u * D_F) := by rw [hJu.1, one_mul]
  have hp2 : Ju * D_F * Jsu = ε₁F • antiunitaryConjCLM J_F AF + D_F := by
    ext y; change J_F (u (J_F.symm (D_F (J_F ((star u) (J_F.symm y)))))) = _
    rw [J_F.symm_apply_eq.mpr (by rw [map_zsmul, hJDF _]), map_zsmul u, map_zsmul J_F]
    change ε₁F • J_F ((u * D_F * star u) (J_F.symm y)) = _
    rw [huDF, add_apply, map_add, smul_add]
    have h1 := (hJDF (J_F.symm y)).symm; rw [J_F.apply_symm_apply] at h1; rw [h1]; rfl
  refine ⟨Submonoid.mul_mem _ hu (by rw [Unitary.mem_iff, star_antiunitaryConjCLM]; exact
    ⟨hJu.2, hJu.1⟩), ?_⟩; have hUeq : U = Ju * u := hc₀.eq
  rw [hstU, hUeq, show (Ju * u) * D_F * (star u * Jsu) = Ju * (u * D_F * star u) * Jsu by
    simp only [mul_assoc], huDF, mul_add, add_mul, hp1, hp2]; abel

section IndependentFluctuations
variable [CompleteSpace H] [CompleteSpace H_F] {A₁ A_F : Type*} [NonUnitalRing A₁] [Module ℂ A₁]
  [StarRing A₁] [NonUnitalRing A_F] [Module ℂ A_F] [StarRing A_F] {S : TwistedSpectralTriple A₁ H}
  {ε₀ ε₁ ε : ℤ} (R : S.RealStructure ε₀ ε₁) {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
  (htw : ∀ a, S.rep (S.twist a) = K * S.rep a * K) (hε : ε ^ 2 = 1) (hJK : ∀ x, R.conj (K x) =
    ε • K (R.conj x)) {uK : A₁} (huK : IsKUnitary K (S.rep uK)) {S_F : TauCeti.SpectralTriple A_F
    H_F} {ε₀F ε₁F : ℤ} (R_F : S_F.RealStructure ε₀F ε₁F) {D_F : H_F →L[ℂ] H_F} (hDF : ∀ y :
    S_F.dirac.domain, S_F.dirac y = D_F y) {u : A_F} (hu : S_F.rep u ∈ unitary (H_F →L[ℂ] H_F))
include hK htw hε hJK huK hDF hu
/-- Unbounded domain-level independent fluctuation identity on `productDiracPMap S.dirac K D_F`
for a manifold twisted spectral triple `(S, R)` and a finite spectral triple `(S_F, R_F)`. -/
theorem productDiracPMap_independent_fluctuation (x : S.dirac.domain) (y : H_F) :
    let P := S.toPseudoRiemannian K hK htw
    let UK := S.rep uK * antiunitaryConjCLM R.conj (S.rep uK); let VK := K * UK * K
    let U := S_F.rep u * antiunitaryConjCLM R_F.conj (S_F.rep u)
    let AK := P.rep (S.twist uK) * P.commutator (star uK)
    let AF := S_F.rep u * S_F.commutator (star u)
    let DK_fluct := pseudoRiemannianFluctuation P.dirac AK R.conj (ε * ε₁)
    let DF_fluct := D_F + AF + ε₁F • antiunitaryConjCLM R_F.conj AF
    IsKUnitary K VK ∧ U ∈ unitary (H_F →L[ℂ] H_F) ∧ twistAdjoint K (P.rep (S.twist uK)) =
      P.rep (star uK) ∧ AF = S_F.rep u * (D_F * star (S_F.rep u) - star (S_F.rep u) * D_F) ∧
      U * D_F * star U = DF_fluct ∧ ∃ (hdom : star UK x ∈ S.dirac.domain) (hdomV :
      twistAdjoint K VK x ∈ P.dirac.domain), VK (P.dirac ⟨twistAdjoint K VK x, hdomV⟩) =
      DK_fluct ⟨x.1, x.2⟩ ∧ mapL UK U (productDiracPMap S.dirac K D_F (productDiracPure S.dirac K
      D_F ⟨star UK x, hdom⟩ (star U y))) = mapL K 1 (productDiracPMap DK_fluct 1 DF_fluct
      (productDiracPure DK_fluct 1 DF_fluct ⟨x.1, x.2⟩ y)) := by
  intro P UK VK U AK AF DK_fluct DF_fluct; have hd_F := S_F.dense_domain.denseRange_val
  have hcomm_F : S_F.commutator (star u) = D_F * star (S_F.rep u) - star (S_F.rep u) * D_F :=
    ContinuousLinearMap.ext fun z ↦ hd_F.induction_on z (isClosed_eq (by fun_prop) (by fun_prop))
      fun w ↦ by rw [S_F.apply_commutator_domain]; change S_F.dirac ⟨S_F.rep (star u) w, _⟩ -
                    S_F.rep (star u) (S_F.dirac w) = _; rw [hDF, hDF]; simp [map_star S_F.rep]
  have hJDF : ∀ z, D_F (R_F.conj z) = ε₁F • R_F.conj (D_F z) := by
    simp only [← Int.cast_smul_eq_zsmul ℂ ε₁F]
    refine fun z ↦ hd_F.induction_on z (isClosed_eq (D_F.continuous.comp R_F.conj.continuous)
      ((R_F.conj.continuous.comp D_F.continuous).const_smul (ε₁F : ℂ))) fun w ↦ ?_
    have h1 := R_F.dirac_conj w
    rwa [hDF ⟨R_F.conj (w : H_F), R_F.conj_mem_domain w⟩, hDF w, ← Int.cast_smul_eq_zsmul ℂ]
      at h1
  obtain ⟨hU_mem, hfluct_F⟩ := unitary_bimodule_fluctuation_finite hu hJDF
    (by simpa [star_star] using R_F.commute_rep_oppRep u (star u))
    (by simpa [map_star S_F.rep] using R_F.commute_rep_oppRep (star u) u)
    (by simpa [← hcomm_F, map_star S_F.rep] using R_F.commute_commutator_oppRep (star u) u)
  have hUK : IsKUnitary K UK := huK.mul hK (huK.antiunitaryConjCLM hK R.conj hε hJK)
  have htw_vK : twistAdjoint K (P.rep (S.twist uK)) = P.rep (star uK) := by
    rw [S.toPseudoRiemannian_rep, htw uK, twistAdjoint_conj_twist hK, ← map_star S.rep]
  have htwVK : twistAdjoint K VK = star UK := twistAdjoint_conj_twist hK
  obtain ⟨hdom, htype2⟩ := twistedFluctuation_eq_type2 R hK htw huK x
  have hdomV : twistAdjoint K VK x ∈ P.dirac.domain := by rw [htwVK]; exact hdom
  let Aρ := S.rep uK * S.twistedCommutator (star uK); let xp : DK_fluct.domain := ⟨x.1, x.2⟩
  have hAK_eq : K * Aρ = AK := by
    dsimp only [AK, P, Aρ]; rw [S.toPseudoRiemannian_rep, htw uK,
      S.twistedCommutator_eq_mul_commutator_toPseudoRiemannian K hK htw (star uK)]
    simp only [mul_assoc]
  have hUK_Dx : UK (S.dirac ⟨star UK x, hdom⟩) = K (DK_fluct xp) := htype2.trans <|
    (LinearPMap.congr_fun (twistedFluctuation_eq_compLeftCLM_pseudoRiemannianFluctuation hK
      S.dirac Aρ R.conj hε hJK ε₁) x.2 x.2).trans <| by
    change K (pseudoRiemannianFluctuation P.dirac (K * Aρ) R.conj (ε * ε₁) xp) = K (DK_fluct xp)
    dsimp only [DK_fluct]; rw [hAK_eq]
  have hVK_fluct : VK (P.dirac ⟨twistAdjoint K VK x, hdomV⟩) = DK_fluct xp := by
    have hsub : (⟨twistAdjoint K VK x, hdomV⟩ : S.dirac.domain) = ⟨star UK x, hdom⟩ :=
      Subtype.ext (DFunLike.congr_fun htwVK (x : H))
    change (K * UK * K) (K (S.dirac ⟨twistAdjoint K VK x, hdomV⟩)) = _; rw [hsub]
    change (K * UK * (K * K)) (S.dirac ⟨star UK x, hdom⟩) = _
    rw [hK.mul_self, mul_one, mul_apply_eq_comp, hUK_Dx]
    simpa using congrArg (fun T : H →L[ℂ] H ↦ T (DK_fluct xp)) hK.mul_self
  have hDF_eq : U * D_F * star U = DF_fluct := by dsimp only [DF_fluct, AF]; rwa [hcomm_F]
  have hUy : U ((star U) y) = y := DFunLike.congr_fun (Unitary.mul_star_self_of_mem hU_mem) y
  have hUKx : UK (K ((star UK) (x : H))) = K (x : H) :=
    DFunLike.congr_fun (((isKUnitary_iff_star_mul_K_mul hK UK).mp hUK).1) (x : H)
  have hDFy : U (D_F ((star U) y)) = DF_fluct y := DFunLike.congr_fun hDF_eq y
  refine ⟨hUK.conj_fundamentalTwist hK, hU_mem, htw_vK, by rw [← hcomm_F], hDF_eq, hdom, hdomV,
    hVK_fluct, ?_⟩
  change _ = mapL K 1 (productDiracPMap DK_fluct 1 DF_fluct
    (productDiracPure DK_fluct 1 DF_fluct xp y))
  rw [productDiracPMap_tmul, map_add, mapL_tmul, mapL_tmul]; dsimp only
  rw [hUy, hUKx, hDFy, hUK_Dx, productDiracPMap_tmul, map_add, mapL_tmul, mapL_tmul]
  simp only [one_apply_eq_self]; rfl
/-- Bounded operator independent fluctuation identity for `productDiracCLM D K D_F` when
`S.dirac` acts as `D : H →L[ℂ] H` and `S_F.dirac` acts as `D_F : H_F →L[ℂ] H_F`. -/
theorem productDiracCLM_independent_fluctuation {D : H →L[ℂ] H}
    (hD : ∀ x : S.dirac.domain, S.dirac x = D x) :
    let vK := K * S.rep uK * K; let UK := S.rep uK * antiunitaryConjCLM R.conj (S.rep uK)
    let VK := K * UK * K; let U := S_F.rep u * antiunitaryConjCLM R_F.conj (S_F.rep u)
    let DK := K * D; let AK := vK * (DK * twistAdjoint K vK - twistAdjoint K vK * DK)
    let AF := S_F.rep u * (D_F * star (S_F.rep u) - star (S_F.rep u) * D_F)
    let DK_fluct := DK + AK + (ε * ε₁) • antiunitaryConjCLM R.conj AK
    let DF_fluct := D_F + AF + ε₁F • antiunitaryConjCLM R_F.conj AF
    IsKUnitary K VK ∧ U ∈ unitary (H_F →L[ℂ] H_F) ∧ VK * DK * twistAdjoint K VK = DK_fluct ∧
      U * D_F * star U = DF_fluct ∧
      mapL UK U * productDiracCLM D K D_F * mapL (star UK) (star U) =
        mapL K 1 * kreinProductDiracCLM DK_fluct DF_fluct := by
  intro vK UK VK U DK AK AF DK_fluct DF_fluct; let P := S.toPseudoRiemannian K hK htw
  have hd := S.dense_domain.denseRange_val
  obtain ⟨hVK', hU_mem, htw_vK, hAF_eq, _, _⟩ :=
    productDiracPMap_independent_fluctuation R hK htw hε hJK huK R_F hDF hu 0 0
  have hUDF : U * D_F * star U = DF_fluct := by dsimp only [DF_fluct, AF]; rwa [← hAF_eq]
  have hPdirac w : P.dirac w = DK w := by change K (S.dirac ⟨w.1, w.2⟩) = (K * D) w; rw [hD]; rfl
  have hAK_eq : P.rep (S.twist uK) * P.commutator (star uK) = AK := by
    have hcomm : P.commutator (star uK) = DK * twistAdjoint K vK - twistAdjoint K vK * DK :=
      ContinuousLinearMap.ext fun z ↦ hd.induction_on z (isClosed_eq (by fun_prop) (by fun_prop))
        fun w ↦ by
          change P.commutator (star uK) ((⟨w.1, w.2⟩ : P.dirac.domain) : H) = _
          rw [P.apply_commutator_domain]; change P.dirac ⟨P.rep (star uK) w, _⟩ - P.rep (star uK)
            (P.dirac ⟨w.1, w.2⟩) = _; rw [hPdirac, hPdirac]
          change DK (P.rep (star uK) w) - P.rep (star uK) (DK w) = _
          rw [← htw_vK, S.toPseudoRiemannian_rep, htw uK]; rfl
    rw [S.toPseudoRiemannian_rep, htw uK, hcomm]
  have hfluct_K : VK * DK * twistAdjoint K VK = DK_fluct := ContinuousLinearMap.ext fun z ↦
    hd.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun w ↦ by
      obtain ⟨_, _, _, _, _, _, hdomV, hVK_w, _⟩ :=
        productDiracPMap_independent_fluctuation R hK htw hε hJK huK R_F hDF hu w 0
      rw [show (VK * DK * twistAdjoint K VK) (w : H) =
          VK (P.dirac ⟨twistAdjoint K VK w, hdomV⟩) by rw [hPdirac]; rfl, hVK_w, hAK_eq]
      let wp : P.dirac.domain := ⟨w.1, w.2⟩
      change pseudoRiemannianFluctuation P.dirac AK R.conj (ε * ε₁) wp = DK_fluct (w : H)
      rw [pseudoRiemannianFluctuation_apply, hPdirac]
      change AK w + (ε * ε₁) • R.conj (AK (R.conj.symm w)) + DK w =
        DK w + AK w + (ε * ε₁) • R.conj (AK (R.conj.symm w)); abel
  have hUK : IsKUnitary K UK := huK.mul hK (huK.antiunitaryConjCLM hK R.conj hε hJK)
  have hUK_D : UK * D * star UK = K * DK_fluct := by
    rw [← hfluct_K, twistAdjoint_conj_twist hK]; dsimp only [VK, DK]
    calc UK * D * star UK = (K * K) * UK * (K * K) * D * star UK := by
          rw [hK.mul_self, one_mul, mul_one]
      _ = K * ((K * UK * K) * (K * D) * star UK) := by simp only [mul_assoc]
  refine ⟨hVK', hU_mem, hfluct_K, hUDF, ?_⟩
  rw [productDiracCLM_def, kreinProductDiracCLM_def, mul_add, add_mul, mul_add]
  simp only [← mapL_mul, mul_one, one_mul, hUK_D,
    ((isKUnitary_iff_star_mul_K_mul hK UK).mp hUK).1, hUDF]
  rw [Unitary.mul_star_self_of_mem hU_mem]
end IndependentFluctuations

@[simp] theorem kreinInner_mapL_one_tmul (K : H →L[ℂ] H) (ψ₁ ψ₁' : H) (ψ₂ ψ₂' : H_F) :
    kreinInner (mapL K (1 : H_F →L[ℂ] H_F)) (tmul ℂ ψ₁ ψ₂) (tmul ℂ ψ₁' ψ₂') =
      kreinInner K ψ₁ ψ₁' * ⟪ψ₂, ψ₂'⟫_ℂ := by
  rw [kreinInner_def, kreinInner_def, mapL_tmul, one_apply_eq_self, inner_tmul]
/-- Product Krein evaluation of `D_p = D ⊗̂ 1_F + K ⊗̂ D_F` on pure tensors (`K * K = 1`). -/
theorem inner_productDiracCLM_tmul {D K : H →L[ℂ] H} (hK2 : K * K = 1) (D_F : H_F →L[ℂ] H_F)
    (ψ₁ ψ₁' : H) (ψ₂ ψ₂' : H_F) :
    let mid := kreinInner (mapL K 1) (tmul ℂ ψ₁ ψ₂)
      (kreinProductDiracCLM (K * D) D_F (tmul ℂ ψ₁' ψ₂'))
    ⟪tmul ℂ ψ₁ ψ₂, productDiracCLM D K D_F (tmul ℂ ψ₁' ψ₂')⟫_ℂ = mid ∧ mid =
      kreinInner K ψ₁ ((K * D) ψ₁') * ⟪ψ₂, ψ₂'⟫_ℂ + kreinInner K ψ₁ ψ₁' * ⟪ψ₂, D_F ψ₂'⟫_ℂ :=
  ⟨by rw [productDiracCLM_eq_mul_kreinProductDiracCLM hK2 D_F, kreinInner_def]; rfl,
   by simp only [kreinProductDiracCLM_tmul, kreinInner_add_right, kreinInner_mapL_one_tmul]⟩
/-- Unbounded domain-level Krein evaluation of `productDiracPMap D K D_F` on pure tensors. -/
theorem inner_productDiracPMap_tmul {D : H →ₗ.[ℂ] H} {K : H →L[ℂ] H} (hK2 : K * K = 1)
    (D_F : H_F →L[ℂ] H_F) (ψ₁ : H) (ψ₁' : D.domain) (ψ₂ ψ₂' : H_F) :
    let mid := kreinInner (mapL K 1) (tmul ℂ ψ₁ ψ₂) (productDiracPMap (compLeftCLM K D) 1 D_F
      (productDiracPure (compLeftCLM K D) 1 D_F ⟨ψ₁'.1, ψ₁'.2⟩ ψ₂'))
    ⟪tmul ℂ ψ₁ ψ₂, productDiracPMap D K D_F (productDiracPure D K D_F ψ₁' ψ₂')⟫_ℂ = mid ∧
      mid = kreinInner K ψ₁ (compLeftCLM K D ⟨ψ₁'.1, ψ₁'.2⟩) * ⟪ψ₂, ψ₂'⟫_ℂ +
        kreinInner K ψ₁ (ψ₁' : H) * ⟪ψ₂, D_F ψ₂'⟫_ℂ := by
  intro mid; let ψk : (compLeftCLM K D).domain := ⟨ψ₁'.1, ψ₁'.2⟩
  refine ⟨congrArg (⟪tmul ℂ ψ₁ ψ₂, ·⟫_ℂ) (LinearPMap.congr_fun
    (productDiracPMap_eq_compLeftCLM_kreinProductDiracPMap hK2 D_F)
    (tmul_mem_productDiracPMap_domain D K D_F ψ₁' ψ₂')
    (tmul_mem_productDiracPMap_domain (compLeftCLM K D) 1 D_F ψk ψ₂')), ?_⟩
  change kreinInner (mapL K 1) (tmul ℂ ψ₁ ψ₂) (productDiracPMap (compLeftCLM K D) 1 D_F
    (productDiracPure (compLeftCLM K D) 1 D_F ψk ψ₂')) = _
  rw [productDiracPMap_tmul, kreinInner_add_right, one_apply_eq_self, kreinInner_mapL_one_tmul,
    kreinInner_mapL_one_tmul]
/-- Invariance of the product `(K ⊗̂ 1_F)`-Krein evaluation under `(K ⊗̂ 1_F)`-unitaries. -/
theorem kreinInner_mapL_one_conj_kUnitary [CompleteSpace H] [CompleteSpace H_F]
    {K : H →L[ℂ] H} (hK : IsFundamentalTwist K) : let HT := HilbertTensor ℂ H H_F
    (∀ {W : HT →L[ℂ] HT}, IsKUnitary (mapL K 1) W → ∀ (T : HT →L[ℂ] HT) (Ψ Ψ' : HT),
      kreinInner (mapL K 1) (W Ψ) ((W * T * twistAdjoint (mapL K 1) W) (W Ψ')) =
        kreinInner (mapL K 1) Ψ (T Ψ')) ∧ (∀ {Uhat : H →L[ℂ] H}, IsKUnitary K Uhat →
      ∀ (DK : H →L[ℂ] H) (D_F : H_F →L[ℂ] H_F) (ψ₁ ψ₁' : H) (ψ₂ ψ₂' : H_F), kreinInner K
        (Uhat ψ₁) ((Uhat * DK * twistAdjoint K Uhat) (Uhat ψ₁')) * ⟪ψ₂, ψ₂'⟫_ℂ + kreinInner K
        (Uhat ψ₁) (Uhat ψ₁') * ⟪ψ₂, D_F ψ₂'⟫_ℂ = kreinInner K ψ₁ (DK ψ₁') * ⟪ψ₂, ψ₂'⟫_ℂ +
        kreinInner K ψ₁ ψ₁' * ⟪ψ₂, D_F ψ₂'⟫_ℂ) :=
  ⟨fun {_W} hW T Ψ Ψ' ↦ kreinInner_conj_kUnitary hK.mapL_one hW T Ψ Ψ',
    fun {_Uhat} hU DK _ ψ₁ ψ₁' _ _ ↦ by rw [kreinInner_conj_kUnitary hK hU DK ψ₁ ψ₁',
      (preserves_kreinInner_iff K _).mpr ((isKUnitary_iff_star_mul_K_mul hK _).mp hU).2 ψ₁ ψ₁']⟩
end ProductAndEmergence
end Papers.arxiv_2502_18105
