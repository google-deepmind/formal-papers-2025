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
public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent

import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Krein Space Adjoints and Pseudo-Riemannian Spectral Triples

Formalization of Section 3.1 of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an
almost-commutative twisted spectral triple* (`arXiv:2502.18105v3`), under standard Lean axioms:

1. Converse characterization of `K`-unitary transformations via preservation of the quadratic
   Krein evaluation `ψ ↦ ⟨ψ, ψ⟩_K` by `U` and `U†`, proved by complex inner-product polarization.
2. Unbounded `K`-adjoints `kreinPMapAdjoint`, `K`-self-adjointness `IsKSelfAdjoint`, equivalence
   with Hilbert self-adjointness of `K ∘ D`, closedness and domain density, and the finite
   matrix bridge to `Matrix.IsPseudoHermitianWith` and `Matrix.kreinSesqForm`.
3. `PseudoRiemannianSpectralTriple`, bounded commutators and differential one-forms, compactness
   via the fundamental Dirac operator `K ∘ D^K`, `EvenStructure`, `RealStructure`, the
   even-dimensional KO-dimension sign table `koDimSignParams`, and recovery of
   `TauCeti.SpectralTriple` when `K = 1`.

## Main declarations

* `Papers.arxiv_2502_18105.preserves_kreinInner_self_iff`,
  `Papers.arxiv_2502_18105.preserves_kreinInner_self_and_star_iff_conj_eq`,
  `Papers.arxiv_2502_18105.preserves_kreinInner_self_and_star_iff_isKUnitary`
* `Papers.arxiv_2502_18105.compLeftCLM`, `Papers.arxiv_2502_18105.fundamentalTwistLIE`,
  `Papers.arxiv_2502_18105.kreinPMapAdjoint`, `Papers.arxiv_2502_18105.IsKSelfAdjoint`,
  `Papers.arxiv_2502_18105.isKSelfAdjoint_iff_isSelfAdjoint_comp`,
  `Papers.arxiv_2502_18105.isKSelfAdjoint_toEuclideanCLM_iff_isPseudoHermitianWith`
* `Papers.arxiv_2502_18105.PseudoRiemannianSpectralTriple`,
  `Papers.arxiv_2502_18105.PseudoRiemannianSpectralTriple.EvenStructure`,
  `Papers.arxiv_2502_18105.PseudoRiemannianSpectralTriple.RealStructure`,
  `Papers.arxiv_2502_18105.PseudoRiemannianSpectralTriple.koDimSignParams`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.1 (`\label{SubsecIndefinite}`,
  converse `K`-unitarity lines 847–854, Definition Pseudo-Riemannian spectral triple, Table
  `\label{KoDimTable}`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_18105

open Complex Filter
open scoped InnerProductSpace ComplexStarModule TensorProduct

/-! ### 1. Converse `K`-Unitarity and Unbounded `K`-Self-Adjointness (§3.1) -/

section KreinUnitaryPolarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Polarization characterization: a bounded operator `U` preserves the quadratic Krein evaluation
`ψ ↦ ⟨ψ, ψ⟩_K` on a complex Hilbert space if and only if `U† K U = K`. -/
theorem preserves_kreinInner_self_iff (K U : H →L[ℂ] H) :
    (∀ ψ : H, kreinInner K (U ψ) (U ψ) = kreinInner K ψ ψ) ↔ star U * K * U = K := by
  constructor
  · intro h
    suffices hlin : (star U * K * U).toLinearMap = K.toLinearMap by
      exact ContinuousLinearMap.coe_inj.mp hlin
    refine (ext_inner_map _ _).mp fun ψ ↦ (RingHom.injective (starRingEnd ℂ)) ?_
    calc starRingEnd ℂ ⟪(star U * K * U).toLinearMap ψ, ψ⟫_ℂ
        = ⟪ψ, (star U * K * U) ψ⟫_ℂ := inner_conj_symm ψ _
      _ = ⟪ψ, ContinuousLinearMap.adjoint U (K (U ψ))⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint]; simp only [mul_assoc]; rfl
      _ = ⟪U ψ, K (U ψ)⟫_ℂ := ContinuousLinearMap.adjoint_inner_right U ψ (K (U ψ))
      _ = kreinInner K (U ψ) (U ψ) := rfl
      _ = kreinInner K ψ ψ := h ψ
      _ = ⟪ψ, K ψ⟫_ℂ := rfl
      _ = starRingEnd ℂ ⟪K.toLinearMap ψ, ψ⟫_ℂ := (inner_conj_symm ψ (K ψ)).symm
  · intro h ψ
    exact (preserves_kreinInner_iff K U).mpr h ψ ψ

/-- Both `ψ ↦ U ψ` and `ψ ↦ U† ψ` preserve `⟨ψ, ψ⟩_K` if and only if
`U† K U = K` and `U K U† = K`. -/
theorem preserves_kreinInner_self_and_star_iff_conj_eq (K U : H →L[ℂ] H) :
    ((∀ ψ : H, kreinInner K (U ψ) (U ψ) = kreinInner K ψ ψ) ∧
      (∀ ψ : H, kreinInner K (star U ψ) (star U ψ) = kreinInner K ψ ψ)) ↔
      star U * K * U = K ∧ U * K * star U = K := by
  rw [preserves_kreinInner_self_iff K U, preserves_kreinInner_self_iff K (star U), star_star]

/-- For a fundamental twist `K`, the transformations `ψ ↦ U ψ` and `ψ ↦ U† ψ` both preserve the
quadratic Krein form `⟨ψ, ψ⟩_K` if and only if `U` is `K`-unitary. -/
theorem preserves_kreinInner_self_and_star_iff_isKUnitary {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (U : H →L[ℂ] H) :
    ((∀ ψ : H, kreinInner K (U ψ) (U ψ) = kreinInner K ψ ψ) ∧
      (∀ ψ : H, kreinInner K (star U ψ) (star U ψ) = kreinInner K ψ ψ)) ↔
      IsKUnitary K U := by
  rw [preserves_kreinInner_self_and_star_iff_conj_eq, and_comm,
    ← isKUnitary_iff_star_mul_K_mul hK U]

end KreinUnitaryPolarization

section CompLeftPMap

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Left composition `x ↦ K (D x)` of a partial linear map `D` with a bounded operator `K`. -/
@[expose] def compLeftCLM (K : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  { domain := D.domain, toFun := K.toLinearMap.comp D.toFun }

/-- Definitional unfolding of `compLeftCLM`. -/
theorem compLeftCLM_def (K : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    compLeftCLM K D = { domain := D.domain, toFun := K.toLinearMap.comp D.toFun } := rfl

@[simp] theorem compLeftCLM_domain (K : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    (compLeftCLM K D).domain = D.domain := rfl

@[simp] theorem compLeftCLM_apply (K : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (x : D.domain) :
    compLeftCLM K D x = K (D x) := rfl

@[simp] theorem compLeftCLM_one (D : H →ₗ.[ℂ] H) : compLeftCLM (1 : H →L[ℂ] H) D = D := by
  ext x y hxy <;> rfl

@[simp] theorem compLeftCLM_compLeftCLM (K₁ K₂ : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    compLeftCLM K₁ (compLeftCLM K₂ D) = compLeftCLM (K₁ * K₂) D := by
  ext x y hxy <;> rfl

end CompLeftPMap

section KreinPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The identity operator `1 : H →L[ℂ] H` is a fundamental twist. -/
theorem isFundamentalTwist_one : IsFundamentalTwist (1 : H →L[ℂ] H) := by
  rw [isFundamentalTwist_iff]; simp

/-- A fundamental twist `K` bundled as a unitary `LinearIsometryEquiv` `H ≃ₗᵢ[ℂ] H`. -/
@[expose] def fundamentalTwistLIE (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) : H ≃ₗᵢ[ℂ] H where
  toFun := K
  invFun := K
  left_inv x := by
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x) hK.mul_self
  right_inv x := by
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x) hK.mul_self
  map_add' := K.map_add
  map_smul' := K.map_smul
  norm_map' x := Unitary.norm_map ⟨K, hK.1⟩ x

@[simp] theorem fundamentalTwistLIE_apply (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (x : H) :
    fundamentalTwistLIE K hK x = K x := rfl

@[simp] theorem fundamentalTwistLIE_symm (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) :
    (fundamentalTwistLIE K hK).symm = fundamentalTwistLIE K hK := rfl

/-- The unbounded **`K`-adjoint** `D^{†_K} := K D† K`. -/
@[expose] def kreinPMapAdjoint (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) :
    H →ₗ.[ℂ] H :=
  LinearPMap.unitaryConj (fundamentalTwistLIE K hK) D.adjoint

/-- Definitional unfolding of `kreinPMapAdjoint`. -/
theorem kreinPMapAdjoint_def (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) :
    kreinPMapAdjoint K hK D = LinearPMap.unitaryConj (fundamentalTwistLIE K hK) D.adjoint := rfl

@[simp] theorem mem_kreinPMapAdjoint_domain_iff (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (D : H →ₗ.[ℂ] H) {x : H} :
    x ∈ (kreinPMapAdjoint K hK D).domain ↔ K x ∈ D.adjoint.domain := by
  rw [kreinPMapAdjoint_def, LinearPMap.mem_unitaryConj_domain_iff]; rfl

@[simp] theorem kreinPMapAdjoint_apply (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (D : H →ₗ.[ℂ] H) (x : (kreinPMapAdjoint K hK D).domain) :
    kreinPMapAdjoint K hK D x =
      K (D.adjoint ⟨K (x : H), (mem_kreinPMapAdjoint_domain_iff K hK D).mp x.property⟩) :=
  LinearPMap.unitaryConj_apply (fundamentalTwistLIE K hK) D.adjoint x

/-- An unbounded operator `D` is **`K`-self-adjoint** if it equals its unbounded `K`-adjoint. -/
@[expose] def IsKSelfAdjoint (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) : Prop :=
  kreinPMapAdjoint K hK D = D

/-- Definitional characterization of `IsKSelfAdjoint`. -/
theorem isKSelfAdjoint_iff (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) :
    IsKSelfAdjoint K hK D ↔ kreinPMapAdjoint K hK D = D := Iff.rfl

/-- A `K`-self-adjoint operator has dense domain in `H`. -/
theorem IsKSelfAdjoint.dense_domain {K : H →L[ℂ] H} {hK : IsFundamentalTwist K}
    {D : H →ₗ.[ℂ] H} (hD : IsKSelfAdjoint K hK D) : Dense (D.domain : Set H) := by
  by_contra hnd
  have hzero : ∀ x : D.domain, D x = 0 := fun x ↦ by
    have hx : (x : H) ∈ (kreinPMapAdjoint K hK D).domain := by rw [hD]; exact x.property
    have h0 := LinearPMap.adjoint_apply_of_not_dense hnd
      ⟨K (x : H), (mem_kreinPMapAdjoint_domain_iff K hK D).mp hx⟩
    have heq := LinearPMap.congr_fun hD hx x.property
    rw [kreinPMapAdjoint_apply, show D.adjoint ⟨K (x : H), _⟩ = 0 from h0, K.map_zero] at heq
    exact heq.symm
  have htop : D.domain = ⊤ := by
    rw [← hD, Submodule.eq_top_iff']
    intro y
    rw [mem_kreinPMapAdjoint_domain_iff, LinearPMap.mem_adjoint_domain_iff]
    have hfun : ⇑((innerₛₗ ℂ (K y)).comp D.toFun) = fun _ ↦ 0 := by funext x; simp [hzero x]
    rw [hfun]; exact continuous_const
  exact hnd (by rw [htop, Submodule.top_coe]; exact dense_univ)

private theorem mem_adjoint_compLeftCLM_domain_iff {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) (y : H) :
    y ∈ (compLeftCLM K D).adjoint.domain ↔ K y ∈ D.adjoint.domain := by
  rw [LinearPMap.mem_adjoint_domain_iff, LinearPMap.mem_adjoint_domain_iff]
  have hKadj : ContinuousLinearMap.adjoint K = K :=
    (ContinuousLinearMap.star_eq_adjoint K).symm.trans hK.2
  have hfun : ⇑((innerₛₗ ℂ y).comp (compLeftCLM K D).toFun) =
      ⇑((innerₛₗ ℂ (K y)).comp D.toFun) := by
    funext x; change ⟪y, K (D x)⟫_ℂ = ⟪K y, D x⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, hKadj]
  rw [hfun]
  rfl

/-- An unbounded operator `D` is `K`-self-adjoint iff `K ∘ D` is Hilbert-self-adjoint. -/
theorem isKSelfAdjoint_iff_isSelfAdjoint_comp {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (D : H →ₗ.[ℂ] H) :
    IsKSelfAdjoint K hK D ↔ IsSelfAdjoint (compLeftCLM K D) := by
  have hKadj : ContinuousLinearMap.adjoint K = K :=
    (ContinuousLinearMap.star_eq_adjoint K).symm.trans hK.2
  have hKK : ∀ z : H, K (K z) = z := fun z ↦ by
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T z) hK.mul_self
  constructor
  · intro hD
    have hd : Dense (D.domain : Set H) := hD.dense_domain
    have hdom : (compLeftCLM K D).adjoint.domain = (compLeftCLM K D).domain := by
      ext y; rw [mem_adjoint_compLeftCLM_domain_iff hK D y, compLeftCLM_domain,
        ← mem_kreinPMapAdjoint_domain_iff K hK D, hD]
    rw [LinearPMap.isSelfAdjoint_def]
    refine LinearPMap.ext hdom fun y hy hy' ↦ ?_
    have hyK : K y ∈ D.adjoint.domain := (mem_adjoint_compLeftCLM_domain_iff hK D y).mp hy
    have h_adj_eq : (compLeftCLM K D).adjoint ⟨y, hy⟩ = D.adjoint ⟨K y, hyK⟩ := by
      refine LinearPMap.adjoint_apply_eq (T := compLeftCLM K D) hd ⟨y, hy⟩ fun x ↦ ?_
      rw [LinearPMap.adjoint_isFormalAdjoint hd ⟨K y, hyK⟩ x]
      change ⟪K y, D x⟫_ℂ = ⟪y, K (D x)⟫_ℂ
      rw [← hKadj, ContinuousLinearMap.adjoint_inner_left, hKadj]
    have heq := LinearPMap.congr_fun hD ((mem_kreinPMapAdjoint_domain_iff K hK D).mpr hyK) hy'
    rw [kreinPMapAdjoint_apply] at heq
    have hDadj : D.adjoint ⟨K y, hyK⟩ = K (D ⟨y, hy'⟩) := by
      have h1 := congrArg K heq; dsimp only at h1; rwa [hKK] at h1
    rw [h_adj_eq, hDadj]; rfl
  · intro hKD
    have hd : Dense (D.domain : Set H) := hKD.dense_domain
    have hdom : (kreinPMapAdjoint K hK D).domain = D.domain := by
      ext y; rw [mem_kreinPMapAdjoint_domain_iff, ← mem_adjoint_compLeftCLM_domain_iff hK D y,
        LinearPMap.isSelfAdjoint_def.mp hKD, compLeftCLM_domain]
    rw [isKSelfAdjoint_iff]
    refine LinearPMap.ext hdom fun y hy hy' ↦ ?_
    have hyKD : y ∈ (compLeftCLM K D).adjoint.domain :=
      (mem_adjoint_compLeftCLM_domain_iff hK D y).mpr
        ((mem_kreinPMapAdjoint_domain_iff K hK D).mp hy)
    have h_adj_eq : D.adjoint ⟨K y, (mem_kreinPMapAdjoint_domain_iff K hK D).mp hy⟩ =
        (compLeftCLM K D).adjoint ⟨y, hyKD⟩ := by
      refine LinearPMap.adjoint_apply_eq (T := D) hd
        ⟨K y, (mem_kreinPMapAdjoint_domain_iff K hK D).mp hy⟩ fun x ↦ ?_
      rw [LinearPMap.adjoint_isFormalAdjoint (T := compLeftCLM K D) hd ⟨y, hyKD⟩ x]
      change ⟪y, K (D x)⟫_ℂ = ⟪K y, D x⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left, hKadj]
    have heq := LinearPMap.congr_fun (LinearPMap.isSelfAdjoint_def.mp hKD) hyKD hy'
    rw [kreinPMapAdjoint_apply, h_adj_eq, heq]
    change K (K (D ⟨y, hy'⟩)) = D ⟨y, hy'⟩; exact hKK _

/-- Every `K`-self-adjoint operator is closed. -/
theorem IsKSelfAdjoint.isClosed {K : H →L[ℂ] H} {hK : IsFundamentalTwist K}
    {D : H →ₗ.[ℂ] H} (hD : IsKSelfAdjoint K hK D) : D.IsClosed := by
  have hcl : IsClosed (compLeftCLM K D).graph.carrier :=
    ((isKSelfAdjoint_iff_isSelfAdjoint_comp hK D).mp hD).isClosed
  have hKK : ∀ z : H, K (K z) = z := fun z ↦ by
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T z) hK.mul_self
  let φ : H × H ≃ₜ H × H :=
    Homeomorph.prodCongr (Homeomorph.refl H) (fundamentalTwistLIE K hK).toHomeomorph
  have himg : (D.graph : Set (H × H)) = φ.symm '' (compLeftCLM K D).graph := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨hx, rfl, rfl⟩
      exact ⟨hx, K (D hx), ⟨hx, rfl, rfl⟩, Prod.ext rfl (hKK _)⟩
    · rintro ⟨a, b, ⟨ha, rfl, rfl⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨ha, rfl, (hKK (D ha)).symm⟩
  change IsClosed (D.graph : Set (H × H)); rw [himg]
  exact φ.symm.isClosedEmbedding.isClosed_iff_image_isClosed.mp hcl

/-- Symmetry of a `K`-self-adjoint operator with respect to `kreinInner K` on `D.domain`. -/
theorem IsKSelfAdjoint.kreinInner_apply {K : H →L[ℂ] H} {hK : IsFundamentalTwist K}
    {D : H →ₗ.[ℂ] H} (hD : IsKSelfAdjoint K hK D) (x y : D.domain) :
    kreinInner K (D x) y = kreinInner K x (D y) := by
  have hform := ((isKSelfAdjoint_iff_isSelfAdjoint_comp hK D).mp hD).isFormalAdjoint x y
  have hKadj : ContinuousLinearMap.adjoint K = K :=
    (ContinuousLinearMap.star_eq_adjoint K).symm.trans hK.2
  rw [kreinInner_def, kreinInner_def, ← hKadj, ContinuousLinearMap.adjoint_inner_right, hKadj]
  exact hform

/-- For `K = 1`, `K`-self-adjointness coincides with Hilbert-self-adjointness. -/
theorem isKSelfAdjoint_one_iff (D : H →ₗ.[ℂ] H) :
    IsKSelfAdjoint (1 : H →L[ℂ] H) isFundamentalTwist_one D ↔ IsSelfAdjoint D := by
  rw [isKSelfAdjoint_iff_isSelfAdjoint_comp, compLeftCLM_one]

/-- A bounded operator `D₀` on `⊤` is `K`-self-adjoint iff `twistAdjoint K D₀ = D₀`. -/
theorem isKSelfAdjoint_toPMap_top_iff {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (D₀ : H →L[ℂ] H) :
    IsKSelfAdjoint K hK ((D₀ : H →ₗ[ℂ] H).toPMap ⊤) ↔ twistAdjoint K D₀ = D₀ := by
  rw [isKSelfAdjoint_iff_isSelfAdjoint_comp]
  have hcomp : compLeftCLM K ((D₀ : H →ₗ[ℂ] H).toPMap ⊤) =
      ((K * D₀ : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤ := by ext x y hxy <;> rfl
  rw [hcomp]
  constructor
  · intro hSA
    have hKDa : ContinuousLinearMap.adjoint (K * D₀) = K * D₀ := by
      have h1 := LinearPMap.isSelfAdjoint_def.mp hSA
      rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _
        (by rw [Submodule.top_coe]; exact dense_univ)] at h1
      ext x; exact LinearPMap.congr_fun h1 Submodule.mem_top Submodule.mem_top
    have hstar : star (K * D₀) = K * D₀ := by rw [ContinuousLinearMap.star_eq_adjoint, hKDa]
    rw [star_mul, hK.2.star_eq] at hstar
    have h1 := congrArg (fun T : H →L[ℂ] H ↦ K * T) hstar
    rw [hK.twistAdjoint_eq, mul_assoc, h1, ← mul_assoc, hK.mul_self, one_mul]
  · intro htw
    refine LinearPMap.isSelfAdjoint_toPMap_top ?_
    rw [IsSelfAdjoint, star_mul, hK.2.star_eq]
    have h1 := congrArg (fun T : H →L[ℂ] H ↦ K * T) htw
    rw [hK.twistAdjoint_eq] at h1
    simpa only [← mul_assoc, hK.mul_self, one_mul] using h1

end KreinPMap

section EuclideanMatrixKrein

/-- Matrix characterization of `IsFundamentalTwist (Matrix.toEuclideanCLM K₀)`. -/
theorem isFundamentalTwist_toEuclideanCLM_iff {n : Type*} [Fintype n] [DecidableEq n]
    (K₀ : Matrix n n ℂ) :
    IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) K₀) ↔
      K₀ ∈ Matrix.unitaryGroup n ℂ ∧ K₀.IsHermitian := by
  rw [isFundamentalTwist_iff]
  let φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)
  have hinj : Function.Injective φ := φ.injective
  have h1 : φ K₀ ∈ unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ↔
      K₀ ∈ Matrix.unitaryGroup n ℂ := by
    change φ K₀ ∈ unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ↔
      K₀ ∈ unitary (Matrix n n ℂ)
    rw [Unitary.mem_iff, Unitary.mem_iff, ← map_star φ, ← map_mul, ← map_mul, ← map_one φ,
      hinj.eq_iff, hinj.eq_iff]
  have h2 : IsSelfAdjoint (φ K₀) ↔ K₀.IsHermitian := by
    rw [IsSelfAdjoint, ← map_star φ, hinj.eq_iff, Matrix.star_eq_conjTranspose]; rfl
  exact and_congr h1 h2

/-- Finite-dimensional matrix bridge: `D₀` on `EuclideanSpace ℂ n` is `K₀`-self-adjoint iff `D₀`
is pseudo-Hermitian with respect to `K₀` (`Matrix.IsPseudoHermitianWith`). -/
theorem isKSelfAdjoint_toEuclideanCLM_iff_isPseudoHermitianWith {n : Type*} [Fintype n]
    [DecidableEq n] {K₀ : Matrix n n ℂ}
    (hK : IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) K₀)) (D₀ : Matrix n n ℂ) :
    IsKSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) K₀) hK
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) D₀ :
          EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).toPMap ⊤) ↔
      PaperLib.Matrix.IsPseudoHermitianWith D₀ K₀ := by
  have hK₀ := (isFundamentalTwist_toEuclideanCLM_iff K₀).mp hK
  have hunit : IsUnit K₀ :=
    ⟨⟨K₀, Matrix.conjTranspose K₀, Matrix.mem_unitaryGroup_iff.mp hK₀.1,
      Matrix.mem_unitaryGroup_iff'.mp hK₀.1⟩, rfl⟩
  let φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)
  have hinj : Function.Injective φ := φ.injective
  rw [isKSelfAdjoint_toPMap_top_iff,
    PaperLib.Matrix.isPseudoHermitianWith_iff_conjTranspose_mul_eq, hK.twistAdjoint_eq]
  change φ K₀ * star (φ D₀) * φ K₀ = φ D₀ ↔ _
  rw [← map_star φ, ← map_mul, ← map_mul, hinj.eq_iff, Matrix.star_eq_conjTranspose]
  have hKsq : K₀ * K₀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hK₀.1
    rwa [Matrix.star_eq_conjTranspose, hK₀.2.eq] at h
  refine ⟨fun heq ↦ ⟨hK₀.2, hunit, ?_⟩, fun ⟨_, _, heq⟩ ↦ ?_⟩
  · calc Matrix.conjTranspose D₀ * K₀
        = 1 * (Matrix.conjTranspose D₀ * K₀) := (Matrix.one_mul _).symm
      _ = (K₀ * K₀) * (Matrix.conjTranspose D₀ * K₀) := by rw [hKsq]
      _ = K₀ * (K₀ * Matrix.conjTranspose D₀ * K₀) := by simp only [Matrix.mul_assoc]
      _ = K₀ * D₀ := by rw [heq]
  · rw [Matrix.mul_assoc, heq, ← Matrix.mul_assoc, hKsq, Matrix.one_mul]

/-- The Hilbert-space `kreinInner` for `Matrix.toEuclideanCLM K₀` agrees with
`Matrix.kreinSesqForm K₀`. -/
theorem kreinInner_toEuclideanCLM_eq_kreinSesqForm {n : Type*} [Fintype n] [DecidableEq n]
    (K₀ : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    kreinInner (Matrix.toEuclideanCLM (𝕜 := ℂ) K₀) x y =
      PaperLib.Matrix.kreinSesqForm K₀ x.ofLp y.ofLp := by
  rw [kreinInner_def, PaperLib.Matrix.kreinSesqForm_apply, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply, mul_comm, RCLike.inner_apply]; rfl

end EuclideanMatrixKrein

/-! ### 2. Pseudo-Riemannian Spectral Triples and KO-Dimensions (§3.1) -/

section PseudoRiemannianSpectralTriples

variable (A H : Type*) [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A **pseudo-Riemannian spectral triple** `(A, H, K, D^K)` consists of a bounded
`⋆`-representation of `A` on a Hilbert space `H` equipped with a fundamental symmetry `K` and an
unbounded `K`-self-adjoint Dirac operator `D^K` whose commutators with `A` are bounded. -/
@[ext] structure PseudoRiemannianSpectralTriple where
  /-- Bounded `⋆`-representation of the algebra `A` on `H`. -/
  rep : A →⋆ₙₐ[ℂ] H →L[ℂ] H
  /-- Fundamental symmetry `K : H →L[ℂ] H` defining the Krein inner product. -/
  fundamentalSymm : H →L[ℂ] H
  /-- Proof that `fundamentalSymm` is a self-adjoint unitary operator. -/
  isFundamentalTwist_symm : IsFundamentalTwist fundamentalSymm
  /-- Unbounded pseudo-Riemannian Dirac operator `D^K` on `H`. -/
  dirac : H →ₗ.[ℂ] H
  /-- `K`-self-adjointness of `dirac` with respect to `fundamentalSymm`. -/
  isKSelfAdjoint_dirac : IsKSelfAdjoint fundamentalSymm isFundamentalTwist_symm dirac
  /-- Operator-Lipschitz boundedness of `[D^K, π(a)]` for every `a : A`. -/
  isOperatorLipschitz_rep (a : A) : dirac.IsOperatorLipschitz (rep a)

variable {A H}

namespace PseudoRiemannianSpectralTriple

variable (P : PseudoRiemannianSpectralTriple A H)

/-- Faithfulness of the representation `P.rep`. -/
@[expose] def IsFaithful : Prop := Function.Injective P.rep

/-- Definitional characterization of `IsFaithful`. -/
theorem isFaithful_def : P.IsFaithful ↔ Function.Injective P.rep := Iff.rfl

/-- Density of `P.dirac.domain` in `H`. -/
theorem dense_domain : Dense (P.dirac.domain : Set H) := P.isKSelfAdjoint_dirac.dense_domain

/-- Domain invariance of `P.dirac` under `P.rep a`. -/
theorem rep_mem_domain (a : A) (x : P.dirac.domain) : P.rep a x ∈ P.dirac.domain :=
  (P.isOperatorLipschitz_rep a).map_mem_domain x

/-- The associated Hilbert-self-adjoint operator `K ∘ D^K` on `P.dirac.domain`. -/
@[expose] def fundamentalDirac : H →ₗ.[ℂ] H := compLeftCLM P.fundamentalSymm P.dirac

/-- Definitional unfolding of `fundamentalDirac`. -/
theorem fundamentalDirac_def : P.fundamentalDirac = compLeftCLM P.fundamentalSymm P.dirac := rfl

@[simp] theorem fundamentalDirac_domain : P.fundamentalDirac.domain = P.dirac.domain := rfl

@[simp] theorem fundamentalDirac_apply (x : P.dirac.domain) :
    P.fundamentalDirac x = P.fundamentalSymm (P.dirac x) := rfl

/-- Hilbert self-adjointness of `P.fundamentalDirac`. -/
theorem isSelfAdjoint_fundamentalDirac : IsSelfAdjoint P.fundamentalDirac :=
  (isKSelfAdjoint_iff_isSelfAdjoint_comp P.isFundamentalTwist_symm P.dirac).mp
    P.isKSelfAdjoint_dirac

/-- Compactness of a pseudo-Riemannian spectral triple: compact resolvent of `K ∘ D^K`. -/
@[expose] def IsCompact : Prop := P.fundamentalDirac.HasCompactResolvent

/-- Definitional characterization of `IsCompact`. -/
theorem isCompact_iff : P.IsCompact ↔ P.fundamentalDirac.HasCompactResolvent := Iff.rfl

/-- The bounded extended commutator `[D^K, π(a)]_ext : H →L[ℂ] H`. -/
@[expose] def commutator (a : A) : H →L[ℂ] H :=
  P.dirac.commutatorCLM P.dense_domain (P.isOperatorLipschitz_rep a)

/-- Definitional unfolding of `commutator`. -/
theorem commutator_def (a : A) :
    P.commutator a = P.dirac.commutatorCLM P.dense_domain (P.isOperatorLipschitz_rep a) := rfl

@[simp] theorem apply_commutator_domain (a : A) (x : P.dirac.domain) :
    P.commutator a (x : H) = P.dirac ⟨P.rep a x, P.rep_mem_domain a x⟩ - P.rep a (P.dirac x) :=
  P.dirac.commutatorCLM_apply_coe P.dense_domain (P.isOperatorLipschitz_rep a) x

@[simp] theorem commutator_zero : P.commutator 0 = 0 := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr P.dense_domain _
    (LinearPMap.IsOperatorLipschitz.zero P.dirac) (map_zero P.rep), P.dirac.commutatorCLM_zero]

@[simp] theorem commutator_add (a b : A) :
    P.commutator (a + b) = P.commutator a + P.commutator b := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr P.dense_domain _
    ((P.isOperatorLipschitz_rep a).add (P.isOperatorLipschitz_rep b)) (map_add P.rep a b),
    P.dirac.commutatorCLM_add]; rfl

@[simp] theorem commutator_smul {A' : Type*} [NonUnitalNonAssocRing A'] [Module ℂ A'] [Star A']
    (P' : PseudoRiemannianSpectralTriple A' H) (c : ℂ) (a : A') :
    P'.commutator (c • a) = c • P'.commutator a := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr P'.dense_domain _
    ((P'.isOperatorLipschitz_rep a).smul c) (map_smul P'.rep c a),
    P'.dirac.commutatorCLM_smul]; rfl

@[simp] theorem commutator_mul (a b : A) :
    P.commutator (a * b) = P.commutator a * P.rep b + P.rep a * P.commutator b := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr P.dense_domain _
    ((P.isOperatorLipschitz_rep a).mul (P.isOperatorLipschitz_rep b)) (map_mul P.rep a b),
    P.dirac.commutatorCLM_mul]; rfl

/-- Differential one-forms `Ω¹_{D^K}(A) = span_ℂ {π(a) [D^K, π(b)]_ext}`. -/
@[expose] def oneForms {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    (P' : PseudoRiemannianSpectralTriple A' H) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ {ω : H →L[ℂ] H | ∃ a b : A', ω = P'.rep a * P'.commutator b}

/-- Definitional unfolding of `oneForms`. -/
theorem oneForms_def {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    (P' : PseudoRiemannianSpectralTriple A' H) :
    P'.oneForms = Submodule.span ℂ {ω : H →L[ℂ] H | ∃ a b : A', ω = P'.rep a * P'.commutator b} :=
  rfl

theorem rep_mul_commutator_mem_oneForms {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A']
    [Star A'] (P' : PseudoRiemannianSpectralTriple A' H) (a b : A') :
    P'.rep a * P'.commutator b ∈ P'.oneForms :=
  Submodule.subset_span ⟨a, b, rfl⟩

theorem mul_mem_oneForms_left {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    (P' : PseudoRiemannianSpectralTriple A' H) (x : A') {ω : H →L[ℂ] H}
    (hω : ω ∈ P'.oneForms) : P'.rep x * ω ∈ P'.oneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [mul_add]; exact P'.oneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [mul_smul_comm]; exact P'.oneForms.smul_mem c hu) hω
  rintro _ ⟨a, b, rfl⟩; rw [← mul_assoc, ← map_mul]; exact P'.rep_mul_commutator_mem_oneForms _ b

theorem mul_mem_oneForms_right {A' : Type*} [NonUnitalRing A'] [Module ℂ A'] [Star A']
    (P' : PseudoRiemannianSpectralTriple A' H) (x : A') {ω : H →L[ℂ] H}
    (hω : ω ∈ P'.oneForms) : ω * P'.rep x ∈ P'.oneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [add_mul]; exact P'.oneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact P'.oneForms.smul_mem c hu) hω
  rintro _ ⟨a, b, rfl⟩
  rw [show P'.rep a * P'.commutator b * P'.rep x =
      P'.rep a * P'.commutator (b * x) - P'.rep (a * b) * P'.commutator x by
    rw [P'.commutator_mul b x, map_mul, mul_add]; simp only [mul_assoc]; abel]
  exact P'.oneForms.sub_mem (P'.rep_mul_commutator_mem_oneForms _ _)
    (P'.rep_mul_commutator_mem_oneForms _ _)

/-- Bounded-operator constructor for a pseudo-Riemannian spectral triple on domain `⊤` (compact
when `H` is finite-dimensional, see `isCompact_ofFiniteDimensional`). -/
@[expose] def ofFiniteDimensional (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D₀ : H →L[ℂ] H)
    (hD₀ : twistAdjoint K D₀ = D₀) : PseudoRiemannianSpectralTriple A H where
  rep := π
  fundamentalSymm := K
  isFundamentalTwist_symm := hK
  dirac := (D₀ : H →ₗ[ℂ] H).toPMap ⊤
  isKSelfAdjoint_dirac := (isKSelfAdjoint_toPMap_top_iff hK D₀).mpr hD₀
  isOperatorLipschitz_rep a := LinearPMap.IsOperatorLipschitz.toPMap_top D₀ (π a)

@[simp] theorem ofFiniteDimensional_rep (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D₀ : H →L[ℂ] H) (hD₀ : twistAdjoint K D₀ = D₀) :
    (ofFiniteDimensional π K hK D₀ hD₀).rep = π := rfl

@[simp] theorem ofFiniteDimensional_fundamentalSymm
    (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D₀ : H →L[ℂ] H)
    (hD₀ : twistAdjoint K D₀ = D₀) :
    (ofFiniteDimensional π K hK D₀ hD₀).fundamentalSymm = K := rfl

@[simp] theorem ofFiniteDimensional_dirac (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D₀ : H →L[ℂ] H) (hD₀ : twistAdjoint K D₀ = D₀) :
    (ofFiniteDimensional π K hK D₀ hD₀).dirac = (D₀ : H →ₗ[ℂ] H).toPMap ⊤ := rfl

theorem isCompact_ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (K : H →L[ℂ] H) (hK : IsFundamentalTwist K) (D₀ : H →L[ℂ] H)
    (hD₀ : twistAdjoint K D₀ = D₀) :
    (ofFiniteDimensional π K hK D₀ hD₀).IsCompact :=
  .of_isCompactOperator_resolvent
    (ofFiniteDimensional π K hK D₀ hD₀).isSelfAdjoint_fundamentalDirac.I_mem_resolventSet
    (isCompactOperator_of_locallyCompactSpace_dom _)

/-- Standard spectral triples are pseudo-Riemannian spectral triples with `K = 1`. -/
@[expose] def ofTauCetiSpectralTriple (S : TauCeti.SpectralTriple A H) :
    PseudoRiemannianSpectralTriple A H where
  rep := S.rep
  fundamentalSymm := 1
  isFundamentalTwist_symm := isFundamentalTwist_one
  dirac := S.dirac
  isKSelfAdjoint_dirac := (isKSelfAdjoint_one_iff S.dirac).mpr S.isSelfAdjoint_dirac
  isOperatorLipschitz_rep := S.isOperatorLipschitz_rep

@[simp] theorem ofTauCetiSpectralTriple_rep (S : TauCeti.SpectralTriple A H) :
    (ofTauCetiSpectralTriple S).rep = S.rep := rfl

@[simp] theorem ofTauCetiSpectralTriple_fundamentalSymm (S : TauCeti.SpectralTriple A H) :
    (ofTauCetiSpectralTriple S).fundamentalSymm = 1 := rfl

@[simp] theorem ofTauCetiSpectralTriple_dirac (S : TauCeti.SpectralTriple A H) :
    (ofTauCetiSpectralTriple S).dirac = S.dirac := rfl

@[simp] theorem isCompact_ofTauCetiSpectralTriple_iff (S : TauCeti.SpectralTriple A H) :
    (ofTauCetiSpectralTriple S).IsCompact ↔ S.IsCompact := by
  rw [isCompact_iff, TauCeti.SpectralTriple.isCompact_iff, fundamentalDirac_def]
  simp [ofTauCetiSpectralTriple]

/-- Conversely, a compact pseudo-Riemannian spectral triple with `K = 1` yields a
`TauCeti.SpectralTriple`. -/
@[expose] def toTauCetiSpectralTriple (hK1 : P.fundamentalSymm = 1) (hc : P.IsCompact) :
    TauCeti.SpectralTriple A H :=
  have hSA : IsSelfAdjoint P.dirac := by
    have h1 := P.isSelfAdjoint_fundamentalDirac
    rwa [fundamentalDirac_def, hK1, compLeftCLM_one] at h1
  have hCR : P.dirac.HasCompactResolvent := by
    have h1 := hc; rwa [isCompact_iff, fundamentalDirac_def, hK1, compLeftCLM_one] at h1
  TauCeti.SpectralTriple.ofHasCompactResolvent P.rep P.dirac hSA P.isOperatorLipschitz_rep hCR

@[simp] theorem toTauCetiSpectralTriple_rep (hK1 : P.fundamentalSymm = 1) (hc : P.IsCompact) :
    (P.toTauCetiSpectralTriple hK1 hc).rep = P.rep := rfl

@[simp] theorem toTauCetiSpectralTriple_dirac (hK1 : P.fundamentalSymm = 1) (hc : P.IsCompact) :
    (P.toTauCetiSpectralTriple hK1 hc).dirac = P.dirac := rfl

/-- **Even grading structure** (`Γ`) on a pseudo-Riemannian spectral triple. -/
@[ext] structure EvenStructure (P : PseudoRiemannianSpectralTriple A H) where
  /-- Self-adjoint involutive `ℤ/2`-grading operator `Γ : H →L[ℂ] H`. -/
  grading : H →L[ℂ] H
  /-- Self-adjointness of `grading`. -/
  isSelfAdjoint_grading : IsSelfAdjoint grading
  /-- Involution law `Γ² = 1`. -/
  grading_mul_grading : grading * grading = 1
  /-- Evenness of the algebra representation: `Γ` commutes with `π(a)`. -/
  commute_grading_rep (a : A) : Commute grading (P.rep a)
  /-- Domain invariance `Γ(dom D^K) ⊆ dom D^K`. -/
  grading_mem_domain (x : P.dirac.domain) : grading x ∈ P.dirac.domain
  /-- Sign `ε₃^K = ±1` governing `D^K Γ = ε₃^K Γ D^K`. -/
  eps₃ : ℤ
  /-- Sign normalization `(ε₃^K)² = 1`. -/
  eps₃_sq : eps₃ ^ 2 = 1
  /-- Graded commutation `D^K (Γ x) = ε₃^K • Γ (D^K x)` on `dom D^K`. -/
  dirac_grading (x : P.dirac.domain) :
    P.dirac ⟨grading x, grading_mem_domain x⟩ = eps₃ • grading (P.dirac x)

/-- **Real structure** on a pseudo-Riemannian spectral triple with signs `ε₀^K, ε₁^K ∈ {±1}` and
the untwisted zeroth- and first-order conditions. -/
structure RealStructure (P : PseudoRiemannianSpectralTriple A H) (ε₀ ε₁ : ℤ) where
  /-- Antiunitary real-structure operator `J : H ≃ₗᵢ⋆[ℂ] H`. -/
  conj : H ≃ₗᵢ⋆[ℂ] H
  /-- Sign normalization `(ε₀^K)² = 1`. -/
  eps₀_sq : ε₀ ^ 2 = 1
  /-- Sign normalization `(ε₁^K)² = 1`. -/
  eps₁_sq : ε₁ ^ 2 = 1
  /-- Involution/anti-involution law `J² = ε₀^K I`. -/
  conj_conj (x : H) : conj (conj x) = ε₀ • x
  /-- Domain invariance `J(dom D^K) ⊆ dom D^K`. -/
  conj_mem_domain (x : P.dirac.domain) : conj x ∈ P.dirac.domain
  /-- Commutation law `D^K J = ε₁^K J D^K` on `dom D^K`. -/
  dirac_conj (x : P.dirac.domain) :
    P.dirac ⟨conj x, conj_mem_domain x⟩ = ε₁ • conj (P.dirac x)
  /-- Zeroth-order condition: `π(a)` commutes with `b° = J π(b*) J⁻¹`. -/
  commute_rep_oppRep (a b : A) :
    Commute (P.rep a) (TauCeti.SpectralTriple.antiunitaryConjCLM conj (P.rep (star b)))
  /-- First-order condition: `[D^K, π(a)]` commutes with `b° = J π(b*) J⁻¹`. -/
  commute_commutator_oppRep (a b : A) :
    Commute (P.commutator a) (TauCeti.SpectralTriple.antiunitaryConjCLM conj (P.rep (star b)))

namespace RealStructure

variable {P : PseudoRiemannianSpectralTriple A H} {ε₀ ε₁ : ℤ} (R : P.RealStructure ε₀ ε₁)

/-- Opposite representation `π°(b) := J π(b*) J⁻¹`. -/
@[expose] def oppRep (b : A) : H →L[ℂ] H :=
  TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (P.rep (star b))

/-- Definitional unfolding of `oppRep`. -/
theorem oppRep_def (b : A) :
    R.oppRep b = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (P.rep (star b)) := rfl

@[simp] theorem oppRep_apply (b : A) (x : H) :
    R.oppRep b x = R.conj (P.rep (star b) (R.conj.symm x)) := rfl

theorem conj_symm_apply (x : H) : R.conj.symm x = ε₀ • R.conj x :=
  R.conj.symm_apply_eq.mpr <| by
    rw [map_zsmul, R.conj_conj, smul_smul, ← sq, R.eps₀_sq, one_smul]

theorem conj_symm_mem_domain (x : P.dirac.domain) : R.conj.symm x ∈ P.dirac.domain := by
  rw [R.conj_symm_apply, ← Int.cast_smul_eq_zsmul ℂ]
  exact P.dirac.domain.smul_mem (ε₀ : ℂ) (R.conj_mem_domain x)

theorem dirac_conj_symm (x : P.dirac.domain) :
    P.dirac ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ = ε₁ • R.conj.symm (P.dirac x) := by
  rw [show (⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ : P.dirac.domain) =
      (ε₀ : ℂ) • ⟨R.conj x, R.conj_mem_domain x⟩ from
      Subtype.ext (by simp [R.conj_symm_apply, Int.cast_smul_eq_zsmul ℂ]),
    P.dirac.map_smul, R.dirac_conj x, R.conj_symm_apply, Int.cast_smul_eq_zsmul ℂ ε₀, smul_comm]

theorem commute_oneForms_oppRep {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    {P' : PseudoRiemannianSpectralTriple A' H} (R' : P'.RealStructure ε₀ ε₁)
    {ω : H →L[ℂ] H} (hω : ω ∈ P'.oneForms) (c : A') : Commute ω (R'.oppRep c) := by
  refine Submodule.span_induction ?_ (Commute.zero_left _)
    (fun u v _ _ hu hv ↦ hu.add_left hv) (fun z u _ hu ↦ hu.smul_left z) hω
  rintro _ ⟨a, b, rfl⟩
  exact (R'.commute_rep_oppRep a c).mul_left (R'.commute_commutator_oppRep b c)

end RealStructure

/-- Compatibility `J Γ = ε₂^K Γ J` between an even grading `E` and a real structure `R`. -/
@[expose] def IsGradingRealCompatible {P : PseudoRiemannianSpectralTriple A H}
    (E : P.EvenStructure) {ε₀ ε₁ : ℤ} (R : P.RealStructure ε₀ ε₁) (ε₂ : ℤ) : Prop :=
  ε₂ ^ 2 = 1 ∧ ∀ x : H, R.conj (E.grading x) = ε₂ • E.grading (R.conj x)

/-- Definitional characterization of `IsGradingRealCompatible`. -/
theorem isGradingRealCompatible_iff {P : PseudoRiemannianSpectralTriple A H}
    (E : P.EvenStructure) {ε₀ ε₁ : ℤ} (R : P.RealStructure ε₀ ε₁) (ε₂ : ℤ) :
    IsGradingRealCompatible E R ε₂ ↔
      ε₂ ^ 2 = 1 ∧ ∀ x : H, R.conj (E.grading x) = ε₂ • E.grading (R.conj x) := Iff.rfl

/-- Lift a `TauCeti.SpectralTriple.RealStructure` to `ofTauCetiSpectralTriple S`. -/
@[expose] def RealStructure.ofTauCetiRealStructure {S : TauCeti.SpectralTriple A H}
    {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁) :
    (ofTauCetiSpectralTriple S).RealStructure ε₀ ε₁ where
  conj := R.conj
  eps₀_sq := R.eps_sq
  eps₁_sq := R.epsPrime_sq
  conj_conj := R.conj_conj
  conj_mem_domain := R.conj_mem_domain
  dirac_conj := R.dirac_conj
  commute_rep_oppRep := R.commute_rep_oppRep
  commute_commutator_oppRep := R.commute_commutator_oppRep

/-- KO-dimension sign triple `(ε₀^K, ε₁^K, ε₂^K)` for an even-dimensional pseudo-Riemannian
spectral triple of signature `(n, 2m - n)` indexed by `2 * (n - m) mod 8`. -/
@[expose] def koDimSignParams (m n : ℕ) : ℤ × ℤ × ℤ :=
  match (2 * ((n : ℤ) - (m : ℤ))) % 8 with
  | 0 => (1, 1, 1)
  | 2 => (-1, 1, -1)
  | 4 => (-1, 1, 1)
  | 6 => (1, 1, -1)
  | _ => (1, 1, 1)

theorem koDimSignParams_mod_zero {m n : ℕ} (h : (2 * ((n : ℤ) - (m : ℤ))) % 8 = 0) :
    koDimSignParams m n = (1, 1, 1) := by simp [koDimSignParams, h]

theorem koDimSignParams_mod_two {m n : ℕ} (h : (2 * ((n : ℤ) - (m : ℤ))) % 8 = 2) :
    koDimSignParams m n = (-1, 1, -1) := by simp [koDimSignParams, h]

theorem koDimSignParams_mod_four {m n : ℕ} (h : (2 * ((n : ℤ) - (m : ℤ))) % 8 = 4) :
    koDimSignParams m n = (-1, 1, 1) := by simp [koDimSignParams, h]

theorem koDimSignParams_mod_six {m n : ℕ} (h : (2 * ((n : ℤ) - (m : ℤ))) % 8 = 6) :
    koDimSignParams m n = (1, 1, -1) := by simp [koDimSignParams, h]

theorem koDimSignParams_sq (m n : ℕ) :
    (koDimSignParams m n).1 ^ 2 = 1 ∧ (koDimSignParams m n).2.1 ^ 2 = 1 ∧
      (koDimSignParams m n).2.2 ^ 2 = 1 := by
  dsimp only [koDimSignParams]
  rcases (by omega :
      (2 * ((n : ℤ) - (m : ℤ))) % 8 = 0 ∨ (2 * ((n : ℤ) - (m : ℤ))) % 8 = 2 ∨
      (2 * ((n : ℤ) - (m : ℤ))) % 8 = 4 ∨ (2 * ((n : ℤ) - (m : ℤ))) % 8 = 6) with
    h | h | h | h <;> simp [h]

@[simp] theorem koDimSignParams_snd_eq_one (m n : ℕ) : (koDimSignParams m n).2.1 = 1 := by
  dsimp only [koDimSignParams]
  rcases (by omega :
      (2 * ((n : ℤ) - (m : ℤ))) % 8 = 0 ∨ (2 * ((n : ℤ) - (m : ℤ))) % 8 = 2 ∨
      (2 * ((n : ℤ) - (m : ℤ))) % 8 = 4 ∨ (2 * ((n : ℤ) - (m : ℤ))) % 8 = 6) with
    h | h | h | h <;> simp [h]

@[simp] theorem koDimSignParams_lorentzian_four : koDimSignParams 2 1 = (1, 1, -1) := by decide

end PseudoRiemannianSpectralTriple

end PseudoRiemannianSpectralTriples

end Papers.arxiv_2502_18105
