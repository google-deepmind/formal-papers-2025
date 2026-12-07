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
public import Mathlib.LinearAlgebra.Matrix.Trace

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The `K`-Morphism Between Twisted and Pseudo-Riemannian Spectral Triples

Formalization of §4.1 (`K`-morphism `Φ^K`) and §4.2 (algebraic and trace metric signature change)
of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative twisted spectral
triple* (`arXiv:2502.18105v3`), under standard Lean axioms:
1. Operator and spectral-triple `K`-morphism `Φ^K` (`D ↦ D^K := K ∘ D`), self-adjointness and
   Lipschitz equivalences, `[D, a]_ρ = K [D^K, a]`, and the bijection `kreinMorphismEquiv`.
2. Transport of `J` and `Γ` (`ε₀^K = ε₀`, `ε₁^K = ε * ε₁`, `ε₂^K = ε₂`, `ε₃ = ε' * ε₃^K`,
   `{D, Γ}_ρ = 0`), first-order identity, fluctuations `D_{A_ρ} = K ∘ D^K_{K A_ρ}`, and
   `K`-unitary inner fluctuations `U_K D^K U_K^{†_K} = K (V_K D V_K†)`.
3. Reflected bilinear metric `reflectedBilinForm`, `tildeCliffordMap`, twisted Clifford and
   normalized trace formulas (`\label{EqmetDef}`–`\label{EqRepTw2}`),
   corresponding to lines 1692–1887 and 1971–1992 (`\label{EqFluctKDir}`–`\label{Eqfluct}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2502_18105

open Complex Filter
open scoped InnerProductSpace ComplexStarModule

/-! ### 1. Operator-Level `K`-Morphism, Evaluations, and Derivations (§4.1) -/

section OperatorKreinMorphism
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem apply_apply_of_isFundamentalTwist {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (x : H) : K (K x) = x := by
  simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x) hK.mul_self
/-- Left composition with a fundamental twist `K` is involutive on unbounded operators. -/
theorem compLeftCLM_involutive {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (D : H →ₗ.[ℂ] H) : compLeftCLM K (compLeftCLM K D) = D := by
  rw [compLeftCLM_compLeftCLM, hK.mul_self, compLeftCLM_one]
/-- Left composition `compLeftCLM K` is a bijection on `H →ₗ.[ℂ] H` for a fundamental twist `K`. -/
theorem compLeftCLM_bijective {K : H →L[ℂ] H} (hK : IsFundamentalTwist K) :
    Function.Bijective (compLeftCLM K : (H →ₗ.[ℂ] H) → (H →ₗ.[ℂ] H)) :=
  Function.Involutive.bijective (compLeftCLM_involutive hK)
/-- Hilbert self-adjointness of `D` is equivalent to `K`-self-adjointness of `D^K := K ∘ D`. -/
theorem isSelfAdjoint_iff_isKSelfAdjoint_compLeftCLM {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (D : H →ₗ.[ℂ] H) : IsSelfAdjoint D ↔ IsKSelfAdjoint K hK (compLeftCLM K D) := by
  rw [isKSelfAdjoint_iff_isSelfAdjoint_comp hK (compLeftCLM K D), compLeftCLM_involutive hK]
/-- Preservation of the quadratic Dirac evaluation: `⟪ψ, D ψ⟫_ℂ = kreinInner K ψ ((K ∘ D) ψ)`. -/
theorem inner_dirac_eq_kreinInner_compLeftCLM {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (D : H →ₗ.[ℂ] H) (ψ : D.domain) :
    ⟪(ψ : H), D ψ⟫_ℂ = kreinInner K (ψ : H) (compLeftCLM K D ψ) := by
  rw [kreinInner_def, compLeftCLM_apply, apply_apply_of_isFundamentalTwist hK]

/-- A pair `(T, K * T * K)` is twisted `D`-Lipschitz iff `T` is untwisted `(K ∘ D)`-Lipschitz. -/
theorem isTwistedOperatorLipschitz_iff_isOperatorLipschitz_compLeftCLM {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) (T : H →L[ℂ] H) :
    IsTwistedOperatorLipschitz D T (K * T * K) ↔ (compLeftCLM K D).IsOperatorLipschitz T := by
  rw [isTwistedOperatorLipschitz_iff, LinearPMap.isOperatorLipschitz_iff]
  have hnorm : ∀ (hdom : ∀ x : D.domain, T x ∈ D.domain) (x : D.domain),
      ‖D ⟨T x, hdom x⟩ - (K * T * K) (D x)‖ = ‖K (D ⟨T x, hdom x⟩) - T (K (D x))‖ := fun hdom x ↦ by
    have hvec : D ⟨T x, hdom x⟩ - (K * T * K) (D x) = K (K (D ⟨T x, hdom x⟩) - T (K (D x))) := by
      rw [map_sub, apply_apply_of_isFundamentalTwist hK]; rfl
    rw [hvec]; exact Unitary.norm_map ⟨K, hK.1⟩ _
  exact exists_congr fun hdom ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ by
      change ‖D ⟨T x, hdom x⟩ - (K * T * K) (D x)‖ ≤ _ ↔ ‖K (D ⟨T x, hdom x⟩) - T (K (D x))‖ ≤ _
      rw [hnorm hdom x]

/-- Extended derivation relation `[D, T]_{K T K} = K * [K ∘ D, T]`. -/
theorem twistedCommutatorCLM_eq_mul_commutatorCLM_compLeftCLM {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) {T : H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hTS : IsTwistedOperatorLipschitz D T (K * T * K))
    (hT : (compLeftCLM K D).IsOperatorLipschitz T) :
    twistedCommutatorCLM D hd hTS = K * (compLeftCLM K D).commutatorCLM hd hT := by
  refine twistedCommutatorCLM_unique D hd hTS fun x ↦ ?_
  change K ((compLeftCLM K D).commutatorCLM hd hT (x : H)) = _
  rw [(compLeftCLM K D).commutatorCLM_apply_coe hd hT x]
  change K (K (D ⟨T x, hTS.map_mem_domain x⟩) - T (K (D x))) = _
  rw [map_sub, apply_apply_of_isFundamentalTwist hK]; rfl
theorem commutatorCLM_compLeftCLM_eq_mul_twistedCommutatorCLM {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) {T : H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hTS : IsTwistedOperatorLipschitz D T (K * T * K))
    (hT : (compLeftCLM K D).IsOperatorLipschitz T) :
    (compLeftCLM K D).commutatorCLM hd hT = K * twistedCommutatorCLM D hd hTS := by
  rw [twistedCommutatorCLM_eq_mul_commutatorCLM_compLeftCLM hK D hd hTS hT,
    ← mul_assoc, hK.mul_self, one_mul]
end OperatorKreinMorphism

theorem PseudoRiemannianSpectralTriple.inner_fundamentalDirac_eq_kreinInner
    {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : PseudoRiemannianSpectralTriple A H) (ψ : P.dirac.domain) :
    ⟪(ψ : H), P.fundamentalDirac ψ⟫_ℂ = kreinInner P.fundamentalSymm (ψ : H) (P.dirac ψ) := by
  rw [kreinInner_def, P.fundamentalDirac_apply]

/-! ### 2. `K`-Morphism `Φ^K` Between Twisted and Pseudo-Riemannian Triples (§4.1) -/

section SpectralTripleKreinMorphism
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TwistedSpectralTriple
variable (S : TwistedSpectralTriple A H) (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
  (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)

/-- Forward `K`-morphism `Φ^K` mapping `S` to a pseudo-Riemannian spectral triple (`D^K := K D`). -/
@[expose] def toPseudoRiemannian : PseudoRiemannianSpectralTriple A H where
  rep := S.rep; fundamentalSymm := K; isFundamentalTwist_symm := hK; dirac := compLeftCLM K S.dirac
  isKSelfAdjoint_dirac :=
    (isSelfAdjoint_iff_isKSelfAdjoint_compLeftCLM hK S.dirac).mp S.isSelfAdjoint_dirac
  isOperatorLipschitz_rep a :=
    (isTwistedOperatorLipschitz_iff_isOperatorLipschitz_compLeftCLM hK S.dirac (S.rep a)).mp
      (htw a ▸ S.isTwistedOperatorLipschitz_rep a)
@[simp] theorem toPseudoRiemannian_rep : (S.toPseudoRiemannian K hK htw).rep = S.rep := rfl
@[simp] theorem toPseudoRiemannian_fundamentalSymm :
    (S.toPseudoRiemannian K hK htw).fundamentalSymm = K := rfl
@[simp] theorem toPseudoRiemannian_dirac :
    (S.toPseudoRiemannian K hK htw).dirac = compLeftCLM K S.dirac := rfl
@[simp] theorem toPseudoRiemannian_fundamentalDirac :
    (S.toPseudoRiemannian K hK htw).fundamentalDirac = S.dirac := by
  rw [PseudoRiemannianSpectralTriple.fundamentalDirac_def, toPseudoRiemannian_fundamentalSymm,
    toPseudoRiemannian_dirac, compLeftCLM_involutive hK]
theorem isCompact_toPseudoRiemannian : (S.toPseudoRiemannian K hK htw).IsCompact := by
  rw [PseudoRiemannianSpectralTriple.isCompact_iff, toPseudoRiemannian_fundamentalDirac]
  exact S.hasCompactResolvent_dirac

/-- Commutator relation `[D, a]_ρ = K * [D^K, a]` on `S.toPseudoRiemannian K hK htw`. -/
theorem twistedCommutator_eq_mul_commutator_toPseudoRiemannian (a : A) :
    S.twistedCommutator a = K * (S.toPseudoRiemannian K hK htw).commutator a := by
  have hTS : IsTwistedOperatorLipschitz S.dirac (S.rep a) (K * S.rep a * K) :=
    htw a ▸ S.isTwistedOperatorLipschitz_rep a
  rw [S.twistedCommutator_def,
    twistedCommutatorCLM_congr S.dense_domain (S.isTwistedOperatorLipschitz_rep a) hTS rfl (htw a),
    (S.toPseudoRiemannian K hK htw).commutator_def]
  exact twistedCommutatorCLM_eq_mul_commutatorCLM_compLeftCLM hK S.dirac S.dense_domain hTS _
theorem commutator_toPseudoRiemannian_eq_mul_twistedCommutator (a : A) :
    (S.toPseudoRiemannian K hK htw).commutator a = K * S.twistedCommutator a := by
  rw [S.twistedCommutator_eq_mul_commutator_toPseudoRiemannian K hK htw a,
    ← mul_assoc, hK.mul_self, one_mul]
end TwistedSpectralTriple

namespace PseudoRiemannianSpectralTriple
variable (P : PseudoRiemannianSpectralTriple A H) (hc : P.IsCompact) (ρ : A →ₙₐ[ℂ] A)
  (hρ_inv : Function.Involutive ρ)
  (htw : ∀ a : A, P.rep (ρ a) = P.fundamentalSymm * P.rep a * P.fundamentalSymm)

/-- Inverse `K`-morphism `(Φ^K)⁻¹` mapping `P` to a `TwistedSpectralTriple` (`D := K ∘ D^K`). -/
@[expose] def toTwistedSpectralTriple : TwistedSpectralTriple A H where
  rep := P.rep; dirac := compLeftCLM P.fundamentalSymm P.dirac
  isSelfAdjoint_dirac := P.isSelfAdjoint_fundamentalDirac
  hasCompactResolvent_dirac := P.isCompact_iff.mp hc
  twist := ρ; twistSymm := ρ; twist_twistSymm := hρ_inv; twistSymm_twist := hρ_inv
  regular_twist a := by
    rw [htw (star a), htw a, map_star P.rep, star_mul, star_mul,
      P.isFundamentalTwist_symm.2.star_eq, mul_assoc]
  isTwistedOperatorLipschitz_rep a := by
    rw [htw a]
    refine (isTwistedOperatorLipschitz_iff_isOperatorLipschitz_compLeftCLM
      P.isFundamentalTwist_symm (compLeftCLM P.fundamentalSymm P.dirac) (P.rep a)).mpr ?_
    rw [compLeftCLM_involutive P.isFundamentalTwist_symm]; exact P.isOperatorLipschitz_rep a
@[simp] theorem toTwistedSpectralTriple_rep :
    (P.toTwistedSpectralTriple hc ρ hρ_inv htw).rep = P.rep := rfl
@[simp] theorem toTwistedSpectralTriple_dirac :
    (P.toTwistedSpectralTriple hc ρ hρ_inv htw).dirac =
      compLeftCLM P.fundamentalSymm P.dirac := rfl
@[simp] theorem toTwistedSpectralTriple_twist :
    (P.toTwistedSpectralTriple hc ρ hρ_inv htw).twist = ρ := rfl
@[simp] theorem toTwistedSpectralTriple_twistSymm :
    (P.toTwistedSpectralTriple hc ρ hρ_inv htw).twistSymm = ρ := rfl
end PseudoRiemannianSpectralTriple

@[simp] theorem toPseudoRiemannian_toTwistedSpectralTriple
    (P : PseudoRiemannianSpectralTriple A H) (hc : P.IsCompact) (ρ : A →ₙₐ[ℂ] A)
    (hρ_inv : Function.Involutive ρ)
    (htw : ∀ a : A, P.rep (ρ a) = P.fundamentalSymm * P.rep a * P.fundamentalSymm) :
    (P.toTwistedSpectralTriple hc ρ hρ_inv htw).toPseudoRiemannian
      P.fundamentalSymm P.isFundamentalTwist_symm htw = P := by
  ext : 1 <;> first | rfl | exact compLeftCLM_involutive P.isFundamentalTwist_symm P.dirac
@[simp] theorem toTwistedSpectralTriple_toPseudoRiemannian
    (S : TwistedSpectralTriple A H) (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (hsym : S.twistSymm = S.twist) (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K) :
    (S.toPseudoRiemannian K hK htw).toTwistedSpectralTriple
      (S.isCompact_toPseudoRiemannian K hK htw) S.twist
      (fun a ↦ by have h := S.twist_twistSymm a; rwa [hsym] at h) htw = S := by
  ext : 1 <;> first | rfl | exact compLeftCLM_involutive hK S.dirac | exact hsym.symm

/-- Bijective involutive equivalence `Φ^K` between twisted spectral triples `(π, D, ρ)` and
compact pseudo-Riemannian spectral triples `(π, K, D^K)`. -/
@[expose] def kreinMorphismEquiv (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (K : H →L[ℂ] H)
    (hK : IsFundamentalTwist K) (ρ : A →ₙₐ[ℂ] A) (hρ_inv : Function.Involutive ρ)
    (hπK : ∀ a : A, π (ρ a) = K * π a * K) :
    { S : TwistedSpectralTriple A H // S.rep = π ∧ S.twist = ρ ∧ S.twistSymm = ρ } ≃
      { P : PseudoRiemannianSpectralTriple A H //
        P.rep = π ∧ P.fundamentalSymm = K ∧ P.IsCompact } where
  toFun S :=
    ⟨S.1.toPseudoRiemannian K hK (fun a ↦ by rw [S.2.1, S.2.2.1, hπK a]),
      S.2.1, rfl, S.1.isCompact_toPseudoRiemannian K hK (fun a ↦ by rw [S.2.1, S.2.2.1, hπK a])⟩
  invFun P :=
    ⟨P.1.toTwistedSpectralTriple P.2.2.2 ρ hρ_inv (fun a ↦ by rw [P.2.1, P.2.2.1, hπK a]),
      P.2.1, rfl, rfl⟩
  left_inv S := Subtype.ext <| by
    ext : 1
    · rfl
    · exact compLeftCLM_involutive hK S.1.dirac
    · exact S.2.2.1.symm
    · exact S.2.2.2.symm
  right_inv P := Subtype.ext <| by
    ext : 1
    · rfl
    · exact P.2.2.1.symm
    · change compLeftCLM K (compLeftCLM P.1.fundamentalSymm P.1.dirac) = P.1.dirac
      rw [P.2.2.1, compLeftCLM_involutive hK P.1.dirac]
@[simp] theorem kreinMorphismEquiv_dirac (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (K : H →L[ℂ] H)
    (hK : IsFundamentalTwist K) (ρ : A →ₙₐ[ℂ] A) (hρ_inv : Function.Involutive ρ)
    (hπK : ∀ a : A, π (ρ a) = K * π a * K)
    (S : { S : TwistedSpectralTriple A H // S.rep = π ∧ S.twist = ρ ∧ S.twistSymm = ρ }) :
    (kreinMorphismEquiv π K hK ρ hρ_inv hπK S).1.dirac = compLeftCLM K S.1.dirac := rfl
@[simp] theorem kreinMorphismEquiv_symm_dirac (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (K : H →L[ℂ] H)
    (hK : IsFundamentalTwist K) (ρ : A →ₙₐ[ℂ] A) (hρ_inv : Function.Involutive ρ)
    (hπK : ∀ a : A, π (ρ a) = K * π a * K)
    (P : { P : PseudoRiemannianSpectralTriple A H //
      P.rep = π ∧ P.fundamentalSymm = K ∧ P.IsCompact }) :
    ((kreinMorphismEquiv π K hK ρ hρ_inv hπK).symm P).1.dirac =
      compLeftCLM P.1.fundamentalSymm P.1.dirac := rfl
end SpectralTripleKreinMorphism

/-! ### 3. Real Structures, Even Gradings, Sign Laws, and Fluctuations (§4.1) -/

section PMapPerturbationAndConj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Fluctuation
variable (DK : H →ₗ.[ℂ] H) (AK : H →L[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) (ε₁K : ℤ)
/-- **Pseudo-Riemannian fluctuation** `D^K_{A^K} := D^K + A^K + ε₁^K J A^K J⁻¹`. -/
@[expose] def pseudoRiemannianFluctuation : H →ₗ.[ℂ] H :=
  (AK + ε₁K • TauCeti.SpectralTriple.antiunitaryConjCLM J AK : H →L[ℂ] H).toLinearMap +ᵥ DK
theorem pseudoRiemannianFluctuation_def : pseudoRiemannianFluctuation DK AK J ε₁K =
    (AK + ε₁K • TauCeti.SpectralTriple.antiunitaryConjCLM J AK : H →L[ℂ] H).toLinearMap +ᵥ
      DK := rfl
@[simp] theorem pseudoRiemannianFluctuation_domain :
    (pseudoRiemannianFluctuation DK AK J ε₁K).domain = DK.domain := rfl
@[simp] theorem pseudoRiemannianFluctuation_apply (x : DK.domain) :
    pseudoRiemannianFluctuation DK AK J ε₁K x =
      AK (x : H) + ε₁K • J (AK (J.symm (x : H))) + DK x := by
  dsimp only [pseudoRiemannianFluctuation]; rw [LinearPMap.vadd_apply]
  change (AK + ε₁K • TauCeti.SpectralTriple.antiunitaryConjCLM J AK) (x : H) + DK x = _
  simp [TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
end Fluctuation

section ConjRight
variable (L R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
/-- Unbounded two-sided composition `L ∘ D ∘ R` on domain `{x | R x ∈ D.domain}`. -/
@[expose] def conjRightPMap : H →ₗ.[ℂ] H where
  domain := D.domain.comap R.toLinearMap
  toFun :=
    { toFun x := L (D ⟨R (x : H), x.property⟩)
      map_add' x y := by
        rw [show (⟨R ((x + y : D.domain.comap R.toLinearMap) : H), (x + y).property⟩ : D.domain) =
            ⟨R (x : H), x.property⟩ + ⟨R (y : H), y.property⟩ from Subtype.ext (R.map_add x.1 y.1),
          D.map_add, L.map_add]
      map_smul' c x := by
        rw [show (⟨R ((c • x : D.domain.comap R.toLinearMap) : H), (c • x).property⟩ : D.domain) =
            c • ⟨R (x : H), x.property⟩ from Subtype.ext (R.map_smul c x.1),
          D.map_smul, L.map_smul, RingHom.id_apply] }
theorem conjRightPMap_def : (conjRightPMap L R D).domain = D.domain.comap R.toLinearMap := rfl
@[simp] theorem mem_conjRightPMap_domain_iff {x : H} :
    x ∈ (conjRightPMap L R D).domain ↔ R x ∈ D.domain := Iff.rfl
@[simp] theorem conjRightPMap_apply (x : (conjRightPMap L R D).domain) :
    conjRightPMap L R D x = L (D ⟨R (x : H), x.property⟩) := rfl
end ConjRight
end PMapPerturbationAndConj

section RealGradingAndFluctuations
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem conj_K_comm_symm {K : H →L[ℂ] H} {J : H ≃ₗᵢ⋆[ℂ] H} {ε : ℤ} (hε : ε ^ 2 = 1)
    (hJK : ∀ x : H, J (K x) = ε • K (J x)) (x : H) : K (J x) = ε • J (K x) := by
  rw [hJK x, smul_smul, ← sq, hε, one_smul]
omit [CompleteSpace H] in
private theorem antiunitaryConjCLM_conj_of_comm {K : H →L[ℂ] H} (J : H ≃ₗᵢ⋆[ℂ] H) {ε : ℤ}
    (hε : ε ^ 2 = 1) (hJK : ∀ x : H, J (K x) = ε • K (J x)) (T : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J (K * T * K) =
      K * TauCeti.SpectralTriple.antiunitaryConjCLM J T * K := by
  have hKJ := conj_K_comm_symm hε hJK
  have hsymm : ∀ x : H, J.symm (K x) = ε • K (J.symm x) := fun x ↦ J.symm_apply_eq.mpr <| by
    rw [map_zsmul]; conv_lhs => rw [← J.apply_symm_apply x, hKJ (J.symm x)]
  ext x
  simp only [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, hsymm x, map_zsmul, hKJ, smul_smul, ← sq, hε, one_smul]

private theorem twistedFirstOrder_sub_aux (S : TwistedSpectralTriple A H) (J : H ≃ₗᵢ⋆[ℂ] H)
    {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)
    {ε : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, J (K x) = ε • K (J x)) (a b : A) :
    let P := S.toPseudoRiemannian K hK htw
    let bOpp := TauCeti.SpectralTriple.antiunitaryConjCLM J (S.rep (star b))
    let bOppTw := TauCeti.SpectralTriple.antiunitaryConjCLM J (S.rep (star (S.twistSymm b)))
    S.twistedCommutator a * bOpp - bOppTw * S.twistedCommutator a =
      K * (P.commutator a * bOpp - bOpp * P.commutator a) := by
  intro P bOpp bOppTw
  have hoppTw : bOppTw = K * bOpp * K := by
    have hrep : S.rep (star (S.twistSymm b)) = K * S.rep (star b) * K := by
      rw [map_star S.rep, ← S.regular_twist b, htw (star b)]
    dsimp only [bOppTw, bOpp]; rw [hrep, antiunitaryConjCLM_conj_of_comm J hε hJK]
  rw [S.twistedCommutator_eq_mul_commutator_toPseudoRiemannian K hK htw a, hoppTw]
  calc (K * P.commutator a) * bOpp - (K * bOpp * K) * (K * P.commutator a)
      = K * (P.commutator a * bOpp) - K * (bOpp * ((K * K) * P.commutator a)) := by
        simp only [mul_assoc]
    _ = K * (P.commutator a * bOpp - bOpp * P.commutator a) := by
        rw [hK.mul_self, one_mul, mul_sub]

/-- First-order condition identity: `[[D, a]_ρ, b°]_{ρ°} = K * ([D^K, a] * b° - b° * [D^K, a])`. -/
theorem twistedFirstOrder_eq_mul_commutator_sub (S : TwistedSpectralTriple A H)
    {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁) {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)
    {ε : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, R.conj (K x) = ε • K (R.conj x)) (a b : A) :
    let P := S.toPseudoRiemannian K hK htw
    S.twistedCommutator a * R.oppRep b - R.oppTwist b * S.twistedCommutator a =
      K * (P.commutator a * R.oppRep b - R.oppRep b * P.commutator a) :=
  twistedFirstOrder_sub_aux S R.conj hK htw hε hJK a b

/-- Equivalence of `[[D, a]_ρ, b°]_{ρ°} = 0` and `Commute [D^K, a] b°`. -/
theorem twistedFirstOrder_iff_commute_commutator_oppRep (S : TwistedSpectralTriple A H)
    (J : H ≃ₗᵢ⋆[ℂ] H) {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)
    {ε : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, J (K x) = ε • K (J x)) (a b : A) :
    let P := S.toPseudoRiemannian K hK htw
    let bOpp := TauCeti.SpectralTriple.antiunitaryConjCLM J (S.rep (star b))
    let bOppTw := TauCeti.SpectralTriple.antiunitaryConjCLM J (S.rep (star (S.twistSymm b)))
    (S.twistedCommutator a * bOpp = bOppTw * S.twistedCommutator a) ↔
      Commute (P.commutator a) bOpp := by
  intro P bOpp bOppTw
  have hrel := twistedFirstOrder_sub_aux S J hK htw hε hJK a b
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← sub_eq_zero, hrel, h.eq, sub_self, mul_zero]⟩
  have h0 : K * (P.commutator a * bOpp - bOpp * P.commutator a) = 0 := by
    rw [← hrel, sub_eq_zero]; exact h
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ K * T) h0
  rw [← mul_assoc, hK.mul_self, one_mul, mul_zero] at h1; exact sub_eq_zero.mp h1

namespace TwistedSpectralTriple
variable {S : TwistedSpectralTriple A H} {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
  (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)

/-- Transport a twisted `RealStructure` across `Φ^K` (`ε₀^K = ε₀`, `ε₁^K = ε * ε₁`). -/
@[expose] def RealStructure.toPseudoRiemannian {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁)
    {ε : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, R.conj (K x) = ε • K (R.conj x)) :
    (S.toPseudoRiemannian K hK htw).RealStructure ε₀ (ε * ε₁) where
  conj := R.conj; eps₀_sq := R.eps₀_sq; eps₁_sq := by rw [mul_pow, hε, R.eps₁_sq, one_mul]
  conj_conj := R.conj_conj; conj_mem_domain := R.conj_mem_domain
  dirac_conj x := by
    change K (S.dirac ⟨R.conj x, R.conj_mem_domain x⟩) = (ε * ε₁) • R.conj (K (S.dirac x))
    rw [R.dirac_conj x, map_zsmul K, conj_K_comm_symm hε hJK, smul_smul, mul_comm]
  commute_rep_oppRep := R.commute_rep_oppRep
  commute_commutator_oppRep a b :=
    (twistedFirstOrder_iff_commute_commutator_oppRep S R.conj hK htw hε hJK a b).mp
      (R.twisted_firstOrder a b)
@[simp] theorem RealStructure.toPseudoRiemannian_conj {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁)
    {ε : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, R.conj (K x) = ε • K (R.conj x)) :
    (R.toPseudoRiemannian hK htw hε hJK).conj = R.conj := rfl

/-- Transport an `EvenStructure` across `Φ^K` with unchanged `Γ` and sign `ε₃^K = ε' * ε₃`. -/
@[expose] def EvenStructure.toPseudoRiemannian (E : S.EvenStructure)
    {ε' : ℤ} (hε' : ε' ^ 2 = 1) (hKΓ : ∀ x : H, K (E.grading x) = ε' • E.grading (K x)) :
    (S.toPseudoRiemannian K hK htw).EvenStructure where
  grading := E.grading; isSelfAdjoint_grading := E.isSelfAdjoint_grading
  grading_mul_grading := E.grading_mul_grading; commute_grading_rep := E.commute_grading_rep
  grading_mem_domain := E.grading_mem_domain; eps₃ := ε' * E.eps₃
  eps₃_sq := by rw [mul_pow, hε', E.eps₃_sq, one_mul]
  dirac_grading x := by
    change K (S.dirac ⟨E.grading x, E.grading_mem_domain x⟩) =
      (ε' * E.eps₃) • E.grading (K (S.dirac x))
    rw [E.dirac_grading x, map_zsmul K, hKΓ, smul_smul, mul_comm]
@[simp] theorem EvenStructure.toPseudoRiemannian_grading (E : S.EvenStructure)
    {ε' : ℤ} (hε' : ε' ^ 2 = 1) (hKΓ : ∀ x : H, K (E.grading x) = ε' • E.grading (K x)) :
    (E.toPseudoRiemannian hK htw hε' hKΓ).grading = E.grading := rfl
@[simp] theorem EvenStructure.toPseudoRiemannian_eps₃ (E : S.EvenStructure)
    {ε' : ℤ} (hε' : ε' ^ 2 = 1) (hKΓ : ∀ x : H, K (E.grading x) = ε' • E.grading (K x)) :
    (E.toPseudoRiemannian hK htw hε' hKΓ).eps₃ = ε' * E.eps₃ := rfl

/-- Compatibility `J Γ = ε₂ Γ J` between a twisted `EvenStructure` and `RealStructure`. -/
@[expose] def IsGradingRealCompatible (E : S.EvenStructure) {ε₀ ε₁ : ℤ}
    (R : S.RealStructure ε₀ ε₁) (ε₂ : ℤ) : Prop :=
  ε₂ ^ 2 = 1 ∧ ∀ x : H, R.conj (E.grading x) = ε₂ • E.grading (R.conj x)
theorem isGradingRealCompatible_iff (E : S.EvenStructure) {ε₀ ε₁ : ℤ}
    (R : S.RealStructure ε₀ ε₁) (ε₂ : ℤ) :
    IsGradingRealCompatible E R ε₂ ↔
      ε₂ ^ 2 = 1 ∧ ∀ x : H, R.conj (E.grading x) = ε₂ • E.grading (R.conj x) := Iff.rfl
end TwistedSpectralTriple

namespace PseudoRiemannianSpectralTriple
variable {P : PseudoRiemannianSpectralTriple A H} (hc : P.IsCompact) (ρ : A →ₙₐ[ℂ] A)
  (hρ_inv : Function.Involutive ρ)
  (htw : ∀ a : A, P.rep (ρ a) = P.fundamentalSymm * P.rep a * P.fundamentalSymm)

/-- Transport a pseudo-Riemannian `RealStructure` across `(Φ^K)⁻¹` (`ε₁ = ε * ε₁^K`). -/
@[expose] def RealStructure.toTwisted {ε₀ ε₁K : ℤ} (R : P.RealStructure ε₀ ε₁K) {ε : ℤ}
    (hε : ε ^ 2 = 1)
    (hJK : ∀ x : H, R.conj (P.fundamentalSymm x) = ε • P.fundamentalSymm (R.conj x)) :
    (P.toTwistedSpectralTriple hc ρ hρ_inv htw).RealStructure ε₀ (ε * ε₁K) where
  conj := R.conj; eps₀_sq := R.eps₀_sq; eps₁_sq := by rw [mul_pow, hε, R.eps₁_sq, one_mul]
  conj_conj := R.conj_conj; conj_mem_domain := R.conj_mem_domain
  dirac_conj x := by
    change P.fundamentalSymm (P.dirac ⟨R.conj x, R.conj_mem_domain x⟩) =
      (ε * ε₁K) • R.conj (P.fundamentalSymm (P.dirac x))
    rw [R.dirac_conj x, map_zsmul P.fundamentalSymm, conj_K_comm_symm hε hJK, smul_smul, mul_comm]
  commute_rep_oppRep := R.commute_rep_oppRep
  twisted_firstOrder a b := by
    let S := P.toTwistedSpectralTriple hc ρ hρ_inv htw
    have hP := toPseudoRiemannian_toTwistedSpectralTriple P hc ρ hρ_inv htw
    refine (twistedFirstOrder_iff_commute_commutator_oppRep S R.conj P.isFundamentalTwist_symm
      htw hε hJK a b).mpr ?_
    rw [show (S.toPseudoRiemannian P.fundamentalSymm P.isFundamentalTwist_symm htw).commutator a =
        P.commutator a by congr 1]
    exact R.commute_commutator_oppRep a b
@[simp] theorem RealStructure.toTwisted_conj {ε₀ ε₁K : ℤ} (R : P.RealStructure ε₀ ε₁K) {ε : ℤ}
    (hε : ε ^ 2 = 1)
    (hJK : ∀ x : H, R.conj (P.fundamentalSymm x) = ε • P.fundamentalSymm (R.conj x)) :
    (R.toTwisted hc ρ hρ_inv htw hε hJK).conj = R.conj := rfl

/-- Transport a pseudo-Riemannian `EvenStructure` across `(Φ^K)⁻¹` (`ε₃ = ε' * ε₃^K`). -/
@[expose] def EvenStructure.toTwisted (E : P.EvenStructure) {ε' : ℤ} (hε' : ε' ^ 2 = 1)
    (hKΓ : ∀ x : H, P.fundamentalSymm (E.grading x) = ε' • E.grading (P.fundamentalSymm x)) :
    (P.toTwistedSpectralTriple hc ρ hρ_inv htw).EvenStructure where
  grading := E.grading; isSelfAdjoint_grading := E.isSelfAdjoint_grading
  grading_mul_grading := E.grading_mul_grading; commute_grading_rep := E.commute_grading_rep
  grading_mem_domain := E.grading_mem_domain; eps₃ := ε' * E.eps₃
  eps₃_sq := by rw [mul_pow, hε', E.eps₃_sq, one_mul]
  dirac_grading x := by
    change P.fundamentalSymm (P.dirac ⟨E.grading x, E.grading_mem_domain x⟩) =
      (ε' * E.eps₃) • E.grading (P.fundamentalSymm (P.dirac x))
    rw [E.dirac_grading x, map_zsmul P.fundamentalSymm, hKΓ, smul_smul, mul_comm]
@[simp] theorem EvenStructure.toTwisted_grading (E : P.EvenStructure) {ε' : ℤ} (hε' : ε' ^ 2 = 1)
    (hKΓ : ∀ x : H, P.fundamentalSymm (E.grading x) = ε' • E.grading (P.fundamentalSymm x)) :
    (E.toTwisted hc ρ hρ_inv htw hε' hKΓ).grading = E.grading := rfl
@[simp] theorem EvenStructure.toTwisted_eps₃ (E : P.EvenStructure) {ε' : ℤ} (hε' : ε' ^ 2 = 1)
    (hKΓ : ∀ x : H, P.fundamentalSymm (E.grading x) = ε' • E.grading (P.fundamentalSymm x)) :
    (E.toTwisted hc ρ hρ_inv htw hε' hKΓ).eps₃ = ε' * E.eps₃ := rfl
end PseudoRiemannianSpectralTriple

@[simp] theorem isGradingRealCompatible_toPseudoRiemannian_iff
    {S : TwistedSpectralTriple A H} (E : S.EvenStructure) {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁)
    {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)
    {ε ε' : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, R.conj (K x) = ε • K (R.conj x))
    (hε' : ε' ^ 2 = 1) (hKΓ : ∀ x : H, K (E.grading x) = ε' • E.grading (K x)) (ε₂ : ℤ) :
    PseudoRiemannianSpectralTriple.IsGradingRealCompatible
        (E.toPseudoRiemannian hK htw hε' hKΓ) (R.toPseudoRiemannian hK htw hε hJK) ε₂ ↔
      TwistedSpectralTriple.IsGradingRealCompatible E R ε₂ := Iff.rfl

/-- Twisted anticommutator `{D, Γ}_ρ := D Γ + (K Γ K) D = 0` when `ε₃^K = -1`. -/
theorem twisted_grading_anticommutator_eq_zero_of_eps₃_eq_neg_one
    {P : PseudoRiemannianSpectralTriple A H} (E : P.EvenStructure) (hε₃ : E.eps₃ = -1) {ε' : ℤ}
    (hKΓ : ∀ y : H, P.fundamentalSymm (E.grading y) = ε' • E.grading (P.fundamentalSymm y))
    (x : P.dirac.domain) :
    let K := P.fundamentalSymm; let D := P.fundamentalDirac
    D ⟨E.grading x, E.grading_mem_domain x⟩ + (K * E.grading * K) (D x) = 0 ∧
      (K * E.grading * K) (D x) = ε' • E.grading (D x) := by
  intro K D
  have hρΓ : (K * E.grading * K) (D x) = ε' • E.grading (D x) := by
    change K (E.grading (K (D x))) = ε' • E.grading (D x)
    rw [hKΓ (K (D x)), apply_apply_of_isFundamentalTwist P.isFundamentalTwist_symm]
  have hDΓ : D ⟨E.grading x, E.grading_mem_domain x⟩ = (-ε') • E.grading (D x) := by
    change K (P.dirac ⟨E.grading x, E.grading_mem_domain x⟩) = (-ε') • E.grading (K (P.dirac x))
    rw [E.dirac_grading x, hε₃, neg_one_smul, map_neg, hKΓ, neg_smul]
  exact ⟨by rw [hDΓ, hρΓ, neg_smul, neg_add_cancel], hρΓ⟩

/-- Differential one-forms correspondence: `A_ρ ∈ Ω¹_D(A, ρ)` iff `K * A_ρ ∈ Ω¹_{D^K}(A)`. -/
theorem mem_twistedOneForms_iff_mul_mem_oneForms {A' : Type*} [NonUnitalSemiring A']
    [Module ℂ A'] [Star A'] (S : TwistedSpectralTriple A' H) {K : H →L[ℂ] H}
    (hK : IsFundamentalTwist K) (htw : ∀ a : A', S.rep (S.twist a) = K * S.rep a * K)
    (Aρ : H →L[ℂ] H) :
    Aρ ∈ S.twistedOneForms ↔ K * Aρ ∈ (S.toPseudoRiemannian K hK htw).oneForms := by
  let P := S.toPseudoRiemannian K hK htw
  constructor
  · intro hAρ
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact P.oneForms.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact P.oneForms.smul_mem c hu) hAρ
    rintro _ ⟨a, b, rfl⟩
    have ha : S.rep a = K * P.rep (S.twistSymm a) * K := by
      conv_lhs => rw [← S.twist_twistSymm a, htw (S.twistSymm a)]
      rfl
    have heq : K * (S.rep a * S.twistedCommutator b) = P.rep (S.twistSymm a) * P.commutator b := by
      rw [ha, S.twistedCommutator_eq_mul_commutator_toPseudoRiemannian K hK htw b]
      calc K * ((K * P.rep (S.twistSymm a) * K) * (K * P.commutator b))
          = (K * K) * P.rep (S.twistSymm a) * (K * K) * P.commutator b := by simp only [mul_assoc]
        _ = P.rep (S.twistSymm a) * P.commutator b := by rw [hK.mul_self, one_mul, mul_one]
    rw [heq]; exact P.rep_mul_commutator_mem_oneForms (S.twistSymm a) b
  · intro hAK
    have hmul : ∀ ω ∈ P.oneForms, K * ω ∈ S.twistedOneForms := fun ω hω ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.twistedOneForms.add_mem hu hv)
        (fun c u _ hu ↦ by rw [mul_smul_comm]; exact S.twistedOneForms.smul_mem c hu) hω
      rintro _ ⟨a, b, rfl⟩
      have heq : K * (P.rep a * P.commutator b) = S.rep (S.twist a) * S.twistedCommutator b := by
        rw [htw a, S.twistedCommutator_eq_mul_commutator_toPseudoRiemannian K hK htw b]
        dsimp only [P]
        calc K * (S.rep a * (S.toPseudoRiemannian K hK htw).commutator b)
            = K * S.rep a * (K * K) * (S.toPseudoRiemannian K hK htw).commutator b := by
              rw [hK.mul_self, mul_one, mul_assoc]
          _ = (K * S.rep a * K) * (K * (S.toPseudoRiemannian K hK htw).commutator b) := by
              simp only [mul_assoc]
      rw [heq]; exact S.rep_mul_twistedCommutator_mem (S.twist a) b
    have h := hmul (K * Aρ) hAK; rwa [← mul_assoc, hK.mul_self, one_mul] at h

/-- Fluctuation relation across `Φ^K`: `D_{A_ρ} = K ∘ D^K_{K * A_ρ}` with `ε₁^K = ε * ε₁`. -/
theorem twistedFluctuation_eq_compLeftCLM_pseudoRiemannianFluctuation
    {K : H →L[ℂ] H} (hK : IsFundamentalTwist K) (D : H →ₗ.[ℂ] H) (Aρ : H →L[ℂ] H)
    (J : H ≃ₗᵢ⋆[ℂ] H) {ε : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, J (K x) = ε • K (J x)) (ε₁ : ℤ) :
    TwistedSpectralTriple.twistedFluctuation D Aρ J ε₁ =
      compLeftCLM K (pseudoRiemannianFluctuation (compLeftCLM K D) (K * Aρ) J (ε * ε₁)) := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  let xd : D.domain := ⟨x, hx'⟩; let xk : (compLeftCLM K D).domain := ⟨x, hx'⟩
  change TwistedSpectralTriple.twistedFluctuation D Aρ J ε₁ ⟨xd.1, xd.2⟩ =
    K (pseudoRiemannianFluctuation (compLeftCLM K D) (K * Aρ) J (ε * ε₁) xk)
  rw [TwistedSpectralTriple.twistedFluctuation_apply D Aρ J ε₁ xd,
    pseudoRiemannianFluctuation_apply (compLeftCLM K D) (K * Aρ) J (ε * ε₁) xk]
  change Aρ x + ε₁ • J (Aρ (J.symm x)) + D xd =
    K (K (Aρ x) + (ε * ε₁) • J (K (Aρ (J.symm x))) + K (D xd))
  rw [map_add, map_add, apply_apply_of_isFundamentalTwist hK (Aρ x),
    apply_apply_of_isFundamentalTwist hK (D xd), hJK (Aρ (J.symm x)), map_zsmul K, map_zsmul K,
    apply_apply_of_isFundamentalTwist hK, smul_smul, mul_comm ε ε₁, mul_assoc, ← sq, hε, mul_one]

theorem IsKUnitary.mul {K U₁ U₂ : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (h₁ : IsKUnitary K U₁) (h₂ : IsKUnitary K U₂) : IsKUnitary K (U₁ * U₂) := by
  have htw : twistAdjoint K (U₁ * U₂) = twistAdjoint K U₂ * twistAdjoint K U₁ := by
    rw [hK.twistAdjoint_eq, hK.twistAdjoint_eq, hK.twistAdjoint_eq, star_mul]
    calc K * (star U₂ * star U₁) * K
        = K * star U₂ * (K * K) * star U₁ * K := by rw [hK.mul_self, mul_one]; simp only [mul_assoc]
      _ = (K * star U₂ * K) * (K * star U₁ * K) := by simp only [mul_assoc]
  rw [isKUnitary_iff, htw]
  exact ⟨by rw [mul_assoc U₁, ← mul_assoc U₂, h₂.1, one_mul, h₁.1],
    by rw [mul_assoc (twistAdjoint K U₂), ← mul_assoc (twistAdjoint K U₁), h₁.2, one_mul, h₂.2]⟩
theorem IsKUnitary.antiunitaryConjCLM {K u : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (J : H ≃ₗᵢ⋆[ℂ] H) {ε : ℤ} (hε : ε ^ 2 = 1) (hJK : ∀ x : H, J (K x) = ε • K (J x))
    (hu : IsKUnitary K u) : IsKUnitary K (TauCeti.SpectralTriple.antiunitaryConjCLM J u) := by
  have htw : twistAdjoint K (TauCeti.SpectralTriple.antiunitaryConjCLM J u) =
      TauCeti.SpectralTriple.antiunitaryConjCLM J (twistAdjoint K u) := by
    rw [hK.twistAdjoint_eq, hK.twistAdjoint_eq, TauCeti.SpectralTriple.star_antiunitaryConjCLM,
      ← antiunitaryConjCLM_conj_of_comm J hε hJK]
  have hone : TauCeti.SpectralTriple.antiunitaryConjCLM J (1 : H →L[ℂ] H) = 1 := by
    ext x; simp [TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
  rw [isKUnitary_iff, htw, ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul,
    ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul, hu.1, hu.2, hone]; exact ⟨rfl, rfl⟩
theorem IsKUnitary.conj_fundamentalTwist {K U : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (hU : IsKUnitary K U) : IsKUnitary K (K * U * K) := by
  obtain ⟨h1, h2⟩ := (isKUnitary_iff_star_mul_K_mul hK U).mp hU
  refine (isKUnitary_iff_star_mul_K_mul hK (K * U * K)).mpr ⟨?_, ?_⟩ <;>
    rw [star_mul, star_mul, hK.2.star_eq]
  · calc (K * U * K) * K * (K * star U * K)
        = K * (U * ((K * K) * K) * star U) * K := by simp only [mul_assoc]
      _ = K := by rw [hK.mul_self, one_mul, h1, hK.mul_self, one_mul]
  · calc (K * star U * K) * K * (K * U * K)
        = K * (star U * ((K * K) * K) * U) * K := by simp only [mul_assoc]
      _ = K := by rw [hK.mul_self, one_mul, h2, hK.mul_self, one_mul]

/-- `K`-unitarity and inner fluctuation properties for `U_K = u_K J u_K J⁻¹` and
`V_K = K U_K K = (K u_K K) J (K u_K K) J⁻¹` (bounded operator version). -/
theorem kUnitary_innerFluctuation_bounded {K uK : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (hu : IsKUnitary K uK) (J : H ≃ₗᵢ⋆[ℂ] H) {ε : ℤ} (hε : ε ^ 2 = 1)
    (hJK : ∀ x : H, J (K x) = ε • K (J x)) (D₀ : H →L[ℂ] H) :
    let UK := uK * TauCeti.SpectralTriple.antiunitaryConjCLM J uK; let VK := K * UK * K
    IsKUnitary K UK ∧ IsKUnitary K VK ∧
      VK = (K * uK * K) * TauCeti.SpectralTriple.antiunitaryConjCLM J (K * uK * K) ∧
      UK * (K * D₀) * twistAdjoint K UK = K * (VK * D₀ * star VK) := by
  intro UK VK
  have hUK : IsKUnitary K UK := hu.mul hK (hu.antiunitaryConjCLM hK J hε hJK)
  have hVK_eq : VK = (K * uK * K) * TauCeti.SpectralTriple.antiunitaryConjCLM J (K * uK * K) := by
    rw [antiunitaryConjCLM_conj_of_comm J hε hJK]; dsimp only [VK, UK]
    calc K * (uK * TauCeti.SpectralTriple.antiunitaryConjCLM J uK) * K
        = K * uK * (K * K) * TauCeti.SpectralTriple.antiunitaryConjCLM J uK * K := by
          rw [hK.mul_self, mul_one]; simp only [mul_assoc]
      _ = (K * uK * K) * (K * TauCeti.SpectralTriple.antiunitaryConjCLM J uK * K) := by
          simp only [mul_assoc]
  have hstarVK : star VK = twistAdjoint K UK := by
    dsimp only [VK]; rw [star_mul, star_mul, hK.2.star_eq, hK.twistAdjoint_eq, mul_assoc]
  refine ⟨hUK, hUK.conj_fundamentalTwist hK, hVK_eq, ?_⟩
  rw [hstarVK]; dsimp only [VK]
  calc UK * (K * D₀) * twistAdjoint K UK
      = (K * K) * UK * (K * D₀) * twistAdjoint K UK := by rw [hK.mul_self, one_mul]
    _ = K * ((K * UK * K) * D₀ * twistAdjoint K UK) := by simp only [mul_assoc]

/-- Unbounded `LinearPMap` inner fluctuation relation `U_K D^K U_K^{†_K} = K (V_K D V_K†)`. -/
theorem kUnitary_innerFluctuation_pmap {K uK : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H) :
    let UK := uK * TauCeti.SpectralTriple.antiunitaryConjCLM J uK; let VK := K * UK * K
    conjRightPMap UK (twistAdjoint K UK) (compLeftCLM K D) =
      compLeftCLM K (conjRightPMap VK (star VK) D) := by
  intro UK VK
  have hstarVK : star VK = twistAdjoint K UK := by
    dsimp only [VK]; rw [star_mul, star_mul, hK.2.star_eq, hK.twistAdjoint_eq, mul_assoc]
  have hdom : (conjRightPMap UK (twistAdjoint K UK) (compLeftCLM K D)).domain =
      (compLeftCLM K (conjRightPMap VK (star VK) D)).domain := by ext x; simp [hstarVK]
  refine LinearPMap.ext hdom fun x hx hx' ↦ ?_
  have hsub : (⟨twistAdjoint K UK x, hx⟩ : D.domain) = ⟨star VK x, hx'⟩ :=
    Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T x) hstarVK.symm)
  change UK (K (D ⟨twistAdjoint K UK x, hx⟩)) = K (VK (D ⟨star VK x, hx'⟩))
  rw [hsub]; dsimp only [VK]
  change (UK * K) (D ⟨star (K * UK * K) x, hx'⟩) = (K * (K * UK * K)) (D ⟨star (K * UK * K) x, hx'⟩)
  simp only [← mul_assoc, hK.mul_self, one_mul]
end RealGradingAndFluctuations

/-! ### 4. Algebraic and Trace Metric Signature Change (§4.2) -/

section AlgebraicSignatureChange
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section ReflectedForm
variable (g : LinearMap.BilinForm ℝ V) (r : V →ₗ[ℝ] V)
/-- The **reflected bilinear metric** `g_R(u, v) := g(u, r v)` for `r : V →ₗ[ℝ] V`. -/
@[expose] def reflectedBilinForm : LinearMap.BilinForm ℝ V := g.compl₂ r
theorem reflectedBilinForm_def : reflectedBilinForm g r = g.compl₂ r := rfl
@[simp] theorem reflectedBilinForm_apply (u v : V) : reflectedBilinForm g r u v = g u (r v) := rfl
end ReflectedForm

theorem reflectedBilinForm_eq_left_and_isSymm {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {r : V →ₗ[ℝ] V} (hr : IsReflection (fun u v ↦ g u v) r) :
    (∀ u v : V, g (r u) v = reflectedBilinForm g r u v) ∧
      (reflectedBilinForm g r).IsSymm ∧
      IsReflection (fun u v ↦ reflectedBilinForm g r u v) r := by
  have hleft : ∀ u v : V, g (r u) v = g u (r v) := fun u v ↦ by
    calc g (r u) v = g (r u) (r (r v)) := by rw [hr.1 v]
      _ = g u (r v) := hr.2 u (r v)
  refine ⟨hleft, ⟨fun u v ↦ (hleft u v).symm.trans (hg.eq (r u) v)⟩, ⟨hr.1, fun u v ↦ ?_⟩⟩
  dsimp only [reflectedBilinForm_apply]; rw [hr.1 v, hleft u v]

section TildeClifford
variable {B : Type*} [Ring B] [Algebra ℂ B] (K : B) (c : V →ₗ[ℝ] B)
/-- Twisted Clifford linear map `c̃(v) := K * c(v)` obtained by left multiplication by `K`. -/
@[expose] def tildeCliffordMap : V →ₗ[ℝ] B where
  toFun v := K * c v
  map_add' u v := by rw [map_add, mul_add]
  map_smul' t v := by
    have hsmul : ∀ x : B, t • x = ((t : ℂ) • (1 : B)) * x := fun x ↦ by
      rw [← IsScalarTower.algebraMap_smul ℂ t x, smul_mul_assoc, one_mul]; rfl
    rw [RingHom.id_apply, map_smul, hsmul (c v), hsmul (K * c v), Algebra.smul_mul_assoc, one_mul,
      Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm]
theorem tildeCliffordMap_def (v : V) : tildeCliffordMap K c v = K * c v := rfl
@[simp] theorem tildeCliffordMap_apply (v : V) : tildeCliffordMap K c v = K * c v := rfl
end TildeClifford

/-- Equivalent algebraic signature-change identities relating `g_R` to `c` and `c̃ = K * c`. -/
theorem reflectedMetric_clifford_relations {B : Type*} [Ring B] [Algebra ℂ B]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) {r : V →ₗ[ℝ] V}
    (hr : IsReflection (fun u v ↦ g u v) r) {c : V →ₗ[ℝ] B}
    (hcl : ∀ u v : V, c u * c v + c v * c u = ((2 * g u v : ℝ) : ℂ) • (1 : B))
    {K : B} (hK : K * K = 1) (hparity : ∀ v : V, K * c v * K = c (r v)) (u v : V) :
    let cTilde := tildeCliffordMap K c
    ((2 * reflectedBilinForm g r u v : ℝ) : ℂ) • (1 : B) =
        c u * (K * c v * K) + (K * c v * K) * c u ∧
      ((2 * reflectedBilinForm g r u v : ℝ) : ℂ) • (1 : B) =
        K * (cTilde u * cTilde v) * K + cTilde v * cTilde u ∧
      ((2 * reflectedBilinForm g r u v : ℝ) : ℂ) • (1 : B) =
        cTilde u * cTilde v + K * (cTilde v * cTilde u) * K := by
  intro cTilde
  have hprod : ∀ x y : V, cTilde x * cTilde y = c (r x) * c y := fun x y ↦ by
    dsimp only [cTilde]; rw [tildeCliffordMap_apply, tildeCliffordMap_apply, ← mul_assoc, hparity]
  have hconj : ∀ x y : V, K * (cTilde x * cTilde y) * K = c x * c (r y) := fun x y ↦ by
    dsimp only [cTilde]; rw [tildeCliffordMap_apply, tildeCliffordMap_apply]
    calc K * ((K * c x) * (K * c y)) * K = (K * K) * c x * (K * c y * K) := by simp only [mul_assoc]
      _ = c x * c (r y) := by rw [hK, one_mul, hparity y]
  have h1 : ((2 * reflectedBilinForm g r u v : ℝ) : ℂ) • (1 : B) =
      c u * (K * c v * K) + (K * c v * K) * c u := by
    rw [hparity v, reflectedBilinForm_apply, ← hcl u (r v)]
  exact ⟨h1, by rw [hconj u v, hprod v u, ← hparity v, h1],
    by rw [hprod u v, hconj v u, hcl (r u) v, (reflectedBilinForm_eq_left_and_isSymm hg hr).1 u v]⟩

/-- Normalized matrix trace formula `|N|⁻¹ * Tr(c u * c v) = g(u, v)`. -/
theorem trace_clifford_eq_metric {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} {c : V →ₗ[ℝ] Matrix N N ℂ}
    (hcl : ∀ u v : V, c u * c v + c v * c u = ((2 * g u v : ℝ) : ℂ) • (1 : Matrix N N ℂ))
    (u v : V) : ((Fintype.card N : ℂ))⁻¹ * Matrix.trace (c u * c v) = (g u v : ℂ) := by
  have hcard : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr := congrArg Matrix.trace (hcl u v)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (c v) (c u), ← two_mul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc] at htr
  rw [mul_left_cancel₀ two_ne_zero htr, mul_comm (g u v : ℂ), ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- Local signature-change trace formula `|N|⁻¹ * Tr(c̃ u * c̃ v) = g_R(u, v)`. -/
theorem trace_tildeClifford_eq_reflectedMetric {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) {r : V →ₗ[ℝ] V}
    (hr : IsReflection (fun u v ↦ g u v) r) {c : V →ₗ[ℝ] Matrix N N ℂ}
    (hcl : ∀ u v : V, c u * c v + c v * c u = ((2 * g u v : ℝ) : ℂ) • (1 : Matrix N N ℂ))
    {K : Matrix N N ℂ} (hparity : ∀ v : V, K * c v * K = c (r v)) (u v : V) :
    tildeCliffordMap K c u * tildeCliffordMap K c v = c (r u) * c v ∧
      ((Fintype.card N : ℂ))⁻¹ * Matrix.trace (tildeCliffordMap K c u * tildeCliffordMap K c v) =
        (reflectedBilinForm g r u v : ℂ) := by
  have hprod : tildeCliffordMap K c u * tildeCliffordMap K c v = c (r u) * c v := by
    rw [tildeCliffordMap_apply, tildeCliffordMap_apply, ← Matrix.mul_assoc, hparity u]
  exact ⟨hprod, by rw [hprod, trace_clifford_eq_metric hcl (r u) v,
    (reflectedBilinForm_eq_left_and_isSymm hg hr).1 u v]⟩

theorem trace_clifford_and_tilde_fin_two_pow {m : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {r : V →ₗ[ℝ] V} (hr : IsReflection (fun u v ↦ g u v) r)
    {c : V →ₗ[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hcl : ∀ u v : V,
      c u * c v + c v * c u = ((2 * g u v : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))
    {K : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hparity : ∀ v : V, K * c v * K = c (r v))
    (u v : V) :
    ((2 : ℂ) ^ m)⁻¹ * Matrix.trace (c u * c v) = (g u v : ℂ) ∧
      ((2 : ℂ) ^ m)⁻¹ * Matrix.trace (tildeCliffordMap K c u * tildeCliffordMap K c v) =
        (reflectedBilinForm g r u v : ℂ) := by
  have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
  have hcard : (Fintype.card (Fin (2 ^ m)) : ℂ) = (2 : ℂ) ^ m := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcard]
  exact ⟨trace_clifford_eq_metric hcl u v,
    (trace_tildeClifford_eq_reflectedMetric hg hr hcl hparity u v).2⟩

theorem reflectedBilinForm_orthonormal_of_sign {ι : Type*} [DecidableEq ι]
    {g : LinearMap.BilinForm ℝ V} {r : V →ₗ[ℝ] V} {e : ι → V} {sig : ι → ℝ}
    (hsig : ∀ a : ι, sig a * sig a = 1) (he : ∀ a b : ι, g (e a) (e b) = if a = b then sig a else 0)
    (hr : ∀ a : ι, r (e a) = sig a • e a) (a b : ι) :
    reflectedBilinForm g r (e a) (e b) = if a = b then 1 else 0 := by
  rw [reflectedBilinForm_apply, hr b, map_smul, smul_eq_mul, he a b]
  split_ifs with hab
  · subst hab; exact hsig a
  · exact mul_zero (sig b)

/-- Generalized `s_{ab} = sig a * sig b` Clifford relation for `γ̃^a = K * c(e_a)`. -/
theorem generalized_sign_clifford_rel {ι B : Type*} [Ring B] [Algebra ℂ B]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) {r : V →ₗ[ℝ] V}
    (href : IsReflection (fun u v ↦ g u v) r) {c : V →ₗ[ℝ] B}
    (hcl : ∀ u v : V, c u * c v + c v * c u = ((2 * g u v : ℝ) : ℂ) • (1 : B))
    {K : B} (hK : K * K = 1) (hparity : ∀ v : V, K * c v * K = c (r v))
    {e : ι → V} {sig : ι → ℝ} (hsig : ∀ a : ι, sig a * sig a = 1)
    (hr_basis : ∀ a : ι, r (e a) = sig a • e a) (a b : ι) :
    let γTilde := fun i : ι ↦ tildeCliffordMap K c (e i)
    K * (γTilde a * γTilde b) * K = ((sig a * sig b : ℝ) : ℂ) • (γTilde a * γTilde b) ∧
      ((2 * reflectedBilinForm g r (e a) (e b) : ℝ) : ℂ) • (1 : B) =
        γTilde a * γTilde b + ((sig a * sig b : ℝ) : ℂ) • (γTilde b * γTilde a) ∧
      sig a * sig a = 1 := by
  intro γTilde
  have hsmul_real : ∀ (t : ℝ) (x : B), t • x = (t : ℂ) • x := fun t x ↦ by
    rw [← IsScalarTower.algebraMap_smul ℂ t x]; rfl
  have hKγ : ∀ i : ι, K * γTilde i * K = (sig i : ℂ) • γTilde i := fun i ↦ by
    have hpar := hparity (e i); rw [hr_basis i, map_smul, hsmul_real] at hpar
    dsimp only [γTilde]; rw [tildeCliffordMap_apply]
    calc K * (K * c (e i)) * K = K * (K * c (e i) * K) := by simp only [mul_assoc]
      _ = K * ((sig i : ℂ) • c (e i)) := by rw [hpar]
      _ = (sig i : ℂ) • (K * c (e i)) := Algebra.mul_smul_comm (sig i : ℂ) K (c (e i))
  have hprod_conj : ∀ i j : ι,
      K * (γTilde i * γTilde j) * K = ((sig i * sig j : ℝ) : ℂ) • (γTilde i * γTilde j) :=
    fun i j ↦ by
      calc K * (γTilde i * γTilde j) * K
          = K * γTilde i * (K * K) * γTilde j * K := by rw [hK, mul_one]; simp only [mul_assoc]
        _ = (K * γTilde i * K) * (K * γTilde j * K) := by simp only [mul_assoc]
        _ = ((sig i : ℂ) • γTilde i) * ((sig j : ℂ) • γTilde j) := by rw [hKγ i, hKγ j]
        _ = ((sig i * sig j : ℝ) : ℂ) • (γTilde i * γTilde j) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.ofReal_mul]
  have hrel2 := (reflectedMetric_clifford_relations hg href hcl hK hparity (e a) (e b)).2.2
  dsimp only [γTilde] at hprod_conj ⊢
  rw [hprod_conj b a, mul_comm (sig b) (sig a)] at hrel2
  exact ⟨hprod_conj a b, hrel2, hsig a⟩

end AlgebraicSignatureChange
end Papers.arxiv_2502_18105
