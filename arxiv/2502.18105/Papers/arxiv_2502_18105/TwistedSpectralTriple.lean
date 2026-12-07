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

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Twisted Operator-Lipschitz Calculus and Twisted Spectral Triples

Formalization of the core definitions and bimodule differential calculus in Section 2.1 of
Gaston Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative twisted spectral
triple* (`arXiv:2502.18105v3`):

1. Twisted operator-Lipschitz pairs `(T, S)` and bounded extended twisted commutators
   `[D, T]_S := D T - S D` (`IsTwistedOperatorLipschitz`, `twistedCommutatorCLM`).
2. `TwistedSpectralTriple`, regularity of the twist `ρ(a*) = (ρ⁻¹(a))*`, twisted one-forms
   `Ω¹_D(A, ρ)`, and the twisted `A`-bimodule action `a ⋅ ω ⋅ b := π(ρ(a)) ω π(b)`.
3. Grading structures `EvenStructure`, twisted real structures `RealStructure` with the twisted
   first-order condition `[[D, a]_ρ, b°]_{ρ°} = 0`, and twisted fluctuations `twistedFluctuation`.

## Main declarations

* `Papers.arxiv_2502_18105.IsTwistedOperatorLipschitz`,
  `Papers.arxiv_2502_18105.twistedCommutatorCLM`
* `Papers.arxiv_2502_18105.TwistedSpectralTriple`,
  `Papers.arxiv_2502_18105.TwistedSpectralTriple.ofAlgEquiv`,
  `Papers.arxiv_2502_18105.TwistedSpectralTriple.ofFiniteDimensional`,
  `Papers.arxiv_2502_18105.TwistedSpectralTriple.EvenStructure`,
  `Papers.arxiv_2502_18105.TwistedSpectralTriple.RealStructure`,
  `Papers.arxiv_2502_18105.TwistedSpectralTriple.twistedFluctuation`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §2.1.

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex Filter
open scoped InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2502_18105

/-! ### 1. Twisted Operator-Lipschitz Calculus (§2.1) -/

section TwistedCommutator

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Bounded operators `(T, S)` on `H` are **twisted `D`-Lipschitz** if `T(dom D) ⊆ dom D` and
`x ↦ D(T x) - S(D x)` is bounded on `dom D`. -/
@[expose] def IsTwistedOperatorLipschitz (D : H →ₗ.[ℂ] H) (T S : H →L[ℂ] H) : Prop :=
  ∃ (hdom : ∀ x : D.domain, T x ∈ D.domain) (C : ℝ),
    0 ≤ C ∧ ∀ x : D.domain, ‖D ⟨T x, hdom x⟩ - S (D x)‖ ≤ C * ‖(x : H)‖

/-- Definitional characterization of `IsTwistedOperatorLipschitz`. -/
theorem isTwistedOperatorLipschitz_iff {D : H →ₗ.[ℂ] H} {T S : H →L[ℂ] H} :
    IsTwistedOperatorLipschitz D T S ↔ ∃ (hdom : ∀ x : D.domain, T x ∈ D.domain) (C : ℝ),
      0 ≤ C ∧ ∀ x : D.domain, ‖D ⟨T x, hdom x⟩ - S (D x)‖ ≤ C * ‖(x : H)‖ := Iff.rfl

/-- An untwisted `D`-Lipschitz operator `T` is twisted `D`-Lipschitz with pair `(T, T)`. -/
theorem isTwistedOperatorLipschitz_of_isOperatorLipschitz {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (hT : D.IsOperatorLipschitz T) : IsTwistedOperatorLipschitz D T T :=
  hT

/-- A twisted `D`-Lipschitz pair `(T, S)` maps `D.domain` into `D.domain` under `T`. -/
theorem IsTwistedOperatorLipschitz.map_mem_domain {D : H →ₗ.[ℂ] H} {T S : H →L[ℂ] H}
    (hTS : IsTwistedOperatorLipschitz D T S) (x : D.domain) : T x ∈ D.domain := hTS.choose x

/-- A twisted `D`-Lipschitz pair `(T, S)` admits a uniform commutator bound on `D.domain`. -/
theorem IsTwistedOperatorLipschitz.exists_norm_sub_le {D : H →ₗ.[ℂ] H} {T S : H →L[ℂ] H}
    (hTS : IsTwistedOperatorLipschitz D T S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D.domain,
      ‖D ⟨T x, hTS.map_mem_domain x⟩ - S (D x)‖ ≤ C * ‖(x : H)‖ :=
  hTS.choose_spec

private def twistedCommutatorDomainCLM {D : H →ₗ.[ℂ] H} {T S : H →L[ℂ] H}
    (hTS : IsTwistedOperatorLipschitz D T S) : D.domain →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun x := D ⟨T x, hTS.map_mem_domain x⟩ - S (D x)
      map_add' x y := by
        rw [show (⟨T (x + y : D.domain), hTS.map_mem_domain _⟩ : D.domain) =
            ⟨T x, hTS.map_mem_domain x⟩ + ⟨T y, hTS.map_mem_domain y⟩ from
            Subtype.ext (by simp),
          D.map_add, D.map_add, S.map_add]
        abel
      map_smul' c x := by
        rw [show (⟨T (c • x : D.domain), hTS.map_mem_domain _⟩ : D.domain) =
            c • ⟨T x, hTS.map_mem_domain x⟩ from Subtype.ext (by simp),
          D.map_smul, D.map_smul, S.map_smul, RingHom.id_apply, smul_sub] }
    hTS.exists_norm_sub_le.choose hTS.exists_norm_sub_le.choose_spec.2

/-- The unique continuous linear extension `[D, T]_S : H →L[ℂ] H` of `x ↦ D (T x) - S (D x)`
from a dense domain `D.domain`. -/
def twistedCommutatorCLM [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T S : H →L[ℂ] H}
    (hdense : Dense (D.domain : Set H)) (hTS : IsTwistedOperatorLipschitz D T S) : H →L[ℂ] H := by
  classical exact if h : Dense (D.domain : Set H) then
    (twistedCommutatorDomainCLM hTS).extend (Submodule.subtypeL D.domain)
  else False.elim (h hdense)

private theorem twistedCommutatorCLM_eq_extend [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    {T S : H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hTS : IsTwistedOperatorLipschitz D T S) :
    twistedCommutatorCLM D hd hTS =
      (twistedCommutatorDomainCLM hTS).extend (Submodule.subtypeL D.domain) := by
  classical dsimp [twistedCommutatorCLM]; split_ifs; rfl

/-- On `x : D.domain`, `twistedCommutatorCLM D hd hTS` equals `D (T x) - S (D x)`. -/
@[simp] theorem twistedCommutatorCLM_apply_coe [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    {T S : H →L[ℂ] H} (hd : Dense (D.domain : Set H))
    (hTS : IsTwistedOperatorLipschitz D T S) (x : D.domain) :
    twistedCommutatorCLM D hd hTS (x : H) = D ⟨T x, hTS.map_mem_domain x⟩ - S (D x) := by
  rw [twistedCommutatorCLM_eq_extend]
  exact ContinuousLinearMap.extend_eq (twistedCommutatorDomainCLM hTS)
    hd.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing x

/-- Uniqueness of the continuous extension `twistedCommutatorCLM`. -/
theorem twistedCommutatorCLM_unique [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T S K : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hTS : IsTwistedOperatorLipschitz D T S)
    (hK : ∀ x : D.domain, K (x : H) = D ⟨T x, hTS.map_mem_domain x⟩ - S (D x)) :
    twistedCommutatorCLM D hd hTS = K := by
  rw [twistedCommutatorCLM_eq_extend]
  exact ContinuousLinearMap.extend_unique (twistedCommutatorDomainCLM hTS)
    hd.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing K (by ext x; exact hK x)

/-- Congruence of `twistedCommutatorCLM` in both operator arguments. -/
theorem twistedCommutatorCLM_congr [CompleteSpace H] {D : H →ₗ.[ℂ] H} {T₁ T₂ S₁ S₂ : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (h₁ : IsTwistedOperatorLipschitz D T₁ S₁)
    (h₂ : IsTwistedOperatorLipschitz D T₂ S₂) (hT : T₁ = T₂) (hS : S₁ = S₂) :
    twistedCommutatorCLM D hd h₁ = twistedCommutatorCLM D hd h₂ := by
  subst hT hS; rfl

/-- Zero pair `(0, 0)` is twisted `D`-Lipschitz. -/
theorem isTwistedOperatorLipschitz_zero (D : H →ₗ.[ℂ] H) :
    IsTwistedOperatorLipschitz D (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) :=
  ⟨fun _ ↦ D.domain.zero_mem, 0, le_rfl, fun x ↦ by
    rw [show (⟨(0 : H →L[ℂ] H) x, D.domain.zero_mem⟩ : D.domain) = 0 from Subtype.ext (by simp),
      D.map_zero]
    simp⟩

/-- Additivity of twisted `D`-Lipschitz pairs. -/
theorem IsTwistedOperatorLipschitz.add {D : H →ₗ.[ℂ] H} {T₁ T₂ S₁ S₂ : H →L[ℂ] H}
    (h₁ : IsTwistedOperatorLipschitz D T₁ S₁) (h₂ : IsTwistedOperatorLipschitz D T₂ S₂) :
    IsTwistedOperatorLipschitz D (T₁ + T₂) (S₁ + S₂) := by
  rcases h₁ with ⟨hd₁, C₁, hC₁, hb₁⟩
  rcases h₂ with ⟨hd₂, C₂, hC₂, hb₂⟩
  refine ⟨fun x ↦ D.domain.add_mem (hd₁ x) (hd₂ x), C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  rw [show (⟨(T₁ + T₂) x, D.domain.add_mem (hd₁ x) (hd₂ x)⟩ : D.domain) =
      ⟨T₁ x, hd₁ x⟩ + ⟨T₂ x, hd₂ x⟩ from Subtype.ext (by simp), D.map_add]
  have hS : (S₁ + S₂) (D x) = S₁ (D x) + S₂ (D x) := rfl
  have heq : D ⟨T₁ x, hd₁ x⟩ + D ⟨T₂ x, hd₂ x⟩ - (S₁ + S₂) (D x) =
      (D ⟨T₁ x, hd₁ x⟩ - S₁ (D x)) + (D ⟨T₂ x, hd₂ x⟩ - S₂ (D x)) := by
    rw [hS]; abel
  rw [heq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))

/-- Scalar homogeneity of twisted `D`-Lipschitz pairs. -/
theorem IsTwistedOperatorLipschitz.smul {D : H →ₗ.[ℂ] H} (c : ℂ) {T S : H →L[ℂ] H}
    (hTS : IsTwistedOperatorLipschitz D T S) :
    IsTwistedOperatorLipschitz D (c • T) (c • S) := by
  rcases hTS with ⟨hd, C, hC, hb⟩
  refine ⟨fun x ↦ D.domain.smul_mem c (hd x), ‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun x ↦ ?_⟩
  rw [show (⟨(c • T) x, D.domain.smul_mem c (hd x)⟩ : D.domain) = c • ⟨T x, hd x⟩ from
      Subtype.ext (by simp), D.map_smul]
  have hS : (c • S) (D x) = c • S (D x) := rfl
  rw [hS, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg c)

/-- Multiplicative Leibniz property for twisted `D`-Lipschitz pairs. -/
theorem IsTwistedOperatorLipschitz.mul {D : H →ₗ.[ℂ] H} {T₁ T₂ S₁ S₂ : H →L[ℂ] H}
    (h₁ : IsTwistedOperatorLipschitz D T₁ S₁) (h₂ : IsTwistedOperatorLipschitz D T₂ S₂) :
    IsTwistedOperatorLipschitz D (T₁ * T₂) (S₁ * S₂) := by
  rcases h₁ with ⟨hd₁, C₁, hC₁, hb₁⟩
  rcases h₂ with ⟨hd₂, C₂, hC₂, hb₂⟩
  refine ⟨fun x ↦ hd₁ ⟨T₂ x, hd₂ x⟩, C₁ * ‖T₂‖ + ‖S₁‖ * C₂, by positivity, fun x ↦ ?_⟩
  have hSmul : (S₁ * S₂) (D x) = S₁ (S₂ (D x)) := rfl
  have hsplit : D ⟨(T₁ * T₂) x, hd₁ ⟨T₂ x, hd₂ x⟩⟩ - (S₁ * S₂) (D x) =
      (D ⟨T₁ (⟨T₂ x, hd₂ x⟩ : D.domain), hd₁ ⟨T₂ x, hd₂ x⟩⟩ -
        S₁ (D ⟨T₂ x, hd₂ x⟩)) +
      S₁ (D ⟨T₂ x, hd₂ x⟩ - S₂ (D x)) := by
    rw [hSmul, S₁.map_sub]
    have hD1 : D ⟨(T₁ * T₂) x, hd₁ ⟨T₂ x, hd₂ x⟩⟩ =
        D ⟨T₁ (⟨T₂ x, hd₂ x⟩ : D.domain), hd₁ ⟨T₂ x, hd₂ x⟩⟩ :=
      congrArg D (Subtype.ext rfl)
    rw [hD1]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hb1' : ‖D ⟨T₁ (⟨T₂ x, hd₂ x⟩ : D.domain), hd₁ ⟨T₂ x, hd₂ x⟩⟩ -
      S₁ (D ⟨T₂ x, hd₂ x⟩)‖ ≤ C₁ * ‖T₂‖ * ‖(x : H)‖ :=
    (hb₁ ⟨T₂ x, hd₂ x⟩).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (T₂.le_opNorm (x : H)) hC₁)
  have hb2' : ‖S₁ (D ⟨T₂ x, hd₂ x⟩ - S₂ (D x))‖ ≤ ‖S₁‖ * C₂ * ‖(x : H)‖ :=
    (S₁.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb₂ x) (norm_nonneg S₁))
  rw [add_mul]
  exact add_le_add hb1' hb2'

/-- `twistedCommutatorCLM` vanishes on `(0, 0)`. -/
@[simp] theorem twistedCommutatorCLM_zero [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    (hd : Dense (D.domain : Set H)) (h0 : IsTwistedOperatorLipschitz D 0 0) :
    twistedCommutatorCLM D hd h0 = 0 :=
  twistedCommutatorCLM_unique D hd h0 fun x ↦ by
    have hzero : (⟨(0 : H →L[ℂ] H) x, h0.map_mem_domain x⟩ : D.domain) = 0 :=
      Subtype.ext (by simp)
    rw [hzero, D.map_zero]
    simp

/-- Additivity of `twistedCommutatorCLM`. -/
theorem twistedCommutatorCLM_add [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    (hd : Dense (D.domain : Set H)) {T₁ T₂ S₁ S₂ : H →L[ℂ] H}
    (h₁ : IsTwistedOperatorLipschitz D T₁ S₁) (h₂ : IsTwistedOperatorLipschitz D T₂ S₂)
    (hadd : IsTwistedOperatorLipschitz D (T₁ + T₂) (S₁ + S₂)) :
    twistedCommutatorCLM D hd hadd =
      twistedCommutatorCLM D hd h₁ + twistedCommutatorCLM D hd h₂ := by
  refine twistedCommutatorCLM_unique D hd hadd fun x ↦ ?_
  have hL : (twistedCommutatorCLM D hd h₁ + twistedCommutatorCLM D hd h₂) (x : H) =
      twistedCommutatorCLM D hd h₁ (x : H) + twistedCommutatorCLM D hd h₂ (x : H) := rfl
  have hS : (S₁ + S₂) (D x) = S₁ (D x) + S₂ (D x) := rfl
  rw [hL, twistedCommutatorCLM_apply_coe, twistedCommutatorCLM_apply_coe,
    show (⟨(T₁ + T₂) x, hadd.map_mem_domain x⟩ : D.domain) =
      ⟨T₁ x, h₁.map_mem_domain x⟩ + ⟨T₂ x, h₂.map_mem_domain x⟩ from Subtype.ext (by simp),
    D.map_add, hS]
  abel

/-- Scalar homogeneity of `twistedCommutatorCLM`. -/
theorem twistedCommutatorCLM_smul [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    (hd : Dense (D.domain : Set H)) (c : ℂ) {T S : H →L[ℂ] H}
    (hTS : IsTwistedOperatorLipschitz D T S)
    (hc : IsTwistedOperatorLipschitz D (c • T) (c • S)) :
    twistedCommutatorCLM D hd hc = c • twistedCommutatorCLM D hd hTS := by
  refine twistedCommutatorCLM_unique D hd hc fun x ↦ ?_
  have hL : (c • twistedCommutatorCLM D hd hTS) (x : H) =
      c • twistedCommutatorCLM D hd hTS (x : H) := rfl
  have hS : (c • S) (D x) = c • S (D x) := rfl
  rw [hL, twistedCommutatorCLM_apply_coe,
    show (⟨(c • T) x, hc.map_mem_domain x⟩ : D.domain) =
      c • ⟨T x, hTS.map_mem_domain x⟩ from Subtype.ext (by simp),
    D.map_smul, hS, smul_sub]

/-- Twisted Leibniz rule: `[D, T₁ T₂]_{S₁ S₂} = [D, T₁]_{S₁} T₂ + S₁ [D, T₂]_{S₂}`. -/
theorem twistedCommutatorCLM_mul [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    (hd : Dense (D.domain : Set H)) {T₁ T₂ S₁ S₂ : H →L[ℂ] H}
    (h₁ : IsTwistedOperatorLipschitz D T₁ S₁) (h₂ : IsTwistedOperatorLipschitz D T₂ S₂)
    (hmul : IsTwistedOperatorLipschitz D (T₁ * T₂) (S₁ * S₂)) :
    twistedCommutatorCLM D hd hmul =
      twistedCommutatorCLM D hd h₁ * T₂ + S₁ * twistedCommutatorCLM D hd h₂ := by
  refine twistedCommutatorCLM_unique D hd hmul fun x ↦ ?_
  have hL : (twistedCommutatorCLM D hd h₁ * T₂ + S₁ * twistedCommutatorCLM D hd h₂) (x : H) =
      twistedCommutatorCLM D hd h₁ (T₂ (x : H)) +
        S₁ (twistedCommutatorCLM D hd h₂ (x : H)) := rfl
  rw [hL, show T₂ (x : H) = ((⟨T₂ x, h₂.map_mem_domain x⟩ : D.domain) : H) from rfl,
    twistedCommutatorCLM_apply_coe, twistedCommutatorCLM_apply_coe]
  have hDeq : D ⟨(T₁ * T₂) x, hmul.map_mem_domain x⟩ =
      D ⟨T₁ (⟨T₂ x, h₂.map_mem_domain x⟩ : D.domain),
        h₁.map_mem_domain ⟨T₂ x, h₂.map_mem_domain x⟩⟩ :=
    congrArg D (Subtype.ext rfl)
  rw [hDeq, S₁.map_sub]
  change _ - S₁ (D ⟨T₂ ↑x, _⟩) + (S₁ (D ⟨T₂ ↑x, _⟩) - S₁ (S₂ (D x))) = _ - S₁ (S₂ (D x))
  abel

end TwistedCommutator

/-! ### 2. Twisted Spectral Triples, One-Forms, Grading, and Real Structure (§2.1) -/

section TwistedTriples

variable (A H : Type*) [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A **twisted spectral triple** `(A, H, D, ρ)` (Definition `DefTwisted`): a `⋆`-representation
`rep : A →⋆ₙₐ[ℂ] H →L[ℂ] H`, a self-adjoint operator `dirac` with compact resolvent, and a
pair of inverse `ℂ`-algebra automorphisms `twist`, `twistSymm` satisfying regularity
`ρ(a†) = (ρ⁻¹(a))†` and boundedness of the twisted commutator `[D, a]_ρ = D a - ρ(a) D`. -/
@[ext] structure TwistedSpectralTriple where
  /-- Bounded `⋆`-representation of `A` on `H`. -/
  rep : A →⋆ₙₐ[ℂ] H →L[ℂ] H
  /-- Unbounded Dirac operator `D` on `H`. -/
  dirac : H →ₗ.[ℂ] H
  /-- Self-adjointness `D† = D`. -/
  isSelfAdjoint_dirac : IsSelfAdjoint dirac
  /-- Compact resolvent condition on `D`. -/
  hasCompactResolvent_dirac : dirac.HasCompactResolvent
  /-- Twist automorphism `ρ : A →ₙₐ[ℂ] A`. -/
  twist : A →ₙₐ[ℂ] A
  /-- Inverse twist automorphism `ρ⁻¹ : A →ₙₐ[ℂ] A`. -/
  twistSymm : A →ₙₐ[ℂ] A
  /-- Right inverse `ρ (ρ⁻¹ a) = a`. -/
  twist_twistSymm (a : A) : twist (twistSymm a) = a
  /-- Left inverse `ρ⁻¹ (ρ a) = a`. -/
  twistSymm_twist (a : A) : twistSymm (twist a) = a
  /-- Regularity condition `π(ρ(a*)) = π(ρ⁻¹(a))*` (`EqRegRelation`). -/
  regular_twist (a : A) : rep (twist (star a)) = star (rep (twistSymm a))
  /-- Boundedness of the twisted commutator `[D, π(a)]_ρ`. -/
  isTwistedOperatorLipschitz_rep (a : A) :
    IsTwistedOperatorLipschitz dirac (rep a) (rep (twist a))

variable {A H}

namespace TwistedSpectralTriple

variable (S : TwistedSpectralTriple A H)

/-- Construct a twisted spectral triple on a unital `ℂ`-algebra from an `AlgEquiv` `ρ`. -/
@[expose] def ofAlgEquiv {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (hc : D.HasCompactResolvent) (ρ : B ≃ₐ[ℂ] B)
    (hreg : ∀ b : B, π (ρ (star b)) = star (π (ρ.symm b)))
    (hlip : ∀ b : B, IsTwistedOperatorLipschitz D (π b) (π (ρ b))) :
    TwistedSpectralTriple B H where
  rep := π
  dirac := D
  isSelfAdjoint_dirac := hD
  hasCompactResolvent_dirac := hc
  twist := (ρ : B →ₐ[ℂ] B).toNonUnitalAlgHom
  twistSymm := (ρ.symm : B →ₐ[ℂ] B).toNonUnitalAlgHom
  twist_twistSymm := ρ.apply_symm_apply
  twistSymm_twist := ρ.symm_apply_apply
  regular_twist := hreg
  isTwistedOperatorLipschitz_rep := hlip

/-- Faithfulness of the representation of a twisted spectral triple (`DefTwisted`). -/
@[expose] def IsFaithful : Prop := Function.Injective S.rep

/-- Definitional unfolding of `TwistedSpectralTriple.IsFaithful`. -/
theorem isFaithful_def : S.IsFaithful ↔ Function.Injective S.rep := Iff.rfl

/-- Density of `S.dirac.domain` in `H`. -/
theorem dense_domain : Dense (S.dirac.domain : Set H) := S.isSelfAdjoint_dirac.dense_domain

/-- `S.rep a` preserves `S.dirac.domain`. -/
theorem rep_mem_domain (a : A) (x : S.dirac.domain) : S.rep a x ∈ S.dirac.domain :=
  (S.isTwistedOperatorLipschitz_rep a).map_mem_domain x

/-- The bounded extended twisted commutator `δ_ρ(a) := [D, π(a)]_ρ : H →L[ℂ] H`. -/
@[expose] def twistedCommutator (a : A) : H →L[ℂ] H :=
  twistedCommutatorCLM S.dirac S.dense_domain (S.isTwistedOperatorLipschitz_rep a)

/-- Definitional unfolding of `S.twistedCommutator a`. -/
theorem twistedCommutator_def (a : A) :
    S.twistedCommutator a =
      twistedCommutatorCLM S.dirac S.dense_domain (S.isTwistedOperatorLipschitz_rep a) := rfl

/-- Evaluation of `[D, π(a)]_ρ` on `x : S.dirac.domain`. -/
@[simp] theorem apply_twistedCommutator_domain (a : A) (x : S.dirac.domain) :
    S.twistedCommutator a (x : H) =
      S.dirac ⟨S.rep a x, S.rep_mem_domain a x⟩ - S.rep (S.twist a) (S.dirac x) :=
  twistedCommutatorCLM_apply_coe S.dirac S.dense_domain (S.isTwistedOperatorLipschitz_rep a) x

/-- `S.twistedCommutator 0 = 0`. -/
@[simp] theorem twistedCommutator_zero : S.twistedCommutator 0 = 0 := by
  rw [twistedCommutator_def,
    twistedCommutatorCLM_congr S.dense_domain _ (isTwistedOperatorLipschitz_zero S.dirac)
      (map_zero S.rep) (by rw [map_zero S.twist, map_zero S.rep]),
    twistedCommutatorCLM_zero]

/-- Additivity of `S.twistedCommutator`. -/
@[simp] theorem twistedCommutator_add (a b : A) :
    S.twistedCommutator (a + b) = S.twistedCommutator a + S.twistedCommutator b := by
  rw [twistedCommutator_def,
    twistedCommutatorCLM_congr S.dense_domain _
      ((S.isTwistedOperatorLipschitz_rep a).add (S.isTwistedOperatorLipschitz_rep b))
      (map_add S.rep a b) (by rw [map_add S.twist, map_add S.rep]),
    twistedCommutatorCLM_add]; rfl

/-- Complex scalar homogeneity of `S.twistedCommutator`. -/
@[simp] theorem twistedCommutator_smul {A' : Type*} [NonUnitalNonAssocRing A'] [Module ℂ A']
    [Star A'] (S' : TwistedSpectralTriple A' H) (c : ℂ) (a : A') :
    S'.twistedCommutator (c • a) = c • S'.twistedCommutator a := by
  rw [twistedCommutator_def,
    twistedCommutatorCLM_congr S'.dense_domain _
      ((S'.isTwistedOperatorLipschitz_rep a).smul c)
      (map_smul S'.rep c a) (by rw [map_smul S'.twist, map_smul S'.rep]),
    twistedCommutatorCLM_smul]; rfl

/-- Twisted Leibniz rule (`δ_ρ(ab) = δ_ρ(a) b + ρ(a) δ_ρ(b)`). -/
@[simp] theorem twistedCommutator_mul (a b : A) :
    S.twistedCommutator (a * b) =
      S.twistedCommutator a * S.rep b + S.rep (S.twist a) * S.twistedCommutator b := by
  rw [twistedCommutator_def,
    twistedCommutatorCLM_congr S.dense_domain _
      ((S.isTwistedOperatorLipschitz_rep a).mul (S.isTwistedOperatorLipschitz_rep b))
      (map_mul S.rep a b) (by rw [map_mul S.twist, map_mul S.rep]),
    twistedCommutatorCLM_mul]; rfl

/-- Twisted differential one-forms `Ω¹_D(A, ρ) = span_ℂ {π(a) [D, π(b)]_ρ}`. -/
@[expose] def twistedOneForms {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    (S' : TwistedSpectralTriple A' H) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ {ω : H →L[ℂ] H | ∃ a b : A', ω = S'.rep a * S'.twistedCommutator b}

/-- Generators `π(a) [D, π(b)]_ρ` belong to `S'.twistedOneForms`. -/
theorem rep_mul_twistedCommutator_mem {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A']
    [Star A'] (S' : TwistedSpectralTriple A' H) (a b : A') :
    S'.rep a * S'.twistedCommutator b ∈ S'.twistedOneForms :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- Left `A`-bimodule multiplication `a ⋅ ω := π(ρ(a)) ω` preserves `Ω¹_D(A, ρ)`
(`EqLeftRightTw`). -/
theorem twistedLeft_mul_mem_twistedOneForms {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A']
    [Star A'] (S' : TwistedSpectralTriple A' H) (a : A') {ω : H →L[ℂ] H}
    (hω : ω ∈ S'.twistedOneForms) : S'.rep (S'.twist a) * ω ∈ S'.twistedOneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S'.twistedOneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [mul_smul_comm]; exact S'.twistedOneForms.smul_mem c hu) hω
  rintro _ ⟨x, y, rfl⟩
  rw [← mul_assoc, ← map_mul]
  exact S'.rep_mul_twistedCommutator_mem _ y

/-- Right `A`-bimodule multiplication `ω ⋅ b := ω π(b)` preserves `Ω¹_D(A, ρ)`
(`EqLeftRightTw`). -/
theorem mul_right_mem_twistedOneForms {A' : Type*} [NonUnitalRing A'] [Module ℂ A'] [Star A']
    (S' : TwistedSpectralTriple A' H) (b : A') {ω : H →L[ℂ] H}
    (hω : ω ∈ S'.twistedOneForms) : ω * S'.rep b ∈ S'.twistedOneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [add_mul]; exact S'.twistedOneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact S'.twistedOneForms.smul_mem c hu) hω
  rintro _ ⟨x, y, rfl⟩
  have hid : S'.rep x * S'.twistedCommutator y * S'.rep b =
      S'.rep x * S'.twistedCommutator (y * b) -
        S'.rep (x * S'.twist y) * S'.twistedCommutator b := by
    rw [S'.twistedCommutator_mul y b, map_mul, mul_add]
    simp only [mul_assoc]; abel
  rw [hid]
  exact S'.twistedOneForms.sub_mem (S'.rep_mul_twistedCommutator_mem _ _)
    (S'.rep_mul_twistedCommutator_mem _ _)

/-- Combined twisted `A`-bimodule action `a ⋅ ω ⋅ b := π(ρ(a)) ω π(b)` preserves
`Ω¹_D(A, ρ)` (`EqLeftRightTw`). -/
theorem twistedBimodule_mem_twistedOneForms {A' : Type*} [NonUnitalRing A'] [Module ℂ A']
    [Star A'] (S' : TwistedSpectralTriple A' H) (a b : A') {ω : H →L[ℂ] H}
    (hω : ω ∈ S'.twistedOneForms) :
    S'.rep (S'.twist a) * ω * S'.rep b ∈ S'.twistedOneForms :=
  S'.mul_right_mem_twistedOneForms b (S'.twistedLeft_mul_mem_twistedOneForms a hω)

/-- Finite-dimensional constructor for a twisted spectral triple on domain `⊤`. -/
def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) (ρ ρinv : A →ₙₐ[ℂ] A)
    (hρ1 : ∀ a, ρ (ρinv a) = a) (hρ2 : ∀ a, ρinv (ρ a) = a)
    (hreg : ∀ a, π (ρ (star a)) = star (π (ρinv a))) :
    TwistedSpectralTriple A H where
  rep := π
  dirac := (D₀ : H →ₗ[ℂ] H).toPMap ⊤
  isSelfAdjoint_dirac := LinearPMap.isSelfAdjoint_toPMap_top hD₀
  hasCompactResolvent_dirac :=
    .of_isCompactOperator_resolvent
      (LinearPMap.isSelfAdjoint_toPMap_top hD₀).I_mem_resolventSet
      (isCompactOperator_of_locallyCompactSpace_dom _)
  twist := ρ
  twistSymm := ρinv
  twist_twistSymm := hρ1
  twistSymm_twist := hρ2
  regular_twist := hreg
  isTwistedOperatorLipschitz_rep a :=
    ⟨fun _ ↦ Submodule.mem_top, ‖D₀ * π a - π (ρ a) * D₀‖, norm_nonneg _, fun x ↦ by
      have hsub : ((D₀ : H →ₗ[ℂ] H).toPMap ⊤) ⟨π a (x : H), Submodule.mem_top⟩ -
          π (ρ a) (((D₀ : H →ₗ[ℂ] H).toPMap ⊤) x) = (D₀ * π a - π (ρ a) * D₀) (x : H) := rfl
      rw [hsub]
      exact (D₀ * π a - π (ρ a) * D₀).le_opNorm (x : H)⟩

/-- **Grading structure** on a twisted spectral triple (`Eq 1753`): `D (Γ x) = ε₃ • Γ (D x)`. -/
@[ext] structure EvenStructure (S : TwistedSpectralTriple A H) where
  /-- `ℤ/2`-grading operator `Γ : H →L[ℂ] H`. -/
  grading : H →L[ℂ] H
  /-- Self-adjointness `Γ† = Γ`. -/
  isSelfAdjoint_grading : IsSelfAdjoint grading
  /-- Involution `Γ² = 1`. -/
  grading_mul_grading : grading * grading = 1
  /-- Evenness of `rep`: `Γ` commutes with `π(a)`. -/
  commute_grading_rep (a : A) : Commute grading (S.rep a)
  /-- Domain invariance `Γ(dom D) ⊆ dom D`. -/
  grading_mem_domain (x : S.dirac.domain) : grading x ∈ S.dirac.domain
  /-- Sign `ε₃ = ±1` governing `D Γ = ε₃ Γ D` (`ε₃ = -1` for usual triples). -/
  eps₃ : ℤ
  /-- Sign normalization `ε₃² = 1`. -/
  eps₃_sq : eps₃ ^ 2 = 1
  /-- Graded commutation `D (Γ x) = ε₃ • Γ (D x)` on `dom D`. -/
  dirac_grading (x : S.dirac.domain) :
    S.dirac ⟨grading x, grading_mem_domain x⟩ = eps₃ • grading (S.dirac x)

/-- **Twisted real structure** on `S : TwistedSpectralTriple A H` (`EqDefStructParam`,
`TwFirstorder`), with signs `ε₀, ε₁ ∈ {±1}` and twisted first-order condition
`[[D, a]_ρ, b°]_{ρ°} = 0` where `ρ°(b°) = (ρ⁻¹(b))°`. -/
structure RealStructure (S : TwistedSpectralTriple A H) (ε₀ ε₁ : ℤ) where
  /-- Antiunitary real-structure operator `J : H ≃ₗᵢ⋆[ℂ] H`. -/
  conj : H ≃ₗᵢ⋆[ℂ] H
  /-- Sign normalization `ε₀² = 1`. -/
  eps₀_sq : ε₀ ^ 2 = 1
  /-- Sign normalization `ε₁² = 1`. -/
  eps₁_sq : ε₁ ^ 2 = 1
  /-- `J² = ε₀ I`. -/
  conj_conj (x : H) : conj (conj x) = ε₀ • x
  /-- Domain invariance `J(dom D) ⊆ dom D`. -/
  conj_mem_domain (x : S.dirac.domain) : conj x ∈ S.dirac.domain
  /-- `D J = ε₁ J D` on `dom D`. -/
  dirac_conj (x : S.dirac.domain) :
    S.dirac ⟨conj x, conj_mem_domain x⟩ = ε₁ • conj (S.dirac x)
  /-- Zeroth-order condition: `π(a)` commutes with `b° = J π(b*) J⁻¹`. -/
  commute_rep_oppRep (a b : A) :
    Commute (S.rep a) (TauCeti.SpectralTriple.antiunitaryConjCLM conj (S.rep (star b)))
  /-- Twisted first-order condition `[[D, a]_ρ, b°]_{ρ°} = 0` (`TwFirstorder`). -/
  twisted_firstOrder (a b : A) :
    S.twistedCommutator a *
      TauCeti.SpectralTriple.antiunitaryConjCLM conj (S.rep (star b)) =
    TauCeti.SpectralTriple.antiunitaryConjCLM conj (S.rep (star (S.twistSymm b))) *
      S.twistedCommutator a

namespace RealStructure

variable {S : TwistedSpectralTriple A H} {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁)

/-- Opposite representation `b° := J π(b*) J⁻¹` for a twisted real structure. -/
@[expose] def oppRep (b : A) : H →L[ℂ] H :=
  TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (star b))

/-- Definitional unfolding of `RealStructure.oppRep`. -/
theorem oppRep_def (b : A) :
    R.oppRep b = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (star b)) := rfl

/-- Opposite twist `ρ°(b°) := (ρ⁻¹(b))°` (`Eq 605`). -/
@[expose] def oppTwist (b : A) : H →L[ℂ] H := R.oppRep (S.twistSymm b)

/-- `RealStructure.twisted_firstOrder` restated as `[S.twistedCommutator a, R.oppRep b]_{ρ°} = 0`.
-/
theorem twistedCommutator_oppRep_eq (a b : A) :
    S.twistedCommutator a * R.oppRep b - R.oppTwist b * S.twistedCommutator a = 0 :=
  sub_eq_zero.mpr (R.twisted_firstOrder a b)

/-- Inverse formula `J⁻¹ x = ε₀ • J x`. -/
theorem conj_symm_apply (x : H) : R.conj.symm x = ε₀ • R.conj x :=
  R.conj.symm_apply_eq.mpr <| by rw [map_zsmul, R.conj_conj, smul_smul, ← sq, R.eps₀_sq, one_smul]

/-- `J⁻¹` preserves `S.dirac.domain`. -/
theorem conj_symm_mem_domain (x : S.dirac.domain) : R.conj.symm x ∈ S.dirac.domain := by
  rw [R.conj_symm_apply, ← Int.cast_smul_eq_zsmul ℂ]
  exact S.dirac.domain.smul_mem (ε₀ : ℂ) (R.conj_mem_domain x)

/-- `D (J⁻¹ x) = ε₁ • J⁻¹ (D x)` on `S.dirac.domain`. -/
theorem dirac_conj_symm (x : S.dirac.domain) :
    S.dirac ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ = ε₁ • R.conj.symm (S.dirac x) := by
  rw [show (⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ : S.dirac.domain) =
      (ε₀ : ℂ) • ⟨R.conj x, R.conj_mem_domain x⟩ from
      Subtype.ext (by simp [R.conj_symm_apply, Int.cast_smul_eq_zsmul ℂ]),
    S.dirac.map_smul, R.dirac_conj x, R.conj_symm_apply, Int.cast_smul_eq_zsmul ℂ ε₀, smul_comm]

/-- `R.oppRep b` preserves `S.dirac.domain`. -/
theorem oppRep_mem_domain (b : A) (x : S.dirac.domain) : R.oppRep b x ∈ S.dirac.domain := by
  rw [R.oppRep_def, TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
  exact R.conj_mem_domain ⟨S.rep (star b) (R.conj.symm x),
    S.rep_mem_domain (star b) ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩⟩

end RealStructure

omit [CompleteSpace H] in
/-- **Twisted fluctuation** `D_{A_ρ} := D + A_ρ + ε₁ J A_ρ J⁻¹` (`EqTwFluct`). -/
@[expose] def twistedFluctuation (D : H →ₗ.[ℂ] H) (Aρ : H →L[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (ε₁ : ℤ) : H →ₗ.[ℂ] H :=
  (Aρ + ε₁ • TauCeti.SpectralTriple.antiunitaryConjCLM J Aρ : H →L[ℂ] H).toLinearMap +ᵥ D

omit [CompleteSpace H] in
/-- Definitional unfolding of `twistedFluctuation`. -/
theorem twistedFluctuation_def (D : H →ₗ.[ℂ] H) (Aρ : H →L[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (ε₁ : ℤ) :
    twistedFluctuation D Aρ J ε₁ =
      (Aρ + ε₁ • TauCeti.SpectralTriple.antiunitaryConjCLM J Aρ : H →L[ℂ] H).toLinearMap +ᵥ D :=
  rfl

omit [CompleteSpace H] in
/-- Evaluation of `twistedFluctuation D Aρ J ε₁` on `x : D.domain`. -/
@[simp] theorem twistedFluctuation_apply (D : H →ₗ.[ℂ] H) (Aρ : H →L[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (ε₁ : ℤ) (x : D.domain) :
    twistedFluctuation D Aρ J ε₁ ⟨x.1, x.2⟩ =
      Aρ (x : H) + ε₁ • J (Aρ (J.symm (x : H))) + D x := by
  dsimp only [twistedFluctuation]
  rw [LinearPMap.vadd_apply]
  change (Aρ + ε₁ • TauCeti.SpectralTriple.antiunitaryConjCLM J Aρ) (x : H) + D x = _
  simp [TauCeti.SpectralTriple.antiunitaryConjCLM_apply]

end TwistedSpectralTriple

end TwistedTriples

end Papers.arxiv_2502_18105
