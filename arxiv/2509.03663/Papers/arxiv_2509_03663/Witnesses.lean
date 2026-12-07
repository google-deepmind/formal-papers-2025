module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudi Brits, Muhammad Hassen, Cheick Toure,
   "The Multiplicative Kowalski-Slodkowski Theorem for Hermitian Algebras", arXiv:2509.03663,
   https://arxiv.org/abs/2509.03663v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2509_03663.MainTheorem

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2509.03663v2`)

This module provides concrete intended-domain non-vacuity witnesses for the multiplicative
Kowalski–Słodkowski theorems formalized in `Papers/arxiv_2509_03663/MainTheorem.lean`:

* `Papers.arxiv_2509_03663.cstarMatrix_prod_noncomm_witness`: noncommutative unital `C⋆`-algebra
  witness on `CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ`.
* `Papers.arxiv_2509_03663.matrix_prod_noncomm_cstar_witness`: noncommutative unital `C⋆`-algebra
  witness on `Matrix (Fin 2) (Fin 2) ℂ × ℂ` equipped with the `L²`-operator `C⋆`-norm.
* `Papers.arxiv_2509_03663.trivSqZeroExt_nonSemisimple_hermitian_witness`: non-semisimple unital
  Hermitian Banach `⋆`-algebra witness on `TrivSqZeroExt ℂ ℂ`.
* `Papers.arxiv_2509_03663.noncomm_nonSemisimple_hermitian_witness`: noncommutative,
  non-semisimple, non-`C⋆` unital complex Hermitian Banach `⋆`-algebra witness on
  `CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ`, jointly realizing Theorem 3.8 and
  Corollary 3.9.

## Main declarations

* `Papers.arxiv_2509_03663.cstarMatrix_prod_noncomm_witness`
* `Papers.arxiv_2509_03663.matrix_prod_noncomm_cstar_witness`
* `Papers.arxiv_2509_03663.trivSqZeroExt_nonSemisimple_hermitian_witness`
* `Papers.arxiv_2509_03663.noncomm_nonSemisimple_hermitian_witness`

## Source correspondence

* `Hermitian_star_Kowalski-Slodkowski.tex`:
  - Section 1 (, lines 122–124) and Section 3 (,
    , lines 267–285): concrete intended-domain non-vacuity witnesses on
    noncommutative `C⋆`-algebras, non-semisimple Hermitian Banach `⋆`-algebras, and noncommutative
    non-semisimple non-`C⋆` Hermitian Banach `⋆`-algebras.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03663

open StarAlgebra

private lemma matrix_fin2_not_comm :
    ¬ Std.Commutative ((· * ·) : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → _) := by
  intro ⟨hcomm⟩
  have h := congrFun (congrFun (hcomm (Matrix.single 0 1 1) (Matrix.single 1 0 1)) 0) 0
  simp at h

private lemma trivSqZeroExt_isHermitianStarAlgebra :
    IsHermitianStarAlgebra (TrivSqZeroExt ℂ ℂ) := by
  refine ⟨fun {h} hh z hz ↦ ?_⟩
  rw [spectrum.mem_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] at hz
  have hfst : (algebraMap ℂ (TrivSqZeroExt ℂ ℂ) z - h).fst = z - h.fst := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hfst, isUnit_iff_ne_zero, not_not, sub_eq_zero] at hz
  subst hz
  have him := congrArg Complex.im (by rw [← TrivSqZeroExt.fst_star, hh.star_eq] : star h.fst = _)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Noncommutative `C⋆`-algebra non-vacuity witness on `CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ`:
multiplication is noncommutative, while both `Prod.snd` and `-Prod.snd` are continuous and
spectrally multiplicative and realize the two distinct disjuncts `IsCharacter φ` and
`IsCharacter (-φ)` (with `¬ IsCharacter (-Prod.snd)`). -/
theorem cstarMatrix_prod_noncomm_witness :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ
    ¬ Std.Commutative ((· * ·) : A → A → A) ∧
      Continuous (Prod.snd : A → ℂ) ∧
      IsSpectrallyMultiplicative (Prod.snd : A → ℂ) ∧
      IsCharacter (Prod.snd : A → ℂ) ∧
      Continuous (-Prod.snd : A → ℂ) ∧
      IsSpectrallyMultiplicative (-Prod.snd : A → ℂ) ∧
      ¬ IsCharacter (-Prod.snd : A → ℂ) ∧
      IsCharacter (-(-Prod.snd : A → ℂ)) := by
  intro A
  have hnot_comm : ¬ Std.Commutative ((· * ·) : A → A → A) := fun ⟨hcomm⟩ ↦
    matrix_fin2_not_comm ⟨fun M N ↦ by
      let e := CStarMatrix.ofMatrixRingEquiv (n := Fin 2) (A := ℂ)
      have hp : e M * e N = e N * e M := congrArg Prod.fst (hcomm (e M, 0) (e N, 0))
      exact e.injective (by rw [map_mul, map_mul]; exact hp)⟩
  have hχ : IsCharacter (Prod.snd : A → ℂ) :=
    isCharacter_coe_algHom (AlgHom.snd ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ)
  have hnot_neg : ¬ IsCharacter (-Prod.snd : A → ℂ) := fun hneg ↦ by
    have h1 := hneg.map_one; norm_num [Pi.neg_apply] at h1
  refine ⟨hnot_comm, continuous_snd, hχ.isSpectrallyMultiplicative, hχ, continuous_snd.neg,
    isSpectrallyMultiplicative_neg hχ.isSpectrallyMultiplicative, hnot_neg, ?_⟩
  simpa only [neg_neg] using hχ

/-- Noncommutative `C⋆`-algebra non-vacuity witness directly on `Matrix (Fin 2) (Fin 2) ℂ × ℂ`
equipped with the `L²`-operator `C⋆`-norm. -/
theorem matrix_prod_noncomm_cstar_witness :
    ∃ (_ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ × ℂ))
      (_ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ × ℂ))
      (_ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ × ℂ))
      (_ : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ × ℂ)),
      ¬ Std.Commutative ((· * ·) :
          (Matrix (Fin 2) (Fin 2) ℂ × ℂ) → (Matrix (Fin 2) (Fin 2) ℂ × ℂ) → _) ∧
        IsSpectrallyMultiplicative (Prod.snd : Matrix (Fin 2) (Fin 2) ℂ × ℂ → ℂ) ∧
        IsCharacter (Prod.snd : Matrix (Fin 2) (Fin 2) ℂ × ℂ → ℂ) ∧
        IsSpectrallyMultiplicative (-Prod.snd : Matrix (Fin 2) (Fin 2) ℂ × ℂ → ℂ) ∧
        ¬ IsCharacter (-Prod.snd : Matrix (Fin 2) (Fin 2) ℂ × ℂ → ℂ) := by
  open scoped Matrix.Norms.L2Operator in
  have hχ : IsCharacter (Prod.snd : Matrix (Fin 2) (Fin 2) ℂ × ℂ → ℂ) :=
    isCharacter_coe_algHom (AlgHom.snd ℂ (Matrix (Fin 2) (Fin 2) ℂ) ℂ)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun ⟨hcomm⟩ ↦ matrix_fin2_not_comm ⟨fun M N ↦ congrArg Prod.fst (hcomm (M, 0) (N, 0))⟩,
    hχ.isSpectrallyMultiplicative, hχ,
    isSpectrallyMultiplicative_neg hχ.isSpectrallyMultiplicative, fun hneg ↦ ?_⟩
  have h1 := hneg.map_one; norm_num [Pi.neg_apply] at h1

/-- Non-semisimple Hermitian Banach `⋆`-algebra non-vacuity witness on `TrivSqZeroExt ℂ ℂ`:
`TrivSqZeroExt ℂ ℂ` is a unital Hermitian Banach `⋆`-algebra with nontrivial Jacobson radical
`Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥` on which the multiplicative Kowalski–Słodkowski
characterization holds non-vacuously. -/
theorem trivSqZeroExt_nonSemisimple_hermitian_witness :
    IsHermitianStarAlgebra (TrivSqZeroExt ℂ ℂ) ∧
      Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥ ∧
      Continuous (TrivSqZeroExt.fst : TrivSqZeroExt ℂ ℂ → ℂ) ∧
      IsSpectrallyMultiplicative (TrivSqZeroExt.fst : TrivSqZeroExt ℂ ℂ → ℂ) ∧
      IsCharacter (TrivSqZeroExt.fst : TrivSqZeroExt ℂ ℂ → ℂ) ∧
      ∀ φ : TrivSqZeroExt ℂ ℂ → ℂ,
        Continuous φ → IsSpectrallyMultiplicative φ →
          IsCharacter φ ∨ IsCharacter (-φ) := by
  have hherm := trivSqZeroExt_isHermitianStarAlgebra
  have hjac : Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥ := fun hbot ↦ by
    let e : TrivSqZeroExt ℂ ℂ := TrivSqZeroExt.inr 1
    have he_mem : e ∈ Ring.jacobson (TrivSqZeroExt ℂ ℂ) := by
      rw [Ring.mem_jacobson_iff]
      intro y; rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; simp [e]
    rw [hbot, Ideal.mem_bot] at he_mem
    have hsnd := congrArg TrivSqZeroExt.snd he_mem
    simp [e] at hsnd
  have hχ : IsCharacter (TrivSqZeroExt.fst : TrivSqZeroExt ℂ ℂ → ℂ) :=
    isCharacter_coe_algHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
  exact ⟨hherm, hjac, hχ.continuous, hχ.isSpectrallyMultiplicative, hχ,
    fun φ hcont hφ ↦ isCharacter_or_isCharacter_neg hcont hφ⟩

section NoncommNonSemisimple

open scoped ComplexOrder

private lemma cstarMatrix_prod_tsze_not_comm :
    ¬ Std.Commutative
        ((· * ·) : (CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ) →
          (CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ) → _) := by
  intro ⟨hcomm⟩
  refine matrix_fin2_not_comm ⟨fun M N ↦ ?_⟩
  let e := CStarMatrix.ofMatrixRingEquiv (n := Fin 2) (A := ℂ)
  have hp : e M * e N = e N * e M := congrArg Prod.fst (hcomm (e M, 0) (e N, 0))
  exact e.injective (by rw [map_mul, map_mul]; exact hp)

private lemma cstarMatrix_prod_tsze_jacobson_ne_bot :
    Ring.jacobson (CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ) ≠ ⊥ := by
  intro hbot
  let A := CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ
  let e : A := ((0 : CStarMatrix (Fin 2) (Fin 2) ℂ), TrivSqZeroExt.inr (1 : ℂ))
  have he_mem : e ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    refine ⟨((1 : CStarMatrix (Fin 2) (Fin 2) ℂ), 1 - TrivSqZeroExt.inr y.2.fst), ?_⟩
    rw [Ideal.mem_bot]
    dsimp only [A, e]
    refine Prod.ext ?_ (TrivSqZeroExt.ext ?_ ?_)
    · simp
    · simp
    · simp
  rw [hbot, Ideal.mem_bot] at he_mem
  have hsnd := congrArg (fun a : A ↦ a.2.snd) he_mem
  simp [e] at hsnd

private lemma cstarMatrix_prod_tsze_not_cstarRing :
    ¬ CStarRing (CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ) := by
  intro hcs
  let A := CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ
  let x : A := ((0 : CStarMatrix (Fin 2) (Fin 2) ℂ), TrivSqZeroExt.inr (1 : ℂ))
  have hnorm_sq : ‖star x * x‖ = ‖x‖ * ‖x‖ := @CStarRing.norm_star_mul_self A _ _ hcs x
  have hx_norm : ‖x‖ = 1 := by
    rw [Prod.norm_def]
    simp [x]
  have hmul_zero : star x * x = 0 := by
    refine Prod.ext ?_ (TrivSqZeroExt.ext ?_ ?_)
    · rw [Prod.fst_mul, Prod.fst_star]
      simp [x]
    · rw [Prod.snd_mul, Prod.snd_star, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_star]
      simp [x]
    · rw [Prod.snd_mul, Prod.snd_star, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_star]
      simp [x]
  rw [hmul_zero, norm_zero, hx_norm, mul_one] at hnorm_sq
  exact zero_ne_one hnorm_sq

/-- Noncommutative, non-semisimple, non-`C⋆` unital complex Hermitian Banach `⋆`-algebra witness
on `CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ`, jointly realizing Theorem 3.8 and
Corollary 3.9. -/
theorem noncomm_nonSemisimple_hermitian_witness :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ
    let φ : A → ℂ := fun x ↦ x.2.fst
    IsHermitianStarAlgebra A ∧
      ¬ Std.Commutative ((· * ·) : A → A → A) ∧
      Ring.jacobson A ≠ ⊥ ∧
      ¬ CStarRing A ∧
      Continuous φ ∧
      IsSpectrallyMultiplicative φ ∧
      IsCharacter φ ∧
      ¬ IsCharacter (-φ) ∧
      ∀ ψ : A → ℂ,
        Continuous ψ → IsSpectrallyMultiplicative ψ →
          IsCharacter ψ ∨ IsCharacter (-ψ) := by
  intro A φ
  let _ : IsHermitianStarAlgebra (TrivSqZeroExt ℂ ℂ) := trivSqZeroExt_isHermitianStarAlgebra
  have hherm : IsHermitianStarAlgebra A := inferInstance
  let χ : A →ₐ[ℂ] ℂ :=
    (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (AlgHom.snd ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) _)
  have hχ : IsCharacter φ := isCharacter_coe_algHom χ
  have hnot_neg : ¬ IsCharacter (-φ) := fun hneg ↦ by
    have h1 := hneg.map_one
    norm_num [Pi.neg_apply, φ] at h1
  exact ⟨hherm, cstarMatrix_prod_tsze_not_comm, cstarMatrix_prod_tsze_jacobson_ne_bot,
    cstarMatrix_prod_tsze_not_cstarRing, hχ.continuous, hχ.isSpectrallyMultiplicative, hχ,
    hnot_neg, fun ψ hcont hψ ↦ isCharacter_or_isCharacter_neg hcont hψ⟩

end NoncommNonSemisimple

end Papers.arxiv_2509_03663
