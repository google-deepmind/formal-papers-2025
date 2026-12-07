module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.CharP.ArtinSchreier
public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant
public import PaperLib.LinearAlgebra.CliffordAlgebra.ArfDickson
public import PaperLib.LinearAlgebra.CliffordAlgebra.EvenCentralizer
public import Papers.arxiv_2503_01721.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Classification of Quadratic Forms over Finite Fields

This module formalizes Section 2.1 (Theorem 2.1 and Remark 2.2) of Nico Lorenz and Marc Christian
Zimmermann, *Diameter and Girth of Representation Graphs of Quadratic Forms*
(`arXiv:2503.01721v1`):

- **Iterated hyperbolic forms `iteratedHyperbolic F k`**: orthogonal sums `k × ℍ` of `k`
  copies of `hyperbolicPlane₂ F`, polar-nondegenerate in arbitrary characteristic.
- **Theorem 2.1 (`main.tex:186–205`)**: complete isometry classification of
  polar-nondegenerate quadratic forms over finite fields `F`:
  1. When `char(F) ≠ 2` (`[Invertible (2 : F)]`), `|Fˣ / (Fˣ)²| = 2`, and for a nonsquare `λ : F`,
     any polar-nondegenerate form of dimension `n ≥ 1` is equivalent to `k × ℍ ⊥ ⟨1⟩` or
     `k × ℍ ⊥ ⟨λ⟩` for `n = 2k + 1`, and `k × ℍ` or `(k - 1) × ℍ ⊥ ⟨1, -λ⟩` for `n = 2k`.
  2. When `char(F) = 2` (`[CharP F 2]`), `[F : ℘(F)] = 2` for the Artin–Schreier map
     `℘(x) = x² + x`; no polar-nondegenerate form has odd dimension, and for `n = 2k` (`k ≥ 1`)
     every polar-nondegenerate form is equivalent to `k × ℍ` or `(k - 1) × ℍ ⊥ [1, λ]` with
     `λ ∉ ℘(F)`, separated by `QuadraticForm.arfInvariant`.
- **Remark 2.2 (`main.tex:213–223`)**: determination of isometry class by dimension and
  discriminant (`char(F) ≠ 2`) or Arf invariant (`char(F) = 2`), universality in dimension `≥ 2`,
  binary dichotomy (hyperbolic vs. anisotropic), and roundness (`QuadraticMap.IsRound`) in
  positive even dimension.

## Main declarations

* `iteratedHyperbolic`, `iteratedHyperbolic_def`, `isNondegeneratePolar_iteratedHyperbolic`,
  `iteratedHyperbolicSuccEquiv`, `equivalent_iteratedHyperbolic_succ`, `smul_prod_apply`,
  `mem_similarityFactorGroup_prod`, `mem_similarityFactorGroup_iteratedHyperbolic`: iterated
  hyperbolic spaces `k × ℍ` and similarity factors in arbitrary characteristic.
* `oddModelOne`, `oddModelLam`, `evenModelHyp`, `evenModelAniso`, `evenModelCharTwoAniso`:
  canonical finite-field models.
* `discr_formClass_hyperbolicPlane₂`, `discr_formClass_iteratedHyperbolic`,
  `classification_finite_odd_dim_of_invertible_two`,
  `classification_finite_even_dim_of_invertible_two`: Theorem 2.1(1).
* `even_finrank_of_nondegeneratePolar_of_charTwo`, `index_artinSchreierHom_eq_two_of_charTwo`,
  `arfInvariant_binaryQuadForm`, `arfInvariant_hyperbolicPlane₂`,
  `arfInvariant_iteratedHyperbolic`, `classification_finite_even_dim_of_charTwo`,
  `equivalent_iff_finrank_eq_and_arfInvariant_eq_of_finite_charTwo`: Theorem 2.1(2) and Remark
  2.2(1) in characteristic `2`.
* `unitRepSet_eq_compl_zero_of_finrank_ge_two`, `binary_dichotomy_and_isRound_of_finite`,
  `isRound_of_even_finrank_of_finite`: Remark 2.2(2)–(4).

## Source correspondence

Corresponds to `main.tex` (Section 2, `arXiv:2503.01721v1`):
* Theorem 2.1 (`main.tex:186–205`): `classification_finite_odd_dim_of_invertible_two`,
  `classification_finite_even_dim_of_invertible_two`,
  `even_finrank_of_nondegeneratePolar_of_charTwo`, `index_artinSchreierHom_eq_two_of_charTwo`,
  `classification_finite_even_dim_of_charTwo`.
* Remark 2.2 (`main.tex:213–223`):
  `equivalent_iff_finrank_eq_and_arfInvariant_eq_of_finite_charTwo`,
  `unitRepSet_eq_compl_zero_of_finrank_ge_two`, `binary_dichotomy_and_isRound_of_finite`,
  `isRound_of_even_finrank_of_finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_01721

open QuadraticMap

section IteratedHyperbolic

/-- The `k`-fold orthogonal sum `k × ℍ` of the hyperbolic plane `hyperbolicPlane₂ F` on
`Fin k → (Fin 2 → F)`, defined in arbitrary characteristic. -/
@[expose, nolint defsWithUnderscore] def iteratedHyperbolic (F : Type*) [Field F] (k : ℕ) :
    QuadraticForm F (Fin k → (Fin 2 → F)) :=
  QuadraticMap.pi fun _ : Fin k ↦ hyperbolicPlane₂ F

/-- Definitional unfolding of `iteratedHyperbolic`. -/
lemma iteratedHyperbolic_def (F : Type*) [Field F] (k : ℕ) :
    iteratedHyperbolic F k = QuadraticMap.pi fun _ : Fin k ↦ hyperbolicPlane₂ F := rfl

@[simp, grind =]
theorem iteratedHyperbolic_apply {F : Type*} [Field F] (k : ℕ) (x : Fin k → (Fin 2 → F)) :
    iteratedHyperbolic F k x = ∑ i : Fin k, x i 0 * x i 1 := by
  simp [iteratedHyperbolic_def, QuadraticMap.pi_apply]

@[simp, grind =]
theorem polar_iteratedHyperbolic {F : Type*} [Field F] (k : ℕ)
    (x y : Fin k → (Fin 2 → F)) :
    QuadraticMap.polar (iteratedHyperbolic F k) x y =
      ∑ i : Fin k, (x i 0 * y i 1 + x i 1 * y i 0) := by
  simp only [QuadraticMap.polar, iteratedHyperbolic_apply, Pi.add_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `iteratedHyperbolic F k` is polar-nondegenerate in every characteristic. -/
theorem isNondegeneratePolar_iteratedHyperbolic (F : Type*) [Field F] (k : ℕ) :
    IsNondegeneratePolar (iteratedHyperbolic F k) := by
  rw [isNondegeneratePolar_iff]
  intro x hx
  ext i j
  fin_cases j
  · have hi := hx (Pi.single i ![0, 1])
    simp only [polar_iteratedHyperbolic, Pi.single_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro b _ hb
      simp [hb]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  · have hi := hx (Pi.single i ![1, 0])
    simp only [polar_iteratedHyperbolic, Pi.single_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro b _ hb
      simp [hb]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem

/-- Splitting `iteratedHyperbolic F (k + 1)` as
`(hyperbolicPlane₂ F).prod (iteratedHyperbolic F k)`. -/
@[nolint defsWithUnderscore]
def iteratedHyperbolicSuccEquiv (F : Type*) [Field F] (k : ℕ) :
    (iteratedHyperbolic F (k + 1)).IsometryEquiv
      ((hyperbolicPlane₂ F).prod (iteratedHyperbolic F k)) where
  toLinearEquiv :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun _ ↦ rfl }
  map_app' x := by
    simp [iteratedHyperbolic_apply, QuadraticMap.prod_apply, Fin.sum_univ_succ, Fin.tail]

/-- `iteratedHyperbolic F (k + 1)` is equivalent to
`(hyperbolicPlane₂ F).prod (iteratedHyperbolic F k)`. -/
theorem equivalent_iteratedHyperbolic_succ (F : Type*) [Field F] (k : ℕ) :
    (iteratedHyperbolic F (k + 1)).Equivalent
      ((hyperbolicPlane₂ F).prod (iteratedHyperbolic F k)) :=
  ⟨iteratedHyperbolicSuccEquiv F k⟩

/-- Equivalence congruence for `QuadraticMap.prod`. -/
theorem Equivalent.prod {F V₁ V₂ W₁ W₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂]
    {q₁ : QuadraticForm F V₁} {q₁' : QuadraticForm F W₁}
    {q₂ : QuadraticForm F V₂} {q₂' : QuadraticForm F W₂}
    (h₁ : q₁.Equivalent q₁') (h₂ : q₂.Equivalent q₂') :
    (q₁.prod q₂).Equivalent (q₁'.prod q₂') :=
  let ⟨e₁⟩ := h₁
  let ⟨e₂⟩ := h₂
  ⟨e₁.prod e₂⟩

/-- Polar-nondegeneracy of a direct product `q₁.prod q₂`. -/
theorem isNondegeneratePolar_prod {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {q₁ : QuadraticForm F V₁} {q₂ : QuadraticForm F V₂}
    (h₁ : IsNondegeneratePolar q₁) (h₂ : IsNondegeneratePolar q₂) :
    IsNondegeneratePolar (q₁.prod q₂) := by
  rw [isNondegeneratePolar_iff] at h₁ h₂ ⊢
  rintro ⟨x₁, x₂⟩ hx
  ext
  · exact h₁ x₁ fun y₁ ↦ by simpa [QuadraticMap.polar_prod] using hx (y₁, 0)
  · exact h₂ x₂ fun y₂ ↦ by simpa [QuadraticMap.polar_prod] using hx (0, y₂)

/-- Polar-nondegeneracy of `weightedSumSquares F ![a]` when `2 * a ≠ 0`. -/
theorem isNondegeneratePolar_weightedSumSquares_one {F : Type*} [Field F] {a : F}
    (ha : 2 * a ≠ 0) :
    IsNondegeneratePolar (QuadraticMap.weightedSumSquares F ![a]) := by
  rw [isNondegeneratePolar_iff]
  intro x hx
  have h0 := hx ![1]
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
    Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul] at h0
  have hmul : (2 * a) * x 0 = 0 := by linear_combination h0
  ext i
  fin_cases i
  exact (mul_eq_zero.mp hmul).resolve_left ha

/-- Polar-nondegeneracy of `weightedSumSquares F ![a, b]` when `2 * a ≠ 0` and `2 * b ≠ 0`. -/
theorem isNondegeneratePolar_weightedSumSquares_two {F : Type*} [Field F] {a b : F}
    (ha : 2 * a ≠ 0) (hb : 2 * b ≠ 0) :
    IsNondegeneratePolar (QuadraticMap.weightedSumSquares F ![a, b]) := by
  rw [isNondegeneratePolar_iff]
  intro x hx
  have h0 := hx ![1, 0]
  have h1 := hx ![0, 1]
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two,
    Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
  have hm0 : (2 * a) * x 0 = 0 := by linear_combination h0
  have hm1 : (2 * b) * x 1 = 0 := by linear_combination h1
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hm0).resolve_left ha
  · exact (mul_eq_zero.mp hm1).resolve_left hb

/-- Scalar multiplication distributes over `QuadraticMap.prod`. -/
theorem smul_prod_apply {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] (c : F) (q₁ : QuadraticForm F V₁)
    (q₂ : QuadraticForm F V₂) (p : V₁ × V₂) :
    (c • (q₁.prod q₂)) p = ((c • q₁).prod (c • q₂)) p := by
  simp [QuadraticMap.prod_apply]

/-- Similarity factors are preserved under `QuadraticMap.prod`. -/
theorem mem_similarityFactorGroup_prod {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {q₁ : QuadraticForm F V₁} {q₂ : QuadraticForm F V₂}
    {u : Fˣ} (h₁ : u ∈ q₁.similarityFactorGroup) (h₂ : u ∈ q₂.similarityFactorGroup) :
    u ∈ (q₁.prod q₂).similarityFactorGroup := by
  rw [QuadraticMap.mem_similarityFactorGroup_iff] at h₁ h₂ ⊢
  have heq : ((u : F) • (q₁.prod q₂)).Equivalent (((u : F) • q₁).prod ((u : F) • q₂)) :=
    ⟨{ toLinearEquiv := LinearEquiv.refl F (V₁ × V₂)
       map_app' := fun p ↦ (smul_prod_apply (u : F) q₁ q₂ p).symm }⟩
  exact heq.trans (Equivalent.prod h₁ h₂)

/-- Every unit `u : Fˣ` belongs to `(iteratedHyperbolic F k).similarityFactorGroup`. -/
theorem mem_similarityFactorGroup_iteratedHyperbolic (F : Type*) [Field F] (k : ℕ) (u : Fˣ) :
    u ∈ (iteratedHyperbolic F k).similarityFactorGroup := by
  induction k with
  | zero =>
    rw [QuadraticMap.mem_similarityFactorGroup_iff]
    refine ⟨{ toLinearEquiv := LinearEquiv.refl F _, map_app' := fun _ ↦ by simp }⟩
  | succ k ih =>
    have h1 := equivalent_iteratedHyperbolic_succ F k
    rw [h1.similarityFactorGroup_eq]
    exact mem_similarityFactorGroup_prod (mem_similarityFactorGroup_hyperbolicPlane₂ F u) ih

/-- Canonical odd-dimensional split model `k × ℍ ⊥ ⟨1⟩` over `F`. -/
@[expose, nolint defsWithUnderscore] def oddModelOne (F : Type*) [Field F] (k : ℕ) :
    QuadraticForm F ((Fin k → (Fin 2 → F)) × (Fin 1 → F)) :=
  (iteratedHyperbolic F k).prod (QuadraticMap.weightedSumSquares F ![(1 : F)])

/-- Definitional unfolding of `oddModelOne`. -/
lemma oddModelOne_def (F : Type*) [Field F] (k : ℕ) :
    oddModelOne F k =
      (iteratedHyperbolic F k).prod (QuadraticMap.weightedSumSquares F ![(1 : F)]) := rfl

/-- Canonical odd-dimensional twisted model `k × ℍ ⊥ ⟨lam⟩` over `F`. -/
@[expose, nolint defsWithUnderscore] def oddModelLam (F : Type*) [Field F] (k : ℕ) (lam : F) :
    QuadraticForm F ((Fin k → (Fin 2 → F)) × (Fin 1 → F)) :=
  (iteratedHyperbolic F k).prod (QuadraticMap.weightedSumSquares F ![lam])

/-- Definitional unfolding of `oddModelLam`. -/
lemma oddModelLam_def (F : Type*) [Field F] (k : ℕ) (lam : F) :
    oddModelLam F k lam =
      (iteratedHyperbolic F k).prod (QuadraticMap.weightedSumSquares F ![lam]) := rfl

/-- Canonical even-dimensional split model `k × ℍ` over `F`. -/
@[expose, nolint defsWithUnderscore] def evenModelHyp (F : Type*) [Field F] (k : ℕ) :
    QuadraticForm F (Fin k → (Fin 2 → F)) :=
  iteratedHyperbolic F k

/-- Definitional unfolding of `evenModelHyp`. -/
lemma evenModelHyp_def (F : Type*) [Field F] (k : ℕ) :
    evenModelHyp F k = iteratedHyperbolic F k := rfl

/-- Canonical even-dimensional anisotropic-tail model `(k - 1) × ℍ ⊥ ⟨1, -lam⟩` over `F`. -/
@[expose, nolint defsWithUnderscore]
def evenModelAniso (F : Type*) [Field F] (k : ℕ) (lam : F) :
    QuadraticForm F ((Fin (k - 1) → (Fin 2 → F)) × (Fin 2 → F)) :=
  (iteratedHyperbolic F (k - 1)).prod (QuadraticMap.weightedSumSquares F ![(1 : F), -lam])

/-- Definitional unfolding of `evenModelAniso`. -/
lemma evenModelAniso_def (F : Type*) [Field F] (k : ℕ) (lam : F) :
    evenModelAniso F k lam =
      (iteratedHyperbolic F (k - 1)).prod
        (QuadraticMap.weightedSumSquares F ![(1 : F), -lam]) := rfl

/-- Canonical characteristic-`2` non-hyperbolic even-dimensional model `(k - 1) × ℍ ⊥ [1, lam]`
over `F`. -/
@[expose, nolint defsWithUnderscore]
def evenModelCharTwoAniso (F : Type*) [Field F] (k : ℕ) (lam : F) :
    QuadraticForm F ((Fin (k - 1) → (Fin 2 → F)) × (Fin 2 → F)) :=
  (iteratedHyperbolic F (k - 1)).prod (binaryQuadForm (1 : F) lam)

/-- Definitional unfolding of `evenModelCharTwoAniso`. -/
lemma evenModelCharTwoAniso_def (F : Type*) [Field F] (k : ℕ) (lam : F) :
    evenModelCharTwoAniso F k lam =
      (iteratedHyperbolic F (k - 1)).prod (binaryQuadForm (1 : F) lam) := rfl

end IteratedHyperbolic

section FiniteOddClassification

/-- The discriminant of `hyperbolicPlane₂ F` in `TauCeti.SquareClassGroup F` is `[-1]`. -/
theorem discr_formClass_hyperbolicPlane₂ (F : Type*) [Field F] [Invertible (2 : F)]
    (h : (hyperbolicPlane₂ F).Nondegenerate) :
    TauCeti.RegularFormClass.discr (TauCeti.formClass (hyperbolicPlane₂ F) h) =
      TauCeti.squareClass (-1 : Fˣ) := by
  have hfc : TauCeti.formClass (hyperbolicPlane₂ F) h =
      TauCeti.formClass (TauCeti.hyperbolicPlane F) TauCeti.nondegenerate_hyperbolicPlane :=
    (TauCeti.formClass_eq_iff _ h _ _).mpr (equivalent_hyperbolicPlane₂_tauCeti F)
  rw [hfc, TauCeti.formClass_hyperbolicPlane, TauCeti.RegularFormClass.discr_hyperbolicClass]

/-- The discriminant of `iteratedHyperbolic F k` in `TauCeti.SquareClassGroup F` is `k • [-1]`. -/
theorem discr_formClass_iteratedHyperbolic (F : Type*) [Field F] [Invertible (2 : F)] (k : ℕ)
    (h : (iteratedHyperbolic F k).Nondegenerate) :
    TauCeti.RegularFormClass.discr (TauCeti.formClass (iteratedHyperbolic F k) h) =
      k • TauCeti.squareClass (-1 : Fˣ) := by
  induction k with
  | zero =>
    have h0 : (iteratedHyperbolic F 0).Equivalent
        (QuadraticMap.weightedSumSquares F (fun i : Fin 0 ↦ ((Fin.elim0 i : Fˣ) : F))) :=
      ⟨{ toLinearEquiv :=
          { toFun := fun _ i ↦ Fin.elim0 i
            invFun := fun _ i ↦ Fin.elim0 i
            map_add' := fun _ _ ↦ by ext i; exact Fin.elim0 i
            map_smul' := fun _ _ ↦ by ext i; exact Fin.elim0 i
            left_inv := fun _ ↦ by ext i; exact Fin.elim0 i
            right_inv := fun _ ↦ by ext i; exact Fin.elim0 i }
         map_app' := fun _ ↦ by simp }⟩
    have hnd0 : (QuadraticMap.weightedSumSquares F
        (fun i : Fin 0 ↦ ((Fin.elim0 i : Fˣ) : F))).Nondegenerate :=
      isNondegeneratePolar_iff_nondegenerate.mp (by
        rw [isNondegeneratePolar_iff]
        intro x _; ext i; exact Fin.elim0 i)
    have hfc := (TauCeti.formClass_eq_iff _ h _ hnd0).mpr h0
    rw [hfc, TauCeti.discr_formClass_weightedSumSquares]
    simp
  | succ k ih =>
    have hH : (hyperbolicPlane₂ F).Nondegenerate :=
      isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_hyperbolicPlane₂ F)
    have hk : (iteratedHyperbolic F k).Nondegenerate :=
      isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_iteratedHyperbolic F k)
    have hfc : TauCeti.formClass (iteratedHyperbolic F (k + 1)) h =
        TauCeti.formClass ((hyperbolicPlane₂ F).prod (iteratedHyperbolic F k)) (hH.prod hk) :=
      (TauCeti.formClass_eq_iff _ h _ _).mpr (equivalent_iteratedHyperbolic_succ F k)
    rw [hfc, TauCeti.formClass_prod _ hH _ hk, TauCeti.RegularFormClass.discr_add,
      discr_formClass_hyperbolicPlane₂ F hH, ih hk, succ_nsmul, add_comm]

/-- The discriminant of the `1`-dimensional form `⟨a⟩` (`a ≠ 0`) in `TauCeti.SquareClassGroup F`
is `[a]`. -/
theorem discr_formClass_weightedSumSquares_one {F : Type*} [Field F] [Invertible (2 : F)]
    {a : F} (ha : a ≠ 0) (h : (QuadraticMap.weightedSumSquares F ![a]).Nondegenerate) :
    TauCeti.RegularFormClass.discr (TauCeti.formClass _ h) =
      TauCeti.squareClass (Units.mk0 a ha) := by
  have heq : (fun i : Fin 1 ↦ ((![Units.mk0 a ha] i : Fˣ) : F)) = ![a] := by
    ext i; fin_cases i; rfl
  have h' : (QuadraticMap.weightedSumSquares F
      (fun i : Fin 1 ↦ ((![Units.mk0 a ha] i : Fˣ) : F))).Nondegenerate := heq ▸ h
  have hfc : TauCeti.formClass (QuadraticMap.weightedSumSquares F ![a]) h =
      TauCeti.formClass (QuadraticMap.weightedSumSquares F
        (fun i : Fin 1 ↦ ((![Units.mk0 a ha] i : Fˣ) : F))) h' := by
    refine (TauCeti.formClass_eq_iff _ h _ h').mpr ?_
    rw [heq]
    exact QuadraticMap.Equivalent.refl _
  rw [hfc, TauCeti.discr_formClass_weightedSumSquares]
  simp

private lemma discr_formClass_weightedSumSquares_two {F : Type*} [Field F] [Invertible (2 : F)]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (QuadraticMap.weightedSumSquares F ![a, b]).Nondegenerate) :
    TauCeti.RegularFormClass.discr (TauCeti.formClass _ h) =
      TauCeti.squareClass (Units.mk0 a ha * Units.mk0 b hb) := by
  have heq : (fun i : Fin 2 ↦ ((![Units.mk0 a ha, Units.mk0 b hb] i : Fˣ) : F)) = ![a, b] := by
    ext i; fin_cases i <;> rfl
  have h' : (QuadraticMap.weightedSumSquares F
      (fun i : Fin 2 ↦ ((![Units.mk0 a ha, Units.mk0 b hb] i : Fˣ) : F))).Nondegenerate := heq ▸ h
  have hfc : TauCeti.formClass (QuadraticMap.weightedSumSquares F ![a, b]) h =
      TauCeti.formClass (QuadraticMap.weightedSumSquares F
        (fun i : Fin 2 ↦ ((![Units.mk0 a ha, Units.mk0 b hb] i : Fˣ) : F))) h' := by
    refine (TauCeti.formClass_eq_iff _ h _ h').mpr ?_
    rw [heq]
    exact QuadraticMap.Equivalent.refl _
  rw [hfc, TauCeti.discr_formClass_weightedSumSquares, Fin.prod_univ_two]
  simp

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma squareClass_eq_zero_or_eq_of_not_isSquare_finite
    [Invertible (2 : F)] {u : Fˣ} (hu : ¬ IsSquare (u : F)) (s : TauCeti.SquareClassGroup F) :
    s = 0 ∨ s = TauCeti.squareClass u := by
  have hcard2 : Nat.card (TauCeti.SquareClassGroup F) = 2 :=
    TauCeti.natCard_squareClassGroup_of_finite (K := F)
  obtain ⟨x, y, _, huniv⟩ := Nat.card_eq_two_iff.mp hcard2
  have hu_ne : TauCeti.squareClass u ≠ 0 := by
    intro h0
    rw [TauCeti.squareClass_eq_zero_iff, ← Units.isSquare_coe_iff] at h0
    exact hu h0
  have huniv' := Set.eq_univ_iff_forall.mp huniv
  have h0 : (0 : TauCeti.SquareClassGroup F) = x ∨ (0 : TauCeti.SquareClassGroup F) = y := by
    simpa using huniv' 0
  have hu_xy : TauCeti.squareClass u = x ∨ TauCeti.squareClass u = y := by
    simpa using huniv' (TauCeti.squareClass u)
  have hs_xy : s = x ∨ s = y := by simpa using huniv' s
  rcases h0 with rfl | rfl
  · have huy : TauCeti.squareClass u = y := hu_xy.resolve_left hu_ne
    exact hs_xy.imp id fun h ↦ h.trans huy.symm
  · have hux : TauCeti.squareClass u = x := hu_xy.resolve_right hu_ne
    exact hs_xy.symm.imp id fun h ↦ h.trans hux.symm

/-- **Theorem 2.1(1) (odd dimension)**: over a finite field `F` with `char(F) ≠ 2` and a nonsquare
`lam : F`, every polar-nondegenerate quadratic form `q` on `V` of odd dimension `2 * k + 1` is
equivalent either to `k × ℍ ⊥ ⟨1⟩` or to `k × ℍ ⊥ ⟨lam⟩`, and these two models are inequivalent. -/
theorem classification_finite_odd_dim_of_invertible_two [FiniteDimensional F V]
    [Invertible (2 : F)] {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    {k : ℕ} (hdim : Module.finrank F V = 2 * k + 1)
    {lam : F} (hlam : ¬ IsSquare lam) :
    (q.Equivalent (oddModelOne F k) ∨ q.Equivalent (oddModelLam F k lam)) ∧
      ¬ (oddModelOne F k).Equivalent (oddModelLam F k lam) := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ hlam (h0 ▸ IsSquare.zero)
  let ulam : Fˣ := Units.mk0 lam hlam0
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
  have hk_nd : (iteratedHyperbolic F k).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_iteratedHyperbolic F k)
  have h1_nd : (QuadraticMap.weightedSumSquares F ![(1 : F)]).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp
      (isNondegeneratePolar_weightedSumSquares_one (by simpa using h2ne))
  have hl_nd : (QuadraticMap.weightedSumSquares F ![lam]).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp
      (isNondegeneratePolar_weightedSumSquares_one (mul_ne_zero h2ne hlam0))
  have hreg₁ : (oddModelOne F k).Nondegenerate := hk_nd.prod h1_nd
  have hreg₂ : (oddModelLam F k lam).Nondegenerate := hk_nd.prod hl_nd
  have hd₁ : TauCeti.RegularFormClass.discr (TauCeti.formClass (oddModelOne F k) hreg₁) =
      k • TauCeti.squareClass (-1 : Fˣ) := by
    dsimp only [oddModelOne]
    rw [TauCeti.formClass_prod _ hk_nd _ h1_nd, TauCeti.RegularFormClass.discr_add,
      discr_formClass_iteratedHyperbolic F k hk_nd,
      discr_formClass_weightedSumSquares_one (one_ne_zero : (1 : F) ≠ 0) h1_nd]
    simp
  have hd₂ : TauCeti.RegularFormClass.discr (TauCeti.formClass (oddModelLam F k lam) hreg₂) =
      k • TauCeti.squareClass (-1 : Fˣ) + TauCeti.squareClass ulam := by
    dsimp only [oddModelLam]
    rw [TauCeti.formClass_prod _ hk_nd _ hl_nd, TauCeti.RegularFormClass.discr_add,
      discr_formClass_iteratedHyperbolic F k hk_nd,
      discr_formClass_weightedSumSquares_one hlam0 hl_nd]
  have hne : ¬ (oddModelOne F k).Equivalent (oddModelLam F k lam) := by
    intro heq
    have hdiscr :=
      (QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite _ hreg₁ _ hreg₂).mp heq |>.2
    rw [hd₁, hd₂, left_eq_add, TauCeti.squareClass_eq_zero_iff,
      ← Units.isSquare_coe_iff] at hdiscr
    exact hlam hdiscr
  refine ⟨?_, hne⟩
  have hdiff_cases :=
    squareClass_eq_zero_or_eq_of_not_isSquare_finite (u := ulam) hlam
      (TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) -
        k • TauCeti.squareClass (-1 : Fˣ))
  have hfin₁ : Module.finrank F ((Fin k → Fin 2 → F) × (Fin 1 → F)) = 2 * k + 1 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
    simp [mul_comm]
  rcases hdiff_cases with h0 | h1
  · left
    rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite q hreg _ hreg₁]
    exact ⟨hdim.trans hfin₁.symm, (sub_eq_zero.mp h0).trans hd₁.symm⟩
  · right
    rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite q hreg _ hreg₂]
    refine ⟨hdim.trans hfin₁.symm, ?_⟩
    rw [hd₂, add_comm]
    exact sub_eq_iff_eq_add.mp h1

/-- **Theorem 2.1(1) (even dimension)**: over a finite field `F` with `char(F) ≠ 2` and a
nonsquare `lam : F`, every polar-nondegenerate quadratic form `q` on `V` of positive even
dimension `2 * k` (`k ≥ 1`) is equivalent either to `k × ℍ` or to `(k - 1) × ℍ ⊥ ⟨1, -lam⟩`, and
these two models are inequivalent. -/
theorem classification_finite_even_dim_of_invertible_two [FiniteDimensional F V]
    [Invertible (2 : F)] {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank F V = 2 * k)
    {lam : F} (hlam : ¬ IsSquare lam) :
    (q.Equivalent (evenModelHyp F k) ∨ q.Equivalent (evenModelAniso F k lam)) ∧
      ¬ (evenModelHyp F k).Equivalent (evenModelAniso F k lam) := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ hlam (h0 ▸ IsSquare.zero)
  let ulam : Fˣ := Units.mk0 lam hlam0
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
  have hreg₁ : (evenModelHyp F k).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_iteratedHyperbolic F k)
  have hk1_nd : (iteratedHyperbolic F (k - 1)).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_iteratedHyperbolic F (k - 1))
  have h2_nd : (QuadraticMap.weightedSumSquares F ![(1 : F), -lam]).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp
      (isNondegeneratePolar_weightedSumSquares_two (by simpa using h2ne)
        (mul_ne_zero h2ne (neg_ne_zero.mpr hlam0)))
  have hreg₂ : (evenModelAniso F k lam).Nondegenerate := hk1_nd.prod h2_nd
  have hd₁ : TauCeti.RegularFormClass.discr (TauCeti.formClass (evenModelHyp F k) hreg₁) =
      k • TauCeti.squareClass (-1 : Fˣ) :=
    discr_formClass_iteratedHyperbolic F k hreg₁
  have hd₂ : TauCeti.RegularFormClass.discr (TauCeti.formClass (evenModelAniso F k lam) hreg₂) =
      k • TauCeti.squareClass (-1 : Fˣ) + TauCeti.squareClass ulam := by
    dsimp only [evenModelAniso]
    rw [TauCeti.formClass_prod _ hk1_nd _ h2_nd, TauCeti.RegularFormClass.discr_add,
      discr_formClass_iteratedHyperbolic F (k - 1) hk1_nd,
      discr_formClass_weightedSumSquares_two (one_ne_zero : (1 : F) ≠ 0)
        (neg_ne_zero.mpr hlam0) h2_nd]
    have hneg_u : Units.mk0 (1 : F) one_ne_zero * Units.mk0 (-lam) (neg_ne_zero.mpr hlam0) =
        (-1 : Fˣ) * ulam := Units.ext (by simp [ulam])
    rw [hneg_u, TauCeti.squareClass_mul]
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    conv_rhs => rw [← hk_eq, succ_nsmul]
    abel
  have hne : ¬ (evenModelHyp F k).Equivalent (evenModelAniso F k lam) := by
    intro heq
    have hdiscr :=
      (QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite _ hreg₁ _ hreg₂).mp heq |>.2
    rw [hd₁, hd₂, left_eq_add, TauCeti.squareClass_eq_zero_iff,
      ← Units.isSquare_coe_iff] at hdiscr
    exact hlam hdiscr
  refine ⟨?_, hne⟩
  have hdiff_cases :=
    squareClass_eq_zero_or_eq_of_not_isSquare_finite (u := ulam) hlam
      (TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) -
        k • TauCeti.squareClass (-1 : Fˣ))
  have hfin₁ : Module.finrank F (Fin k → Fin 2 → F) = 2 * k := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  have hfin₂ : Module.finrank F ((Fin (k - 1) → Fin 2 → F) × (Fin 2 → F)) = 2 * k := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rcases hdiff_cases with h0 | h1
  · left
    rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite q hreg _ hreg₁]
    exact ⟨hdim.trans hfin₁.symm, (sub_eq_zero.mp h0).trans hd₁.symm⟩
  · right
    rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite q hreg _ hreg₂]
    refine ⟨hdim.trans hfin₂.symm, ?_⟩
    rw [hd₂, add_comm]
    exact sub_eq_iff_eq_add.mp h1

end FiniteOddClassification

section CharTwoClassification

/-- Over any field `F` of characteristic `2`, a polar-nondegenerate quadratic form on a
finite-dimensional vector space `V` has even dimension (Theorem 2.1(2), odd-dimension
nonexistence). -/
theorem even_finrank_of_nondegeneratePolar_of_charTwo {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) :
    Even (Module.finrank F V) := by
  generalize hn : Module.finrank F V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Even.zero
    · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (hn ▸ hpos)
      obtain ⟨v, hv0⟩ := exists_ne (0 : V)
      rw [isNondegeneratePolar_iff] at hq
      obtain ⟨y, hy⟩ : ∃ y : V, QuadraticMap.polar q v y ≠ 0 := by
        by_contra! hall
        exact hv0 (hq v hall)
      let W := Submodule.span F ({v, y} : Set V)
      have hW_nd : IsNondegeneratePolar (q.restrict W) := by
        rw [isNondegeneratePolar_iff]
        intro z hz
        rcases Submodule.mem_span_pair.mp z.2 with ⟨a, b, hzab⟩
        have hzv : QuadraticMap.polar q z.1 v = 0 := hz ⟨v, Submodule.subset_span (by simp)⟩
        have hzy : QuadraticMap.polar q z.1 y = 0 := hz ⟨y, Submodule.subset_span (by simp)⟩
        rw [← hzab, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_self, nsmul_eq_mul,
          CharP.cast_eq_zero F 2, zero_mul, smul_zero, zero_add, QuadraticMap.polar_comm q y v,
          smul_eq_mul] at hzv
        rw [← hzab, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_self, nsmul_eq_mul,
          CharP.cast_eq_zero F 2, zero_mul, smul_zero, add_zero, smul_eq_mul] at hzy
        have hb0 : b = 0 := (mul_eq_zero.mp hzv).resolve_right hy
        have ha0 : a = 0 := (mul_eq_zero.mp hzy).resolve_right hy
        apply Subtype.ext
        simp [← hzab, ha0, hb0]
      have hW_dim : Module.finrank F W = 2 := by
        have hli : LinearIndependent F ![v, y] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have h1 := congrArg (fun u ↦ QuadraticMap.polar q u y) hg
          have h2 := congrArg (fun u ↦ QuadraticMap.polar q u v) hg
          simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
            QuadraticMap.polar_self, nsmul_eq_mul, CharP.cast_eq_zero F 2, zero_mul, mul_zero,
            add_zero, zero_add, QuadraticMap.polar_zero_left, smul_eq_mul,
            QuadraticMap.polar_comm q y v] at h1 h2
          intro i; fin_cases i
          · exact (mul_eq_zero.mp h1).resolve_right hy
          · exact (mul_eq_zero.mp h2).resolve_right hy
        have hspan : Submodule.span F (Set.range (![v, y] : Fin 2 → V)) = W := by
          simp [W, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
        rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
      let P := LinearMap.BilinForm.orthogonal q.polarBilin W
      have hcompl : IsCompl W P := isCompl_orthogonal_of_nondegeneratePolar_restrict hW_nd
      have hP_nd : IsNondegeneratePolar (q.restrict P) := by
        rw [isNondegeneratePolar_iff]
        intro z hz
        apply Subtype.ext
        refine hq z.1 fun u ↦ ?_
        have hu : u ∈ W ⊔ P := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hu with ⟨w, hw, p, hp, rfl⟩
        rw [QuadraticMap.polar_add_right]
        have hzw : QuadraticMap.polar q z.1 w = 0 := by
          rw [QuadraticMap.polar_comm]
          exact z.2 w hw
        have hzp : QuadraticMap.polar q z.1 p = 0 := hz ⟨p, hp⟩
        rw [hzw, hzp, add_zero]
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq W P
      rw [hcompl.codisjoint.eq_top, finrank_top, hcompl.disjoint.eq_bot, finrank_bot,
        add_zero, hn, hW_dim] at hdim_sum
      have hP_even : Even (Module.finrank F P) := ih (Module.finrank F P) (by omega) hP_nd rfl
      rw [hdim_sum]
      exact Even.add ⟨1, rfl⟩ hP_even

/-- Over a finite field `F` of characteristic `2`, the Artin–Schreier image `(x ↦ x² + x)` is an
additive subgroup of index `2`, so there exists `lam ∉ wp(F)`. -/
theorem index_artinSchreierHom_eq_two_of_charTwo (F : Type*) [Field F] [Finite F] [CharP F 2] :
    (ExpChar.artinSchreierHom F 2).range.index = 2 ∧
      ∃ lam : F, lam ∉ (ExpChar.artinSchreierHom F 2).range := by
  cases nonempty_fintype F
  obtain ⟨m, _, hm⟩ := FiniteField.card F 2
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  have hrange : Nat.card (ExpChar.artinSchreierHom F 2).range = 2 ^ ((m : ℕ) - 1) :=
    ExpChar.natCard_range_artinSchreierHom 2 hm
  have hmul := AddSubgroup.card_mul_index (ExpChar.artinSchreierHom F 2).range
  rw [hrange, Nat.card_eq_fintype_card, hm] at hmul
  have hpow : 2 ^ ((m : ℕ) - 1) * 2 = 2 ^ (m : ℕ) := by
    conv_rhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
  have hidx : (ExpChar.artinSchreierHom F 2).range.index = 2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (hmul.trans hpow.symm)
  refine ⟨hidx, ?_⟩
  by_contra! hall
  have htop : (ExpChar.artinSchreierHom F 2).range = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ hall x
  rw [htop, AddSubgroup.index_top] at hidx
  omega

/-- In characteristic `2`, if `q` is polar-nondegenerate on a `2`-dimensional space `V` and
represents `1`, then `q` is equivalent to `binaryQuadForm 1 b` for some `b : F`. -/
theorem equivalent_binaryQuadForm_one_of_finrank_eq_two_of_charTwo {F V : Type*} [Field F]
    [CharP F 2] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2)
    {u : V} (hu : q u = 1) :
    ∃ b : F, q.Equivalent (binaryQuadForm 1 b) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [isNondegeneratePolar_iff] at hq
  obtain ⟨y, hy⟩ : ∃ y : V, QuadraticMap.polar q u y ≠ 0 := by
    by_contra! hall
    exact hu0 (hq u hall)
  set w := (QuadraticMap.polar q u y)⁻¹ • y
  have huw : QuadraticMap.polar q u w = 1 := by
    simp [w, QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy]
  have hli : LinearIndependent F ![u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have h1 := congrArg (fun z ↦ QuadraticMap.polar q z w) hg
    have h2 := congrArg (fun z ↦ QuadraticMap.polar q u z) hg
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
      nsmul_eq_mul, CharP.cast_eq_zero F 2, zero_mul, smul_zero, add_zero, zero_add,
      QuadraticMap.polar_zero_left, QuadraticMap.polar_zero_right, huw] at h1 h2
    intro i; fin_cases i
    · simpa using h1
    · simpa using h2
  let b_lin : Module.Basis (Fin 2) F V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  refine ⟨q w, ⟨{
    toLinearEquiv := b_lin.equivFun
    map_app' := fun x ↦ by
      have hx : x = b_lin.equivFun x 0 • u + b_lin.equivFun x 1 • w := by
        simpa [b_lin, Fin.sum_univ_two] using (b_lin.sum_repr x).symm
      change binaryQuadForm 1 (q w) (b_lin.equivFun x) = q x
      conv_rhs => rw [hx]
      rw [QuadraticMap.map_add (⇑q), q.map_smul (b_lin.equivFun x 0) u,
        q.map_smul (b_lin.equivFun x 1) w, hu, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, huw]
      simp only [binaryQuadForm_apply, smul_eq_mul]
      ring }⟩⟩

/-- In characteristic `2`, if `b - lam ∈ wp(F)`, then `[1, b]` is equivalent to `[1, lam]`. -/
theorem binaryQuadForm_one_equivalent_of_sub_mem_artinSchreier {F : Type*} [Field F] [CharP F 2]
    {b lam : F} (hdiff : b - lam ∈ (ExpChar.artinSchreierHom F 2).range) :
    (binaryQuadForm 1 b).Equivalent (binaryQuadForm 1 lam) := by
  have hchar2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  rcases hdiff with ⟨r, hr⟩
  have hr' : r ^ 2 + r = b + lam := by
    simpa [ExpChar.artinSchreierHom_apply, CharTwo.sub_eq_add] using hr
  refine ⟨{
    toLinearEquiv :=
      { toFun := fun x ↦ ![x 0 + r * x 1, x 1]
        invFun := fun y ↦ ![y 0 + r * y 1, y 1]
        map_add' := fun x y ↦ by
          ext i; fin_cases i
          · simp; ring
          · simp
        map_smul' := fun c x ↦ by
          ext i; fin_cases i
          · simp [smul_eq_mul]; ring
          · simp [smul_eq_mul]
        left_inv := fun x ↦ by
          ext i; fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination hchar2 (r * x 1)
          · simp
        right_inv := fun y ↦ by
          ext i; fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination hchar2 (r * y 1)
          · simp }
    map_app' := fun x ↦ by
      simp only [binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hchar2 (r * x 0 * x 1) + hchar2 (lam * x 1 ^ 2) + (x 1 ^ 2) * hr' }⟩

/-- In characteristic `2`, `[1, b]` is equivalent to `hyperbolicPlane₂ F` whenever `b ∈ wp(F)`. -/
theorem binaryQuadForm_one_equivalent_hyperbolicPlane₂_of_mem_artinSchreier {F : Type*} [Field F]
    [CharP F 2] {b : F} (hb : b ∈ (ExpChar.artinSchreierHom F 2).range) :
    (binaryQuadForm 1 b).Equivalent (hyperbolicPlane₂ F) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rcases hb with ⟨r, hr⟩
  have hr' : r ^ 2 + r = b := by
    simpa [ExpChar.artinSchreierHom_apply, CharTwo.sub_eq_add] using hr
  refine ⟨{
    toLinearEquiv :=
      { toFun := fun x ↦ ![x 0 + r * x 1, x 0 + (r + 1) * x 1]
        invFun := fun y ↦ ![(r + 1) * y 0 + r * y 1, y 0 + y 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> (simp; ring)
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> (simp [smul_eq_mul]; ring)
        left_inv := fun x ↦ by
          ext i; fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination (r * x 0 + r ^ 2 * x 1 + r * x 1) * h2
          · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination (x 0 + r * x 1) * h2
        right_inv := fun y ↦ by
          ext i; fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination (r * y 0 + r * y 1) * h2
          · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination ((r + 1) * y 0 + r * y 1) * h2 }
    map_app' := fun x ↦ by
      simp only [hyperbolicPlane₂_apply, binaryQuadForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (r * x 0 * x 1) * h2 + (x 1 ^ 2) * hr' }⟩

/-- In characteristic `2`, when `[F : wp(F)] = 2` and `lam ∉ wp(F)`, every form `[1, b]` is
equivalent either to `hyperbolicPlane₂ F` or to `[1, lam]`. -/
theorem binaryQuadForm_one_classification_of_charTwo {F : Type*} [Field F] [CharP F 2]
    (hidx : (ExpChar.artinSchreierHom F 2).range.index = 2)
    {lam : F} (hlam : lam ∉ (ExpChar.artinSchreierHom F 2).range) (b : F) :
    (binaryQuadForm 1 b).Equivalent (hyperbolicPlane₂ F) ∨
      (binaryQuadForm 1 b).Equivalent (binaryQuadForm 1 lam) := by
  by_cases hb : b ∈ (ExpChar.artinSchreierHom F 2).range
  · exact Or.inl (binaryQuadForm_one_equivalent_hyperbolicPlane₂_of_mem_artinSchreier hb)
  · right
    have hdiff_mem : b - lam ∈ (ExpChar.artinSchreierHom F 2).range := by
      let H := (ExpChar.artinSchreierHom F 2).range
      have hcard_quot : Nat.card (F ⧸ H) = 2 := hidx
      have hq_eq : (QuotientAddGroup.mk b : F ⧸ H) = QuotientAddGroup.mk lam := by
        have h0b : (QuotientAddGroup.mk b : F ⧸ H) ≠ 0 := by
          rwa [Ne, QuotientAddGroup.eq_zero_iff]
        have h0l : (QuotientAddGroup.mk lam : F ⧸ H) ≠ 0 := by
          rwa [Ne, QuotientAddGroup.eq_zero_iff]
        obtain ⟨x, y, _, huniv⟩ := Nat.card_eq_two_iff.mp hcard_quot
        have huniv' := Set.eq_univ_iff_forall.mp huniv
        have hx0 : (0 : F ⧸ H) = x ∨ (0 : F ⧸ H) = y := by simpa using huniv' 0
        have hbx : (QuotientAddGroup.mk b : F ⧸ H) = x ∨ (QuotientAddGroup.mk b : F ⧸ H) = y := by
          simpa using huniv' (QuotientAddGroup.mk b)
        have hlx : (QuotientAddGroup.mk lam : F ⧸ H) = x ∨
            (QuotientAddGroup.mk lam : F ⧸ H) = y := by
          simpa using huniv' (QuotientAddGroup.mk lam)
        rcases hx0 with rfl | rfl
        · exact (hbx.resolve_left h0b).trans (hlx.resolve_left h0l).symm
        · exact (hbx.resolve_right h0b).trans (hlx.resolve_right h0l).symm
      rw [← neg_add_eq_sub]
      exact QuotientAddGroup.eq.mp hq_eq.symm
    exact binaryQuadForm_one_equivalent_of_sub_mem_artinSchreier hdiff_mem

/-- The Arf invariant of `binaryQuadForm a b` in characteristic `2` is `[a * b]` in `F / wp(F)`. -/
theorem arfInvariant_binaryQuadForm {F : Type*} [Field F] [CharP F 2] (a b : F)
    (h : (binaryQuadForm a b).HasSymplecticPolarBasis) :
    (binaryQuadForm a b).arfInvariant h =
      QuotientAddGroup.mk' (ExpChar.artinSchreierHom F 2).range (a * b) := by
  let e : (Fin 1 ⊕ Fin 1) ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let B : Module.Basis (Fin 1 ⊕ Fin 1) F (Fin 2 → F) := (Pi.basisFun F (Fin 2)).reindex e.symm
  have hB_inl : B (.inl 0) = ![1, 0] := by
    ext j; fin_cases j <;> simp [B, e]
  have hB_inr : B (.inr 0) = ![0, 1] := by
    ext j; fin_cases j <;> simp [B, e]
  have hframe : (binaryQuadForm a b).IsSymplecticPolarFrame
      (fun i ↦ B (.inl i)) (fun i ↦ B (.inr i)) := by
    rw [QuadraticForm.isSymplecticPolarFrame_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      simp [hB_inl, hB_inr]
    · fin_cases i; fin_cases j
      simp [hB_inl, CharTwo.two_eq_zero]
    · fin_cases i; fin_cases j
      simp [hB_inr, CharTwo.two_eq_zero]
  rw [QuadraticForm.arfInvariant_eq_mk h B hframe, CliffordAlgebra.arfScalar_one,
    hB_inl, hB_inr]
  simp

/-- The hyperbolic plane `ℍ = [0, 0]` has Arf invariant `0` in characteristic `2`. -/
theorem arfInvariant_hyperbolicPlane₂ {F : Type*} [Field F] [CharP F 2]
    (h : (hyperbolicPlane₂ F).HasSymplecticPolarBasis) :
    (hyperbolicPlane₂ F).arfInvariant h = 0 := by
  have h' : (binaryQuadForm (0 : F) 0).HasSymplecticPolarBasis := h
  simpa [hyperbolicPlane₂_def] using arfInvariant_binaryQuadForm (0 : F) 0 h'

/-- The `k`-fold hyperbolic space `iteratedHyperbolic F k` has Arf invariant `0` in characteristic
`2`. -/
theorem arfInvariant_iteratedHyperbolic {F : Type*} [Field F] [CharP F 2] (k : ℕ)
    (h : (iteratedHyperbolic F k).HasSymplecticPolarBasis) :
    (iteratedHyperbolic F k).arfInvariant h = 0 := by
  induction k with
  | zero =>
    let B : Module.Basis (Fin 0 ⊕ Fin 0) F (Fin 0 → (Fin 2 → F)) :=
      Module.Basis.ofEquivFun
        { toFun := fun _ i ↦ Sum.elim Fin.elim0 Fin.elim0 i
          invFun := fun _ i ↦ Fin.elim0 i
          map_add' := fun _ _ ↦ by ext i; rcases i with i | i <;> exact Fin.elim0 i
          map_smul' := fun _ _ ↦ by ext i; rcases i with i | i <;> exact Fin.elim0 i
          left_inv := fun _ ↦ by ext i; exact Fin.elim0 i
          right_inv := fun _ ↦ by ext i; rcases i with i | i <;> exact Fin.elim0 i }
    have hframe : (iteratedHyperbolic F 0).IsSymplecticPolarFrame
        (fun i ↦ B (.inl i)) (fun i ↦ B (.inr i)) := by
      rw [QuadraticForm.isSymplecticPolarFrame_iff]
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [QuadraticForm.arfInvariant_eq_mk h B hframe, CliffordAlgebra.arfScalar_eq_sum_charTwo]
    simp
  | succ k ih =>
    have hH : (hyperbolicPlane₂ F).HasSymplecticPolarBasis :=
      QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_hyperbolicPlane₂ F)
    have hk : (iteratedHyperbolic F k).HasSymplecticPolarBasis :=
      QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_iteratedHyperbolic F k)
    rw [QuadraticForm.arfInvariant_eq_of_isometryEquiv h (hH.prod hk)
        (iteratedHyperbolicSuccEquiv F k),
      QuadraticForm.arfInvariant_prod hH hk, arfInvariant_hyperbolicPlane₂ hH, ih hk, add_zero]

end CharTwoClassification

section FiniteUniversalityAndRoundness

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

omit [Finite F] in
private lemma charP_two_of_two_eq_zero (h2 : (2 : F) = 0) : CharP F 2 :=
  ⟨fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [Nat.cast_mul, h2]
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, Nat.cast_one, zero_add]
      exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h ↦ by omega⟩⟩

/-- **Remark 2.2(2) (`rem:finite_field_remarks2`)**: over a finite field `F` of arbitrary
characteristic, every polar-nondegenerate quadratic form `q` of dimension `≥ 2` represents
every nonzero element of `F` (`D(q) = Fˣ`). -/
theorem unitRepSet_eq_compl_zero_of_finrank_ge_two [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : 2 ≤ Module.finrank F V) :
    unitRepSet q = {a : F | a ≠ 0} := by
  classical
  ext a
  simp only [mem_unitRepSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro ha0
  have hpos : 0 < Module.finrank F V := by omega
  by_cases h2 : (2 : F) ≠ 0
  · let _ : Invertible (2 : F) := invertibleOfNonzero h2
    obtain ⟨v, hv0, hvq⟩ : ∃ v : V, v ≠ 0 ∧ q v ≠ 0 := by
      by_contra! hall
      have hq_zero : ∀ x : V, q x = 0 := fun x ↦
        if hx : x = 0 then by simp [hx] else hall x hx
      rw [isNondegeneratePolar_iff] at hq
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv0⟩ := exists_ne (0 : V)
      exact hv0 (hq v fun y ↦ by
        rw [QuadraticMap.polar, hq_zero (v + y), hq_zero v, hq_zero y, sub_zero, sub_zero])
    obtain ⟨w, hw_ne, hpol⟩ : ∃ w : V, w ∉ Submodule.span F ({v} : Set V) ∧
        QuadraticMap.polar q v w = 0 := by
      let W := Submodule.span F ({v} : Set V)
      have hW_nd : IsNondegeneratePolar (q.restrict W) := by
        rw [isNondegeneratePolar_iff]
        intro z hz
        rcases Submodule.mem_span_singleton.mp z.2 with ⟨c, hc⟩
        have hzv : QuadraticMap.polar q z.1 v = 0 := hz ⟨v, Submodule.mem_span_singleton_self v⟩
        rw [← hc, QuadraticMap.polar_smul_left, QuadraticMap.polar_self, nsmul_eq_mul,
          Nat.cast_ofNat, smul_eq_mul] at hzv
        have hc0 : c = 0 := (mul_eq_zero.mp hzv).resolve_right (mul_ne_zero h2 hvq)
        apply Subtype.ext
        simp [← hc, hc0]
      let P := LinearMap.BilinForm.orthogonal q.polarBilin W
      have hcompl := isCompl_orthogonal_of_nondegeneratePolar_restrict hW_nd
      have hP_pos : 0 < Module.finrank F P := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq W P
        rw [hcompl.codisjoint.eq_top, finrank_top, hcompl.disjoint.eq_bot, finrank_bot,
          add_zero] at hsum
        have hW_le : Module.finrank F W ≤ 1 := finrank_span_le_card _
        omega
      have hP_nt : Nontrivial P := Module.nontrivial_of_finrank_pos hP_pos
      obtain ⟨p, hp0⟩ := exists_ne (0 : P)
      refine ⟨p.1, fun hpW ↦ hp0 (Subtype.ext ?_), ?_⟩
      · have hmem : p.1 ∈ W ⊓ P := ⟨hpW, p.2⟩
        rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      · exact p.2 v (Submodule.mem_span_singleton_self v)
    let U := Submodule.span F ({v, w} : Set V)
    have hli : LinearIndependent F ![v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra hg1_ne
        apply hw_ne
        refine Submodule.mem_span_singleton.mpr ⟨-(g 1)⁻¹ * g 0, ?_⟩
        have h1 : g 1 • w = -(g 0 • v) := eq_neg_of_add_eq_zero_right hg
        calc (-(g 1)⁻¹ * g 0) • v = (g 1)⁻¹ • (-(g 0 • v)) := by
              rw [neg_mul, neg_smul, smul_neg, mul_smul]
          _ = (g 1)⁻¹ • (g 1 • w) := by rw [← h1]
          _ = w := inv_smul_smul₀ hg1_ne w
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv0
      intro i; fin_cases i
      · exact hg0
      · exact hg1
    have hU_dim : Module.finrank F U = 2 := by
      have hspan : Submodule.span F (Set.range (![v, w] : Fin 2 → V)) = U := by
        simp [U, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    by_cases hww : q w = 0
    · have hw0 : w ≠ 0 := fun h0 ↦ hw_ne (h0 ▸ zero_mem _)
      obtain ⟨y, hyq, hwy⟩ := exists_hyperbolicPair hq hw0 hww
      exact ⟨a • w + y, by
        simp [QuadraticMap.map_add (⇑q), q.map_smul, hww, hyq, QuadraticMap.polar_smul_left, hwy]⟩
    · have hU_reg : (q.restrict U).Nondegenerate := by
        rw [← isNondegeneratePolar_iff_nondegenerate, isNondegeneratePolar_iff]
        intro z hz
        rcases Submodule.mem_span_pair.mp z.2 with ⟨c₁, c₂, hzc⟩
        have hzv : QuadraticMap.polar q z.1 v = 0 := hz ⟨v, Submodule.subset_span (by simp)⟩
        have hzw : QuadraticMap.polar q z.1 w = 0 := hz ⟨w, Submodule.subset_span (by simp)⟩
        rw [← hzc, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_self, QuadraticMap.polar_comm q w v,
          hpol, smul_zero, add_zero, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at hzv
        rw [← hzc, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hpol, smul_zero, zero_add,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at hzw
        have hc₁ : c₁ = 0 := (mul_eq_zero.mp hzv).resolve_right (mul_ne_zero h2 hvq)
        have hc₂ : c₂ = 0 := (mul_eq_zero.mp hzw).resolve_right (mul_ne_zero h2 hww)
        apply Subtype.ext
        simp [← hzc, hc₁, hc₂]
      obtain ⟨z, hz⟩ := QuadraticForm.surjective_of_finite_of_finrank_eq_two (q.restrict U)
        hU_reg hU_dim a
      exact ⟨z.1, hz⟩
  · push Not at h2
    have hchar2 : CharP F 2 := charP_two_of_two_eq_zero h2
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv0⟩ := exists_ne (0 : V)
    by_cases hvq : q v = 0
    · obtain ⟨w, hwq, hvw⟩ := exists_hyperbolicPair hq hv0 hvq
      exact ⟨a • v + w, by
        simp [QuadraticMap.map_add (⇑q), q.map_smul, hvq, hwq, QuadraticMap.polar_smul_left, hvw]⟩
    · cases nonempty_fintype F
      obtain ⟨m, _, hm⟩ := FiniteField.card F 2
      have hm1 : 1 ≤ (m : ℕ) := m.pos
      let x := a / q v
      refine ⟨x ^ (2 ^ ((m : ℕ) - 1)) • v, ?_⟩
      rw [q.map_smul, smul_eq_mul]
      have hx_sq : x ^ (2 ^ ((m : ℕ) - 1)) * x ^ (2 ^ ((m : ℕ) - 1)) = x := by
        rw [← _root_.sq, ← pow_mul, mul_comm, ← pow_succ', Nat.sub_add_cancel hm1, ← hm,
          FiniteField.pow_card]
      rw [hx_sq]
      exact div_mul_cancel₀ a hvq

/-- **Theorem 2.1(2) (even dimension)**: over a finite field `F` of characteristic `2` with
`lam ∉ wp(F)`, every polar-nondegenerate quadratic form `q` on `V` of positive even dimension
`2 * k` (`k ≥ 1`) is equivalent either to `k × ℍ` or to `(k - 1) × ℍ ⊥ [1, lam]`, and these two
models are inequivalent (separated by `QuadraticForm.arfInvariant`). -/
theorem classification_finite_even_dim_of_charTwo [FiniteDimensional F V] [CharP F 2]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank F V = 2 * k)
    {lam : F} (hlam : lam ∉ (ExpChar.artinSchreierHom F 2).range) :
    (q.Equivalent (evenModelHyp F k) ∨ q.Equivalent (evenModelCharTwoAniso F k lam)) ∧
      ¬ (evenModelHyp F k).Equivalent (evenModelCharTwoAniso F k lam) := by
  have hne : ¬ (evenModelHyp F k).Equivalent (evenModelCharTwoAniso F k lam) := by
    rintro ⟨e⟩
    have h4 : (4 : F) * 1 * lam ≠ 1 := by
      have h40 : (4 : F) = 0 := by
        calc (4 : F) = 2 * 2 := by norm_num
          _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul]
      rw [h40, zero_mul, zero_mul]
      exact zero_ne_one
    have hH : (iteratedHyperbolic F k).HasSymplecticPolarBasis :=
      QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_iteratedHyperbolic F k)
    have hK : (iteratedHyperbolic F (k - 1)).HasSymplecticPolarBasis :=
      QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_iteratedHyperbolic F (k - 1))
    have hB : (binaryQuadForm (1 : F) lam).HasSymplecticPolarBasis :=
      QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_binaryQuadForm h4)
    have harf := QuadraticForm.arfInvariant_eq_of_isometryEquiv hH (hK.prod hB) e
    rw [arfInvariant_iteratedHyperbolic k hH, QuadraticForm.arfInvariant_prod hK hB,
      arfInvariant_iteratedHyperbolic (k - 1) hK, arfInvariant_binaryQuadForm 1 lam hB,
      zero_add, one_mul, eq_comm, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at harf
    exact hlam harf
  refine ⟨?_, hne⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  clear hk hne
  induction m generalizing V with
  | zero =>
    have hdim2 : Module.finrank F V = 2 := by omega
    have hrep1 : (1 : F) ∈ unitRepSet q := by
      rw [unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)]
      exact one_ne_zero
    obtain ⟨_, u, hu⟩ := mem_unitRepSet.mp hrep1
    obtain ⟨b, hb⟩ := equivalent_binaryQuadForm_one_of_finrank_eq_two_of_charTwo hq hdim2 hu
    have hidx := (index_artinSchreierHom_eq_two_of_charTwo F).1
    rcases binaryQuadForm_one_classification_of_charTwo hidx hlam b with hH | hL
    · left
      have hzero : ((hyperbolicPlane₂ F).prod (iteratedHyperbolic F 0)).Equivalent
          (hyperbolicPlane₂ F) :=
        ⟨{ toLinearEquiv :=
            { toFun := fun p ↦ p.1
              invFun := fun x ↦ (x, 0)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              left_inv := fun p ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
              right_inv := fun _ ↦ rfl }
           map_app' := fun p ↦ by simp [QuadraticMap.prod_apply, iteratedHyperbolic_apply] }⟩
      exact hb.trans (hH.trans (hzero.symm.trans (equivalent_iteratedHyperbolic_succ F 0).symm))
    · right
      have h1 : (binaryQuadForm (1 : F) lam).Equivalent (evenModelCharTwoAniso F 1 lam) :=
        ⟨{ toLinearEquiv :=
            { toFun := fun x ↦ (0, x)
              invFun := fun p ↦ p.2
              map_add' := fun _ _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
              map_smul' := fun _ _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
              left_inv := fun _ ↦ rfl
              right_inv := fun p ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl }
           map_app' := fun x ↦ by
             simp [evenModelCharTwoAniso, QuadraticMap.prod_apply, iteratedHyperbolic_apply] }⟩
      exact hb.trans (hL.trans h1)
  | succ m ih =>
    have hdim3 : 3 ≤ Module.finrank F V := by omega
    have hna : ¬ q.Anisotropic :=
      QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three q hdim3
    rw [QuadraticMap.not_anisotropic_iff_exists] at hna
    obtain ⟨v, hv0, hvq⟩ := hna
    obtain ⟨w, hwq, hvw⟩ := exists_hyperbolicPair hq hv0 hvq
    let W := Submodule.span F ({v, w} : Set V)
    let eH : (hyperbolicPlane₂ F).IsometryEquiv (q.restrict W) :=
      isometryEquivHyperbolicPlane₂OfPair hvq hwq hvw
    have hW_nd : IsNondegeneratePolar (q.restrict W) :=
      (Equivalent.isNondegeneratePolar_iff ⟨eH⟩).mp (isNondegeneratePolar_hyperbolicPlane₂ F)
    let P := LinearMap.BilinForm.orthogonal q.polarBilin W
    have hcompl := isCompl_orthogonal_of_nondegeneratePolar_restrict hW_nd
    have hW_dim : Module.finrank F W = 2 := by
      have h2 : Module.finrank F (Fin 2 → F) = 2 := Module.finrank_fin_fun F
      exact eH.toLinearEquiv.finrank_eq.symm.trans h2
    have hP_dim : Module.finrank F P = 2 * (m + 1) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W P
      rw [hcompl.codisjoint.eq_top, finrank_top, hcompl.disjoint.eq_bot, finrank_bot,
        add_zero, hdim, hW_dim] at hsum
      omega
    have hP_nd : IsNondegeneratePolar (q.restrict P) := by
      rw [isNondegeneratePolar_iff] at hq ⊢
      intro z hz
      apply Subtype.ext
      refine hq z.1 fun x ↦ ?_
      have hx : x ∈ W ⊔ P := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [QuadraticMap.polar_add_right]
      have hza : QuadraticMap.polar q z.1 a = 0 := by
        rw [QuadraticMap.polar_comm]
        exact z.2 a ha
      have hzb : QuadraticMap.polar q z.1 b = 0 := hz ⟨b, hb⟩
      rw [hza, hzb, add_zero]
    let d := isometryEquivProdOrthogonal q W hW_nd
    have hsplit : q.Equivalent ((hyperbolicPlane₂ F).prod (q.restrict P)) :=
      ⟨d.symm.trans (eH.symm.prod (QuadraticMap.IsometryEquiv.refl (q.restrict P)))⟩
    rcases ih hP_nd hP_dim with hPH | hPA
    · left
      exact hsplit.trans
        ((Equivalent.prod (QuadraticMap.Equivalent.refl _) hPH).trans
          (equivalent_iteratedHyperbolic_succ F (m + 1)).symm)
    · right
      have hassoc : ((hyperbolicPlane₂ F).prod (evenModelCharTwoAniso F (m + 1) lam)).Equivalent
          (evenModelCharTwoAniso F (m + 2) lam) := by
        have h1 : ((hyperbolicPlane₂ F).prod (evenModelCharTwoAniso F (m + 1) lam)).Equivalent
            (((hyperbolicPlane₂ F).prod (iteratedHyperbolic F m)).prod (binaryQuadForm 1 lam)) :=
          ⟨{ toLinearEquiv := (LinearEquiv.prodAssoc F _ _ _).symm
             map_app' := fun ⟨a, b, c⟩ ↦ by
               simp only [evenModelCharTwoAniso, QuadraticMap.prod_apply]
               change hyperbolicPlane₂ F a + iteratedHyperbolic F m b + binaryQuadForm 1 lam c =
                 hyperbolicPlane₂ F a + (iteratedHyperbolic F m b + binaryQuadForm 1 lam c)
               ring }⟩
        exact h1.trans (Equivalent.prod (equivalent_iteratedHyperbolic_succ F m).symm
          (QuadraticMap.Equivalent.refl _))
      exact hsplit.trans ((Equivalent.prod (QuadraticMap.Equivalent.refl _) hPA).trans hassoc)

/-- **Remark 2.2(1) (`rem:finite_field_remarks1`, characteristic `2`)**: over a finite field `F`
of characteristic `2`, two polar-nondegenerate quadratic forms are equivalent if and only if they
have the same dimension and the same Arf invariant. -/
theorem equivalent_iff_finrank_eq_and_arfInvariant_eq_of_finite_charTwo
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    [CharP F 2] {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W}
    (h₁ : IsNondegeneratePolar q₁) (h₂ : IsNondegeneratePolar q₂) :
    q₁.Equivalent q₂ ↔
      Module.finrank F V = Module.finrank F W ∧
        q₁.arfInvariant (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₁) =
          q₂.arfInvariant
            (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₂) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toLinearEquiv.finrank_eq, QuadraticForm.arfInvariant_eq_of_isometryEquiv _ _ e⟩
  · rintro ⟨hdim, harf⟩
    obtain ⟨k, hk⟩ := even_finrank_of_nondegeneratePolar_of_charTwo h₁
    have hdim1 : Module.finrank F V = 2 * k := by omega
    have hdim2 : Module.finrank F W = 2 * k := by omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hV0 : Subsingleton V := Module.finrank_zero_iff.mp (by omega)
      have hW0 : Subsingleton W := Module.finrank_zero_iff.mp (by omega)
      refine ⟨{
        toLinearEquiv :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ 0
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp
            left_inv := fun x ↦ Subsingleton.elim 0 x
            right_inv := fun y ↦ Subsingleton.elim 0 y }
        map_app' := fun x ↦ by
          rw [Subsingleton.elim x 0]
          simp }⟩
    · obtain ⟨_, lam, hlam⟩ := index_artinSchreierHom_eq_two_of_charTwo F
      have h1_cls := (classification_finite_even_dim_of_charTwo h₁ hkpos hdim1 hlam).1
      have h2_cls := (classification_finite_even_dim_of_charTwo h₂ hkpos hdim2 hlam).1
      have h4 : (4 : F) * 1 * lam ≠ 1 := by
        have h40 : (4 : F) = 0 := by
          calc (4 : F) = 2 * 2 := by norm_num
            _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul]
        rw [h40, zero_mul, zero_mul]
        exact zero_ne_one
      have hH := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_iteratedHyperbolic F k)
      have hK := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_iteratedHyperbolic F (k - 1))
      have hB := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
        (isNondegeneratePolar_binaryQuadForm h4)
      have hH_arf : (iteratedHyperbolic F k).arfInvariant hH = 0 :=
        arfInvariant_iteratedHyperbolic k hH
      have hA_arf : (evenModelCharTwoAniso F k lam).arfInvariant (hK.prod hB) ≠ 0 := by
        dsimp only [evenModelCharTwoAniso]
        rw [QuadraticForm.arfInvariant_prod hK hB,
          arfInvariant_iteratedHyperbolic (k - 1) hK, arfInvariant_binaryQuadForm 1 lam hB,
          zero_add, one_mul, QuotientAddGroup.mk'_apply, Ne, QuotientAddGroup.eq_zero_iff]
        exact hlam
      rcases h1_cls with h1' | h1' <;> rcases h2_cls with h2' | h2'
      · exact h1'.trans h2'.symm
      · exfalso
        obtain ⟨e1⟩ := h1'
        obtain ⟨e2⟩ := h2'
        have ha1 := QuadraticForm.arfInvariant_eq_of_isometryEquiv
          (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₁) hH e1
        have ha2 := QuadraticForm.arfInvariant_eq_of_isometryEquiv
          (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₂) (hK.prod hB) e2
        exact hA_arf (ha2.symm.trans (harf.symm.trans (ha1.trans hH_arf)))
      · exfalso
        obtain ⟨e1⟩ := h1'
        obtain ⟨e2⟩ := h2'
        have ha1 := QuadraticForm.arfInvariant_eq_of_isometryEquiv
          (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₁) (hK.prod hB) e1
        have ha2 := QuadraticForm.arfInvariant_eq_of_isometryEquiv
          (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₂) hH e2
        exact hA_arf (ha1.symm.trans (harf.trans (ha2.trans hH_arf)))
      · exact h1'.trans h2'.symm

/-- **Remark 2.2(3)–(4) (`rem:finite_field_remarks3`, `rem:finite_field_remarks4`, binary case)**:
over a finite field `F` of arbitrary characteristic, any `2`-dimensional polar-nondegenerate
quadratic form `q` is either hyperbolic (`q ≅ ℍ`) or anisotropic, and is always round
(`q.IsRound`, i.e. `D(q) = G(q) = Fˣ`). -/
theorem binary_dichotomy_and_isRound_of_finite [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) :
    (q.Anisotropic ∨ q.Equivalent (hyperbolicPlane₂ F)) ∧ q.IsRound := by
  have hhyp_of_not_aniso : ¬ q.Anisotropic → q.Equivalent (hyperbolicPlane₂ F) := by
    intro hna
    rw [QuadraticMap.not_anisotropic_iff_exists] at hna
    obtain ⟨v, hv0, hvq⟩ := hna
    obtain ⟨w, hwq, hvw⟩ := exists_hyperbolicPair hq hv0 hvq
    let W := Submodule.span F ({v, w} : Set V)
    have hW_eq : W = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      have hli : LinearIndependent F ![v, w] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have h1 := congrArg (fun z ↦ QuadraticMap.polar q z w) hg
        have h2 := congrArg (fun z ↦ QuadraticMap.polar q v z) hg
        simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
          QuadraticMap.polar_zero_left, QuadraticMap.polar_zero_right, hvq, hwq, hvw,
          smul_zero, add_zero, zero_add] at h1 h2
        intro i; fin_cases i
        · simpa using h1
        · simpa using h2
      have hspan : Submodule.span F (Set.range (![v, w] : Fin 2 → V)) = W := by
        simp [W, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      rw [hdim, ← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    let eH : (hyperbolicPlane₂ F).IsometryEquiv (q.restrict W) :=
      isometryEquivHyperbolicPlane₂OfPair hvq hwq hvw
    let eEq : (q.restrict W).IsometryEquiv (q.restrict (⊤ : Submodule F V)) :=
      { toLinearEquiv := LinearEquiv.ofEq W ⊤ hW_eq
        map_app' := fun _ ↦ rfl }
    let eTop : (q.restrict (⊤ : Submodule F V)).IsometryEquiv q :=
      { toLinearEquiv := LinearEquiv.ofTop (⊤ : Submodule F V) rfl
        map_app' := fun _ ↦ rfl }
    exact ⟨(eH.trans (eEq.trans eTop)).symm⟩
  refine ⟨by by_cases ha : q.Anisotropic <;> [exact Or.inl ha; exact Or.inr (hhyp_of_not_aniso ha)],
    ?_⟩
  rw [QuadraticMap.isRound_iff]
  intro u
  have hrep_u : u ∈ QuadraticMap.unitValueSet q := by
    rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
    have hmem : (u : F) ∈ unitRepSet q := by
      rw [unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)]
      exact u.ne_zero
    exact (mem_unitRepSet.mp hmem).2
  refine ⟨fun _ ↦ hrep_u, fun _ ↦ ?_⟩
  by_cases haniso : q.Anisotropic
  · by_cases h2 : (2 : F) ≠ 0
    · let _ : Invertible (2 : F) := invertibleOfNonzero h2
      have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
      have hureg : ((u : F) • q).Nondegenerate :=
        (QuadraticMap.nondegenerate_smul_iff u.isUnit q).mpr hreg
      rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite _ hureg q hreg]
      refine ⟨rfl, ?_⟩
      rw [TauCeti.formClass_smul u q hreg,
        TauCeti.RegularFormClass.discr_mk_rankOne_mul_of_even u (by
          rw [TauCeti.rank_formClass, hdim]; exact ⟨1, rfl⟩)]
    · push Not at h2
      have hchar2 : CharP F 2 := charP_two_of_two_eq_zero h2
      have hidx := (index_artinSchreierHom_eq_two_of_charTwo F).1
      have hrep1 : (1 : F) ∈ unitRepSet q := by
        rw [unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)]
        exact one_ne_zero
      obtain ⟨_, x₁, hx₁⟩ := mem_unitRepSet.mp hrep1
      obtain ⟨b₁, hb₁⟩ :=
        equivalent_binaryQuadForm_one_of_finrank_eq_two_of_charTwo hq hdim hx₁
      have hb₁_not_mem : b₁ ∉ (ExpChar.artinSchreierHom F 2).range := by
        intro hmem
        have hH := binaryQuadForm_one_equivalent_hyperbolicPlane₂_of_mem_artinSchreier hmem
        have hH_aniso : (hyperbolicPlane₂ F).Anisotropic :=
          (hb₁.trans hH).anisotropic_iff.mp haniso
        have hz : ![(1 : F), (0 : F)] = 0 := hH_aniso ![1, 0] (by simp)
        exact one_ne_zero (congrFun hz 0)
      have huq_nd : IsNondegeneratePolar ((u : F) • q) := by
        rw [isNondegeneratePolar_iff] at hq ⊢
        intro x hx
        refine hq x fun y ↦ ?_
        have hxy := hx y
        have hxy' : (u : F) * QuadraticMap.polar q x y = 0 := by
          simp only [QuadraticMap.polar, smul_apply, smul_eq_mul] at hxy ⊢
          linear_combination hxy
        exact (mul_eq_zero.mp hxy').resolve_left u.ne_zero
      have hrep_u1 : (1 : F) ∈ unitRepSet ((u : F) • q) := by
        rw [unitRepSet_eq_compl_zero_of_finrank_ge_two huq_nd (by omega)]
        exact one_ne_zero
      obtain ⟨_, x₂, hx₂⟩ := mem_unitRepSet.mp hrep_u1
      obtain ⟨b₂, hb₂⟩ :=
        equivalent_binaryQuadForm_one_of_finrank_eq_two_of_charTwo huq_nd hdim hx₂
      rcases binaryQuadForm_one_classification_of_charTwo hidx hb₁_not_mem b₂ with hH | hsame
      · exfalso
        have hu_aniso : ((u : F) • q).Anisotropic := by
          intro x hx
          simp only [smul_apply, smul_eq_mul] at hx
          exact haniso x ((mul_eq_zero.mp hx).resolve_left u.ne_zero)
        have hH_aniso : (hyperbolicPlane₂ F).Anisotropic :=
          (hb₂.trans hH).anisotropic_iff.mp hu_aniso
        have hz : ![(1 : F), (0 : F)] = 0 := hH_aniso ![1, 0] (by simp)
        exact one_ne_zero (congrFun hz 0)
      · exact hb₂.trans (hsame.trans hb₁.symm)
  · exact QuadraticMap.mem_similarityFactorGroup_iff.mp <| by
      rw [(hhyp_of_not_aniso haniso).similarityFactorGroup_eq]
      exact mem_similarityFactorGroup_hyperbolicPlane₂ F u

/-- **Remark 2.2(4) (`rem:finite_field_remarks4`, even dimension)**: over a finite field `F` of
arbitrary characteristic, every polar-nondegenerate quadratic form `q` of positive even dimension
is round (`q.IsRound`, i.e. `D(q) = G(q) = Fˣ`). -/
theorem isRound_of_even_finrank_of_finite [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hpos : 0 < Module.finrank F V)
    (heven : Even (Module.finrank F V)) :
    q.IsRound := by
  rcases heven with ⟨k, hk⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m generalizing V with
  | zero =>
    exact (binary_dichotomy_and_isRound_of_finite hq (by omega)).2
  | succ m ih =>
    have hdim3 : 3 ≤ Module.finrank F V := by omega
    have hna : ¬ q.Anisotropic :=
      QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three q hdim3
    rw [QuadraticMap.not_anisotropic_iff_exists] at hna
    obtain ⟨v, hv0, hvq⟩ := hna
    obtain ⟨w, hwq, hvw⟩ := exists_hyperbolicPair hq hv0 hvq
    let W := Submodule.span F ({v, w} : Set V)
    let eH : (hyperbolicPlane₂ F).IsometryEquiv (q.restrict W) :=
      isometryEquivHyperbolicPlane₂OfPair hvq hwq hvw
    have hW_nd : IsNondegeneratePolar (q.restrict W) :=
      (Equivalent.isNondegeneratePolar_iff ⟨eH⟩).mp (isNondegeneratePolar_hyperbolicPlane₂ F)
    let P := LinearMap.BilinForm.orthogonal q.polarBilin W
    have hcompl := isCompl_orthogonal_of_nondegeneratePolar_restrict hW_nd
    have hW_dim : Module.finrank F W = 2 := by
      have h2 : Module.finrank F (Fin 2 → F) = 2 := Module.finrank_fin_fun F
      exact eH.toLinearEquiv.finrank_eq.symm.trans h2
    have hP_dim : Module.finrank F P = (m + 1) + (m + 1) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W P
      rw [hcompl.codisjoint.eq_top, finrank_top, hcompl.disjoint.eq_bot, finrank_bot,
        add_zero, hk, hW_dim] at hsum
      omega
    have hP_nd : IsNondegeneratePolar (q.restrict P) := by
      rw [isNondegeneratePolar_iff] at hq ⊢
      intro z hz
      apply Subtype.ext
      refine hq z.1 fun x ↦ ?_
      have hx : x ∈ W ⊔ P := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [QuadraticMap.polar_add_right]
      have hza : QuadraticMap.polar q z.1 a = 0 := by
        rw [QuadraticMap.polar_comm]
        exact z.2 a ha
      have hzb : QuadraticMap.polar q z.1 b = 0 := hz ⟨b, hb⟩
      rw [hza, hzb, add_zero]
    have hP_round : (q.restrict P).IsRound := ih hP_nd (by omega) hP_dim
    let d := isometryEquivProdOrthogonal q W hW_nd
    have heq_prod : ((hyperbolicPlane₂ F).prod (q.restrict P)).Equivalent q :=
      ⟨(eH.prod (QuadraticMap.IsometryEquiv.refl (q.restrict P))).trans d⟩
    rw [← heq_prod.isRound_iff, QuadraticMap.isRound_iff]
    intro u
    have hP_rep : u ∈ QuadraticMap.unitValueSet (q.restrict P) := by
      rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
      exact (mem_unitRepSet.mp (by
        rw [unitRepSet_eq_compl_zero_of_finrank_ge_two hP_nd (by omega)]
        exact u.ne_zero)).2
    have hP_sim : u ∈ (q.restrict P).similarityFactorGroup :=
      hP_round.mem_similarityFactorGroup_iff.mpr hP_rep
    have hprod_sim : u ∈ ((hyperbolicPlane₂ F).prod (q.restrict P)).similarityFactorGroup :=
      mem_similarityFactorGroup_prod (mem_similarityFactorGroup_hyperbolicPlane₂ F u) hP_sim
    refine ⟨fun _ ↦ ?_, fun _ ↦ QuadraticMap.mem_similarityFactorGroup_iff.mp hprod_sim⟩
    rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
    exact ⟨(![(u : F), 1], 0), by simp [QuadraticMap.prod_apply]⟩

end FiniteUniversalityAndRoundness

end Papers.arxiv_2503_01721

end
