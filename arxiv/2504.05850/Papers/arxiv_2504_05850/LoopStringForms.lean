module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.OpenStrings
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Combinatorial Loop-String Bilinear Forms

Polynomial, rational-function, complex, and real formulations of the three spin-partition bilinear
forms $\langle \pi_1, \pi_2 \rangle_0 \in \mathbb{Z}[D]$,
$\langle \pi_1, \pi_2 \rangle_1 \in \mathbb{Z}[D]$, and
$\langle \pi_1, \pi_2 \rangle_2 \in \mathbb{Q}[D, z, \bar z]$ from Sections 4, 5, and 6 of
`arXiv:2504.05850v2`.

## Main declarations

* `pairBilinPoly0`, `pairBilin0`, `evalPairBilin0`, `evalPairBilin0Real`, `pairBilinMatrix0`,
  `pairBilinForm0`.
* `pairBilinPoly1`, `pairBilin1`, `evalPairBilin1`, `evalPairBilin1Real`, `pairBilinMatrix1`,
  `pairBilinForm1`.
* `openStringPoly`, `pairBilinPoly2`, `pairBilin2`, `evalPairBilin2`, `evalPairBilin2Real`,
  `pairBilinMatrix2`, `pairBilinForm2`, `evalPairBilinMatrix2`, `evalPairBilinForm2`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(`\label{bilin}`, line 488), Section 5 (line 616), and Section 6 (line 749).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_05850

section BilinearForms

variable {I : Type*}

/-- Polynomial-valued bilinear form on `PairPartition0 I`: `X ^ loopCount π₁ π₂`. -/
noncomputable def pairBilinPoly0 [Fintype I] (π₁ π₂ : PairPartition0 I) : Polynomial ℚ :=
  Polynomial.X ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val

/-- Unfolding `pairBilinPoly0`. -/
theorem pairBilinPoly0_def [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilinPoly0 π₁ π₂ =
      Polynomial.X ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val := rfl

/-- Rational-function bilinear form on `PairPartition0 I`. -/
noncomputable def pairBilin0 [Fintype I] (π₁ π₂ : PairPartition0 I) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (pairBilinPoly0 π₁ π₂)

/-- Unfolding `pairBilin0`. -/
theorem pairBilin0_def [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilin0 π₁ π₂ = algebraMap (Polynomial ℚ) (RatFunc ℚ) (pairBilinPoly0 π₁ π₂) := rfl

/-- Complex evaluation of `pairBilin0` at `D : ℂ`. -/
noncomputable def evalPairBilin0 [Fintype I] (D : ℂ) (π₁ π₂ : PairPartition0 I) : ℂ :=
  D ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val

/-- Unfolding `evalPairBilin0`. -/
theorem evalPairBilin0_def [Fintype I] (D : ℂ) (π₁ π₂ : PairPartition0 I) :
    evalPairBilin0 D π₁ π₂ = D ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val := rfl

/-- Real evaluation of `pairBilin0` at `D : ℝ`. -/
noncomputable def evalPairBilin0Real [Fintype I] (D : ℝ) (π₁ π₂ : PairPartition0 I) : ℝ :=
  D ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val

/-- Unfolding `evalPairBilin0Real`. -/
theorem evalPairBilin0Real_def [Fintype I] (D : ℝ) (π₁ π₂ : PairPartition0 I) :
    evalPairBilin0Real D π₁ π₂ =
      D ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val := rfl

/-- Gram matrix of `pairBilin0` over `RatFunc ℚ`. -/
noncomputable def pairBilinMatrix0 (I : Type*) [Fintype I] :
    Matrix (PairPartition0 I) (PairPartition0 I) (RatFunc ℚ) :=
  fun π₁ π₂ => pairBilin0 π₁ π₂

/-- Matrix entries of `pairBilinMatrix0`. -/
@[simp]
theorem pairBilinMatrix0_apply [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilinMatrix0 I π₁ π₂ = pairBilin0 π₁ π₂ := rfl

/-- Bilinear form on `PairPartition0 I → RatFunc ℚ` induced by `pairBilinMatrix0`. -/
noncomputable def pairBilinForm0 (I : Type*) [Fintype I] [DecidableEq I] :
    LinearMap.BilinForm (RatFunc ℚ) (PairPartition0 I → RatFunc ℚ) :=
  Matrix.toBilin' (pairBilinMatrix0 I)

/-- Unfolding `pairBilinForm0`. -/
theorem pairBilinForm0_def (I : Type*) [Fintype I] [DecidableEq I] :
    pairBilinForm0 I = Matrix.toBilin' (pairBilinMatrix0 I) := rfl

/-- Polynomial-valued bilinear form on `PairPartition1 I`: `X ^ loopCount π₁.pair π₂.pair`. -/
noncomputable def pairBilinPoly1 [Fintype I] (π₁ π₂ : PairPartition1 I) : Polynomial ℚ :=
  Polynomial.X ^ loopCount π₁.pair π₂.pair

/-- Unfolding `pairBilinPoly1`. -/
theorem pairBilinPoly1_def [Fintype I] (π₁ π₂ : PairPartition1 I) :
    pairBilinPoly1 π₁ π₂ = Polynomial.X ^ loopCount π₁.pair π₂.pair := rfl

/-- Rational-function bilinear form on `PairPartition1 I`. -/
noncomputable def pairBilin1 [Fintype I] (π₁ π₂ : PairPartition1 I) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (pairBilinPoly1 π₁ π₂)

/-- Unfolding `pairBilin1`. -/
theorem pairBilin1_def [Fintype I] (π₁ π₂ : PairPartition1 I) :
    pairBilin1 π₁ π₂ = algebraMap (Polynomial ℚ) (RatFunc ℚ) (pairBilinPoly1 π₁ π₂) := rfl

/-- Complex evaluation of `pairBilin1` at `D : ℂ`. -/
noncomputable def evalPairBilin1 [Fintype I] (D : ℂ) (π₁ π₂ : PairPartition1 I) : ℂ :=
  D ^ loopCount π₁.pair π₂.pair

/-- Unfolding `evalPairBilin1`. -/
theorem evalPairBilin1_def [Fintype I] (D : ℂ) (π₁ π₂ : PairPartition1 I) :
    evalPairBilin1 D π₁ π₂ = D ^ loopCount π₁.pair π₂.pair := rfl

/-- Real evaluation of `pairBilin1` at `D : ℝ`. -/
noncomputable def evalPairBilin1Real [Fintype I] (D : ℝ) (π₁ π₂ : PairPartition1 I) : ℝ :=
  D ^ loopCount π₁.pair π₂.pair

/-- Unfolding `evalPairBilin1Real`. -/
theorem evalPairBilin1Real_def [Fintype I] (D : ℝ) (π₁ π₂ : PairPartition1 I) :
    evalPairBilin1Real D π₁ π₂ = D ^ loopCount π₁.pair π₂.pair := rfl

/-- Gram matrix of `pairBilin1` over `RatFunc ℚ`. -/
noncomputable def pairBilinMatrix1 (I : Type*) [Fintype I] :
    Matrix (PairPartition1 I) (PairPartition1 I) (RatFunc ℚ) :=
  fun π₁ π₂ => pairBilin1 π₁ π₂

/-- Matrix entries of `pairBilinMatrix1`. -/
@[simp]
theorem pairBilinMatrix1_apply [Fintype I] (π₁ π₂ : PairPartition1 I) :
    pairBilinMatrix1 I π₁ π₂ = pairBilin1 π₁ π₂ := rfl

/-- Bilinear form on `PairPartition1 I → RatFunc ℚ` induced by `pairBilinMatrix1`. -/
noncomputable def pairBilinForm1 (I : Type*) [Fintype I] [DecidableEq I] :
    LinearMap.BilinForm (RatFunc ℚ) (PairPartition1 I → RatFunc ℚ) :=
  Matrix.toBilin' (pairBilinMatrix1 I)

/-- Unfolding `pairBilinForm1`. -/
theorem pairBilinForm1_def (I : Type*) [Fintype I] [DecidableEq I] :
    pairBilinForm1 I = Matrix.toBilin' (pairBilinMatrix1 I) := rfl

/-- Symmetry `openStringWeightPoly a b = openStringWeightPoly b a`. -/
theorem openStringWeightPoly_symm (a b : Fin 2) :
    openStringWeightPoly a b = openStringWeightPoly b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Value of `openStringWeightPoly 0 0`. -/
@[simp]
theorem openStringWeightPoly_zero_zero : openStringWeightPoly 0 0 = 1 := rfl

/-- Value of `openStringWeightPoly 0 1`. -/
@[simp]
theorem openStringWeightPoly_zero_one :
    openStringWeightPoly 0 1 =
      MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X 1 + MvPolynomial.X 2) := rfl

/-- Value of `openStringWeightPoly 1 0`. -/
@[simp]
theorem openStringWeightPoly_one_zero :
    openStringWeightPoly 1 0 =
      MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X 1 + MvPolynomial.X 2) := rfl

/-- Value of `openStringWeightPoly 1 1`. -/
@[simp]
theorem openStringWeightPoly_one_one :
    openStringWeightPoly 1 1 = MvPolynomial.X 1 * MvPolynomial.X 2 := rfl

/-- Unfolding `fixedSlot`. -/
theorem fixedSlot_def (π : PairPartition2 I) (x : {x : I // π.pair x = x}) :
    fixedSlot π x = Option.get (π.slot x.1) ((π.slot_isSome_iff x.1).mpr x.2) := rfl

/-- Evaluating `endpointSlot` on `Sum.inl`. -/
@[simp]
theorem endpointSlot_inl (π₁ π₂ : PairPartition2 I) (x : {x : I // π₁.pair x = x}) :
    endpointSlot π₁ π₂ (Sum.inl x) = fixedSlot π₁ x := rfl

/-- Evaluating `endpointSlot` on `Sum.inr`. -/
@[simp]
theorem endpointSlot_inr (π₁ π₂ : PairPartition2 I) (y : {y : I // π₂.pair y = y}) :
    endpointSlot π₁ π₂ (Sum.inr y) = fixedSlot π₂ y := rfl

/-- Product of open-string endpoint weights `G_{a, b}` over all open strings of `(π₁, π₂)`. -/
noncomputable def openStringPoly [Fintype I] (π₁ π₂ : PairPartition2 I) :
    MvPolynomial (Fin 3) ℚ := by
  classical
  let M := openStringMatching π₁.involutive π₂.involutive
  exact ∏ q : Quotient (Equiv.Perm.SameCycle.setoid M.val),
    Quotient.liftOn q
      (fun v => openStringWeightPoly (endpointSlot π₁ π₂ v) (endpointSlot π₁ π₂ (M.val v)))
      (fun v₁ v₂ h => by
        rcases (involutive_sameCycle_iff M.val M.apply_apply v₁ v₂).mp h with rfl | rfl
        · rfl
        · rw [M.apply_apply v₁, openStringWeightPoly_symm])

/-- Mapping `openStringPoly π₁ π₂` through any ring homomorphism `φ`. -/
theorem map_openStringPoly {A : Type*} [CommRing A] (φ : MvPolynomial (Fin 3) ℚ →+* A)
    [Fintype I] (π₁ π₂ : PairPartition2 I) :
    φ (openStringPoly π₁ π₂) =
      @Finset.prod (Quotient (Equiv.Perm.SameCycle.setoid
        (openStringMatching π₁.involutive π₂.involutive).val)) A _
        (@Finset.univ _ (by classical infer_instance))
        (fun q => Quotient.liftOn q
          (fun v => φ (openStringWeightPoly (endpointSlot π₁ π₂ v)
            (endpointSlot π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val v))))
          (fun v₁ v₂ h => by
            rcases (involutive_sameCycle_iff _
              (openStringMatching π₁.involutive π₂.involutive).apply_apply v₁ v₂).mp h with
              rfl | rfl
            · rfl
            · rw [(openStringMatching π₁.involutive π₂.involutive).apply_apply v₁,
                openStringWeightPoly_symm])) := by
  classical
  dsimp only [openStringPoly]
  rw [map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  induction q using Quotient.ind with | _ v
  rfl

/-- Evaluating `openStringPoly π₁ π₂` via `MvPolynomial.eval₂`. -/
theorem eval₂_openStringPoly {R : Type*} [CommSemiring R] (f : ℚ →+* R) (x : Fin 3 → R)
    [Fintype I] (π₁ π₂ : PairPartition2 I) :
    MvPolynomial.eval₂ f x (openStringPoly π₁ π₂) =
      @Finset.prod (Quotient (Equiv.Perm.SameCycle.setoid
        (openStringMatching π₁.involutive π₂.involutive).val)) R _
        (@Finset.univ _ (by classical infer_instance))
        (fun q => Quotient.liftOn q
          (fun v => MvPolynomial.eval₂ f x (openStringWeightPoly (endpointSlot π₁ π₂ v)
            (endpointSlot π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val v))))
          (fun v₁ v₂ h => by
            rcases (involutive_sameCycle_iff _
              (openStringMatching π₁.involutive π₂.involutive).apply_apply v₁ v₂).mp h with
              rfl | rfl
            · rfl
            · rw [(openStringMatching π₁.involutive π₂.involutive).apply_apply v₁,
                openStringWeightPoly_symm])) := by
  classical
  dsimp only [openStringPoly]
  change (MvPolynomial.eval₂Hom f x) _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  induction q using Quotient.ind with | _ v
  rfl

/-- Polynomial-valued bilinear form on `PairPartition2 I` in `MvPolynomial (Fin 3) ℚ`
(`X 0 = D`, `X 1 = z`, `X 2 = z̄`): `D ^ loopCount π₁ π₂ * ∏ open strings G_{a, b}`. -/
noncomputable def pairBilinPoly2 [Fintype I] (π₁ π₂ : PairPartition2 I) :
    MvPolynomial (Fin 3) ℚ :=
  (MvPolynomial.X 0) ^ loopCount π₁.pair π₂.pair * openStringPoly π₁ π₂

/-- Unfolding `pairBilinPoly2`. -/
theorem pairBilinPoly2_def [Fintype I] (π₁ π₂ : PairPartition2 I) :
    pairBilinPoly2 π₁ π₂ =
      (MvPolynomial.X 0) ^ loopCount π₁.pair π₂.pair * openStringPoly π₁ π₂ := rfl

/-- Rational-function bilinear form on `PairPartition2 I` over
`FractionRing (MvPolynomial (Fin 3) ℚ)`. -/
noncomputable def pairBilin2 [Fintype I] (π₁ π₂ : PairPartition2 I) :
    FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) _ (pairBilinPoly2 π₁ π₂)

/-- Unfolding `pairBilin2`. -/
theorem pairBilin2_def [Fintype I] (π₁ π₂ : PairPartition2 I) :
    pairBilin2 π₁ π₂ = algebraMap (MvPolynomial (Fin 3) ℚ) _ (pairBilinPoly2 π₁ π₂) := rfl

/-- Complex evaluation of `pairBilin2` at `D, z : ℂ` (evaluating `(X 0, X 1, X 2)` at
`(D, z, starRingEnd ℂ z)`). -/
noncomputable def evalPairBilin2 [Fintype I] (D z : ℂ)
    (π₁ π₂ : PairPartition2 I) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z] (pairBilinPoly2 π₁ π₂)

/-- Unfolding `evalPairBilin2`. -/
theorem evalPairBilin2_def [Fintype I] (D z : ℂ) (π₁ π₂ : PairPartition2 I) :
    evalPairBilin2 D z π₁ π₂ =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z] (pairBilinPoly2 π₁ π₂) := rfl

/-- Real evaluation of `pairBilin2` at `D, z : ℝ` (evaluating `(X 0, X 1, X 2)` at `(D, z, z)`). -/
noncomputable def evalPairBilin2Real [Fintype I] (D z : ℝ)
    (π₁ π₂ : PairPartition2 I) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![D, z, z] (pairBilinPoly2 π₁ π₂)

/-- Unfolding `evalPairBilin2Real`. -/
theorem evalPairBilin2Real_def [Fintype I] (D z : ℝ) (π₁ π₂ : PairPartition2 I) :
    evalPairBilin2Real D z π₁ π₂ =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![D, z, z] (pairBilinPoly2 π₁ π₂) := rfl

/-- Gram matrix of `pairBilin2` over `FractionRing (MvPolynomial (Fin 3) ℚ)`. -/
noncomputable def pairBilinMatrix2 (I : Type*) [Fintype I] :
    Matrix (PairPartition2 I) (PairPartition2 I) (FractionRing (MvPolynomial (Fin 3) ℚ)) :=
  fun π₁ π₂ => pairBilin2 π₁ π₂

/-- Matrix entries of `pairBilinMatrix2`. -/
@[simp]
theorem pairBilinMatrix2_apply [Fintype I] (π₁ π₂ : PairPartition2 I) :
    pairBilinMatrix2 I π₁ π₂ = pairBilin2 π₁ π₂ := rfl

/-- Bilinear form on `PairPartition2 I → FractionRing (MvPolynomial (Fin 3) ℚ)` induced by
`pairBilinMatrix2`. -/
noncomputable def pairBilinForm2 (I : Type*) [Fintype I] [DecidableEq I] :
    LinearMap.BilinForm (FractionRing (MvPolynomial (Fin 3) ℚ))
      (PairPartition2 I → FractionRing (MvPolynomial (Fin 3) ℚ)) :=
  Matrix.toBilin' (pairBilinMatrix2 I)

/-- Unfolding `pairBilinForm2`. -/
theorem pairBilinForm2_def (I : Type*) [Fintype I] [DecidableEq I] :
    pairBilinForm2 I = Matrix.toBilin' (pairBilinMatrix2 I) := rfl

/-- Complex-evaluated Gram matrix of `pairBilin2` at `(D, z)`. -/
noncomputable def evalPairBilinMatrix2 (I : Type*) [Fintype I] (D z : ℂ) :
    Matrix (PairPartition2 I) (PairPartition2 I) ℂ :=
  fun π₁ π₂ => evalPairBilin2 D z π₁ π₂

/-- Matrix entries of `evalPairBilinMatrix2`. -/
@[simp]
theorem evalPairBilinMatrix2_apply [Fintype I] (D z : ℂ)
    (π₁ π₂ : PairPartition2 I) :
    evalPairBilinMatrix2 I D z π₁ π₂ = evalPairBilin2 D z π₁ π₂ := rfl

/-- Complex-evaluated bilinear form on `PairPartition2 I → ℂ` at `(D, z)`. -/
noncomputable def evalPairBilinForm2 (I : Type*) [Fintype I] [DecidableEq I] (D z : ℂ) :
    LinearMap.BilinForm ℂ (PairPartition2 I → ℂ) :=
  Matrix.toBilin' (evalPairBilinMatrix2 I D z)

/-- Unfolding `evalPairBilinForm2`. -/
theorem evalPairBilinForm2_def (I : Type*) [Fintype I] [DecidableEq I] (D z : ℂ) :
    evalPairBilinForm2 I D z = Matrix.toBilin' (evalPairBilinMatrix2 I D z) := rfl

/-- Compatibility of `pairBilinPoly1` with `pairPartition0To1`. -/
theorem pairBilinPoly1_pairPartition0To1 [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilinPoly1 (pairPartition0To1 I π₁) (pairPartition0To1 I π₂) =
      pairBilinPoly0 π₁ π₂ := by
  rw [pairBilinPoly1_def, pairBilinPoly0_def, pairPartition0To1_apply_pair,
    pairPartition0To1_apply_pair]

private theorem endpointSlot_pairPartition1To2 (π₁ π₂ : PairPartition1 I)
    (v : {x : I // (pairPartition1To2 I π₁).pair x = x} ⊕
      {x : I // (pairPartition1To2 I π₂).pair x = x}) :
    endpointSlot (pairPartition1To2 I π₁) (pairPartition1To2 I π₂) v = 0 := by
  rcases v with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [endpointSlot_inl, fixedSlot_def]
    have hs : (pairPartition1To2 I π₁).slot x = some 0 :=
      (pairPartition1To2_apply_slot_eq_some_zero_iff π₁ x).mpr
        (by simpa [pairPartition1To2_apply_pair] using hx)
    simp [hs]
  · rw [endpointSlot_inr, fixedSlot_def]
    have hs : (pairPartition1To2 I π₂).slot x = some 0 :=
      (pairPartition1To2_apply_slot_eq_some_zero_iff π₂ x).mpr
        (by simpa [pairPartition1To2_apply_pair] using hx)
    simp [hs]

/-- Compatibility of `pairBilinPoly2` with `pairPartition1To2`. -/
theorem pairBilinPoly2_pairPartition1To2 [Fintype I] (π₁ π₂ : PairPartition1 I) :
    pairBilinPoly2 (pairPartition1To2 I π₁) (pairPartition1To2 I π₂) =
      (MvPolynomial.X 0) ^ loopCount π₁.pair π₂.pair := by
  classical
  rw [pairBilinPoly2_def, pairPartition1To2_apply_pair, pairPartition1To2_apply_pair]
  suffices h : openStringPoly (pairPartition1To2 I π₁) (pairPartition1To2 I π₂) = 1 by
    rw [h, mul_one]
  dsimp only [openStringPoly]
  refine Finset.prod_eq_one fun q _ => ?_
  induction q using Quotient.ind with | _ v
  change openStringWeightPoly _ _ = 1
  rw [endpointSlot_pairPartition1To2 π₁ π₂ v,
    endpointSlot_pairPartition1To2 π₁ π₂ _, openStringWeightPoly_zero_zero]

/-- Compatibility of `pairBilinPoly2` with `pairPartition0To2`. -/
theorem pairBilinPoly2_pairPartition0To2 [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilinPoly2 (pairPartition0To2 I π₁) (pairPartition0To2 I π₂) =
      (MvPolynomial.X 0) ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val := by
  rw [pairPartition0To2_def, Function.Embedding.trans_apply, Function.Embedding.trans_apply,
    pairBilinPoly2_pairPartition1To2, pairPartition0To1_apply_pair, pairPartition0To1_apply_pair]

end BilinearForms

end Papers.arxiv_2504_05850
