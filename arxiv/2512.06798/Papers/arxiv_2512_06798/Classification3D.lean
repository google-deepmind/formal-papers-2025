module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Mariem Jendoubi, Ahmed
   Zahari Abdou Damdji, "Related Hom-rhizaform algebras and Rota-Baxter Operators, Hom-Rhizaform
   Family Algebras", arXiv:2512.06798, https://arxiv.org/abs/2512.06798. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Papers.arxiv_2512_06798.Classification2D

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3-Dimensional Hom-Rhizaform Algebras and Classification Analysis

This module formalizes the 3-dimensional classification list of Hom-rhizaform algebras from
Section 7 of Basdouri, Jendoubi, and Damdji (`arXiv:2512.06798`), building on
`Papers.arxiv_2512_06798.Classification2D`.

## Main declarations

- `threeDimLinearMap`, `threeDimCoordForm`, `threeDimVecBilin`: constructors for `R`-linear
  twisting maps and `R`-bilinear products on `Fin 3 → R`.
- `threeDimA1` .. `threeDimA16` (with scalar parameter `η : F` on `A₄, A₆, A₇, A₉`) and
  `threeDimExtraUntwisted`: all sixteen 3-dimensional algebras from the Section 7 classification
  list (`0`-indexed coordinates `0, 1, 2` for `e₁, e₂, e₃`), together with `@[simp, grind =]`
  coordinate evaluation lemmas `*_twist`, `*_prec`, and `*_succ`, and indexed families
  `threeDimValidRep`, `threeDimAllRep`.
- `instIsHomRhizaform_threeDimA2`, `instIsHomRhizaform_threeDimA16`,
  `instIsHomRhizaform_threeDimExtraUntwisted`, `instIsWeakHomRhizaform_threeDimA6` ..
  `instIsWeakHomRhizaform_threeDimA15`, and `threeDimA6_not_isMultiplicativeSplit` ..
  `threeDimA15_not_isMultiplicativeSplit`: verification of the two multiplicative and eight
  non-multiplicative valid representatives (for all `η : F`, with `[CharZero F]` for `A₁₅`).
- `threeDimA1_not_isWeakHomRhizaform`, `threeDimA1_not_isMultiplicativeSplit` (and similarly for
  `A₃`, `A₄ F η`, `A₅`, `A₁₀`, `A₁₄`): disproofs of both the weak Hom-rhizaform identities and
  multiplicativity for the six invalid algebras over any field `F` (and all `η : F`).
- `threeDimValid_pairwise_nonEquiv`, `threeDimA6_equiv_iff`, `threeDimA7_equiv_iff`,
  `threeDimA9_equiv_iff`, `threeDimExtraUntwisted_not_equiv_classified`: pairwise
  non-isomorphism among the ten valid classes over characteristic-`0` fields, parameter uniqueness
  for the three valid 1-parameter families, and an untwisted multiplicative witness omitted from
  the classification.

## Source correspondence

- `HomRhizaformAlgebras.tex`:
  - Section 7 classification of 3-dimensional Hom-rhizaform algebras: `threeDimA1` ..
    `threeDimA16`, validity instances, disproofs of `A₁, A₃, A₄, A₅, A₁₀, A₁₄`,
    `threeDimValid_pairwise_nonEquiv`, `threeDimExtraUntwisted`.

## Formalization Notes

In Section 7's classification of 3-dimensional Hom-rhizaform algebras:
- Six of the sixteen listed algebras (`A₁(m)`, `A₃(nm)`, `A₄(nm)(η)`, `A₅(nm)`, `A₁₀(nm)`,
  `A₁₄(nm)`) fail both `IsWeakHomRhizaform` and `IsMultiplicativeSplit` over every field `F` (and
  for every `η : F` in `A₄`); in addition, `A₁(m)` is mislabeled `(m)`.
- The remaining ten representatives partition into two multiplicative Hom-rhizaform algebras
  (`A₂(m)` and `A₁₆(m)`) and eight non-multiplicative weak Hom-rhizaform algebras (`A₆(nm)(η)`,
  `A₇(nm)(η)`, `A₈(nm)`, `A₉(nm)(η)`, `A₁₁(nm)`, `A₁₂(nm)`, `A₁₃(nm)`, `A₁₅(nm)`, where `A₁₅`
  fails multiplicativity when `char F ≠ 3`, in particular in characteristic `0`).
- The list omits genuine multiplicative 3-dimensional Hom-rhizaform algebras such as
  `threeDimExtraUntwisted` (`e₀ ≻ e₀ = e₁`, `≺ = 0`, `α = id`).
-/

public section

namespace Papers.arxiv_2512_06798

universe u v w

/-! ### 1. 3-Dimensional Linear and Bilinear Constructors -/

section ThreeDimHelpers

variable (R : Type u) [CommRing R]

/-- Build an `R`-linear endomorphism of `Fin 3 → R` from its `3 × 3` matrix entries
`a₀₀ .. a₂₂`, mapping `x` to `[∑ j, a₀ⱼ xⱼ, ∑ j, a₁ⱼ xⱼ, ∑ j, a₂ⱼ xⱼ]`. -/
@[expose] def threeDimLinearMap (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    ![a₀₀ * x 0 + a₀₁ * x 1 + a₀₂ * x 2,
      a₁₀ * x 0 + a₁₁ * x 1 + a₁₂ * x 2,
      a₂₀ * x 0 + a₂₁ * x 1 + a₂₂ * x 2]
  map_add' x y := by ext i; fin_cases i <;> (simp; ring)
  map_smul' r x := by ext i; fin_cases i <;> (simp; ring)

/-- Build a scalar `R`-bilinear form on `Fin 3 → R` from its `3 × 3` table of coefficients
`m₀₀ .. m₂₂` (`∑ i j, mᵢⱼ xᵢ yⱼ`). -/
@[expose] def threeDimCoordForm (m₀₀ m₀₁ m₀₂ m₁₀ m₁₁ m₁₂ m₂₀ m₂₁ m₂₂ : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R where
  toFun x :=
    { toFun := fun y ↦
        m₀₀ * x 0 * y 0 + m₀₁ * x 0 * y 1 + m₀₂ * x 0 * y 2 +
        m₁₀ * x 1 * y 0 + m₁₁ * x 1 * y 1 + m₁₂ * x 1 * y 2 +
        m₂₀ * x 2 * y 0 + m₂₁ * x 2 * y 1 + m₂₂ * x 2 * y 2
      map_add' := fun y₁ y₂ ↦ by simp; ring
      map_smul' := fun r y ↦ by simp; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp; ring
  map_smul' r x := LinearMap.ext fun y ↦ by simp; ring

/-- Combine three scalar `R`-bilinear forms into an `R`-bilinear product on `Fin 3 → R`. -/
@[expose] def threeDimVecBilin (b₀ b₁ b₂ : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y ↦ ![b₀ x y, b₁ x y, b₂ x y]
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp
  map_smul' r x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp

variable {R}

/-- Evaluation of `threeDimLinearMap`. -/
@[simp, grind =]
theorem threeDimLinearMap_apply (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R)
    (x : Fin 3 → R) :
    threeDimLinearMap R a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ x =
      ![a₀₀ * x 0 + a₀₁ * x 1 + a₀₂ * x 2,
        a₁₀ * x 0 + a₁₁ * x 1 + a₁₂ * x 2,
        a₂₀ * x 0 + a₂₁ * x 1 + a₂₂ * x 2] := rfl

/-- Evaluation of `threeDimCoordForm`. -/
@[simp, grind =]
theorem threeDimCoordForm_apply (m₀₀ m₀₁ m₀₂ m₁₀ m₁₁ m₁₂ m₂₀ m₂₁ m₂₂ : R)
    (x y : Fin 3 → R) :
    threeDimCoordForm R m₀₀ m₀₁ m₀₂ m₁₀ m₁₁ m₁₂ m₂₀ m₂₁ m₂₂ x y =
      m₀₀ * x 0 * y 0 + m₀₁ * x 0 * y 1 + m₀₂ * x 0 * y 2 +
      m₁₀ * x 1 * y 0 + m₁₁ * x 1 * y 1 + m₁₂ * x 1 * y 2 +
      m₂₀ * x 2 * y 0 + m₂₁ * x 2 * y 1 + m₂₂ * x 2 * y 2 := rfl

/-- Evaluation of `threeDimVecBilin`. -/
@[simp, grind =]
theorem threeDimVecBilin_apply (b₀ b₁ b₂ : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R)
    (x y : Fin 3 → R) :
    threeDimVecBilin R b₀ b₁ b₂ x y = ![b₀ x y, b₁ x y, b₂ x y] := rfl

end ThreeDimHelpers

/-! ### 2. The 16 Classified 3-Dimensional Algebras and Evaluation Lemmas -/

section ThreeDimAlgebras

variable (F : Type u) [Field F]

/-- Listed 3-dimensional algebra `A₁(m)`: `e₀ ≻ e₁ = e₁ ≻ e₁ = e₁ ≻ e₂ = e₂ ≻ e₁ = e₀ + e₂`,
`e₁ ≺ e₀ = e₀ + (3/2)e₂`, `e₁ ≺ e₁ = e₁ ≺ e₂ = e₂ ≺ e₁ = e₀ + e₂`, `α(e₁) = e₀`, `α(e₂) = e₁`. -/
@[expose] def threeDimA1 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 0 1 0 0 0 1 0 0 0
  prec := threeDimVecBilin F
    (threeDimCoordForm F 0 0 0 1 1 1 0 1 0)
    0
    (threeDimCoordForm F 0 0 0 (3 / 2) 1 1 0 1 0)
  succ := threeDimVecBilin F
    (threeDimCoordForm F 0 1 0 0 1 1 0 1 0)
    0
    (threeDimCoordForm F 0 1 0 0 1 1 0 1 0)

/-- Representative `A₂(m)`: `e₀ ≻ e₁ = e₁ ≻ e₀ = e₁ ≻ e₂ = e₂ ≻ e₁ = e₀`,
`e₁ ≺ e₀ = e₁ ≺ e₁ = e₁ ≺ e₂ = e₂ ≺ e₁ = e₀`, `α(e₁) = e₀`, `α(e₂) = e₂`. -/
@[expose] def threeDimA2 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 0 1 0 0 0 0 0 0 1
  prec := threeDimVecBilin F (threeDimCoordForm F 0 0 0 1 1 1 0 1 0) 0 0
  succ := threeDimVecBilin F (threeDimCoordForm F 0 1 0 1 0 1 0 1 0) 0 0

/-- Listed 3-dimensional algebra `A₃(nm)`: `e₀ ≻ e₀ = e₁ ≻ e₁ = e₂ ≻ e₀ = e₂ ≻ e₂ = e₁`,
`e₀ ≺ e₂ = e₁ ≺ e₁ = e₂ ≺ e₁ = e₂ ≺ e₂ = e₁`, `α(e₁) = e₀`, `α(e₂) = e₂`. -/
@[expose] def threeDimA3 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 0 1 0 0 0 0 0 0 1
  prec := threeDimVecBilin F 0 (threeDimCoordForm F 0 0 1 0 1 0 0 1 1) 0
  succ := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 0 0 1 0 1 0 1) 0

/-- Listed 3-dimensional family `A₄(nm)(η)`: `e₀ ≻ e₀ = e₀ ≻ e₁ = e₁ ≻ e₀ = e₂`,
`e₁ ≻ e₁ = (1/4)e₂`, `e₀ ≺ e₀ = e₂`, `e₀ ≺ e₁ = η e₂`, `e₁ ≺ e₁ = e₁`, `e₂ ≺ e₁ = e₂`,
`α(e₁) = e₀`, `α(e₂) = e₂`. -/
@[expose] def threeDimA4 (η : F) : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 0 1 0 0 0 0 0 0 1
  prec := threeDimVecBilin F
    0
    (threeDimCoordForm F 0 0 0 0 1 0 0 0 0)
    (threeDimCoordForm F 1 η 0 0 0 0 0 1 0)
  succ := threeDimVecBilin F
    0
    0
    (threeDimCoordForm F 1 1 0 1 (1 / 4) 0 0 0 0)

/-- Listed 3-dimensional algebra `A₅(nm)`: `e₀ ≻ e₁ = e₁ ≻ e₀ = e₁ ≻ e₁ = e₂ ≻ e₂ = e₂`,
`e₀ ≺ e₀ = e₀ ≺ e₁ = e₂ ≺ e₁ = e₂`, `e₁ ≺ e₁ = e₁`, `α(e₀) = e₀`, `α(e₁) = e₀ + e₁`. -/
@[expose] def threeDimA5 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 1 0 0 1 0 0 0 0
  prec := threeDimVecBilin F
    0
    (threeDimCoordForm F 0 0 0 0 1 0 0 0 0)
    (threeDimCoordForm F 1 1 0 0 0 0 0 1 0)
  succ := threeDimVecBilin F
    0
    0
    (threeDimCoordForm F 0 1 0 1 1 0 0 0 1)

/-- Representative `A₆(nm)(η)`: `e₀ ≻ e₂ = e₁ ≻ e₂ = e₂ ≻ e₁ = e₀ + e₁`, `e₂ ≻ e₀ = e₀ - e₁`,
`e₂ ≻ e₂ = e₁`, `e₀ ≺ e₂ = e₁ ≺ e₂ = e₂ ≺ e₀ = e₂ ≺ e₁ = e₀ + e₁`, `e₂ ≺ e₂ = η e₀ + e₁`,
`α(e₀) = e₀`, `α(e₁) = e₀ + e₁`. -/
@[expose] def threeDimA6 (η : F) : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 1 0 0 1 0 0 0 0
  prec := threeDimVecBilin F
    (threeDimCoordForm F 0 0 1 0 0 1 1 1 η)
    (threeDimCoordForm F 0 0 1 0 0 1 1 1 1)
    0
  succ := threeDimVecBilin F
    (threeDimCoordForm F 0 0 1 0 0 1 1 1 0)
    (threeDimCoordForm F 0 0 1 0 0 1 (-1) 1 1)
    0

/-- Representative `A₇(nm)(η)`: `e₀ ≻ e₀ = e₀ ≻ e₁ = e₁ ≻ e₀ = e₂`, `e₁ ≻ e₁ = -e₂`,
`e₀ ≺ e₀ = e₀ ≺ e₁ = e₁ ≺ e₀ = e₂`, `e₁ ≺ e₁ = η e₂`, `α(e₀) = e₀`, `α(e₁) = e₀ + e₁`,
`α(e₂) = e₂`. -/
@[expose] def threeDimA7 (η : F) : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 1 0 0 1 0 0 0 1
  prec := threeDimVecBilin F 0 0 (threeDimCoordForm F 1 1 0 1 η 0 0 0 0)
  succ := threeDimVecBilin F 0 0 (threeDimCoordForm F 1 1 0 1 (-1) 0 0 0 0)

/-- Representative `A₈(nm)`: `e₀ ≻ e₂ = e₂ ≻ e₂ = e₁`, `e₂ ≻ e₀ = -e₁`, `e₀ ≺ e₂ = e₂ ≺ e₀ = e₁`,
`e₂ ≺ e₂ = (1/4)e₁`, `α(e₀) = e₀`, `α(e₁) = e₀ + e₁`, `α(e₂) = e₁ + e₂`. -/
@[expose] def threeDimA8 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 1 0 0 1 1 0 0 1
  prec := threeDimVecBilin F 0 (threeDimCoordForm F 0 0 1 0 0 0 1 0 (1 / 4)) 0
  succ := threeDimVecBilin F 0 (threeDimCoordForm F 0 0 1 0 0 0 (-1) 0 1) 0

/-- Representative `A₉(nm)(η)`: `e₀ ≻ e₀ = e₀ ≻ e₂ = e₁ ≻ e₂ = e₁`, `e₂ ≻ e₁ = -e₁`,
`e₂ ≻ e₂ = η e₁`, `e₀ ≺ e₂ = -e₁`, `e₁ ≺ e₂ = e₂ ≺ e₀ = e₂ ≺ e₁ = e₁`, `e₂ ≺ e₂ = (1/2)e₁`,
`α(e₀) = e₀`, `α(e₁) = e₁`. -/
@[expose] def threeDimA9 (η : F) : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 0 0 0 1 0 0 0 0
  prec := threeDimVecBilin F 0 (threeDimCoordForm F 0 0 (-1) 0 0 1 1 1 (1 / 2)) 0
  succ := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 1 0 0 1 0 (-1) η) 0

/-- Listed 3-dimensional algebra `A₁₀(nm)`: `e₀ ≻ e₁ = e₁ ≻ e₁ = e₂ ≻ e₂ = e₂`,
`e₁ ≻ e₀ = -e₂`, `e₀ ≺ e₁ = e₁`, `e₁ ≺ e₀ = e₂ ≺ e₂ = e₂`, `e₁ ≺ e₁ = -2e₂`, `α(e₀) = e₀`,
`α(e₁) = e₁`. -/
@[expose] def threeDimA10 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 0 0 0 1 0 0 0 0
  prec := threeDimVecBilin F
    0
    (threeDimCoordForm F 0 1 0 0 0 0 0 0 0)
    (threeDimCoordForm F 0 0 0 1 (-2) 0 0 0 1)
  succ := threeDimVecBilin F
    0
    0
    (threeDimCoordForm F 0 1 0 (-1) 1 0 0 0 1)

/-- Representative `A₁₁(nm)`: `e₀ ≻ e₁ = e₁ ≻ e₀ = e₁ ≻ e₁ = e₁ ≻ e₂ = e₂ ≻ e₁ = e₀`,
`e₀ ≺ e₁ = e₁ ≺ e₀ = e₁ ≺ e₁ = e₂ ≺ e₁ = e₂ ≺ e₂ = e₀`, `α(e₀) = e₀`, `α(e₂) = e₂`. -/
@[expose] def threeDimA11 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 0 0 0 0 0 0 0 1
  prec := threeDimVecBilin F (threeDimCoordForm F 0 1 0 1 1 0 0 1 1) 0 0
  succ := threeDimVecBilin F (threeDimCoordForm F 0 1 0 1 1 1 0 1 0) 0 0

/-- Representative `A₁₂(nm)`: `e₀ ≻ e₀ = e₀ ≻ e₂ = e₁ ≻ e₁ = e₂ ≻ e₀ = e₂ ≻ e₂ = e₁`,
`e₀ ≺ e₀ = e₀ ≺ e₂ = e₁ ≺ e₁ = e₂ ≺ e₀ = e₁`, `e₂ ≺ e₂ = -e₁`, `α(e₀) = e₀`, `α(e₂) = e₂`. -/
@[expose] def threeDimA12 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 0 0 0 0 0 0 0 1
  prec := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 1 0 1 0 1 0 (-1)) 0
  succ := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 1 0 1 0 1 0 1) 0

/-- Representative `A₁₃(nm)`: `e₀ ≻ e₀ = e₁ ≻ e₁ = e₀ + e₂`, `e₀ ≺ e₀ = e₀ + e₂`,
`e₁ ≺ e₁ = e₀ - e₂`, `α(e₁) = e₁`, `α(e₂) = e₂`. -/
@[expose] def threeDimA13 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 0 0 0 0 1 0 0 0 1
  prec := threeDimVecBilin F
    (threeDimCoordForm F 1 0 0 0 1 0 0 0 0)
    0
    (threeDimCoordForm F 1 0 0 0 (-1) 0 0 0 0)
  succ := threeDimVecBilin F
    (threeDimCoordForm F 1 0 0 0 1 0 0 0 0)
    0
    (threeDimCoordForm F 1 0 0 0 1 0 0 0 0)

/-- Listed 3-dimensional algebra `A₁₄(nm)`: `e₀ ≻ e₀ = e₀ + e₂`, `e₁ ≻ e₁ = e₁`,
`e₀ ≺ e₀ = e₀ + e₂`, `e₁ ≺ e₁ = e₁`, `α(e₁) = e₁`, `α(e₂) = e₂`. -/
@[expose] def threeDimA14 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 0 0 0 0 1 0 0 0 1
  prec := threeDimVecBilin F
    (threeDimCoordForm F 1 0 0 0 0 0 0 0 0)
    (threeDimCoordForm F 0 0 0 0 1 0 0 0 0)
    (threeDimCoordForm F 1 0 0 0 0 0 0 0 0)
  succ := threeDimVecBilin F
    (threeDimCoordForm F 1 0 0 0 0 0 0 0 0)
    (threeDimCoordForm F 0 0 0 0 1 0 0 0 0)
    (threeDimCoordForm F 1 0 0 0 0 0 0 0 0)

/-- Representative `A₁₅(nm)`: `e₀ ≻ e₀ = e₂ ≻ e₂ = e₁`, `e₂ ≻ e₀ = -2e₁`,
`e₀ ≺ e₀ = e₀ ≺ e₂ = e₂ ≺ e₂ = e₁`, `α(e₀) = e₀`, `α(e₁) = -2e₁`, `α(e₂) = e₂`. -/
@[expose] def threeDimA15 : HomSplitAlgebra F (Fin 3 → F) where
  twist := threeDimLinearMap F 1 0 0 0 (-2) 0 0 0 1
  prec := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 1 0 0 0 0 0 1) 0
  succ := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 0 0 0 0 (-2) 0 1) 0

/-- Representative `A₁₆(m)`: `e₀ ≻ e₀ = e₀ ≻ e₂ = e₂ ≻ e₀ = e₂ ≻ e₂ = e₁`,
`e₀ ≺ e₀ = e₀ ≺ e₂ = e₂ ≺ e₀ = e₂ ≺ e₂ = e₁`, `α = id`. -/
@[expose] def threeDimA16 : HomSplitAlgebra F (Fin 3 → F) where
  twist := LinearMap.id
  prec := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 1 0 0 0 1 0 1) 0
  succ := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 1 0 0 0 1 0 1) 0

/-- Untwisted multiplicative 3-dimensional Hom-rhizaform algebra omitted from the
classification list: `e₀ ≻ e₀ = e₁`, `≺ = 0`, `α = id`. -/
@[expose] def threeDimExtraUntwisted : HomSplitAlgebra F (Fin 3 → F) where
  twist := LinearMap.id
  prec := 0
  succ := threeDimVecBilin F 0 (threeDimCoordForm F 1 0 0 0 0 0 0 0 0) 0

/-- The ten valid 3-dimensional classification representatives
(`A₂, A₆, A₇, A₈, A₉, A₁₁, A₁₂, A₁₃, A₁₅, A₁₆`) indexed by `Fin 10`. -/
@[expose] def threeDimValidRep (η6 η7 η9 : F) : Fin 10 → HomSplitAlgebra F (Fin 3 → F)
  | 0 => threeDimA2 F
  | 1 => threeDimA6 F η6
  | 2 => threeDimA7 F η7
  | 3 => threeDimA8 F
  | 4 => threeDimA9 F η9
  | 5 => threeDimA11 F
  | 6 => threeDimA12 F
  | 7 => threeDimA13 F
  | 8 => threeDimA15 F
  | 9 => threeDimA16 F

/-- All sixteen 3-dimensional algebras `threeDimA1 .. threeDimA16` indexed by `Fin 16`. -/
@[expose] def threeDimAllRep (η4 η6 η7 η9 : F) (i : Fin 16) : HomSplitAlgebra F (Fin 3 → F) :=
  match i.val with
  | 0 => threeDimA1 F
  | 1 => threeDimA2 F
  | 2 => threeDimA3 F
  | 3 => threeDimA4 F η4
  | 4 => threeDimA5 F
  | 5 => threeDimA6 F η6
  | 6 => threeDimA7 F η7
  | 7 => threeDimA8 F
  | 8 => threeDimA9 F η9
  | 9 => threeDimA10 F
  | 10 => threeDimA11 F
  | 11 => threeDimA12 F
  | 12 => threeDimA13 F
  | 13 => threeDimA14 F
  | 14 => threeDimA15 F
  | _ => threeDimA16 F

variable {F}

@[simp, grind =] theorem threeDimA1_twist (x : Fin 3 → F) :
    (threeDimA1 F).twist x = ![x 1, x 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA1]

@[simp, grind =] theorem threeDimA1_prec (x y : Fin 3 → F) :
    (threeDimA1 F).prec x y =
      ![x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1, 0,
        (3 / 2 : F) * x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA1]

@[simp, grind =] theorem threeDimA1_succ (x y : Fin 3 → F) :
    (threeDimA1 F).succ x y =
      ![x 0 * y 1 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1, 0,
        x 0 * y 1 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA1]

@[simp, grind =] theorem threeDimA2_twist (x : Fin 3 → F) :
    (threeDimA2 F).twist x = ![x 1, 0, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA2]

@[simp, grind =] theorem threeDimA2_prec (x y : Fin 3 → F) :
    (threeDimA2 F).prec x y = ![x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1, 0, 0] := by
  ext i; fin_cases i <;> simp [threeDimA2]

@[simp, grind =] theorem threeDimA2_succ (x y : Fin 3 → F) :
    (threeDimA2 F).succ x y = ![x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 1, 0, 0] := by
  ext i; fin_cases i <;> simp [threeDimA2]

@[simp, grind =] theorem threeDimA3_twist (x : Fin 3 → F) :
    (threeDimA3 F).twist x = ![x 1, 0, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA3]

@[simp, grind =] theorem threeDimA3_prec (x y : Fin 3 → F) :
    (threeDimA3 F).prec x y = ![0, x 0 * y 2 + x 1 * y 1 + x 2 * y 1 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA3]

@[simp, grind =] theorem threeDimA3_succ (x y : Fin 3 → F) :
    (threeDimA3 F).succ x y = ![0, x 0 * y 0 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA3]

@[simp, grind =] theorem threeDimA4_twist (η : F) (x : Fin 3 → F) :
    (threeDimA4 F η).twist x = ![x 1, 0, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA4]

@[simp, grind =] theorem threeDimA4_prec (η : F) (x y : Fin 3 → F) :
    (threeDimA4 F η).prec x y = ![0, x 1 * y 1, x 0 * y 0 + η * x 0 * y 1 + x 2 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA4]

@[simp, grind =] theorem threeDimA4_succ (η : F) (x y : Fin 3 → F) :
    (threeDimA4 F η).succ x y =
      ![0, 0, x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + (1 / 4 : F) * x 1 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA4]

@[simp, grind =] theorem threeDimA5_twist (x : Fin 3 → F) :
    (threeDimA5 F).twist x = ![x 0 + x 1, x 1, 0] := by
  ext i; fin_cases i <;> simp [threeDimA5]

@[simp, grind =] theorem threeDimA5_prec (x y : Fin 3 → F) :
    (threeDimA5 F).prec x y = ![0, x 1 * y 1, x 0 * y 0 + x 0 * y 1 + x 2 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA5]

@[simp, grind =] theorem threeDimA5_succ (x y : Fin 3 → F) :
    (threeDimA5 F).succ x y = ![0, 0, x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA5]

@[simp, grind =] theorem threeDimA6_twist (η : F) (x : Fin 3 → F) :
    (threeDimA6 F η).twist x = ![x 0 + x 1, x 1, 0] := by
  ext i; fin_cases i <;> simp [threeDimA6]

@[simp, grind =] theorem threeDimA6_prec (η : F) (x y : Fin 3 → F) :
    (threeDimA6 F η).prec x y =
      ![x 0 * y 2 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + η * x 2 * y 2,
        x 0 * y 2 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA6]

@[simp, grind =] theorem threeDimA6_succ (η : F) (x y : Fin 3 → F) :
    (threeDimA6 F η).succ x y =
      ![x 0 * y 2 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1,
        x 0 * y 2 + x 1 * y 2 - x 2 * y 0 + x 2 * y 1 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA6]; ring

@[simp, grind =] theorem threeDimA7_twist (η : F) (x : Fin 3 → F) :
    (threeDimA7 F η).twist x = ![x 0 + x 1, x 1, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA7]

@[simp, grind =] theorem threeDimA7_prec (η : F) (x y : Fin 3 → F) :
    (threeDimA7 F η).prec x y =
      ![0, 0, x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + η * x 1 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA7]

@[simp, grind =] theorem threeDimA7_succ (η : F) (x y : Fin 3 → F) :
    (threeDimA7 F η).succ x y =
      ![0, 0, x 0 * y 0 + x 0 * y 1 + x 1 * y 0 - x 1 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA7]; ring

@[simp, grind =] theorem threeDimA8_twist (x : Fin 3 → F) :
    (threeDimA8 F).twist x = ![x 0 + x 1, x 1 + x 2, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA8]

@[simp, grind =] theorem threeDimA8_prec (x y : Fin 3 → F) :
    (threeDimA8 F).prec x y =
      ![0, x 0 * y 2 + x 2 * y 0 + (1 / 4 : F) * x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA8]

@[simp, grind =] theorem threeDimA8_succ (x y : Fin 3 → F) :
    (threeDimA8 F).succ x y = ![0, x 0 * y 2 - x 2 * y 0 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA8]; ring

@[simp, grind =] theorem threeDimA9_twist (η : F) (x : Fin 3 → F) :
    (threeDimA9 F η).twist x = ![x 0, x 1, 0] := by
  ext i; fin_cases i <;> simp [threeDimA9]

@[simp, grind =] theorem threeDimA9_prec (η : F) (x y : Fin 3 → F) :
    (threeDimA9 F η).prec x y =
      ![0, -x 0 * y 2 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + (1 / 2 : F) * x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA9]

@[simp, grind =] theorem threeDimA9_succ (η : F) (x y : Fin 3 → F) :
    (threeDimA9 F η).succ x y =
      ![0, x 0 * y 0 + x 0 * y 2 + x 1 * y 2 - x 2 * y 1 + η * x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA9]; ring

@[simp, grind =] theorem threeDimA10_twist (x : Fin 3 → F) :
    (threeDimA10 F).twist x = ![x 0, x 1, 0] := by
  ext i; fin_cases i <;> simp [threeDimA10]

@[simp, grind =] theorem threeDimA10_prec (x y : Fin 3 → F) :
    (threeDimA10 F).prec x y = ![0, x 0 * y 1, x 1 * y 0 - 2 * x 1 * y 1 + x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA10]; ring

@[simp, grind =] theorem threeDimA10_succ (x y : Fin 3 → F) :
    (threeDimA10 F).succ x y = ![0, 0, x 0 * y 1 - x 1 * y 0 + x 1 * y 1 + x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA10]; ring

@[simp, grind =] theorem threeDimA11_twist (x : Fin 3 → F) :
    (threeDimA11 F).twist x = ![x 0, 0, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA11]

@[simp, grind =] theorem threeDimA11_prec (x y : Fin 3 → F) :
    (threeDimA11 F).prec x y =
      ![x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 1 + x 2 * y 2, 0, 0] := by
  ext i; fin_cases i <;> simp [threeDimA11]

@[simp, grind =] theorem threeDimA11_succ (x y : Fin 3 → F) :
    (threeDimA11 F).succ x y =
      ![x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1, 0, 0] := by
  ext i; fin_cases i <;> simp [threeDimA11]

@[simp, grind =] theorem threeDimA12_twist (x : Fin 3 → F) :
    (threeDimA12 F).twist x = ![x 0, 0, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA12]

@[simp, grind =] theorem threeDimA12_prec (x y : Fin 3 → F) :
    (threeDimA12 F).prec x y =
      ![0, x 0 * y 0 + x 0 * y 2 + x 1 * y 1 + x 2 * y 0 - x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA12]; ring

@[simp, grind =] theorem threeDimA12_succ (x y : Fin 3 → F) :
    (threeDimA12 F).succ x y =
      ![0, x 0 * y 0 + x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA12]

@[simp, grind =] theorem threeDimA13_twist (x : Fin 3 → F) :
    (threeDimA13 F).twist x = ![0, x 1, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA13]

@[simp, grind =] theorem threeDimA13_prec (x y : Fin 3 → F) :
    (threeDimA13 F).prec x y = ![x 0 * y 0 + x 1 * y 1, 0, x 0 * y 0 - x 1 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA13]; ring

@[simp, grind =] theorem threeDimA13_succ (x y : Fin 3 → F) :
    (threeDimA13 F).succ x y = ![x 0 * y 0 + x 1 * y 1, 0, x 0 * y 0 + x 1 * y 1] := by
  ext i; fin_cases i <;> simp [threeDimA13]

@[simp, grind =] theorem threeDimA14_twist (x : Fin 3 → F) :
    (threeDimA14 F).twist x = ![0, x 1, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA14]

@[simp, grind =] theorem threeDimA14_prec (x y : Fin 3 → F) :
    (threeDimA14 F).prec x y = ![x 0 * y 0, x 1 * y 1, x 0 * y 0] := by
  ext i; fin_cases i <;> simp [threeDimA14]

@[simp, grind =] theorem threeDimA14_succ (x y : Fin 3 → F) :
    (threeDimA14 F).succ x y = ![x 0 * y 0, x 1 * y 1, x 0 * y 0] := by
  ext i; fin_cases i <;> simp [threeDimA14]

@[simp, grind =] theorem threeDimA15_twist (x : Fin 3 → F) :
    (threeDimA15 F).twist x = ![x 0, -2 * x 1, x 2] := by
  ext i; fin_cases i <;> simp [threeDimA15]

@[simp, grind =] theorem threeDimA15_prec (x y : Fin 3 → F) :
    (threeDimA15 F).prec x y = ![0, x 0 * y 0 + x 0 * y 2 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA15]

@[simp, grind =] theorem threeDimA15_succ (x y : Fin 3 → F) :
    (threeDimA15 F).succ x y = ![0, x 0 * y 0 - 2 * x 2 * y 0 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA15]; ring

@[simp, grind =] theorem threeDimA16_twist (x : Fin 3 → F) :
    (threeDimA16 F).twist x = x := rfl

@[simp, grind =] theorem threeDimA16_prec (x y : Fin 3 → F) :
    (threeDimA16 F).prec x y = ![0, x 0 * y 0 + x 0 * y 2 + x 2 * y 0 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA16]

@[simp, grind =] theorem threeDimA16_succ (x y : Fin 3 → F) :
    (threeDimA16 F).succ x y = ![0, x 0 * y 0 + x 0 * y 2 + x 2 * y 0 + x 2 * y 2, 0] := by
  ext i; fin_cases i <;> simp [threeDimA16]

@[simp, grind =] theorem threeDimExtraUntwisted_twist (x : Fin 3 → F) :
    (threeDimExtraUntwisted F).twist x = x := rfl

@[simp, grind =] theorem threeDimExtraUntwisted_prec (x y : Fin 3 → F) :
    (threeDimExtraUntwisted F).prec x y = 0 := rfl

@[simp, grind =] theorem threeDimExtraUntwisted_succ (x y : Fin 3 → F) :
    (threeDimExtraUntwisted F).succ x y = ![0, x 0 * y 0, 0] := by
  ext i; fin_cases i <;> simp [threeDimExtraUntwisted]

end ThreeDimAlgebras

/-! ### 3. Validity and Multiplicativity Analysis of the Ten Valid Algebras -/

section ValidRepresentatives

variable {F : Type u} [Field F]

/-- `threeDimA2 F` is a multiplicative Hom-rhizaform algebra over any field `F`. -/
instance instIsHomRhizaform_threeDimA2 : (threeDimA2 F).IsHomRhizaform where
  map_prec x y := by ext i; fin_cases i <;> simp
  map_succ x y := by ext i; fin_cases i <;> simp
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA16 F` is a multiplicative Hom-rhizaform algebra over any field `F`. -/
instance instIsHomRhizaform_threeDimA16 : (threeDimA16 F).IsHomRhizaform where
  map_prec _ _ := rfl
  map_succ _ _ := rfl
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimExtraUntwisted F` is a multiplicative Hom-rhizaform algebra over any field `F`. -/
instance instIsHomRhizaform_threeDimExtraUntwisted : (threeDimExtraUntwisted F).IsHomRhizaform where
  map_prec _ _ := by simp
  map_succ _ _ := rfl
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total _ _ _ := by simp
  succ_prec _ _ _ := by simp

/-- `threeDimA6 F η` is a weak Hom-rhizaform algebra for every `η : F`. -/
instance instIsWeakHomRhizaform_threeDimA6 (η : F) : (threeDimA6 F η).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA7 F η` is a weak Hom-rhizaform algebra for every `η : F`. -/
instance instIsWeakHomRhizaform_threeDimA7 (η : F) : (threeDimA7 F η).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA8 F` is a weak Hom-rhizaform algebra over any field `F`. -/
instance instIsWeakHomRhizaform_threeDimA8 : (threeDimA8 F).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA9 F η` is a weak Hom-rhizaform algebra for every `η : F`. -/
instance instIsWeakHomRhizaform_threeDimA9 (η : F) : (threeDimA9 F η).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA11 F` is a weak Hom-rhizaform algebra over any field `F`. -/
instance instIsWeakHomRhizaform_threeDimA11 : (threeDimA11 F).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA12 F` is a weak Hom-rhizaform algebra over any field `F`. -/
instance instIsWeakHomRhizaform_threeDimA12 : (threeDimA12 F).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA13 F` is a weak Hom-rhizaform algebra over any field `F`. -/
instance instIsWeakHomRhizaform_threeDimA13 : (threeDimA13 F).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA15 F` is a weak Hom-rhizaform algebra over any field `F`. -/
instance instIsWeakHomRhizaform_threeDimA15 : (threeDimA15 F).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `threeDimA6 F η` is not multiplicative for any `η : F`. -/
theorem threeDimA6_not_isMultiplicativeSplit (η : F) :
    ¬ (threeDimA6 F η).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![0, 0, 1]) 1
  simp at heq

/-- `threeDimA7 F η` is not multiplicative for any `η : F`. -/
theorem threeDimA7_not_isMultiplicativeSplit (η : F) :
    ¬ (threeDimA7 F η).IsMultiplicativeSplit := by
  intro h
  have heq : (1 : F) = 1 + 1 := by
    simpa using congrFun (h.map_succ ![1, 0, 0] ![0, 1, 0]) 2
  exact one_ne_zero (left_eq_add.mp heq)

/-- `threeDimA8 F` is not multiplicative over any field `F`. -/
theorem threeDimA8_not_isMultiplicativeSplit : ¬ (threeDimA8 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![0, 0, 1]) 0
  simp at heq

/-- `threeDimA9 F η` is not multiplicative for any `η : F`. -/
theorem threeDimA9_not_isMultiplicativeSplit (η : F) :
    ¬ (threeDimA9 F η).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![0, 0, 1]) 1
  simp at heq

/-- `threeDimA11 F` is not multiplicative over any field `F`. -/
theorem threeDimA11_not_isMultiplicativeSplit : ¬ (threeDimA11 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![0, 1, 0]) 0
  simp at heq

/-- `threeDimA12 F` is not multiplicative over any field `F`. -/
theorem threeDimA12_not_isMultiplicativeSplit : ¬ (threeDimA12 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![1, 0, 0]) 1
  simp at heq

/-- `threeDimA13 F` is not multiplicative over any field `F`. -/
theorem threeDimA13_not_isMultiplicativeSplit : ¬ (threeDimA13 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![0, 1, 0] ![0, 1, 0]) 0
  simp at heq

/-- `threeDimA15 F` is not multiplicative over any characteristic-`0` field `F`. -/
theorem threeDimA15_not_isMultiplicativeSplit [CharZero F] :
    ¬ (threeDimA15 F).IsMultiplicativeSplit := by
  intro h
  have heq : (-2 : F) = 1 := by
    simpa using congrFun (h.map_succ ![1, 0, 0] ![1, 0, 0]) 1
  have h3 : (3 : F) = 0 := by
    calc (3 : F) = 1 - (-2) := by norm_num
      _ = 0 := sub_eq_zero.mpr heq.symm
  exact (by norm_num : (3 : F) ≠ 0) h3

end ValidRepresentatives

/-! ### 4. Disproofs of the Six Invalid Algebras (`A₁, A₃, A₄, A₅, A₁₀, A₁₄`) -/

section InvalidAlgebras

variable {F : Type u} [Field F]

/-- `threeDimA1 F` fails the weak Hom-rhizaform identities over every field `F`. -/
theorem threeDimA1_not_isWeakHomRhizaform : ¬ (threeDimA1 F).IsWeakHomRhizaform := by
  intro h
  have heq := congrFun (h.succ_prec ![0, 1, 0] ![0, 1, 0] ![0, 0, 1]) 0
  simp at heq

/-- `threeDimA1 F` is not multiplicative over any field `F` (despite its `(m)` label). -/
theorem threeDimA1_not_isMultiplicativeSplit : ¬ (threeDimA1 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![0, 1, 0]) 1
  simp at heq

/-- `threeDimA3 F` fails the weak Hom-rhizaform identities over every field `F`. -/
theorem threeDimA3_not_isWeakHomRhizaform : ¬ (threeDimA3 F).IsWeakHomRhizaform := by
  intro h
  have heq := congrFun (h.prec_total ![0, 0, 1] ![1, 0, 0] ![1, 0, 0]) 1
  simp at heq

/-- `threeDimA3 F` is not multiplicative over any field `F`. -/
theorem threeDimA3_not_isMultiplicativeSplit : ¬ (threeDimA3 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![1, 0, 0]) 0
  simp at heq

/-- `threeDimA4 F η` fails the weak Hom-rhizaform identities for every `η : F`. -/
theorem threeDimA4_not_isWeakHomRhizaform (η : F) : ¬ (threeDimA4 F η).IsWeakHomRhizaform := by
  intro h
  have heq := congrFun (h.total_succ ![0, 1, 0] ![0, 1, 0] ![0, 1, 0]) 2
  simp at heq

/-- `threeDimA4 F η` is not multiplicative for any `η : F`. -/
theorem threeDimA4_not_isMultiplicativeSplit (η : F) :
    ¬ (threeDimA4 F η).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_prec ![0, 1, 0] ![0, 1, 0]) 0
  simp at heq

/-- `threeDimA5 F` fails the weak Hom-rhizaform identities over every field `F`. -/
theorem threeDimA5_not_isWeakHomRhizaform : ¬ (threeDimA5 F).IsWeakHomRhizaform := by
  intro h
  have heq := congrFun (h.succ_prec ![0, 1, 0] ![1, 0, 0] ![0, 1, 0]) 2
  simp at heq

/-- `threeDimA5 F` is not multiplicative over any field `F`. -/
theorem threeDimA5_not_isMultiplicativeSplit : ¬ (threeDimA5 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![0, 1, 0]) 2
  simp at heq

/-- `threeDimA10 F` fails the weak Hom-rhizaform identities over every field `F`. -/
theorem threeDimA10_not_isWeakHomRhizaform : ¬ (threeDimA10 F).IsWeakHomRhizaform := by
  intro h
  have heq := congrFun (h.succ_prec ![1, 0, 0] ![1, 0, 0] ![0, 1, 0]) 2
  simp at heq

/-- `threeDimA10 F` is not multiplicative over any field `F`. -/
theorem threeDimA10_not_isMultiplicativeSplit : ¬ (threeDimA10 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![0, 1, 0]) 2
  simp at heq

/-- `threeDimA14 F` fails the weak Hom-rhizaform identities over every field `F`. -/
theorem threeDimA14_not_isWeakHomRhizaform : ¬ (threeDimA14 F).IsWeakHomRhizaform := by
  intro h
  have h1 : (1 : F) = -1 := by
    simpa using congrFun (h.succ_prec ![0, 1, 0] ![0, 1, 0] ![0, 1, 0]) 1
  have h2 : (1 : F) + 1 = -1 := by
    simpa using congrFun (h.total_succ ![0, 1, 0] ![0, 1, 0] ![0, 1, 0]) 1
  have h0 : (-1 : F) + 1 = -1 := Eq.trans (congrArg (· + (1 : F)) h1.symm) h2
  rw [neg_add_cancel] at h0
  exact one_ne_zero (neg_eq_zero.mp h0.symm)

/-- `threeDimA14 F` is not multiplicative over any field `F`. -/
theorem threeDimA14_not_isMultiplicativeSplit : ¬ (threeDimA14 F).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0, 0] ![1, 0, 0]) 2
  simp at heq

end InvalidAlgebras

/-! ### 5. Pairwise Non-Isomorphism, Parameter Uniqueness, and Incompleteness Witness -/

section ClassificationInvariants

variable {F : Type u} [Field F]

private theorem equiv_twist_id_fwd {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) (h : D₁.twist = LinearMap.id) :
    D₂.twist = LinearMap.id := by
  ext y
  simpa [e.map_twist] using congrArg e (LinearMap.congr_fun h (e.symm y))

private theorem equiv_twist_id_iff {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) : D₁.twist = LinearMap.id ↔ D₂.twist = LinearMap.id :=
  ⟨equiv_twist_id_fwd e, equiv_twist_id_fwd e.symm⟩

private theorem equiv_twist_inj_fwd {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) (hinj : Function.Injective D₁.twist) :
    Function.Injective D₂.twist := by
  intro y₁ y₂ h
  have h' : D₁.twist (e.symm y₁) = D₁.twist (e.symm y₂) :=
    e.toLinearEquiv.injective (by simpa [e.map_twist] using h)
  simpa using congrArg e (hinj h')

private theorem equiv_twist_inj_iff {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    Function.Injective D₁.twist ↔ Function.Injective D₂.twist :=
  ⟨equiv_twist_inj_fwd e, equiv_twist_inj_fwd e.symm⟩

private theorem equiv_twist_idem_fwd {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) (h : ∀ x, D₁.twist (D₁.twist x) = D₁.twist x) :
    ∀ y, D₂.twist (D₂.twist y) = D₂.twist y := by
  intro y
  simpa [e.map_twist] using congrArg e (h (e.symm y))

private theorem equiv_twist_idem_iff {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    (∀ x, D₁.twist (D₁.twist x) = D₁.twist x) ↔
      (∀ y, D₂.twist (D₂.twist y) = D₂.twist y) :=
  ⟨equiv_twist_idem_fwd e, equiv_twist_idem_fwd e.symm⟩

private theorem equiv_twist_unip2_fwd {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂)
    (h : ∀ x, D₁.twist (D₁.twist x) + x = D₁.twist x + D₁.twist x) :
    ∀ y, D₂.twist (D₂.twist y) + y = D₂.twist y + D₂.twist y := by
  intro y
  simpa [e.map_twist] using congrArg e (h (e.symm y))

private theorem equiv_twist_unip2_iff {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    (∀ x, D₁.twist (D₁.twist x) + x = D₁.twist x + D₁.twist x) ↔
      (∀ y, D₂.twist (D₂.twist y) + y = D₂.twist y + D₂.twist y) :=
  ⟨equiv_twist_unip2_fwd e, equiv_twist_unip2_fwd e.symm⟩

private theorem equiv_twist_unip3_fwd {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂)
    (h : ∀ x, D₁.twist (D₁.twist (D₁.twist x)) + (D₁.twist x + D₁.twist x + D₁.twist x) =
        D₁.twist (D₁.twist x) + D₁.twist (D₁.twist x) + D₁.twist (D₁.twist x) + x) :
    ∀ y, D₂.twist (D₂.twist (D₂.twist y)) + (D₂.twist y + D₂.twist y + D₂.twist y) =
      D₂.twist (D₂.twist y) + D₂.twist (D₂.twist y) + D₂.twist (D₂.twist y) + y := by
  intro y
  simpa [e.map_twist] using congrArg e (h (e.symm y))

private theorem equiv_twist_unip3_iff {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    (∀ x, D₁.twist (D₁.twist (D₁.twist x)) + (D₁.twist x + D₁.twist x + D₁.twist x) =
        D₁.twist (D₁.twist x) + D₁.twist (D₁.twist x) + D₁.twist (D₁.twist x) + x) ↔
      (∀ y, D₂.twist (D₂.twist (D₂.twist y)) + (D₂.twist y + D₂.twist y + D₂.twist y) =
        D₂.twist (D₂.twist y) + D₂.twist (D₂.twist y) + D₂.twist (D₂.twist y) + y) :=
  ⟨equiv_twist_unip3_fwd e, equiv_twist_unip3_fwd e.symm⟩

private theorem equiv_twist_succ_zero_fwd {A : Type v} {B : Type w} [AddCommGroup A]
    [Module F A] [AddCommGroup B] [Module F B]
    {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) (h : ∀ x y, D₁.twist (D₁.succ x y) = 0) :
    ∀ x y, D₂.twist (D₂.succ x y) = 0 := by
  intro y₁ y₂
  simpa [e.map_twist, e.map_succ] using congrArg e (h (e.symm y₁) (e.symm y₂))

private theorem equiv_twist_succ_zero_iff {A : Type v} {B : Type w} [AddCommGroup A]
    [Module F A] [AddCommGroup B] [Module F B]
    {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    (∀ x y, D₁.twist (D₁.succ x y) = 0) ↔ (∀ x y, D₂.twist (D₂.succ x y) = 0) :=
  ⟨equiv_twist_succ_zero_fwd e, equiv_twist_succ_zero_fwd e.symm⟩

private theorem equiv_succ_twist_zero_fwd {A : Type v} {B : Type w} [AddCommGroup A]
    [Module F A] [AddCommGroup B] [Module F B]
    {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) (h : ∀ x y, D₁.succ (D₁.twist x) (D₁.twist y) = 0) :
    ∀ x y, D₂.succ (D₂.twist x) (D₂.twist y) = 0 := by
  intro y₁ y₂
  simpa [e.map_succ, e.map_twist] using congrArg e (h (e.symm y₁) (e.symm y₂))

private theorem equiv_succ_twist_zero_iff {A : Type v} {B : Type w} [AddCommGroup A]
    [Module F A] [AddCommGroup B] [Module F B]
    {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    (∀ x y, D₁.succ (D₁.twist x) (D₁.twist y) = 0) ↔
      (∀ x y, D₂.succ (D₂.twist x) (D₂.twist y) = 0) :=
  ⟨equiv_succ_twist_zero_fwd e, equiv_succ_twist_zero_fwd e.symm⟩

private theorem equiv_prec_twist_zero_fwd {A : Type v} {B : Type w} [AddCommGroup A]
    [Module F A] [AddCommGroup B] [Module F B]
    {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) (h : ∀ x y, D₁.prec (D₁.twist x) (D₁.twist y) = 0) :
    ∀ x y, D₂.prec (D₂.twist x) (D₂.twist y) = 0 := by
  intro y₁ y₂
  simpa [e.map_prec, e.map_twist] using congrArg e (h (e.symm y₁) (e.symm y₂))

private theorem equiv_prec_twist_zero_iff {A : Type v} {B : Type w} [AddCommGroup A]
    [Module F A] [AddCommGroup B] [Module F B]
    {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    (∀ x y, D₁.prec (D₁.twist x) (D₁.twist y) = 0) ↔
      (∀ x y, D₂.prec (D₂.twist x) (D₂.twist y) = 0) :=
  ⟨equiv_prec_twist_zero_fwd e, equiv_prec_twist_zero_fwd e.symm⟩

private theorem equiv_prec_zero_fwd {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) (h : ∀ x y, D₁.prec x y = 0) : ∀ x y, D₂.prec x y = 0 := by
  intro y₁ y₂
  simpa [e.map_prec] using congrArg e (h (e.symm y₁) (e.symm y₂))

private theorem equiv_prec_zero_iff {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) :
    (∀ x y, D₁.prec x y = 0) ↔ (∀ x y, D₂.prec x y = 0) :=
  ⟨equiv_prec_zero_fwd e, equiv_prec_zero_fwd e.symm⟩

private noncomputable def validInvTag {A : Type v} [AddCommGroup A] [Module F A]
    (D : HomSplitAlgebra F A) : Fin 10 := by
  classical
  exact
    if D.IsMultiplicativeSplit then
      if D.twist = LinearMap.id then 9 else 0
    else if Function.Injective D.twist then
      if (∀ x, D.twist (D.twist x) + x = D.twist x + D.twist x) then 2
      else if (∀ x, D.twist (D.twist (D.twist x)) + (D.twist x + D.twist x + D.twist x) =
          D.twist (D.twist x) + D.twist (D.twist x) + D.twist (D.twist x) + x) then 3
      else 8
    else if ¬ (∀ x, D.twist (D.twist x) = D.twist x) then 1
    else if (∀ x y, D.prec (D.twist x) (D.twist y) = 0) then 4
    else if (∀ x y, D.succ (D.twist x) (D.twist y) = 0) then 5
    else if (∀ x y, D.twist (D.succ x y) = 0) then 6
    else 7

private theorem validInvTag_congr {A : Type v} {B : Type w} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {D₁ : HomSplitAlgebra F A} {D₂ : HomSplitAlgebra F B}
    (e : HomSplitEquiv D₁ D₂) : validInvTag (F := F) D₁ = validInvTag (F := F) D₂ := by
  classical
  simp only [validInvTag, e.isMultiplicativeSplit_iff, equiv_twist_id_iff e,
    equiv_twist_inj_iff e, equiv_twist_idem_iff e, equiv_twist_unip2_iff e,
    equiv_twist_unip3_iff e, equiv_prec_twist_zero_iff e, equiv_succ_twist_zero_iff e,
    equiv_twist_succ_zero_iff e]

private theorem validInvTag_threeDimValidRep [CharZero F] (η6 η7 η9 : F) (i : Fin 10) :
    validInvTag (F := F) (threeDimValidRep F η6 η7 η9 i) = i := by
  classical
  fin_cases i <;> dsimp [threeDimValidRep, validInvTag]
  · have h1 : (threeDimA2 F).IsMultiplicativeSplit :=
      instIsHomRhizaform_threeDimA2.toIsMultiplicativeSplit
    have h2 : (threeDimA2 F).twist ≠ LinearMap.id := fun h ↦ by
      have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0; simp at h0
    simp only [eq_true h1, eq_false h2, ite_true, ite_false]
  · have h1 : ¬ (threeDimA6 F η6).IsMultiplicativeSplit :=
      threeDimA6_not_isMultiplicativeSplit η6
    have h2 : ¬ Function.Injective (threeDimA6 F η6).twist := fun hinj ↦ by
      have h0 : (threeDimA6 F η6).twist ![0, 0, 1] = (threeDimA6 F η6).twist 0 := by
        ext k; fin_cases k <;> simp
      have h2 := congrFun (hinj h0) 2; simp at h2
    have h3 : ¬ (∀ x, (threeDimA6 F η6).twist ((threeDimA6 F η6).twist x) =
        (threeDimA6 F η6).twist x) := fun h ↦ by
      have h0 : (1 : F) + 1 = 1 := by simpa using congrFun (h ![0, 1, 0]) 0
      exact one_ne_zero (add_eq_left.mp h0)
    simp only [eq_false h1, eq_false h2, eq_true h3, ite_false, ite_true]
  · have h1 : ¬ (threeDimA7 F η7).IsMultiplicativeSplit :=
      threeDimA7_not_isMultiplicativeSplit η7
    have h2 : Function.Injective (threeDimA7 F η7).twist := fun x y heq ↦ by
      have hk2 : x 2 = y 2 := by simpa using congrFun heq 2
      have hk1 : x 1 = y 1 := by simpa using congrFun heq 1
      have hk0 : x 0 + x 1 = y 0 + y 1 := by simpa using congrFun heq 0
      have hk0' : x 0 + y 1 = y 0 + y 1 := by simpa [hk1] using hk0
      ext k; fin_cases k
      · exact add_right_cancel hk0'
      · exact hk1
      · exact hk2
    have h3 : ∀ x, (threeDimA7 F η7).twist ((threeDimA7 F η7).twist x) + x =
        (threeDimA7 F η7).twist x + (threeDimA7 F η7).twist x := fun x ↦ by
      ext k; fin_cases k <;> simp; ring
    simp only [eq_false h1, eq_true h2, eq_true h3, ite_false, ite_true]
  · have h1 : ¬ (threeDimA8 F).IsMultiplicativeSplit := threeDimA8_not_isMultiplicativeSplit
    have h2 : Function.Injective (threeDimA8 F).twist := fun x y heq ↦ by
      have hk2 : x 2 = y 2 := by simpa using congrFun heq 2
      have hk10 : x 1 + x 2 = y 1 + y 2 := by simpa using congrFun heq 1
      have hk1 : x 1 = y 1 :=
        add_right_cancel (by simpa [hk2] using hk10 : x 1 + y 2 = y 1 + y 2)
      have hk00 : x 0 + x 1 = y 0 + y 1 := by simpa using congrFun heq 0
      have hk0 : x 0 = y 0 :=
        add_right_cancel (by simpa [hk1] using hk00 : x 0 + y 1 = y 0 + y 1)
      ext k; fin_cases k
      · exact hk0
      · exact hk1
      · exact hk2
    have h3 : ¬ (∀ x, (threeDimA8 F).twist ((threeDimA8 F).twist x) + x =
        (threeDimA8 F).twist x + (threeDimA8 F).twist x) := fun h ↦ by
      have h0 := congrFun (h ![0, 0, 1]) 0; simp at h0
    have h4 : ∀ x, (threeDimA8 F).twist ((threeDimA8 F).twist ((threeDimA8 F).twist x)) +
        ((threeDimA8 F).twist x + (threeDimA8 F).twist x + (threeDimA8 F).twist x) =
        (threeDimA8 F).twist ((threeDimA8 F).twist x) +
        (threeDimA8 F).twist ((threeDimA8 F).twist x) +
        (threeDimA8 F).twist ((threeDimA8 F).twist x) + x := fun x ↦ by
      ext k; fin_cases k <;> simp <;> ring
    simp only [eq_false h1, eq_true h2, eq_false h3, eq_true h4, ite_false, ite_true]
  · have h1 : ¬ (threeDimA9 F η9).IsMultiplicativeSplit :=
      threeDimA9_not_isMultiplicativeSplit η9
    have h2 : ¬ Function.Injective (threeDimA9 F η9).twist := fun hinj ↦ by
      have h0 : (threeDimA9 F η9).twist ![0, 0, 1] = (threeDimA9 F η9).twist 0 := by
        ext k; fin_cases k <;> simp
      have h2 := congrFun (hinj h0) 2; simp at h2
    have h3 : ∀ x, (threeDimA9 F η9).twist ((threeDimA9 F η9).twist x) =
        (threeDimA9 F η9).twist x := fun x ↦ by ext k; fin_cases k <;> simp
    have h4 : ∀ x y, (threeDimA9 F η9).prec ((threeDimA9 F η9).twist x)
        ((threeDimA9 F η9).twist y) = 0 := fun x y ↦ by ext k; fin_cases k <;> simp
    simp only [eq_false h1, eq_false h2, eq_true h3, not_true_eq_false, eq_true h4,
      ite_false, ite_true]
  · have h1 : ¬ (threeDimA11 F).IsMultiplicativeSplit := threeDimA11_not_isMultiplicativeSplit
    have h2 : ¬ Function.Injective (threeDimA11 F).twist := fun hinj ↦ by
      have h0 : (threeDimA11 F).twist ![0, 1, 0] = (threeDimA11 F).twist 0 := by
        ext k; fin_cases k <;> simp
      have hk1 := congrFun (hinj h0) 1; simp at hk1
    have h3 : ∀ x, (threeDimA11 F).twist ((threeDimA11 F).twist x) =
        (threeDimA11 F).twist x := fun x ↦ by ext k; fin_cases k <;> simp
    have h4 : ¬ (∀ x y, (threeDimA11 F).prec ((threeDimA11 F).twist x)
        ((threeDimA11 F).twist y) = 0) := fun h ↦ by
      have h0 := congrFun (h ![0, 0, 1] ![0, 0, 1]) 0; simp at h0
    have h5 : ∀ x y, (threeDimA11 F).succ ((threeDimA11 F).twist x)
        ((threeDimA11 F).twist y) = 0 := fun x y ↦ by ext k; fin_cases k <;> simp
    simp only [eq_false h1, eq_false h2, eq_true h3, not_true_eq_false, eq_false h4, eq_true h5,
      ite_false, ite_true]
  · have h1 : ¬ (threeDimA12 F).IsMultiplicativeSplit := threeDimA12_not_isMultiplicativeSplit
    have h2 : ¬ Function.Injective (threeDimA12 F).twist := fun hinj ↦ by
      have h0 : (threeDimA12 F).twist ![0, 1, 0] = (threeDimA12 F).twist 0 := by
        ext k; fin_cases k <;> simp
      have hk1 := congrFun (hinj h0) 1; simp at hk1
    have h3 : ∀ x, (threeDimA12 F).twist ((threeDimA12 F).twist x) =
        (threeDimA12 F).twist x := fun x ↦ by ext k; fin_cases k <;> simp
    have h4 : ¬ (∀ x y, (threeDimA12 F).prec ((threeDimA12 F).twist x)
        ((threeDimA12 F).twist y) = 0) := fun h ↦ by
      have hk1 := congrFun (h ![1, 0, 0] ![1, 0, 0]) 1; simp at hk1
    have h5 : ¬ (∀ x y, (threeDimA12 F).succ ((threeDimA12 F).twist x)
        ((threeDimA12 F).twist y) = 0) := fun h ↦ by
      have hk1 := congrFun (h ![1, 0, 0] ![1, 0, 0]) 1; simp at hk1
    have h6 : ∀ x y, (threeDimA12 F).twist ((threeDimA12 F).succ x y) = 0 := fun x y ↦ by
      ext k; fin_cases k <;> simp
    simp only [eq_false h1, eq_false h2, eq_true h3, not_true_eq_false, eq_false h4, eq_false h5,
      eq_true h6, ite_false, ite_true]
  · have h1 : ¬ (threeDimA13 F).IsMultiplicativeSplit := threeDimA13_not_isMultiplicativeSplit
    have h2 : ¬ Function.Injective (threeDimA13 F).twist := fun hinj ↦ by
      have h0 : (threeDimA13 F).twist ![1, 0, 0] = (threeDimA13 F).twist 0 := by
        ext k; fin_cases k <;> simp
      have hk0 := congrFun (hinj h0) 0; simp at hk0
    have h3 : ∀ x, (threeDimA13 F).twist ((threeDimA13 F).twist x) =
        (threeDimA13 F).twist x := fun x ↦ by ext k; fin_cases k <;> simp
    have h4 : ¬ (∀ x y, (threeDimA13 F).prec ((threeDimA13 F).twist x)
        ((threeDimA13 F).twist y) = 0) := fun h ↦ by
      have h0 := congrFun (h ![0, 1, 0] ![0, 1, 0]) 0; simp at h0
    have h5 : ¬ (∀ x y, (threeDimA13 F).succ ((threeDimA13 F).twist x)
        ((threeDimA13 F).twist y) = 0) := fun h ↦ by
      have h0 := congrFun (h ![0, 1, 0] ![0, 1, 0]) 0; simp at h0
    have h6 : ¬ (∀ x y, (threeDimA13 F).twist ((threeDimA13 F).succ x y) = 0) := fun h ↦ by
      have h2 := congrFun (h ![1, 0, 0] ![1, 0, 0]) 2; simp at h2
    simp only [eq_false h1, eq_false h2, eq_true h3, not_true_eq_false, eq_false h4, eq_false h5,
      eq_false h6, ite_false]
  · have h1 : ¬ (threeDimA15 F).IsMultiplicativeSplit := threeDimA15_not_isMultiplicativeSplit
    have h2 : Function.Injective (threeDimA15 F).twist := fun x y heq ↦ by
      have hk0 : x 0 = y 0 := by simpa using congrFun heq 0
      have hk1' : -2 * x 1 = -2 * y 1 := by simpa using congrFun heq 1
      have hk1 : x 1 = y 1 := mul_left_cancel₀ (by norm_num : (-2 : F) ≠ 0) hk1'
      have hk2 : x 2 = y 2 := by simpa using congrFun heq 2
      ext k; fin_cases k <;> assumption
    have h3 : ¬ (∀ x, (threeDimA15 F).twist ((threeDimA15 F).twist x) + x =
        (threeDimA15 F).twist x + (threeDimA15 F).twist x) := fun h ↦ by
      have h1' : (-2 : F) * (-2) + 1 = -2 + -2 := by simpa using congrFun (h ![0, 1, 0]) 1
      have h9 : (9 : F) = 0 := by
        calc (9 : F) = (-2 * (-2) + 1) - (-2 + -2) := by norm_num
          _ = 0 := sub_eq_zero.mpr h1'
      exact (by norm_num : (9 : F) ≠ 0) h9
    have h4 : ¬ (∀ x, (threeDimA15 F).twist ((threeDimA15 F).twist ((threeDimA15 F).twist x)) +
        ((threeDimA15 F).twist x + (threeDimA15 F).twist x + (threeDimA15 F).twist x) =
        (threeDimA15 F).twist ((threeDimA15 F).twist x) +
        (threeDimA15 F).twist ((threeDimA15 F).twist x) +
        (threeDimA15 F).twist ((threeDimA15 F).twist x) + x) := fun h ↦ by
      have h1' : (-2 : F) * (-2 * (-2)) + (-2 + -2 + -2) =
          -2 * (-2) + -2 * (-2) + -2 * (-2) + 1 := by simpa using congrFun (h ![0, 1, 0]) 1
      have h27 : (27 : F) = 0 := by
        calc (27 : F) = (-2 * (-2) + -2 * (-2) + -2 * (-2) + 1) -
            (-2 * (-2 * (-2)) + (-2 + -2 + -2)) := by norm_num
          _ = 0 := sub_eq_zero.mpr h1'.symm
      exact (by norm_num : (27 : F) ≠ 0) h27
    simp only [eq_false h1, eq_true h2, eq_false h3, eq_false h4, ite_false, ite_true]
  · have h1 : (threeDimA16 F).IsMultiplicativeSplit :=
      instIsHomRhizaform_threeDimA16.toIsMultiplicativeSplit
    have h2 : (threeDimA16 F).twist = LinearMap.id := rfl
    simp only [eq_true h1, eq_true h2, ite_true]

/-- Pairwise non-isomorphism among the ten valid 3-dimensional classified representatives
(`A₂, A₆, A₇, A₈, A₉, A₁₁, A₁₂, A₁₃, A₁₅, A₁₆`) across all scalar parameter choices over any
characteristic-`0` field `F`. -/
theorem threeDimValid_pairwise_nonEquiv [CharZero F] (η6 η7 η9 η6' η7' η9' : F)
    {i j : Fin 10} (hij : i ≠ j) :
    ¬ Nonempty (HomSplitEquiv (threeDimValidRep F η6 η7 η9 i)
      (threeDimValidRep F η6' η7' η9' j)) := by
  rintro ⟨e⟩
  apply hij
  have hc := validInvTag_congr (F := F) e
  rwa [validInvTag_threeDimValidRep, validInvTag_threeDimValidRep] at hc

/-- Distinct parameter values `η ≠ η'` yield non-isomorphic algebras in the `A₆(nm)(η)` family
over every field `F`. -/
theorem threeDimA6_equiv_iff (η η' : F) :
    Nonempty (HomSplitEquiv (threeDimA6 F η) (threeDimA6 F η')) ↔ η = η' := by
  constructor
  · rintro ⟨e⟩
    have htw2 : (threeDimA6 F η').twist (e ![0, 0, 1]) = 0 := by
      have h := e.map_twist ![0, 0, 1]
      have h0 : (threeDimA6 F η).twist ![0, 0, 1] = 0 := by ext k; fin_cases k <;> simp
      rw [h0, e.map_zero] at h
      exact h.symm
    have he2_1 : e ![0, 0, 1] 1 = 0 := by simpa using congrFun htw2 1
    have he2_0 : e ![0, 0, 1] 0 = 0 := by
      have h0 : e ![0, 0, 1] 0 + e ![0, 0, 1] 1 = 0 := by simpa using congrFun htw2 0
      simpa [he2_1] using h0
    let c : F := e ![0, 0, 1] 2
    have htw0 : (threeDimA6 F η').twist (e ![1, 0, 0]) = e ![1, 0, 0] := by
      have h := e.map_twist ![1, 0, 0]
      have h0 : (threeDimA6 F η).twist ![1, 0, 0] = ![1, 0, 0] := by ext k; fin_cases k <;> simp
      rw [h0] at h
      exact h.symm
    have he0_1 : e ![1, 0, 0] 1 = 0 := by
      have h0 : e ![1, 0, 0] 0 + e ![1, 0, 0] 1 = e ![1, 0, 0] 0 := by
        simpa using congrFun htw0 0
      exact add_eq_left.mp h0
    have he0_2 : e ![1, 0, 0] 2 = 0 := by simpa using (congrFun htw0 2).symm
    let a : F := e ![1, 0, 0] 0
    have ha_ne : a ≠ 0 := by
      intro ha
      have he0_zero : e ![1, 0, 0] = 0 := by
        ext k; fin_cases k <;> simp [a, ha, he0_1, he0_2]
      have h0 := congrFun (e.toLinearEquiv.injective (he0_zero.trans e.map_zero.symm)) 0
      simp at h0
    have htw1 : (threeDimA6 F η').twist (e ![0, 1, 0]) = e ![1, 0, 0] + e ![0, 1, 0] := by
      have h := e.map_twist ![0, 1, 0]
      have h1 : (threeDimA6 F η).twist ![0, 1, 0] = ![1, 0, 0] + ![0, 1, 0] := by
        ext k; fin_cases k <;> simp
      rw [h1, e.map_add] at h
      exact h.symm
    have he1_1 : e ![0, 1, 0] 1 = a := by
      have h0 : e ![0, 1, 0] 0 + e ![0, 1, 0] 1 = a + e ![0, 1, 0] 0 := by
        simpa [a] using congrFun htw1 0
      exact add_left_cancel (a := e ![0, 1, 0] 0) (by rw [h0, add_comm])
    have hs22 : e ![0, 1, 0] = (threeDimA6 F η').succ (e ![0, 0, 1]) (e ![0, 0, 1]) := by
      have hs := e.map_succ ![0, 0, 1] ![0, 0, 1]
      have h22 : (threeDimA6 F η).succ ![0, 0, 1] ![0, 0, 1] = ![0, 1, 0] := by
        ext k; fin_cases k <;> simp
      rwa [h22] at hs
    have he1_0 : e ![0, 1, 0] 0 = 0 := by simpa [he2_0, he2_1] using congrFun hs22 0
    have ha_c2 : a = c * c := by simpa [he1_1, he2_0, he2_1, c] using congrFun hs22 1
    have hs02 : e ![1, 0, 0] + e ![0, 1, 0] =
        (threeDimA6 F η').succ (e ![1, 0, 0]) (e ![0, 0, 1]) := by
      have hs := e.map_succ ![1, 0, 0] ![0, 0, 1]
      have h02 : (threeDimA6 F η).succ ![1, 0, 0] ![0, 0, 1] = ![1, 0, 0] + ![0, 1, 0] := by
        ext k; fin_cases k <;> simp
      rwa [h02, e.map_add] at hs
    have hc_one : c = 1 := by
      have h0 : a = a * c := by
        simpa [a, c, he1_0, he0_1, he0_2, he2_0, he2_1] using congrFun hs02 0
      exact mul_left_cancel₀ ha_ne (by simpa [mul_one] using h0.symm)
    have ha_one : a = 1 := by simp [ha_c2, hc_one]
    have hp22 := congrFun (e.map_prec ![0, 0, 1] ![0, 0, 1]) 0
    have h22p : (threeDimA6 F η).prec ![0, 0, 1] ![0, 0, 1] =
        η • ![1, 0, 0] + ![0, 1, 0] := by ext k; fin_cases k <;> simp
    rw [h22p, e.map_add, e.map_smul] at hp22
    simpa [a, c, ha_one, hc_one, he1_0, he2_0, he2_1] using hp22
  · rintro rfl
    exact ⟨⟨⟨LinearEquiv.refl F _, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Distinct parameter values `η ≠ η'` yield non-isomorphic algebras in the `A₇(nm)(η)` family
over every field `F`. -/
theorem threeDimA7_equiv_iff (η η' : F) :
    Nonempty (HomSplitEquiv (threeDimA7 F η) (threeDimA7 F η')) ↔ η = η' := by
  constructor
  · rintro ⟨e⟩
    have htw1 : (threeDimA7 F η').twist (e ![0, 1, 0]) = e ![1, 0, 0] + e ![0, 1, 0] := by
      have h := e.map_twist ![0, 1, 0]
      have h1 : (threeDimA7 F η).twist ![0, 1, 0] = ![1, 0, 0] + ![0, 1, 0] := by
        ext k; fin_cases k <;> simp
      rw [h1, e.map_add] at h
      exact h.symm
    have he0_1 : e ![1, 0, 0] 1 = 0 := by simpa using congrFun htw1 1
    have he0_2 : e ![1, 0, 0] 2 = 0 := by simpa using congrFun htw1 2
    let a : F := e ![1, 0, 0] 0
    have ha_ne : a ≠ 0 := by
      intro ha
      have he0_zero : e ![1, 0, 0] = 0 := by
        ext k; fin_cases k <;> simp [a, ha, he0_1, he0_2]
      have h0 := congrFun (e.toLinearEquiv.injective (he0_zero.trans e.map_zero.symm)) 0
      simp at h0
    have he1_1 : e ![0, 1, 0] 1 = a := by
      have h0 : e ![0, 1, 0] 0 + e ![0, 1, 0] 1 = a + e ![0, 1, 0] 0 := by
        simpa [a] using congrFun htw1 0
      exact add_left_cancel (a := e ![0, 1, 0] 0) (by rw [h0, add_comm])
    have hs00 : e ![0, 0, 1] = (threeDimA7 F η').succ (e ![1, 0, 0]) (e ![1, 0, 0]) := by
      have hs := e.map_succ ![1, 0, 0] ![1, 0, 0]
      have h00 : (threeDimA7 F η).succ ![1, 0, 0] ![1, 0, 0] = ![0, 0, 1] := by
        ext k; fin_cases k <;> simp
      rwa [h00] at hs
    have he2_2 : e ![0, 0, 1] 2 = a * a := by
      simpa [he0_1, a] using congrFun hs00 2
    have hs01 : e ![0, 0, 1] = (threeDimA7 F η').succ (e ![1, 0, 0]) (e ![0, 1, 0]) := by
      have hs := e.map_succ ![1, 0, 0] ![0, 1, 0]
      have h01 : (threeDimA7 F η).succ ![1, 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
        ext k; fin_cases k <;> simp
      rwa [h01] at hs
    have he1_0 : e ![0, 1, 0] 0 = 0 := by
      have h2 : a * a = a * e ![0, 1, 0] 0 + a * a := by
        simpa [he2_2, he0_1, he1_1, a] using congrFun hs01 2
      have hmul : a * (e ![0, 1, 0] 0 + a) = a * a := by
        calc a * (e ![0, 1, 0] 0 + a) = a * e ![0, 1, 0] 0 + a * a := by ring
          _ = a * a := h2.symm
      have hsum : e ![0, 1, 0] 0 + a = a := mul_left_cancel₀ ha_ne hmul
      exact add_eq_right.mp hsum
    have hp11 := congrFun (e.map_prec ![0, 1, 0] ![0, 1, 0]) 2
    have h11p : (threeDimA7 F η).prec ![0, 1, 0] ![0, 1, 0] = η • ![0, 0, 1] := by
      ext k; fin_cases k <;> simp
    rw [h11p, e.map_smul] at hp11
    have hp11' : η * (a * a) = η' * a * a := by
      simpa [he2_2, he1_0, he1_1] using hp11
    exact mul_right_cancel₀ (mul_ne_zero ha_ne ha_ne) (by
      calc η * (a * a) = η' * a * a := hp11'
        _ = η' * (a * a) := by ring)
  · rintro rfl
    exact ⟨⟨⟨LinearEquiv.refl F _, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Distinct parameter values `η ≠ η'` yield non-isomorphic algebras in the `A₉(nm)(η)` family
over any characteristic-`0` field `F`. -/
theorem threeDimA9_equiv_iff [CharZero F] (η η' : F) :
    Nonempty (HomSplitEquiv (threeDimA9 F η) (threeDimA9 F η')) ↔ η = η' := by
  constructor
  · rintro ⟨e⟩
    have htw2 : (threeDimA9 F η').twist (e ![0, 0, 1]) = 0 := by
      have h := e.map_twist ![0, 0, 1]
      have h0 : (threeDimA9 F η).twist ![0, 0, 1] = 0 := by ext k; fin_cases k <;> simp
      rw [h0, e.map_zero] at h
      exact h.symm
    have he2_0 : e ![0, 0, 1] 0 = 0 := by simpa using congrFun htw2 0
    have he2_1 : e ![0, 0, 1] 1 = 0 := by simpa using congrFun htw2 1
    let c : F := e ![0, 0, 1] 2
    have he1_eq : e ![0, 1, 0] = (threeDimA9 F η').succ (e ![1, 0, 0]) (e ![1, 0, 0]) := by
      have hs := e.map_succ ![1, 0, 0] ![1, 0, 0]
      have h00 : (threeDimA9 F η).succ ![1, 0, 0] ![1, 0, 0] = ![0, 1, 0] := by
        ext k; fin_cases k <;> simp
      rwa [h00] at hs
    have he1_0 : e ![0, 1, 0] 0 = 0 := by simpa using congrFun he1_eq 0
    have he1_2 : e ![0, 1, 0] 2 = 0 := by simpa using congrFun he1_eq 2
    let b : F := e ![0, 1, 0] 1
    have hb_ne : b ≠ 0 := by
      intro hb
      have he1_zero : e ![0, 1, 0] = 0 := by
        ext k; fin_cases k <;> simp [he1_0, b, hb, he1_2]
      have h1 := congrFun (e.toLinearEquiv.injective (he1_zero.trans e.map_zero.symm)) 1
      simp at h1
    have hp22 : (1 / 2 : F) * b = 1 / 2 * c * c := by
      have hp := e.map_prec ![0, 0, 1] ![0, 0, 1]
      have h22 : (threeDimA9 F η).prec ![0, 0, 1] ![0, 0, 1] = (1 / 2 : F) • ![0, 1, 0] := by
        ext k; fin_cases k <;> simp
      rw [h22, e.map_smul] at hp
      simpa [b, c, he2_0, he2_1] using congrFun hp 1
    have hb_c2 : b = c * c := by
      have hhalf : (1 / 2 : F) * b = (1 / 2 : F) * (c * c) := by
        calc (1 / 2 : F) * b = 1 / 2 * c * c := hp22
          _ = (1 / 2 : F) * (c * c) := by ring
      exact mul_left_cancel₀ (by norm_num : (1 / 2 : F) ≠ 0) hhalf
    have hs22 : η * b = η' * c * c := by
      have hs := congrFun (e.map_succ ![0, 0, 1] ![0, 0, 1]) 1
      have h22s : (threeDimA9 F η).succ ![0, 0, 1] ![0, 0, 1] = η • ![0, 1, 0] := by
        ext k; fin_cases k <;> simp
      rw [h22s, e.map_smul] at hs
      simpa [b, c, he2_0, he2_1] using hs
    exact mul_right_cancel₀ hb_ne (by
      calc η * b = η' * c * c := hs22
        _ = η' * (c * c) := by ring
        _ = η' * b := by rw [← hb_c2])
  · rintro rfl
    exact ⟨⟨⟨LinearEquiv.refl F _, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- `threeDimExtraUntwisted F` is not isomorphic to any of the sixteen listed 3-dimensional
algebras `threeDimA1 .. threeDimA16` (for any parameter choices `η4, η6, η7, η9 : F` and any
field `F`). -/
theorem threeDimExtraUntwisted_not_equiv_classified (η4 η6 η7 η9 : F) (i : Fin 16) :
    ¬ Nonempty (HomSplitEquiv (threeDimExtraUntwisted F)
      (threeDimAllRep F η4 η6 η7 η9 i)) := by
  have htw_ne : ∀ (D : HomSplitAlgebra F (Fin 3 → F)), D.twist ≠ LinearMap.id →
      ¬ Nonempty (HomSplitEquiv (threeDimExtraUntwisted F) D) := by
    intro D hne ⟨e⟩
    exact hne ((equiv_twist_id_iff e).mp rfl)
  fin_cases i <;> dsimp [threeDimAllRep]
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0; simp at h0
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0; simp at h0
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0; simp at h0
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0; simp at h0
  · refine htw_ne _ fun h ↦ ?_
    have h2 := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 2; simp at h2
  · refine htw_ne _ fun h ↦ ?_
    have h2 := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 2; simp at h2
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![0, 1, 0]) 0; simp at h0
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![0, 1, 0]) 0; simp at h0
  · refine htw_ne _ fun h ↦ ?_
    have h2 := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 2; simp at h2
  · refine htw_ne _ fun h ↦ ?_
    have h2 := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 2; simp at h2
  · refine htw_ne _ fun h ↦ ?_
    have h1 := congrFun (LinearMap.congr_fun h ![0, 1, 0]) 1; simp at h1
  · refine htw_ne _ fun h ↦ ?_
    have h1 := congrFun (LinearMap.congr_fun h ![0, 1, 0]) 1; simp at h1
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0; simp at h0
  · refine htw_ne _ fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0; simp at h0
  · rintro ⟨e⟩
    have hp := ((equiv_prec_zero_iff e).mp fun _ _ ↦ rfl) ![1, 0, 0] ![1, 0, 0]
    have h1 := congrFun hp 1
    simp at h1
  · rintro ⟨e⟩
    have hp := ((equiv_prec_zero_iff e).mp fun _ _ ↦ rfl) ![1, 0, 0] ![1, 0, 0]
    have h1 := congrFun hp 1
    simp at h1

/-- `threeDimExtraUntwisted F` is not isomorphic to any of the ten valid 3-dimensional
representatives `threeDimValidRep F η6 η7 η9 i`. -/
theorem threeDimExtraUntwisted_not_equiv_valid (η6 η7 η9 : F) (i : Fin 10) :
    ¬ Nonempty (HomSplitEquiv (threeDimExtraUntwisted F) (threeDimValidRep F η6 η7 η9 i)) := by
  fin_cases i
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 1
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 5
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 6
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 7
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 8
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 10
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 11
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 12
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 14
  · exact threeDimExtraUntwisted_not_equiv_classified 0 η6 η7 η9 15

end ClassificationInvariants

end Papers.arxiv_2512_06798
