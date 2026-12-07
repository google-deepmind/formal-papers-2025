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

public import Papers.arxiv_2512_06798.Classification3D

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vector-Valued Connes Cocycles of 3-Dimensional Hom-Rhizaform Algebras

This module formalizes the classification of vector-valued Connes cocycles for the ten valid
3-dimensional Hom-rhizaform algebras (`A₂, A₆, A₇, A₈, A₉, A₁₁, A₁₂, A₁₃, A₁₅, A₁₆`) from
Section 7 of Basdouri, Jendoubi, and Damdji (`arXiv:2512.06798`), building on
`Papers.arxiv_2512_06798.Classification3D`.

## Main declarations

- `threeDimA2Cocycle`, `threeDimA6Cocycle`, `threeDimA7Cocycle`, `threeDimA8Cocycle`,
  `threeDimA9Cocycle`, `threeDimA11Cocycle`, `threeDimA12Cocycle`, `threeDimA13Cocycle`,
  `threeDimA15Cocycle`, `threeDimA16Cocycle`: exact parametric families of bilinear maps
  `(Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)` over any commutative ring `R`, together
  with `@[simp, grind =]` coordinate evaluation lemmas `*_apply`.
- `isVectorConnesCocycle_threeDimA2_iff`, `isVectorConnesCocycle_threeDimA6_iff`,
  `isVectorConnesCocycle_threeDimA7_iff`, `isVectorConnesCocycle_threeDimA8_iff`,
  `isVectorConnesCocycle_threeDimA9_iff`, `isVectorConnesCocycle_threeDimA11_iff`,
  `isVectorConnesCocycle_threeDimA12_iff`, `isVectorConnesCocycle_threeDimA13_iff`,
  `isVectorConnesCocycle_threeDimA15_iff`, `isVectorConnesCocycle_threeDimA16_iff`: exact
  characterizations of `IsVectorConnesCocycle` for all ten valid 3-dimensional algebras over any
  characteristic-`0` field `F` (universal in the scalar parameter `η : F` for `A₆, A₇, A₉`).
- `threeDimA2_missing_cocycle_witness`, `threeDimA7_nonzero_cocycle_witness`,
  `threeDimA8_nonzero_cocycle_witness`, `threeDimA9_missing_cocycle_witness`,
  `threeDimA11_missing_cocycle_witness`, `threeDimA12_missing_cocycle_witness`,
  `threeDimA13_missing_cocycle_witness`: explicit nonzero cocycle witnesses demonstrating that the
  reduced or zero tables in the source omit genuine vector-valued Connes cocycles.

## Source correspondence

- `HomRhizaformAlgebras.tex`:
  - Section 7 classification of 3-dimensional vector-valued Connes cocycles:
    `threeDimA2Cocycle` .. `threeDimA16Cocycle`, `isVectorConnesCocycle_threeDimA2_iff` ..
    `isVectorConnesCocycle_threeDimA16_iff`, and the seven missing-cocycle witnesses.

## Formalization Notes

In Section 7's classification of vector-valued Connes cocycles for the ten valid 3-dimensional
Hom-rhizaform algebras over a field `F` of characteristic `0`:
- Seven tables (`A₂, A₇, A₈, A₉, A₁₁, A₁₂, A₁₃`) omit valid cocycle parameters:
  1. `A₂` has a `7`-dimensional cocycle space (including `c₂₁¹, c₂₃¹, c₃₂², c₃₃³`), rather than
     only the `3` parameters `c₁₂¹, c₂₂¹, c₃₂¹` (`threeDimA2_missing_cocycle_witness`).
  2. `A₇(η)` has an `8`-dimensional cocycle space independent of `η`, rather than `ω = 0`
     (`threeDimA7_nonzero_cocycle_witness`).
  3. `A₈` has a `3`-dimensional cocycle space (`c₃₃¹, c₃₃², c₃₃³`), rather than `ω = 0`
     (`threeDimA8_nonzero_cocycle_witness`).
  4. `A₉(η)` has a `9`-dimensional cocycle space independent of `η` (including `ω(e₀, e₀)` and
     `ω(e₀, e₁)`), rather than `5` parameters (`threeDimA9_missing_cocycle_witness`).
  5. `A₁₁` has a `9`-dimensional cocycle space (including `c₂₁², c₂₃²`, and `ω(e₂, e₁) = c₃₂² e₁`
     rather than the misprinted index `c₃₂³ e₁`), rather than `5` parameters
     (`threeDimA11_missing_cocycle_witness`).
  6. `A₁₂` has an `11`-dimensional cocycle space (including `c₁₁¹, c₁₁³, c₁₃¹, c₁₃³`, and
     `ω(e₂, e₁) = c₃₂² e₁` rather than the misprinted index `c₃₂³ e₁`), rather than `5` parameters
     (`threeDimA12_missing_cocycle_witness`).
  7. `A₁₃` has a `7`-dimensional cocycle space (including `c₂₂², c₂₂³, c₂₃², c₂₃³`), rather than
     `3` parameters (`threeDimA13_missing_cocycle_witness`).
- The remaining three valid tables (`A₆(η)`, `A₁₅`, `A₁₆`) match the full `5`-, `10`-, and
  `18`-dimensional cocycle spaces (`isVectorConnesCocycle_threeDimA6_iff`,
  `isVectorConnesCocycle_threeDimA15_iff`, `isVectorConnesCocycle_threeDimA16_iff`).
-/

public section

namespace Papers.arxiv_2512_06798

universe u

/-! ### 1. Parametric 3-Dimensional Connes Cocycle Families -/

section Families

variable (R : Type u) [CommRing R]

/-- Parametric family of vector-valued Connes cocycles for `threeDimA2`:
`ω(e₀, e₁) = c₁₂¹ e₀`, `ω(e₁, e₀) = c₂₁¹ e₀`, `ω(e₁, e₁) = c₂₂¹ e₀`, `ω(e₁, e₂) = c₂₃¹ e₀`,
`ω(e₂, e₀) = c₃₂² e₀`, `ω(e₂, e₁) = c₃₂¹ e₀ + c₃₂² e₁`, `ω(e₂, e₂) = c₃₃³ e₂`. -/
def threeDimA2Cocycle (c121 c211 c221 c231 c321 c322 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R 0 c121 0 c211 c221 c231 c322 c321 0)
    (threeDimCoordForm R 0 0 0 0 0 0 0 c322 0)
    (threeDimCoordForm R 0 0 0 0 0 0 0 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA6`:
`ω(e₀, e₂) = c₁₃³ e₂`, `ω(e₁, e₂) = c₂₃³ e₂`, `ω(e₂, e₀) = c₃₁³ e₂`, `ω(e₂, e₁) = c₃₂³ e₂`,
`ω(e₂, e₂) = c₃₃³ e₂`. -/
def threeDimA6Cocycle (c133 c233 c313 c323 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R 0 0 (threeDimCoordForm R 0 0 c133 0 0 c233 c313 c323 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA7`:
`ω(e₀, e₁) = (-c₂₁¹ + c₂₂²) e₀ - c₂₁³ e₂`, `ω(e₀, e₂) = c₂₃² e₀`,
`ω(e₁, e₀) = c₂₁¹ e₀ + c₂₁³ e₂`, `ω(e₁, e₁) = c₂₂¹ e₀ + c₂₂² e₁ + c₂₂³ e₂`,
`ω(e₁, e₂) = c₂₃¹ e₀ + c₂₃² e₁ + c₂₃³ e₂`. -/
def threeDimA7Cocycle (c211 c213 c221 c222 c223 c231 c232 c233 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R 0 (-c211 + c222) c232 c211 c221 c231 0 0 0)
    (threeDimCoordForm R 0 0 0 0 c222 c232 0 0 0)
    (threeDimCoordForm R 0 (-c213) 0 c213 c223 c233 0 0 0)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA8`:
`ω(e₂, e₀) = c₃₃³ e₀`, `ω(e₂, e₁) = c₃₃² e₀ + c₃₃³ e₁`,
`ω(e₂, e₂) = c₃₃¹ e₀ + c₃₃² e₁ + c₃₃³ e₂`. -/
def threeDimA8Cocycle (c331 c332 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R 0 0 0 0 0 0 c333 c332 c331)
    (threeDimCoordForm R 0 0 0 0 0 0 0 c333 c332)
    (threeDimCoordForm R 0 0 0 0 0 0 0 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA9`:
`ω(e₀, e₀) = c₁₁¹ e₀ + c₁₁² e₁`, `ω(e₀, e₁) = c₁₂¹ e₀ + c₁₂² e₁`, `ω(e₀, e₂) = c₁₃³ e₂`,
`ω(e₁, e₂) = c₂₃³ e₂`, `ω(e₂, e₀) = c₃₁³ e₂`, `ω(e₂, e₁) = c₃₂³ e₂`, `ω(e₂, e₂) = c₃₃³ e₂`. -/
def threeDimA9Cocycle (c111 c112 c121 c122 c133 c233 c313 c323 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R c111 c121 0 0 0 0 0 0 0)
    (threeDimCoordForm R c112 c122 0 0 0 0 0 0 0)
    (threeDimCoordForm R 0 0 c133 0 0 c233 c313 c323 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA11`:
`ω(e₀, e₁) = c₁₂² e₁`, `ω(e₁, e₀) = c₂₁² e₁`, `ω(e₁, e₁) = c₂₂² e₁`, `ω(e₁, e₂) = c₂₃² e₁`,
`ω(e₂, e₀) = c₃₁¹ e₀ + c₃₁³ e₂`, `ω(e₂, e₁) = c₃₂² e₁`, `ω(e₂, e₂) = c₃₃¹ e₀ + c₃₃³ e₂`. -/
def threeDimA11Cocycle (c122 c212 c222 c232 c311 c313 c322 c331 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R 0 0 0 0 0 0 c311 0 c331)
    (threeDimCoordForm R 0 c122 0 c212 c222 c232 0 c322 0)
    (threeDimCoordForm R 0 0 0 0 0 0 c313 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA12`:
`ω(e₀, e₀) = c₁₁¹ e₀ + c₁₁³ e₂`, `ω(e₀, e₁) = c₁₂² e₁`, `ω(e₀, e₂) = c₁₃¹ e₀ + c₁₃³ e₂`,
`ω(e₁, e₁) = c₂₂² e₁`, `ω(e₂, e₀) = c₃₁¹ e₀ + c₃₁³ e₂`, `ω(e₂, e₁) = c₃₂² e₁`,
`ω(e₂, e₂) = c₃₃¹ e₀ + c₃₃³ e₂`. -/
def threeDimA12Cocycle (c111 c113 c122 c131 c133 c222 c311 c313 c322 c331 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R c111 0 c131 0 0 0 c311 0 c331)
    (threeDimCoordForm R 0 c122 0 0 c222 0 0 c322 0)
    (threeDimCoordForm R c113 0 c133 0 0 0 c313 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA13`:
`ω(e₀, e₀) = c₁₁¹ e₀`, `ω(e₁, e₀) = c₂₁¹ e₀`, `ω(e₁, e₁) = c₂₂² e₁ + c₂₂³ e₂`,
`ω(e₁, e₂) = c₂₃² e₁ + c₂₃³ e₂`, `ω(e₂, e₀) = c₃₁¹ e₀`. -/
def threeDimA13Cocycle (c111 c211 c222 c223 c232 c233 c311 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R c111 0 0 c211 0 0 c311 0 0)
    (threeDimCoordForm R 0 0 0 0 c222 c232 0 0 0)
    (threeDimCoordForm R 0 0 0 0 c223 c233 0 0 0)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA15`:
`ω(e₀, e₀) = c₁₁¹ e₀ + c₁₁³ e₂`, `ω(e₀, e₁) = c₁₂² e₁`, `ω(e₀, e₂) = c₁₃¹ e₀ + c₁₃³ e₂`,
`ω(e₂, e₀) = c₃₁¹ e₀ + c₃₁³ e₂`, `ω(e₂, e₁) = c₃₂² e₁`, `ω(e₂, e₂) = c₃₃¹ e₀ + c₃₃³ e₂`. -/
def threeDimA15Cocycle (c111 c113 c122 c131 c133 c311 c313 c322 c331 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R c111 0 c131 0 0 0 c311 0 c331)
    (threeDimCoordForm R 0 c122 0 0 0 0 0 c322 0)
    (threeDimCoordForm R c113 0 c133 0 0 0 c313 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA16`:
`ω(e₀, eⱼ) = v₀ⱼ` and `ω(e₂, eⱼ) = v₂ⱼ` for `j ∈ {0, 1, 2}`, and `ω(e₁, ·) = 0`. -/
def threeDimA16Cocycle (v00 v01 v02 v20 v21 v22 : Fin 3 → R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R (v00 0) (v01 0) (v02 0) 0 0 0 (v20 0) (v21 0) (v22 0))
    (threeDimCoordForm R (v00 1) (v01 1) (v02 1) 0 0 0 (v20 1) (v21 1) (v22 1))
    (threeDimCoordForm R (v00 2) (v01 2) (v02 2) 0 0 0 (v20 2) (v21 2) (v22 2))

variable {R}

@[simp, grind =] theorem threeDimA2Cocycle_apply
    (c121 c211 c221 c231 c321 c322 c333 : R) (x y : Fin 3 → R) :
    threeDimA2Cocycle R c121 c211 c221 c231 c321 c322 c333 x y =
      ![c121 * x 0 * y 1 + c211 * x 1 * y 0 + c221 * x 1 * y 1 +
          c231 * x 1 * y 2 + c322 * x 2 * y 0 + c321 * x 2 * y 1,
        c322 * x 2 * y 1,
        c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA2Cocycle]

@[simp, grind =] theorem threeDimA6Cocycle_apply
    (c133 c233 c313 c323 c333 : R) (x y : Fin 3 → R) :
    threeDimA6Cocycle R c133 c233 c313 c323 c333 x y =
      ![0, 0,
        c133 * x 0 * y 2 + c233 * x 1 * y 2 + c313 * x 2 * y 0 +
          c323 * x 2 * y 1 + c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA6Cocycle]

@[simp, grind =] theorem threeDimA7Cocycle_apply
    (c211 c213 c221 c222 c223 c231 c232 c233 : R) (x y : Fin 3 → R) :
    threeDimA7Cocycle R c211 c213 c221 c222 c223 c231 c232 c233 x y =
      ![(-c211 + c222) * x 0 * y 1 + c232 * x 0 * y 2 + c211 * x 1 * y 0 +
          c221 * x 1 * y 1 + c231 * x 1 * y 2,
        c222 * x 1 * y 1 + c232 * x 1 * y 2,
        -c213 * x 0 * y 1 + c213 * x 1 * y 0 + c223 * x 1 * y 1 + c233 * x 1 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA7Cocycle]

@[simp, grind =] theorem threeDimA8Cocycle_apply (c331 c332 c333 : R) (x y : Fin 3 → R) :
    threeDimA8Cocycle R c331 c332 c333 x y =
      ![c333 * x 2 * y 0 + c332 * x 2 * y 1 + c331 * x 2 * y 2,
        c333 * x 2 * y 1 + c332 * x 2 * y 2,
        c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA8Cocycle]

@[simp, grind =] theorem threeDimA9Cocycle_apply
    (c111 c112 c121 c122 c133 c233 c313 c323 c333 : R) (x y : Fin 3 → R) :
    threeDimA9Cocycle R c111 c112 c121 c122 c133 c233 c313 c323 c333 x y =
      ![c111 * x 0 * y 0 + c121 * x 0 * y 1,
        c112 * x 0 * y 0 + c122 * x 0 * y 1,
        c133 * x 0 * y 2 + c233 * x 1 * y 2 + c313 * x 2 * y 0 +
          c323 * x 2 * y 1 + c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA9Cocycle]

@[simp, grind =] theorem threeDimA11Cocycle_apply
    (c122 c212 c222 c232 c311 c313 c322 c331 c333 : R) (x y : Fin 3 → R) :
    threeDimA11Cocycle R c122 c212 c222 c232 c311 c313 c322 c331 c333 x y =
      ![c311 * x 2 * y 0 + c331 * x 2 * y 2,
        c122 * x 0 * y 1 + c212 * x 1 * y 0 + c222 * x 1 * y 1 +
          c232 * x 1 * y 2 + c322 * x 2 * y 1,
        c313 * x 2 * y 0 + c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA11Cocycle]

@[simp, grind =] theorem threeDimA12Cocycle_apply
    (c111 c113 c122 c131 c133 c222 c311 c313 c322 c331 c333 : R) (x y : Fin 3 → R) :
    threeDimA12Cocycle R c111 c113 c122 c131 c133 c222 c311 c313 c322 c331 c333 x y =
      ![c111 * x 0 * y 0 + c131 * x 0 * y 2 + c311 * x 2 * y 0 + c331 * x 2 * y 2,
        c122 * x 0 * y 1 + c222 * x 1 * y 1 + c322 * x 2 * y 1,
        c113 * x 0 * y 0 + c133 * x 0 * y 2 + c313 * x 2 * y 0 + c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA12Cocycle]

@[simp, grind =] theorem threeDimA13Cocycle_apply
    (c111 c211 c222 c223 c232 c233 c311 : R) (x y : Fin 3 → R) :
    threeDimA13Cocycle R c111 c211 c222 c223 c232 c233 c311 x y =
      ![c111 * x 0 * y 0 + c211 * x 1 * y 0 + c311 * x 2 * y 0,
        c222 * x 1 * y 1 + c232 * x 1 * y 2,
        c223 * x 1 * y 1 + c233 * x 1 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA13Cocycle]

@[simp, grind =] theorem threeDimA15Cocycle_apply
    (c111 c113 c122 c131 c133 c311 c313 c322 c331 c333 : R) (x y : Fin 3 → R) :
    threeDimA15Cocycle R c111 c113 c122 c131 c133 c311 c313 c322 c331 c333 x y =
      ![c111 * x 0 * y 0 + c131 * x 0 * y 2 + c311 * x 2 * y 0 + c331 * x 2 * y 2,
        c122 * x 0 * y 1 + c322 * x 2 * y 1,
        c113 * x 0 * y 0 + c133 * x 0 * y 2 + c313 * x 2 * y 0 + c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA15Cocycle]

@[simp, grind =] theorem threeDimA16Cocycle_apply
    (v00 v01 v02 v20 v21 v22 : Fin 3 → R) (x y : Fin 3 → R) :
    threeDimA16Cocycle R v00 v01 v02 v20 v21 v22 x y =
      x 0 • (y 0 • v00 + y 1 • v01 + y 2 • v02) +
        x 2 • (y 0 • v20 + y 1 • v21 + y 2 • v22) := by
  ext i; fin_cases i <;> (simp [threeDimA16Cocycle]; ring)

end Families

/-! ### 2. Exact Cocycle Characterizations -/

section Characterizations

private theorem fin3_bilin_ext {R : Type u} [CommRing R]
    {ω₁ ω₂ : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)}
    (h00 : ω₁ ![1, 0, 0] ![1, 0, 0] = ω₂ ![1, 0, 0] ![1, 0, 0])
    (h01 : ω₁ ![1, 0, 0] ![0, 1, 0] = ω₂ ![1, 0, 0] ![0, 1, 0])
    (h02 : ω₁ ![1, 0, 0] ![0, 0, 1] = ω₂ ![1, 0, 0] ![0, 0, 1])
    (h10 : ω₁ ![0, 1, 0] ![1, 0, 0] = ω₂ ![0, 1, 0] ![1, 0, 0])
    (h11 : ω₁ ![0, 1, 0] ![0, 1, 0] = ω₂ ![0, 1, 0] ![0, 1, 0])
    (h12 : ω₁ ![0, 1, 0] ![0, 0, 1] = ω₂ ![0, 1, 0] ![0, 0, 1])
    (h20 : ω₁ ![0, 0, 1] ![1, 0, 0] = ω₂ ![0, 0, 1] ![1, 0, 0])
    (h21 : ω₁ ![0, 0, 1] ![0, 1, 0] = ω₂ ![0, 0, 1] ![0, 1, 0])
    (h22 : ω₁ ![0, 0, 1] ![0, 0, 1] = ω₂ ![0, 0, 1] ![0, 0, 1]) : ω₁ = ω₂ := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hx : x = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  have hy : y = y 0 • ![1, 0, 0] + y 1 • ![0, 1, 0] + y 2 • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h00, h01, h02, h10, h11, h12, h20, h21, h22]

private theorem vec3_zero {R : Type u} [CommRing R] : (![0, 0, 0] : Fin 3 → R) = 0 := by
  ext i; fin_cases i <;> rfl

private theorem vec3_eq_zero_of_mul_vec {F : Type u} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0)
    {v : Fin 3 → F} (h : ∀ k : Fin 3, (n : F) * v k = 0) : v = 0 := by
  ext k
  exact (mul_eq_zero.mp (h k)).resolve_left (Nat.cast_ne_zero.mpr hn)

private theorem vec3_eq_zero_of_cocycle_diag {F : Type u} [Field F] [CharZero F]
    {M : HomMagma F (Fin 3 → F)}
    {ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)}
    (hcoc : ∀ a b c : Fin 3 → F,
      ω (M.mul a b) (M.twist c) + ω (M.mul b c) (M.twist a) + ω (M.mul c a) (M.twist b) = 0)
    {u v : Fin 3 → F} (hmu : M.mul u u = (2 : F) • v) (htwu : M.twist u = u) :
    ω v u = 0 := by
  have h := hcoc u u u
  rw [hmu, htwu] at h
  refine vec3_eq_zero_of_mul_vec (n := 6) (by norm_num) fun k ↦ ?_
  have hk := congrFun h k
  simp only [map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hk
  calc
    ((6 : ℕ) : F) * ω v u k = 2 * ω v u k + 2 * ω v u k + 2 * ω v u k := by norm_num; ring
    _ = 0 := hk

variable {F : Type u} [Field F] [CharZero F]

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA2`. -/
theorem isVectorConnesCocycle_threeDimA2_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA2 F).totalMagma ω ↔
      ∃ c121 c211 c221 c231 c321 c322 c333 : F,
        ω = threeDimA2Cocycle F c121 c211 c221 c231 c321 c322 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have h00_1 : ω e0 e0 1 = 0 := by
      simpa [e0, vec3_zero] using congrFun (htw e0 e0) 0
    have h00_2 : ω e0 e0 2 = 0 := by
      simpa [e0, vec3_zero] using congrFun (htw e0 e0) 2
    have h01_1 : ω e0 e1 1 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e0 e1) 0
    have h01_2 : ω e0 e1 2 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e0 e1) 2
    have h02_1 : ω e0 e2 1 = 0 := by
      simpa [e0, e2, vec3_zero] using congrFun (htw e0 e2) 0
    have h02_2 : ω e0 e2 2 = 0 := by
      simpa [e0, e2, vec3_zero] using congrFun (htw e0 e2) 2
    have h10_1 : ω e1 e0 1 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e1 e0) 0
    have h10_2 : ω e1 e0 2 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e1 e0) 2
    have h20_1 : ω e2 e0 1 = 0 := by
      simpa [e0, e2, vec3_zero] using congrFun (htw e2 e0) 0
    have h20_2 : ω e2 e0 2 = 0 := by
      simpa [e0, e2, vec3_zero] using congrFun (htw e2 e0) 2
    have h11_1 : ω e1 e1 1 = ω e0 e0 0 := by
      simpa [e0, e1] using congrFun (htw e1 e1) 0
    have h11_2 : ω e1 e1 2 = 0 := by
      simpa [e0, e1, h00_2] using congrFun (htw e1 e1) 2
    have h12_1 : ω e1 e2 1 = ω e0 e2 0 := by
      simpa [e0, e1, e2] using congrFun (htw e1 e2) 0
    have h12_2 : ω e1 e2 2 = 0 := by
      simpa [e0, e1, e2, h02_2] using congrFun (htw e1 e2) 2
    have h21_1 : ω e2 e1 1 = ω e2 e0 0 := by
      simpa [e0, e1, e2] using congrFun (htw e2 e1) 0
    have h21_2 : ω e2 e1 2 = 0 := by
      simpa [e0, e1, e2, h20_2] using congrFun (htw e2 e1) 2
    have h22_1 : ω e2 e2 1 = 0 := by
      simpa [e2] using (congrFun (htw e2 e2) 1).symm
    have h22_0 : ω e2 e2 0 = 0 := by
      simpa [e2, h22_1] using (congrFun (htw e2 e2) 0).symm
    have hm11 : (threeDimA2 F).totalMagma.mul e1 e1 = e0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have hm12 : (threeDimA2 F).totalMagma.mul e1 e2 = (2 : F) • e0 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm21 : (threeDimA2 F).totalMagma.mul e2 e1 = (2 : F) • e0 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hc111 := hcoc e1 e1 e1
    have htw_e1 : (threeDimA2 F).totalMagma.twist e1 = e0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA2 F).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    rw [hm11, htw_e1] at hc111
    have h00_vec : ω e0 e0 = 0 := by
      refine vec3_eq_zero_of_mul_vec (n := 3) (by norm_num) fun k ↦ ?_
      have hk := congrFun hc111 k
      simp only [Pi.add_apply, Pi.zero_apply] at hk
      calc
        ((3 : ℕ) : F) * ω e0 e0 k = ω e0 e0 k + ω e0 e0 k + ω e0 e0 k := by norm_num; ring
        _ = 0 := hk
    have hc112 := hcoc e1 e1 e2
    rw [hm11, hm12, hm21, htw_e1, htw_e2] at hc112
    simp only [map_smul, LinearMap.smul_apply, h00_vec, smul_zero, add_zero] at hc112
    have h00_0 : ω e0 e0 0 = 0 := by simp [h00_vec]
    have h02_0 : ω e0 e2 0 = 0 := by simp [hc112]
    have h11_1' : ω e1 e1 1 = 0 := by rw [h11_1, h00_0]
    have h12_1' : ω e1 e2 1 = 0 := by rw [h12_1, h02_0]
    refine ⟨ω e0 e1 0, ω e1 e0 0, ω e1 e1 0, ω e1 e2 0, ω e2 e1 0, ω e2 e1 1, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_0, h00_1, h00_2, h01_1, h01_2, h02_0, h02_1, h02_2,
        h10_1, h10_2, h11_1', h11_2, h12_1', h12_2, h20_1, h20_2, h21_1, h21_2, h22_0, h22_1]
  · rintro ⟨c121, c211, c221, c231, c321, c322, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA6 F η` (universal in
`η : F`). -/
theorem isVectorConnesCocycle_threeDimA6_iff (η : F)
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA6 F η).totalMagma ω ↔
      ∃ c133 c233 c313 c323 c333 : F,
        ω = threeDimA6Cocycle F c133 c233 c313 c323 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA6 F η).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA6 F η).totalMagma.twist e1 = e0 + e1 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA6 F η).totalMagma.twist e2 = 0 := by
      ext k; fin_cases k <;> simp [e2]
    have hzero_pair : ∀ x y : Fin 3 → F,
        (threeDimA6 F η).totalMagma.twist (ω x y) = 0 → ω x y 0 = 0 ∧ ω x y 1 = 0 := by
      intro x y h
      have h1 : ω x y 1 = 0 := by simpa using congrFun h 1
      have h0 : ω x y 0 + ω x y 1 = 0 := by simpa using congrFun h 0
      exact ⟨by simpa [h1] using h0, h1⟩
    have h02 := hzero_pair e0 e2 (by simpa [htw_e0, htw_e2] using htw e0 e2)
    have h12 := hzero_pair e1 e2 (by simpa [htw_e1, htw_e2] using htw e1 e2)
    have h20 := hzero_pair e2 e0 (by simpa [htw_e0, htw_e2] using htw e2 e0)
    have h21 := hzero_pair e2 e1 (by simpa [htw_e1, htw_e2] using htw e2 e1)
    have h22 := hzero_pair e2 e2 (by simpa [htw_e2] using htw e2 e2)
    have htw00 := htw e0 e0
    rw [HomSplitAlgebra.totalMagma_twist, htw_e0] at htw00
    have h00_1 : ω e0 e0 1 = 0 := by
      have h : ω e0 e0 0 + ω e0 e0 1 = ω e0 e0 0 := by simpa using congrFun htw00 0
      exact add_left_cancel (a := ω e0 e0 0) (by rw [h, add_zero])
    have h00_2 : ω e0 e0 2 = 0 := by simpa using (congrFun htw00 2).symm
    have htw01 := htw e0 e1
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e0, htw_e1, map_add] at htw01
    have h01_1 : ω e0 e1 1 = ω e0 e0 0 := by
      have h : ω e0 e1 0 + ω e0 e1 1 = ω e0 e0 0 + ω e0 e1 0 := by simpa using congrFun htw01 0
      exact add_left_cancel (a := ω e0 e1 0) (by rw [h, add_comm])
    have h01_2 : ω e0 e1 2 = 0 := by simpa [h00_2] using (congrFun htw01 2).symm
    have htw10 := htw e1 e0
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e0, htw_e1, map_add,
      LinearMap.add_apply] at htw10
    have h10_1 : ω e1 e0 1 = ω e0 e0 0 := by
      have h : ω e1 e0 0 + ω e1 e0 1 = ω e0 e0 0 + ω e1 e0 0 := by simpa using congrFun htw10 0
      exact add_left_cancel (a := ω e1 e0 0) (by rw [h, add_comm])
    have h10_2 : ω e1 e0 2 = 0 := by simpa [h00_2] using (congrFun htw10 2).symm
    have htw11 := htw e1 e1
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e1, map_add, LinearMap.add_apply] at htw11
    have h11_2 : ω e1 e1 2 = 0 := by simpa [h00_2, h01_2, h10_2] using (congrFun htw11 2).symm
    have h00_0 : ω e0 e0 0 = 0 := by
      have h : ω e1 e1 1 = ω e0 e0 0 + ω e0 e0 0 + ω e1 e1 1 := by
        simpa [h00_1, h01_1, h10_1, add_assoc] using congrFun htw11 1
      have h2 : (2 : F) * ω e0 e0 0 = 0 :=
        add_right_cancel (b := ω e1 e1 1) (by rw [two_mul, zero_add]; exact h.symm)
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have h01_1' : ω e0 e1 1 = 0 := by rw [h01_1, h00_0]
    have h10_1' : ω e1 e0 1 = 0 := by rw [h10_1, h00_0]
    have h00_vec : ω e0 e0 = 0 := by
      ext k; fin_cases k <;> simp [h00_0, h00_1, h00_2]
    have hm00 : (threeDimA6 F η).totalMagma.mul e0 e0 = 0 := by ext k; fin_cases k <;> simp [e0]
    have hm01 : (threeDimA6 F η).totalMagma.mul e0 e1 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hm11 : (threeDimA6 F η).totalMagma.mul e1 e1 = 0 := by ext k; fin_cases k <;> simp [e1]
    have hm02 : (threeDimA6 F η).totalMagma.mul e0 e2 = (2 : F) • (e0 + e1) := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm12 : (threeDimA6 F η).totalMagma.mul e1 e2 = (2 : F) • (e0 + e1) := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm20 : (threeDimA6 F η).totalMagma.mul e2 e0 = (2 : F) • e0 := by
      ext k; fin_cases k <;> first | (simp [e0, e2]; done) | (simp [e0, e2]; norm_num)
    have hm21 : (threeDimA6 F η).totalMagma.mul e2 e1 = (2 : F) • (e0 + e1) := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hc020 := hcoc e0 e2 e0
    rw [hm02, hm20, hm00, htw_e0, htw_e2] at hc020
    simp only [map_zero, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, h00_vec, add_zero, zero_add, smul_zero] at hc020
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc020 k
    have hc120 := hcoc e1 e2 e0
    rw [hm12, hm20, hm01, htw_e0, htw_e1, htw_e2] at hc120
    simp only [map_zero, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, h00_vec, h10_vec, add_zero, zero_add, smul_zero] at hc120
    have h01_vec : ω e0 e1 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc120 k
    have hc121 := hcoc e1 e2 e1
    rw [hm12, hm21, hm11, htw_e1] at hc121
    simp only [map_zero, LinearMap.zero_apply, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, h00_vec, h01_vec, h10_vec, add_zero, zero_add, smul_zero] at hc121
    have h11_vec : ω e1 e1 = 0 := vec3_eq_zero_of_mul_vec (n := 4) (by norm_num) fun k ↦ by
      have hk := congrFun hc121 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      calc
        ((4 : ℕ) : F) * ω e1 e1 k = 2 * ω e1 e1 k + 2 * ω e1 e1 k := by norm_num; ring
        _ = 0 := hk
    refine ⟨ω e0 e2 2, ω e1 e2 2, ω e2 e0 2, ω e2 e1 2, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_vec, h01_vec, h10_vec, h11_vec, h02, h12, h20, h21, h22]
  · rintro ⟨c133, c233, c313, c323, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA7 F η` (universal in
`η : F`). -/
theorem isVectorConnesCocycle_threeDimA7_iff (η : F)
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA7 F η).totalMagma ω ↔
      ∃ c211 c213 c221 c222 c223 c231 c232 c233 : F,
        ω = threeDimA7Cocycle F c211 c213 c221 c222 c223 c231 c232 c233 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA7 F η).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA7 F η).totalMagma.twist e1 = e0 + e1 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA7 F η).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have hm00 : (threeDimA7 F η).totalMagma.mul e0 e0 = (2 : F) • e2 := by
      ext k; fin_cases k <;> first | (simp [e0, e2]; done) | (simp [e0, e2]; norm_num)
    have hm01 : (threeDimA7 F η).totalMagma.mul e0 e1 = (2 : F) • e2 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm10 : (threeDimA7 F η).totalMagma.mul e1 e0 = (2 : F) • e2 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm02 : (threeDimA7 F η).totalMagma.mul e0 e2 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm20 : (threeDimA7 F η).totalMagma.mul e2 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hc000 := hcoc e0 e0 e0
    rw [hm00, htw_e0] at hc000
    have h20_vec : ω e2 e0 = 0 := vec3_eq_zero_of_mul_vec (n := 6) (by norm_num) fun k ↦ by
      have hk := congrFun hc000 k
      simp only [map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hk
      calc
        ((6 : ℕ) : F) * ω e2 e0 k = 2 * ω e2 e0 k + 2 * ω e2 e0 k + 2 * ω e2 e0 k := by
          norm_num; ring
        _ = 0 := hk
    have hc001 := hcoc e0 e0 e1
    rw [hm00, hm01, hm10, htw_e0, htw_e1] at hc001
    simp only [map_smul, map_add, LinearMap.smul_apply, h20_vec, smul_zero, zero_add,
      add_zero] at hc001
    have h21_vec : ω e2 e1 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc001 k
    have hc002 := hcoc e0 e0 e2
    rw [hm00, hm02, hm20, htw_e0, htw_e2] at hc002
    simp only [map_zero, map_smul, LinearMap.smul_apply, LinearMap.zero_apply,
      add_zero] at hc002
    have h22_vec : ω e2 e2 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc002 k
    have htw10 := htw e1 e0
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e0, htw_e1, map_add,
      LinearMap.add_apply] at htw10
    have h00_1 : ω e0 e0 1 = 0 := by
      have h : ω e1 e0 1 = ω e0 e0 1 + ω e1 e0 1 := by simpa using congrFun htw10 1
      exact add_right_cancel (b := ω e1 e0 1) (by rw [zero_add]; exact h.symm)
    have h00_2 : ω e0 e0 2 = 0 := by
      have h : ω e1 e0 2 = ω e0 e0 2 + ω e1 e0 2 := by simpa using congrFun htw10 2
      exact add_right_cancel (b := ω e1 e0 2) (by rw [zero_add]; exact h.symm)
    have h10_1 : ω e1 e0 1 = ω e0 e0 0 := by
      have h : ω e1 e0 0 + ω e1 e0 1 = ω e0 e0 0 + ω e1 e0 0 := by simpa using congrFun htw10 0
      exact add_left_cancel (a := ω e1 e0 0) (by rw [h, add_comm])
    have htw01 := htw e0 e1
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e0, htw_e1, map_add] at htw01
    have h01_1 : ω e0 e1 1 = ω e0 e0 0 := by
      have h : ω e0 e1 0 + ω e0 e1 1 = ω e0 e0 0 + ω e0 e1 0 := by simpa using congrFun htw01 0
      exact add_left_cancel (a := ω e0 e1 0) (by rw [h, add_comm])
    have htw11 := htw e1 e1
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e1, map_add, LinearMap.add_apply] at htw11
    have h00_0 : ω e0 e0 0 = 0 := by
      have h : ω e1 e1 1 = ω e0 e0 0 + ω e0 e0 0 + ω e1 e1 1 := by
        simpa [h00_1, h01_1, h10_1, add_assoc] using congrFun htw11 1
      have h2 : (2 : F) * ω e0 e0 0 = 0 :=
        add_right_cancel (b := ω e1 e1 1) (by rw [two_mul, zero_add]; exact h.symm)
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have h10_1' : ω e1 e0 1 = 0 := by rw [h10_1, h00_0]
    have h01_1' : ω e0 e1 1 = 0 := by rw [h01_1, h00_0]
    have h01_0 : ω e0 e1 0 = -ω e1 e0 0 + ω e1 e1 1 := by
      have h : ω e1 e1 0 + ω e1 e1 1 = (ω e0 e1 0 + ω e1 e0 0) + ω e1 e1 0 := by
        simpa [h00_0, add_assoc, add_left_comm] using congrFun htw11 0
      have h' : ω e1 e1 1 = ω e0 e1 0 + ω e1 e0 0 :=
        add_left_cancel (a := ω e1 e1 0) (by rw [h, add_comm])
      calc
        ω e0 e1 0 = (ω e0 e1 0 + ω e1 e0 0) - ω e1 e0 0 := by ring
        _ = ω e1 e1 1 - ω e1 e0 0 := by rw [h']
        _ = -ω e1 e0 0 + ω e1 e1 1 := by ring
    have h01_2 : ω e0 e1 2 = -ω e1 e0 2 := by
      have h : ω e1 e1 2 = (ω e0 e1 2 + ω e1 e0 2) + ω e1 e1 2 := by
        simpa [h00_2, add_assoc, add_left_comm] using congrFun htw11 2
      have h' : ω e0 e1 2 + ω e1 e0 2 = 0 :=
        add_right_cancel (b := ω e1 e1 2) (by rw [zero_add]; exact h.symm)
      exact eq_neg_of_add_eq_zero_left h'
    have htw12 := htw e1 e2
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e1, htw_e2, map_add,
      LinearMap.add_apply] at htw12
    have h02_1 : ω e0 e2 1 = 0 := by
      have h : ω e1 e2 1 = ω e0 e2 1 + ω e1 e2 1 := by simpa using congrFun htw12 1
      exact add_right_cancel (b := ω e1 e2 1) (by rw [zero_add]; exact h.symm)
    have h02_2 : ω e0 e2 2 = 0 := by
      have h : ω e1 e2 2 = ω e0 e2 2 + ω e1 e2 2 := by simpa using congrFun htw12 2
      exact add_right_cancel (b := ω e1 e2 2) (by rw [zero_add]; exact h.symm)
    have h02_0 : ω e0 e2 0 = ω e1 e2 1 := by
      have h : ω e1 e2 0 + ω e1 e2 1 = ω e0 e2 0 + ω e1 e2 0 := by simpa using congrFun htw12 0
      exact (add_left_cancel (a := ω e1 e2 0) (by rw [h, add_comm])).symm
    refine ⟨ω e1 e0 0, ω e1 e0 2, ω e1 e1 0, ω e1 e1 1, ω e1 e1 2,
      ω e1 e2 0, ω e1 e2 1, ω e1 e2 2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_0, h00_1, h00_2, h01_0, h01_1', h01_2, h02_0, h02_1, h02_2,
        h10_1', h20_vec, h21_vec, h22_vec]
  · rintro ⟨c211, c213, c221, c222, c223, c231, c232, c233, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA8`. -/
theorem isVectorConnesCocycle_threeDimA8_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA8 F).totalMagma ω ↔
      ∃ c331 c332 c333 : F, ω = threeDimA8Cocycle F c331 c332 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA8 F).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA8 F).totalMagma.twist e1 = e0 + e1 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA8 F).totalMagma.twist e2 = e1 + e2 := by
      ext k; fin_cases k <;> simp [e1, e2]
    have hm00 : (threeDimA8 F).totalMagma.mul e0 e0 = 0 := by ext k; fin_cases k <;> simp [e0]
    have hm01 : (threeDimA8 F).totalMagma.mul e0 e1 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hm10 : (threeDimA8 F).totalMagma.mul e1 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hm12 : (threeDimA8 F).totalMagma.mul e1 e2 = 0 := by ext k; fin_cases k <;> simp [e1, e2]
    have hm21 : (threeDimA8 F).totalMagma.mul e2 e1 = 0 := by ext k; fin_cases k <;> simp [e1, e2]
    have hm20 : (threeDimA8 F).totalMagma.mul e2 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm02 : (threeDimA8 F).totalMagma.mul e0 e2 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm22 : (threeDimA8 F).totalMagma.mul e2 e2 = (5 / 4 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e1, e2]; done) | (simp [e1, e2]; norm_num)
    have hc020 := hcoc e0 e2 e0
    rw [hm02, hm20, hm00, htw_e0, htw_e2] at hc020
    simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply,
      add_zero] at hc020
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc020 k
    have hc021 := hcoc e0 e2 e1
    rw [hm02, hm21, hm10, htw_e1] at hc021
    simp only [map_zero, LinearMap.zero_apply, map_smul, map_add, LinearMap.smul_apply,
      h10_vec] at hc021
    have h11_vec : ω e1 e1 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc021 k
    have hc022 := hcoc e0 e2 e2
    rw [hm02, hm22, hm20, htw_e0, htw_e2] at hc022
    simp only [map_zero, LinearMap.zero_apply, map_smul, map_add, LinearMap.smul_apply, h10_vec,
      h11_vec, smul_zero, zero_add, add_zero] at hc022
    have h12_vec : ω e1 e2 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc022 k
    have h00_vec : ω e0 e0 = 0 := by
      have h := htw e1 e0
      simp only [htw_e1, htw_e0, map_add, LinearMap.add_apply, h10_vec, map_zero,
        add_zero] at h
      exact h.symm
    have h01_vec : ω e0 e1 = 0 := by
      have h := htw e1 e1
      simp only [htw_e1, map_add, LinearMap.add_apply, h10_vec, h11_vec, map_zero,
        add_zero] at h
      simpa [h00_vec] using h.symm
    have h02_vec : ω e0 e2 = 0 := by
      have h := htw e1 e2
      simp only [htw_e1, htw_e2, map_add, LinearMap.add_apply, h11_vec, h12_vec, map_zero,
        add_zero] at h
      simpa [h01_vec] using h.symm
    have htw20 := htw e2 e0
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e2, htw_e0, map_add, LinearMap.add_apply,
      h10_vec, zero_add] at htw20
    have h20_1 : ω e2 e0 1 = 0 := by
      have h : ω e2 e0 0 + ω e2 e0 1 = ω e2 e0 0 := by simpa using congrFun htw20 0
      exact add_left_cancel (a := ω e2 e0 0) (by rw [h, add_zero])
    have h20_2 : ω e2 e0 2 = 0 := by
      have h : ω e2 e0 1 + ω e2 e0 2 = ω e2 e0 1 := by simpa using congrFun htw20 1
      exact add_left_cancel (a := ω e2 e0 1) (by rw [h, add_zero])
    have htw21 := htw e2 e1
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e2, htw_e1, map_add, LinearMap.add_apply,
      h10_vec, h11_vec, zero_add] at htw21
    have h21_2 : ω e2 e1 2 = 0 := by
      have h : ω e2 e1 1 + ω e2 e1 2 = ω e2 e0 1 + ω e2 e1 1 := by simpa using congrFun htw21 1
      rw [h20_1, zero_add] at h
      exact add_left_cancel (a := ω e2 e1 1) (by rw [h, add_zero])
    have h21_1 : ω e2 e1 1 = ω e2 e0 0 := by
      have h : ω e2 e1 0 + ω e2 e1 1 = ω e2 e0 0 + ω e2 e1 0 := by simpa using congrFun htw21 0
      exact add_left_cancel (a := ω e2 e1 0) (by rw [h, add_comm])
    have htw22 := htw e2 e2
    simp only [HomSplitAlgebra.totalMagma_twist, htw_e2, map_add, LinearMap.add_apply,
      h11_vec, h12_vec, zero_add] at htw22
    have h22_1 : ω e2 e2 1 = ω e2 e1 0 := by
      have h : ω e2 e2 0 + ω e2 e2 1 = ω e2 e1 0 + ω e2 e2 0 := by simpa using congrFun htw22 0
      exact add_left_cancel (a := ω e2 e2 0) (by rw [h, add_comm])
    have h22_2 : ω e2 e2 2 = ω e2 e0 0 := by
      have h : ω e2 e2 1 + ω e2 e2 2 = ω e2 e0 0 + ω e2 e2 1 := by
        simpa [h21_1] using congrFun htw22 1
      exact add_left_cancel (a := ω e2 e2 1) (by rw [h, add_comm])
    refine ⟨ω e2 e2 0, ω e2 e1 0, ω e2 e0 0, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_vec, h01_vec, h02_vec, h10_vec, h11_vec, h12_vec,
        h20_1, h20_2, h21_1, h21_2, h22_1, h22_2]
  · rintro ⟨c331, c332, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA9 F η` (universal in
`η : F`). -/
theorem isVectorConnesCocycle_threeDimA9_iff (η : F)
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA9 F η).totalMagma ω ↔
      ∃ c111 c112 c121 c122 c133 c233 c313 c323 c333 : F,
        ω = threeDimA9Cocycle F c111 c112 c121 c122 c133 c233 c313 c323 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA9 F η).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA9 F η).totalMagma.twist e1 = e1 := by
      ext k; fin_cases k <;> simp [e1]
    have htw_e2 : (threeDimA9 F η).totalMagma.twist e2 = 0 := by
      ext k; fin_cases k <;> simp [e2]
    have hm00 : (threeDimA9 F η).totalMagma.mul e0 e0 = e1 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have hm01 : (threeDimA9 F η).totalMagma.mul e0 e1 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hm10 : (threeDimA9 F η).totalMagma.mul e1 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hc000 := hcoc e0 e0 e0
    rw [hm00, htw_e0] at hc000
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_mul_vec (n := 3) (by norm_num) fun k ↦ by
      have hk := congrFun hc000 k
      simp only [Pi.add_apply, Pi.zero_apply] at hk
      calc
        ((3 : ℕ) : F) * ω e1 e0 k = ω e1 e0 k + ω e1 e0 k + ω e1 e0 k := by norm_num; ring
        _ = 0 := hk
    have hc001 := hcoc e0 e0 e1
    rw [hm00, hm01, hm10, htw_e0, htw_e1] at hc001
    simp only [map_zero, LinearMap.zero_apply, add_zero] at hc001
    have h00_2 : ω e0 e0 2 = 0 := by
      have h := htw e0 e0
      simpa [htw_e0] using (congrFun h 2).symm
    have h01_2 : ω e0 e1 2 = 0 := by
      have h := htw e0 e1
      simpa [htw_e0, htw_e1] using (congrFun h 2).symm
    have h02_0 : ω e0 e2 0 = 0 := by
      simpa [htw_e0, htw_e2] using congrFun (htw e0 e2) 0
    have h02_1 : ω e0 e2 1 = 0 := by
      simpa [htw_e0, htw_e2] using congrFun (htw e0 e2) 1
    have h12_0 : ω e1 e2 0 = 0 := by
      simpa [htw_e1, htw_e2] using congrFun (htw e1 e2) 0
    have h12_1 : ω e1 e2 1 = 0 := by
      simpa [htw_e1, htw_e2] using congrFun (htw e1 e2) 1
    have h20_0 : ω e2 e0 0 = 0 := by
      simpa [htw_e0, htw_e2] using congrFun (htw e2 e0) 0
    have h20_1 : ω e2 e0 1 = 0 := by
      simpa [htw_e0, htw_e2] using congrFun (htw e2 e0) 1
    have h21_0 : ω e2 e1 0 = 0 := by
      simpa [htw_e1, htw_e2] using congrFun (htw e2 e1) 0
    have h21_1 : ω e2 e1 1 = 0 := by
      simpa [htw_e1, htw_e2] using congrFun (htw e2 e1) 1
    have h22_0 : ω e2 e2 0 = 0 := by
      simpa [htw_e2] using congrFun (htw e2 e2) 0
    have h22_1 : ω e2 e2 1 = 0 := by
      simpa [htw_e2] using congrFun (htw e2 e2) 1
    refine ⟨ω e0 e0 0, ω e0 e0 1, ω e0 e1 0, ω e0 e1 1,
      ω e0 e2 2, ω e1 e2 2, ω e2 e0 2, ω e2 e1 2, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_2, h01_2, h02_0, h02_1, h10_vec, hc001,
        h12_0, h12_1, h20_0, h20_1, h21_0, h21_1, h22_0, h22_1]
  · rintro ⟨c111, c112, c121, c122, c133, c233, c313, c323, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA11`. -/
theorem isVectorConnesCocycle_threeDimA11_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA11 F).totalMagma ω ↔
      ∃ c122 c212 c222 c232 c311 c313 c322 c331 c333 : F,
        ω = threeDimA11Cocycle F c122 c212 c222 c232 c311 c313 c322 c331 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA11 F).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA11 F).totalMagma.twist e1 = 0 := by
      ext k; fin_cases k <;> simp [e1]
    have htw_e2 : (threeDimA11 F).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have h01_0 : ω e0 e1 0 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e0 e1) 0
    have h01_2 : ω e0 e1 2 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e0 e1) 2
    have h10_0 : ω e1 e0 0 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e1 e0) 0
    have h10_2 : ω e1 e0 2 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e1 e0) 2
    have h11_0 : ω e1 e1 0 = 0 := by
      simpa [e1, vec3_zero] using congrFun (htw e1 e1) 0
    have h11_2 : ω e1 e1 2 = 0 := by
      simpa [e1, vec3_zero] using congrFun (htw e1 e1) 2
    have h12_0 : ω e1 e2 0 = 0 := by
      simpa [e1, e2, vec3_zero] using congrFun (htw e1 e2) 0
    have h12_2 : ω e1 e2 2 = 0 := by
      simpa [e1, e2, vec3_zero] using congrFun (htw e1 e2) 2
    have h21_0 : ω e2 e1 0 = 0 := by
      simpa [e1, e2, vec3_zero] using congrFun (htw e2 e1) 0
    have h21_2 : ω e2 e1 2 = 0 := by
      simpa [e1, e2, vec3_zero] using congrFun (htw e2 e1) 2
    have h00_1 : ω e0 e0 1 = 0 := by
      simpa [e0] using (congrFun (htw e0 e0) 1).symm
    have h02_1 : ω e0 e2 1 = 0 := by
      simpa [e0, e2] using (congrFun (htw e0 e2) 1).symm
    have h20_1 : ω e2 e0 1 = 0 := by
      simpa [e0, e2] using (congrFun (htw e2 e0) 1).symm
    have h22_1 : ω e2 e2 1 = 0 := by
      simpa [e2] using (congrFun (htw e2 e2) 1).symm
    have hm00 : (threeDimA11 F).totalMagma.mul e0 e0 = 0 := by
      ext k; fin_cases k <;> simp [e0]
    have hm01 : (threeDimA11 F).totalMagma.mul e0 e1 = (2 : F) • e0 := by
      ext k; fin_cases k <;> first | (simp [e0, e1]; done) | (simp [e0, e1]; ring)
    have hm10 : (threeDimA11 F).totalMagma.mul e1 e0 = (2 : F) • e0 := by
      ext k; fin_cases k <;> first | (simp [e0, e1]; done) | (simp [e0, e1]; ring)
    have hm12 : (threeDimA11 F).totalMagma.mul e1 e2 = e0 := by
      ext k; fin_cases k <;> simp [e0, e1, e2]
    have hm20 : (threeDimA11 F).totalMagma.mul e2 e0 = 0 := by
      ext k; fin_cases k <;> simp [e0, e2]
    have hc010 := hcoc e0 e1 e0
    rw [hm01, hm10, hm00, htw_e0, htw_e1] at hc010
    simp only [map_zero, map_smul, LinearMap.smul_apply, add_zero] at hc010
    have h00_vec : ω e0 e0 = 0 := vec3_eq_zero_of_mul_vec (n := 4) (by norm_num) fun k ↦ by
      have hk := congrFun hc010 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      calc
        ((4 : ℕ) : F) * ω e0 e0 k = 2 * ω e0 e0 k + 2 * ω e0 e0 k := by norm_num; ring
        _ = 0 := hk
    have hc012 := hcoc e0 e1 e2
    rw [hm01, hm12, hm20, htw_e0, htw_e1, htw_e2] at hc012
    simp only [map_zero, map_smul, LinearMap.smul_apply, h00_vec, add_zero] at hc012
    have h02_vec : ω e0 e2 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc012 k
    refine ⟨ω e0 e1 1, ω e1 e0 1, ω e1 e1 1, ω e1 e2 1,
      ω e2 e0 0, ω e2 e0 2, ω e2 e1 1, ω e2 e2 0, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_vec, h01_0, h01_2, h02_vec, h10_0, h10_2,
        h11_0, h11_2, h12_0, h12_2, h20_1, h21_0, h21_2, h22_1]
  · rintro ⟨c122, c212, c222, c232, c311, c313, c322, c331, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA12`. -/
theorem isVectorConnesCocycle_threeDimA12_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA12 F).totalMagma ω ↔
      ∃ c111 c113 c122 c131 c133 c222 c311 c313 c322 c331 c333 : F,
        ω = threeDimA12Cocycle F c111 c113 c122 c131 c133 c222 c311 c313 c322 c331 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA12 F).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e2 : (threeDimA12 F).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have h01_0 : ω e0 e1 0 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e0 e1) 0
    have h01_2 : ω e0 e1 2 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e0 e1) 2
    have h11_0 : ω e1 e1 0 = 0 := by
      simpa [e1, vec3_zero] using congrFun (htw e1 e1) 0
    have h11_2 : ω e1 e1 2 = 0 := by
      simpa [e1, vec3_zero] using congrFun (htw e1 e1) 2
    have h21_0 : ω e2 e1 0 = 0 := by
      simpa [e1, e2, vec3_zero] using congrFun (htw e2 e1) 0
    have h21_2 : ω e2 e1 2 = 0 := by
      simpa [e1, e2, vec3_zero] using congrFun (htw e2 e1) 2
    have h00_1 : ω e0 e0 1 = 0 := by
      simpa [e0] using (congrFun (htw e0 e0) 1).symm
    have h02_1 : ω e0 e2 1 = 0 := by
      simpa [e0, e2] using (congrFun (htw e0 e2) 1).symm
    have h20_1 : ω e2 e0 1 = 0 := by
      simpa [e0, e2] using (congrFun (htw e2 e0) 1).symm
    have h22_1 : ω e2 e2 1 = 0 := by
      simpa [e2] using (congrFun (htw e2 e2) 1).symm
    have hm00 : (threeDimA12 F).totalMagma.mul e0 e0 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1]; done) | (simp [e0, e1]; ring)
    have hm02 : (threeDimA12 F).totalMagma.mul e0 e2 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; ring)
    have hm20 : (threeDimA12 F).totalMagma.mul e2 e0 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; ring)
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_cocycle_diag hcoc hm00 htw_e0
    have hc002 := hcoc e0 e0 e2
    rw [hm00, hm02, hm20, htw_e0, htw_e2] at hc002
    simp only [map_smul, LinearMap.smul_apply, h10_vec, smul_zero, add_zero] at hc002
    have h12_vec : ω e1 e2 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc002 k
    refine ⟨ω e0 e0 0, ω e0 e0 2, ω e0 e1 1, ω e0 e2 0, ω e0 e2 2, ω e1 e1 1,
      ω e2 e0 0, ω e2 e0 2, ω e2 e1 1, ω e2 e2 0, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_1, h01_0, h01_2, h02_1, h10_vec,
        h11_0, h11_2, h12_vec, h20_1, h21_0, h21_2, h22_1]
  · rintro ⟨c111, c113, c122, c131, c133, c222, c311, c313, c322, c331, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA13`. -/
theorem isVectorConnesCocycle_threeDimA13_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA13 F).totalMagma ω ↔
      ∃ c111 c211 c222 c223 c232 c233 c311 : F,
        ω = threeDimA13Cocycle F c111 c211 c222 c223 c232 c233 c311 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA13 F).totalMagma.twist e0 = 0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA13 F).totalMagma.twist e1 = e1 := by
      ext k; fin_cases k <;> simp [e1]
    have htw_e2 : (threeDimA13 F).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have h00_1 : ω e0 e0 1 = 0 := by
      simpa [e0, vec3_zero] using congrFun (htw e0 e0) 1
    have h00_2 : ω e0 e0 2 = 0 := by
      simpa [e0, vec3_zero] using congrFun (htw e0 e0) 2
    have h10_1 : ω e1 e0 1 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e1 e0) 1
    have h10_2 : ω e1 e0 2 = 0 := by
      simpa [e0, e1, vec3_zero] using congrFun (htw e1 e0) 2
    have h20_1 : ω e2 e0 1 = 0 := by
      simpa [e0, e2, vec3_zero] using congrFun (htw e2 e0) 1
    have h20_2 : ω e2 e0 2 = 0 := by
      simpa [e0, e2, vec3_zero] using congrFun (htw e2 e0) 2
    have h11_0 : ω e1 e1 0 = 0 := by
      simpa [e1] using (congrFun (htw e1 e1) 0).symm
    have h12_0 : ω e1 e2 0 = 0 := by
      simpa [e1, e2] using (congrFun (htw e1 e2) 0).symm
    have hm00 : (threeDimA13 F).totalMagma.mul e0 e0 = (2 : F) • (e0 + e2) := by
      ext k; fin_cases k <;> first | (simp [e0, e2]; done) | (simp [e0, e2]; ring)
    have hm11 : (threeDimA13 F).totalMagma.mul e1 e1 = (2 : F) • e0 := by
      ext k; fin_cases k <;> first | (simp [e0, e1]; done) | (simp [e0, e1]; ring)
    have hm01 : (threeDimA13 F).totalMagma.mul e0 e1 = 0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have hm10 : (threeDimA13 F).totalMagma.mul e1 e0 = 0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have hm02 : (threeDimA13 F).totalMagma.mul e0 e2 = 0 := by
      ext k; fin_cases k <;> simp [e0, e2]
    have hm20 : (threeDimA13 F).totalMagma.mul e2 e0 = 0 := by
      ext k; fin_cases k <;> simp [e0, e2]
    have hm12 : (threeDimA13 F).totalMagma.mul e1 e2 = 0 := by
      ext k; fin_cases k <;> simp [e1, e2]
    have hm21 : (threeDimA13 F).totalMagma.mul e2 e1 = 0 := by
      ext k; fin_cases k <;> simp [e1, e2]
    have h01_vec : ω e0 e1 = 0 := vec3_eq_zero_of_cocycle_diag hcoc hm11 htw_e1
    have hc112 := hcoc e1 e1 e2
    rw [hm11, hm12, hm21, htw_e1, htw_e2] at hc112
    simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply,
      add_zero] at hc112
    have h02_vec : ω e0 e2 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc112 k
    have hc001 := hcoc e0 e0 e1
    rw [hm00, hm01, hm10, htw_e0, htw_e1] at hc001
    simp only [map_zero, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      h01_vec, zero_add, add_zero] at hc001
    have h21_vec : ω e2 e1 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc001 k
    have hc002 := hcoc e0 e0 e2
    rw [hm00, hm02, hm20, htw_e0, htw_e2] at hc002
    simp only [map_zero, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      h02_vec, zero_add, add_zero] at hc002
    have h22_vec : ω e2 e2 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc002 k
    refine ⟨ω e0 e0 0, ω e1 e0 0, ω e1 e1 1, ω e1 e1 2, ω e1 e2 1, ω e1 e2 2, ω e2 e0 0, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_1, h00_2, h01_vec, h02_vec, h10_1, h10_2,
        h11_0, h12_0, h20_1, h20_2, h21_vec, h22_vec]
  · rintro ⟨c111, c211, c222, c223, c232, c233, c311, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

private lemma eq_zero_of_neg_two_mul_eq {v : F} (h : (-2 : F) * v = v) : v = 0 := by
  have h3 : (3 : F) * v = 0 := by
    calc
      (3 : F) * v = v - (-2 : F) * v := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private lemma eq_zero_of_neg_two_mul_eq_four_mul {v : F} (h : (-2 : F) * v = 4 * v) : v = 0 := by
  have h6 : (6 : F) * v = 0 := by
    calc
      (6 : F) * v = 4 * v - (-2 : F) * v := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  exact (mul_eq_zero.mp h6).resolve_left (by norm_num)

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA15`. -/
theorem isVectorConnesCocycle_threeDimA15_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA15 F).totalMagma ω ↔
      ∃ c111 c113 c122 c131 c133 c311 c313 c322 c331 c333 : F,
        ω = threeDimA15Cocycle F c111 c113 c122 c131 c133 c311 c313 c322 c331 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA15 F).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA15 F).totalMagma.twist e1 = ![0, -2, 0] := by
      ext k; fin_cases k <;> simp [e1]
    have htw_e2 : (threeDimA15 F).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have h00_1 : ω e0 e0 1 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [e0] using congrFun (htw e0 e0) 1)
    have h02_1 : ω e0 e2 1 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [e0, e2] using congrFun (htw e0 e2) 1)
    have h20_1 : ω e2 e0 1 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [e0, e2] using congrFun (htw e2 e0) 1)
    have h22_1 : ω e2 e2 1 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [e2] using congrFun (htw e2 e2) 1)
    have hvec : (![0, -2, 0] : Fin 3 → F) = (-2 : F) • e1 := by ext k; fin_cases k <;> simp [e1]
    have h01_0 : ω e0 e1 0 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [htw_e0, htw_e1, hvec] using (congrFun (htw e0 e1) 0).symm)
    have h01_2 : ω e0 e1 2 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [htw_e0, htw_e1, hvec] using (congrFun (htw e0 e1) 2).symm)
    have h21_0 : ω e2 e1 0 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [htw_e2, htw_e1, hvec] using (congrFun (htw e2 e1) 0).symm)
    have h21_2 : ω e2 e1 2 = 0 := eq_zero_of_neg_two_mul_eq (by
      simpa [htw_e2, htw_e1, hvec] using (congrFun (htw e2 e1) 2).symm)
    have h11_0 : ω e1 e1 0 = 0 := by
      have h : ω e1 e1 0 = -2 * (-2 * ω e1 e1 0) := by
        simpa [htw_e1, hvec] using congrFun (htw e1 e1) 0
      have h3 : (3 : F) * ω e1 e1 0 = 0 := by
        calc (3 : F) * ω e1 e1 0 = (-2 * (-2 * ω e1 e1 0)) - ω e1 e1 0 := by ring
          _ = 0 := sub_eq_zero.mpr h.symm
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    have h11_1 : ω e1 e1 1 = 0 := eq_zero_of_neg_two_mul_eq_four_mul (by
      have h : -2 * ω e1 e1 1 = -2 * (-2 * ω e1 e1 1) := by
        simpa [htw_e1, hvec] using congrFun (htw e1 e1) 1
      calc
        (-2 : F) * ω e1 e1 1 = -2 * (-2 * ω e1 e1 1) := h
        _ = 4 * ω e1 e1 1 := by ring)
    have h11_2 : ω e1 e1 2 = 0 := by
      have h : ω e1 e1 2 = -2 * (-2 * ω e1 e1 2) := by
        simpa [htw_e1, hvec] using congrFun (htw e1 e1) 2
      have h3 : (3 : F) * ω e1 e1 2 = 0 := by
        calc (3 : F) * ω e1 e1 2 = (-2 * (-2 * ω e1 e1 2)) - ω e1 e1 2 := by ring
          _ = 0 := sub_eq_zero.mpr h.symm
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    have hm00 : (threeDimA15 F).totalMagma.mul e0 e0 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1]; done) | (simp [e0, e1]; ring)
    have hm22 : (threeDimA15 F).totalMagma.mul e2 e2 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e1, e2]; done) | (simp [e1, e2]; ring)
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_cocycle_diag hcoc hm00 htw_e0
    have h12_vec : ω e1 e2 = 0 := vec3_eq_zero_of_cocycle_diag hcoc hm22 htw_e2
    refine ⟨ω e0 e0 0, ω e0 e0 2, ω e0 e1 1, ω e0 e2 0, ω e0 e2 2,
      ω e2 e0 0, ω e2 e0 2, ω e2 e1 1, ω e2 e2 0, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_1, h01_0, h01_2, h02_1, h10_vec,
        h11_0, h11_1, h11_2, h12_vec, h20_1, h21_0, h21_2, h22_1]
  · rintro ⟨c111, c113, c122, c131, c133, c311, c313, c322, c331, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA16`. -/
theorem isVectorConnesCocycle_threeDimA16_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA16 F).totalMagma ω ↔
      ∃ v00 v01 v02 v20 v21 v22 : Fin 3 → F,
        ω = threeDimA16Cocycle F v00 v01 v02 v20 v21 v22 := by
  constructor
  · rintro ⟨_, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA16 F).totalMagma.twist e0 = e0 := rfl
    have htw_e1 : (threeDimA16 F).totalMagma.twist e1 = e1 := rfl
    have htw_e2 : (threeDimA16 F).totalMagma.twist e2 = e2 := rfl
    have hm00 : (threeDimA16 F).totalMagma.mul e0 e0 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1]; done) | (simp [e0, e1]; ring)
    have hm01 : (threeDimA16 F).totalMagma.mul e0 e1 = 0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have hm10 : (threeDimA16 F).totalMagma.mul e1 e0 = 0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have hm02 : (threeDimA16 F).totalMagma.mul e0 e2 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; ring)
    have hm20 : (threeDimA16 F).totalMagma.mul e2 e0 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; ring)
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_cocycle_diag hcoc hm00 htw_e0
    have hc001 := hcoc e0 e0 e1
    rw [hm00, hm01, hm10, htw_e0, htw_e1] at hc001
    simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply,
      add_zero] at hc001
    have h11_vec : ω e1 e1 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc001 k
    have hc002 := hcoc e0 e0 e2
    rw [hm00, hm02, hm20, htw_e0, htw_e2] at hc002
    simp only [map_smul, LinearMap.smul_apply, h10_vec, smul_zero, add_zero] at hc002
    have h12_vec : ω e1 e2 = 0 := vec3_eq_zero_of_mul_vec (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc002 k
    refine ⟨ω e0 e0, ω e0 e1, ω e0 e2, ω e2 e0, ω e2 e1, ω e2 e2, ?_⟩
    refine fin3_bilin_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h10_vec, h11_vec, h12_vec]
  · rintro ⟨v00, v01, v02, v20, v21, v22, rfl⟩
    refine ⟨fun _ _ ↦ rfl, fun a b c ↦ ?_⟩
    ext i; fin_cases i <;> simp

end Characterizations

/-! ### 3. Missing-Cocycle and Nonzero-Cocycle Errata Witnesses -/

section MissingCocycleWitnesses

variable {F : Type u} [Field F]

/-- Every `(c211, c231, c322, c333)` defines a valid vector-valued Connes cocycle on `threeDimA2`,
and each of the four omitted basis cocycles escapes the printed 3-parameter table. -/
theorem threeDimA2_missing_cocycle_witness :
    (∀ c211 c231 c322 c333 : F,
      IsVectorConnesCocycle (threeDimA2 F).totalMagma
        (threeDimA2Cocycle F 0 c211 0 c231 0 c322 c333)) ∧
      ∀ c121 c221 c321 : F,
        threeDimA2Cocycle F 0 1 0 0 0 0 0 ≠ threeDimA2Cocycle F c121 0 c221 0 c321 0 0 ∧
        threeDimA2Cocycle F 0 0 0 1 0 0 0 ≠ threeDimA2Cocycle F c121 0 c221 0 c321 0 0 ∧
        threeDimA2Cocycle F 0 0 0 0 0 1 0 ≠ threeDimA2Cocycle F c121 0 c221 0 c321 0 0 ∧
        threeDimA2Cocycle F 0 0 0 0 0 0 1 ≠ threeDimA2Cocycle F c121 0 c221 0 c321 0 0 := by
  refine ⟨fun c211 c231 c322 c333 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun c121 c221 c321 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![1, 0, 0] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![0, 0, 1] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 0, 1] ![0, 1, 0] 1) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 0, 1] ![0, 0, 1] 2) h
    simp at hv

/-- `threeDimA7 F η` admits the full 8-parameter space of nonzero vector-valued Connes cocycles
for every `η : F`, refuting the printed claim `ω = 0`. -/
theorem threeDimA7_nonzero_cocycle_witness (η : F) :
    (∀ c211 c213 c221 c222 c223 c231 c232 c233 : F,
      IsVectorConnesCocycle (threeDimA7 F η).totalMagma
        (threeDimA7Cocycle F c211 c213 c221 c222 c223 c231 c232 c233)) ∧
      threeDimA7Cocycle F 1 1 1 1 1 1 1 1 ≠ 0 := by
  refine ⟨fun c211 c213 c221 c222 c223 c231 c232 c233 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun h ↦ ?_⟩
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![1, 0, 0] 0) h
    simp at hv

/-- `threeDimA8 F` admits a 3-parameter space of nonzero vector-valued Connes cocycles
(`c331, c332, c333`), refuting the printed claim `ω = 0`. -/
theorem threeDimA8_nonzero_cocycle_witness :
    (∀ c331 c332 c333 : F,
      IsVectorConnesCocycle (threeDimA8 F).totalMagma (threeDimA8Cocycle F c331 c332 c333)) ∧
      threeDimA8Cocycle F 1 0 0 ≠ 0 ∧
      threeDimA8Cocycle F 0 1 0 ≠ 0 ∧
      threeDimA8Cocycle F 0 0 1 ≠ 0 := by
  refine ⟨fun c331 c332 c333 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![0, 0, 1] ![0, 0, 1] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 0, 1] ![0, 0, 1] 1) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 0, 1] ![0, 0, 1] 2) h
    simp at hv

/-- Every `(c111, c112, c121, c122)` defines a valid vector-valued Connes cocycle on
`threeDimA9 F η` independent of `η`, and each omitted basis cocycle escapes the printed
5-parameter table. -/
theorem threeDimA9_missing_cocycle_witness (η : F) :
    (∀ c111 c112 c121 c122 : F,
      IsVectorConnesCocycle (threeDimA9 F η).totalMagma
        (threeDimA9Cocycle F c111 c112 c121 c122 0 0 0 0 0)) ∧
      ∀ c133 c233 c313 c323 c333 : F,
        threeDimA9Cocycle F 1 0 0 0 0 0 0 0 0 ≠
          threeDimA9Cocycle F 0 0 0 0 c133 c233 c313 c323 c333 ∧
        threeDimA9Cocycle F 0 1 0 0 0 0 0 0 0 ≠
          threeDimA9Cocycle F 0 0 0 0 c133 c233 c313 c323 c333 ∧
        threeDimA9Cocycle F 0 0 1 0 0 0 0 0 0 ≠
          threeDimA9Cocycle F 0 0 0 0 c133 c233 c313 c323 c333 ∧
        threeDimA9Cocycle F 0 0 0 1 0 0 0 0 0 ≠
          threeDimA9Cocycle F 0 0 0 0 c133 c233 c313 c323 c333 := by
  refine ⟨fun c111 c112 c121 c122 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun c133 c233 c313 c323 c333 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![1, 0, 0] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![1, 0, 0] 1) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![0, 1, 0] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![0, 1, 0] 1) h
    simp at hv

/-- On `threeDimA11`, `(c212, c232, c322)` define valid Connes cocycles (with
`ω(e₂, e₁) = c322 • e₁`), and both omitted basis cocycles `c212` and `c232` escape the printed
7-parameter table. -/
theorem threeDimA11_missing_cocycle_witness :
    (∀ c212 c232 c322 : F,
      IsVectorConnesCocycle (threeDimA11 F).totalMagma
        (threeDimA11Cocycle F 0 c212 0 c232 0 0 c322 0 0)) ∧
      (∀ c122 c222 c311 c313 c322 c331 c333 : F,
        threeDimA11Cocycle F 0 1 0 0 0 0 0 0 0 ≠
          threeDimA11Cocycle F c122 0 c222 0 c311 c313 c322 c331 c333 ∧
        threeDimA11Cocycle F 0 0 0 1 0 0 0 0 0 ≠
          threeDimA11Cocycle F c122 0 c222 0 c311 c313 c322 c331 c333) ∧
      threeDimA11Cocycle F 0 0 0 0 0 0 1 0 0 ![0, 0, 1] ![0, 1, 0] = ![0, 1, 0] := by
  refine ⟨fun c212 c232 c322 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun c122 c222 c311 c313 c322 c331 c333 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![1, 0, 0] 1) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![0, 0, 1] 1) h
    simp at hv
  · ext i; fin_cases i <;> simp

/-- On `threeDimA12`, `(c111, c113, c131, c133, c322)` define valid Connes cocycles (with
`ω(e₂, e₁) = c322 • e₁`), and each of the four omitted basis cocycles escapes the printed
7-parameter table. -/
theorem threeDimA12_missing_cocycle_witness :
    (∀ c111 c113 c131 c133 c322 : F,
      IsVectorConnesCocycle (threeDimA12 F).totalMagma
        (threeDimA12Cocycle F c111 c113 0 c131 c133 0 0 0 c322 0 0)) ∧
      (∀ c122 c222 c311 c313 c322 c331 c333 : F,
        threeDimA12Cocycle F 1 0 0 0 0 0 0 0 0 0 0 ≠
          threeDimA12Cocycle F 0 0 c122 0 0 c222 c311 c313 c322 c331 c333 ∧
        threeDimA12Cocycle F 0 1 0 0 0 0 0 0 0 0 0 ≠
          threeDimA12Cocycle F 0 0 c122 0 0 c222 c311 c313 c322 c331 c333 ∧
        threeDimA12Cocycle F 0 0 0 1 0 0 0 0 0 0 0 ≠
          threeDimA12Cocycle F 0 0 c122 0 0 c222 c311 c313 c322 c331 c333 ∧
        threeDimA12Cocycle F 0 0 0 0 1 0 0 0 0 0 0 ≠
          threeDimA12Cocycle F 0 0 c122 0 0 c222 c311 c313 c322 c331 c333) ∧
      threeDimA12Cocycle F 0 0 0 0 0 0 0 0 1 0 0 ![0, 0, 1] ![0, 1, 0] = ![0, 1, 0] := by
  refine ⟨fun c111 c113 c131 c133 c322 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun c122 c222 c311 c313 c322 c331 c333 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩,
    ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![1, 0, 0] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![1, 0, 0] 2) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![0, 0, 1] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![0, 0, 1] 2) h
    simp at hv
  · ext i; fin_cases i <;> simp

/-- Every `(c222, c223, c232, c233)` defines a valid vector-valued Connes cocycle on `threeDimA13`,
and each of the four omitted basis cocycles escapes the printed 3-parameter table. -/
theorem threeDimA13_missing_cocycle_witness :
    (∀ c222 c223 c232 c233 : F,
      IsVectorConnesCocycle (threeDimA13 F).totalMagma
        (threeDimA13Cocycle F 0 0 c222 c223 c232 c233 0)) ∧
      ∀ c111 c211 c311 : F,
        threeDimA13Cocycle F 0 0 1 0 0 0 0 ≠ threeDimA13Cocycle F c111 c211 0 0 0 0 c311 ∧
        threeDimA13Cocycle F 0 0 0 1 0 0 0 ≠ threeDimA13Cocycle F c111 c211 0 0 0 0 c311 ∧
        threeDimA13Cocycle F 0 0 0 0 1 0 0 ≠ threeDimA13Cocycle F c111 c211 0 0 0 0 c311 ∧
        threeDimA13Cocycle F 0 0 0 0 0 1 0 ≠ threeDimA13Cocycle F c111 c211 0 0 0 0 c311 := by
  refine ⟨fun c222 c223 c232 c233 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun c111 c211 c311 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![0, 1, 0] 1) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![0, 1, 0] 2) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![0, 0, 1] 1) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 1, 0] ![0, 0, 1] 2) h
    simp at hv

end MissingCocycleWitnesses

end Papers.arxiv_2512_06798
