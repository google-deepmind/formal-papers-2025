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
# Vector-Valued Connes Cocycles on the Remaining Six Listed 3-Dimensional Algebras

This module completes Theorem 7.4 of Basdouri, Jendoubi, and Damdji (`arXiv:2512.06798`) by
characterizing `IsVectorConnesCocycle` on `(threeDimAi F).totalMagma` for the remaining six
listed 3-dimensional algebras (`A₁, A₃, A₄(η), A₅, A₁₀, A₁₄`), complementing
`Papers.arxiv_2512_06798.Classification3DCocycles` (which covers the ten valid Hom-rhizaform
representatives).

## Main declarations

- `threeDimA1Cocycle`, `threeDimA3Cocycle`, `threeDimA4Cocycle`, `threeDimA5Cocycle`,
  `threeDimA10Cocycle`, `threeDimA14Cocycle`: exact parametric families of bilinear maps
  `(Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)` over any commutative ring `R`, together
  with `@[simp, grind =]` coordinate evaluation lemmas `*_apply`.
- `isVectorConnesCocycle_threeDimA1_iff`, `isVectorConnesCocycle_threeDimA3_iff`,
  `isVectorConnesCocycle_threeDimA4_iff`, `isVectorConnesCocycle_threeDimA5_iff`,
  `isVectorConnesCocycle_threeDimA10_iff`, `isVectorConnesCocycle_threeDimA14_iff`: exact
  characterizations of `IsVectorConnesCocycle` over any characteristic-`0` field `F` (universal in
  `η : F` for `A₄`).
- `threeDimA1_missing_cocycle_witness`, `threeDimA3_cocycle_errata_witness`,
  `threeDimA4_missing_cocycle_witness`, `threeDimA10_missing_cocycle_witness`: witnesses
  documenting omitted cocycle parameters (`A₁, A₃, A₄, A₁₀`) and the non-equivariant printed
  term `c₃₁¹ e₂` in `A₃`.
-/

public section

namespace Papers.arxiv_2512_06798

universe u

/-! ### 1. Parametric Cocycle Families for `A₁, A₃, A₄, A₅, A₁₀, A₁₄` -/

section Families

variable (R : Type u) [CommRing R]

/-- Parametric family of vector-valued Connes cocycles for `threeDimA1`:
`ω(e₀, e₂) = c₁₃¹ e₀`, `ω(e₁, e₁) = c₃₃² e₀`, `ω(e₁, e₂) = c₂₃¹ e₀`,
`ω(e₂, e₂) = c₃₃¹ e₀ + c₃₃² e₁`. -/
def threeDimA1Cocycle (c131 c231 c331 c332 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R 0 0 c131 0 c332 c231 0 0 c331)
    (threeDimCoordForm R 0 0 0 0 0 0 0 0 c332)
    0

/-- Parametric family of vector-valued Connes cocycles for `threeDimA3`:
`ω(e₀, e₀) = c₂₂² e₀`, `ω(e₀, e₁) = c₁₂¹ e₀`, `ω(e₁, e₁) = c₂₂¹ e₀ + c₂₂² e₁`,
`ω(e₂, e₀) = c₃₂² e₀`, `ω(e₂, e₁) = c₃₂¹ e₀ + c₃₂² e₁`, `ω(e₂, e₂) = c₃₃³ e₂`. -/
def threeDimA3Cocycle (c121 c221 c222 c321 c322 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R c222 c121 0 0 c221 0 c322 c321 0)
    (threeDimCoordForm R 0 0 0 0 c222 0 0 c322 0)
    (threeDimCoordForm R 0 0 0 0 0 0 0 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA4`:
`ω(e₀, e₀) = c₂₂² e₀`, `ω(e₀, e₁) = c₁₂¹ e₀`, `ω(e₁, e₁) = c₂₂¹ e₀ + c₂₂² e₁`,
`ω(e₂, e₁) = c₃₂¹ e₀`. -/
def threeDimA4Cocycle (c121 c221 c222 c321 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R c222 c121 0 0 c221 0 0 c321 0)
    (threeDimCoordForm R 0 0 0 0 c222 0 0 0 0)
    0

/-- Parametric family of vector-valued Connes cocycles for `threeDimA5`:
`ω(e₀, e₂) = c₁₃³ e₂`, `ω(e₁, e₂) = c₂₃³ e₂`, `ω(e₂, e₂) = c₃₃³ e₂`. -/
def threeDimA5Cocycle (c133 c233 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R 0 0 (threeDimCoordForm R 0 0 c133 0 0 c233 0 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA10`:
`ω(e₀, e₀) = c₁₁¹ e₀ + c₁₁² e₁`, `ω(e₀, e₁) = c₁₂¹ e₀ + c₁₂² e₁`,
`ω(e₀, e₂) = c₁₃³ e₂`, `ω(e₁, e₂) = c₂₃³ e₂`, `ω(e₂, e₂) = c₃₃³ e₂`. -/
def threeDimA10Cocycle (c111 c112 c121 c122 c133 c233 c333 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R
    (threeDimCoordForm R c111 c121 0 0 0 0 0 0 0)
    (threeDimCoordForm R c112 c122 0 0 0 0 0 0 0)
    (threeDimCoordForm R 0 0 c133 0 0 c233 0 0 c333)

/-- Parametric family of vector-valued Connes cocycles for `threeDimA14`:
`ω(e₀, e₀) = c₁₁¹ e₀`, `ω(e₁, e₀) = c₂₁¹ e₀`, `ω(e₂, e₀) = c₃₁¹ e₀`. -/
def threeDimA14Cocycle (c111 c211 c311 : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  threeDimVecBilin R (threeDimCoordForm R c111 0 0 c211 0 0 c311 0 0) 0 0

variable {R}

@[simp, grind =] theorem threeDimA1Cocycle_apply
    (c131 c231 c331 c332 : R) (x y : Fin 3 → R) :
    threeDimA1Cocycle R c131 c231 c331 c332 x y =
      ![c131 * x 0 * y 2 + c332 * x 1 * y 1 + c231 * x 1 * y 2 + c331 * x 2 * y 2,
        c332 * x 2 * y 2,
        0] := by
  ext i; fin_cases i <;> simp [threeDimA1Cocycle]

@[simp, grind =] theorem threeDimA3Cocycle_apply
    (c121 c221 c222 c321 c322 c333 : R) (x y : Fin 3 → R) :
    threeDimA3Cocycle R c121 c221 c222 c321 c322 c333 x y =
      ![c222 * x 0 * y 0 + c121 * x 0 * y 1 + c221 * x 1 * y 1 +
          c322 * x 2 * y 0 + c321 * x 2 * y 1,
        c222 * x 1 * y 1 + c322 * x 2 * y 1,
        c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA3Cocycle]

@[simp, grind =] theorem threeDimA4Cocycle_apply
    (c121 c221 c222 c321 : R) (x y : Fin 3 → R) :
    threeDimA4Cocycle R c121 c221 c222 c321 x y =
      ![c222 * x 0 * y 0 + c121 * x 0 * y 1 + c221 * x 1 * y 1 + c321 * x 2 * y 1,
        c222 * x 1 * y 1,
        0] := by
  ext i; fin_cases i <;> simp [threeDimA4Cocycle]

@[simp, grind =] theorem threeDimA5Cocycle_apply
    (c133 c233 c333 : R) (x y : Fin 3 → R) :
    threeDimA5Cocycle R c133 c233 c333 x y =
      ![0, 0, c133 * x 0 * y 2 + c233 * x 1 * y 2 + c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA5Cocycle]

@[simp, grind =] theorem threeDimA10Cocycle_apply
    (c111 c112 c121 c122 c133 c233 c333 : R) (x y : Fin 3 → R) :
    threeDimA10Cocycle R c111 c112 c121 c122 c133 c233 c333 x y =
      ![c111 * x 0 * y 0 + c121 * x 0 * y 1,
        c112 * x 0 * y 0 + c122 * x 0 * y 1,
        c133 * x 0 * y 2 + c233 * x 1 * y 2 + c333 * x 2 * y 2] := by
  ext i; fin_cases i <;> simp [threeDimA10Cocycle]

@[simp, grind =] theorem threeDimA14Cocycle_apply
    (c111 c211 c311 : R) (x y : Fin 3 → R) :
    threeDimA14Cocycle R c111 c211 c311 x y =
      ![c111 * x 0 * y 0 + c211 * x 1 * y 0 + c311 * x 2 * y 0, 0, 0] := by
  ext i; fin_cases i <;> simp [threeDimA14Cocycle]

end Families

/-! ### 2. Exact Cocycle Characterizations for `A₁, A₃, A₄, A₅, A₁₀, A₁₄` -/

section Characterizations

private theorem fin3_bilin_ext' {R : Type u} [CommRing R]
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

private theorem vec3_zero' {R : Type u} [CommRing R] : (![0, 0, 0] : Fin 3 → R) = 0 := by
  ext i; fin_cases i <;> rfl

private theorem vec3_eq_zero_of_mul_vec' {F : Type u} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0)
    {v : Fin 3 → F} (h : ∀ k : Fin 3, (n : F) * v k = 0) : v = 0 := by
  ext k
  exact (mul_eq_zero.mp (h k)).resolve_left (Nat.cast_ne_zero.mpr hn)

variable {F : Type u} [Field F] [CharZero F]

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA1`. -/
theorem isVectorConnesCocycle_threeDimA1_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA1 F).totalMagma ω ↔
      ∃ c131 c231 c331 c332 : F, ω = threeDimA1Cocycle F c131 c231 c331 c332 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA1 F).totalMagma.twist e0 = 0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA1 F).totalMagma.twist e1 = e0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA1 F).totalMagma.twist e2 = e1 := by
      ext k; fin_cases k <;> simp [e1, e2]
    have h00_1 : ω e0 e0 1 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 0
    have h00_2 : ω e0 e0 2 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 1
    have h01_1 : ω e0 e1 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 0
    have h01_2 : ω e0 e1 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 1
    have h02_1 : ω e0 e2 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 0
    have h02_2 : ω e0 e2 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 1
    have h10_1 : ω e1 e0 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 0
    have h10_2 : ω e1 e0 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 1
    have h20_1 : ω e2 e0 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 0
    have h20_2 : ω e2 e0 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 1
    have h11_1 : ω e1 e1 1 = ω e0 e0 0 := by simpa [e0, e1] using congrFun (htw e1 e1) 0
    have h11_2 : ω e1 e1 2 = 0 := by simpa [e0, e1, h00_1] using congrFun (htw e1 e1) 1
    have h12_1 : ω e1 e2 1 = ω e0 e1 0 := by simpa [e0, e1, e2] using congrFun (htw e1 e2) 0
    have h12_2 : ω e1 e2 2 = 0 := by simpa [e0, e1, e2, h01_1] using congrFun (htw e1 e2) 1
    have h21_1 : ω e2 e1 1 = ω e1 e0 0 := by simpa [e0, e1, e2] using congrFun (htw e2 e1) 0
    have h21_2 : ω e2 e1 2 = 0 := by simpa [e0, e1, e2, h10_1] using congrFun (htw e2 e1) 1
    have h22_1 : ω e2 e2 1 = ω e1 e1 0 := by simpa [e1, e2] using congrFun (htw e2 e2) 0
    have h22_2 : ω e2 e2 2 = ω e1 e1 1 := by simpa [e1, e2] using congrFun (htw e2 e2) 1
    have hm00 : (threeDimA1 F).totalMagma.mul e0 e0 = 0 := by ext k; fin_cases k <;> simp [e0]
    have hm02 : (threeDimA1 F).totalMagma.mul e0 e2 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm20 : (threeDimA1 F).totalMagma.mul e2 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm01 : (threeDimA1 F).totalMagma.mul e0 e1 = e0 + e2 := by
      ext k; fin_cases k <;> simp [e0, e1, e2]
    have hm10 : (threeDimA1 F).totalMagma.mul e1 e0 = e0 + (3 / 2 : F) • e2 := by
      ext k; fin_cases k <;> simp [e0, e1, e2]
    have hm11 : (threeDimA1 F).totalMagma.mul e1 e1 = (2 : F) • (e0 + e2) := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm12 : (threeDimA1 F).totalMagma.mul e1 e2 = (2 : F) • (e0 + e2) := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm21 : (threeDimA1 F).totalMagma.mul e2 e1 = (2 : F) • (e0 + e2) := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hc111 := hcoc e1 e1 e1
    rw [hm11, htw_e1] at hc111
    have hsum0 : ω e0 e0 + ω e2 e0 = 0 := vec3_eq_zero_of_mul_vec' (n := 6) (by norm_num) fun k ↦ by
      have hk := congrFun hc111 k
      simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      calc
        ((6 : ℕ) : F) * (ω e0 e0 + ω e2 e0) k =
            2 * (ω e0 e0 k + ω e2 e0 k) + 2 * (ω e0 e0 k + ω e2 e0 k) +
              2 * (ω e0 e0 k + ω e2 e0 k) := by norm_num; ring
        _ = 0 := hk
    have hc011 := hcoc e0 e1 e1
    rw [hm01, hm11, hm10, htw_e0, htw_e1] at hc011
    simp only [map_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      add_zero] at hc011
    have h20_vec : ω e2 e0 = 0 := vec3_eq_zero_of_mul_vec' (n := 1) (by norm_num) fun k ↦ by
      have hk := congrFun hc011 k
      have hs := congrFun hsum0 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk hs
      calc
        ((1 : ℕ) : F) * ω e2 e0 k =
            2 * ((ω e0 e0 k + ω e2 e0 k) + (ω e0 e0 k + (3 / 2 : F) * ω e2 e0 k)) -
              4 * (ω e0 e0 k + ω e2 e0 k) := by norm_num; ring
        _ = 2 * 0 - 4 * 0 := by rw [hk, hs]
        _ = 0 := by ring
    have h00_vec : ω e0 e0 = 0 := by simpa [h20_vec] using hsum0
    have hc012 := hcoc e0 e1 e2
    rw [hm01, hm12, hm20, htw_e0, htw_e1, htw_e2] at hc012
    simp only [map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply, add_zero] at hc012
    have hc102 := hcoc e1 e0 e2
    rw [hm10, hm02, hm21, htw_e0, htw_e1, htw_e2] at hc102
    simp only [map_zero, LinearMap.zero_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, add_zero] at hc102
    have h21_vec : ω e2 e1 = 0 := vec3_eq_zero_of_mul_vec' (n := 1) (by norm_num) fun k ↦ by
      have hk1 := congrFun hc012 k
      have hk2 := congrFun hc102 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk1 hk2
      calc
        ((1 : ℕ) : F) * ω e2 e1 k =
            2 * (ω e0 e1 k + (3 / 2 : F) * ω e2 e1 k) - 2 * (ω e0 e1 k + ω e2 e1 k) := by
          norm_num; ring
        _ = 2 * 0 - 2 * 0 := by rw [hk2, hk1]
        _ = 0 := by ring
    have h01_vec : ω e0 e1 = 0 := by simpa [h21_vec] using hc012
    have h10_vec : ω e1 e0 = 0 := by
      ext k; fin_cases k <;> simp [h10_1, h10_2, ← h21_1, h21_vec]
    have h11_1' : ω e1 e1 1 = 0 := by simp [h11_1, h00_vec]
    have h12_1' : ω e1 e2 1 = 0 := by simp [h12_1, h01_vec]
    have h22_2' : ω e2 e2 2 = 0 := by rw [h22_2, h11_1']
    refine ⟨ω e0 e2 0, ω e1 e2 0, ω e2 e2 0, ω e2 e2 1, ?_⟩
    refine fin3_bilin_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_vec, h01_vec, h02_1, h02_2, h10_vec,
        h11_1', h11_2, h12_1', h12_2, h20_vec, h21_vec, h22_1, h22_2']
  · rintro ⟨c131, c231, c331, c332, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA3`. -/
theorem isVectorConnesCocycle_threeDimA3_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA3 F).totalMagma ω ↔
      ∃ c121 c221 c222 c321 c322 c333 : F,
        ω = threeDimA3Cocycle F c121 c221 c222 c321 c322 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA3 F).totalMagma.twist e0 = 0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA3 F).totalMagma.twist e1 = e0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA3 F).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have h00_1 : ω e0 e0 1 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 0
    have h00_2 : ω e0 e0 2 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 2
    have h01_1 : ω e0 e1 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 0
    have h01_2 : ω e0 e1 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 2
    have h02_1 : ω e0 e2 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 0
    have h02_2 : ω e0 e2 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 2
    have h10_1 : ω e1 e0 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 0
    have h10_2 : ω e1 e0 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 2
    have h20_1 : ω e2 e0 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 0
    have h20_2 : ω e2 e0 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 2
    have h11_1 : ω e1 e1 1 = ω e0 e0 0 := by simpa [e0, e1] using congrFun (htw e1 e1) 0
    have h11_2 : ω e1 e1 2 = 0 := by simpa [e0, e1, h00_2] using congrFun (htw e1 e1) 2
    have h12_1 : ω e1 e2 1 = ω e0 e2 0 := by simpa [e0, e1, e2] using congrFun (htw e1 e2) 0
    have h12_2 : ω e1 e2 2 = 0 := by simpa [e0, e1, e2, h02_2] using congrFun (htw e1 e2) 2
    have h21_1 : ω e2 e1 1 = ω e2 e0 0 := by simpa [e0, e1, e2] using congrFun (htw e2 e1) 0
    have h21_2 : ω e2 e1 2 = 0 := by simpa [e0, e1, e2, h20_2] using congrFun (htw e2 e1) 2
    have h22_1 : ω e2 e2 1 = 0 := by simpa [e2] using (congrFun (htw e2 e2) 1).symm
    have h22_0 : ω e2 e2 0 = 0 := by simpa [e2, h22_1] using (congrFun (htw e2 e2) 0).symm
    have hm11 : (threeDimA3 F).totalMagma.mul e1 e1 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e1]; done) | (simp [e1]; norm_num)
    have hm12 : (threeDimA3 F).totalMagma.mul e1 e2 = 0 := by ext k; fin_cases k <;> simp [e1, e2]
    have hm21 : (threeDimA3 F).totalMagma.mul e2 e1 = e1 := by ext k; fin_cases k <;> simp [e1, e2]
    have hc111 := hcoc e1 e1 e1
    rw [hm11, htw_e1] at hc111
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_mul_vec' (n := 6) (by norm_num) fun k ↦ by
      have hk := congrFun hc111 k
      simp only [map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hk
      calc
        ((6 : ℕ) : F) * ω e1 e0 k = 2 * ω e1 e0 k + 2 * ω e1 e0 k + 2 * ω e1 e0 k := by
          norm_num; ring
        _ = 0 := hk
    have hc112 := hcoc e1 e1 e2
    rw [hm11, hm12, hm21, htw_e1, htw_e2] at hc112
    simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, h10_vec,
      add_zero] at hc112
    have h12_vec : ω e1 e2 = 0 := vec3_eq_zero_of_mul_vec' (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc112 k
    have h02_0 : ω e0 e2 0 = 0 := by simp [← h12_1, h12_vec]
    refine ⟨ω e0 e1 0, ω e1 e1 0, ω e1 e1 1, ω e2 e1 0, ω e2 e1 1, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_1, h00_2, h01_1, h01_2, h02_0, h02_1, h02_2,
        h10_vec, h11_1, h11_2, h12_vec, h20_1, h20_2, h21_1, h21_2, h22_0, h22_1]
  · rintro ⟨c121, c221, c222, c321, c322, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA4 F η` (universal in
`η : F`). -/
theorem isVectorConnesCocycle_threeDimA4_iff (η : F)
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA4 F η).totalMagma ω ↔
      ∃ c121 c221 c222 c321 : F, ω = threeDimA4Cocycle F c121 c221 c222 c321 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA4 F η).totalMagma.twist e0 = 0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA4 F η).totalMagma.twist e1 = e0 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA4 F η).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have h00_1 : ω e0 e0 1 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 0
    have h00_2 : ω e0 e0 2 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 2
    have h01_1 : ω e0 e1 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 0
    have h01_2 : ω e0 e1 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 2
    have h02_1 : ω e0 e2 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 0
    have h02_2 : ω e0 e2 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 2
    have h10_1 : ω e1 e0 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 0
    have h10_2 : ω e1 e0 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 2
    have h20_1 : ω e2 e0 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 0
    have h20_2 : ω e2 e0 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 2
    have h11_1 : ω e1 e1 1 = ω e0 e0 0 := by simpa [e0, e1] using congrFun (htw e1 e1) 0
    have h11_2 : ω e1 e1 2 = 0 := by simpa [e0, e1, h00_2] using congrFun (htw e1 e1) 2
    have h12_1 : ω e1 e2 1 = ω e0 e2 0 := by simpa [e0, e1, e2] using congrFun (htw e1 e2) 0
    have h12_2 : ω e1 e2 2 = 0 := by simpa [e0, e1, e2, h02_2] using congrFun (htw e1 e2) 2
    have h21_1 : ω e2 e1 1 = ω e2 e0 0 := by simpa [e0, e1, e2] using congrFun (htw e2 e1) 0
    have h21_2 : ω e2 e1 2 = 0 := by simpa [e0, e1, e2, h20_2] using congrFun (htw e2 e1) 2
    have hm00 : (threeDimA4 F η).totalMagma.mul e0 e0 = (2 : F) • e2 := by
      ext k; fin_cases k <;> first | (simp [e0, e2]; done) | (simp [e0, e2]; norm_num)
    have hm02 : (threeDimA4 F η).totalMagma.mul e0 e2 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm20 : (threeDimA4 F η).totalMagma.mul e2 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm10 : (threeDimA4 F η).totalMagma.mul e1 e0 = e2 := by
      ext k; fin_cases k <;> simp [e0, e1, e2]
    have hm11 : (threeDimA4 F η).totalMagma.mul e1 e1 = e1 + (1 / 4 : F) • e2 := by
      ext k; fin_cases k <;> simp [e1, e2]
    have hm12 : (threeDimA4 F η).totalMagma.mul e1 e2 = 0 := by ext k; fin_cases k <;> simp [e1, e2]
    have hm21 : (threeDimA4 F η).totalMagma.mul e2 e1 = e2 := by
      ext k; fin_cases k <;> simp [e1, e2]
    have hc100 := hcoc e1 e0 e0
    rw [hm10, hm00, htw_e0, htw_e1] at hc100
    simp only [map_zero, map_smul, LinearMap.smul_apply, zero_add] at hc100
    have h20_vec : ω e2 e0 = 0 := vec3_eq_zero_of_mul_vec' (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc100 k
    have hc002 := hcoc e0 e0 e2
    rw [hm00, hm02, hm20, htw_e0, htw_e2] at hc002
    simp only [map_zero, map_smul, LinearMap.smul_apply, add_zero] at hc002
    have h22_vec : ω e2 e2 = 0 := vec3_eq_zero_of_mul_vec' (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc002 k
    have hc111 := hcoc e1 e1 e1
    rw [hm11, htw_e1] at hc111
    have h10_vec : ω e1 e0 = 0 := vec3_eq_zero_of_mul_vec' (n := 3) (by norm_num) fun k ↦ by
      have hk := congrFun hc111 k
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h20_vec,
        smul_zero, add_zero, Pi.add_apply, Pi.zero_apply] at hk
      calc
        ((3 : ℕ) : F) * ω e1 e0 k = ω e1 e0 k + ω e1 e0 k + ω e1 e0 k := by norm_num; ring
        _ = 0 := hk
    have hc112 := hcoc e1 e1 e2
    rw [hm11, hm12, hm21, htw_e1, htw_e2] at hc112
    simp only [map_zero, LinearMap.zero_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, h22_vec, h20_vec, smul_zero, add_zero] at hc112
    have h02_0 : ω e0 e2 0 = 0 := by simp [← h12_1, hc112]
    have h21_1' : ω e2 e1 1 = 0 := by simp [h21_1, h20_vec]
    refine ⟨ω e0 e1 0, ω e1 e1 0, ω e1 e1 1, ω e2 e1 0, ?_⟩
    refine fin3_bilin_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_1, h00_2, h01_1, h01_2, h02_0, h02_1, h02_2,
        h10_vec, h11_1, h11_2, hc112, h20_vec, h21_1', h21_2, h22_vec]
  · rintro ⟨c121, c221, c222, c321, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA5`. -/
theorem isVectorConnesCocycle_threeDimA5_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA5 F).totalMagma ω ↔
      ∃ c133 c233 c333 : F, ω = threeDimA5Cocycle F c133 c233 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA5 F).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA5 F).totalMagma.twist e1 = e0 + e1 := by
      ext k; fin_cases k <;> simp [e0, e1]
    have htw_e2 : (threeDimA5 F).totalMagma.twist e2 = 0 := by
      ext k; fin_cases k <;> simp [e2]
    have hzero_pair : ∀ x y : Fin 3 → F,
        (threeDimA5 F).totalMagma.twist (ω x y) = 0 → ω x y 0 = 0 ∧ ω x y 1 = 0 := by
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
    have h00_vec : ω e0 e0 = 0 := by ext k; fin_cases k <;> simp [h00_0, h00_1, h00_2]
    have hm00 : (threeDimA5 F).totalMagma.mul e0 e0 = e2 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm01 : (threeDimA5 F).totalMagma.mul e0 e1 = (2 : F) • e2 := by
      ext k; fin_cases k <;> first | (simp [e0, e1, e2]; done) | (simp [e0, e1, e2]; norm_num)
    have hm10 : (threeDimA5 F).totalMagma.mul e1 e0 = e2 := by
      ext k; fin_cases k <;> simp [e0, e1, e2]
    have hm11 : (threeDimA5 F).totalMagma.mul e1 e1 = e1 + e2 := by
      ext k; fin_cases k <;> simp [e1, e2]
    have hc000 := hcoc e0 e0 e0
    rw [hm00, htw_e0] at hc000
    have h20_vec : ω e2 e0 = 0 := vec3_eq_zero_of_mul_vec' (n := 3) (by norm_num) fun k ↦ by
      have hk := congrFun hc000 k
      simp only [Pi.add_apply, Pi.zero_apply] at hk
      calc
        ((3 : ℕ) : F) * ω e2 e0 k = ω e2 e0 k + ω e2 e0 k + ω e2 e0 k := by norm_num; ring
        _ = 0 := hk
    have hc001 := hcoc e0 e0 e1
    rw [hm00, hm01, hm10, htw_e0, htw_e1] at hc001
    simp only [map_add, map_smul, LinearMap.smul_apply, h20_vec, zero_add, add_zero] at hc001
    have h21_vec : ω e2 e1 = 0 := by simpa using hc001
    have hc110 := hcoc e1 e1 e0
    rw [hm11, hm10, hm01, htw_e0, htw_e1] at hc110
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      h20_vec, h21_vec, add_zero] at hc110
    have h10_vec : ω e1 e0 = 0 := by simpa using hc110
    have hc111 := hcoc e1 e1 e1
    rw [hm11, htw_e1] at hc111
    have h11_vec : ω e1 e1 = 0 := vec3_eq_zero_of_mul_vec' (n := 3) (by norm_num) fun k ↦ by
      have hk := congrFun hc111 k
      simp only [map_add, LinearMap.add_apply, h20_vec, h10_vec, h21_vec, add_zero, zero_add,
        Pi.add_apply, Pi.zero_apply] at hk
      calc
        ((3 : ℕ) : F) * ω e1 e1 k = ω e1 e1 k + ω e1 e1 k + ω e1 e1 k := by norm_num; ring
        _ = 0 := hk
    have h01_vec : ω e0 e1 = 0 := by
      have h := htw e1 e1
      simp only [htw_e1, map_add, LinearMap.add_apply, h00_vec, h10_vec, h11_vec,
        map_zero, zero_add, add_zero] at h
      exact h.symm
    refine ⟨ω e0 e2 2, ω e1 e2 2, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_vec, h01_vec, h02, h10_vec, h11_vec, h12, h20_vec, h21_vec, h22]
  · rintro ⟨c133, c233, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA10`. -/
theorem isVectorConnesCocycle_threeDimA10_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA10 F).totalMagma ω ↔
      ∃ c111 c112 c121 c122 c133 c233 c333 : F,
        ω = threeDimA10Cocycle F c111 c112 c121 c122 c133 c233 c333 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA10 F).totalMagma.twist e0 = e0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA10 F).totalMagma.twist e1 = e1 := by
      ext k; fin_cases k <;> simp [e1]
    have htw_e2 : (threeDimA10 F).totalMagma.twist e2 = 0 := by
      ext k; fin_cases k <;> simp [e2]
    have h00_2 : ω e0 e0 2 = 0 := by simpa [htw_e0] using (congrFun (htw e0 e0) 2).symm
    have h01_2 : ω e0 e1 2 = 0 := by simpa [htw_e0, htw_e1] using (congrFun (htw e0 e1) 2).symm
    have h02_0 : ω e0 e2 0 = 0 := by simpa [htw_e0, htw_e2] using congrFun (htw e0 e2) 0
    have h02_1 : ω e0 e2 1 = 0 := by simpa [htw_e0, htw_e2] using congrFun (htw e0 e2) 1
    have h12_0 : ω e1 e2 0 = 0 := by simpa [htw_e1, htw_e2] using congrFun (htw e1 e2) 0
    have h12_1 : ω e1 e2 1 = 0 := by simpa [htw_e1, htw_e2] using congrFun (htw e1 e2) 1
    have h20_0 : ω e2 e0 0 = 0 := by simpa [htw_e0, htw_e2] using congrFun (htw e2 e0) 0
    have h20_1 : ω e2 e0 1 = 0 := by simpa [htw_e0, htw_e2] using congrFun (htw e2 e0) 1
    have h21_0 : ω e2 e1 0 = 0 := by simpa [htw_e1, htw_e2] using congrFun (htw e2 e1) 0
    have h21_1 : ω e2 e1 1 = 0 := by simpa [htw_e1, htw_e2] using congrFun (htw e2 e1) 1
    have h22_0 : ω e2 e2 0 = 0 := by simpa [htw_e2] using congrFun (htw e2 e2) 0
    have h22_1 : ω e2 e2 1 = 0 := by simpa [htw_e2] using congrFun (htw e2 e2) 1
    have hm00 : (threeDimA10 F).totalMagma.mul e0 e0 = 0 := by ext k; fin_cases k <;> simp [e0]
    have hm01 : (threeDimA10 F).totalMagma.mul e0 e1 = e1 + e2 := by
      ext k; fin_cases k <;> simp [e0, e1, e2]
    have hm10 : (threeDimA10 F).totalMagma.mul e1 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hm11 : (threeDimA10 F).totalMagma.mul e1 e1 = (-1 : F) • e2 := by
      ext k; fin_cases k <;> first | (simp [e1, e2]; done) | (simp [e1, e2]; ring)
    have hm20 : (threeDimA10 F).totalMagma.mul e2 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm02 : (threeDimA10 F).totalMagma.mul e0 e2 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm22 : (threeDimA10 F).totalMagma.mul e2 e2 = (2 : F) • e2 := by
      ext k; fin_cases k <;> first | (simp [e2]; done) | (simp [e2]; norm_num)
    have hc220 := hcoc e2 e2 e0
    rw [hm22, hm20, hm02, htw_e0, htw_e2] at hc220
    simp only [map_zero, map_smul, LinearMap.smul_apply, add_zero] at hc220
    have h20_vec : ω e2 e0 = 0 := vec3_eq_zero_of_mul_vec' (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc220 k
    have hc010 := hcoc e0 e1 e0
    rw [hm01, hm10, hm00, htw_e0] at hc010
    simp only [map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply, h20_vec,
      add_zero] at hc010
    have hc111 := hcoc e1 e1 e1
    rw [hm11, htw_e1] at hc111
    have h21_vec : ω e2 e1 = 0 := vec3_eq_zero_of_mul_vec' (n := 3) (by norm_num) fun k ↦ by
      have hk := congrFun hc111 k
      simp only [neg_smul, one_smul, map_neg, LinearMap.neg_apply, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply] at hk
      calc
        ((3 : ℕ) : F) * ω e2 e1 k = -(-ω e2 e1 k + -ω e2 e1 k + -ω e2 e1 k) := by norm_num; ring
        _ = 0 := by rw [hk, neg_zero]
    have hc110 := hcoc e1 e1 e0
    rw [hm11, hm10, hm01, htw_e0, htw_e1] at hc110
    simp only [map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply,
      h20_vec, h21_vec, neg_smul, one_smul, map_neg, LinearMap.neg_apply, neg_zero, zero_add,
      add_zero] at hc110
    refine ⟨ω e0 e0 0, ω e0 e0 1, ω e0 e1 0, ω e0 e1 1,
      ω e0 e2 2, ω e1 e2 2, ω e2 e2 2, ?_⟩
    refine fin3_bilin_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_2, h01_2, h02_0, h02_1, hc010, hc110, h12_0, h12_1,
        h20_vec, h21_vec, h22_0, h22_1]
  · rintro ⟨c111, c112, c121, c122, c133, c233, c333, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Exact characterization of vector-valued Connes cocycles on `threeDimA14`. -/
theorem isVectorConnesCocycle_threeDimA14_iff
    (ω : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 3 → F)) :
    IsVectorConnesCocycle (threeDimA14 F).totalMagma ω ↔
      ∃ c111 c211 c311 : F, ω = threeDimA14Cocycle F c111 c211 c311 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    let e0 : Fin 3 → F := ![1, 0, 0]
    let e1 : Fin 3 → F := ![0, 1, 0]
    let e2 : Fin 3 → F := ![0, 0, 1]
    have htw_e0 : (threeDimA14 F).totalMagma.twist e0 = 0 := by
      ext k; fin_cases k <;> simp [e0]
    have htw_e1 : (threeDimA14 F).totalMagma.twist e1 = e1 := by
      ext k; fin_cases k <;> simp [e1]
    have htw_e2 : (threeDimA14 F).totalMagma.twist e2 = e2 := by
      ext k; fin_cases k <;> simp [e2]
    have h00_1 : ω e0 e0 1 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 1
    have h00_2 : ω e0 e0 2 = 0 := by simpa [e0, vec3_zero'] using congrFun (htw e0 e0) 2
    have h01_1 : ω e0 e1 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 1
    have h01_2 : ω e0 e1 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e0 e1) 2
    have h02_1 : ω e0 e2 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 1
    have h02_2 : ω e0 e2 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e0 e2) 2
    have h10_1 : ω e1 e0 1 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 1
    have h10_2 : ω e1 e0 2 = 0 := by simpa [e0, e1, vec3_zero'] using congrFun (htw e1 e0) 2
    have h20_1 : ω e2 e0 1 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 1
    have h20_2 : ω e2 e0 2 = 0 := by simpa [e0, e2, vec3_zero'] using congrFun (htw e2 e0) 2
    have h21_0 : ω e2 e1 0 = 0 := by simpa [e1, e2] using (congrFun (htw e2 e1) 0).symm
    have h22_0 : ω e2 e2 0 = 0 := by simpa [e2] using (congrFun (htw e2 e2) 0).symm
    have hm00 : (threeDimA14 F).totalMagma.mul e0 e0 = (2 : F) • (e0 + e2) := by
      ext k; fin_cases k <;> first | (simp [e0, e2]; done) | (simp [e0, e2]; norm_num)
    have hm11 : (threeDimA14 F).totalMagma.mul e1 e1 = (2 : F) • e1 := by
      ext k; fin_cases k <;> first | (simp [e1]; done) | (simp [e1]; norm_num)
    have hm01 : (threeDimA14 F).totalMagma.mul e0 e1 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hm10 : (threeDimA14 F).totalMagma.mul e1 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e1]
    have hm02 : (threeDimA14 F).totalMagma.mul e0 e2 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm20 : (threeDimA14 F).totalMagma.mul e2 e0 = 0 := by ext k; fin_cases k <;> simp [e0, e2]
    have hm12 : (threeDimA14 F).totalMagma.mul e1 e2 = 0 := by ext k; fin_cases k <;> simp [e1, e2]
    have hm21 : (threeDimA14 F).totalMagma.mul e2 e1 = 0 := by ext k; fin_cases k <;> simp [e1, e2]
    have hc111 := hcoc e1 e1 e1
    rw [hm11, htw_e1] at hc111
    have h11_vec : ω e1 e1 = 0 := vec3_eq_zero_of_mul_vec' (n := 6) (by norm_num) fun k ↦ by
      have hk := congrFun hc111 k
      simp only [map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hk
      calc
        ((6 : ℕ) : F) * ω e1 e1 k = 2 * ω e1 e1 k + 2 * ω e1 e1 k + 2 * ω e1 e1 k := by
          norm_num; ring
        _ = 0 := hk
    have hc112 := hcoc e1 e1 e2
    rw [hm11, hm12, hm21, htw_e1, htw_e2] at hc112
    simp only [map_zero, map_smul, LinearMap.smul_apply] at hc112
    have h12_vec : ω e1 e2 = 0 := vec3_eq_zero_of_mul_vec' (n := 2) (by norm_num) fun k ↦ by
      simpa using congrFun hc112 k
    have hc001 := hcoc e0 e0 e1
    rw [hm00, hm01, hm10, htw_e0, htw_e1] at hc001
    simp only [map_zero, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, add_zero] at hc001
    have h02_21 : ω e0 e1 + ω e2 e1 = 0 :=
      vec3_eq_zero_of_mul_vec' (n := 2) (by norm_num) fun k ↦ by simpa using congrFun hc001 k
    have h01_vec : ω e0 e1 = 0 := by
      ext k; fin_cases k
      · simpa [h21_0] using congrFun h02_21 0
      · exact h01_1
      · exact h01_2
    have h21_vec : ω e2 e1 = 0 := by simpa [h01_vec] using h02_21
    have hc002 := hcoc e0 e0 e2
    rw [hm00, hm02, hm20, htw_e0, htw_e2] at hc002
    simp only [map_zero, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, add_zero] at hc002
    have h02_22 : ω e0 e2 + ω e2 e2 = 0 :=
      vec3_eq_zero_of_mul_vec' (n := 2) (by norm_num) fun k ↦ by simpa using congrFun hc002 k
    have h02_vec : ω e0 e2 = 0 := by
      ext k; fin_cases k
      · simpa [h22_0] using congrFun h02_22 0
      · exact h02_1
      · exact h02_2
    have h22_vec : ω e2 e2 = 0 := by simpa [h02_vec] using h02_22
    refine ⟨ω e0 e0 0, ω e1 e0 0, ω e2 e0 0, ?_⟩
    refine fin3_bilin_ext' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [e0, e1, e2, h00_1, h00_2, h01_vec, h02_vec, h10_1, h10_2,
        h11_vec, h12_vec, h20_1, h20_2, h21_vec, h22_vec]
  · rintro ⟨c111, c211, c311, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

end Characterizations

/-! ### 3. Discrepancy Witnesses for `A₁, A₃, A₄, A₁₀` -/

section DiscrepancyWitnesses

variable {F : Type u} [Field F]

/-- On `threeDimA1`, `c332 • (e₁⊗e₁ ↦ e₀, e₂⊗e₂ ↦ e₁)` defines a valid vector-valued Connes cocycle
escaping the printed 3-parameter table `(c₁₃¹, c₂₃¹, c₃₃¹)`. -/
theorem threeDimA1_missing_cocycle_witness :
    (∀ c332 : F,
      IsVectorConnesCocycle (threeDimA1 F).totalMagma (threeDimA1Cocycle F 0 0 0 c332)) ∧
      ∀ c131 c231 c331 : F,
        threeDimA1Cocycle F 0 0 0 1 ≠ threeDimA1Cocycle F c131 c231 c331 0 := by
  refine ⟨fun c332 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩, fun c131 c231 c331 h ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![0, 0, 1] ![0, 0, 1] 1) h
    simp at hv

/-- On `threeDimA3`, `(c₂₂², c₃₂²)` define valid vector-valued Connes cocycles omitted from the
printed formula, whereas the printed term `ω(e₂, e₁) = c₃₂¹ e₀ + c₃₁¹ e₁` with `ω(e₂, e₀) = 0`
fails twist equivariance whenever `c₃₁¹ ≠ 0`. -/
theorem threeDimA3_cocycle_errata_witness :
    (∀ c222 c322 : F,
      IsVectorConnesCocycle (threeDimA3 F).totalMagma
        (threeDimA3Cocycle F 0 0 c222 0 c322 0)) ∧
      (∀ c121 c221 c321 c333 : F,
        threeDimA3Cocycle F 0 0 1 0 0 0 ≠ threeDimA3Cocycle F c121 c221 0 c321 0 c333 ∧
        threeDimA3Cocycle F 0 0 0 0 1 0 ≠ threeDimA3Cocycle F c121 c221 0 c321 0 c333) ∧
      ∀ c311 : F, c311 ≠ 0 →
        ¬ IsVectorConnesCocycle (threeDimA3 F).totalMagma
          (threeDimVecBilin F 0 (threeDimCoordForm F 0 0 0 0 0 0 0 c311 0) 0) := by
  refine ⟨fun c222 c322 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun c121 c221 c321 c333 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun c311 hc hcoc ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![1, 0, 0] 0) h
    simp at hv
  · have hv := congrArg (fun f ↦ f ![0, 0, 1] ![1, 0, 0] 0) h
    simp at hv
  · have h := congrFun (hcoc.1 ![0, 0, 1] ![0, 1, 0]) 0
    exact hc (by simpa using h)

/-- On `threeDimA4 F η`, `c222` defines a valid vector-valued Connes cocycle for every `η : F`,
escaping the printed 3-parameter table `(c₁₂¹, c₂₂¹, c₃₂¹)`. -/
theorem threeDimA4_missing_cocycle_witness (η : F) :
    (∀ c222 : F,
      IsVectorConnesCocycle (threeDimA4 F η).totalMagma (threeDimA4Cocycle F 0 0 c222 0)) ∧
      ∀ c121 c221 c321 : F,
        threeDimA4Cocycle F 0 0 1 0 ≠ threeDimA4Cocycle F c121 c221 0 c321 := by
  refine ⟨fun c222 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩, fun c121 c221 c321 h ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · have hv := congrArg (fun f ↦ f ![1, 0, 0] ![1, 0, 0] 0) h
    simp at hv

/-- On `threeDimA10`, `(c₁₁¹, c₁₁², c₁₂¹, c₁₂²)` define a 4-parameter space of valid vector-valued
Connes cocycles omitted from the printed 3-parameter table `(c₁₃³, c₂₃³, c₃₃³)`. -/
theorem threeDimA10_missing_cocycle_witness :
    (∀ c111 c112 c121 c122 : F,
      IsVectorConnesCocycle (threeDimA10 F).totalMagma
        (threeDimA10Cocycle F c111 c112 c121 c122 0 0 0)) ∧
      ∀ c133 c233 c333 : F,
        threeDimA10Cocycle F 1 0 0 0 0 0 0 ≠ threeDimA10Cocycle F 0 0 0 0 c133 c233 c333 ∧
        threeDimA10Cocycle F 0 1 0 0 0 0 0 ≠ threeDimA10Cocycle F 0 0 0 0 c133 c233 c333 ∧
        threeDimA10Cocycle F 0 0 1 0 0 0 0 ≠ threeDimA10Cocycle F 0 0 0 0 c133 c233 c333 ∧
        threeDimA10Cocycle F 0 0 0 1 0 0 0 ≠ threeDimA10Cocycle F 0 0 0 0 c133 c233 c333 := by
  refine ⟨fun c111 c112 c121 c122 ↦ ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩,
    fun c133 c233 c333 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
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

end DiscrepancyWitnesses

end Papers.arxiv_2512_06798
