module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Azizul Hoque, "Fields
   with small class group in the family $\mathbb{Q}(\sqrt{9m^2+2m})$", arXiv:2504.02319 (v1),
   https://arxiv.org/abs/2504.02319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PartialDedekindZeta.Defs
public import PaperLib.NumberTheory.PartialDedekindZeta.RealQuadraticZeta

import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Units.GeneratorCriterion
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Partial Dedekind Zeta Values in the Family $\mathbb{Q}(\sqrt{9m^2 + 2m})$

This module formalizes the quadratic number field model $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$, its
maximal order $\mathcal{O}_{k_m} \simeq \mathbb{Z}[\sqrt{9m^2 + 2m}]$ and discriminant
$4(9m^2 + 2m)$, its fundamental unit $\varepsilon_m = (9m + 1) + 3\sqrt{9m^2 + 2m}$ under standard
Lean axioms, and the Section 2 evaluations of partial Dedekind zeta values at $s = -1$ for the
ideal classes $\mathcal{P}, \mathcal{A}, \mathcal{B}, \mathcal{B}^{-1}, \mathcal{C}$ of
Kalyan Chakraborty and Azizul Hoque, *"Fields with small class group in the family
$\mathbb{Q}(\sqrt{9m^2+2m})$"* (`arXiv:2504.02319v1`).

## Main declarations

- **Radicand arithmetic and quadratic field model**: `radicand`, `radicand_def`,
  `five_le_of_admissible`, `three_lt_prime_of_dvd_admissible`, `radicand_pos`,
  `sq_three_mul_lt_radicand`, `radicand_lt_sq_three_mul_add_one`, `not_isSquare_radicand`,
  `radicand_mod_four`, `squarefree_radicand`, `km`, `kmEquiv`, `kmEquiv_apply`,
  `kmEquiv_symm_apply`, `finrank_km`, `realEmbedding`, `realEmbedding_def`, `realEmbedding_apply`,
  `instIsTotallyRealKm`, `ringOfIntegersKmEquiv`, `sqrtRadicand`, `sqrtRadicand_def`,
  `sqrtRadicand_sq`, `realEmbedding_sqrtRadicand`, `discr_km`.
- **Fundamental unit $\varepsilon_m = (9m + 1) + 3\sqrt{9m^2 + 2m}$**: `fundUnit`, `coe_fundUnit`,
  `coe_fundUnit_inv`, `norm_fundUnit`, `one_lt_abs_realEmbedding_fundUnit`,
  `closure_fundUnit_sup_torsion_eq_top`.
- **Lang's formula, basis trace formulas, and generalized Dedekind sums**: `thmA_lang`, `lem_2_1`,
  `lem_2_2_s3_pos`, `lem_2_2_s3_neg`, `lem_2_2_s2_pos`, `lem_2_2_s2_neg`.
- **Explicit ideal classes $\mathcal{P}, \mathcal{A}, \mathcal{B}, \mathcal{C}$ and $\zeta_{k_m}$
  evaluations at $s = -1$**: `classP`, `classP_def`, `partialZeta_classP`, `idealA`, `idealA_def`,
  `idealA_ne_bot`, `absNorm_idealA`, `span_two_eq_idealA_sq`, `classA`, `classA_def`,
  `classA_sq_eq_one`, `partialZeta_classA`, `idealB`, `idealB_def`, `idealBConj`, `idealBConj_def`,
  `isMaximal_idealB`, `isMaximal_idealBConj`, `idealB_ne_bot`, `idealBConj_ne_bot`,
  `absNorm_idealB`, `absNorm_idealBConj`, `idealB_ne_idealBConj`, `span_three_eq_idealB_mul_conj`,
  `classB`, `classB_def`, `mk0_idealBConj_eq_classB_inv`, `partialZeta_classB`,
  `partialZeta_classB_inv`, `idealC`, `idealC_def`, `idealC_ne_bot`, `absNorm_idealC`,
  `span_prime_eq_idealC_sq`, `classC`, `classC_def`, `classC_sq_eq_one`, `partialZeta_classC`.

## Source correspondence

- Section 1 & Section 2 setup (`main.tex`, lines 72–95, 156–180): `radicand` through
  `closure_fundUnit_sup_torsion_eq_top`.
- Theorem A (`\label{thmlang}`, `main.tex`, lines 113–126): `thmA_lang` (from
  `NumberField.partialDedekindZetaC_neg_one_eq_lang`).
- Lemma 2.1 (`\label{lem1}`, `main.tex`, lines 131–142): `lem_2_1`.
- Lemma 2.2 (`\label{lem2}`, `main.tex`, lines 144–150): `lem_2_2_s3_pos`, `lem_2_2_s3_neg`,
  `lem_2_2_s2_pos`, `lem_2_2_s2_neg`.
- Equation (2.1) (`\label{eqP}`, `main.tex`, lines 156–160): `classP`, `partialZeta_classP`.
- Equation (2.2) (`\label{eqA}`, `main.tex`, lines 162–168): `idealA`, `span_two_eq_idealA_sq`,
  `classA`, `classA_sq_eq_one`, `partialZeta_classA`.
- Equation (2.3) (`\label{eqB}`, `main.tex`, lines 170–175): `idealB`, `idealBConj`,
  `span_three_eq_idealB_mul_conj`, `classB`, `mk0_idealBConj_eq_classB_inv`, `partialZeta_classB`,
  `partialZeta_classB_inv`.
- Equation (2.4) (`\label{eqC}`, `main.tex`, lines 176–180): `idealC`, `span_prime_eq_idealC_sq`,
  `classC`, `classC_sq_eq_one`, `partialZeta_classC`.

## Formalization notes

None.
-/

public section

open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2504_02319

/-! ### 1. Family Radicand, Quadratic Field Model, Ring of Integers, and Discriminant -/

/-- The integer radicand $d_m = 9m^2 + 2m$ of $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$. -/
@[expose] def radicand (m : ℕ) : ℤ := 9 * (m : ℤ) ^ 2 + 2 * (m : ℤ)

/-- Definitional unfolding of `radicand`. -/
theorem radicand_def (m : ℕ) : radicand m = 9 * (m : ℤ) ^ 2 + 2 * (m : ℤ) := rfl

private lemma natCast_radicand_nat (m : ℕ) : ((9 * m ^ 2 + 2 * m : ℕ) : ℤ) = radicand m := by
  simp [radicand_def]

/-- Every odd natural number $m \equiv 2 \pmod{3}$ satisfies $5 \le m$. -/
theorem five_le_of_admissible {m : ℕ} (hm_odd : Odd m) (hm_mod : m % 3 = 2) : 5 ≤ m := by
  obtain ⟨k, rfl⟩ := hm_odd; omega

/-- Every prime divisor $p$ of an odd integer $m \equiv 2 \pmod{3}$ satisfies $3 < p$. -/
theorem three_lt_prime_of_dvd_admissible {m p : ℕ} (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hp_prime : p.Prime) (hp_dvd : p ∣ m) : 3 < p := by
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_ne2 : p ≠ 2 := by rintro rfl; obtain ⟨k, rfl⟩ := hm_odd; omega
  have hp_ne3 : p ≠ 3 := by rintro rfl; obtain ⟨k, rfl⟩ := hp_dvd; omega
  omega

/-- For $0 < m$, the radicand $9m^2 + 2m$ is strictly positive. -/
theorem radicand_pos {m : ℕ} (hm : 0 < m) : 0 < radicand m := by
  rw [radicand_def]; nlinarith [Int.natCast_pos.mpr hm]

/-- Lower consecutive-square bound $(3m)^2 < 9m^2 + 2m$ for $0 < m$. -/
theorem sq_three_mul_lt_radicand {m : ℕ} (hm : 0 < m) : (3 * (m : ℤ)) ^ 2 < radicand m := by
  rw [radicand_def]; nlinarith [Int.natCast_pos.mpr hm]

/-- Upper consecutive-square bound $9m^2 + 2m < (3m + 1)^2$. -/
theorem radicand_lt_sq_three_mul_add_one (m : ℕ) : radicand m < (3 * (m : ℤ) + 1) ^ 2 := by
  rw [radicand_def]; nlinarith [Int.natCast_nonneg m]

/-- For $0 < m$, the radicand $9m^2 + 2m$ lies strictly between $(3m)^2$ and $(3m + 1)^2$, hence is
not a square in $\mathbb{Z}$. -/
theorem not_isSquare_radicand {m : ℕ} (hm : 0 < m) : ¬ IsSquare (radicand m) := by
  rintro ⟨k, hk⟩
  have hlo := sq_three_mul_lt_radicand hm
  have hhi := radicand_lt_sq_three_mul_add_one m
  have habs_sq : |k| ^ 2 = radicand m := by rw [sq_abs, sq, ← hk]
  have habs_nn : 0 ≤ |k| := abs_nonneg k
  by_cases hle : |k| ≤ 3 * (m : ℤ)
  · nlinarith
  · have hge : 3 * (m : ℤ) + 1 ≤ |k| := by omega
    nlinarith [Int.natCast_pos.mpr hm]

/-- For odd $m$, the radicand satisfies $9m^2 + 2m \equiv 3 \pmod{4}$. -/
theorem radicand_mod_four {m : ℕ} (hm_odd : Odd m) : radicand m % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hm_odd
  have h : radicand (2 * k + 1) = 4 * (9 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 2) + 3 := by
    rw [radicand_def]; push_cast; ring
  omega

/-- Squarefreeness of $9m^2 + 2m$ in $\mathbb{N}$ transfers to `radicand m` in $\mathbb{Z}$. -/
theorem squarefree_radicand {m : ℕ} (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    Squarefree (radicand m) := by
  rw [← natCast_radicand_nat]; exact Int.squarefree_natCast.mpr hsf

private theorem fact_not_isSquare_radicand {m : ℕ} (hm : 0 < m) :
    Fact (¬ IsSquare (radicand m)) := ⟨not_isSquare_radicand hm⟩

/-- Canonical quadratic field model $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$, realized as
`QuadraticAlgebra ℚ (radicand m) 0` for $0 < m$. -/
@[expose] def km (m : ℕ) (_hm : 0 < m) : Type :=
  QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0

/-- Field structure on $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$. -/
noncomputable scoped instance instFieldKm (m : ℕ) (hm : 0 < m) : Field (km m hm) :=
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨by exact Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm)⟩
  (inferInstance : Field (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0))

/-- Commutative ring structure on $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$. -/
noncomputable scoped instance instCommRingKm (m : ℕ) (hm : 0 < m) : CommRing (km m hm) :=
  (instFieldKm m hm).toCommRing

/-- Number field structure on $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$. -/
scoped instance instNumberFieldKm (m : ℕ) (hm : 0 < m) : NumberField (km m hm) := by
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm)⟩
  change NumberField (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0)
  infer_instance

/-- $\mathbb{Q}$-algebra structure on $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$. -/
noncomputable scoped instance instAlgebraKm (m : ℕ) (hm : 0 < m) : Algebra ℚ (km m hm) :=
  DivisionRing.toRatAlgebra

/-- Canonical $\mathbb{Q}$-algebra equivalence identifying `km m hm` with
`QuadraticAlgebra ℚ (radicand m) 0`. -/
@[expose] def kmEquiv (m : ℕ) (hm : 0 < m) :
    km m hm ≃ₐ[ℚ] QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0 :=
  (AlgEquiv.refl :
    QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0)

@[simp, grind =]
theorem kmEquiv_apply (m : ℕ) (hm : 0 < m) (z : km m hm) : kmEquiv m hm z = z := rfl

@[simp, grind =]
theorem kmEquiv_symm_apply (m : ℕ) (hm : 0 < m)
    (z : QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0) : (kmEquiv m hm).symm z = z := rfl

/-- The quadratic field $k_m$ has degree $2$ over $\mathbb{Q}$. -/
theorem finrank_km (m : ℕ) (hm : 0 < m) : Module.finrank ℚ (km m hm) = 2 :=
  QuadraticAlgebra.finrank_eq_two ((radicand m : ℤ) : ℚ) 0

/-- The real embedding $\iota_m : k_m \hookrightarrow \mathbb{R}$ sending the generator $\omega$ to
$\sqrt{9m^2 + 2m} > 0$. -/
@[expose] noncomputable def realEmbedding (m : ℕ) (hm : 0 < m) : km m hm →+* ℝ :=
  (QuadraticAlgebra.lift
    ⟨Real.sqrt (radicand m : ℝ), by
      rw [Algebra.smul_def, mul_one, ← sq, Real.sq_sqrt (by exact_mod_cast (radicand_pos hm).le)]
      simp⟩ :
    QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0 →ₐ[ℚ] ℝ).toRingHom

/-- Definitional unfolding of `realEmbedding`. -/
theorem realEmbedding_def (m : ℕ) (hm : 0 < m) :
    realEmbedding m hm =
      (QuadraticAlgebra.lift
        ⟨Real.sqrt (radicand m : ℝ), by
          rw [Algebra.smul_def, mul_one, ← sq,
            Real.sq_sqrt (by exact_mod_cast (radicand_pos hm).le)]
          simp⟩ :
        QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0 →ₐ[ℚ] ℝ).toRingHom := rfl

/-- Coordinate evaluation of `realEmbedding` on $k_m$. -/
@[simp, grind =]
theorem realEmbedding_apply (m : ℕ) (hm : 0 < m) (z : km m hm) :
    realEmbedding m hm z =
      ((kmEquiv m hm z).re : ℝ) + ((kmEquiv m hm z).im : ℝ) * Real.sqrt (radicand m : ℝ) := by
  change (kmEquiv m hm z).re • (1 : ℝ) +
    (kmEquiv m hm z).im • Real.sqrt (radicand m : ℝ) = _
  simp [Rat.smul_def]

/-- For $0 < m$, $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$ is totally real. -/
scoped instance instIsTotallyRealKm (m : ℕ) (hm : 0 < m) : NumberField.IsTotallyReal (km m hm) := by
  let _ := fact_not_isSquare_radicand hm
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm)⟩
  change NumberField.IsTotallyReal (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0)
  exact NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := radicand m))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := radicand m))
    (radicand_pos hm).le

private lemma radicand_mod_four_ne_one {m : ℕ} (hm_odd : Odd m) : radicand m % 4 ≠ 1 := by
  rw [radicand_mod_four hm_odd]; decide

/-- Canonical $\mathbb{Z}$-algebra isomorphism $\mathcal{O}_{k_m} \simeq \mathbb{Z}[\sqrt{d_m}]$
for odd $m > 0$ with $9m^2 + 2m$ squarefree (since $d_m \equiv 3 \pmod{4}$). -/
@[expose] noncomputable def ringOfIntegersKmEquiv {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    𝓞 (km m hm_pos) ≃ₐ[ℤ] QuadraticAlgebra ℤ (radicand m) 0 :=
  let _ : Fact (¬ IsSquare (radicand m)) := ⟨by exact not_isSquare_radicand hm_pos⟩
  QuadraticAlgebra.ringOfIntegersEquiv
    (by exact squarefree_radicand hsf) (by exact radicand_mod_four_ne_one hm_odd)

/-- The integral square root $\sqrt{9m^2 + 2m} \in \mathcal{O}_{k_m}$. -/
@[expose] noncomputable def sqrtRadicand {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : 𝓞 (km m hm_pos) :=
  (ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm QuadraticAlgebra.omega

/-- Definitional unfolding of `sqrtRadicand`. -/
theorem sqrtRadicand_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    sqrtRadicand hm_pos hm_odd hsf =
      (ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm QuadraticAlgebra.omega := rfl

private lemma sqrtRadicand_eq_integralSqrt {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    sqrtRadicand hm_pos hm_odd hsf =
      NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := radicand m)) := by
  let _ := fact_not_isSquare_radicand hm_pos
  exact QuadraticAlgebra.ringOfIntegersEquiv_symm_omega
    (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd)

/-- In $\mathcal{O}_{k_m}$, `sqrtRadicand` squares to `radicand m`. -/
@[simp, grind =]
theorem sqrtRadicand_sq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    sqrtRadicand hm_pos hm_odd hsf ^ 2 = (radicand m : 𝓞 (km m hm_pos)) := by
  apply (ringOfIntegersKmEquiv hm_pos hm_odd hsf).injective
  rw [map_pow, sqrtRadicand_def, AlgEquiv.apply_symm_apply, map_intCast, sq,
    QuadraticAlgebra.omega_mul_omega_eq_mk]
  ext <;> simp

private lemma realEmbedding_coe_ringOfIntegersKmEquiv_symm {m : ℕ} (hm_pos : 0 < m)
    (hm_odd : Odd m) (hsf : Squarefree (9 * m ^ 2 + 2 * m))
    (z : QuadraticAlgebra ℤ (radicand m) 0) :
    realEmbedding m hm_pos (((ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm z :
        𝓞 (km m hm_pos)) : km m hm_pos) =
      (z.re : ℝ) + (z.im : ℝ) * Real.sqrt (radicand m : ℝ) := by
  let _ := fact_not_isSquare_radicand hm_pos
  have hcoe : kmEquiv m hm_pos (((ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm z :
      𝓞 (km m hm_pos)) : km m hm_pos) = ⟨z.re, z.im⟩ :=
    QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe
      (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd) z
  rw [realEmbedding_apply, hcoe]
  simp

/-- Under `realEmbedding`, `sqrtRadicand` maps to $\sqrt{9m^2 + 2m} \in \mathbb{R}$. -/
@[grind =]
theorem realEmbedding_sqrtRadicand {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    realEmbedding m hm_pos (sqrtRadicand hm_pos hm_odd hsf : km m hm_pos) =
      Real.sqrt (radicand m : ℝ) := by
  rw [sqrtRadicand_def, realEmbedding_coe_ringOfIntegersKmEquiv_symm]
  simp

/-- The field discriminant of $k_m$ equals $4(9m^2 + 2m)$. -/
theorem discr_km {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    NumberField.discr (km m hm_pos) = 4 * radicand m := by
  let _ := fact_not_isSquare_radicand hm_pos
  exact QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one
    (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd)

/-! ### 2. Fundamental Unit $\varepsilon_m = (9m + 1) + 3\sqrt{9m^2 + 2m}$ -/

/-- The fundamental unit $\varepsilon_m = (9m + 1) + 3\sqrt{9m^2 + 2m} \in \mathcal{O}_{k_m}^\times$
with inverse $(9m + 1) - 3\sqrt{9m^2 + 2m}$. -/
@[expose] noncomputable def fundUnit {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : (𝓞 (km m hm_pos))ˣ :=
  let ω := sqrtRadicand hm_pos hm_odd hsf
  have hmul₁ : ((9 * (m : 𝓞 (km m hm_pos)) + 1) + 3 * ω) *
      ((9 * (m : 𝓞 (km m hm_pos)) + 1) - 3 * ω) = 1 := by
    have hrad : (radicand m : 𝓞 (km m hm_pos)) =
        9 * (m : 𝓞 (km m hm_pos)) ^ 2 + 2 * (m : 𝓞 (km m hm_pos)) := by
      rw [radicand_def]; push_cast; rfl
    calc ((9 * (m : 𝓞 (km m hm_pos)) + 1) + 3 * ω) *
          ((9 * (m : 𝓞 (km m hm_pos)) + 1) - 3 * ω)
      _ = (9 * (m : 𝓞 (km m hm_pos)) + 1) ^ 2 - 9 * ω ^ 2 := by ring
      _ = (9 * (m : 𝓞 (km m hm_pos)) + 1) ^ 2 - 9 * (radicand m : 𝓞 (km m hm_pos)) := by
          rw [sqrtRadicand_sq]
      _ = 1 := by rw [hrad]; ring
  ⟨(9 * (m : 𝓞 (km m hm_pos)) + 1) + 3 * ω, (9 * (m : 𝓞 (km m hm_pos)) + 1) - 3 * ω,
   hmul₁, by rw [mul_comm]; exact hmul₁⟩

/-- Coercion of `fundUnit` to $\mathcal{O}_{k_m}$. -/
@[simp, grind =]
theorem coe_fundUnit {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) =
      (9 * (m : 𝓞 (km m hm_pos)) + 1) + 3 * sqrtRadicand hm_pos hm_odd hsf := rfl

/-- Coercion of `fundUnit⁻¹` to $\mathcal{O}_{k_m}$. -/
@[simp, grind =]
theorem coe_fundUnit_inv {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    (((fundUnit hm_pos hm_odd hsf)⁻¹ : (𝓞 (km m hm_pos))ˣ) : 𝓞 (km m hm_pos)) =
      (9 * (m : 𝓞 (km m hm_pos)) + 1) - 3 * sqrtRadicand hm_pos hm_odd hsf := rfl

private lemma ringOfIntegersKmEquiv_fundUnit {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    ringOfIntegersKmEquiv hm_pos hm_odd hsf (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) =
      ⟨9 * (m : ℤ) + 1, 3⟩ := by
  have hval : (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) =
      algebraMap ℤ (𝓞 (km m hm_pos)) (9 * (m : ℤ) + 1) +
        algebraMap ℤ (𝓞 (km m hm_pos)) 3 * sqrtRadicand hm_pos hm_odd hsf := by
    rw [coe_fundUnit, eq_intCast, eq_intCast]; push_cast; rfl
  rw [hval, map_add, AlgEquiv.commutes, map_mul, AlgEquiv.commutes, sqrtRadicand_def,
    AlgEquiv.apply_symm_apply]
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    ring
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    ring

private lemma fundUnit_eq_symm_mk {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) =
      (ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm ⟨9 * (m : ℤ) + 1, 3⟩ :=
  (ringOfIntegersKmEquiv hm_pos hm_odd hsf).injective
    (by rw [AlgEquiv.apply_symm_apply, ringOfIntegersKmEquiv_fundUnit])

/-- The unit $\varepsilon_m$ has norm $+1$ over $\mathbb{Z}$. -/
@[grind =]
theorem norm_fundUnit {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    Algebra.norm ℤ (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) = 1 := by
  let _ := fact_not_isSquare_radicand hm_pos
  have hnorm : Algebra.norm ℤ (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) =
      (9 * (m : ℤ) + 1) ^ 2 - radicand m * 3 ^ 2 := by
    rw [fundUnit_eq_symm_mk]
    exact QuadraticAlgebra.norm_ringOfIntegersEquiv_symm
      (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd) ⟨9 * (m : ℤ) + 1, 3⟩
  rw [hnorm, radicand_def]; ring

private lemma realEmbedding_fundUnit_eq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    realEmbedding m hm_pos ((fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) : km m hm_pos) =
      (9 * (m : ℝ) + 1) + 3 * Real.sqrt (radicand m : ℝ) := by
  rw [fundUnit_eq_symm_mk, realEmbedding_coe_ringOfIntegersKmEquiv_symm]
  push_cast; rfl

/-- Under `realEmbedding`, the unit $\varepsilon_m$ satisfies $|\iota_m(\varepsilon_m)| > 1$. -/
theorem one_lt_abs_realEmbedding_fundUnit {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    1 < |realEmbedding m hm_pos
      ((fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) : km m hm_pos)| := by
  rw [realEmbedding_fundUnit_eq]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hsq : 0 < Real.sqrt (radicand m : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast radicand_pos hm_pos)
  rw [abs_of_pos (by linarith)]; linarith

private lemma sq_emod_four_zero_or_one (a : ℤ) : (a ^ 2) % 4 = 0 ∨ (a ^ 2) % 4 = 1 := by
  have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have heq : a = 4 * (a / 4) + a % 4 := (Int.mul_ediv_add_emod a 4).symm
  rcases hm with h | h | h | h <;> rw [heq, h] <;> ring_nf <;> omega

private lemma pell_norm_ne_neg_one {m : ℕ} (hm_odd : Odd m) (x y : ℤ) :
    x ^ 2 - radicand m * y ^ 2 ≠ -1 := by
  intro h
  have hmod : (x ^ 2 - radicand m * y ^ 2) % 4 = (-1 : ℤ) % 4 := congrArg (· % 4) h
  rw [Int.sub_emod, Int.mul_emod, radicand_mod_four hm_odd] at hmod
  rcases sq_emod_four_zero_or_one x with hx | hx <;>
    rcases sq_emod_four_zero_or_one y with hy | hy <;> rw [hx, hy] at hmod <;> omega

private lemma pell_im_abs_ge_three {m : ℕ} (hm_pos : 0 < m) {x y : ℤ}
    (hpell : x ^ 2 - radicand m * y ^ 2 = 1) (hy0 : y ≠ 0) : 3 ≤ |y| := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
  by_contra hlt
  have hy_cases : |y| = 1 ∨ |y| = 2 := by have := Int.one_le_abs hy0; omega
  rcases hy_cases with hy1 | hy2
  · have hysq : y ^ 2 = 1 := by rw [← sq_abs, hy1]; norm_num
    have hxsq : |x| ^ 2 = 9 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 1 := by
      rw [sq_abs]; rw [hysq, radicand_def] at hpell; linarith
    by_cases hle : |x| ≤ 3 * (m : ℤ)
    · nlinarith [abs_nonneg x]
    · have hge : 3 * (m : ℤ) + 1 ≤ |x| := by omega
      nlinarith [abs_nonneg x]
  · have hysq : y ^ 2 = 4 := by rw [← sq_abs, hy2]; norm_num
    have hxsq : |x| ^ 2 = 36 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 1 := by
      rw [sq_abs]; rw [hysq, radicand_def] at hpell; linarith
    by_cases hle : |x| ≤ 6 * (m : ℤ)
    · nlinarith [abs_nonneg x]
    · have hge : 6 * (m : ℤ) + 1 ≤ |x| := by omega
      nlinarith [abs_nonneg x]

private lemma abs_add_mul_sqrt_eq_of_mul_nonneg {a b s : ℝ} (hs : 0 < s) (hab : 0 ≤ a * b) :
    |a + b * s| = |a| + |b| * s := by
  rcases le_or_gt 0 a with ha | ha
  · rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by positivity)]
    · have ha0 : a = 0 := by nlinarith
      subst ha0; rw [zero_add, abs_zero, zero_add, abs_mul, abs_of_pos hs]
  · have hb : b ≤ 0 := by by_contra hnb; push Not at hnb; nlinarith
    rw [abs_of_neg ha, abs_of_nonpos hb, abs_of_nonpos (by nlinarith)]; ring

/-- **Fundamental unit theorem for $k_m = \mathbb{Q}(\sqrt{9m^2 + 2m})$** (under standard Lean
axioms): $\varepsilon_m = (9m + 1) + 3\sqrt{9m^2 + 2m}$ generates $\mathcal{O}_{k_m}^\times$ modulo
torsion. -/
theorem closure_fundUnit_sup_torsion_eq_top {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    Subgroup.closure {fundUnit hm_pos hm_odd hsf} ⊔
      NumberField.Units.torsion (km m hm_pos) = ⊤ := by
  classical
  let _ := fact_not_isSquare_radicand hm_pos
  set K := km m hm_pos
  set u := fundUnit hm_pos hm_odd hsf
  set e := ringOfIntegersKmEquiv hm_pos hm_odd hsf
  let w : NumberField.InfinitePlace K :=
    NumberField.InfinitePlace.mk (Complex.ofRealHom.comp (realEmbedding m hm_pos))
  have hw_real : w.IsReal := NumberField.IsTotallyReal.isReal w
  have hw_apply : ∀ z : K, w z = |realEmbedding m hm_pos z| := fun z ↦ by
    rw [NumberField.InfinitePlace.apply]
    change ‖((realEmbedding m hm_pos z : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hr : NumberField.Units.rank K = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal (finrank_km m hm_pos) hw_real
  have hwu_gt : 1 < w ((u : 𝓞 K) : K) := by
    rw [hw_apply]; exact one_lt_abs_realEmbedding_fundUnit hm_pos hm_odd hsf
  have hu_nontors : u ∉ NumberField.Units.torsion K := fun hmem ↦ by
    obtain ⟨n, hn_pos, hpow⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp hmem)
    have hwn : w ((u : 𝓞 K) : K) ^ n = 1 := by
      have hpowO : (u : 𝓞 K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
      have hpowK : (((u : 𝓞 K) : K)) ^ n = 1 := by
        simpa using congrArg (algebraMap (𝓞 K) K) hpowO
      rw [← map_pow, hpowK, map_one]
    linarith [one_lt_pow₀ hwu_gt hn_pos.ne']
  rw [TauCeti.NumberField.Units.generates_mod_torsion_iff_no_smaller_logEmbedding hr u hu_nontors]
  rintro ⟨v, hv_pos, hv_lt⟩
  rw [TauCeti.NumberField.Units.logEmbedding_norm_lt_iff_at_place hr u v w hwu_gt] at hv_lt
  rw [TauCeti.NumberField.Units.norm_logEmbedding_eq_mult_abs_log hr v w,
    hw_real.mult_eq_one, Nat.cast_one, one_mul] at hv_pos
  set x := (e (v : 𝓞 K)).re
  set y := (e (v : 𝓞 K)).im
  have hv_symm : (v : 𝓞 K) = e.symm ⟨x, y⟩ := by
    have hz : (⟨x, y⟩ : QuadraticAlgebra ℤ (radicand m) 0) = e (v : 𝓞 K) := by ext <;> rfl
    rw [hz]; exact (e.symm_apply_apply (v : 𝓞 K)).symm
  have hpell : x ^ 2 - radicand m * y ^ 2 = 1 := by
    have hnorm_eq : Algebra.norm ℤ (v : 𝓞 K) = x ^ 2 - radicand m * y ^ 2 := by
      rw [hv_symm]; exact QuadraticAlgebra.norm_ringOfIntegersEquiv_symm
        (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd) ⟨x, y⟩
    exact (hnorm_eq ▸ Int.isUnit_iff.mp (v.isUnit.map (Algebra.norm ℤ))).resolve_right
      (pell_norm_ne_neg_one hm_odd x y)
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hxsq : x ^ 2 = 1 := by rw [hy0] at hpell; linarith
    have hwv1 : w ((v : 𝓞 K) : K) = 1 := by
      rw [hw_apply, hv_symm, realEmbedding_coe_ringOfIntegersKmEquiv_symm]
      dsimp only; rw [hy0, Int.cast_zero, zero_mul, add_zero]
      rcases sq_eq_one_iff.mp hxsq with hx1 | hx1 <;> simp [hx1]
    rw [hwv1, Real.log_one, abs_zero] at hv_pos; exact lt_irrefl 0 hv_pos
  have hy3 : 3 ≤ |y| := pell_im_abs_ge_three hm_pos hpell hy_ne
  have hx9 : 9 * (m : ℤ) + 1 ≤ |x| := by
    have hysq9 : 9 ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    have hxsq_ge : (9 * (m : ℤ) + 1) ^ 2 ≤ |x| ^ 2 := by
      rw [sq_abs]
      have hmul : 9 * radicand m ≤ radicand m * y ^ 2 := by nlinarith [radicand_pos hm_pos]
      have hpell' := hpell
      rw [radicand_def] at hpell' hmul; linarith
    by_contra hlt; have hle : |x| ≤ 9 * (m : ℤ) := by omega
    nlinarith [abs_nonneg x, Int.natCast_pos.mpr hm_pos]
  have hsq_pos : 0 < Real.sqrt (radicand m : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast radicand_pos hm_pos)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hwu_pos : 0 < w ((u : 𝓞 K) : K) := lt_trans zero_lt_one hwu_gt
  have hwu_val : w ((u : 𝓞 K) : K) = (9 * (m : ℝ) + 1) + 3 * Real.sqrt (radicand m : ℝ) := by
    rw [hw_apply, realEmbedding_fundUnit_eq, abs_of_pos (by linarith)]
  have hxR : 9 * (m : ℝ) + 1 ≤ |(x : ℝ)| := by exact_mod_cast hx9
  have hyR : (3 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy3
  by_cases hsame : 0 ≤ (x : ℝ) * (y : ℝ)
  · have hwv_ge : w ((u : 𝓞 K) : K) ≤ w ((v : 𝓞 K) : K) := by
      rw [hwu_val, hw_apply, hv_symm, realEmbedding_coe_ringOfIntegersKmEquiv_symm]
      dsimp only; rw [abs_add_mul_sqrt_eq_of_mul_nonneg hsq_pos hsame]; nlinarith
    linarith [le_trans (Real.log_le_log hwu_pos hwv_ge) (le_abs_self _)]
  · push Not at hsame
    have hv_inv_symm : ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = e.symm ⟨x, -y⟩ := by
      have hprod : ((v : 𝓞 K) * e.symm ⟨x, -y⟩) = 1 := by
        rw [hv_symm, ← map_mul]
        have hmk : (⟨x, y⟩ : QuadraticAlgebra ℤ (radicand m) 0) * ⟨x, -y⟩ = 1 := by
          ext
          · change x * x + radicand m * y * (-y) = 1; linear_combination hpell
          · change x * (-y) + y * x + 0 * y * (-y) = 0; ring
        rw [hmk, map_one]
      have hcancel : (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (v : 𝓞 K)) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((v : 𝓞 K) * e.symm ⟨x, -y⟩) := by
            rw [hprod, mul_one]
        _ = e.symm ⟨x, -y⟩ := by rw [← mul_assoc, hcancel, one_mul]
    have hwvinv_ge : w ((u : 𝓞 K) : K) ≤ w (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [hwu_val, hw_apply, hv_inv_symm, realEmbedding_coe_ringOfIntegersKmEquiv_symm]
      dsimp only
      rw [Int.cast_neg, abs_add_mul_sqrt_eq_of_mul_nonneg hsq_pos (by linarith), abs_neg]
      nlinarith
    have hcoe_inv : ((((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) = (((v : 𝓞 K) : K))⁻¹ :=
      eq_inv_of_mul_eq_one_left <| by
        rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
          NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, map_one]
    have habs_log_eq : |Real.log (w (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K))| =
        |Real.log (w ((v : 𝓞 K) : K))| := by rw [hcoe_inv, map_inv₀, Real.log_inv, abs_neg]
    linarith [habs_log_eq ▸ le_trans (Real.log_le_log hwu_pos hwvinv_ge) (le_abs_self _)]

/-! ### 3. Lang's Partial Zeta Formula, Basis Trace Identities, and Weight-$4$ Dedekind Sums -/

/-- **Lang's partial Dedekind zeta formula at $s = -1$** for real quadratic fields: for a real
quadratic field $K$, real embedding $\iota : K \hookrightarrow \mathbb{R}$, fundamental unit
$\varepsilon$ generating $\mathcal{O}_K^\times$ modulo torsion with $|\iota(\varepsilon)| > 1$,
ideal class $A$, integral ideal $\mathfrak{a} \in A^{-1}$, and ordered $\mathbb{Z}$-basis
$b = (r_1, r_2)$ of $\mathfrak{a}$, $\zeta_K(-1, A)$ equals
`NumberField.langPartialZetaFormula K ι ε 𝔞 b`. -/
theorem thmA_lang
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_gt : 1 < |ι ((ε : 𝓞 K) : K)|)
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    NumberField.partialDedekindZetaC K A (-1) =
      (NumberField.langPartialZetaFormula K ι ε 𝔞 b : ℂ) :=
  NumberField.partialDedekindZetaC_neg_one_eq_lang K hK ι ε hε hε_gt A 𝔞 h𝔞 b

/-- **Trace entries, determinant, and off-diagonal nonvanishing of the unit multiplication matrix**
$M_\varepsilon(b)$ on an ordered $\mathbb{Z}$-basis $b = (r_1, r_2)$ of an ideal $\mathfrak{a}$ in a
quadratic number field for a non-torsion unit $\varepsilon \in \mathcal{O}_K^\times$. -/
theorem lem_2_1 {K : Type*} [Field K] [NumberField K] {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) {ε : (𝓞 K)ˣ} (hε : ε ∉ NumberField.Units.torsion K) :
    (NumberField.unitBasisMatrix b (ε : 𝓞 K) 0 0 : ℚ) = Algebra.trace ℚ K
        (((((b 0 : 𝔞) : 𝓞 K) : K) * NumberField.quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) *
          ((ε : 𝓞 K) : K)) / NumberField.quadraticBasisDelta K b) ∧
      (NumberField.unitBasisMatrix b (ε : 𝓞 K) 0 1 : ℚ) = Algebra.trace ℚ K
        (((((b 0 : 𝔞) : 𝓞 K) : K) * NumberField.quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) *
          NumberField.quadraticTraceConj K ((ε : 𝓞 K) : K)) /
            NumberField.quadraticBasisDelta K b) ∧
      (NumberField.unitBasisMatrix b (ε : 𝓞 K) 1 0 : ℚ) = Algebra.trace ℚ K
        (((((b 1 : 𝔞) : 𝓞 K) : K) * NumberField.quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) *
          ((ε : 𝓞 K) : K)) / NumberField.quadraticBasisDelta K b) ∧
      (NumberField.unitBasisMatrix b (ε : 𝓞 K) 1 1 : ℚ) = Algebra.trace ℚ K
        (((((b 0 : 𝔞) : 𝓞 K) : K) * NumberField.quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) *
          NumberField.quadraticTraceConj K ((ε : 𝓞 K) : K)) /
            NumberField.quadraticBasisDelta K b) ∧
      (NumberField.unitBasisMatrix b (ε : 𝓞 K)).det = Algebra.norm ℤ (ε : 𝓞 K) ∧
      NumberField.unitBasisMatrix b (ε : 𝓞 K) 0 1 *
        NumberField.unitBasisMatrix b (ε : 𝓞 K) 1 0 ≠ 0 :=
  ⟨NumberField.unitBasisMatrix_zero_zero_eq_trace b (ε : 𝓞 K),
   NumberField.unitBasisMatrix_zero_one_eq_trace b (ε : 𝓞 K),
   NumberField.unitBasisMatrix_one_zero_eq_trace b (ε : 𝓞 K),
   NumberField.unitBasisMatrix_one_one_eq_trace b (ε : 𝓞 K),
   NumberField.det_unitBasisMatrix_eq_norm b (ε : 𝓞 K),
   NumberField.mul_offDiag_unitBasisMatrix_ne_zero b hε⟩

/-- Closed-form evaluation $S^3(1, m) = \frac{-m^4 + 5m^2 - 4}{120m^3}$ for $0 < m$. -/
theorem lem_2_2_s3_pos {m : ℕ} (hm : 0 < m) :
    GaussSum.apostolCarlitzDedekindSum 1 3 1 (m : ℤ) =
      (-(m : ℚ) ^ 4 + 5 * (m : ℚ) ^ 2 - 4) / (120 * (m : ℚ) ^ 3) :=
  GaussSum.apostolCarlitzDedekindSum_one_three_one hm

/-- Closed-form evaluation $S^3(-1, m) = -\frac{-m^4 + 5m^2 - 4}{120m^3}$ for $0 < m$. -/
theorem lem_2_2_s3_neg {m : ℕ} (hm : 0 < m) :
    GaussSum.apostolCarlitzDedekindSum 1 3 (-1) (m : ℤ) =
      -((-(m : ℚ) ^ 4 + 5 * (m : ℚ) ^ 2 - 4) / (120 * (m : ℚ) ^ 3)) :=
  GaussSum.apostolCarlitzDedekindSum_one_three_neg_one hm

/-- Closed-form evaluation $S^2(1, m) = \frac{m^4 + 10m^2 - 6}{180m^3}$ for $0 < m$. -/
theorem lem_2_2_s2_pos {m : ℕ} (hm : 0 < m) :
    GaussSum.apostolCarlitzDedekindSum 2 2 1 (m : ℤ) =
      ((m : ℚ) ^ 4 + 10 * (m : ℚ) ^ 2 - 6) / (180 * (m : ℚ) ^ 3) :=
  GaussSum.apostolCarlitzDedekindSum_two_two_one hm

/-- Closed-form evaluation $S^2(-1, m) = \frac{m^4 + 10m^2 - 6}{180m^3}$ for $0 < m$. -/
theorem lem_2_2_s2_neg {m : ℕ} (hm : 0 < m) :
    GaussSum.apostolCarlitzDedekindSum 2 2 (-1) (m : ℤ) =
      ((m : ℚ) ^ 4 + 10 * (m : ℚ) ^ 2 - 6) / (180 * (m : ℚ) ^ 3) :=
  GaussSum.apostolCarlitzDedekindSum_two_two_neg_one hm

/-! ### 4. Parametric Ideal-Basis Evaluation and Classes $\mathcal{P}, \mathcal{A}, \mathcal{B},
\mathcal{C}$ -/

section ParametricIdealBasis

private lemma span_pair_neg_right {R : Type*} [CommRing R] (x y : R) :
    Ideal.span {x, -y} = Ideal.span {x, y} := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> intro z hz <;>
    rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hz]; exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hz]
    have hmem : -y ∈ Ideal.span ({x, -y} : Set R) := Ideal.subset_span (by simp)
    simpa using Submodule.neg_mem _ hmem

private noncomputable def spanSubIdeal {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) (n : ℕ) (s : ℤ) : Ideal (𝓞 (km m hm_pos)) :=
  Ideal.span {(n : 𝓞 (km m hm_pos)), sqrtRadicand hm_pos hm_odd hsf - (s : 𝓞 (km m hm_pos))}

private lemma absNorm_spanSubIdeal {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    Ideal.absNorm (spanSubIdeal hm_pos hm_odd hsf n s) = n := by
  let _ := fact_not_isSquare_radicand hm_pos
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm_pos)⟩
  rw [spanSubIdeal, sqrtRadicand_eq_integralSqrt]
  exact QuadraticAlgebra.absNorm_span_natCast_integralSqrt_sub
    (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd) hns

private lemma spanSubIdeal_ne_bot {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} (hn : 0 < n) {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    spanSubIdeal hm_pos hm_odd hsf n s ≠ ⊥ := fun hbot ↦ by
  have hnorm := absNorm_spanSubIdeal hm_pos hm_odd hsf hns
  rw [hbot, Ideal.absNorm_bot] at hnorm; omega

private lemma mem_spanSubIdeal_iff {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) (x : 𝓞 (km m hm_pos)) :
    x ∈ spanSubIdeal hm_pos hm_odd hsf n s ↔
      (n : ℤ) ∣ (ringOfIntegersKmEquiv hm_pos hm_odd hsf x).re +
        s * (ringOfIntegersKmEquiv hm_pos hm_odd hsf x).im := by
  set e := ringOfIntegersKmEquiv hm_pos hm_odd hsf
  let J : Ideal (𝓞 (km m hm_pos)) :=
    { carrier := {y | (n : ℤ) ∣ (e y).re + s * (e y).im}
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        change (n : ℤ) ∣ (e (y₁ + y₂)).re + s * (e (y₁ + y₂)).im; rw [map_add]
        have hadd : (e y₁ + e y₂).re + s * (e y₁ + e y₂).im =
            ((e y₁).re + s * (e y₁).im) + ((e y₂).re + s * (e y₂).im) := by
          change (e y₁).re + (e y₂).re + s * ((e y₁).im + (e y₂).im) = _; ring
        rw [hadd]; exact dvd_add hy₁ hy₂
      zero_mem' := by simp
      smul_mem' := fun r {y} hy ↦ by
        change (n : ℤ) ∣ (e (r * y)).re + s * (e (r * y)).im; rw [map_mul]
        obtain ⟨k, hk⟩ := hns
        have hcomb : (e r * e y).re + s * (e r * e y).im =
            ((e r).re + s * (e r).im) * ((e y).re + s * (e y).im) -
              (e r).im * (e y).im * ((n : ℤ) * k) := by
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
          linear_combination -(e r).im * (e y).im * hk
        rw [hcomb]; exact dvd_sub (dvd_mul_of_dvd_right hy _) ⟨(e r).im * (e y).im * k, by ring⟩ }
  have hle₁ : spanSubIdeal hm_pos hm_odd hsf n s ≤ J := by
    rw [spanSubIdeal, Ideal.span_le]; intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · change (n : ℤ) ∣ (e (n : 𝓞 (km m hm_pos))).re + s * (e (n : 𝓞 (km m hm_pos))).im
      rw [map_natCast]; exact ⟨1, by simp⟩
    · rw [Set.mem_singleton_iff] at hy; subst hy
      change (n : ℤ) ∣ (e (sqrtRadicand hm_pos hm_odd hsf - s)).re +
        s * (e (sqrtRadicand hm_pos hm_odd hsf - s)).im
      rw [map_sub, sqrtRadicand_def, AlgEquiv.apply_symm_apply, map_intCast]; exact ⟨0, by simp⟩
  refine ⟨fun hx ↦ hle₁ hx, fun ⟨q, hq⟩ ↦ ?_⟩
  have hx_eq : x = (e x).im • (sqrtRadicand hm_pos hm_odd hsf - (s : 𝓞 (km m hm_pos))) +
      q • (n : 𝓞 (km m hm_pos)) := by
    apply e.injective
    rw [map_add, map_zsmul, map_zsmul, map_sub, sqrtRadicand_def, AlgEquiv.apply_symm_apply,
      map_intCast, map_natCast]
    ext
    · simp [zsmul_eq_mul]; linarith
    · simp [zsmul_eq_mul]
  have hmem₁ : sqrtRadicand hm_pos hm_odd hsf - (s : 𝓞 (km m hm_pos)) ∈
      spanSubIdeal hm_pos hm_odd hsf n s := by
    rw [spanSubIdeal]; exact Ideal.subset_span (by simp)
  have hmem₂ : (n : 𝓞 (km m hm_pos)) ∈ spanSubIdeal hm_pos hm_odd hsf n s := by
    rw [spanSubIdeal]; exact Ideal.subset_span (by simp)
  rw [hx_eq, zsmul_eq_mul, zsmul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem₁) (Ideal.mul_mem_left _ _ hmem₂)

private noncomputable def spanSubIdealEquiv {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} (hn : 0 < n) {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    spanSubIdeal hm_pos hm_odd hsf n s ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  let e := ringOfIntegersKmEquiv hm_pos hm_odd hsf
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  { toFun := fun x ↦ ![ (e x.1).im, ((e x.1).re + s * (e x.1).im) / (n : ℤ) ]
    map_add' := fun x y ↦ by
      obtain ⟨qx, hqx⟩ := (mem_spanSubIdeal_iff hm_pos hm_odd hsf hns x.1).mp x.2
      obtain ⟨qy, hqy⟩ := (mem_spanSubIdeal_iff hm_pos hm_odd hsf hns y.1).mp y.2
      have hsum : (e (x.1 + y.1)).re + s * (e (x.1 + y.1)).im = (n : ℤ) * (qx + qy) := by
        rw [map_add]; change (e x.1).re + (e y.1).re + s * ((e x.1).im + (e y.1).im) = _
        linarith [hqx, hqy]
      ext i; fin_cases i
      · simp
      · change ((e (x.1 + y.1)).re + s * (e (x.1 + y.1)).im) / (n : ℤ) =
          ((e x.1).re + s * (e x.1).im) / (n : ℤ) + ((e y.1).re + s * (e y.1).im) / (n : ℤ)
        rw [hsum, hqx, hqy, Int.mul_ediv_cancel_left _ hnZ, Int.mul_ediv_cancel_left _ hnZ,
          Int.mul_ediv_cancel_left _ hnZ]
    map_smul' := fun r x ↦ by
      obtain ⟨qx, hqx⟩ := (mem_spanSubIdeal_iff hm_pos hm_odd hsf hns x.1).mp x.2
      have hsmul : (e (r • x.1)).re + s * (e (r • x.1)).im = (n : ℤ) * (r * qx) := by
        rw [map_zsmul, zsmul_eq_mul]
        have hr_re : ((r : QuadraticAlgebra ℤ (radicand m) 0) * e x.1).re = r * (e x.1).re := by
          simp
        have hr_im : ((r : QuadraticAlgebra ℤ (radicand m) 0) * e x.1).im = r * (e x.1).im := by
          simp
        rw [hr_re, hr_im]; linear_combination r * hqx
      ext i; fin_cases i
      · simp [zsmul_eq_mul]
      · change ((e (r • x.1)).re + s * (e (r • x.1)).im) / (n : ℤ) =
          r * (((e x.1).re + s * (e x.1).im) / (n : ℤ))
        rw [hsmul, hqx, Int.mul_ediv_cancel_left _ hnZ, Int.mul_ediv_cancel_left _ hnZ]
    invFun := fun v ↦
      ⟨e.symm ⟨-(s * v 0) + (n : ℤ) * v 1, v 0⟩, by
        rw [mem_spanSubIdeal_iff hm_pos hm_odd hsf hns]
        change (n : ℤ) ∣ (e (e.symm ⟨-(s * v 0) + (n : ℤ) * v 1, v 0⟩)).re +
          s * (e (e.symm ⟨-(s * v 0) + (n : ℤ) * v 1, v 0⟩)).im
        rw [AlgEquiv.apply_symm_apply]; exact ⟨v 1, by dsimp; ring⟩⟩
    left_inv := fun x ↦ Subtype.ext <| by
      obtain ⟨qx, hqx⟩ := (mem_spanSubIdeal_iff hm_pos hm_odd hsf hns x.1).mp x.2
      dsimp only; apply e.injective
      rw [AlgEquiv.apply_symm_apply, hqx, Int.mul_ediv_cancel_left _ hnZ]
      ext
      · change -(s * (e x.1).im) + (n : ℤ) * qx = (e x.1).re; linarith
      · rfl
    right_inv := fun v ↦ by
      ext i; fin_cases i
      · simp
      · change ((e (e.symm ⟨-(s * v 0) + (n : ℤ) * v 1, v 0⟩)).re +
            s * (e (e.symm ⟨-(s * v 0) + (n : ℤ) * v 1, v 0⟩)).im) / (n : ℤ) = v 1
        rw [AlgEquiv.apply_symm_apply]
        dsimp only
        rw [show -(s * v 0) + (n : ℤ) * v 1 + s * v 0 = (n : ℤ) * v 1 by ring,
          Int.mul_ediv_cancel_left _ hnZ] }

private noncomputable def spanSubIdealBasis {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} (hn : 0 < n) {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    Module.Basis (Fin 2) ℤ (spanSubIdeal hm_pos hm_odd hsf n s) :=
  Module.Basis.ofEquivFun (spanSubIdealEquiv hm_pos hm_odd hsf hn hns)

private lemma spanSubIdealBasis_zero {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} (hn : 0 < n) {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    ((spanSubIdealBasis hm_pos hm_odd hsf hn hns 0 : spanSubIdeal hm_pos hm_odd hsf n s) :
      𝓞 (km m hm_pos)) = (ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm ⟨-s, 1⟩ := by
  rw [spanSubIdealBasis, Module.Basis.coe_ofEquivFun]
  let v : Fin 2 → ℤ := Pi.single 0 1
  change (ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm ⟨-(s * v 0) + (n : ℤ) * v 1, v 0⟩ = _
  have hv0 : v 0 = 1 := Pi.single_eq_same 0 1
  have hv1 : v 1 = 0 := Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) 1
  rw [hv0, hv1]; simp

private lemma spanSubIdealBasis_one {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} (hn : 0 < n) {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    ((spanSubIdealBasis hm_pos hm_odd hsf hn hns 1 : spanSubIdeal hm_pos hm_odd hsf n s) :
      𝓞 (km m hm_pos)) = (n : 𝓞 (km m hm_pos)) := by
  rw [spanSubIdealBasis, Module.Basis.coe_ofEquivFun]
  let v : Fin 2 → ℤ := Pi.single 1 1
  change (ringOfIntegersKmEquiv hm_pos hm_odd hsf).symm ⟨-(s * v 0) + (n : ℤ) * v 1, v 0⟩ = _
  have hv0 : v 0 = 0 := Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) 1
  have hv1 : v 1 = 1 := Pi.single_eq_same 1 1
  rw [hv0, hv1]
  apply (ringOfIntegersKmEquiv hm_pos hm_odd hsf).injective
  rw [AlgEquiv.apply_symm_apply, map_natCast]; ext <;> simp

private lemma unitBasisMatrix_spanSubIdealBasis {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} (hn : 0 < n) {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    NumberField.unitBasisMatrix (spanSubIdealBasis hm_pos hm_odd hsf hn hns)
        (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) 0 0 = 9 * (m : ℤ) + 1 - 3 * s ∧
      NumberField.unitBasisMatrix (spanSubIdealBasis hm_pos hm_odd hsf hn hns)
        (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) 1 0 = 3 * (n : ℤ) ∧
      NumberField.unitBasisMatrix (spanSubIdealBasis hm_pos hm_odd hsf hn hns)
        (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) 1 1 = 9 * (m : ℤ) + 1 + 3 * s := by
  have hrepr : ∀ i j : Fin 2,
      NumberField.unitBasisMatrix (spanSubIdealBasis hm_pos hm_odd hsf hn hns)
          (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) i j =
        (spanSubIdealEquiv hm_pos hm_odd hsf hn hns
          ⟨(fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) *
              (spanSubIdealBasis hm_pos hm_odd hsf hn hns i : 𝓞 (km m hm_pos)),
            Ideal.mul_mem_left _ _ (spanSubIdealBasis hm_pos hm_odd hsf hn hns i).2⟩) j :=
    fun i j ↦ by
      rw [NumberField.unitBasisMatrix_apply, spanSubIdealBasis, Module.Basis.ofEquivFun_repr_apply]
  set e := ringOfIntegersKmEquiv hm_pos hm_odd hsf
  set ε := (fundUnit hm_pos hm_odd hsf : 𝓞 (km m hm_pos))
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  have hε : e ε = ⟨9 * (m : ℤ) + 1, 3⟩ := ringOfIntegersKmEquiv_fundUnit hm_pos hm_odd hsf
  have hprod0 : e (ε * (spanSubIdealBasis hm_pos hm_odd hsf hn hns 0 : 𝓞 (km m hm_pos))) =
      ⟨-(9 * (m : ℤ) + 1) * s + 3 * radicand m, 9 * (m : ℤ) + 1 - 3 * s⟩ := by
    rw [map_mul, hε, spanSubIdealBasis_zero, AlgEquiv.apply_symm_apply]; ext <;> dsimp <;> ring
  have hprod1 : e (ε * (spanSubIdealBasis hm_pos hm_odd hsf hn hns 1 : 𝓞 (km m hm_pos))) =
      ⟨(9 * (m : ℤ) + 1) * (n : ℤ), 3 * (n : ℤ)⟩ := by
    rw [map_mul, hε, spanSubIdealBasis_one, map_natCast]; ext <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hrepr 0 0]; change (e _).im = _; rw [hprod0]
  · rw [hrepr 1 0]; change (e _).im = _; rw [hprod1]
  · rw [hrepr 1 1]; change ((e _).re + s * (e _).im) / (n : ℤ) = _
    rw [hprod1]; dsimp only
    rw [show (9 * (m : ℤ) + 1) * (n : ℤ) + s * (3 * (n : ℤ)) =
          (n : ℤ) * (9 * (m : ℤ) + 1 + 3 * s) by ring, Int.mul_ediv_cancel_left _ hnZ]

private lemma langPartialZetaFormula_spanSubIdeal {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {n : ℕ} (hn : 0 < n) {s : ℤ}
    (hns : (n : ℤ) ∣ s ^ 2 - radicand m) :
    NumberField.langPartialZetaFormula (km m hm_pos) (realEmbedding m hm_pos)
        (fundUnit hm_pos hm_odd hsf)
        ⟨spanSubIdeal hm_pos hm_odd hsf n s,
          mem_nonZeroDivisors_of_ne_zero (spanSubIdeal_ne_bot hm_pos hm_odd hsf hn hns)⟩
        (spanSubIdealBasis hm_pos hm_odd hsf hn hns) =
      (1 / (9720 * (n : ℚ) ^ 2)) *
        ((18 * (m : ℚ) + 2) ^ 3 - 6 * (18 * (m : ℚ) + 2) -
          240 * (3 * (n : ℚ)) ^ 3 *
            (GaussSum.apostolCarlitzDedekindSum 1 3 (9 * (m : ℤ) + 1 - 3 * s) (3 * (n : ℤ)) +
              GaussSum.apostolCarlitzDedekindSum 1 3 (9 * (m : ℤ) + 1 + 3 * s) (3 * (n : ℤ))) +
          180 * (3 * (n : ℚ)) ^ 3 *
            (((9 * (m : ℚ) + 1 - 3 * (s : ℚ)) *
                GaussSum.apostolCarlitzDedekindSum 2 2 (9 * (m : ℤ) + 1 - 3 * s) (3 * (n : ℤ))) +
              ((9 * (m : ℚ) + 1 + 3 * (s : ℚ)) *
                GaussSum.apostolCarlitzDedekindSum 2 2
                  (9 * (m : ℤ) + 1 + 3 * s) (3 * (n : ℤ))))) := by
  let _ := fact_not_isSquare_radicand hm_pos
  set K := km m hm_pos
  let _ : Module.Free ℚ K := by
    change Module.Free ℚ (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0); infer_instance
  set 𝔞 : (Ideal (𝓞 K))⁰ :=
    ⟨spanSubIdeal hm_pos hm_odd hsf n s,
      mem_nonZeroDivisors_of_ne_zero (spanSubIdeal_ne_bot hm_pos hm_odd hsf hn hns)⟩
  set b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) := spanSubIdealBasis hm_pos hm_odd hsf hn hns
  obtain ⟨hm00, hm10, hm11⟩ := unitBasisMatrix_spanSubIdealBasis hm_pos hm_odd hsf hn hns
  have hK : Module.finrank ℚ K = 2 := finrank_km m hm_pos
  let ωK : K := (kmEquiv m hm_pos).symm QuadraticAlgebra.omega
  have hb1_coe : ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) = algebraMap ℚ K (n : ℚ) := by
    change (((spanSubIdealBasis hm_pos hm_odd hsf hn hns 1 :
      spanSubIdeal hm_pos hm_odd hsf n s) : 𝓞 K) : K) = _
    rw [spanSubIdealBasis_one, NumberField.RingOfIntegers.coe_eq_algebraMap, map_natCast,
      map_natCast]
  have hnorm_b1 : Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) = (n : ℚ) ^ 2 := by
    rw [hb1_coe, Algebra.norm_algebraMap, hK]
  have hb0_coe : ((((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) = ωK - algebraMap ℚ K (s : ℚ) := by
    apply (kmEquiv m hm_pos).injective
    have hcoe : kmEquiv m hm_pos (((spanSubIdealBasis hm_pos hm_odd hsf hn hns 0 :
        spanSubIdeal hm_pos hm_odd hsf n s) : 𝓞 K) : K) = ⟨-s, 1⟩ := by
      rw [spanSubIdealBasis_zero]
      exact QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe
        (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd) ⟨-s, 1⟩
    change kmEquiv m hm_pos (((spanSubIdealBasis hm_pos hm_odd hsf hn hns 0 :
      spanSubIdeal hm_pos hm_odd hsf n s) : 𝓞 K) : K) = _
    rw [hcoe, map_sub, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
    ext
    · change -(s : ℚ) = QuadraticAlgebra.omega.re -
        (algebraMap ℚ (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0) (s : ℚ)).re
      simp only [QuadraticAlgebra.re_omega, QuadraticAlgebra.algebraMap_re]; ring
    · change (1 : ℚ) = QuadraticAlgebra.omega.im -
        (algebraMap ℚ (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0) (s : ℚ)).im
      simp only [QuadraticAlgebra.im_omega, QuadraticAlgebra.algebraMap_im]; ring
  have htr_omega : Algebra.trace ℚ K ωK = 0 := by
    have hmin := QuadraticAlgebra.minpoly_integralSqrt_omega (d := radicand m)
    have htr := NumberField.trace_gen_eq_zero
      (K := QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0) hmin
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt] at htr
    exact htr
  have hconj_omega : NumberField.quadraticTraceConj K ωK = -ωK := by
    rw [NumberField.quadraticTraceConj_def, htr_omega, map_zero, zero_sub]
  have hδ : NumberField.quadraticBasisDelta K b = algebraMap ℚ K (2 * (n : ℚ)) * ωK := by
    rw [NumberField.quadraticBasisDelta_def, hb0_coe, hb1_coe,
      NumberField.quadraticTraceConj_algebraMap hK, NumberField.quadraticTraceConj_sub,
      hconj_omega, NumberField.quadraticTraceConj_algebraMap hK, map_mul, map_ofNat]
    ring
  have hsgn_δ : NumberField.realSignRat (realEmbedding m hm_pos
      (NumberField.quadraticBasisDelta K b)) = 1 := by
    rw [hδ]
    apply NumberField.realSignRat_of_pos
    have h2n : realEmbedding m hm_pos (algebraMap ℚ K (2 * (n : ℚ))) = 2 * (n : ℝ) := by
      rw [map_mul, map_ofNat, map_natCast, map_mul, map_ofNat, map_natCast]
    have hω : realEmbedding m hm_pos ωK = Real.sqrt (radicand m : ℝ) := by
      rw [realEmbedding_apply, AlgEquiv.apply_symm_apply]; simp
    rw [map_mul, h2n, hω]
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqR : 0 < Real.sqrt (radicand m : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast radicand_pos hm_pos)
    positivity
  have hc_sign : (3 * (n : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have habs : Ideal.absNorm (𝔞 : Ideal (𝓞 K)) = n := absNorm_spanSubIdeal hm_pos hm_odd hsf hns
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [NumberField.langPartialZetaFormula_def, hsgn_δ, hnorm_b1, habs, hm00, hm10, hm11, hc_sign,
    norm_fundUnit]
  push_cast
  have hpref : 1 * (n : ℚ) ^ 2 / (360 * (n : ℚ) * (3 * (n : ℚ)) ^ 3) =
      1 / (9720 * (n : ℚ) ^ 2) := by field_simp; ring
  rw [hpref]; ring

end ParametricIdealBasis

/-! #### 4.1. Principal Ideal Class $\mathcal{P}$ -/

/-- The principal ideal class $\mathcal{P} = 1 \in \mathrm{Cl}(\mathcal{O}_{k_m})$. -/
@[expose] noncomputable def classP (m : ℕ) (hm_pos : 0 < m) : ClassGroup (𝓞 (km m hm_pos)) := 1

/-- Definitional unfolding of `classP`. -/
theorem classP_def (m : ℕ) (hm_pos : 0 < m) :
    classP m hm_pos = (1 : ClassGroup (𝓞 (km m hm_pos))) := rfl

/-- **Partial Dedekind zeta value for the principal class $\mathcal{P}$**:
$\zeta_{k_m}(-1, \mathcal{P}) = \frac{108m^3 + 36m^2 + 57m + 9}{180}$. -/
theorem partialZeta_classP {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    NumberField.partialDedekindZetaC (km m hm_pos) (classP m hm_pos) (-1) =
      (((108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 57 * (m : ℚ) + 9) / 180 : ℚ) : ℂ) := by
  have h1dvd : ((1 : ℕ) : ℤ) ∣ (0 : ℤ) ^ 2 - radicand m := one_dvd _
  have hspan_top : spanSubIdeal hm_pos hm_odd hsf 1 0 = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (by
      simpa [spanSubIdeal] using Ideal.subset_span (Set.mem_insert (1 : 𝓞 (km m hm_pos)) _))
  set 𝔞 : (Ideal (𝓞 (km m hm_pos)))⁰ :=
    ⟨spanSubIdeal hm_pos hm_odd hsf 1 0,
      mem_nonZeroDivisors_of_ne_zero (spanSubIdeal_ne_bot hm_pos hm_odd hsf one_pos h1dvd)⟩
  have hmk0 : ClassGroup.mk0 𝔞 = (classP m hm_pos)⁻¹ := by
    rw [classP_def, inv_one, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨1, by
      change spanSubIdeal hm_pos hm_odd hsf 1 0 = Ideal.span {1}
      rw [hspan_top, Ideal.span_singleton_one]⟩⟩
  rw [thmA_lang (km m hm_pos) (finrank_km m hm_pos) (realEmbedding m hm_pos)
    (fundUnit hm_pos hm_odd hsf) (closure_fundUnit_sup_torsion_eq_top hm_pos hm_odd hsf)
    (one_lt_abs_realEmbedding_fundUnit hm_pos hm_odd hsf) (classP m hm_pos) 𝔞 hmk0
    (spanSubIdealBasis hm_pos hm_odd hsf one_pos h1dvd),
    langPartialZetaFormula_spanSubIdeal hm_pos hm_odd hsf one_pos h1dvd]
  congr 1
  have ha : (9 * (m : ℤ) + 1 : ℤ) = 1 + (3 * (m : ℤ)) * 3 := by ring
  simp only [mul_zero, sub_zero, add_zero, Nat.cast_one, mul_one]
  rw [ha, GaussSum.apostolCarlitzDedekindSum_add_mul, GaussSum.apostolCarlitzDedekindSum_add_mul,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    GaussSum.apostolCarlitzDedekindSum_one_three_one (by decide : 0 < 3),
    GaussSum.apostolCarlitzDedekindSum_two_two_one (by decide : 0 < 3)]
  norm_num; ring

/-! #### 4.2. Ramified Ideal Class $\mathcal{A}$ Above $2$ -/

/-- The ramified prime ideal $\mathfrak{a}_2 = (2, 1 + \sqrt{9m^2 + 2m})$ above $2$ in
$\mathcal{O}_{k_m}$. -/
@[expose] noncomputable def idealA {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : Ideal (𝓞 (km m hm_pos)) :=
  Ideal.span {(2 : 𝓞 (km m hm_pos)), 1 + sqrtRadicand hm_pos hm_odd hsf}

/-- Definitional unfolding of `idealA`. -/
theorem idealA_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealA hm_pos hm_odd hsf =
      Ideal.span {(2 : 𝓞 (km m hm_pos)), 1 + sqrtRadicand hm_pos hm_odd hsf} := rfl

private lemma idealA_eq_spanSubIdeal {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealA hm_pos hm_odd hsf = spanSubIdeal hm_pos hm_odd hsf 2 (-1) := by
  rw [idealA_def, spanSubIdeal]
  have h : (1 : 𝓞 (km m hm_pos)) + sqrtRadicand hm_pos hm_odd hsf =
      sqrtRadicand hm_pos hm_odd hsf - ((-1 : ℤ) : 𝓞 (km m hm_pos)) := by push_cast; ring
  rw [h, show ((2 : ℕ) : 𝓞 (km m hm_pos)) = 2 by simp]

private lemma two_dvd_neg_one_sq_sub_radicand {m : ℕ} (hm_odd : Odd m) :
    ((2 : ℕ) : ℤ) ∣ (-1 : ℤ) ^ 2 - radicand m := by
  have hd4 := radicand_mod_four hm_odd; omega

/-- The ideal `idealA` has absolute norm $2$. -/
@[simp, grind =]
theorem absNorm_idealA {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : Ideal.absNorm (idealA hm_pos hm_odd hsf) = 2 := by
  rw [idealA_eq_spanSubIdeal]
  exact absNorm_spanSubIdeal hm_pos hm_odd hsf (two_dvd_neg_one_sq_sub_radicand hm_odd)

/-- The ideal `idealA` is nonzero. -/
theorem idealA_ne_bot {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : idealA hm_pos hm_odd hsf ≠ ⊥ := by
  rw [idealA_eq_spanSubIdeal]
  exact spanSubIdeal_ne_bot hm_pos hm_odd hsf two_pos (two_dvd_neg_one_sq_sub_radicand hm_odd)

/-- Ramification of $2$ in $\mathcal{O}_{k_m}$: $(2, 1 + \sqrt{9m^2 + 2m})^2 = (2)$. -/
theorem span_two_eq_idealA_sq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealA hm_pos hm_odd hsf ^ 2 = Ideal.span {(2 : 𝓞 (km m hm_pos))} := by
  let _ := fact_not_isSquare_radicand hm_pos
  have heq : idealA hm_pos hm_odd hsf =
      Ideal.span {(2 : 𝓞 (km m hm_pos)), sqrtRadicand hm_pos hm_odd hsf - 1} := by
    rw [idealA_def]
    apply le_antisymm <;> rw [Ideal.span_le] <;> intro x hx <;>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [show (1 : 𝓞 (km m hm_pos)) + sqrtRadicand hm_pos hm_odd hsf =
        2 + (sqrtRadicand hm_pos hm_odd hsf - 1) by ring]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [show sqrtRadicand hm_pos hm_odd hsf - 1 =
        (1 + sqrtRadicand hm_pos hm_odd hsf) - 2 by ring]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  rw [heq, sqrtRadicand_eq_integralSqrt]
  exact QuadraticAlgebra.span_two_integralSqrt_sub_one_sq_eq_span_two
    (radicand_mod_four hm_odd)

/-- The ideal class $\mathcal{A} = [(2, 1 + \sqrt{9m^2 + 2m})] \in \mathrm{Cl}(\mathcal{O}_{k_m})$.
-/
@[expose] noncomputable def classA {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : ClassGroup (𝓞 (km m hm_pos)) :=
  ClassGroup.mk0 ⟨idealA hm_pos hm_odd hsf,
    mem_nonZeroDivisors_of_ne_zero (idealA_ne_bot hm_pos hm_odd hsf)⟩

/-- Definitional unfolding of `classA`. -/
theorem classA_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    classA hm_pos hm_odd hsf =
      ClassGroup.mk0 ⟨idealA hm_pos hm_odd hsf,
        mem_nonZeroDivisors_of_ne_zero (idealA_ne_bot hm_pos hm_odd hsf)⟩ := rfl

/-- In $\mathrm{Cl}(\mathcal{O}_{k_m})$, $\mathcal{A}^2 = 1$. -/
@[simp, grind =]
theorem classA_sq_eq_one {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : classA hm_pos hm_odd hsf ^ 2 = 1 := by
  rw [classA_def, ← map_pow, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨2, by
    change idealA hm_pos hm_odd hsf ^ 2 = _
    rw [span_two_eq_idealA_sq, Ideal.span_singleton_eq_span_singleton]⟩⟩

/-- **Partial Dedekind zeta value for the ideal class $\mathcal{A}$**:
$\zeta_{k_m}(-1, \mathcal{A}) = \frac{27m^3 + 9m^2 + 138m + 36}{180}$. -/
theorem partialZeta_classA {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    NumberField.partialDedekindZetaC (km m hm_pos) (classA hm_pos hm_odd hsf) (-1) =
      (((27 * (m : ℚ) ^ 3 + 9 * (m : ℚ) ^ 2 + 138 * (m : ℚ) + 36) / 180 : ℚ) : ℂ) := by
  have hdvd := two_dvd_neg_one_sq_sub_radicand hm_odd
  set 𝔞 : (Ideal (𝓞 (km m hm_pos)))⁰ :=
    ⟨spanSubIdeal hm_pos hm_odd hsf 2 (-1),
      mem_nonZeroDivisors_of_ne_zero (spanSubIdeal_ne_bot hm_pos hm_odd hsf two_pos hdvd)⟩
  have hmk0 : ClassGroup.mk0 𝔞 = classA hm_pos hm_odd hsf := by
    rw [classA_def]; congr 1; exact Subtype.ext (idealA_eq_spanSubIdeal hm_pos hm_odd hsf).symm
  rw [NumberField.partialDedekindZetaC_neg_one_of_mk0_eq (km m hm_pos) (finrank_km m hm_pos)
    (realEmbedding m hm_pos) (fundUnit hm_pos hm_odd hsf)
    (closure_fundUnit_sup_torsion_eq_top hm_pos hm_odd hsf)
    (one_lt_abs_realEmbedding_fundUnit hm_pos hm_odd hsf)
    (classA hm_pos hm_odd hsf) 𝔞 hmk0 (spanSubIdealBasis hm_pos hm_odd hsf two_pos hdvd),
    langPartialZetaFormula_spanSubIdeal hm_pos hm_odd hsf two_pos hdvd]
  congr 1
  obtain ⟨k, hk⟩ := hm_odd
  have ha : 9 * (m : ℤ) + 1 - 3 * (-1 : ℤ) = 1 + (3 * (k : ℤ) + 2) * 6 := by
    rw [hk]; push_cast; ring
  have hd : 9 * (m : ℤ) + 1 + 3 * (-1 : ℤ) = 1 + (3 * (k : ℤ) + 1) * 6 := by
    rw [hk]; push_cast; ring
  have hc : (3 * ((2 : ℕ) : ℤ)) = 6 := by norm_num
  rw [ha, hd, hc, GaussSum.apostolCarlitzDedekindSum_add_mul,
    GaussSum.apostolCarlitzDedekindSum_add_mul, GaussSum.apostolCarlitzDedekindSum_add_mul,
    GaussSum.apostolCarlitzDedekindSum_add_mul, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl,
    GaussSum.apostolCarlitzDedekindSum_one_three_one (by decide : 0 < 6),
    GaussSum.apostolCarlitzDedekindSum_two_two_one (by decide : 0 < 6)]
  norm_num; ring

/-! #### 4.3. Split Ideal Classes $\mathcal{B}$ and $\mathcal{B}^{-1}$ Above $3$ -/

/-- The split prime ideal $\mathfrak{b} = (3, 1 + \sqrt{9m^2 + 2m})$ above $3$ in
$\mathcal{O}_{k_m}$. -/
@[expose] noncomputable def idealB {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : Ideal (𝓞 (km m hm_pos)) :=
  Ideal.span {(3 : 𝓞 (km m hm_pos)), 1 + sqrtRadicand hm_pos hm_odd hsf}

/-- Definitional unfolding of `idealB`. -/
theorem idealB_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealB hm_pos hm_odd hsf =
      Ideal.span {(3 : 𝓞 (km m hm_pos)), 1 + sqrtRadicand hm_pos hm_odd hsf} := rfl

/-- The conjugate prime ideal $\overline{\mathfrak{b}} = (3, 1 - \sqrt{9m^2 + 2m})$ above $3$ in
$\mathcal{O}_{k_m}$. -/
@[expose] noncomputable def idealBConj {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : Ideal (𝓞 (km m hm_pos)) :=
  Ideal.span {(3 : 𝓞 (km m hm_pos)), 1 - sqrtRadicand hm_pos hm_odd hsf}

/-- Definitional unfolding of `idealBConj`. -/
theorem idealBConj_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealBConj hm_pos hm_odd hsf =
      Ideal.span {(3 : 𝓞 (km m hm_pos)), 1 - sqrtRadicand hm_pos hm_odd hsf} := rfl

private lemma three_dvd_one_sq_sub_radicand {m : ℕ} (hm_mod : m % 3 = 2) :
    ((3 : ℕ) : ℤ) ∣ (1 : ℤ) ^ 2 - radicand m := by
  have hm3 : (m : ℤ) % 3 = 2 := by exact_mod_cast hm_mod
  have hm_eq : (m : ℤ) = 3 * ((m : ℤ) / 3) + 2 := by omega
  refine ⟨-(3 * (m : ℤ) ^ 2 + 2 * ((m : ℤ) / 3) + 1), ?_⟩
  rw [radicand_def]; linear_combination -2 * hm_eq

private lemma three_dvd_neg_one_sq_sub_radicand {m : ℕ} (hm_mod : m % 3 = 2) :
    ((3 : ℕ) : ℤ) ∣ (-1 : ℤ) ^ 2 - radicand m := by
  simpa using three_dvd_one_sq_sub_radicand hm_mod

private lemma idealB_eq_spanSubIdeal {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealB hm_pos hm_odd hsf = spanSubIdeal hm_pos hm_odd hsf 3 (-1) := by
  rw [idealB_def, spanSubIdeal]
  have h : (1 : 𝓞 (km m hm_pos)) + sqrtRadicand hm_pos hm_odd hsf =
      sqrtRadicand hm_pos hm_odd hsf - ((-1 : ℤ) : 𝓞 (km m hm_pos)) := by push_cast; ring
  rw [h, show ((3 : ℕ) : 𝓞 (km m hm_pos)) = 3 by simp]

private lemma idealBConj_eq_spanSubIdeal {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealBConj hm_pos hm_odd hsf = spanSubIdeal hm_pos hm_odd hsf 3 1 := by
  rw [idealBConj_def, spanSubIdeal]
  have h : (1 : 𝓞 (km m hm_pos)) - sqrtRadicand hm_pos hm_odd hsf =
      -(sqrtRadicand hm_pos hm_odd hsf - ((1 : ℤ) : 𝓞 (km m hm_pos))) := by push_cast; ring
  rw [h, show ((3 : ℕ) : 𝓞 (km m hm_pos)) = 3 by simp, span_pair_neg_right]

/-- For $m \equiv 2 \pmod{3}$, `idealB` is a maximal ideal of $\mathcal{O}_{k_m}$. -/
theorem isMaximal_idealB {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : (idealB hm_pos hm_odd hsf).IsMaximal := by
  let _ := fact_not_isSquare_radicand hm_pos
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm_pos)⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [idealB_eq_spanSubIdeal, spanSubIdeal, sqrtRadicand_eq_integralSqrt]
  exact QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub
    (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd)
    (three_dvd_neg_one_sq_sub_radicand hm_mod)

/-- For $m \equiv 2 \pmod{3}$, `idealBConj` is a maximal ideal of $\mathcal{O}_{k_m}$. -/
theorem isMaximal_idealBConj {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : (idealBConj hm_pos hm_odd hsf).IsMaximal := by
  let _ := fact_not_isSquare_radicand hm_pos
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm_pos)⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [idealBConj_eq_spanSubIdeal, spanSubIdeal, sqrtRadicand_eq_integralSqrt]
  exact QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub
    (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd)
    (three_dvd_one_sq_sub_radicand hm_mod)

/-- The ideal `idealB` has absolute norm $3$. -/
@[simp, grind =]
theorem absNorm_idealB {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : Ideal.absNorm (idealB hm_pos hm_odd hsf) = 3 := by
  rw [idealB_eq_spanSubIdeal]
  exact absNorm_spanSubIdeal hm_pos hm_odd hsf (three_dvd_neg_one_sq_sub_radicand hm_mod)

/-- The ideal `idealBConj` has absolute norm $3$. -/
@[simp, grind =]
theorem absNorm_idealBConj {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : Ideal.absNorm (idealBConj hm_pos hm_odd hsf) = 3 := by
  rw [idealBConj_eq_spanSubIdeal]
  exact absNorm_spanSubIdeal hm_pos hm_odd hsf (three_dvd_one_sq_sub_radicand hm_mod)

/-- For $m \equiv 2 \pmod{3}$, `idealB` is nonzero. -/
theorem idealB_ne_bot {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : idealB hm_pos hm_odd hsf ≠ ⊥ := by
  rw [idealB_eq_spanSubIdeal]
  exact spanSubIdeal_ne_bot hm_pos hm_odd hsf (by decide)
    (three_dvd_neg_one_sq_sub_radicand hm_mod)

/-- For $m \equiv 2 \pmod{3}$, `idealBConj` is nonzero. -/
theorem idealBConj_ne_bot {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : idealBConj hm_pos hm_odd hsf ≠ ⊥ := by
  rw [idealBConj_eq_spanSubIdeal]
  exact spanSubIdeal_ne_bot hm_pos hm_odd hsf (by decide) (three_dvd_one_sq_sub_radicand hm_mod)

/-- The split primes `idealB` and `idealBConj` above $3$ are distinct. -/
theorem idealB_ne_idealBConj {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealB hm_pos hm_odd hsf ≠ idealBConj hm_pos hm_odd hsf := fun heq ↦ by
  have hmem1 : (1 + sqrtRadicand hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) ∈
      idealB hm_pos hm_odd hsf := by rw [idealB_def]; exact Ideal.subset_span (by simp)
  have hmem2 : (1 - sqrtRadicand hm_pos hm_odd hsf : 𝓞 (km m hm_pos)) ∈
      idealB hm_pos hm_odd hsf := by rw [heq, idealBConj_def]; exact Ideal.subset_span (by simp)
  have hmem3 : (3 : 𝓞 (km m hm_pos)) ∈ idealB hm_pos hm_odd hsf := by
    rw [idealB_def]; exact Ideal.subset_span (by simp)
  have hone : (1 : 𝓞 (km m hm_pos)) ∈ idealB hm_pos hm_odd hsf := by
    rw [show (1 : 𝓞 (km m hm_pos)) = 3 -
      ((1 + sqrtRadicand hm_pos hm_odd hsf) + (1 - sqrtRadicand hm_pos hm_odd hsf)) by ring]
    exact Ideal.sub_mem _ hmem3 (Ideal.add_mem _ hmem1 hmem2)
  exact (isMaximal_idealB hm_pos hm_odd hm_mod hsf).ne_top
    ((Ideal.eq_top_iff_one _).mpr hone)

/-- Splitting of $3$ in $\mathcal{O}_{k_m}$:
$(3, 1 + \sqrt{9m^2 + 2m})(3, 1 - \sqrt{9m^2 + 2m}) = (3)$. -/
theorem span_three_eq_idealB_mul_conj {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hm_mod : m % 3 = 2) (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    idealB hm_pos hm_odd hsf * idealBConj hm_pos hm_odd hsf =
      Ideal.span {(3 : 𝓞 (km m hm_pos))} := by
  let _ := fact_not_isSquare_radicand hm_pos
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm_pos)⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let θ : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0) :=
    NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := radicand m))
  have hqa :
      (Ideal.span {((3 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0)),
          θ - ((1 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0))} *
        Ideal.span {((3 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0)),
          θ - ((-1 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0))}) =
      Ideal.span {(3 : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0))} := by
    have hsub : θ - ((-1 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0)) =
        θ + ((1 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((radicand m : ℤ) : ℚ) 0)) := by push_cast; ring
    rw [hsub]
    simpa [θ] using QuadraticAlgebra.span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add
      (p := 3) (squarefree_radicand hsf) (radicand_mod_four_ne_one hm_odd)
      (three_dvd_one_sq_sub_radicand hm_mod)
  rw [mul_comm, idealBConj_eq_spanSubIdeal, idealB_eq_spanSubIdeal, spanSubIdeal, spanSubIdeal,
    sqrtRadicand_eq_integralSqrt]
  exact hqa

/-- The ideal class $\mathcal{B} = [(3, 1 + \sqrt{9m^2 + 2m})] \in \mathrm{Cl}(\mathcal{O}_{k_m})$.
-/
@[expose] noncomputable def classB {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) : ClassGroup (𝓞 (km m hm_pos)) :=
  ClassGroup.mk0 ⟨idealB hm_pos hm_odd hsf,
    mem_nonZeroDivisors_of_ne_zero (idealB_ne_bot hm_pos hm_odd hm_mod hsf)⟩

/-- Definitional unfolding of `classB`. -/
theorem classB_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    classB hm_pos hm_odd hm_mod hsf =
      ClassGroup.mk0 ⟨idealB hm_pos hm_odd hsf,
        mem_nonZeroDivisors_of_ne_zero (idealB_ne_bot hm_pos hm_odd hm_mod hsf)⟩ := rfl

/-- The conjugate ideal `idealBConj` represents the inverse class $\mathcal{B}^{-1}$ in
$\mathrm{Cl}(\mathcal{O}_{k_m})$. -/
theorem mk0_idealBConj_eq_classB_inv {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hm_mod : m % 3 = 2) (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    ClassGroup.mk0 ⟨idealBConj hm_pos hm_odd hsf,
      mem_nonZeroDivisors_of_ne_zero (idealBConj_ne_bot hm_pos hm_odd hm_mod hsf)⟩ =
      (classB hm_pos hm_odd hm_mod hsf)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [classB_def, ← map_mul, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨3, by
    change idealB hm_pos hm_odd hsf * idealBConj hm_pos hm_odd hsf = _
    rw [span_three_eq_idealB_mul_conj hm_pos hm_odd hm_mod hsf,
      Ideal.span_singleton_eq_span_singleton]⟩⟩

private lemma fract_intCast_div_nine (a : ℤ) :
    Int.fract ((a : ℚ) / 9) = ((a % 9 : ℤ) : ℚ) / 9 := by
  have ha : (a : ℚ) / 9 = ((a % 9 : ℤ) : ℚ) / 9 + ((a / 9 : ℤ) : ℚ) := by
    have hdivQ : (9 : ℚ) * ((a / 9 : ℤ) : ℚ) + ((a % 9 : ℤ) : ℚ) = (a : ℚ) := by
      exact_mod_cast Int.mul_ediv_add_emod a 9
    field_simp; linarith
  have hnn : (0 : ℚ) ≤ ((a % 9 : ℤ) : ℚ) := by
    exact_mod_cast Int.emod_nonneg a (by decide : (9 : ℤ) ≠ 0)
  have hlt : ((a % 9 : ℤ) : ℚ) < 9 := by
    exact_mod_cast Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 9)
  rw [ha, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨div_nonneg hnn (by norm_num), (div_lt_one (by norm_num)).mpr hlt⟩

private lemma periodicBernoulli_two_eval_fract (t : ℚ) :
    Rat.periodicBernoulli 2 t = (Int.fract t) ^ 2 - Int.fract t + 1 / 6 := by
  rw [Rat.periodicBernoulli_eq_eval_fract (fun h ↦ by norm_num at h)]
  simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Polynomial.eval_add]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]; ring

private lemma periodicBernoulli_three_eval_fract (t : ℚ) :
    Rat.periodicBernoulli 3 t =
      (Int.fract t) ^ 3 - 3 / 2 * (Int.fract t) ^ 2 + 1 / 2 * Int.fract t := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [Rat.periodicBernoulli_eq_eval_fract (fun h ↦ by norm_num at h)]
  simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, hb3, Polynomial.eval_add]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]; ring

private lemma dedekindSum_one_three_nine_eq (a : ℤ) :
    GaussSum.apostolCarlitzDedekindSum 1 3 a 9 =
      ∑ k ∈ Finset.range 9,
        (if ((((k : ℤ) % 9 : ℤ) : ℚ) / 9) = 0 then 0 else ((((k : ℤ) % 9 : ℤ) : ℚ) / 9) - 1 / 2) *
          (((((a * (k : ℤ)) % 9 : ℤ) : ℚ) / 9) ^ 3 -
            3 / 2 * ((((a * (k : ℤ)) % 9 : ℤ) : ℚ) / 9) ^ 2 +
            1 / 2 * ((((a * (k : ℤ)) % 9 : ℤ) : ℚ) / 9)) := by
  rw [GaussSum.apostolCarlitzDedekindSum_def, show (9 : ℤ).natAbs = 9 from rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Rat.periodicBernoulli_one, periodicBernoulli_three_eval_fract, Nat.cast_ofNat,
    show (k : ℚ) / 9 = ((k : ℤ) : ℚ) / 9 by simp,
    show (a : ℚ) * (k : ℚ) / 9 = ((a * (k : ℤ) : ℤ) : ℚ) / 9 by push_cast; rfl,
    fract_intCast_div_nine, fract_intCast_div_nine]

private lemma dedekindSum_one_three_neg_two_nine :
    GaussSum.apostolCarlitzDedekindSum 1 3 (-2) 9 = 62 / 2187 := by
  rw [dedekindSum_one_three_nine_eq]; norm_num [Finset.sum_range_succ]

private lemma dedekindSum_one_three_four_nine :
    GaussSum.apostolCarlitzDedekindSum 1 3 4 9 = 8 / 2187 := by
  rw [dedekindSum_one_three_nine_eq]; norm_num [Finset.sum_range_succ]

private lemma dedekindSum_two_two_neg_two_nine :
    GaussSum.apostolCarlitzDedekindSum 2 2 (-2) 9 = 203 / 8748 := by
  rw [GaussSum.apostolCarlitzDedekindSum_def, show (9 : ℤ).natAbs = 9 from rfl]
  have hterm : ∀ k : ℕ,
      Rat.periodicBernoulli 2 ((k : ℚ) / (9 : ℕ)) *
        Rat.periodicBernoulli 2 (((-2 : ℤ) : ℚ) * (k : ℚ) / (9 : ℕ)) =
      (((((k : ℤ) % 9 : ℤ) : ℚ) / 9) ^ 2 - ((((k : ℤ) % 9 : ℤ) : ℚ) / 9) + 1 / 6) *
        (((((-2 * (k : ℤ)) % 9 : ℤ) : ℚ) / 9) ^ 2 -
          ((((-2 * (k : ℤ)) % 9 : ℤ) : ℚ) / 9) + 1 / 6) := fun k ↦ by
    rw [periodicBernoulli_two_eval_fract, periodicBernoulli_two_eval_fract, Nat.cast_ofNat,
      show (k : ℚ) / 9 = ((k : ℤ) : ℚ) / 9 by simp,
      show ((-2 : ℤ) : ℚ) * (k : ℚ) / 9 = ((-2 * (k : ℤ) : ℤ) : ℚ) / 9 by push_cast; rfl,
      fract_intCast_div_nine, fract_intCast_div_nine]
  simp_rw [hterm]
  norm_num [Finset.sum_range_succ]

private lemma dedekindSum_two_two_four_nine :
    GaussSum.apostolCarlitzDedekindSum 2 2 4 9 = 203 / 8748 := by
  have hmod : (-2 : ℤ) * 4 ≡ 1 [ZMOD ((9 : ℕ) : ℤ)] := by decide
  rw [show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl,
    ← GaussSum.apostolCarlitzDedekindSum_swap_of_mul_modEq_one hmod]
  exact dedekindSum_two_two_neg_two_nine

/-- **Partial Dedekind zeta value for the ideal class $\mathcal{B}$**:
$\zeta_{k_m}(-1, \mathcal{B}) = \frac{12m^3 + 4m^2 + 113m + 1}{180}$. -/
theorem partialZeta_classB {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    NumberField.partialDedekindZetaC (km m hm_pos) (classB hm_pos hm_odd hm_mod hsf) (-1) =
      (((12 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 2 + 113 * (m : ℚ) + 1) / 180 : ℚ) : ℂ) := by
  have hdvd := three_dvd_one_sq_sub_radicand hm_mod
  set 𝔞 : (Ideal (𝓞 (km m hm_pos)))⁰ :=
    ⟨spanSubIdeal hm_pos hm_odd hsf 3 1,
      mem_nonZeroDivisors_of_ne_zero (spanSubIdeal_ne_bot hm_pos hm_odd hsf (by decide) hdvd)⟩
  have hmk0 : ClassGroup.mk0 𝔞 = (classB hm_pos hm_odd hm_mod hsf)⁻¹ := by
    rw [← mk0_idealBConj_eq_classB_inv hm_pos hm_odd hm_mod hsf]
    congr 1; exact Subtype.ext (idealBConj_eq_spanSubIdeal hm_pos hm_odd hsf).symm
  rw [thmA_lang (km m hm_pos) (finrank_km m hm_pos) (realEmbedding m hm_pos)
    (fundUnit hm_pos hm_odd hsf) (closure_fundUnit_sup_torsion_eq_top hm_pos hm_odd hsf)
    (one_lt_abs_realEmbedding_fundUnit hm_pos hm_odd hsf) (classB hm_pos hm_odd hm_mod hsf) 𝔞 hmk0
    (spanSubIdealBasis hm_pos hm_odd hsf (by decide) hdvd),
    langPartialZetaFormula_spanSubIdeal hm_pos hm_odd hsf (by decide) hdvd]
  congr 1
  have ha : 9 * (m : ℤ) + 1 - 3 * (1 : ℤ) = -2 + (m : ℤ) * 9 := by ring
  have hd : 9 * (m : ℤ) + 1 + 3 * (1 : ℤ) = 4 + (m : ℤ) * 9 := by ring
  have hc : (3 * ((3 : ℕ) : ℤ)) = 9 := by norm_num
  rw [ha, hd, hc, GaussSum.apostolCarlitzDedekindSum_add_mul,
    GaussSum.apostolCarlitzDedekindSum_add_mul, GaussSum.apostolCarlitzDedekindSum_add_mul,
    GaussSum.apostolCarlitzDedekindSum_add_mul, dedekindSum_one_three_neg_two_nine,
    dedekindSum_one_three_four_nine, dedekindSum_two_two_neg_two_nine,
    dedekindSum_two_two_four_nine]
  norm_num; ring

/-- **Partial Dedekind zeta value for the inverse ideal class $\mathcal{B}^{-1}$**:
$\zeta_{k_m}(-1, \mathcal{B}^{-1}) = \frac{12m^3 + 4m^2 + 113m + 1}{180}$. -/
theorem partialZeta_classB_inv {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) (hm_mod : m % 3 = 2)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) :
    NumberField.partialDedekindZetaC (km m hm_pos) (classB hm_pos hm_odd hm_mod hsf)⁻¹ (-1) =
      (((12 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 2 + 113 * (m : ℚ) + 1) / 180 : ℚ) : ℂ) := by
  rw [NumberField.partialDedekindZetaC_inv_of_finrank_eq_two (finrank_km m hm_pos)]
  exact partialZeta_classB hm_pos hm_odd hm_mod hsf

/-! #### 4.4. Ramified Ideal Class $\mathcal{C}$ Above Prime Divisors of $m$ -/

/-- The ramified prime ideal $\mathfrak{c}_p = (p, \sqrt{9m^2 + 2m})$ above a prime divisor $p$ of
$m$ in $\mathcal{O}_{k_m}$. -/
@[expose] noncomputable def idealC {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) (p : ℕ) : Ideal (𝓞 (km m hm_pos)) :=
  Ideal.span {(p : 𝓞 (km m hm_pos)), sqrtRadicand hm_pos hm_odd hsf}

/-- Definitional unfolding of `idealC`. -/
theorem idealC_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) (p : ℕ) :
    idealC hm_pos hm_odd hsf p =
      Ideal.span {(p : 𝓞 (km m hm_pos)), sqrtRadicand hm_pos hm_odd hsf} := rfl

private lemma idealC_eq_spanSubIdeal {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) (p : ℕ) :
    idealC hm_pos hm_odd hsf p = spanSubIdeal hm_pos hm_odd hsf p 0 := by
  simp [idealC_def, spanSubIdeal]

private lemma dvd_radicand_of_dvd {m p : ℕ} (hp_dvd : p ∣ m) : (p : ℤ) ∣ radicand m := by
  obtain ⟨k, rfl⟩ := hp_dvd
  refine ⟨9 * (p : ℤ) * (k : ℤ) ^ 2 + 2 * (k : ℤ), ?_⟩
  rw [radicand_def]; push_cast; ring

private lemma dvd_zero_sq_sub_radicand {m p : ℕ} (hp_dvd : p ∣ m) :
    (p : ℤ) ∣ (0 : ℤ) ^ 2 - radicand m := by
  simpa using (dvd_radicand_of_dvd hp_dvd).neg_right

/-- For every divisor $p \mid m$, `idealC` has absolute norm $p$. -/
@[simp, grind =]
theorem absNorm_idealC {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_dvd : p ∣ m) :
    Ideal.absNorm (idealC hm_pos hm_odd hsf p) = p := by
  rw [idealC_eq_spanSubIdeal]
  exact absNorm_spanSubIdeal hm_pos hm_odd hsf (dvd_zero_sq_sub_radicand hp_dvd)

/-- For every prime divisor $p \mid m$, `idealC` is nonzero. -/
theorem idealC_ne_bot {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    idealC hm_pos hm_odd hsf p ≠ ⊥ := by
  rw [idealC_eq_spanSubIdeal]
  exact spanSubIdeal_ne_bot hm_pos hm_odd hsf hp_prime.pos (dvd_zero_sq_sub_radicand hp_dvd)

/-- Ramification of any prime divisor $p \mid m$ in $\mathcal{O}_{k_m}$:
$(p, \sqrt{9m^2 + 2m})^2 = (p)$. -/
theorem span_prime_eq_idealC_sq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    idealC hm_pos hm_odd hsf p ^ 2 = Ideal.span {(p : 𝓞 (km m hm_pos))} := by
  let _ := fact_not_isSquare_radicand hm_pos
  let _ : Fact (¬ IsSquare ((radicand m : ℤ) : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_radicand hm_pos)⟩
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hnot_sq_dvd : ¬ (p : ℤ) ^ 2 ∣ radicand m := fun hsq ↦ by
    rw [sq] at hsq
    exact (Nat.prime_iff_prime_int.mp hp_prime).not_isUnit ((squarefree_radicand hsf) (p : ℤ) hsq)
  rw [idealC_def, sqrtRadicand_eq_integralSqrt]
  exact QuadraticAlgebra.span_natCast_integralSqrt_sq_eq_span_natCast hnot_sq_dvd
    (dvd_radicand_of_dvd hp_dvd)

/-- The ideal class $\mathcal{C} = [(p, \sqrt{9m^2 + 2m})] \in \mathrm{Cl}(\mathcal{O}_{k_m})$
attached to a prime divisor $p \mid m$. -/
@[expose] noncomputable def classC {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    ClassGroup (𝓞 (km m hm_pos)) :=
  ClassGroup.mk0 ⟨idealC hm_pos hm_odd hsf p,
    mem_nonZeroDivisors_of_ne_zero (idealC_ne_bot hm_pos hm_odd hsf hp_prime hp_dvd)⟩

/-- Definitional unfolding of `classC`. -/
theorem classC_def {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    classC hm_pos hm_odd hsf hp_prime hp_dvd =
      ClassGroup.mk0 ⟨idealC hm_pos hm_odd hsf p,
        mem_nonZeroDivisors_of_ne_zero (idealC_ne_bot hm_pos hm_odd hsf hp_prime hp_dvd)⟩ := rfl

/-- In $\mathrm{Cl}(\mathcal{O}_{k_m})$, $\mathcal{C}^2 = 1$. -/
@[simp, grind =]
theorem classC_sq_eq_one {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    classC hm_pos hm_odd hsf hp_prime hp_dvd ^ 2 = 1 := by
  rw [classC_def, ← map_pow, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨(p : 𝓞 (km m hm_pos)), by
    change idealC hm_pos hm_odd hsf p ^ 2 = _
    rw [span_prime_eq_idealC_sq hm_pos hm_odd hsf hp_prime hp_dvd,
      Ideal.span_singleton_eq_span_singleton]⟩⟩

/-- **Partial Dedekind zeta value for the ideal class $\mathcal{C}$**:
$\zeta_{k_m}(-1, \mathcal{C}) = \frac{108m^3 + 36m^2 + 27p^4m + 30p^2m + 9p^4}{180p^2}$. -/
theorem partialZeta_classC {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hsf : Squarefree (9 * m ^ 2 + 2 * m)) {p : ℕ} (hp_prime : p.Prime) (hp_dvd : p ∣ m) :
    NumberField.partialDedekindZetaC (km m hm_pos) (classC hm_pos hm_odd hsf hp_prime hp_dvd) (-1) =
      (((108 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 27 * (p : ℚ) ^ 4 * (m : ℚ) +
          30 * (p : ℚ) ^ 2 * (m : ℚ) + 9 * (p : ℚ) ^ 4) / (180 * (p : ℚ) ^ 2) : ℚ) : ℂ) := by
  have hdvd := dvd_zero_sq_sub_radicand hp_dvd
  set 𝔞 : (Ideal (𝓞 (km m hm_pos)))⁰ :=
    ⟨spanSubIdeal hm_pos hm_odd hsf p 0,
      mem_nonZeroDivisors_of_ne_zero (spanSubIdeal_ne_bot hm_pos hm_odd hsf hp_prime.pos hdvd)⟩
  have hmk0 : ClassGroup.mk0 𝔞 = classC hm_pos hm_odd hsf hp_prime hp_dvd := by
    rw [classC_def]; congr 1; exact Subtype.ext (idealC_eq_spanSubIdeal hm_pos hm_odd hsf p).symm
  rw [NumberField.partialDedekindZetaC_neg_one_of_mk0_eq (km m hm_pos) (finrank_km m hm_pos)
    (realEmbedding m hm_pos) (fundUnit hm_pos hm_odd hsf)
    (closure_fundUnit_sup_torsion_eq_top hm_pos hm_odd hsf)
    (one_lt_abs_realEmbedding_fundUnit hm_pos hm_odd hsf)
    (classC hm_pos hm_odd hsf hp_prime hp_dvd) 𝔞 hmk0
    (spanSubIdealBasis hm_pos hm_odd hsf hp_prime.pos hdvd),
    langPartialZetaFormula_spanSubIdeal hm_pos hm_odd hsf hp_prime.pos hdvd]
  congr 1
  obtain ⟨k, hk⟩ := hp_dvd
  have ha : (9 * (m : ℤ) + 1 : ℤ) = 1 + (3 * (k : ℤ)) * (3 * (p : ℤ)) := by
    rw [hk]; push_cast; ring
  have h3p_pos : 0 < 3 * p := Nat.mul_pos (by decide) hp_prime.pos
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  simp only [mul_zero, sub_zero, add_zero, Int.cast_zero]
  rw [ha, GaussSum.apostolCarlitzDedekindSum_add_mul, GaussSum.apostolCarlitzDedekindSum_add_mul,
    show (3 * (p : ℤ)) = ((3 * p : ℕ) : ℤ) by push_cast; rfl,
    GaussSum.apostolCarlitzDedekindSum_one_three_one h3p_pos,
    GaussSum.apostolCarlitzDedekindSum_two_two_one h3p_pos]
  push_cast; field_simp; ring

end Papers.arxiv_2504_02319
