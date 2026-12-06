module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlong Tang, Guoce Xin, "Meeting a
   Challenge raised by Ekhad and Zeilberger related to Stern's Triangle", arXiv:2506.13375,
   https://arxiv.org/abs/2506.13375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.HahnSeries.Inverse
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Quadratic Generating Series $X(t)$, $U_j(t)$, and $V_j(t)$

This module formalizes the quadratic generating series $X(t) \in \mathbb{Q}[\![t]\!]$ satisfying
$(t^3 - 3 t^2 + t)(1 + X^2) + (2 t^3 - 6 t^2 + 5 t - 1) X = 0$, its discriminant
$\Delta(t) = 12 t^4 - 40 t^3 + 33 t^2 - 10 t + 1$, the simplified algebraic identities for
$(t^2 - 3 t + 1)(X - t)(X t - 1)$ and $X S$, the partial-fraction components $U_j(t)$ and
$V_j(t)$ in $\mathbb{Q}(\!(t)\!)$, the linear recurrence and initial values for $v_k = [t^k] V_0$,
and two source discrepancy counterexamples, proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2506.13375».polyA`, `Papers.«arxiv-2506.13375».polyB`,
  `Papers.«arxiv-2506.13375».polyDelta`, `Papers.«arxiv-2506.13375».polyDelta_eq`,
  `Papers.«arxiv-2506.13375».polyDelta_factored`: quadratic equation polynomials over $\mathbb{Q}$
  and their power-series and Laurent-series embeddings (`seriesA`, `seriesB`, `seriesDelta`,
  `laurentT`, `laurentA`, `laurentB`, `laurentDelta`).
* `Papers.«arxiv-2506.13375».seriesX`, `Papers.«arxiv-2506.13375».seriesX_quad`,
  `Papers.«arxiv-2506.13375».eq_seriesX_of_quad`, `Papers.«arxiv-2506.13375».laurentX`,
  `Papers.«arxiv-2506.13375».seriesSqrtDelta`, `Papers.«arxiv-2506.13375».seriesS`,
  `Papers.«arxiv-2506.13375».laurentX_eq_quadratic_formula`: unique quadratic power series $X(t)$,
  its first five coefficients $0, 1, 2, 6, 21$, Laurent embedding, formal square root
  $\sqrt{\Delta(t)}$, and quadratic formula.
* `Papers.«arxiv-2506.13375».erratum_eq_X_trailing_terms`,
  `Papers.«arxiv-2506.13375».erratum_eq_X_trailing_terms_nonvacuous`: formal counterexample and
  non-vacuity witness showing that retaining the trailing $+ 5 t - 1$ in the source's formula for
  $X(t)$ yields a series with $[t^{-1}] X_{\mathrm{lit}} = -1/2$ that fails the quadratic equation.
* `Papers.«arxiv-2506.13375».factor_X_sub_t_mul_Xt_sub_one`,
  `Papers.«arxiv-2506.13375».laurentX_mul_seriesS`, `Papers.«arxiv-2506.13375».seriesU`,
  `Papers.«arxiv-2506.13375».seriesV`, `Papers.«arxiv-2506.13375».uCoeff`,
  `Papers.«arxiv-2506.13375».vCoeff`, `Papers.«arxiv-2506.13375».seriesU_zero_eq_div_seriesS`,
  `Papers.«arxiv-2506.13375».seriesV_zero_eq_rational`, `Papers.«arxiv-2506.13375».seriesU_order`,
  `Papers.«arxiv-2506.13375».vCoeff_recurrence`: algebraic reductions of $U_j$ and $V_j$,
  order and leading term $u_{j, -j - 1} = 1/2$ of $U_j$, and the 5th-order linear recurrence for
  $v_k$.
* `Papers.«arxiv-2506.13375».erratum_V0_starts_at_neg_one`: formal counterexample showing
  $v_{-1} = -1/2$ and $V_0 \notin \mathbb{Q}[\![t]\!]$.

## Source correspondence

* Section 4.2 (`stern_s_triangle6.tex`, lines 452-458, `\eqref{eq:X}`): `polyA`, `polyB`,
  `polyDelta`, `polyDelta_eq`, `polyDelta_factored`, `seriesX`, `seriesX_quad`,
  `eq_seriesX_of_quad`, `coeff_zero_seriesX`..`coeff_four_seriesX`, `laurentX`,
  `seriesSqrtDelta`, `seriesS`, `laurentX_eq_quadratic_formula`, `erratum_eq_X_trailing_terms`,
  `erratum_eq_X_trailing_terms_nonvacuous`.
* Section 4.2 (`stern_s_triangle6.tex`, lines 472-475, 505-515): `factor_X_sub_t_mul_Xt_sub_one`,
  `laurentX_mul_seriesS`, `seriesU`, `seriesV`, `uCoeff`, `vCoeff`,
  `seriesU_eq_zpow_mul_zero`, `seriesV_eq_zpow_mul_zero`, `seriesU_zero_eq_div_seriesS`,
  `seriesV_zero_eq_rational`, `seriesU_order`, `uCoeff_lt`, `uCoeff_lead`, `vCoeff_lt_neg_one`,
  `vCoeff_neg_one`, `vCoeff_zero`, `vCoeff_recurrence`, `erratum_V0_starts_at_neg_one`.

-/

public section

namespace Papers.arxiv_2506_13375

/-! ### Quadratic equation polynomials and power/Laurent series embeddings -/

/-- Quadratic-equation outer coefficient polynomial $A(t) = t^3 - 3 t^2 + t \in \mathbb{Q}[t]$. -/
noncomputable def polyA : Polynomial ℚ :=
  Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X

/-- Definitional unfolding of `polyA`. -/
theorem polyA_def : polyA = Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X := by rfl

/-- Evaluation of `polyA` at a rational number $q$. -/
@[simp, grind =] theorem eval_polyA (q : ℚ) : polyA.eval q = q ^ 3 - 3 * q ^ 2 + q := by
  rw [polyA_def]; simp

/-- Constant coefficient of `polyA` equals $0$. -/
@[simp, grind =] theorem coeff_zero_polyA : polyA.coeff 0 = 0 := by
  rw [polyA_def]; simp

/-- Linear coefficient of `polyA` equals $1$. -/
@[simp, grind =] theorem coeff_one_polyA : polyA.coeff 1 = 1 := by
  rw [polyA_def]; simp

/-- Quadratic-equation middle coefficient polynomial
$B(t) = 2 t^3 - 6 t^2 + 5 t - 1 \in \mathbb{Q}[t]$. -/
noncomputable def polyB : Polynomial ℚ :=
  2 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1

/-- Definitional unfolding of `polyB`. -/
theorem polyB_def :
    polyB = 2 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1 := by rfl

/-- Evaluation of `polyB` at a rational number $q$. -/
@[simp, grind =] theorem eval_polyB (q : ℚ) :
    polyB.eval q = 2 * q ^ 3 - 6 * q ^ 2 + 5 * q - 1 := by
  rw [polyB_def]; simp

/-- Constant coefficient of `polyB` equals $-1$. -/
@[simp, grind =] theorem coeff_zero_polyB : polyB.coeff 0 = -1 := by
  rw [polyB_def]; simp

/-- Discriminant polynomial
$\Delta(t) = 12 t^4 - 40 t^3 + 33 t^2 - 10 t + 1 \in \mathbb{Q}[t]$. -/
noncomputable def polyDelta : Polynomial ℚ :=
  12 * Polynomial.X ^ 4 - 40 * Polynomial.X ^ 3 + 33 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1

/-- Definitional unfolding of `polyDelta`. -/
theorem polyDelta_def :
    polyDelta =
      12 * Polynomial.X ^ 4 - 40 * Polynomial.X ^ 3 + 33 * Polynomial.X ^ 2 -
        10 * Polynomial.X + 1 := by rfl

/-- Evaluation of `polyDelta` at a rational number $q$. -/
@[simp, grind =] theorem eval_polyDelta (q : ℚ) :
    polyDelta.eval q = 12 * q ^ 4 - 40 * q ^ 3 + 33 * q ^ 2 - 10 * q + 1 := by
  rw [polyDelta_def]; simp

/-- Constant coefficient of `polyDelta` equals $1$. -/
@[simp, grind =] theorem coeff_zero_polyDelta : polyDelta.coeff 0 = 1 := by
  rw [polyDelta_def]; simp

/-- Discriminant identity $\Delta(t) = B(t)^2 - 4 A(t)^2$ in $\mathbb{Q}[t]$. -/
theorem polyDelta_eq : polyDelta = polyB ^ 2 - 4 * polyA ^ 2 := by
  rw [polyDelta_def, polyB_def, polyA_def]
  ring

/-- Complete factorization $\Delta(t) = (2 t - 1)(3 t - 1)(2 t^2 - 5 t + 1)$
in $\mathbb{Q}[t]$. -/
theorem polyDelta_factored :
    polyDelta =
      (2 * Polynomial.X - 1) * (3 * Polynomial.X - 1) *
        (2 * Polynomial.X ^ 2 - 5 * Polynomial.X + 1) := by
  rw [polyDelta_def]
  ring

/-- Power-series embedding of `polyA` in $\mathbb{Q}[\![t]\!]$. -/
noncomputable def seriesA : PowerSeries ℚ := (polyA : PowerSeries ℚ)

/-- Definitional unfolding of `seriesA`. -/
theorem seriesA_def : seriesA = (polyA : PowerSeries ℚ) := by rfl

/-- Power-series embedding of `polyB` in $\mathbb{Q}[\![t]\!]$. -/
noncomputable def seriesB : PowerSeries ℚ := (polyB : PowerSeries ℚ)

/-- Definitional unfolding of `seriesB`. -/
theorem seriesB_def : seriesB = (polyB : PowerSeries ℚ) := by rfl

/-- Power-series embedding of `polyDelta` in $\mathbb{Q}[\![t]\!]$. -/
noncomputable def seriesDelta : PowerSeries ℚ := (polyDelta : PowerSeries ℚ)

/-- Definitional unfolding of `seriesDelta`. -/
theorem seriesDelta_def : seriesDelta = (polyDelta : PowerSeries ℚ) := by rfl

/-- Coefficients of `seriesA` match those of `polyA`. -/
@[simp, grind =] theorem coeff_seriesA (n : ℕ) : seriesA.coeff n = polyA.coeff n := by
  rw [seriesA_def, Polynomial.coeff_coe]

/-- Coefficients of `seriesB` match those of `polyB`. -/
@[simp, grind =] theorem coeff_seriesB (n : ℕ) : seriesB.coeff n = polyB.coeff n := by
  rw [seriesB_def, Polynomial.coeff_coe]

/-- Coefficients of `seriesDelta` match those of `polyDelta`. -/
@[simp, grind =] theorem coeff_seriesDelta (n : ℕ) :
    seriesDelta.coeff n = polyDelta.coeff n := by
  rw [seriesDelta_def, Polynomial.coeff_coe]

/-- Constant coefficient of `seriesA` equals $0$. -/
@[simp, grind =] theorem constantCoeff_seriesA : PowerSeries.constantCoeff seriesA = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_seriesA, coeff_zero_polyA]

/-- Constant coefficient of `seriesB` equals $-1$. -/
@[simp, grind =] theorem constantCoeff_seriesB : PowerSeries.constantCoeff seriesB = -1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_seriesB, coeff_zero_polyB]

/-- Constant coefficient of `seriesDelta` equals $1$. -/
@[simp, grind =] theorem constantCoeff_seriesDelta :
    PowerSeries.constantCoeff seriesDelta = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_seriesDelta, coeff_zero_polyDelta]

/-- Explicit expansion of `seriesA` in `PowerSeries.X`. -/
theorem seriesA_eq :
    seriesA = PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 + PowerSeries.X := by
  rw [seriesA_def, polyA_def, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- Explicit expansion of `seriesB` in `PowerSeries.X`. -/
theorem seriesB_eq :
    seriesB = 2 * PowerSeries.X ^ 3 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X - 1 := by
  rw [seriesB_def, polyB_def, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- Discriminant identity `seriesDelta = seriesB ^ 2 - 4 * seriesA ^ 2`
in $\mathbb{Q}[\![t]\!]$. -/
theorem seriesDelta_eq_sub : seriesDelta = seriesB ^ 2 - 4 * seriesA ^ 2 := by
  rw [seriesDelta_def, seriesB_def, seriesA_def, ← Polynomial.coeToPowerSeries.ringHom_apply,
    polyDelta_eq]
  simp only [map_sub, map_mul, map_pow, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply]

/-- The series `seriesA` is nonzero in $\mathbb{Q}[\![t]\!]$. -/
theorem seriesA_ne_zero : seriesA ≠ 0 := by
  intro h
  have hc := congr_arg (PowerSeries.coeff 1) h
  simp at hc

/-- The series `seriesB` is nonzero in $\mathbb{Q}[\![t]\!]$. -/
theorem seriesB_ne_zero : seriesB ≠ 0 := by
  intro h
  have hc := congr_arg PowerSeries.constantCoeff h
  simp at hc

/-- The series `seriesDelta` is nonzero in $\mathbb{Q}[\![t]\!]$. -/
theorem seriesDelta_ne_zero : seriesDelta ≠ 0 := by
  intro h
  have hc := congr_arg PowerSeries.constantCoeff h
  simp at hc

/-- The formal indeterminate $t = \mathrm{single}\, 1\, 1$ in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def laurentT : LaurentSeries ℚ := HahnSeries.single 1 (1 : ℚ)

/-- Definitional unfolding of `laurentT`. -/
theorem laurentT_def : laurentT = HahnSeries.single 1 (1 : ℚ) := by rfl

/-- Coefficient of $t$ at index $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem coeff_laurentT (n : ℤ) :
    laurentT.coeff n = if n = 1 then 1 else 0 := by
  rw [laurentT_def, HahnSeries.coeff_single]
  split_ifs <;> rfl

/-- Integer power $t^n = \mathrm{single}\, n\, 1$ in $\mathbb{Q}(\!(t)\!)$. -/
@[simp, grind =] theorem laurentT_zpow (n : ℤ) : laurentT ^ n = HahnSeries.single n (1 : ℚ) := by
  rw [laurentT_def, ← RatFunc.single_zpow]

/-- Natural-number power $t^n = \mathrm{single}\, n\, 1$ in $\mathbb{Q}(\!(t)\!)$. -/
@[simp, grind =] theorem laurentT_pow (n : ℕ) :
    laurentT ^ n = HahnSeries.single (n : ℤ) (1 : ℚ) := by
  rw [laurentT_def, HahnSeries.single_pow, nsmul_one, one_pow]

/-- The `WithTop ℤ`-valued order of $t$ equals $1$. -/
@[simp, grind =] theorem orderTop_laurentT : laurentT.orderTop = 1 := by
  rw [laurentT_def, HahnSeries.orderTop_single one_ne_zero, WithTop.coe_one]

/-- The integer order of $t$ equals $1$. -/
@[simp, grind =] theorem order_laurentT : laurentT.order = 1 := by
  rw [laurentT_def, HahnSeries.order_single one_ne_zero]

/-- Leading coefficient of $t$ equals $1$. -/
@[simp, grind =] theorem leadingCoeff_laurentT : laurentT.leadingCoeff = 1 := by
  rw [laurentT_def, HahnSeries.leadingCoeff_of_single]

/-- The indeterminate $t$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentT_ne_zero : laurentT ≠ 0 := by
  rw [laurentT_def]
  exact HahnSeries.single_ne_zero one_ne_zero

/-- Laurent-series embedding of `seriesA` in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def laurentA : LaurentSeries ℚ := (seriesA : LaurentSeries ℚ)

/-- Definitional unfolding of `laurentA`. -/
theorem laurentA_def : laurentA = (seriesA : LaurentSeries ℚ) := by rfl

/-- Laurent-series embedding of `seriesB` in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def laurentB : LaurentSeries ℚ := (seriesB : LaurentSeries ℚ)

/-- Definitional unfolding of `laurentB`. -/
theorem laurentB_def : laurentB = (seriesB : LaurentSeries ℚ) := by rfl

/-- Laurent-series embedding of `seriesDelta` in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def laurentDelta : LaurentSeries ℚ := (seriesDelta : LaurentSeries ℚ)

/-- Definitional unfolding of `laurentDelta`. -/
theorem laurentDelta_def : laurentDelta = (seriesDelta : LaurentSeries ℚ) := by rfl

/-- Negative-degree coefficients of `laurentA` vanish. -/
@[simp, grind =] theorem coeff_laurentA_neg {n : ℤ} (hn : n < 0) : laurentA.coeff n = 0 := by
  rw [laurentA_def, PowerSeries.coeff_coe, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Nonnegative-degree coefficients of `laurentA` match `polyA`. -/
@[simp, grind =] theorem coeff_laurentA_nat (n : ℕ) : laurentA.coeff n = polyA.coeff n := by
  rw [laurentA_def, LaurentSeries.coeff_coe_powerSeries, coeff_seriesA]

/-- Negative-degree coefficients of `laurentB` vanish. -/
@[simp, grind =] theorem coeff_laurentB_neg {n : ℤ} (hn : n < 0) : laurentB.coeff n = 0 := by
  rw [laurentB_def, PowerSeries.coeff_coe, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Nonnegative-degree coefficients of `laurentB` match `polyB`. -/
@[simp, grind =] theorem coeff_laurentB_nat (n : ℕ) : laurentB.coeff n = polyB.coeff n := by
  rw [laurentB_def, LaurentSeries.coeff_coe_powerSeries, coeff_seriesB]

/-- Negative-degree coefficients of `laurentDelta` vanish. -/
@[simp, grind =] theorem coeff_laurentDelta_neg {n : ℤ} (hn : n < 0) :
    laurentDelta.coeff n = 0 := by
  rw [laurentDelta_def, PowerSeries.coeff_coe, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Nonnegative-degree coefficients of `laurentDelta` match `polyDelta`. -/
@[simp, grind =] theorem coeff_laurentDelta_nat (n : ℕ) :
    laurentDelta.coeff n = polyDelta.coeff n := by
  rw [laurentDelta_def, LaurentSeries.coeff_coe_powerSeries, coeff_seriesDelta]

private lemma laurent_ne_zero_of_coeff_ne_zero {f : LaurentSeries ℚ} {k : ℤ}
    (hk : f.coeff k ≠ 0) : f ≠ 0 := fun h ↦ hk (by simp [h])

private lemma orderTop_of_powerSeries_coeff_zero {f : LaurentSeries ℚ}
    (hneg : ∀ n : ℤ, n < 0 → f.coeff n = 0) (h0 : f.coeff 0 ≠ 0) :
    f.orderTop = (0 : WithTop ℤ) ∧ f.order = 0 ∧ f.leadingCoeff = f.coeff 0 ∧ f ≠ 0 := by
  have hne : f ≠ 0 := laurent_ne_zero_of_coeff_ne_zero h0
  have hordTop : f.orderTop = (0 : WithTop ℤ) := by
    rw [← WithTop.coe_zero]
    refine HahnSeries.orderTop_eq_of_le (by simp [HahnSeries.mem_support, h0]) ?_
    intro g hg
    rw [HahnSeries.mem_support] at hg
    by_contra hlt
    exact hg (hneg g (not_le.mp hlt))
  have hord : f.order = 0 :=
    WithTop.coe_inj.mp
      ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans (hordTop.trans WithTop.coe_zero.symm))
  have hlc : f.leadingCoeff = f.coeff 0 := by rw [HahnSeries.leadingCoeff_eq, hord]
  exact ⟨hordTop, hord, hlc, hne⟩

private lemma orderTop_of_powerSeries_coeff_one {f : LaurentSeries ℚ}
    (hneg : ∀ n : ℤ, n < 1 → f.coeff n = 0) (h1 : f.coeff 1 ≠ 0) :
    f.orderTop = (1 : WithTop ℤ) ∧ f.order = 1 ∧ f.leadingCoeff = f.coeff 1 ∧ f ≠ 0 := by
  have hne : f ≠ 0 := laurent_ne_zero_of_coeff_ne_zero h1
  have hordTop : f.orderTop = (1 : WithTop ℤ) := by
    rw [← WithTop.coe_one]
    refine HahnSeries.orderTop_eq_of_le (by simp [HahnSeries.mem_support, h1]) ?_
    intro g hg
    rw [HahnSeries.mem_support] at hg
    by_contra hlt
    exact hg (hneg g (not_le.mp hlt))
  have hord : f.order = 1 :=
    WithTop.coe_inj.mp
      ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans (hordTop.trans WithTop.coe_one.symm))
  have hlc : f.leadingCoeff = f.coeff 1 := by rw [HahnSeries.leadingCoeff_eq, hord]
  exact ⟨hordTop, hord, hlc, hne⟩

/-- Explicit polynomial expansion of `laurentA` in `laurentT`. -/
theorem laurentA_eq : laurentA = laurentT ^ 3 - 3 * laurentT ^ 2 + laurentT := by
  rw [laurentA_def, seriesA_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.coe_X, ← laurentT_def]

/-- Factored form $A(t) = t (t^2 - 3 t + 1)$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentA_eq_mul : laurentA = laurentT * (laurentT ^ 2 - 3 * laurentT + 1) := by
  rw [laurentA_eq]; ring

/-- Explicit polynomial expansion of `laurentB` in `laurentT`. -/
theorem laurentB_eq :
    laurentB = 2 * laurentT ^ 3 - 6 * laurentT ^ 2 + 5 * laurentT - 1 := by
  rw [laurentB_def, seriesB_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.coe_X,
    ← laurentT_def]

/-- Explicit polynomial expansion of `laurentDelta` in `laurentT`. -/
theorem laurentDelta_eq :
    laurentDelta =
      12 * laurentT ^ 4 - 40 * laurentT ^ 3 + 33 * laurentT ^ 2 - 10 * laurentT + 1 := by
  rw [laurentDelta_def, seriesDelta_def, polyDelta_def,
    ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  simp only [PowerSeries.coe_X, ← laurentT_def]

/-- Discriminant identity `laurentDelta = laurentB ^ 2 - 4 * laurentA ^ 2`. -/
theorem laurentDelta_eq_sub : laurentDelta = laurentB ^ 2 - 4 * laurentA ^ 2 := by
  rw [laurentDelta_def, laurentB_def, laurentA_def, seriesDelta_eq_sub]
  simp only [map_sub, map_mul, map_pow, map_ofNat]

/-- Factored discriminant $\Delta(t) = (2 t - 1)(3 t - 1)(2 t^2 - 5 t + 1)$ in
$\mathbb{Q}(\!(t)\!)$. -/
theorem laurentDelta_factored :
    laurentDelta =
      (2 * laurentT - 1) * (3 * laurentT - 1) * (2 * laurentT ^ 2 - 5 * laurentT + 1) := by
  rw [laurentDelta_eq]; ring

private lemma coeff_zero_laurentA : laurentA.coeff 0 = 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_laurentA_nat, coeff_zero_polyA]

private lemma coeff_one_laurentA : laurentA.coeff 1 = 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, coeff_laurentA_nat, coeff_one_polyA]

private lemma coeff_zero_laurentB : laurentB.coeff 0 = -1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_laurentB_nat, coeff_zero_polyB]

private lemma coeff_zero_laurentDelta : laurentDelta.coeff 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_laurentDelta_nat, coeff_zero_polyDelta]

/-- Order of `laurentA` equals $1$. -/
@[simp, grind =] theorem orderTop_laurentA : laurentA.orderTop = 1 := by
  refine (orderTop_of_powerSeries_coeff_one (f := laurentA) ?_ ?_).1
  · intro n hn
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
    · exact coeff_laurentA_neg h
    · exact coeff_zero_laurentA
  · rw [coeff_one_laurentA]; norm_num

/-- Integer order of `laurentA` equals $1$. -/
@[simp, grind =] theorem order_laurentA : laurentA.order = 1 :=
  WithTop.coe_inj.mp
    ((HahnSeries.order_eq_orderTop_of_ne_zero
      (laurent_ne_zero_of_coeff_ne_zero (by rw [coeff_one_laurentA]; norm_num))).trans
      (orderTop_laurentA.trans WithTop.coe_one.symm))

/-- Leading coefficient of `laurentA` equals $1$. -/
@[simp, grind =] theorem leadingCoeff_laurentA : laurentA.leadingCoeff = 1 := by
  rw [HahnSeries.leadingCoeff_eq, order_laurentA, coeff_one_laurentA]

/-- The series `laurentA` is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentA_ne_zero : laurentA ≠ 0 :=
  laurent_ne_zero_of_coeff_ne_zero (by rw [coeff_one_laurentA]; norm_num)

/-- Order of `laurentB` equals $0$. -/
@[simp, grind =] theorem orderTop_laurentB : laurentB.orderTop = 0 :=
  (orderTop_of_powerSeries_coeff_zero (fun _ h ↦ coeff_laurentB_neg h)
    (by rw [coeff_zero_laurentB]; norm_num)).1

/-- Integer order of `laurentB` equals $0$. -/
@[simp, grind =] theorem order_laurentB : laurentB.order = 0 :=
  (orderTop_of_powerSeries_coeff_zero (fun _ h ↦ coeff_laurentB_neg h)
    (by rw [coeff_zero_laurentB]; norm_num)).2.1

/-- Leading coefficient of `laurentB` equals $-1$. -/
@[simp, grind =] theorem leadingCoeff_laurentB : laurentB.leadingCoeff = -1 := by
  rw [HahnSeries.leadingCoeff_eq, order_laurentB, coeff_zero_laurentB]

/-- The series `laurentB` is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentB_ne_zero : laurentB ≠ 0 :=
  laurent_ne_zero_of_coeff_ne_zero (by rw [coeff_zero_laurentB]; norm_num)

/-- Order of `laurentDelta` equals $0$. -/
@[simp, grind =] theorem orderTop_laurentDelta : laurentDelta.orderTop = 0 :=
  (orderTop_of_powerSeries_coeff_zero (fun _ h ↦ coeff_laurentDelta_neg h)
    (by rw [coeff_zero_laurentDelta]; norm_num)).1

/-- Integer order of `laurentDelta` equals $0$. -/
@[simp, grind =] theorem order_laurentDelta : laurentDelta.order = 0 :=
  (orderTop_of_powerSeries_coeff_zero (fun _ h ↦ coeff_laurentDelta_neg h)
    (by rw [coeff_zero_laurentDelta]; norm_num)).2.1

/-- Leading coefficient of `laurentDelta` equals $1$. -/
@[simp, grind =] theorem leadingCoeff_laurentDelta : laurentDelta.leadingCoeff = 1 := by
  rw [HahnSeries.leadingCoeff_eq, order_laurentDelta, coeff_zero_laurentDelta]

/-- The series `laurentDelta` is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentDelta_ne_zero : laurentDelta ≠ 0 :=
  laurent_ne_zero_of_coeff_ne_zero (by rw [coeff_zero_laurentDelta]; norm_num)

private lemma coeff_laurentPoly2 (a b c n : ℤ) :
    (a • laurentT ^ 2 + b • laurentT + ((c : ℤ) : LaurentSeries ℚ)).coeff n =
      ((if n = 2 then a else 0) + (if n = 1 then b else 0) + (if n = 0 then c else 0) : ℤ) := by
  have hc : ((c : ℤ) : LaurentSeries ℚ) = HahnSeries.single 0 (c : ℚ) := by
    rw [← HahnSeries.C_apply, map_intCast]
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
    laurentT_pow, laurentT_def, hc, HahnSeries.coeff_single, HahnSeries.coeff_single,
    HahnSeries.coeff_single, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h2 : n = 2 <;> by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [h2, h1, h0]

private lemma coeff_laurentPoly3 (a b c d n : ℤ) :
    (a • laurentT ^ 3 + b • laurentT ^ 2 + c • laurentT + ((d : ℤ) : LaurentSeries ℚ)).coeff n =
      ((if n = 3 then a else 0) + (if n = 2 then b else 0) +
        (if n = 1 then c else 0) + (if n = 0 then d else 0) : ℤ) := by
  have hd : ((d : ℤ) : LaurentSeries ℚ) = HahnSeries.single 0 (d : ℚ) := by
    rw [← HahnSeries.C_apply, map_intCast]
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_smul,
    HahnSeries.coeff_smul, HahnSeries.coeff_smul, laurentT_pow, laurentT_pow, laurentT_def, hd,
    HahnSeries.coeff_single, HahnSeries.coeff_single, HahnSeries.coeff_single,
    HahnSeries.coeff_single, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h3 : n = 3 <;> by_cases h2 : n = 2 <;> by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;>
    simp [h3, h2, h1, h0]

/-- The quadratic factor $t^2 - 3 t + 1$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentT_sq_sub_three_mul_add_one_ne_zero :
    laurentT ^ 2 - 3 * laurentT + 1 ≠ 0 := by
  refine laurent_ne_zero_of_coeff_ne_zero (k := 0) ?_
  have h : laurentT ^ 2 - 3 * laurentT + 1 =
      (1 : ℤ) • laurentT ^ 2 + (-3 : ℤ) • laurentT + ((1 : ℤ) : LaurentSeries ℚ) := by
    simp only [one_zsmul, neg_smul, Int.cast_one]; ring
  rw [h, coeff_laurentPoly2]; norm_num

/-- Order and leading coefficient of $t^2 - 3 t + 1$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem orderTop_laurentT_sq_sub_three_mul_add_one :
    (laurentT ^ 2 - 3 * laurentT + 1).orderTop = (0 : WithTop ℤ) ∧
      (laurentT ^ 2 - 3 * laurentT + 1).leadingCoeff = 1 := by
  have h : laurentT ^ 2 - 3 * laurentT + 1 =
      (1 : ℤ) • laurentT ^ 2 + (-3 : ℤ) • laurentT + ((1 : ℤ) : LaurentSeries ℚ) := by
    simp only [one_zsmul, neg_smul, Int.cast_one]; ring
  have h0 : (laurentT ^ 2 - 3 * laurentT + 1).coeff 0 = 1 := by
    rw [h, coeff_laurentPoly2]; norm_num
  have hres := orderTop_of_powerSeries_coeff_zero (f := laurentT ^ 2 - 3 * laurentT + 1)
    (fun n hn ↦ by rw [h, coeff_laurentPoly2]; simp [show n ≠ 2 by omega, show n ≠ 1 by omega,
      show n ≠ 0 by omega])
    (by rw [h0]; norm_num)
  exact ⟨hres.1, hres.2.2.1.trans h0⟩

/-- The factor $t^2 - 1$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentT_sq_sub_one_ne_zero : laurentT ^ 2 - 1 ≠ 0 := by
  refine laurent_ne_zero_of_coeff_ne_zero (k := 0) ?_
  have h : laurentT ^ 2 - 1 =
      (1 : ℤ) • laurentT ^ 2 + (0 : ℤ) • laurentT + ((-1 : ℤ) : LaurentSeries ℚ) := by
    simp only [one_zsmul, zero_smul, Int.cast_neg, Int.cast_one]; ring
  rw [h, coeff_laurentPoly2]; norm_num

/-- Order and leading coefficient of $t^2 - 1$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem orderTop_laurentT_sq_sub_one :
    (laurentT ^ 2 - 1).orderTop = (0 : WithTop ℤ) ∧ (laurentT ^ 2 - 1).leadingCoeff = -1 := by
  have h : laurentT ^ 2 - 1 =
      (1 : ℤ) • laurentT ^ 2 + (0 : ℤ) • laurentT + ((-1 : ℤ) : LaurentSeries ℚ) := by
    simp only [one_zsmul, zero_smul, Int.cast_neg, Int.cast_one]; ring
  have h0 : (laurentT ^ 2 - 1).coeff 0 = -1 := by
    rw [h, coeff_laurentPoly2]; norm_num
  have hres := orderTop_of_powerSeries_coeff_zero (f := laurentT ^ 2 - 1)
    (fun n hn ↦ by rw [h, coeff_laurentPoly2]; simp [show n ≠ 2 by omega, show n ≠ 1 by omega,
      show n ≠ 0 by omega])
    (by rw [h0]; norm_num)
  exact ⟨hres.1, hres.2.2.1.trans h0⟩

/-- The cubic factor $t^3 - t^2 - 4 t + 2$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentT_cubic_ne_zero : laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2 ≠ 0 := by
  refine laurent_ne_zero_of_coeff_ne_zero (k := 0) ?_
  have h : laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2 =
      (1 : ℤ) • laurentT ^ 3 + (-1 : ℤ) • laurentT ^ 2 + (-4 : ℤ) • laurentT +
        ((2 : ℤ) : LaurentSeries ℚ) := by
    simp only [one_zsmul, neg_smul, Int.cast_ofNat]; ring
  rw [h, coeff_laurentPoly3]; norm_num

/-- Order and leading coefficient of $t^3 - t^2 - 4 t + 2$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem orderTop_laurentT_cubic :
    (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2).orderTop = (0 : WithTop ℤ) ∧
      (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2).leadingCoeff = 2 := by
  have h : laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2 =
      (1 : ℤ) • laurentT ^ 3 + (-1 : ℤ) • laurentT ^ 2 + (-4 : ℤ) • laurentT +
        ((2 : ℤ) : LaurentSeries ℚ) := by
    simp only [one_zsmul, neg_smul, Int.cast_ofNat]; ring
  have h0 : (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2).coeff 0 = 2 := by
    rw [h, coeff_laurentPoly3]; norm_num
  have hres := orderTop_of_powerSeries_coeff_zero
    (f := laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2)
    (fun n hn ↦ by rw [h, coeff_laurentPoly3]; simp [show n ≠ 3 by omega, show n ≠ 2 by omega,
      show n ≠ 1 by omega, show n ≠ 0 by omega])
    (by rw [h0]; norm_num)
  exact ⟨hres.1, hres.2.2.1.trans h0⟩

/-! ### Quadratic generating series $X(t)$, square root $\sqrt{\Delta(t)}$, and Erratum 1 -/

/-- Recursive coefficient sequence of the quadratic generating power series $X(t)$. -/
noncomputable def seriesXCoeff : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    let sq (m : ℕ) (hm : m ≤ n) : ℚ :=
      ∑ i : Fin (m + 1), seriesXCoeff i.1 * seriesXCoeff (m - i.1)
    (if n = 0 then 1 else 0) + sq n le_rfl
      - (if h1 : 1 ≤ n then 3 * ((if n = 1 then 1 else 0) + sq (n - 1) (by omega)) else 0)
      + (if h2 : 2 ≤ n then (if n = 2 then 1 else 0) + sq (n - 2) (by omega) else 0)
      + 5 * seriesXCoeff n
      - (if 1 ≤ n then 6 * seriesXCoeff (n - 1) else 0)
      + (if 2 ≤ n then 2 * seriesXCoeff (n - 2) else 0)
decreasing_by all_goals omega

/-- Base coefficient `seriesXCoeff 0 = 0`. -/
@[simp, grind =] theorem seriesXCoeff_zero : seriesXCoeff 0 = 0 := by rw [seriesXCoeff.eq_1]

private lemma seriesXCoeff_succ (n : ℕ) :
    seriesXCoeff (n + 1) =
      (if n = 0 then 1 else 0)
        + (∑ i : Fin (n + 1), seriesXCoeff i.1 * seriesXCoeff (n - i.1))
        - (if 1 ≤ n then 3 * ((if n = 1 then 1 else 0) +
            ∑ i : Fin (n - 1 + 1), seriesXCoeff i.1 * seriesXCoeff (n - 1 - i.1)) else 0)
        + (if 2 ≤ n then (if n = 2 then 1 else 0) +
            ∑ i : Fin (n - 2 + 1), seriesXCoeff i.1 * seriesXCoeff (n - 2 - i.1) else 0)
        + 5 * seriesXCoeff n
        - (if 1 ≤ n then 6 * seriesXCoeff (n - 1) else 0)
        + (if 2 ≤ n then 2 * seriesXCoeff (n - 2) else 0) := by
  rw [seriesXCoeff.eq_2]
  split_ifs <;> rfl

/-- The unique quadratic power series $X(t) \in \mathbb{Q}[\![t]\!]$ satisfying
$A(t) X(t)^2 + B(t) X(t) + A(t) = 0$. -/
noncomputable def seriesX : PowerSeries ℚ := PowerSeries.mk seriesXCoeff

/-- Definitional unfolding of `seriesX`. -/
theorem seriesX_def : seriesX = PowerSeries.mk seriesXCoeff := by rfl

/-- Constant coefficient of $X(t)$ equals $0$. -/
@[simp, grind =] theorem coeff_zero_seriesX : seriesX.coeff 0 = 0 := by
  rw [seriesX_def, PowerSeries.coeff_mk, seriesXCoeff_zero]

/-- Constant coefficient `PowerSeries.constantCoeff seriesX` equals $0$. -/
@[simp, grind =] theorem constantCoeff_seriesX : PowerSeries.constantCoeff seriesX = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_seriesX]

private lemma seriesXCoeff_one : seriesXCoeff 1 = 1 := by
  rw [seriesXCoeff_succ 0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero]
  norm_num [seriesXCoeff_zero]

private lemma seriesXCoeff_two : seriesXCoeff 2 = 2 := by
  rw [seriesXCoeff_succ 1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num [seriesXCoeff_zero, seriesXCoeff_one]

private lemma seriesXCoeff_three : seriesXCoeff 3 = 6 := by
  rw [seriesXCoeff_succ 2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num [seriesXCoeff_zero, seriesXCoeff_one, seriesXCoeff_two]

private lemma seriesXCoeff_four : seriesXCoeff 4 = 21 := by
  rw [seriesXCoeff_succ 3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num [seriesXCoeff_zero, seriesXCoeff_one, seriesXCoeff_two, seriesXCoeff_three]

/-- Linear coefficient $[t^1] X(t) = 1$. -/
@[simp, grind =] theorem coeff_one_seriesX : seriesX.coeff 1 = 1 := by
  rw [seriesX_def, PowerSeries.coeff_mk, seriesXCoeff_one]

/-- Quadratic coefficient $[t^2] X(t) = 2$. -/
@[simp, grind =] theorem coeff_two_seriesX : seriesX.coeff 2 = 2 := by
  rw [seriesX_def, PowerSeries.coeff_mk, seriesXCoeff_two]

/-- Cubic coefficient $[t^3] X(t) = 6$. -/
@[simp, grind =] theorem coeff_three_seriesX : seriesX.coeff 3 = 6 := by
  rw [seriesX_def, PowerSeries.coeff_mk, seriesXCoeff_three]

/-- Quartic coefficient $[t^4] X(t) = 21$. -/
@[simp, grind =] theorem coeff_four_seriesX : seriesX.coeff 4 = 21 := by
  rw [seriesX_def, PowerSeries.coeff_mk, seriesXCoeff_four]

private noncomputable def stepSeries (Y : PowerSeries ℚ) : PowerSeries ℚ :=
  seriesA * (1 + Y ^ 2) + (seriesB + 1) * Y

private lemma stepSeries_sub_self (Y : PowerSeries ℚ) :
    stepSeries Y - Y = seriesA * Y ^ 2 + seriesB * Y + seriesA := by
  rw [stepSeries]; ring

private lemma coeff_sq_powerSeries (Y : PowerSeries ℚ) (m : ℕ) :
    (Y ^ 2).coeff m = ∑ i : Fin (m + 1), Y.coeff i.1 * Y.coeff (m - i.1) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ Y.coeff a * Y.coeff b), ← Fin.sum_univ_eq_sum_range]

private lemma coeff_zero_stepSeries (Y : PowerSeries ℚ) : (stepSeries Y).coeff 0 = 0 := by
  have hB1 : PowerSeries.constantCoeff (seriesB + 1) = 0 := by simp
  rw [stepSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_mul,
    constantCoeff_seriesA, hB1, zero_mul, zero_mul, add_zero]

private lemma coeff_succ_stepSeries (Y : PowerSeries ℚ) (n : ℕ) :
    (stepSeries Y).coeff (n + 1) =
      (if n = 0 then 1 else 0)
        + (∑ i : Fin (n + 1), Y.coeff i.1 * Y.coeff (n - i.1))
        - (if 1 ≤ n then 3 * ((if n = 1 then 1 else 0) +
            ∑ i : Fin (n - 1 + 1), Y.coeff i.1 * Y.coeff (n - 1 - i.1)) else 0)
        + (if 2 ≤ n then (if n = 2 then 1 else 0) +
            ∑ i : Fin (n - 2 + 1), Y.coeff i.1 * Y.coeff (n - 2 - i.1) else 0)
        + 5 * Y.coeff n
        - (if 1 ≤ n then 6 * Y.coeff (n - 1) else 0)
        + (if 2 ≤ n then 2 * Y.coeff (n - 2) else 0) := by
  have hstep : stepSeries Y =
      PowerSeries.X * (1 + Y ^ 2) - 3 * (PowerSeries.X ^ 2 * (1 + Y ^ 2)) +
        PowerSeries.X ^ 3 * (1 + Y ^ 2) +
        5 * (PowerSeries.X * Y) - 6 * (PowerSeries.X ^ 2 * Y) + 2 * (PowerSeries.X ^ 3 * Y) := by
    rw [stepSeries, seriesA_eq, seriesB_eq]; ring
  rw [hstep]
  simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  rcases n with _ | _ | _ | n
  · simp [coeff_sq_powerSeries]
  · simp [coeff_sq_powerSeries]
  · simp [coeff_sq_powerSeries]
  · have hcongr : ∀ {m k : ℕ}, m = k →
        (∑ i : Fin (m + 1), Y.coeff i.1 * Y.coeff (m - i.1)) =
          ∑ i : Fin (k + 1), Y.coeff i.1 * Y.coeff (k - i.1) := fun h ↦ by subst h; rfl
    rw [hcongr (show n + 3 - 1 = n + 2 by omega), hcongr (show n + 3 - 2 = n + 1 by omega)]
    simp only [show n + 3 ≠ 0 by omega, show n + 3 ≠ 1 by omega, show n + 3 ≠ 2 by omega,
      show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega,
      show 2 ≤ n + 3 + 1 by omega, show 3 ≤ n + 3 + 1 by omega,
      show n + 3 + 1 - 2 = n + 2 by omega, show n + 3 + 1 - 3 = n + 1 by omega,
      show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 2 ≠ 0 by omega, show n + 1 ≠ 0 by omega, ↓reduceIte, zero_add]
    simp only [coeff_sq_powerSeries]

/-- Quadratic equation $A(t) X(t)^2 + B(t) X(t) + A(t) = 0$ in $\mathbb{Q}[\![t]\!]$. -/
theorem seriesX_quad : seriesA * seriesX ^ 2 + seriesB * seriesX + seriesA = 0 := by
  rw [← stepSeries_sub_self, sub_eq_zero]
  ext n
  cases n with
  | zero => rw [coeff_zero_stepSeries, coeff_zero_seriesX]
  | succ d =>
    rw [coeff_succ_stepSeries, seriesX_def]
    simp only [PowerSeries.coeff_mk]
    rw [seriesXCoeff_succ]

/-- Uniqueness of the quadratic power series $X(t)$ in $\mathbb{Q}[\![t]\!]$. -/
theorem eq_seriesX_of_quad (Y : PowerSeries ℚ)
    (hY : seriesA * Y ^ 2 + seriesB * Y + seriesA = 0) : Y = seriesX := by
  have hfix : stepSeries Y = Y := by
    rw [← sub_eq_zero, stepSeries_sub_self, hY]
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [← hfix, coeff_zero_stepSeries, coeff_zero_seriesX]
    | succ d =>
      rw [← hfix, coeff_succ_stepSeries, seriesX_def, PowerSeries.coeff_mk, seriesXCoeff_succ]
      have hsub1 : d - 1 < d + 1 := by omega
      have hsub2 : d - 2 < d + 1 := by omega
      have hd : d < d + 1 := Nat.lt_succ_self d
      have hsq : ∀ m ≤ d,
          (∑ i : Fin (m + 1), Y.coeff i.1 * Y.coeff (m - i.1)) =
            ∑ i : Fin (m + 1), seriesX.coeff i.1 * seriesX.coeff (m - i.1) := by
        intro m hm
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ih i.1 (by omega), ih (m - i.1) (by omega)]
      simp only [seriesX_def, PowerSeries.coeff_mk] at ih hsq
      rw [ih d hd, ih (d - 1) hsub1, ih (d - 2) hsub2, hsq d le_rfl, hsq (d - 1) (by omega),
        hsq (d - 2) (by omega)]

/-- The series `seriesX` is nonzero in $\mathbb{Q}[\![t]\!]$. -/
theorem seriesX_ne_zero : seriesX ≠ 0 := fun h ↦ by
  have hc := congr_arg (PowerSeries.coeff 1) h
  simp at hc

/-- Power-series order of $X(t)$ equals $1$. -/
@[simp, grind =] theorem order_seriesX : seriesX.order = 1 := by
  rw [← ENat.natCast_one, PowerSeries.order_eq_nat]
  exact ⟨by simp, fun i hi ↦ by rw [Nat.lt_one_iff.mp hi, coeff_zero_seriesX]⟩

/-- Laurent-series embedding of $X(t)$ in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def laurentX : LaurentSeries ℚ := (seriesX : LaurentSeries ℚ)

/-- Definitional unfolding of `laurentX`. -/
theorem laurentX_def : laurentX = (seriesX : LaurentSeries ℚ) := by rfl

/-- Negative-degree coefficients of `laurentX` vanish. -/
@[simp, grind =] theorem coeff_laurentX_neg {n : ℤ} (hn : n < 0) : laurentX.coeff n = 0 := by
  rw [laurentX_def, PowerSeries.coeff_coe, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Nonnegative-degree coefficients of `laurentX` match `seriesX`. -/
@[simp, grind =] theorem coeff_laurentX_nat (n : ℕ) : laurentX.coeff n = seriesX.coeff n := by
  rw [laurentX_def, LaurentSeries.coeff_coe_powerSeries]

/-- Quadratic equation $A(t) X(t)^2 + B(t) X(t) + A(t) = 0$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_quad : laurentA * laurentX ^ 2 + laurentB * laurentX + laurentA = 0 := by
  rw [laurentA_def, laurentB_def, laurentX_def]
  simp only [← map_pow, ← map_mul, ← map_add, seriesX_quad, map_zero]

/-- The Laurent series $X(t)$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_ne_zero : laurentX ≠ 0 := by
  rw [laurentX_def]
  exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr seriesX_ne_zero

/-- Integer order of $X(t)$ in $\mathbb{Q}(\!(t)\!)$ equals $1$. -/
@[simp, grind =] theorem order_laurentX : laurentX.order = 1 := by
  rw [laurentX_def, PowerSeries.order_coe, order_seriesX]; rfl

/-- `WithTop ℤ`-valued order of $X(t)$ in $\mathbb{Q}(\!(t)\!)$ equals $1$. -/
@[simp, grind =] theorem orderTop_laurentX : laurentX.orderTop = 1 := by
  rw [laurentX_def, PowerSeries.orderTop_coe, order_seriesX]; rfl

/-- Leading coefficient of $X(t)$ in $\mathbb{Q}(\!(t)\!)$ equals $1$. -/
@[simp, grind =] theorem leadingCoeff_laurentX : laurentX.leadingCoeff = 1 := by
  rw [HahnSeries.leadingCoeff_eq, order_laurentX]
  simpa using coeff_laurentX_nat 1

/-- The difference $X(t) - t$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_sub_laurentT_ne_zero : laurentX - laurentT ≠ 0 := by
  refine laurent_ne_zero_of_coeff_ne_zero (k := 2) ?_
  rw [HahnSeries.coeff_sub]
  have hX2 : laurentX.coeff 2 = 2 := by simpa using coeff_laurentX_nat 2
  rw [hX2, coeff_laurentT]
  norm_num

/-- `WithTop ℤ`-valued order of $X(t) - t$ equals $2$. -/
@[simp, grind =] theorem orderTop_laurentX_sub_laurentT :
    (laurentX - laurentT).orderTop = (2 : WithTop ℤ) := by
  have h2 : (laurentX - laurentT).coeff 2 = 2 := by
    rw [HahnSeries.coeff_sub]
    have hX2 : laurentX.coeff 2 = 2 := by simpa using coeff_laurentX_nat 2
    rw [hX2, coeff_laurentT]; norm_num
  rw [show (2 : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) by simp]
  refine HahnSeries.orderTop_eq_of_le (by simp [HahnSeries.mem_support, h2]) ?_
  intro g hg
  rw [HahnSeries.mem_support] at hg
  by_contra hlt
  have hg2 : g < 2 := not_le.mp hlt
  have hzero : (laurentX - laurentT).coeff g = 0 := by
    rw [HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (show g ≤ 1 by omega) with hg1 | rfl
    · have hg0 : g < 0 ∨ g = 0 := by omega
      rcases hg0 with hneg | rfl
      · rw [coeff_laurentX_neg hneg, coeff_laurentT, ite_eq_right_iff.mpr (by omega), sub_zero]
      · have hX0 : laurentX.coeff 0 = 0 := by simpa using coeff_laurentX_nat 0
        rw [hX0, coeff_laurentT]; norm_num
    · have hX1 : laurentX.coeff 1 = 1 := by simpa using coeff_laurentX_nat 1
      rw [hX1, coeff_laurentT]; norm_num
  exact hg hzero

/-- Integer order of $X(t) - t$ equals $2$. -/
@[simp, grind =] theorem order_laurentX_sub_laurentT : (laurentX - laurentT).order = 2 :=
  WithTop.coe_inj.mp
    ((HahnSeries.order_eq_orderTop_of_ne_zero laurentX_sub_laurentT_ne_zero).trans
      (orderTop_laurentX_sub_laurentT.trans (by simp)))

/-- The factor $X(t)^2 - 1$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_sq_sub_one_ne_zero : laurentX ^ 2 - 1 ≠ 0 := by
  refine laurent_ne_zero_of_coeff_ne_zero (k := 0) ?_
  have hone : (1 : LaurentSeries ℚ).coeff 0 = 1 := by simp
  rw [HahnSeries.coeff_sub, hone]
  have h0 : (laurentX ^ 2).coeff 0 = 0 := by
    rw [laurentX_def, ← PowerSeries.coe_pow, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      LaurentSeries.coeff_coe_powerSeries, sq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_seriesX, mul_zero]
  rw [h0]; norm_num

/-- The factor $X(t) t - 1$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_mul_laurentT_sub_one_ne_zero : laurentX * laurentT - 1 ≠ 0 := by
  refine laurent_ne_zero_of_coeff_ne_zero (k := 0) ?_
  have hone : (1 : LaurentSeries ℚ).coeff 0 = 1 := by simp
  rw [HahnSeries.coeff_sub, hone, mul_comm, laurentT_def, HahnSeries.coeff_single_mul, zero_sub,
    one_mul, coeff_laurentX_neg (by omega), zero_sub]
  norm_num

/-- The factor $1 - t X(t)$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem one_sub_laurentT_mul_laurentX_ne_zero : 1 - laurentT * laurentX ≠ 0 := by
  intro h
  apply laurentX_mul_laurentT_sub_one_ne_zero
  calc laurentX * laurentT - 1 = -(1 - laurentT * laurentX) := by ring
    _ = 0 := by rw [h, neg_zero]

/-- The factor $X(t) - X(t)^{-1}$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_sub_inv_ne_zero : laurentX - laurentX⁻¹ ≠ 0 := by
  intro h
  apply laurentX_sq_sub_one_ne_zero
  calc laurentX ^ 2 - 1 = laurentX * (laurentX - laurentX⁻¹) := by
        rw [mul_sub, sq, mul_inv_cancel₀ laurentX_ne_zero]
    _ = 0 := by rw [h, mul_zero]

/-- Formal square root $\sqrt{\Delta(t)} = -(2 A(t) X(t) + B(t)) \in \mathbb{Q}[\![t]\!]$ with
constant term $1$. -/
noncomputable def seriesSqrtDelta : PowerSeries ℚ :=
  -(2 * seriesA * seriesX + seriesB)

/-- Definitional unfolding of `seriesSqrtDelta`. -/
theorem seriesSqrtDelta_def : seriesSqrtDelta = -(2 * seriesA * seriesX + seriesB) := by rfl

/-- Constant coefficient of `seriesSqrtDelta` equals $1$. -/
@[simp, grind =] theorem constantCoeff_seriesSqrtDelta :
    PowerSeries.constantCoeff seriesSqrtDelta = 1 := by
  rw [seriesSqrtDelta_def, map_neg, map_add, map_mul, map_mul, constantCoeff_seriesA,
    constantCoeff_seriesB]
  norm_num

/-- Power-series order of `seriesSqrtDelta` equals $0$. -/
@[simp, grind =] theorem order_seriesSqrtDelta : seriesSqrtDelta.order = 0 := by
  rw [← ENat.natCast_zero, PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_seriesSqrtDelta]
  norm_num

/-- Square identity `seriesSqrtDelta ^ 2 = seriesDelta` in $\mathbb{Q}[\![t]\!]$. -/
theorem seriesSqrtDelta_sq : seriesSqrtDelta ^ 2 = seriesDelta := by
  have hcomp : seriesSqrtDelta ^ 2 - (seriesB ^ 2 - 4 * seriesA ^ 2) =
      4 * seriesA * (seriesA * seriesX ^ 2 + seriesB * seriesX + seriesA) := by
    rw [seriesSqrtDelta_def]; ring
  rw [seriesDelta_eq_sub, ← sub_eq_zero, hcomp, seriesX_quad, mul_zero]

/-- Discriminant sign-flipped square root $S(t) = 2 A(t) X(t) + B(t) \in \mathbb{Q}(\!(t)\!)$. -/
noncomputable def seriesS : LaurentSeries ℚ :=
  2 * laurentA * laurentX + laurentB

/-- Definitional unfolding of `seriesS`. -/
theorem seriesS_def : seriesS = 2 * laurentA * laurentX + laurentB := by rfl

/-- Relationship $S(t) = -\sqrt{\Delta(t)}$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem seriesS_eq_neg_coe : seriesS = -(seriesSqrtDelta : LaurentSeries ℚ) := by
  rw [seriesS_def, seriesSqrtDelta_def]
  simp only [map_neg, map_add, map_mul, map_ofNat, ← laurentA_def, ← laurentX_def,
    ← laurentB_def, neg_neg]

/-- Constant coefficient of $S(t)$ equals $-1$. -/
@[simp, grind =] theorem coeff_zero_seriesS : seriesS.coeff 0 = -1 := by
  rw [seriesS_eq_neg_coe, HahnSeries.coeff_neg, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_seriesSqrtDelta]

/-- `WithTop ℤ`-valued order of $S(t)$ equals $0$. -/
@[simp, grind =] theorem orderTop_seriesS : seriesS.orderTop = 0 := by
  rw [seriesS_eq_neg_coe, HahnSeries.orderTop_neg, PowerSeries.orderTop_coe,
    order_seriesSqrtDelta]
  rfl

/-- Integer order of $S(t)$ equals $0$. -/
@[simp, grind =] theorem order_seriesS : seriesS.order = 0 := by
  rw [seriesS_eq_neg_coe, HahnSeries.order_neg, PowerSeries.order_coe, order_seriesSqrtDelta]
  rfl

/-- Leading coefficient of $S(t)$ equals $-1$. -/
@[simp, grind =] theorem leadingCoeff_seriesS : seriesS.leadingCoeff = -1 := by
  rw [HahnSeries.leadingCoeff_eq, order_seriesS, coeff_zero_seriesS]

/-- The Laurent series $S(t)$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem seriesS_ne_zero : seriesS ≠ 0 :=
  laurent_ne_zero_of_coeff_ne_zero (k := 0) (by simp)

/-- Square identity $S(t)^2 = \Delta(t)$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem seriesS_sq : seriesS ^ 2 = laurentDelta := by
  rw [seriesS_eq_neg_coe, neg_sq, ← PowerSeries.coe_pow, seriesSqrtDelta_sq, laurentDelta_def]

private lemma two_laurent_ne_zero : (2 : LaurentSeries ℚ) ≠ 0 := by
  refine laurent_ne_zero_of_coeff_ne_zero (k := 0) ?_
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℚ)) 2, HahnSeries.C_apply,
    HahnSeries.coeff_single_same]
  norm_num

private lemma coeff_two_mul_laurent (f : LaurentSeries ℚ) (n : ℤ) :
    ((2 : LaurentSeries ℚ) * f).coeff n = 2 * f.coeff n := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℚ)) 2, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

/-- Exact quadratic-formula representation of $X(t)$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_eq_quadratic_formula :
    laurentX =
      (1 - 2 * laurentT ^ 3 + 6 * laurentT ^ 2 - 5 * laurentT -
        (seriesSqrtDelta : LaurentSeries ℚ)) / (2 * laurentA) := by
  have h2A : (2 : LaurentSeries ℚ) * laurentA ≠ 0 :=
    mul_ne_zero two_laurent_ne_zero laurentA_ne_zero
  rw [eq_div_iff h2A]
  have hS : -(seriesSqrtDelta : LaurentSeries ℚ) = 2 * laurentA * laurentX + laurentB := by
    rw [← seriesS_eq_neg_coe, seriesS_def]
  calc laurentX * (2 * laurentA)
      = (2 * laurentA * laurentX + laurentB) - laurentB := by ring
    _ = -(seriesSqrtDelta : LaurentSeries ℚ) -
          (2 * laurentT ^ 3 - 6 * laurentT ^ 2 + 5 * laurentT - 1) := by rw [← hS, laurentB_eq]
    _ = 1 - 2 * laurentT ^ 3 + 6 * laurentT ^ 2 - 5 * laurentT -
          (seriesSqrtDelta : LaurentSeries ℚ) := by ring

/-- Uniqueness of the normalized formal square root of $\Delta(t)$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem eq_seriesSqrtDelta_of_sq {W : LaurentSeries ℚ} (hW_sq : W ^ 2 = laurentDelta)
    (hW0 : W.coeff 0 = 1) : W = (seriesSqrtDelta : LaurentSeries ℚ) := by
  have hdiff : (W - (seriesSqrtDelta : LaurentSeries ℚ)) *
      (W + (seriesSqrtDelta : LaurentSeries ℚ)) = 0 := by
    calc (W - (seriesSqrtDelta : LaurentSeries ℚ)) * (W + (seriesSqrtDelta : LaurentSeries ℚ))
        = W ^ 2 - (seriesSqrtDelta : LaurentSeries ℚ) ^ 2 := by ring
      _ = laurentDelta - laurentDelta := by
        rw [hW_sq, ← PowerSeries.coe_pow, seriesSqrtDelta_sq, laurentDelta_def]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hW_eq : W = -(seriesSqrtDelta : LaurentSeries ℚ) := eq_neg_of_add_eq_zero_left h2
    have hc : W.coeff 0 = -1 := by
      rw [hW_eq, ← seriesS_eq_neg_coe, coeff_zero_seriesS]
    linarith

private lemma coeff_three_mul_laurent (f : LaurentSeries ℚ) (n : ℤ) :
    ((3 : LaurentSeries ℚ) * f).coeff n = 3 * f.coeff n := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℚ)) 3, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private lemma coeff_four_mul_laurent (f : LaurentSeries ℚ) (n : ℤ) :
    ((4 : LaurentSeries ℚ) * f).coeff n = 4 * f.coeff n := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℚ)) 4, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private lemma coeff_five_mul_laurent (f : LaurentSeries ℚ) (n : ℤ) :
    ((5 : LaurentSeries ℚ) * f).coeff n = 5 * f.coeff n := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℚ)) 5, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private lemma coeff_six_mul_laurent (f : LaurentSeries ℚ) (n : ℤ) :
    ((6 : LaurentSeries ℚ) * f).coeff n = 6 * f.coeff n := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℚ)) 6, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

/-- Erratum 1 counterexample: for any formal square root $W \in \mathbb{Q}(\!(t)\!)$ satisfying
$W^2 = \Delta(t)$ and $[t^0] W = 1$, keeping the trailing $+ 5 t - 1$ in the quadratic formula
produces a Laurent series `X_lit` starting at $-\frac{1}{2} t^{-1}$ that disagrees with $X(t)$,
is not a power series, and fails the quadratic equation $A X^2 + B X + A = 0$. -/
theorem erratum_eq_X_trailing_terms (W : LaurentSeries ℚ)
    (hW_sq : W ^ 2 = laurentDelta) (hW0 : W.coeff 0 = 1) :
    let X_lit :=
      (1 - 2 * laurentT ^ 3 + 6 * laurentT ^ 2 - 5 * laurentT - W + 5 * laurentT - 1) /
        (2 * laurentA)
    X_lit.coeff (-1) = -1 / 2 ∧
      X_lit ≠ laurentX ∧
      X_lit ∉ Set.range (HahnSeries.ofPowerSeries ℤ ℚ) ∧
      laurentA * X_lit ^ 2 + laurentB * X_lit + laurentA ≠ 0 := by
  have hWeq : W = (seriesSqrtDelta : LaurentSeries ℚ) := eq_seriesSqrtDelta_of_sq hW_sq hW0
  set X_lit : LaurentSeries ℚ :=
    (1 - 2 * laurentT ^ 3 + 6 * laurentT ^ 2 - 5 * laurentT - W + 5 * laurentT - 1) /
      (2 * laurentA)
  have h2A : (2 : LaurentSeries ℚ) * laurentA ≠ 0 :=
    mul_ne_zero two_laurent_ne_zero laurentA_ne_zero
  have hmul : X_lit * (2 * laurentA) = -2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W := by
    dsimp [X_lit]
    rw [div_mul_cancel₀ _ h2A]
    ring
  have hordW : W.orderTop = (0 : WithTop ℤ) := by
    rw [hWeq, PowerSeries.orderTop_coe, order_seriesSqrtDelta]; rfl
  have hnum_coeff0 : (-2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W).coeff 0 = -1 := by
    have h3 : (laurentT ^ 3).coeff 0 = 0 := by
      rw [laurentT_pow, HahnSeries.coeff_single_of_ne (by omega)]
    have h2 : (laurentT ^ 2).coeff 0 = 0 := by
      rw [laurentT_pow, HahnSeries.coeff_single_of_ne (by omega)]
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, neg_mul, HahnSeries.coeff_neg,
      coeff_two_mul_laurent, coeff_six_mul_laurent]
    rw [h3, h2, hW0]
    norm_num
  have hnum_ne : -2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W ≠ 0 :=
    laurent_ne_zero_of_coeff_ne_zero (k := 0) (by rw [hnum_coeff0]; norm_num)
  have hnum_ord : (-2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W).orderTop = (0 : WithTop ℤ) := by
    rw [← WithTop.coe_zero]
    refine HahnSeries.orderTop_eq_of_le
      (by rw [HahnSeries.mem_support, hnum_coeff0]; norm_num) ?_
    intro g hg
    rw [HahnSeries.mem_support] at hg
    by_contra hlt
    have hg0 : g < 0 := not_le.mp hlt
    have hWneg : W.coeff g = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (by
      rw [hordW, ← WithTop.coe_zero]; exact WithTop.coe_lt_coe.mpr hg0)
    have h3g : (laurentT ^ 3).coeff g = 0 := by
      rw [laurentT_pow, HahnSeries.coeff_single_of_ne (by omega)]
    have h2g : (laurentT ^ 2).coeff g = 0 := by
      rw [laurentT_pow, HahnSeries.coeff_single_of_ne (by omega)]
    apply hg
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, neg_mul, HahnSeries.coeff_neg,
      coeff_two_mul_laurent, coeff_six_mul_laurent]
    rw [h3g, h2g, hWneg]
    norm_num
  have hnum_lc : (-2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W).leadingCoeff = -1 := by
    have hord0 : (-2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W).order = 0 :=
      WithTop.coe_inj.mp
        ((HahnSeries.order_eq_orderTop_of_ne_zero hnum_ne).trans
          (hnum_ord.trans WithTop.coe_zero.symm))
    rw [HahnSeries.leadingCoeff_eq, hord0, hnum_coeff0]
  have h2A_ord : (2 * laurentA).orderTop = (1 : WithTop ℤ) := by
    have h2ord : (2 : LaurentSeries ℚ).orderTop = (0 : WithTop ℤ) := by
      rw [show (2 : LaurentSeries ℚ) = HahnSeries.single 0 2 from rfl,
        HahnSeries.orderTop_single (by norm_num), WithTop.coe_zero]
    rw [HahnSeries.orderTop_mul, h2ord, orderTop_laurentA, zero_add]
  have h2A_lc : (2 * laurentA).leadingCoeff = 2 := by
    rw [HahnSeries.leadingCoeff_mul,
      show (2 : LaurentSeries ℚ) = HahnSeries.single 0 2 from rfl,
      HahnSeries.leadingCoeff_of_single, leadingCoeff_laurentA, mul_one]
  have hXlit_eq : X_lit = (-2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W) / (2 * laurentA) := by
    dsimp [X_lit]; ring_nf
  have hXlit_ne : X_lit ≠ 0 := by
    rw [hXlit_eq]; exact div_ne_zero hnum_ne h2A
  have hXlit_ordTop : X_lit.orderTop = (-1 : ℤ) := by
    have hval := (HahnSeries.addVal ℤ ℚ).map_div
      (x := -2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W) (y := 2 * laurentA)
    rw [HahnSeries.addVal_apply, HahnSeries.addVal_apply, HahnSeries.addVal_apply,
      ← hXlit_eq, hnum_ord, h2A_ord] at hval
    exact hval
  have hXlit_ord : X_lit.order = -1 :=
    WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hXlit_ne).trans hXlit_ordTop)
  have hXlit_coeff : X_lit.coeff (-1) = -1 / 2 := by
    rw [← hXlit_ord, ← HahnSeries.leadingCoeff_eq, hXlit_eq, HahnSeries.leadingCoeff_div,
      hnum_lc, h2A_lc]
  refine ⟨hXlit_coeff, ?_, ?_, ?_⟩
  · intro heq
    have hc : X_lit.coeff (-1) = laurentX.coeff (-1) :=
      congr_arg (fun f : LaurentSeries ℚ ↦ f.coeff (-1)) heq
    rw [hXlit_coeff, coeff_laurentX_neg (by omega)] at hc
    norm_num at hc
  · intro hmem
    have hc := (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff).mp hmem (-1) (by omega)
    rw [hXlit_coeff] at hc
    norm_num at hc
  · intro hquad
    have h1 : 4 * laurentA * (laurentA * X_lit ^ 2 + laurentB * X_lit + laurentA) = 0 := by
      rw [hquad, mul_zero]
    have h2 : 4 * laurentA * (laurentA * X_lit ^ 2 + laurentB * X_lit + laurentA) =
        (2 * laurentA * X_lit + laurentB) ^ 2 - laurentDelta := by
      rw [laurentDelta_eq_sub]; ring
    have h3 : 2 * laurentA * X_lit + laurentB = (5 * laurentT - 1) - W := by
      have hmul' : 2 * laurentA * X_lit = -2 * laurentT ^ 3 + 6 * laurentT ^ 2 - W := by
        rw [mul_comm (2 * laurentA) X_lit, hmul]
      rw [hmul', laurentB_eq]; ring
    rw [h2, h3, ← hW_sq] at h1
    have h4 : ((5 * laurentT - 1) - W) ^ 2 - W ^ 2 =
        (5 * laurentT - 1) * (5 * laurentT - 1 - 2 * W) := by ring
    rw [h4] at h1
    rcases mul_eq_zero.mp h1 with h5 | h6
    · have hc := congr_arg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h5
      rw [HahnSeries.coeff_sub, coeff_five_mul_laurent] at hc
      simp at hc
    · have hc := congr_arg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h6
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, coeff_five_mul_laurent,
        coeff_two_mul_laurent] at hc
      simp [hW0] at hc
      norm_num at hc

/-- Unconditional existence witness for the hypotheses of `erratum_eq_X_trailing_terms`. -/
theorem erratum_eq_X_trailing_terms_nonvacuous :
    ∃ W : LaurentSeries ℚ, W ^ 2 = laurentDelta ∧ W.coeff 0 = 1 :=
  ⟨(seriesSqrtDelta : LaurentSeries ℚ),
    by rw [← PowerSeries.coe_pow, seriesSqrtDelta_sq, laurentDelta_def],
    by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_seriesSqrtDelta]⟩

/-! ### Algebraic reductions for $U_j(t)$ and $V_j(t)$, $V_0$ recurrence, and Erratum 3 -/

/-- Key algebraic factorization identity
$(t^2 - 3 t + 1)(X - t)(X t - 1) = -t (t^3 - t^2 - 4 t + 2) X$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem factor_X_sub_t_mul_Xt_sub_one :
    (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) * (laurentX * laurentT - 1) =
      -laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * laurentX := by
  have hid : (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
      (laurentX * laurentT - 1) -
      (-laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * laurentX) =
      laurentA * laurentX ^ 2 + laurentB * laurentX + laurentA := by
    rw [laurentA_eq, laurentB_eq]; ring
  rw [← sub_eq_zero, hid, laurentX_quad]

/-- Quadratic-conjugate product identity $X(t) S(t) = A(t) (X(t)^2 - 1)$ in
$\mathbb{Q}(\!(t)\!)$. -/
theorem laurentX_mul_seriesS : laurentX * seriesS = laurentA * (laurentX ^ 2 - 1) := by
  rw [← sub_eq_zero]
  calc laurentX * seriesS - laurentA * (laurentX ^ 2 - 1)
      = laurentA * laurentX ^ 2 + laurentB * laurentX + laurentA := by
        rw [seriesS_def]; ring
    _ = 0 := laurentX_quad

/-- Partial-fraction series component
$U_j(t) = X(t)^{2 - j} / \big(t (t^2 - 3 t + 1)(X(t) - t)(X(t)^2 - 1)(X(t) t - 1)\big)$ in
$\mathbb{Q}(\!(t)\!)$. -/
noncomputable def seriesU (j : ℤ) : LaurentSeries ℚ :=
  laurentX ^ (2 - j) /
    (laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
      (laurentX ^ 2 - 1) * (laurentX * laurentT - 1))

/-- Definitional unfolding of `seriesU`. -/
theorem seriesU_def : seriesU = fun j : ℤ ↦
    laurentX ^ (2 - j) /
      (laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
        (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) := by rfl

/-- Evaluation of `seriesU` at index $j \in \mathbb{Z}$. -/
theorem seriesU_apply (j : ℤ) : seriesU j =
    laurentX ^ (2 - j) /
      (laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
        (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) := by rfl

/-- Partial-fraction rational component
$V_j(t) = -(X(t) t^{-j}) / \big((t^2 - 3 t + 1)(X(t) - t)(X(t) t - 1)(t^2 - 1)\big)$ in
$\mathbb{Q}(\!(t)\!)$. -/
noncomputable def seriesV (j : ℤ) : LaurentSeries ℚ :=
  -(laurentX * laurentT ^ (-j)) /
    ((laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
      (laurentX * laurentT - 1) * (laurentT ^ 2 - 1))

/-- Definitional unfolding of `seriesV`. -/
theorem seriesV_def : seriesV = fun j : ℤ ↦
    -(laurentX * laurentT ^ (-j)) /
      ((laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
        (laurentX * laurentT - 1) * (laurentT ^ 2 - 1)) := by rfl

/-- Evaluation of `seriesV` at index $j \in \mathbb{Z}$. -/
theorem seriesV_apply (j : ℤ) : seriesV j =
    -(laurentX * laurentT ^ (-j)) /
      ((laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
        (laurentX * laurentT - 1) * (laurentT ^ 2 - 1)) := by rfl

/-- Coefficient $u_{j, k} = [t^k] U_j(t)$ for $j, k \in \mathbb{Z}$. -/
noncomputable def uCoeff (j k : ℤ) : ℚ := (seriesU j).coeff k

/-- Definitional unfolding of `uCoeff`. -/
theorem uCoeff_def : uCoeff = fun j k : ℤ ↦ (seriesU j).coeff k := by rfl

/-- Evaluation of `uCoeff` at $(j, k)$. -/
theorem uCoeff_apply (j k : ℤ) : uCoeff j k = (seriesU j).coeff k := by rfl

/-- Coefficient $v_k = [t^k] V_0(t)$ for $k \in \mathbb{Z}$. -/
noncomputable def vCoeff (k : ℤ) : ℚ := (seriesV 0).coeff k

/-- Definitional unfolding of `vCoeff`. -/
theorem vCoeff_def : vCoeff = fun k : ℤ ↦ (seriesV 0).coeff k := by rfl

/-- Evaluation of `vCoeff` at $k$. -/
theorem vCoeff_apply (k : ℤ) : vCoeff k = (seriesV 0).coeff k := by rfl

/-- Shift scaling $U_j(t) = X(t)^{-j} U_0(t)$ for every $j \in \mathbb{Z}$. -/
theorem seriesU_eq_zpow_mul_zero (j : ℤ) : seriesU j = laurentX ^ (-j) * seriesU 0 := by
  rw [seriesU_apply j, seriesU_apply 0, sub_zero, show (2 : ℤ) - j = -j + 2 by ring,
    zpow_add₀ laurentX_ne_zero, mul_div_assoc, zpow_two, sq]

/-- Shift scaling $V_j(t) = t^{-j} V_0(t)$ for every $j \in \mathbb{Z}$. -/
theorem seriesV_eq_zpow_mul_zero (j : ℤ) : seriesV j = laurentT ^ (-j) * seriesV 0 := by
  rw [seriesV_apply j, seriesV_apply 0, neg_zero, zpow_zero, mul_one]; ring

/-- Simplified formula $U_0(t) = -(t^2 - 3 t + 1) / \big(t (t^3 - t^2 - 4 t + 2) S(t)\big)$. -/
theorem seriesU_zero_eq_div_seriesS :
    seriesU 0 =
      -(laurentT ^ 2 - 3 * laurentT + 1) /
        (laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * seriesS) := by
  have hden1 : laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
      (laurentX ^ 2 - 1) * (laurentX * laurentT - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero laurentT_ne_zero
      laurentT_sq_sub_three_mul_add_one_ne_zero) laurentX_sub_laurentT_ne_zero)
      laurentX_sq_sub_one_ne_zero) laurentX_mul_laurentT_sub_one_ne_zero
  have hden2 : laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * seriesS ≠ 0 :=
    mul_ne_zero (mul_ne_zero laurentT_ne_zero laurentT_cubic_ne_zero) seriesS_ne_zero
  rw [seriesU_apply 0, sub_zero, zpow_two, ← sq, div_eq_div_iff hden1 hden2]
  have hprod1 :
      laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
        (laurentX ^ 2 - 1) * (laurentX * laurentT - 1) =
      -laurentT ^ 2 * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * laurentX *
        (laurentX ^ 2 - 1) := by
    calc laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
          (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)
        = laurentT * ((laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
            (laurentX * laurentT - 1)) * (laurentX ^ 2 - 1) := by ring
      _ = laurentT * (-laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) *
            laurentX) * (laurentX ^ 2 - 1) := by rw [factor_X_sub_t_mul_Xt_sub_one]
      _ = _ := by ring
  rw [hprod1]
  calc laurentX ^ 2 * (laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * seriesS)
      = laurentX * laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) *
          (laurentX * seriesS) := by ring
    _ = laurentX * laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) *
          (laurentA * (laurentX ^ 2 - 1)) := by rw [laurentX_mul_seriesS]
    _ = -(laurentT ^ 2 - 3 * laurentT + 1) *
          (-laurentT ^ 2 * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * laurentX *
            (laurentX ^ 2 - 1)) := by
      rw [laurentA_eq_mul]; ring

/-- Purely rational form
$V_0(t) = 1 / \big(t (t^2 - 1)(t^3 - t^2 - 4 t + 2)\big)$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem seriesV_zero_eq_rational :
    seriesV 0 =
      1 / (laurentT * (laurentT ^ 2 - 1) * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2)) := by
  have hden1 : (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
      (laurentX * laurentT - 1) * (laurentT ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero laurentT_sq_sub_three_mul_add_one_ne_zero
      laurentX_sub_laurentT_ne_zero) laurentX_mul_laurentT_sub_one_ne_zero)
      laurentT_sq_sub_one_ne_zero
  have hden2 :
      laurentT * (laurentT ^ 2 - 1) * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero laurentT_ne_zero laurentT_sq_sub_one_ne_zero) laurentT_cubic_ne_zero
  rw [seriesV_apply 0, neg_zero, zpow_zero, mul_one, div_eq_div_iff hden1 hden2, one_mul]
  calc -laurentX * (laurentT * (laurentT ^ 2 - 1) *
          (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2))
      = (-laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * laurentX) *
          (laurentT ^ 2 - 1) := by ring
    _ = ((laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
          (laurentX * laurentT - 1)) * (laurentT ^ 2 - 1) := by
        rw [factor_X_sub_t_mul_Xt_sub_one]

private lemma orderTop_zpow_of_ne_zero {f : LaurentSeries ℚ} (hf : f ≠ 0) (k : ℤ) :
    (f ^ k).orderTop = (k * f.order : ℤ) ∧ (f ^ k).leadingCoeff = f.leadingCoeff ^ k := by
  have hpow (m : ℕ) : (f ^ m).orderTop = ((m : ℤ) * f.order : ℤ) ∧
      (f ^ m).leadingCoeff = f.leadingCoeff ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, HahnSeries.leadingCoeff_mul, ih.1, ih.2,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← WithTop.coe_add, ← pow_succ]
      refine ⟨congr_arg ((↑) : ℤ → WithTop ℤ) ?_, rfl⟩
      push_cast; ring
  cases k with
  | ofNat m => simpa using hpow m
  | negSucc m =>
    rw [zpow_negSucc, show (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) from rfl]
    have hinvTop : ((f ^ (m + 1))⁻¹).orderTop = -(f ^ (m + 1)).orderTop := by
      have h := (HahnSeries.addVal ℤ ℚ).map_inv (x := f ^ (m + 1))
      rwa [HahnSeries.addVal_apply, HahnSeries.addVal_apply] at h
    rw [hinvTop, (hpow (m + 1)).1, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      HahnSeries.leadingCoeff_inv, (hpow (m + 1)).2, zpow_neg, zpow_natCast]
    refine ⟨congr_arg ((↑) : ℤ → WithTop ℤ) ?_, rfl⟩
    ring

/-- Order and leading coefficient of $U_0(t)$. -/
private lemma seriesU_zero_orderTop_lc :
    (seriesU 0).orderTop = (-1 : ℤ) ∧ (seriesU 0).leadingCoeff = 1 / 2 ∧ seriesU 0 ≠ 0 := by
  have hnum_ne : -(laurentT ^ 2 - 3 * laurentT + 1) ≠ 0 :=
    neg_ne_zero.mpr laurentT_sq_sub_three_mul_add_one_ne_zero
  have hden_ne : laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * seriesS ≠ 0 :=
    mul_ne_zero (mul_ne_zero laurentT_ne_zero laurentT_cubic_ne_zero) seriesS_ne_zero
  have hne : seriesU 0 ≠ 0 := by
    rw [seriesU_zero_eq_div_seriesS]; exact div_ne_zero hnum_ne hden_ne
  have hnum_ord : (-(laurentT ^ 2 - 3 * laurentT + 1)).orderTop = (0 : WithTop ℤ) := by
    rw [HahnSeries.orderTop_neg]; exact orderTop_laurentT_sq_sub_three_mul_add_one.1
  have hnum_lc : (-(laurentT ^ 2 - 3 * laurentT + 1)).leadingCoeff = -1 := by
    rw [HahnSeries.leadingCoeff_neg, orderTop_laurentT_sq_sub_three_mul_add_one.2]
  have hden_ord :
      (laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * seriesS).orderTop =
        (1 : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, orderTop_laurentT,
      orderTop_laurentT_cubic.1, orderTop_seriesS]
    rfl
  have hden_lc :
      (laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * seriesS).leadingCoeff =
        -2 := by
    rw [HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_mul, leadingCoeff_laurentT,
      orderTop_laurentT_cubic.2, leadingCoeff_seriesS]
    norm_num
  have hord : (seriesU 0).orderTop = (-1 : ℤ) := by
    have hdiv := (HahnSeries.addVal ℤ ℚ).map_div
      (x := -(laurentT ^ 2 - 3 * laurentT + 1))
      (y := laurentT * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) * seriesS)
    rw [HahnSeries.addVal_apply, HahnSeries.addVal_apply, HahnSeries.addVal_apply,
      ← seriesU_zero_eq_div_seriesS, hnum_ord, hden_ord] at hdiv
    exact hdiv
  have hlc : (seriesU 0).leadingCoeff = 1 / 2 := by
    rw [seriesU_zero_eq_div_seriesS, HahnSeries.leadingCoeff_div, hnum_lc, hden_lc]
    norm_num
  exact ⟨hord, hlc, hne⟩

/-- The series $U_j(t)$ is nonzero for every $j \in \mathbb{Z}$. -/
theorem seriesU_ne_zero (j : ℤ) : seriesU j ≠ 0 := by
  rw [seriesU_eq_zpow_mul_zero]
  exact mul_ne_zero (zpow_ne_zero _ laurentX_ne_zero) seriesU_zero_orderTop_lc.2.2

/-- Exact `WithTop ℤ`-valued order $\mathrm{ord}\, U_j(t) = -j - 1$ for every
$j \in \mathbb{Z}$. -/
@[simp, grind =] theorem seriesU_order (j : ℤ) : (seriesU j).orderTop = (-j - 1 : ℤ) := by
  rw [seriesU_eq_zpow_mul_zero, HahnSeries.orderTop_mul,
    (orderTop_zpow_of_ne_zero laurentX_ne_zero (-j)).1, order_laurentX,
    seriesU_zero_orderTop_lc.1, ← WithTop.coe_add]
  congr 1; ring

/-- Leading coefficient of $U_j(t)$ equals $1 / 2$ for every $j \in \mathbb{Z}$. -/
@[simp, grind =] theorem leadingCoeff_seriesU (j : ℤ) : (seriesU j).leadingCoeff = 1 / 2 := by
  rw [seriesU_eq_zpow_mul_zero, HahnSeries.leadingCoeff_mul,
    (orderTop_zpow_of_ne_zero laurentX_ne_zero (-j)).2, leadingCoeff_laurentX, one_zpow,
    seriesU_zero_orderTop_lc.2.1, one_mul]

/-- Lower-order vanishing $u_{j, k} = 0$ for all $k < -j - 1$. -/
theorem uCoeff_lt {j k : ℤ} (hk : k < -j - 1) : uCoeff j k = 0 := by
  rw [uCoeff_apply]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop
    (by rw [seriesU_order]; exact WithTop.coe_lt_coe.mpr hk)

/-- Leading coefficient $u_{j, -j - 1} = 1 / 2$ for every $j \in \mathbb{Z}$. -/
@[simp, grind =] theorem uCoeff_lead (j : ℤ) : uCoeff j (-j - 1) = 1 / 2 := by
  have hord : (seriesU j).order = -j - 1 :=
    WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero (seriesU_ne_zero j)).trans
      (seriesU_order j))
  rw [uCoeff_apply, ← hord, ← HahnSeries.leadingCoeff_eq, leadingCoeff_seriesU]

/-- Order and leading coefficient of $V_0(t)$ in $\mathbb{Q}(\!(t)\!)$. -/
private lemma seriesV_zero_orderTop_lc :
    (seriesV 0).orderTop = (-1 : ℤ) ∧ (seriesV 0).leadingCoeff = -1 / 2 ∧ seriesV 0 ≠ 0 := by
  have hden_ne :
      laurentT * (laurentT ^ 2 - 1) * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero laurentT_ne_zero laurentT_sq_sub_one_ne_zero) laurentT_cubic_ne_zero
  have hne : seriesV 0 ≠ 0 := by
    rw [seriesV_zero_eq_rational]; exact div_ne_zero one_ne_zero hden_ne
  have hden_ord :
      (laurentT * (laurentT ^ 2 - 1) *
        (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2)).orderTop = (1 : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, orderTop_laurentT,
      orderTop_laurentT_sq_sub_one.1, orderTop_laurentT_cubic.1]
    rfl
  have hden_lc :
      (laurentT * (laurentT ^ 2 - 1) *
        (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2)).leadingCoeff = -2 := by
    rw [HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_mul, leadingCoeff_laurentT,
      orderTop_laurentT_sq_sub_one.2, orderTop_laurentT_cubic.2]
    norm_num
  have hord : (seriesV 0).orderTop = (-1 : ℤ) := by
    have hdiv := (HahnSeries.addVal ℤ ℚ).map_div (x := (1 : LaurentSeries ℚ))
      (y := laurentT * (laurentT ^ 2 - 1) * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2))
    rw [HahnSeries.addVal_apply, HahnSeries.addVal_apply, HahnSeries.addVal_apply,
      ← seriesV_zero_eq_rational, HahnSeries.orderTop_one, hden_ord] at hdiv
    exact hdiv
  have hlc : (seriesV 0).leadingCoeff = -1 / 2 := by
    rw [seriesV_zero_eq_rational, HahnSeries.leadingCoeff_div, HahnSeries.leadingCoeff_one,
      hden_lc]
    norm_num
  exact ⟨hord, hlc, hne⟩

/-- The series $V_0(t)$ is nonzero in $\mathbb{Q}(\!(t)\!)$. -/
theorem seriesV_zero_ne_zero : seriesV 0 ≠ 0 := seriesV_zero_orderTop_lc.2.2

/-- `WithTop ℤ`-valued order of $V_0(t)$ equals $-1$. -/
@[simp, grind =] theorem orderTop_seriesV_zero : (seriesV 0).orderTop = (-1 : ℤ) :=
  seriesV_zero_orderTop_lc.1

/-- Leading coefficient of $V_0(t)$ equals $-1 / 2$. -/
@[simp, grind =] theorem leadingCoeff_seriesV_zero : (seriesV 0).leadingCoeff = -1 / 2 :=
  seriesV_zero_orderTop_lc.2.1

/-- Lower-order vanishing $v_k = 0$ for all $k < -1$. -/
theorem vCoeff_lt_neg_one {k : ℤ} (hk : k < -1) : vCoeff k = 0 := by
  rw [vCoeff_apply]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop
    (by rw [orderTop_seriesV_zero]; exact WithTop.coe_lt_coe.mpr hk)

/-- Initial polar coefficient $v_{-1} = -1 / 2$. -/
@[simp, grind =] theorem vCoeff_neg_one : vCoeff (-1) = -1 / 2 := by
  have hord : (seriesV 0).order = -1 :=
    WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero seriesV_zero_ne_zero).trans
      orderTop_seriesV_zero)
  rw [vCoeff_apply, ← hord, ← HahnSeries.leadingCoeff_eq, leadingCoeff_seriesV_zero]

private lemma seriesV_zero_denom_identity :
    (laurentT ^ 5 - laurentT ^ 4 - 5 * laurentT ^ 3 + 3 * laurentT ^ 2 + 4 * laurentT - 2) *
      seriesV 0 = HahnSeries.single (-1 : ℤ) 1 := by
  have h23 : (laurentT ^ 2 - 1) * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) ≠ 0 :=
    mul_ne_zero laurentT_sq_sub_one_ne_zero laurentT_cubic_ne_zero
  have hpoly :
      laurentT ^ 5 - laurentT ^ 4 - 5 * laurentT ^ 3 + 3 * laurentT ^ 2 + 4 * laurentT - 2 =
        (laurentT ^ 2 - 1) * (laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2) := by ring
  have hinv : laurentT⁻¹ = HahnSeries.single (-1 : ℤ) 1 := by
    rw [laurentT_def, HahnSeries.inv_single, inv_one]
  rw [seriesV_zero_eq_rational, hpoly, mul_one_div, mul_assoc laurentT, div_eq_mul_inv,
    mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h23, one_mul, hinv]

/-- Fifth-order constant-coefficient linear recurrence satisfied by $v_k$ for all $k \ge 0$. -/
theorem vCoeff_recurrence {k : ℤ} (hk : 0 ≤ k) :
    -2 * vCoeff k + 4 * vCoeff (k - 1) + 3 * vCoeff (k - 2) - 5 * vCoeff (k - 3) -
      vCoeff (k - 4) + vCoeff (k - 5) = 0 := by
  have hc := congr_arg (fun f : LaurentSeries ℚ ↦ f.coeff k) seriesV_zero_denom_identity
  have hR : (HahnSeries.single (-1 : ℤ) (1 : ℚ)).coeff k = 0 :=
    HahnSeries.coeff_single_of_ne (by omega)
  have hmul :
      ((laurentT ^ 5 - laurentT ^ 4 - 5 * laurentT ^ 3 + 3 * laurentT ^ 2 +
          4 * laurentT - 2) * seriesV 0).coeff k =
        -2 * vCoeff k + 4 * vCoeff (k - 1) + 3 * vCoeff (k - 2) - 5 * vCoeff (k - 3) -
          vCoeff (k - 4) + vCoeff (k - 5) := by
    simp only [sub_mul, add_mul, HahnSeries.coeff_sub, HahnSeries.coeff_add, mul_assoc,
      laurentT_pow]
    simp only [coeff_five_mul_laurent, coeff_three_mul_laurent, coeff_four_mul_laurent,
      coeff_two_mul_laurent, laurentT_def, HahnSeries.coeff_single_mul, Nat.cast_ofNat, one_mul,
      ← vCoeff_apply]
    ring
  rw [hmul, hR] at hc
  exact hc

/-- Constant coefficient $v_0 = -1$. -/
@[simp, grind =] theorem vCoeff_zero : vCoeff 0 = -1 := by
  have hrec := vCoeff_recurrence (k := 0) le_rfl
  have hm1 : vCoeff (0 - 1) = -1 / 2 := by rw [zero_sub, vCoeff_neg_one]
  have hm2 : vCoeff (0 - 2) = 0 := vCoeff_lt_neg_one (by norm_num)
  have hm3 : vCoeff (0 - 3) = 0 := vCoeff_lt_neg_one (by norm_num)
  have hm4 : vCoeff (0 - 4) = 0 := vCoeff_lt_neg_one (by norm_num)
  have hm5 : vCoeff (0 - 5) = 0 := vCoeff_lt_neg_one (by norm_num)
  rw [hm1, hm2, hm3, hm4, hm5] at hrec
  linarith

/-- Erratum 3 counterexample: $v_{-1} = -1/2$, so $V_0(t)$ is not a formal power series in
$\mathbb{Q}[\![t]\!]$. -/
theorem erratum_V0_starts_at_neg_one :
    vCoeff (-1) = -1 / 2 ∧ seriesV 0 ∉ Set.range (HahnSeries.ofPowerSeries ℤ ℚ) := by
  refine ⟨vCoeff_neg_one, fun hmem ↦ ?_⟩
  have h0 := (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff).mp hmem (-1) (by omega)
  rw [← vCoeff_apply, vCoeff_neg_one] at h0
  norm_num at h0

end Papers.arxiv_2506_13375
