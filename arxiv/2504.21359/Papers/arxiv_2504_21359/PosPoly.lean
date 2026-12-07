module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Kondo, Sachiko Nakajima, Makiko
   Sasada, "Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence
   Preserving Property", arXiv:2504.21359 (v3), https://arxiv.org/abs/2504.21359v3, DOI:
   https://doi.org/10.3842/SIGMA.2025.084. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp

/-!
# Positive Real Scaling Homeomorphisms and Positive Multivariate Polynomials

This module formalizes the positive real carrier `PosReal`, the exponential-logarithmic scaling
homeomorphisms `S_ε` and `S_ε⁻¹`, and the semiring `PosPoly n` of nonzero multivariate polynomials
with nonnegative real coefficients together with positive-orthant evaluation, positive-orthant
extensionality, and min-plus tropicalization, for Kondo, Nakajima, and Sasada
(`arXiv:2504.21359v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_21359.PosReal`, `Papers.arxiv_2504_21359.tropScale`,
  `Papers.arxiv_2504_21359.tropUnscale`, `Papers.arxiv_2504_21359.tropScaleHomeomorph`,
  `Papers.arxiv_2504_21359.tropScalePairHomeomorph`
* `Papers.arxiv_2504_21359.PosPoly`, `Papers.arxiv_2504_21359.PosPoly.eval`,
  `Papers.arxiv_2504_21359.PosPoly.eq_of_eval_eq_on_pos`,
  `Papers.arxiv_2504_21359.PosPoly.trop`

## Source correspondence

* `sigma25-084.tex`:
  Section 2.1 (`S_ε`, `S_ε⁻¹`, positive-coefficient multivariate polynomials, and polynomial
  `(min, +)` tropicalization, lines 107--126).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Finset Set Topology

/-! ### 1. Positive real carrier and scaling homeomorphisms `S_ε` -/

/-- The positive half-line `ℝ₊ = {x : ℝ // 0 < x}` equipped with its subspace topology. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- Zero-temperature exponential scaling map `S_ε(x) = exp(-ε⁻¹ * x)` from `ℝ` into `(0, ∞)`. -/
def tropScale (ε x : ℝ) : ℝ := Real.exp (-ε⁻¹ * x)

/-- Inverse logarithmic scaling map `S_ε⁻¹(y) = -ε * log y`. -/
def tropUnscale (ε y : ℝ) : ℝ := -ε * Real.log y

theorem tropScale_def (ε x : ℝ) : tropScale ε x = Real.exp (-ε⁻¹ * x) := by rfl

theorem tropUnscale_def (ε y : ℝ) : tropUnscale ε y = -ε * Real.log y := by rfl

@[simp] theorem tropScale_zero_right (ε : ℝ) : tropScale ε 0 = 1 := by
  simp [tropScale_def]

@[simp] theorem tropUnscale_one_right (ε : ℝ) : tropUnscale ε 1 = 0 := by
  simp [tropUnscale_def]

/-- `tropScale ε x = exp (-ε⁻¹ * x)` is strictly positive for all `ε, x : ℝ`. -/
theorem tropScale_pos (ε x : ℝ) : 0 < tropScale ε x := Real.exp_pos _

@[simp] theorem tropUnscale_tropScale {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    tropUnscale ε (tropScale ε x) = x := by
  rw [tropUnscale_def, tropScale_def, Real.log_exp]
  field_simp

@[simp] theorem tropScale_tropUnscale {ε : ℝ} (hε : ε ≠ 0) {y : ℝ} (hy : 0 < y) :
    tropScale ε (tropUnscale ε y) = y := by
  rw [tropScale_def, tropUnscale_def]
  have hexp : -ε⁻¹ * (-ε * Real.log y) = Real.log y := by field_simp
  rw [hexp, Real.exp_log hy]

/-- `tropScale ε` is continuous on `ℝ`. -/
theorem continuous_tropScale (ε : ℝ) : Continuous (tropScale ε) := by
  rw [funext (tropScale_def ε)]
  fun_prop

/-- `tropUnscale ε` is continuous on `(0, ∞)`. -/
theorem continuousOn_tropUnscale (ε : ℝ) : ContinuousOn (tropUnscale ε) (Set.Ioi 0) := by
  rw [funext (tropUnscale_def ε)]
  exact continuousOn_const.mul (Real.continuousOn_log.mono fun _ (hx : 0 < _) ↦ hx.ne')

/-- `S_ε : ℝ ≃ₜ PosReal` bundled as a homeomorphism for `ε ≠ 0`, with inverse `y ↦ -ε * log y`. -/
def tropScaleHomeomorph {ε : ℝ} (hε : ε ≠ 0) : ℝ ≃ₜ PosReal where
  toFun x := ⟨tropScale ε x, tropScale_pos ε x⟩
  invFun y := tropUnscale ε y.1
  left_inv x := tropUnscale_tropScale hε x
  right_inv y := Subtype.ext (tropScale_tropUnscale hε y.2)
  continuous_toFun := (continuous_tropScale ε).subtype_mk _
  continuous_invFun := (continuousOn_tropUnscale ε).comp_continuous continuous_subtype_val
    fun y ↦ y.2

@[simp] theorem tropScaleHomeomorph_apply_coe {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    ((tropScaleHomeomorph hε x : PosReal) : ℝ) = tropScale ε x := by rfl

@[simp] theorem tropScaleHomeomorph_symm_apply {ε : ℝ} (hε : ε ≠ 0) (y : PosReal) :
    (tropScaleHomeomorph hε).symm y = tropUnscale ε y.1 := by rfl

/-- Two-dimensional scaling homeomorphism `S_ε × S_ε : ℝ × ℝ ≃ₜ PosReal × PosReal` for `ε ≠ 0`. -/
def tropScalePairHomeomorph {ε : ℝ} (hε : ε ≠ 0) : (ℝ × ℝ) ≃ₜ (PosReal × PosReal) :=
  (tropScaleHomeomorph hε).prodCongr (tropScaleHomeomorph hε)

@[simp] theorem tropScalePairHomeomorph_apply {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) :
    tropScalePairHomeomorph hε p = (tropScaleHomeomorph hε p.1, tropScaleHomeomorph hε p.2) := by
  rfl

@[simp] theorem tropScalePairHomeomorph_symm_apply {ε : ℝ} (hε : ε ≠ 0) (q : PosReal × PosReal) :
    (tropScalePairHomeomorph hε).symm q = (tropUnscale ε q.1.1, tropUnscale ε q.2.1) := by rfl

/-! ### 2. Positive multivariate polynomials `PosPoly n` -/

/-- Nonzero multivariate polynomials in `n` variables with nonnegative real coefficients (so every
monomial in the support has strictly positive coefficient). -/
@[ext]
structure PosPoly (n : ℕ) : Type where
  /-- Underlying multivariate polynomial over `ℝ`. -/
  toPoly : MvPolynomial (Fin n) ℝ
  /-- Every coefficient is nonnegative. -/
  coeff_nonneg : ∀ m : Fin n →₀ ℕ, 0 ≤ toPoly.coeff m
  /-- The polynomial is nonzero. -/
  ne_zero : toPoly ≠ 0

namespace PosPoly

variable {n : ℕ}

/-- The underlying polynomial map `PosPoly.toPoly` is injective. -/
theorem toPoly_injective : Function.Injective (toPoly : PosPoly n → MvPolynomial (Fin n) ℝ) :=
  fun _ _ h ↦ PosPoly.ext h

/-- The monomial support of a `PosPoly` is nonempty. -/
theorem support_nonempty (P : PosPoly n) : P.toPoly.support.Nonempty :=
  MvPolynomial.support_nonempty.mpr P.ne_zero

/-- Every monomial in `P.toPoly.support` has strictly positive real coefficient. -/
theorem coeff_pos_of_mem_support {P : PosPoly n} {m : Fin n →₀ ℕ}
    (hm : m ∈ P.toPoly.support) : 0 < P.toPoly.coeff m :=
  lt_of_le_of_ne (P.coeff_nonneg m) (MvPolynomial.mem_support_iff.mp hm).symm

/-- Constant positive polynomial `c > 0`. -/
def const {c : ℝ} (hc : 0 < c) : PosPoly n where
  toPoly := MvPolynomial.C c
  coeff_nonneg m := by
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hc.le
    · exact le_rfl
  ne_zero := MvPolynomial.C_ne_zero.mpr hc.ne'

/-- Coordinate polynomial `x_i`. -/
def X (i : Fin n) : PosPoly n where
  toPoly := MvPolynomial.X i
  coeff_nonneg m := by
    rw [MvPolynomial.coeff_X]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  ne_zero := MvPolynomial.X_ne_zero i

/-- Multiplicative unit `1` in `PosPoly n`. -/
instance instOne : One (PosPoly n) := ⟨const zero_lt_one⟩

/-- Addition of positive polynomials preserves nonnegativity and nonvanishing. -/
instance instAdd : Add (PosPoly n) where
  add P Q :=
    { toPoly := P.toPoly + Q.toPoly
      coeff_nonneg := fun m ↦ by
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
        exact add_nonneg (P.coeff_nonneg m) (Q.coeff_nonneg m)
      ne_zero := by
        obtain ⟨m, hm⟩ := P.support_nonempty
        intro h
        have hc : (P.toPoly + Q.toPoly).coeff m = 0 := by rw [h]; simp
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at hc
        linarith [P.coeff_pos_of_mem_support hm, Q.coeff_nonneg m] }

/-- Multiplication of positive polynomials preserves nonnegativity and nonvanishing. -/
instance instMul : Mul (PosPoly n) where
  mul P Q :=
    { toPoly := P.toPoly * Q.toPoly
      coeff_nonneg := fun m ↦ by
        rw [MvPolynomial.coeff_mul]
        exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (P.coeff_nonneg p.1) (Q.coeff_nonneg p.2)
      ne_zero := by
        obtain ⟨m₁, hm₁⟩ := P.support_nonempty
        obtain ⟨m₂, hm₂⟩ := Q.support_nonempty
        intro h
        have hc : (P.toPoly * Q.toPoly).coeff (m₁ + m₂) = 0 := by rw [h]; simp
        rw [MvPolynomial.coeff_mul] at hc
        have hmem : (m₁, m₂) ∈ Finset.antidiagonal (m₁ + m₂) :=
          Finset.mem_antidiagonal.mpr rfl
        have hle : P.toPoly.coeff m₁ * Q.toPoly.coeff m₂ ≤
            ∑ p ∈ Finset.antidiagonal (m₁ + m₂), P.toPoly.coeff p.1 * Q.toPoly.coeff p.2 :=
          Finset.single_le_sum
            (f := fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) ↦ P.toPoly.coeff p.1 * Q.toPoly.coeff p.2)
            (fun p _ ↦ mul_nonneg (P.coeff_nonneg p.1) (Q.coeff_nonneg p.2))
            hmem
        linarith [mul_pos (P.coeff_pos_of_mem_support hm₁) (Q.coeff_pos_of_mem_support hm₂)] }

@[simp] theorem toPoly_const {c : ℝ} (hc : 0 < c) :
    (const hc : PosPoly n).toPoly = MvPolynomial.C c := by rfl

@[simp] theorem toPoly_X (i : Fin n) : (X i : PosPoly n).toPoly = MvPolynomial.X i := by rfl

@[simp] theorem toPoly_one : (1 : PosPoly n).toPoly = 1 := by
  change (const zero_lt_one : PosPoly n).toPoly = 1
  simp

@[simp] theorem toPoly_add (P Q : PosPoly n) : (P + Q).toPoly = P.toPoly + Q.toPoly := by rfl

@[simp] theorem toPoly_mul (P Q : PosPoly n) : (P * Q).toPoly = P.toPoly * Q.toPoly := by rfl

/-- Additive commutative semigroup structure on `PosPoly n`. -/
instance instAddCommSemigroup : AddCommSemigroup (PosPoly n) where
  add_assoc P Q R := toPoly_injective (add_assoc P.toPoly Q.toPoly R.toPoly)
  add_comm P Q := toPoly_injective (add_comm P.toPoly Q.toPoly)

/-- Multiplicative commutative monoid structure on `PosPoly n`. -/
instance instCommMonoid : CommMonoid (PosPoly n) where
  mul_assoc P Q R := toPoly_injective (mul_assoc P.toPoly Q.toPoly R.toPoly)
  one_mul P := toPoly_injective (by rw [toPoly_mul, toPoly_one, one_mul])
  mul_one P := toPoly_injective (by rw [toPoly_mul, toPoly_one, mul_one])
  mul_comm P Q := toPoly_injective (mul_comm P.toPoly Q.toPoly)

/-- Distributivity of multiplication over addition on `PosPoly n`. -/
instance instDistrib : Distrib (PosPoly n) where
  left_distrib P Q R := toPoly_injective (left_distrib P.toPoly Q.toPoly R.toPoly)
  right_distrib P Q R := toPoly_injective (right_distrib P.toPoly Q.toPoly R.toPoly)

@[simp] theorem toPoly_pow (P : PosPoly n) (k : ℕ) : (P ^ k).toPoly = P.toPoly ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, toPoly_mul, ih]

/-- The support of a positive constant polynomial is `{0}`. -/
theorem support_const {c : ℝ} (hc : 0 < c) :
    (const hc : PosPoly n).toPoly.support = {0} := by
  ext m
  simp only [toPoly_const, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C,
    Finset.mem_singleton, ne_eq]
  constructor
  · intro h
    by_contra hne
    exact h (ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hne)
  · rintro rfl
    simp [hc.ne']

/-- The support of the coordinate polynomial `X i` is `{Finsupp.single i 1}`. -/
theorem support_X (i : Fin n) :
    (X i : PosPoly n).toPoly.support = {Finsupp.single i 1} := by
  rw [toPoly_X]
  exact MvPolynomial.support_X

/-- Because all coefficients are nonnegative, addition of positive polynomials takes the union of
monomial supports. -/
theorem support_add (P Q : PosPoly n) :
    (P + Q).toPoly.support = P.toPoly.support ∪ Q.toPoly.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, toPoly_add, AddMonoidAlgebra.coeff_add,
    Finsupp.coe_add, Pi.add_apply, Finset.mem_union, ne_eq]
  have hp := P.coeff_nonneg m
  have hq := Q.coeff_nonneg m
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    exact h (by rw [hnot.1, hnot.2, add_zero])
  · rintro (hp0 | hq0)
    · linarith [lt_of_le_of_ne hp (Ne.symm hp0)]
    · linarith [lt_of_le_of_ne hq (Ne.symm hq0)]

/-- Because all coefficients are nonnegative, multiplication of positive polynomials takes the
Minkowski sum of monomial supports. -/
theorem support_mul (P Q : PosPoly n) :
    (P * Q).toPoly.support = Finset.image₂ (· + ·) P.toPoly.support Q.toPoly.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, toPoly_mul, MvPolynomial.coeff_mul, Finset.mem_image₂,
    ne_eq]
  constructor
  · intro hsum
    by_contra hnot
    apply hsum
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : P.toPoly.coeff a = 0
    · simp [ha]
    · have hb : Q.toPoly.coeff b = 0 := by
        by_contra hb0
        exact hnot ⟨a, ha, b, hb0, hab⟩
      simp [hb]
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hpos : 0 < P.toPoly.coeff a * Q.toPoly.coeff b :=
      mul_pos (lt_of_le_of_ne (P.coeff_nonneg a) (Ne.symm ha))
        (lt_of_le_of_ne (Q.coeff_nonneg b) (Ne.symm hb))
    have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.mpr rfl
    have hle : P.toPoly.coeff a * Q.toPoly.coeff b ≤
        ∑ p ∈ Finset.antidiagonal (a + b), P.toPoly.coeff p.1 * Q.toPoly.coeff p.2 :=
      Finset.single_le_sum
        (f := fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) ↦ P.toPoly.coeff p.1 * Q.toPoly.coeff p.2)
        (fun p _ ↦ mul_nonneg (P.coeff_nonneg p.1) (Q.coeff_nonneg p.2))
        hmem
    linarith

/-- Evaluation of a positive polynomial at `x : Fin n → ℝ`. -/
def eval (P : PosPoly n) (x : Fin n → ℝ) : ℝ := MvPolynomial.eval x P.toPoly

theorem eval_def (P : PosPoly n) (x : Fin n → ℝ) : P.eval x = MvPolynomial.eval x P.toPoly := by
  rfl

@[simp] theorem eval_const {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    (const hc : PosPoly n).eval x = c := by
  rw [eval_def, toPoly_const, MvPolynomial.eval_C]

@[simp] theorem eval_X (i : Fin n) (x : Fin n → ℝ) :
    (X i : PosPoly n).eval x = x i := by
  rw [eval_def, toPoly_X, MvPolynomial.eval_X]

@[simp] theorem eval_one (x : Fin n → ℝ) : (1 : PosPoly n).eval x = 1 :=
  eval_const zero_lt_one x

@[simp] theorem eval_add (P Q : PosPoly n) (x : Fin n → ℝ) :
    (P + Q).eval x = P.eval x + Q.eval x := by
  rw [eval_def, toPoly_add, MvPolynomial.eval_add, eval_def, eval_def]

@[simp] theorem eval_mul (P Q : PosPoly n) (x : Fin n → ℝ) :
    (P * Q).eval x = P.eval x * Q.eval x := by
  rw [eval_def, toPoly_mul, MvPolynomial.eval_mul, eval_def, eval_def]

@[simp] theorem eval_pow (P : PosPoly n) (k : ℕ) (x : Fin n → ℝ) :
    (P ^ k).eval x = P.eval x ^ k := by
  rw [eval_def, toPoly_pow, MvPolynomial.eval_pow, eval_def]

/-- Every `PosPoly` takes strictly positive values on the positive orthant `ℝ₊ⁿ`. -/
theorem eval_pos (P : PosPoly n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : 0 < P.eval x := by
  rw [eval_def, MvPolynomial.eval_eq']
  obtain ⟨m₀, hm₀⟩ := P.support_nonempty
  have hterm : 0 < P.toPoly.coeff m₀ * ∏ i, x i ^ m₀ i :=
    mul_pos (P.coeff_pos_of_mem_support hm₀) (Finset.prod_pos fun i _ ↦ pow_pos (hx i) _)
  have hle : P.toPoly.coeff m₀ * ∏ i, x i ^ m₀ i ≤
      ∑ m ∈ P.toPoly.support, P.toPoly.coeff m * ∏ i, x i ^ m i :=
    Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (P.coeff_nonneg m)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i).le _))
      hm₀
  linarith

/-- Polynomial evaluation `P.eval : (Fin n → ℝ) → ℝ` is continuous. -/
theorem continuous_eval (P : PosPoly n) : Continuous P.eval := by
  have heq : P.eval =
      fun x : Fin n → ℝ ↦ ∑ m ∈ P.toPoly.support, P.toPoly.coeff m * ∏ i, x i ^ m i :=
    funext fun x ↦ by rw [eval_def, MvPolynomial.eval_eq']
  rw [heq]
  fun_prop

private theorem mvPolynomial_eq_zero_of_eval_eq_zero_pos :
    ∀ {m : ℕ} (R : MvPolynomial (Fin m) ℝ),
      (∀ x : Fin m → ℝ, (∀ i, 0 < x i) → MvPolynomial.eval x R = 0) → R = 0
  | 0, R, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 ↦ Fin.elim0 i) R = 0 :=
      h _ fun i ↦ Fin.elim0 i
    have hR : R = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 ↦ Fin.elim0 i) R) := by
      ext d
      have hd : d = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
      subst hd
      simp only [MvPolynomial.coeff_C, reduceIte, MvPolynomial.eval_eq']
      by_cases hsupp : (0 : Fin 0 →₀ ℕ) ∈ R.support
      · have hsub : R.support = {0} :=
          Finset.Subset.antisymm
            (fun x _ ↦ Finset.mem_singleton.mpr (Finsupp.ext fun i ↦ Fin.elim0 i))
            (Finset.singleton_subset_iff.mpr hsupp)
        simp [hsub]
      · have hzero : R.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp hsupp
        have hempty : R.support = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            have hx0 : x = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
            exact hsupp (hx0 ▸ hx)
        simp [hzero, hempty]
    rw [hR, h0, map_zero]
  | m + 1, R, h => by
    set P : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m R
    have hP : P = 0 := by
      by_contra hne
      have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      obtain ⟨x, hx_pos, hx_ne⟩ :
          ∃ x : Fin m → ℝ, (∀ i, 0 < x i) ∧ MvPolynomial.eval x P.leadingCoeff ≠ 0 := by
        by_contra hnot
        push Not at hnot
        exact hlc (mvPolynomial_eq_zero_of_eval_eq_zero_pos P.leadingCoeff hnot)
      set Q : Polynomial ℝ := P.map (MvPolynomial.eval x)
      have hQ_ne : Q ≠ 0 := by
        intro hq0
        apply hx_ne
        have hc : Q.coeff P.natDegree = 0 := by rw [hq0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map] at hc
        exact hc
      have hQ_roots : Set.Ioi (0 : ℝ) ⊆ Q.roots.toFinset := by
        intro t (ht : 0 < t)
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne,
          Polynomial.IsRoot.def]
        dsimp only [Q, P]
        rw [← MvPolynomial.eval_eq_eval_mv_eval' x t R]
        exact h (Fin.cons t x) (Fin.cases ht hx_pos)
      exact (Set.Ioi_infinite (0 : ℝ)) (Q.roots.toFinset.finite_toSet.subset hQ_roots)
    exact (MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [P] using hP)

/-- Positive-orthant extensionality: two positive polynomials agreeing on `ℝ₊ⁿ` are equal. -/
theorem eq_of_eval_eq_on_pos {P Q : PosPoly n}
    (h : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → P.eval x = Q.eval x) : P = Q := by
  apply toPoly_injective
  rw [← sub_eq_zero]
  refine mvPolynomial_eq_zero_of_eval_eq_zero_pos (P.toPoly - Q.toPoly) fun x hx ↦ ?_
  rw [map_sub, ← eval_def, ← eval_def]
  exact sub_eq_zero.mpr (h x hx)

/-- Canonical min-plus tropicalization `P_⋆(x) = min_{m ∈ supp(P)} ∑ i, m_i x_i`. -/
def trop (P : PosPoly n) (x : Fin n → ℝ) : ℝ :=
  P.toPoly.support.inf' P.support_nonempty fun m ↦ ∑ i, (m i : ℝ) * x i

theorem trop_def (P : PosPoly n) (x : Fin n → ℝ) :
    P.trop x = P.toPoly.support.inf' P.support_nonempty fun m ↦ ∑ i, (m i : ℝ) * x i := by rfl

@[simp] theorem trop_const {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    (const hc : PosPoly n).trop x = 0 := by
  rw [trop_def]
  simp only [support_const hc, Finset.inf'_singleton]
  simp

@[simp] theorem trop_X (i : Fin n) (x : Fin n → ℝ) :
    (X i : PosPoly n).trop x = x i := by
  rw [trop_def]
  simp only [support_X, Finset.inf'_singleton]
  simp [Finsupp.single_apply]

@[simp] theorem trop_one (x : Fin n → ℝ) : (1 : PosPoly n).trop x = 0 :=
  trop_const zero_lt_one x

@[simp] theorem trop_add (P Q : PosPoly n) (x : Fin n → ℝ) :
    (P + Q).trop x = min (P.trop x) (Q.trop x) := by
  rw [trop_def, trop_def, trop_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm, hm_eq⟩ :=
      Finset.exists_mem_eq_inf' P.support_nonempty fun m ↦ ∑ i, (m i : ℝ) * x i
    obtain ⟨k, hk, hk_eq⟩ :=
      Finset.exists_mem_eq_inf' Q.support_nonempty fun m ↦ ∑ i, (m i : ℝ) * x i
    rcases le_total
        (P.toPoly.support.inf' P.support_nonempty fun m ↦ ∑ i, (m i : ℝ) * x i)
        (Q.toPoly.support.inf' Q.support_nonempty fun m ↦ ∑ i, (m i : ℝ) * x i) with hle | hle
    · rw [min_eq_left hle]
      exact (Finset.inf'_le (fun m' : Fin n →₀ ℕ ↦ ∑ i, (m' i : ℝ) * x i)
        (support_add P Q ▸ Finset.mem_union_left Q.toPoly.support hm)).trans_eq hm_eq.symm
    · rw [min_eq_right hle]
      exact (Finset.inf'_le (fun m' : Fin n →₀ ℕ ↦ ∑ i, (m' i : ℝ) * x i)
        (support_add P Q ▸ Finset.mem_union_right P.toPoly.support hk)).trans_eq hk_eq.symm
  · refine Finset.le_inf' _ _ fun m hm ↦ ?_
    rw [support_add, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact min_le_of_left_le (Finset.inf'_le _ hm)
    · exact min_le_of_right_le (Finset.inf'_le _ hm)

@[simp] theorem trop_mul (P Q : PosPoly n) (x : Fin n → ℝ) :
    (P * Q).trop x = P.trop x + Q.trop x := by
  simp only [trop_def, support_mul]
  have hlin : ∀ a b : Fin n →₀ ℕ,
      (∑ i, ((a + b) i : ℝ) * x i) =
        (∑ i, (a i : ℝ) * x i) + (∑ i, (b i : ℝ) * x i) := fun a b ↦ by
    simp_rw [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hPa⟩ := Finset.exists_mem_eq_inf' P.support_nonempty
      fun m ↦ ∑ i, (m i : ℝ) * x i
    obtain ⟨b, hb, hQb⟩ := Finset.exists_mem_eq_inf' Q.support_nonempty
      fun m ↦ ∑ i, (m i : ℝ) * x i
    calc (Finset.image₂ (· + ·) P.toPoly.support Q.toPoly.support).inf'
          (P.support_nonempty.image₂ Q.support_nonempty) (fun m ↦ ∑ i, (m i : ℝ) * x i)
        ≤ ∑ i, ((a + b) i : ℝ) * x i :=
          Finset.inf'_le _ (Finset.mem_image₂_of_mem ha hb)
      _ = P.trop x + Q.trop x := by rw [hlin, ← hPa, ← hQb, trop_def, trop_def]
  · refine Finset.le_inf' _ _ fun m hm ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hm
    rw [hlin]
    exact add_le_add (Finset.inf'_le _ ha) (Finset.inf'_le _ hb)

@[simp] theorem trop_pow (P : PosPoly n) (k : ℕ) (x : Fin n → ℝ) :
    (P ^ k).trop x = (k : ℝ) * P.trop x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, trop_mul, ih, Nat.cast_succ]; ring

/-- The min-plus tropicalization `P.trop : (Fin n → ℝ) → ℝ` is continuous. -/
theorem continuous_trop (P : PosPoly n) : Continuous P.trop := by
  classical
  have hsupp : ∀ (s : Finset (Fin n →₀ ℕ)) (hs : s.Nonempty),
      Continuous fun x : Fin n → ℝ ↦ s.inf' hs fun m ↦ ∑ i, (m i : ℝ) * x i := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · have hsing : (insert a (∅ : Finset (Fin n →₀ ℕ)) : Finset (Fin n →₀ ℕ)) = {a} := rfl
        simp_rw [hsing, Finset.inf'_singleton]
        fun_prop
      · simp_rw [Finset.inf'_insert hs']
        exact Continuous.min (by fun_prop) (ih hs')
  exact hsupp P.toPoly.support P.support_nonempty

end PosPoly

end Papers.arxiv_2504_21359
