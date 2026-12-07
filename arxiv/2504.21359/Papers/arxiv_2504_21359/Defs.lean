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

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2504_21359.PosPoly

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.LinearCombination

/-!
# Subtraction-Free Rational Semifield, Parametrized Yang--Baxter Families, and IP Definitions

This module builds on `PosPoly` to define the subtraction-free rational function semifield
`PosRatFunc n` (`ℝ₊(x₁, …, xₙ)`), its min-plus and max-plus ultra-discretizations and tropical
semiring homomorphism, parametrized and reversible Yang--Baxter families, Yang--Baxter
equivalence, the independence preserving (IP) property, and ultra-discretization of probability
distributions, for Kondo, Nakajima, and Sasada (`arXiv:2504.21359v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_21359.PosRatFunc`, `Papers.arxiv_2504_21359.PosRatFunc.eval`,
  `Papers.arxiv_2504_21359.PosRatFunc.evalPos`, `Papers.arxiv_2504_21359.PosRatFunc.trop`,
  `Papers.arxiv_2504_21359.PosRatFunc.tropHom`, `Papers.arxiv_2504_21359.PosRatFunc.tropMax`
* `Papers.arxiv_2504_21359.IsParamYangBaxter`, `Papers.arxiv_2504_21359.IsReversibleParam`,
  `Papers.arxiv_2504_21359.IsReversibleYangBaxter`, `Papers.arxiv_2504_21359.IsYBEquiv`
* `Papers.arxiv_2504_21359.IsNonDirac`, `Papers.arxiv_2504_21359.HasIPProperty`,
  `Papers.arxiv_2504_21359.posRealProbOfMeasure`,
  `Papers.arxiv_2504_21359.IsUltraDiscretizationDist`

## Source correspondence

* `sigma25-084.tex`:
  Section 1.1 (`\label{eq:YB}` and IP property, lines 76--83),
  Section 2.1 (`ℝ₊(x₁,…,xₙ)`, `f_⋆`, parametrized and reversible Yang--Baxter families,
  lines 116--211),
  Section 2.2 (YB equivalence, lines 271--276),
  Section 3.1 (Definition 3.1 of ultra-discretization of probability distributions, lines 443--445).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 1. Subtraction-free rational functions `PosRatFunc n` (`ℝ₊(x₁, …, xₙ)`) -/

/-- Cross-multiplication equivalence relation on pairs of positive polynomials. -/
abbrev posRatSetoid (n : ℕ) : Setoid (PosPoly n × PosPoly n) where
  r p q := p.1 * q.2 = q.1 * p.2
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {p q r} hpq hqr ↦ by
        apply PosPoly.toPoly_injective
        have h1 : p.1.toPoly * q.2.toPoly = q.1.toPoly * p.2.toPoly := by
          simpa only [PosPoly.toPoly_mul] using congrArg PosPoly.toPoly hpq
        have h2 : q.1.toPoly * r.2.toPoly = r.1.toPoly * q.2.toPoly := by
          simpa only [PosPoly.toPoly_mul] using congrArg PosPoly.toPoly hqr
        have hmul : (p.1.toPoly * r.2.toPoly) * q.2.toPoly =
            (r.1.toPoly * p.2.toPoly) * q.2.toPoly := by
          calc (p.1.toPoly * r.2.toPoly) * q.2.toPoly
              = (p.1.toPoly * q.2.toPoly) * r.2.toPoly := by ring
            _ = (q.1.toPoly * p.2.toPoly) * r.2.toPoly := by rw [h1]
            _ = (q.1.toPoly * r.2.toPoly) * p.2.toPoly := by ring
            _ = (r.1.toPoly * q.2.toPoly) * p.2.toPoly := by rw [h2]
            _ = (r.1.toPoly * p.2.toPoly) * q.2.toPoly := by ring
        exact mul_right_cancel₀ q.2.ne_zero hmul }

/-- The semifield `ℝ₊(x₁, …, xₙ)` of subtraction-free rational functions `P / Q` where `P, Q`
are nonzero multivariate polynomials with nonnegative coefficients. -/
abbrev PosRatFunc (n : ℕ) : Type := Quotient (posRatSetoid n)

namespace PosRatFunc

variable {n : ℕ}

/-- Quotient constructor `P / Q` in `PosRatFunc n`. -/
def mk (P Q : PosPoly n) : PosRatFunc n := Quotient.mk (posRatSetoid n) (P, Q)

theorem mk_eq_quotient (P Q : PosPoly n) :
    Quotient.mk (posRatSetoid n) (P, Q) = mk P Q := by rfl

theorem mk_eq_iff (P₁ Q₁ P₂ Q₂ : PosPoly n) :
    mk P₁ Q₁ = mk P₂ Q₂ ↔ P₁ * Q₂ = P₂ * Q₁ := by
  exact Quotient.eq (r := posRatSetoid n)

/-- Positive constant subtraction-free rational function `c > 0`. -/
def const {c : ℝ} (hc : 0 < c) : PosRatFunc n := mk (PosPoly.const hc) 1

/-- Coordinate rational function `x_i`. -/
def X (i : Fin n) : PosRatFunc n := mk (PosPoly.X i) 1

/-- Multiplicative unit `1 = 1 / 1` in `PosRatFunc n`. -/
instance instOne : One (PosRatFunc n) := ⟨mk 1 1⟩

/-- Addition of subtraction-free rational functions `(P₁ / Q₁) + (P₂ / Q₂)`. -/
instance instAdd : Add (PosRatFunc n) where
  add := Quotient.lift₂
    (fun p q ↦ mk (p.1 * q.2 + q.1 * p.2) (p.2 * q.2))
    fun p₁ q₁ p₂ q₂ (hp : p₁.1 * p₂.2 = p₂.1 * p₁.2) (hq : q₁.1 * q₂.2 = q₂.1 * q₁.2) ↦ by
      rw [mk_eq_iff]
      apply PosPoly.toPoly_injective
      have hp' : p₁.1.toPoly * p₂.2.toPoly = p₂.1.toPoly * p₁.2.toPoly := by
        simpa only [PosPoly.toPoly_mul] using congrArg PosPoly.toPoly hp
      have hq' : q₁.1.toPoly * q₂.2.toPoly = q₂.1.toPoly * q₁.2.toPoly := by
        simpa only [PosPoly.toPoly_mul] using congrArg PosPoly.toPoly hq
      simp only [PosPoly.toPoly_add, PosPoly.toPoly_mul]
      linear_combination q₁.2.toPoly * q₂.2.toPoly * hp' + p₁.2.toPoly * p₂.2.toPoly * hq'

/-- Multiplication of subtraction-free rational functions `(P₁ / Q₁) * (P₂ / Q₂)`. -/
instance instMul : Mul (PosRatFunc n) where
  mul := Quotient.lift₂
    (fun p q ↦ mk (p.1 * q.1) (p.2 * q.2))
    fun p₁ q₁ p₂ q₂ (hp : p₁.1 * p₂.2 = p₂.1 * p₁.2) (hq : q₁.1 * q₂.2 = q₂.1 * q₁.2) ↦ by
      rw [mk_eq_iff]
      apply PosPoly.toPoly_injective
      have hp' : p₁.1.toPoly * p₂.2.toPoly = p₂.1.toPoly * p₁.2.toPoly := by
        simpa only [PosPoly.toPoly_mul] using congrArg PosPoly.toPoly hp
      have hq' : q₁.1.toPoly * q₂.2.toPoly = q₂.1.toPoly * q₁.2.toPoly := by
        simpa only [PosPoly.toPoly_mul] using congrArg PosPoly.toPoly hq
      simp only [PosPoly.toPoly_mul]
      linear_combination (q₁.1.toPoly * q₂.2.toPoly) * hp' + (p₂.1.toPoly * p₁.2.toPoly) * hq'

/-- Multiplicative inversion `(P / Q)⁻¹ = Q / P` in `PosRatFunc n`. -/
instance instInv : Inv (PosRatFunc n) where
  inv := Quotient.lift (fun p ↦ mk p.2 p.1)
    fun p₁ p₂ (hp : p₁.1 * p₂.2 = p₂.1 * p₁.2) ↦ by
      rw [mk_eq_iff, mul_comm p₂.2, mul_comm p₁.2]
      exact hp.symm

/-- Division `f / g = f * g⁻¹` in `PosRatFunc n`. -/
instance instDiv : Div (PosRatFunc n) where
  div f g := f * g⁻¹

@[simp] theorem mk_add_mk (P₁ Q₁ P₂ Q₂ : PosPoly n) :
    mk P₁ Q₁ + mk P₂ Q₂ = mk (P₁ * Q₂ + P₂ * Q₁) (Q₁ * Q₂) := by rfl

@[simp] theorem mk_mul_mk (P₁ Q₁ P₂ Q₂ : PosPoly n) :
    mk P₁ Q₁ * mk P₂ Q₂ = mk (P₁ * P₂) (Q₁ * Q₂) := by rfl

@[simp] theorem inv_mk (P Q : PosPoly n) : (mk P Q)⁻¹ = mk Q P := by rfl

@[simp] theorem mk_div_mk (P₁ Q₁ P₂ Q₂ : PosPoly n) :
    mk P₁ Q₁ / mk P₂ Q₂ = mk (P₁ * Q₂) (Q₁ * P₂) := by rfl

/-- Definitional unfolding `f / g = f * g⁻¹` in `PosRatFunc n`. -/
theorem div_eq_mul_inv (f g : PosRatFunc n) : f / g = f * g⁻¹ := by rfl

theorem one_def : (1 : PosRatFunc n) = mk 1 1 := by rfl

/-- Additive commutative semigroup structure on `PosRatFunc n`. -/
instance instAddCommSemigroup : AddCommSemigroup (PosRatFunc n) where
  add_assoc f g h := Quotient.inductionOn₃ f g h fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨p₃, q₃⟩ ↦ by
    simp only [mk_eq_quotient, mk_add_mk, mk_eq_iff]
    apply PosPoly.toPoly_injective
    simp only [PosPoly.toPoly_add, PosPoly.toPoly_mul]
    ring
  add_comm f g := Quotient.inductionOn₂ f g fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ by
    simp only [mk_eq_quotient, mk_add_mk]
    rw [add_comm (p₁ * q₂), mul_comm q₁ q₂]

/-- Multiplicative commutative monoid structure on `PosRatFunc n`. -/
instance instCommMonoid : CommMonoid (PosRatFunc n) where
  mul_assoc f g h := Quotient.inductionOn₃ f g h fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨p₃, q₃⟩ ↦ by
    simp only [mk_eq_quotient, mk_mul_mk, mul_assoc p₁, mul_assoc q₁]
  one_mul f := Quotient.inductionOn f fun ⟨p, q⟩ ↦ by
    simp only [mk_eq_quotient, one_def, mk_mul_mk, one_mul]
  mul_one f := Quotient.inductionOn f fun ⟨p, q⟩ ↦ by
    simp only [mk_eq_quotient, one_def, mk_mul_mk, mul_one]
  mul_comm f g := Quotient.inductionOn₂ f g fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ by
    simp only [mk_eq_quotient, mk_mul_mk, mul_comm p₁, mul_comm q₁]

/-- Distributivity of multiplication over addition on `PosRatFunc n`. -/
instance instDistrib : Distrib (PosRatFunc n) where
  left_distrib f g h := Quotient.inductionOn₃ f g h fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨p₃, q₃⟩ ↦ by
    simp only [mk_eq_quotient, mk_add_mk, mk_mul_mk, mk_eq_iff]
    apply PosPoly.toPoly_injective
    simp only [PosPoly.toPoly_add, PosPoly.toPoly_mul]
    ring
  right_distrib f g h := Quotient.inductionOn₃ f g h fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨p₃, q₃⟩ ↦ by
    simp only [mk_eq_quotient, mk_add_mk, mk_mul_mk, mk_eq_iff]
    apply PosPoly.toPoly_injective
    simp only [PosPoly.toPoly_add, PosPoly.toPoly_mul]
    ring

@[simp] theorem mul_inv_cancel (f : PosRatFunc n) : f * f⁻¹ = 1 :=
  Quotient.inductionOn f fun ⟨p, q⟩ ↦ by
    simp only [mk_eq_quotient, inv_mk, mk_mul_mk, one_def, mk_eq_iff, mul_one, mul_comm]

/-- Evaluation of `f : PosRatFunc n` on `Fin n → ℝ` (guarded to `0` off `ℝ₊ⁿ`). -/
def eval (f : PosRatFunc n) (x : Fin n → ℝ) : ℝ := by
  classical
  exact if hx : ∀ i, 0 < x i then
    Quotient.liftOn f (fun p ↦ p.1.eval x / p.2.eval x)
      fun p₁ p₂ (h : p₁.1 * p₂.2 = p₂.1 * p₁.2) ↦ by
        rw [div_eq_div_iff (p₁.2.eval_pos hx).ne' (p₂.2.eval_pos hx).ne']
        simpa only [PosPoly.eval_mul] using congrArg (fun R : PosPoly n ↦ R.eval x) h
  else 0

@[simp] theorem eval_mk (P Q : PosPoly n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (mk P Q).eval x = P.eval x / Q.eval x := by
  classical
  change (if h : ∀ i, 0 < x i then P.eval x / Q.eval x else 0) = P.eval x / Q.eval x
  exact dite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp] theorem eval_const {c : ℝ} (hc : 0 < c) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (const hc : PosRatFunc n).eval x = c := by
  simp [const, hx]

@[simp] theorem eval_X (i : Fin n) {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    (X i : PosRatFunc n).eval x = x i := by
  simp [X, hx]

@[simp] theorem eval_one {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (1 : PosRatFunc n).eval x = 1 := by
  simp [one_def, hx]

@[simp] theorem eval_add (f g : PosRatFunc n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (f + g).eval x = f.eval x + g.eval x :=
  Quotient.inductionOn₂ f g fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ by
    simp only [mk_eq_quotient, mk_add_mk, eval_mk _ _ hx, PosPoly.eval_add, PosPoly.eval_mul]
    rw [div_add_div _ _ (q₁.eval_pos hx).ne' (q₂.eval_pos hx).ne']
    ring

@[simp] theorem eval_mul (f g : PosRatFunc n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (f * g).eval x = f.eval x * g.eval x :=
  Quotient.inductionOn₂ f g fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ by
    simp only [mk_eq_quotient, mk_mul_mk, eval_mk _ _ hx, PosPoly.eval_mul]
    exact (div_mul_div_comm (p₁.eval x) (q₁.eval x) (p₂.eval x) (q₂.eval x)).symm

@[simp] theorem eval_inv (f : PosRatFunc n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (f⁻¹).eval x = (f.eval x)⁻¹ :=
  Quotient.inductionOn f fun ⟨p, q⟩ ↦ by
    simp only [mk_eq_quotient, inv_mk, eval_mk _ _ hx]
    exact (inv_div _ _).symm

@[simp] theorem eval_div (f g : PosRatFunc n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (f / g).eval x = f.eval x / g.eval x := by
  rw [div_eq_mul_inv, eval_mul _ _ hx, eval_inv _ hx]
  exact (_root_.div_eq_mul_inv (f.eval x) (g.eval x)).symm

@[simp] theorem eval_pow (f : PosRatFunc n) (k : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : (f ^ k).eval x = f.eval x ^ k := by
  induction k with
  | zero => exact eval_one hx
  | succ k ih => rw [pow_succ, eval_mul (f ^ k) f hx, ih, pow_succ]

/-- Every subtraction-free rational function takes strictly positive values on `ℝ₊ⁿ`. -/
theorem eval_pos (f : PosRatFunc n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : 0 < f.eval x :=
  Quotient.inductionOn f fun ⟨p, q⟩ ↦ by
    rw [mk_eq_quotient, eval_mk _ _ hx]
    exact div_pos (p.eval_pos hx) (q.eval_pos hx)

/-- Direct evaluation of `f : PosRatFunc n` on `Fin n → PosReal` returning `PosReal`. -/
def evalPos (f : PosRatFunc n) (x : Fin n → PosReal) : PosReal :=
  ⟨f.eval (fun i ↦ (x i).1), f.eval_pos fun i ↦ (x i).2⟩

@[simp] theorem evalPos_coe (f : PosRatFunc n) (x : Fin n → PosReal) :
    ((f.evalPos x : PosReal) : ℝ) = f.eval (fun i ↦ (x i).1) := by rfl

/-- Evaluation `f.evalPos : (Fin n → PosReal) → PosReal` is continuous. -/
theorem continuous_evalPos (f : PosRatFunc n) : Continuous f.evalPos := by
  refine Quotient.inductionOn f fun ⟨p, q⟩ ↦ ?_
  have heq : (mk p q).evalPos = fun x : Fin n → PosReal ↦
      ⟨p.eval (fun i ↦ (x i).1) / q.eval (fun i ↦ (x i).1),
        div_pos (p.eval_pos fun i ↦ (x i).2) (q.eval_pos fun i ↦ (x i).2)⟩ := by
    ext x
    exact eval_mk p q fun i ↦ (x i).2
  rw [mk_eq_quotient, heq]
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous (fun x : Fin n → PosReal ↦ fun i : Fin n ↦ (x i).1) :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  exact (p.continuous_eval.comp hc).div (q.continuous_eval.comp hc)
    fun x ↦ (q.eval_pos fun i ↦ (x i).2).ne'

/-- Positive-orthant extensionality on `PosRatFunc n`. -/
theorem eq_of_eval_eq_on_pos {f g : PosRatFunc n}
    (h : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → f.eval x = g.eval x) : f = g := by
  refine Quotient.inductionOn₂ f g (fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h ↦ ?_) h
  rw [mk_eq_quotient, mk_eq_quotient, mk_eq_iff]
  refine PosPoly.eq_of_eval_eq_on_pos fun x hx ↦ ?_
  have hev : p₁.eval x / q₁.eval x = p₂.eval x / q₂.eval x := by
    simpa only [mk_eq_quotient, eval_mk _ _ hx] using h x hx
  rw [div_eq_div_iff (q₁.eval_pos hx).ne' (q₂.eval_pos hx).ne'] at hev
  simpa only [PosPoly.eval_mul] using hev

/-- Canonical min-plus ultra-discretization `f_⋆ : ℝⁿ → ℝ` of `f ∈ ℝ₊(x₁, …, xₙ)`. -/
def trop (f : PosRatFunc n) (x : Fin n → ℝ) : ℝ :=
  Quotient.liftOn f (fun p ↦ p.1.trop x - p.2.trop x)
    fun p₁ p₂ (h : p₁.1 * p₂.2 = p₂.1 * p₁.2) ↦ by
      have hm : p₁.1.trop x + p₂.2.trop x = p₂.1.trop x + p₁.2.trop x := by
        simpa only [PosPoly.trop_mul] using congrArg (fun R : PosPoly n ↦ R.trop x) h
      linarith

@[simp] theorem trop_mk (P Q : PosPoly n) (x : Fin n → ℝ) :
    (mk P Q).trop x = P.trop x - Q.trop x := by rfl

@[simp] theorem trop_const {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    (const hc : PosRatFunc n).trop x = 0 := by simp [const]

@[simp] theorem trop_X (i : Fin n) (x : Fin n → ℝ) :
    (X i : PosRatFunc n).trop x = x i := by simp [X]

@[simp] theorem trop_one (x : Fin n → ℝ) : (1 : PosRatFunc n).trop x = 0 := by
  simp [one_def]

@[simp] theorem trop_add (f g : PosRatFunc n) (x : Fin n → ℝ) :
    (f + g).trop x = min (f.trop x) (g.trop x) :=
  Quotient.inductionOn₂ f g fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ by
    simp only [mk_eq_quotient, mk_add_mk, trop_mk, PosPoly.trop_add, PosPoly.trop_mul]
    rw [← min_sub_sub_right]
    congr 1 <;> ring

@[simp] theorem trop_mul (f g : PosRatFunc n) (x : Fin n → ℝ) :
    (f * g).trop x = f.trop x + g.trop x :=
  Quotient.inductionOn₂ f g fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ by
    simp only [mk_eq_quotient, mk_mul_mk, trop_mk, PosPoly.trop_mul]
    ring

@[simp] theorem trop_inv (f : PosRatFunc n) (x : Fin n → ℝ) :
    (f⁻¹).trop x = -(f.trop x) :=
  Quotient.inductionOn f fun ⟨p, q⟩ ↦ by
    simp only [mk_eq_quotient, inv_mk, trop_mk]
    ring

@[simp] theorem trop_div (f g : PosRatFunc n) (x : Fin n → ℝ) :
    (f / g).trop x = f.trop x - g.trop x := by
  rw [div_eq_mul_inv, trop_mul, trop_inv, sub_eq_add_neg]

@[simp] theorem trop_pow (f : PosRatFunc n) (k : ℕ) (x : Fin n → ℝ) :
    (f ^ k).trop x = (k : ℝ) * f.trop x := by
  induction k with
  | zero => simp [trop_one]
  | succ k ih => rw [pow_succ, trop_mul (f ^ k) f, ih, Nat.cast_succ]; ring

/-- The min-plus ultra-discretization `f.trop : (Fin n → ℝ) → ℝ` is continuous. -/
theorem continuous_trop (f : PosRatFunc n) : Continuous f.trop :=
  Quotient.inductionOn f fun ⟨p, q⟩ ↦ p.continuous_trop.sub q.continuous_trop

/-- Bundled homomorphism `f ↦ (x ↦ trop(f_⋆(x)))` from `PosRatFunc n` into the `(min, +)`
semiring `(Fin n → ℝ) → MinTropical (WithTop ℝ)`, mapping `+ ↦ min`, `* ↦ +`, `c ↦ 0`, and
`x_i ↦ x_i`. -/
def tropHom (f : PosRatFunc n) : (Fin n → ℝ) → MinTropical (WithTop ℝ) :=
  fun x ↦ MinTropical.trop (f.trop x : WithTop ℝ)

@[simp] theorem tropHom_apply (f : PosRatFunc n) (x : Fin n → ℝ) :
    f.tropHom x = MinTropical.trop (f.trop x : WithTop ℝ) := by rfl

@[simp] theorem tropHom_add (f g : PosRatFunc n) :
    (f + g).tropHom = f.tropHom + g.tropHom := by
  ext x
  rw [tropHom_apply, Pi.add_apply, tropHom_apply, tropHom_apply, trop_add,
    ← MinTropical.withTopOrderIso_apply, ← MinTropical.withTopOrderIso_apply,
    ← MinTropical.withTopOrderIso_apply, ← MinTropical.withTopOrderIso_min]
  rfl

@[simp] theorem tropHom_mul (f g : PosRatFunc n) :
    (f * g).tropHom = f.tropHom * g.tropHom := by
  ext x
  rw [tropHom_apply, Pi.mul_apply, tropHom_apply, tropHom_apply, trop_mul,
    ← MinTropical.withTopOrderIso_apply, ← MinTropical.withTopOrderIso_apply,
    ← MinTropical.withTopOrderIso_apply, ← MinTropical.withTopOrderIso_add]
  rfl

@[simp] theorem tropHom_const {c : ℝ} (hc : 0 < c) :
    (const hc : PosRatFunc n).tropHom = 1 := by
  ext x
  rw [tropHom_apply, trop_const hc, ← MinTropical.withTopOrderIso_apply]
  exact MinTropical.withTopOrderIso_zero

private theorem neg_min_eq_max_neg (a b : ℝ) : -min a b = max (-a) (-b) := by
  rcases le_total a b with h | h <;> simp [h]

/-- Canonical max-plus ultra-discretization `f_{max}(x) = -f_⋆(-x)` associated to `S_{-ε}`. -/
def tropMax (f : PosRatFunc n) (x : Fin n → ℝ) : ℝ := -(f.trop fun i ↦ -x i)

theorem tropMax_def (f : PosRatFunc n) (x : Fin n → ℝ) :
    f.tropMax x = -(f.trop fun i ↦ -x i) := by rfl

@[simp] theorem tropMax_const {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    (const hc : PosRatFunc n).tropMax x = 0 := by simp [tropMax_def]

@[simp] theorem tropMax_X (i : Fin n) (x : Fin n → ℝ) :
    (X i : PosRatFunc n).tropMax x = x i := by simp [tropMax_def]

@[simp] theorem tropMax_one (x : Fin n → ℝ) : (1 : PosRatFunc n).tropMax x = 0 := by
  simp [tropMax_def]

@[simp] theorem tropMax_add (f g : PosRatFunc n) (x : Fin n → ℝ) :
    (f + g).tropMax x = max (f.tropMax x) (g.tropMax x) := by
  simp only [tropMax_def, trop_add, neg_min_eq_max_neg]

@[simp] theorem tropMax_mul (f g : PosRatFunc n) (x : Fin n → ℝ) :
    (f * g).tropMax x = f.tropMax x + g.tropMax x := by
  simp only [tropMax_def, trop_mul]
  ring

@[simp] theorem tropMax_inv (f : PosRatFunc n) (x : Fin n → ℝ) :
    (f⁻¹).tropMax x = -(f.tropMax x) := by simp [tropMax_def]

@[simp] theorem tropMax_div (f g : PosRatFunc n) (x : Fin n → ℝ) :
    (f / g).tropMax x = f.tropMax x - g.tropMax x := by
  simp only [tropMax_def, trop_div]
  ring

/-- The max-plus ultra-discretization `f.tropMax : (Fin n → ℝ) → ℝ` is continuous. -/
theorem continuous_tropMax (f : PosRatFunc n) : Continuous f.tropMax :=
  (f.continuous_trop.comp (continuous_pi fun i ↦ (continuous_apply i).neg)).neg

/-- Helper converting `(x, y)` into `Fin 2 → α`. -/
def vec2 {α : Type*} (x y : α) : Fin 2 → α := ![x, y]

@[simp] theorem vec2_zero {α : Type*} (x y : α) : vec2 x y 0 = x := by rfl
@[simp] theorem vec2_one {α : Type*} (x y : α) : vec2 x y 1 = y := by rfl

/-- Helper converting `(x, y, α, β)` into `Fin 4 → T` matching `ℝ₊(x, y, α, β)`. -/
def vec4 {T : Type*} (x y a b : T) : Fin 4 → T := ![x, y, a, b]

@[simp] theorem vec4_zero {T : Type*} (x y a b : T) : vec4 x y a b 0 = x := by rfl
@[simp] theorem vec4_one {T : Type*} (x y a b : T) : vec4 x y a b 1 = y := by rfl
@[simp] theorem vec4_two {T : Type*} (x y a b : T) : vec4 x y a b 2 = a := by rfl
@[simp] theorem vec4_three {T : Type*} (x y a b : T) : vec4 x y a b 3 = b := by rfl

end PosRatFunc

/-! ### 2. Yang--Baxter families, reversibility, and YB equivalence -/

/-- Parametrized Yang--Baxter property for a family `F : P → P → X × X → X × X`:
`F_{12}^{α,β} ∘ F_{13}^{α,γ} ∘ F_{23}^{β,γ} = F_{23}^{β,γ} ∘ F_{13}^{α,γ} ∘ F_{12}^{α,β}`
for all `α, β, γ : P`. -/
def IsParamYangBaxter {P X : Type*} (F : P → P → X × X → X × X) : Prop :=
  ∀ α β γ : P,
    YangBaxter.map12 (F α β) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map23 (F β γ) =
      YangBaxter.map23 (F β γ) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map12 (F α β)

theorem isParamYangBaxter_def {P X : Type*} (F : P → P → X × X → X × X) :
    IsParamYangBaxter F =
      (∀ α β γ : P,
        YangBaxter.map12 (F α β) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map23 (F β γ) =
          YangBaxter.map23 (F β γ) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map12 (F α β)) := by rfl

@[simp] theorem isParamYangBaxter_iff {P X : Type*} (F : P → P → X × X → X × X) :
    IsParamYangBaxter F ↔
      ∀ α β γ : P,
        YangBaxter.map12 (F α β) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map23 (F β γ) =
          YangBaxter.map23 (F β γ) ∘ YangBaxter.map13 (F α γ) ∘ YangBaxter.map12 (F α β) := by rfl

/-- Reversibility condition `F_{21}^{β,α} ∘ F_{12}^{α,β} = id` for a parametrized family, where
`F_{21} = swap ∘ F ∘ swap`. -/
def IsReversibleParam {P X : Type*} (F : P → P → X × X → X × X) : Prop :=
  ∀ α β : P, (Prod.swap ∘ F β α ∘ Prod.swap) ∘ F α β = id

theorem isReversibleParam_def {P X : Type*} (F : P → P → X × X → X × X) :
    IsReversibleParam F = (∀ α β : P, (Prod.swap ∘ F β α ∘ Prod.swap) ∘ F α β = id) := by rfl

@[simp] theorem isReversibleParam_iff {P X : Type*} (F : P → P → X × X → X × X) :
    IsReversibleParam F ↔ ∀ α β : P, (Prod.swap ∘ F β α ∘ Prod.swap) ∘ F α β = id := by rfl

/-- A reversible Yang--Baxter family satisfies both the parametrized Yang--Baxter equation and
reversibility. -/
def IsReversibleYangBaxter {P X : Type*} (F : P → P → X × X → X × X) : Prop :=
  IsParamYangBaxter F ∧ IsReversibleParam F

@[simp] theorem isReversibleYangBaxter_iff {P X : Type*} (F : P → P → X × X → X × X) :
    IsReversibleYangBaxter F ↔ IsParamYangBaxter F ∧ IsReversibleParam F := by rfl

/-- Every member `F α β` of a reversible parametrized family is bijective. -/
theorem IsReversibleParam.bijective {P X : Type*} {F : P → P → X × X → X × X}
    (hrev : IsReversibleParam F) (α β : P) : Function.Bijective (F α β) := by
  rw [isReversibleParam_iff] at hrev
  refine Function.bijective_iff_has_inverse.mpr ⟨Prod.swap ∘ F β α ∘ Prod.swap, ?_, ?_⟩
  · intro p
    exact congr_fun (hrev α β) p
  · intro p
    have h := congr_fun (hrev β α) (Prod.swap p)
    simpa only [Function.comp_apply, Prod.swap_swap, id_eq] using congrArg Prod.swap h

/-- Yang--Baxter equivalence of two parametrized families `F` and `G`: there exists a family of
bijections `φ(α) : X ≃ X` such that `G^{α,β} = (φ(α)⁻¹ × φ(β)⁻¹) ∘ F^{α,β} ∘ (φ(α) × φ(β))`. -/
def IsYBEquiv {P X : Type*} (F G : P → P → X × X → X × X) : Prop :=
  ∃ φ : P → (X ≃ X), ∀ α β : P,
    G α β = Prod.map (φ α).symm (φ β).symm ∘ F α β ∘ Prod.map (φ α) (φ β)

@[simp] theorem isYBEquiv_iff {P X : Type*} (F G : P → P → X × X → X × X) :
    IsYBEquiv F G ↔ ∃ φ : P → (X ≃ X), ∀ α β : P,
      G α β = Prod.map (φ α).symm (φ β).symm ∘ F α β ∘ Prod.map (φ α) (φ β) := by rfl

/-! ### 3. Independence preserving (IP) property and ultra-discretization of distributions -/

/-- Measurability of `tropUnscale ε` on `ℝ`. -/
theorem measurable_tropUnscale (ε : ℝ) : Measurable (tropUnscale ε) := by
  rw [funext (tropUnscale_def ε)]
  exact measurable_const.mul Real.measurable_log

/-- A probability measure `μ` on `X` is non-Dirac if it is not concentrated at any single point. -/
def IsNonDirac {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) : Prop :=
  ∀ x : X, (μ : Measure X) ≠ Measure.dirac x

@[simp] theorem isNonDirac_iff {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) :
    IsNonDirac μ ↔ ∀ x : X, (μ : Measure X) ≠ Measure.dirac x := by rfl

/-- Any atomless (`NullSingletonClass`) probability measure is non-Dirac. -/
theorem IsNonDirac.of_nullSingletonClass {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : ProbabilityMeasure X)
    [NullSingletonClass (μ : Measure X)] : IsNonDirac μ := by
  rw [isNonDirac_iff]
  intro x h
  have h0 : (μ : Measure X) {x} = 0 := measure_singleton x
  rw [h, Measure.dirac_apply' x (measurableSet_singleton x), Set.indicator_of_mem rfl,
    Pi.one_apply] at h0
  exact one_ne_zero h0

/-- The independence preserving (IP) property for a measurable bijection `F : X × X → X × X`:
there exist four non-Dirac probability distributions `μ, ν, μ̃, ν̃` such that
`F_*(μ × ν) = μ̃ × ν̃`. -/
def HasIPProperty {X : Type*} [MeasurableSpace X] (F : X × X → X × X) : Prop :=
  Measurable F ∧ Function.Bijective F ∧
    ∃ μ ν μ' ν' : ProbabilityMeasure X,
      IsNonDirac μ ∧ IsNonDirac ν ∧ IsNonDirac μ' ∧ IsNonDirac ν' ∧
      (μ.prod ν).map F = μ'.prod ν'

theorem hasIPProperty_def {X : Type*} [MeasurableSpace X] (F : X × X → X × X) :
    HasIPProperty F = (Measurable F ∧ Function.Bijective F ∧
      ∃ μ ν μ' ν' : ProbabilityMeasure X,
        IsNonDirac μ ∧ IsNonDirac ν ∧ IsNonDirac μ' ∧ IsNonDirac ν' ∧
        (μ.prod ν).map F = μ'.prod ν') := by rfl

private theorem range_posReal_val : Set.range (Subtype.val : PosReal → ℝ) = Set.Ioi 0 := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Restrict a Borel probability measure `ν` on `ℝ` supported on `(0, ∞)` (`ν (Iic 0) = 0`) to a
canonical `ProbabilityMeasure PosReal`. -/
def posRealProbOfMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpos : ν (Set.Iic 0) = 0) : ProbabilityMeasure PosReal :=
  ⟨Measure.comap (Subtype.val : PosReal → ℝ) ν,
    ⟨by
      have hemb : MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ioi
      rw [hemb.comap_apply, Set.image_univ, range_posReal_val]
      have huniv : ν (Set.Iic 0 ∪ Set.Ioi 0) = 1 := by
        rw [Set.Iic_union_Ioi, IsProbabilityMeasure.measure_univ]
      rw [measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, hpos, zero_add] at huniv
      exact huniv⟩⟩

@[simp] theorem map_subtype_val_posRealProbOfMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpos : ν (Set.Iic 0) = 0) :
    ((posRealProbOfMeasure ν hpos : Measure PosReal).map Subtype.val) = ν := by
  have hemb : MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  change (Measure.comap (Subtype.val : PosReal → ℝ) ν).map Subtype.val = ν
  rw [hemb.map_comap, range_posReal_val]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have hc : {a : ℝ | a ∉ Set.Ioi 0} = Set.Iic 0 := by ext x; simp
  rw [hc]
  exact hpos

/-- A probability measure `μ` on `ℝ` is the *ultra-discretization* of a family `(μ_ε)_{ε > 0}`
of probability distributions on `ℝ₊` if the pushforwards `(S_ε⁻¹)_* μ_ε` converge weakly to `μ`
as `ε ↓ 0`. -/
def IsUltraDiscretizationDist (μs : ℝ → ProbabilityMeasure PosReal)
    (μ : ProbabilityMeasure ℝ) : Prop :=
  Tendsto (fun ε : ℝ ↦ (μs ε).map (fun y : PosReal ↦ tropUnscale ε y.1))
    (𝓝[>] (0 : ℝ)) (𝓝 μ)

@[simp] theorem isUltraDiscretizationDist_iff (μs : ℝ → ProbabilityMeasure PosReal)
    (μ : ProbabilityMeasure ℝ) :
    IsUltraDiscretizationDist μs μ ↔
      Tendsto (fun ε : ℝ ↦ (μs ε).map (fun y : PosReal ↦ tropUnscale ε y.1))
        (𝓝[>] (0 : ℝ)) (𝓝 μ) := by rfl

end Papers.arxiv_2504_21359
