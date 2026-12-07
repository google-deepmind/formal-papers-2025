module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06013.Equations
public import Papers.arxiv_2503_06013.BirationalMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Birational Generators of $\widetilde{W}((A_1+A_1')^{(1)})$ on $K(f_0, f_1)$

This module formalizes the coordinate ring and the five birational generators
$s_0, s_1, w_0, w_1, \pi$ of the extended affine Weyl group
$\widetilde{W}((A_1+A_1')^{(1)})$ acting on $K(f_0, f_1) = \mathbb{C}(a_0, a_1, b, f_0, f_1)$
from Section 3.1 (`\label{subsection:proof_A6}`, Equations (3.1)–(3.3) and unnumbered
generator actions) of Nobutaka Nakazono's paper (`arXiv:2503.06013v4`). All results are
proved unconditionally under standard Lean axioms.

## Main declarations

- `RatFuncA6`: the rational function field $\mathbb{C}(a_0, a_1, b, f_0, f_1)$.
- `a₀A6`, `a₁A6`, `bA6`, `f₀A6`, `f₁A6`, `qA6`, `f₂A6` (with unfolding lemmas `a₀A6_def`,
  `a₁A6_def`, `bA6_def`, `f₀A6_def`, `f₁A6_def`, `qA6_def`, `f₂A6_def`), `qA6_eq`,
  `f₀A6_mul_f₁A6_mul_f₂A6`, and nonvanishing lemmas `a₀A6_ne_zero`, `a₁A6_ne_zero`, `bA6_ne_zero`,
  `qA6_ne_zero`, `f₀A6_ne_zero`, `f₁A6_ne_zero`, `f₂A6_ne_zero`.
- `s₀A6`, `s₁A6`, `w₀A6`, `w₁A6`, `πA6`: the five birational generators of
  $\widetilde{W}((A_1+A_1')^{(1)})$, together with scalar invariance (`fixesC_*`) and coordinate
  evaluation lemmas.

## Source correspondence

- `\label{subsection:proof_A6}` (Equations (3.1)–(3.3), unnumbered displays, and Remark 3.1):
  `RatFuncA6`, `a₀A6`, `a₁A6`, `bA6`, `f₀A6`, `f₁A6`, `qA6`, `f₂A6`, `s₀A6`, `s₁A6`, `w₀A6`,
  `w₁A6`, `πA6`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section CoordinatesA6

/-- The rational function field $\mathbb{C}(a_0, a_1, b, f_0, f_1)$ supporting the birational
representation of $\widetilde{W}((A_1+A_1')^{(1)})$. -/
abbrev RatFuncA6 := RatFunc 5

/-- Parameter $a_0$ in $K(f_0, f_1) = \mathbb{C}(a_0, a_1, b, f_0, f_1)$. -/
def a₀A6 : RatFuncA6 := gen 0
/-- Unfolding lemma for `a₀A6`. -/
theorem a₀A6_def : a₀A6 = gen 0 := by rfl

/-- Parameter $a_1$ in $K(f_0, f_1) = \mathbb{C}(a_0, a_1, b, f_0, f_1)$. -/
def a₁A6 : RatFuncA6 := gen 1
/-- Unfolding lemma for `a₁A6`. -/
theorem a₁A6_def : a₁A6 = gen 1 := by rfl

/-- Parameter $b$ in $K(f_0, f_1) = \mathbb{C}(a_0, a_1, b, f_0, f_1)$. -/
def bA6 : RatFuncA6 := gen 2
/-- Unfolding lemma for `bA6`. -/
theorem bA6_def : bA6 = gen 2 := by rfl

/-- Dependent variable $f_0$ in $K(f_0, f_1)$. -/
def f₀A6 : RatFuncA6 := gen 3
/-- Unfolding lemma for `f₀A6`. -/
theorem f₀A6_def : f₀A6 = gen 3 := by rfl

/-- Dependent variable $f_1$ in $K(f_0, f_1)$. -/
def f₁A6 : RatFuncA6 := gen 4
/-- Unfolding lemma for `f₁A6`. -/
theorem f₁A6_def : f₁A6 = gen 4 := by rfl

/-- Parameter $q = a_0 a_1$ (Equation (3.1)). -/
def qA6 : RatFuncA6 := a₀A6 * a₁A6
/-- Unfolding lemma for `qA6`. -/
theorem qA6_def : qA6 = a₀A6 * a₁A6 := by rfl

/-- Dependent variable $f_2 = (f_0 f_1)^{-1}$ (Equation (3.2)). -/
def f₂A6 : RatFuncA6 := 1 / (f₀A6 * f₁A6)
/-- Unfolding lemma for `f₂A6`. -/
theorem f₂A6_def : f₂A6 = 1 / (f₀A6 * f₁A6) := by rfl

/-- Equation (3.1): $a_0 a_1 = q$. -/
theorem qA6_eq : a₀A6 * a₁A6 = qA6 := by rw [qA6_def]

theorem a₀A6_ne_zero : a₀A6 ≠ 0 := by rw [a₀A6_def]; exact gen_ne_zero 0
theorem a₁A6_ne_zero : a₁A6 ≠ 0 := by rw [a₁A6_def]; exact gen_ne_zero 1
theorem bA6_ne_zero : bA6 ≠ 0 := by rw [bA6_def]; exact gen_ne_zero 2
theorem qA6_ne_zero : qA6 ≠ 0 := by rw [qA6_def]; exact mul_ne_zero a₀A6_ne_zero a₁A6_ne_zero
theorem f₀A6_ne_zero : f₀A6 ≠ 0 := by rw [f₀A6_def]; exact gen_ne_zero 3
theorem f₁A6_ne_zero : f₁A6 ≠ 0 := by rw [f₁A6_def]; exact gen_ne_zero 4
theorem f₂A6_ne_zero : f₂A6 ≠ 0 := by
  rw [f₂A6_def]; exact one_div_ne_zero (mul_ne_zero f₀A6_ne_zero f₁A6_ne_zero)

/-- Equation (3.2): $f_0 f_1 f_2 = 1$. -/
theorem f₀A6_mul_f₁A6_mul_f₂A6 : f₀A6 * f₁A6 * f₂A6 = 1 := by
  rw [f₂A6_def]; field_simp [f₀A6_ne_zero, f₁A6_ne_zero]

end CoordinatesA6

section GeneratorsA6

private def mk5 {α : Type*} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e

@[simp] private lemma mk5_0 {α : Type*} (a b c d e : α) : mk5 a b c d e 0 = a := rfl
@[simp] private lemma mk5_1 {α : Type*} (a b c d e : α) : mk5 a b c d e 1 = b := rfl
@[simp] private lemma mk5_2 {α : Type*} (a b c d e : α) : mk5 a b c d e 2 = c := rfl
@[simp] private lemma mk5_3 {α : Type*} (a b c d e : α) : mk5 a b c d e 3 = d := rfl
@[simp] private lemma mk5_4 {α : Type*} (a b c d e : α) : mk5 a b c d e 4 = e := rfl

private def poly5 (P : PolyRing 5) : RatFuncA6 := algebraMap (PolyRing 5) RatFuncA6 P

@[simp] private lemma poly5_X (i : Fin 5) : poly5 (MvPolynomial.X i) = gen i := by
  rw [poly5, gen_def]
@[simp] private lemma poly5_one : poly5 1 = 1 := map_one _
@[simp] private lemma poly5_add (P Q : PolyRing 5) :
    poly5 (P + Q) = poly5 P + poly5 Q := map_add _ P Q
@[simp] private lemma poly5_mul (P Q : PolyRing 5) :
    poly5 (P * Q) = poly5 P * poly5 Q := map_mul _ P Q
@[simp] private lemma poly5_pow (P : PolyRing 5) (n : ℕ) :
    poly5 (P ^ n) = poly5 P ^ n := map_pow _ P n

private lemma gen0_A6 : (gen 0 : RatFuncA6) = a₀A6 := a₀A6_def.symm
private lemma gen1_A6 : (gen 1 : RatFuncA6) = a₁A6 := a₁A6_def.symm
private lemma gen2_A6 : (gen 2 : RatFuncA6) = bA6 := bA6_def.symm
private lemma gen3_A6 : (gen 3 : RatFuncA6) = f₀A6 := f₀A6_def.symm
private lemma gen4_A6 : (gen 4 : RatFuncA6) = f₁A6 := f₁A6_def.symm

private def evalC5 (v : Fin 5 → ℂ) (P : PolyRing 5) : ℂ := MvPolynomial.eval v P

@[simp] private lemma evalC5_X (v : Fin 5 → ℂ) (i : Fin 5) :
    evalC5 v (MvPolynomial.X i) = v i := MvPolynomial.eval_X _
@[simp] private lemma evalC5_one (v : Fin 5 → ℂ) : evalC5 v 1 = 1 := map_one _
@[simp] private lemma evalC5_add (v : Fin 5 → ℂ) (p q : PolyRing 5) :
    evalC5 v (p + q) = evalC5 v p + evalC5 v q := map_add _ p q
@[simp] private lemma evalC5_mul (v : Fin 5 → ℂ) (p q : PolyRing 5) :
    evalC5 v (p * q) = evalC5 v p * evalC5 v q := map_mul _ p q
@[simp] private lemma evalC5_pow (v : Fin 5 → ℂ) (p : PolyRing 5) (n : ℕ) :
    evalC5 v (p ^ n) = evalC5 v p ^ n := map_pow _ p n

private lemma poly5_ne_zero {P : PolyRing 5} (v : Fin 5 → ℂ) (hv : evalC5 v P ≠ 0) : P ≠ 0 :=
  poly_ne_zero_of_eval v hv

private lemma rat5_ne_zero {P : PolyRing 5} (v : Fin 5 → ℂ) (hv : evalC5 v P ≠ 0) : poly5 P ≠ 0 :=
  rat_ne_zero_of_eval v hv

private def evalRat5 (v : Fin 5 → RatFuncA6) (P : PolyRing 5) : RatFuncA6 :=
  MvPolynomial.eval₂ (algebraMap ℂ RatFuncA6) v P

@[simp] private lemma evalRat5_X (v : Fin 5 → RatFuncA6) (i : Fin 5) :
    evalRat5 v (MvPolynomial.X i) = v i := MvPolynomial.eval₂_X _ _ _
@[simp] private lemma evalRat5_one (v : Fin 5 → RatFuncA6) :
    evalRat5 v 1 = 1 := MvPolynomial.eval₂_one _ _
@[simp] private lemma evalRat5_add (v : Fin 5 → RatFuncA6) (p q : PolyRing 5) :
    evalRat5 v (p + q) = evalRat5 v p + evalRat5 v q := MvPolynomial.eval₂_add _ _
@[simp] private lemma evalRat5_mul (v : Fin 5 → RatFuncA6) (p q : PolyRing 5) :
    evalRat5 v (p * q) = evalRat5 v p * evalRat5 v q := MvPolynomial.eval₂_mul _ _
@[simp] private lemma evalRat5_pow (v : Fin 5 → RatFuncA6) (p : PolyRing 5) (n : ℕ) :
    evalRat5 v (p ^ n) = evalRat5 v p ^ n := MvPolynomial.eval₂_pow _ _

private def mkInvA6 (vNum vDen : Fin 5 → PolyRing 5) (v : Fin 5 → RatFuncA6)
    (hv : ∀ i : Fin 5, poly5 (vNum i) / poly5 (vDen i) = v i)
    (hvDen : ∀ i : Fin 5, vDen i ≠ 0)
    (hevalDen : ∀ i : Fin 5, evalRat5 v (vDen i) ≠ 0)
    (hinv : ∀ i : Fin 5, evalRat5 v (vNum i) = gen i * evalRat5 v (vDen i)) :
    RatFuncA6 ≃+* RatFuncA6 := by
  have hfun :
      (fun j ↦ algebraMap (PolyRing 5) RatFuncA6 (vNum j) /
        algebraMap (PolyRing 5) RatFuncA6 (vDen j)) = v := funext hv
  exact mkBiratInvolution vNum vDen hvDen
    (fun i ↦ by change evalRat5 _ (vDen i) ≠ 0; rw [hfun]; exact hevalDen i)
    (fun i ↦ by change evalRat5 _ (vNum i) = gen i * evalRat5 _ (vDen i); rw [hfun]; exact hinv i)

private lemma mkInvA6_apply_gen {vNum vDen v hv hvDen hevalDen hinv} (i : Fin 5) :
    mkInvA6 vNum vDen v hv hvDen hevalDen hinv (gen i) = v i := by
  dsimp only [mkInvA6]; rw [mkBiratInvolution_apply_gen]; exact hv i

private lemma mkInvA6_fixesC {vNum vDen v hv hvDen hevalDen hinv} :
    FixesC (mkInvA6 vNum vDen v hv hvDen hevalDen hinv) := mkBiratInvolution_fixesC

private def pt0A6 : Fin 5 → ℂ := mk5 0 0 0 0 0
private def pt10A6 : Fin 5 → ℂ := mk5 1 0 0 0 0
private def pt11A6 : Fin 5 → ℂ := mk5 1 1 0 0 0
private def pt1A6 : Fin 5 → ℂ := mk5 1 1 1 1 1

private lemma f₀_add_f₁_add_one_ne_zero : f₀A6 + f₁A6 + 1 ≠ 0 := by
  have h := rat5_ne_zero (P := MvPolynomial.X 3 + MvPolynomial.X 4 + 1) pt0A6 (by simp [pt0A6])
  simpa [gen3_A6, gen4_A6] using h

private lemma f₀_add_one_ne_zero : f₀A6 + 1 ≠ 0 := by
  have h := rat5_ne_zero (P := MvPolynomial.X 3 + 1) pt0A6 (by simp [pt0A6])
  simpa [gen3_A6] using h

private lemma b_f₀_f₁_add_a₀_ne_zero : bA6 * f₀A6 * f₁A6 + a₀A6 ≠ 0 := by
  have h := rat5_ne_zero
    (P := MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 0)
    pt10A6 (by simp [pt10A6])
  simpa [gen0_A6, gen2_A6, gen3_A6, gen4_A6] using h

private lemma b_f₀_f₁_add_a₀_a₁_ne_zero : bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6 ≠ 0 := by
  have h := rat5_ne_zero
    (P := MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 1) pt11A6 (by simp [pt11A6])
  simpa [gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6] using h

private lemma a₀_f₀_add_f₁_add_a₀_ne_zero : a₀A6 * f₀A6 + f₁A6 + a₀A6 ≠ 0 := by
  have h := rat5_ne_zero
    (P := MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 4 + MvPolynomial.X 0)
    pt10A6 (by simp [pt10A6])
  simpa [gen0_A6, gen3_A6, gen4_A6] using h

private lemma a₀_f₀_add_f₁_add_one_ne_zero : a₀A6 * f₀A6 + f₁A6 + 1 ≠ 0 := by
  have h := rat5_ne_zero
    (P := MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 4 + 1) pt0A6 (by simp [pt0A6])
  simpa [gen0_A6, gen3_A6, gen4_A6] using h

private lemma b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero :
    bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6 ≠ 0 := by
  have h := rat5_ne_zero
    (P := MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 0) pt10A6 (by simp [pt10A6])
  simpa [gen0_A6, gen2_A6, gen3_A6, gen4_A6] using h

private def s₀NumA6 : Fin 5 → PolyRing 5 :=
  mk5 1 (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.X 3 * (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 4 + MvPolynomial.X 0))
    (MvPolynomial.X 4 * (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 4 + 1))

private def s₀DenA6 : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 0) 1 (MvPolynomial.X 0) (MvPolynomial.X 3 + MvPolynomial.X 4 + 1)
    (MvPolynomial.X 0 * (MvPolynomial.X 3 + MvPolynomial.X 4 + 1))

private def s₀VecA6 : Fin 5 → RatFuncA6 :=
  mk5 (1 / a₀A6) (a₀A6 ^ 2 * a₁A6) (bA6 / a₀A6)
    (f₀A6 * (a₀A6 * f₀A6 + f₁A6 + a₀A6) / (f₀A6 + f₁A6 + 1))
    (f₁A6 * (a₀A6 * f₀A6 + f₁A6 + 1) / (a₀A6 * (f₀A6 + f₁A6 + 1)))

private lemma s₀VecA6_sum :
    f₀A6 * (a₀A6 * f₀A6 + f₁A6 + a₀A6) / (f₀A6 + f₁A6 + 1) +
        f₁A6 * (a₀A6 * f₀A6 + f₁A6 + 1) / (a₀A6 * (f₀A6 + f₁A6 + 1)) + 1 =
      (a₀A6 * f₀A6 + f₁A6 + 1) * (a₀A6 * f₀A6 + f₁A6 + a₀A6) /
        (a₀A6 * (f₀A6 + f₁A6 + 1)) := by
  field_simp [a₀A6_ne_zero, f₀_add_f₁_add_one_ne_zero]; ring

/-- Birational generator $s_0 \in \widetilde{W}((A_1+A_1')^{(1)})$
(Section 3.1 unnumbered display and Remark 3.1). -/
def s₀A6 : RatFuncA6 ≃+* RatFuncA6 :=
  mkInvA6 s₀NumA6 s₀DenA6 s₀VecA6
    (fun i ↦ by
      fin_cases i <;>
        simp [s₀NumA6, s₀DenA6, s₀VecA6, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6])
    (fun i ↦ poly5_ne_zero pt10A6 (by fin_cases i <;> simp [s₀DenA6, pt10A6]))
    (fun i ↦ by
      have ha₀ := a₀A6_ne_zero; have hd1 := f₀_add_f₁_add_one_ne_zero
      have hd2 := a₀_f₀_add_f₁_add_a₀_ne_zero; have hd3 := a₀_f₀_add_f₁_add_one_ne_zero
      fin_cases i
      · simp [s₀DenA6, s₀VecA6, ha₀]
      · simp [s₀DenA6, s₀VecA6]
      · simp [s₀DenA6, s₀VecA6, ha₀]
      · dsimp only [s₀DenA6, mk5]; simp only [evalRat5_add, evalRat5_one, evalRat5_X]
        change s₀VecA6 3 + s₀VecA6 4 + 1 ≠ 0
        dsimp only [s₀VecA6, mk5]; rw [s₀VecA6_sum]
        exact div_ne_zero (mul_ne_zero hd3 hd2) (mul_ne_zero ha₀ hd1)
      · dsimp only [s₀DenA6, mk5]
        simp only [evalRat5_mul, evalRat5_add, evalRat5_one, evalRat5_X]
        change s₀VecA6 0 * (s₀VecA6 3 + s₀VecA6 4 + 1) ≠ 0
        dsimp only [s₀VecA6, mk5]; rw [s₀VecA6_sum]
        exact mul_ne_zero (one_div_ne_zero ha₀)
          (div_ne_zero (mul_ne_zero hd3 hd2) (mul_ne_zero ha₀ hd1)))
    (fun i ↦ by
      have ha₀ := a₀A6_ne_zero; have hd1 := f₀_add_f₁_add_one_ne_zero
      have hd2 := a₀_f₀_add_f₁_add_a₀_ne_zero; have hd3 := a₀_f₀_add_f₁_add_one_ne_zero
      have hnum1 : s₀VecA6 0 * s₀VecA6 3 + s₀VecA6 4 + s₀VecA6 0 =
          (a₀A6 * f₀A6 + f₁A6 + 1) / a₀A6 := by
        dsimp only [s₀VecA6, mk5_0, mk5_3, mk5_4]; field_simp [ha₀, hd1]; ring
      have hnum2 : s₀VecA6 0 * s₀VecA6 3 + s₀VecA6 4 + 1 =
          (a₀A6 * f₀A6 + f₁A6 + a₀A6) / a₀A6 := by
        dsimp only [s₀VecA6, mk5_0, mk5_3, mk5_4]; field_simp [ha₀, hd1]; ring
      fin_cases i
      · simp [s₀NumA6, s₀DenA6, s₀VecA6, gen0_A6]; field_simp [ha₀]
      · simp [s₀NumA6, s₀DenA6, s₀VecA6, gen1_A6]; field_simp [ha₀]
      · simp [s₀NumA6, s₀DenA6, s₀VecA6, gen2_A6]; field_simp [ha₀]
      · dsimp only [s₀NumA6, s₀DenA6, mk5]
        simp only [evalRat5_mul, evalRat5_X, evalRat5_add, evalRat5_one]
        change s₀VecA6 3 * (s₀VecA6 0 * s₀VecA6 3 + s₀VecA6 4 + s₀VecA6 0) =
          gen 3 * (s₀VecA6 3 + s₀VecA6 4 + 1)
        rw [hnum1, gen3_A6]; dsimp only [s₀VecA6, mk5]; rw [s₀VecA6_sum]
        field_simp [ha₀, hd1, hd2, hd3]
      · dsimp only [s₀NumA6, s₀DenA6, mk5]
        simp only [evalRat5_mul, evalRat5_X, evalRat5_add, evalRat5_one]
        change s₀VecA6 4 * (s₀VecA6 0 * s₀VecA6 3 + s₀VecA6 4 + 1) =
          gen 4 * (s₀VecA6 0 * (s₀VecA6 3 + s₀VecA6 4 + 1))
        rw [hnum2, gen4_A6]; dsimp only [s₀VecA6, mk5]; rw [s₀VecA6_sum]
        field_simp [ha₀, hd1, hd2, hd3])

theorem fixesC_s₀A6 : FixesC s₀A6 := mkInvA6_fixesC
@[simp] theorem s₀A6_const (z : ℂ) : s₀A6 (const 5 z) = const 5 z := fixesC_s₀A6.apply z
@[simp] theorem s₀A6_a₀ : s₀A6 a₀A6 = 1 / a₀A6 := by rw [a₀A6_def]; exact mkInvA6_apply_gen 0
@[simp] theorem s₀A6_a₁ : s₀A6 a₁A6 = a₀A6 ^ 2 * a₁A6 := by rw [a₁A6_def]; exact mkInvA6_apply_gen 1
@[simp] theorem s₀A6_b : s₀A6 bA6 = bA6 / a₀A6 := by rw [bA6_def]; exact mkInvA6_apply_gen 2
@[simp] theorem s₀A6_f₀ :
    s₀A6 f₀A6 = f₀A6 * (a₀A6 * f₀A6 + f₁A6 + a₀A6) / (f₀A6 + f₁A6 + 1) := by
  rw [f₀A6_def]; exact mkInvA6_apply_gen 3
@[simp] theorem s₀A6_f₁ :
    s₀A6 f₁A6 = f₁A6 * (a₀A6 * f₀A6 + f₁A6 + 1) / (a₀A6 * (f₀A6 + f₁A6 + 1)) := by
  rw [f₁A6_def]; exact mkInvA6_apply_gen 4
@[simp] theorem s₀A6_q : s₀A6 qA6 = qA6 := by
  rw [qA6_def, map_mul, s₀A6_a₀, s₀A6_a₁]; field_simp [a₀A6_ne_zero]

theorem s₀A6_f₂ :
    s₀A6 f₂A6 =
      a₀A6 * f₂A6 * (f₀A6 + f₁A6 + 1) ^ 2 /
        ((a₀A6 * f₀A6 + f₁A6 + a₀A6) * (a₀A6 * f₀A6 + f₁A6 + 1)) := by
  rw [f₂A6_def, map_div₀, map_mul, map_one, s₀A6_f₀, s₀A6_f₁]
  field_simp [a₀A6_ne_zero, f₀A6_ne_zero, f₁A6_ne_zero, f₀_add_f₁_add_one_ne_zero,
    a₀_f₀_add_f₁_add_a₀_ne_zero, a₀_f₀_add_f₁_add_one_ne_zero]

private def s₁NumA6 : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) 1 (MvPolynomial.X 1 * MvPolynomial.X 2)
    (MvPolynomial.X 3 * (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 1))
    (MvPolynomial.X 1 * MvPolynomial.X 4 *
      (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 0))

private def s₁DenA6 : Fin 5 → PolyRing 5 :=
  mk5 1 (MvPolynomial.X 1) 1
    (MvPolynomial.X 1 *
      (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 0))
    (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 0 * MvPolynomial.X 1)

private def s₁VecA6 : Fin 5 → RatFuncA6 :=
  mk5 (a₀A6 * a₁A6 ^ 2) (1 / a₁A6) (a₁A6 * bA6)
    (f₀A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6) / (a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6)))
    (a₁A6 * f₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6) / (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6))

private lemma s₁VecA6_prod :
    a₁A6 * bA6 *
        (f₀A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6) / (a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6))) *
        (a₁A6 * f₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6) / (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6)) =
      a₁A6 * bA6 * f₀A6 * f₁A6 := by
  have hd1 := b_f₀_f₁_add_a₀_ne_zero
  have hd2 := b_f₀_f₁_add_a₀_a₁_ne_zero
  have hd2' : bA6 * f₀A6 * f₁A6 + a₁A6 * a₀A6 ≠ 0 := by convert hd2 using 1; ring
  field_simp [a₁A6_ne_zero, hd1, hd2, hd2']

/-- Birational generator $s_1 \in \widetilde{W}((A_1+A_1')^{(1)})$
(Section 3.1 unnumbered display and Remark 3.1). -/
def s₁A6 : RatFuncA6 ≃+* RatFuncA6 :=
  mkInvA6 s₁NumA6 s₁DenA6 s₁VecA6
    (fun i ↦ by
      fin_cases i <;>
        simp [s₁NumA6, s₁DenA6, s₁VecA6, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6])
    (fun i ↦ poly5_ne_zero pt11A6 (by fin_cases i <;> simp [s₁DenA6, pt11A6]))
    (fun i ↦ by
      have ha₁ := a₁A6_ne_zero; have hd1 := b_f₀_f₁_add_a₀_ne_zero
      have hd2 := b_f₀_f₁_add_a₀_a₁_ne_zero
      fin_cases i
      · simp only [s₁DenA6, s₁VecA6, mk5, evalRat5_one]; exact one_ne_zero
      · simp only [s₁DenA6, s₁VecA6, mk5, evalRat5_X]; exact one_div_ne_zero ha₁
      · simp only [s₁DenA6, s₁VecA6, mk5, evalRat5_one]; exact one_ne_zero
      · simp only [s₁DenA6, s₁VecA6, mk5, evalRat5_mul, evalRat5_X, evalRat5_add]
        rw [s₁VecA6_prod]
        have hf : (1 / a₁A6) * (a₁A6 * bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6 ^ 2) =
            bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6 := by field_simp [ha₁]
        rw [hf]; exact hd2
      · simp only [s₁DenA6, s₁VecA6, mk5, evalRat5_mul, evalRat5_X, evalRat5_add]
        rw [s₁VecA6_prod]
        have hf : a₁A6 * bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6 ^ 2 * (1 / a₁A6) =
            a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6) := by field_simp [ha₁]
        rw [hf]; exact mul_ne_zero ha₁ hd1)
    (fun i ↦ by
      have ha₁ := a₁A6_ne_zero; have hd1 := b_f₀_f₁_add_a₀_ne_zero
      have hd2 := b_f₀_f₁_add_a₀_a₁_ne_zero
      have hd1' : f₀A6 * bA6 * f₁A6 + a₀A6 ≠ 0 := by convert hd1 using 1; ring
      have hd2' : f₁A6 * bA6 * f₀A6 + a₀A6 * a₁A6 ≠ 0 := by convert hd2 using 1; ring
      have hd2'' : f₁A6 * bA6 * f₀A6 + a₁A6 * a₀A6 ≠ 0 := by convert hd2 using 1; ring
      fin_cases i
      · simp only [s₁NumA6, s₁DenA6, s₁VecA6, mk5, evalRat5_mul, evalRat5_pow, evalRat5_X,
          evalRat5_one, a₀A6_def]; field_simp [ha₁]; rfl
      · simp only [s₁NumA6, s₁DenA6, s₁VecA6, mk5, evalRat5_one, evalRat5_X]
        rw [show (gen ⟨1, by decide⟩ : RatFuncA6) = a₁A6 from gen1_A6]
        field_simp [ha₁]
      · simp only [s₁NumA6, s₁DenA6, s₁VecA6, mk5, evalRat5_mul, evalRat5_X, evalRat5_one,
          bA6_def]; field_simp [ha₁]; rfl
      · simp only [s₁NumA6, s₁DenA6, s₁VecA6, mk5, evalRat5_mul, evalRat5_X, evalRat5_add]
        rw [s₁VecA6_prod, show (gen ⟨3, by decide⟩ : RatFuncA6) = f₀A6 from gen3_A6]
        field_simp [ha₁, hd1, hd2, hd1', hd2', hd2'']
      · simp only [s₁NumA6, s₁DenA6, s₁VecA6, mk5, evalRat5_mul, evalRat5_X, evalRat5_add]
        rw [s₁VecA6_prod, show (gen ⟨4, by decide⟩ : RatFuncA6) = f₁A6 from gen4_A6]
        field_simp [ha₁, hd1, hd2, hd1', hd2', hd2''])

theorem fixesC_s₁A6 : FixesC s₁A6 := mkInvA6_fixesC
@[simp] theorem s₁A6_const (z : ℂ) : s₁A6 (const 5 z) = const 5 z := fixesC_s₁A6.apply z
@[simp] theorem s₁A6_a₀ : s₁A6 a₀A6 = a₀A6 * a₁A6 ^ 2 := by rw [a₀A6_def]; exact mkInvA6_apply_gen 0
@[simp] theorem s₁A6_a₁ : s₁A6 a₁A6 = 1 / a₁A6 := by rw [a₁A6_def]; exact mkInvA6_apply_gen 1
@[simp] theorem s₁A6_b : s₁A6 bA6 = a₁A6 * bA6 := by rw [bA6_def]; exact mkInvA6_apply_gen 2
@[simp] theorem s₁A6_f₀ :
    s₁A6 f₀A6 = f₀A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6) / (a₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6)) := by
  rw [f₀A6_def]; exact mkInvA6_apply_gen 3
@[simp] theorem s₁A6_f₁ :
    s₁A6 f₁A6 = a₁A6 * f₁A6 * (bA6 * f₀A6 * f₁A6 + a₀A6) / (bA6 * f₀A6 * f₁A6 + a₀A6 * a₁A6) := by
  rw [f₁A6_def]; exact mkInvA6_apply_gen 4
@[simp] theorem s₁A6_q : s₁A6 qA6 = qA6 := by
  rw [qA6_def, map_mul, s₁A6_a₀, s₁A6_a₁]; field_simp [a₁A6_ne_zero]
@[simp] theorem s₁A6_f₂ : s₁A6 f₂A6 = f₂A6 := by
  have hd1 := b_f₀_f₁_add_a₀_ne_zero
  have hd2 := b_f₀_f₁_add_a₀_a₁_ne_zero
  have hd1' : f₀A6 * bA6 * f₁A6 + a₀A6 ≠ 0 := by convert hd1 using 1; ring
  have hd2' : f₀A6 * bA6 * f₁A6 + a₀A6 * a₁A6 ≠ 0 := by convert hd2 using 1; ring
  rw [f₂A6_def, map_div₀, map_mul, map_one, s₁A6_f₀, s₁A6_f₁]
  field_simp [a₁A6_ne_zero, f₀A6_ne_zero, f₁A6_ne_zero, hd1, hd2, hd1', hd2']

private def w₀NumA6 : Fin 5 → PolyRing 5 :=
  mk5 1 1 (MvPolynomial.X 2) (MvPolynomial.X 0 * (MvPolynomial.X 3 + 1))
    (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 0)

private def w₀DenA6 : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 0)
    (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4)
    (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 * (MvPolynomial.X 3 + 1))

private def w₀VecA6 : Fin 5 → RatFuncA6 :=
  mk5 (1 / a₀A6) (1 / a₁A6) (bA6 / a₀A6) (a₀A6 * (f₀A6 + 1) / (bA6 * f₀A6 * f₁A6))
    ((bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (a₀A6 * bA6 * f₀A6 * (f₀A6 + 1)))

private lemma w₀VecA6_f0_add_one :
    a₀A6 * (f₀A6 + 1) / (bA6 * f₀A6 * f₁A6) + 1 =
      (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (bA6 * f₀A6 * f₁A6) := by
  field_simp [bA6_ne_zero, f₀A6_ne_zero, f₁A6_ne_zero]; ring

private lemma w₀VecA6_prod :
    (bA6 / a₀A6) * (a₀A6 * (f₀A6 + 1) / (bA6 * f₀A6 * f₁A6)) *
        ((bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (a₀A6 * bA6 * f₀A6 * (f₀A6 + 1))) =
      (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (a₀A6 * bA6 * f₀A6 ^ 2 * f₁A6) := by
  field_simp [a₀A6_ne_zero, bA6_ne_zero, f₀A6_ne_zero, f₁A6_ne_zero, f₀_add_one_ne_zero]

/-- Birational generator $w_0 \in \widetilde{W}((A_1+A_1')^{(1)})$
(Section 3.1 unnumbered display and Remark 3.1). -/
def w₀A6 : RatFuncA6 ≃+* RatFuncA6 :=
  mkInvA6 w₀NumA6 w₀DenA6 w₀VecA6
    (fun i ↦ by
      fin_cases i <;>
        simp [w₀NumA6, w₀DenA6, w₀VecA6, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6])
    (fun i ↦ poly5_ne_zero pt1A6 (by fin_cases i <;> simp [w₀DenA6, pt1A6]))
    (fun i ↦ by
      have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero; have hb := bA6_ne_zero
      have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
      have hd := b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero
      fin_cases i
      · simp [w₀DenA6, w₀VecA6, ha₀]
      · simp [w₀DenA6, w₀VecA6, ha₁]
      · simp [w₀DenA6, w₀VecA6, ha₀]
      · dsimp only [w₀DenA6, mk5]; simp only [evalRat5_mul, evalRat5_X]
        change w₀VecA6 2 * w₀VecA6 3 * w₀VecA6 4 ≠ 0
        dsimp only [w₀VecA6, mk5]
        rw [w₀VecA6_prod]
        exact div_ne_zero hd
          (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₀ hb) (pow_ne_zero 2 hf₀)) hf₁)
      · dsimp only [w₀DenA6, mk5]; simp only [evalRat5_mul, evalRat5_X, evalRat5_add, evalRat5_one]
        change w₀VecA6 0 * w₀VecA6 2 * w₀VecA6 3 * (w₀VecA6 3 + 1) ≠ 0
        dsimp only [w₀VecA6, mk5]
        have hv3 : a₀A6 * (f₀A6 + 1) / (bA6 * f₀A6 * f₁A6) ≠ 0 :=
          div_ne_zero (mul_ne_zero ha₀ hf₀1) (mul_ne_zero (mul_ne_zero hb hf₀) hf₁)
        rw [w₀VecA6_f0_add_one]
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (one_div_ne_zero ha₀) (div_ne_zero hb ha₀)) hv3)
          (div_ne_zero hd (mul_ne_zero (mul_ne_zero hb hf₀) hf₁)))
    (fun i ↦ by
      have ha₀ := a₀A6_ne_zero; have ha₁ := a₁A6_ne_zero; have hb := bA6_ne_zero
      have hf₀ := f₀A6_ne_zero; have hf₁ := f₁A6_ne_zero; have hf₀1 := f₀_add_one_ne_zero
      have hd := b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero
      fin_cases i
      · simp [w₀NumA6, w₀DenA6, w₀VecA6, gen0_A6]; field_simp [ha₀]
      · simp [w₀NumA6, w₀DenA6, w₀VecA6, gen1_A6]; field_simp [ha₁]
      · simp [w₀NumA6, w₀DenA6, w₀VecA6, gen2_A6]; field_simp [ha₀]
      · dsimp only [w₀NumA6, w₀DenA6, mk5]
        simp only [evalRat5_mul, evalRat5_X, evalRat5_add, evalRat5_one]
        change w₀VecA6 0 * (w₀VecA6 3 + 1) = f₀A6 * (w₀VecA6 2 * w₀VecA6 3 * w₀VecA6 4)
        dsimp only [w₀VecA6, mk5]
        rw [w₀VecA6_f0_add_one, w₀VecA6_prod]; field_simp [ha₀, hb, hf₀, hf₁, hd]
      · dsimp only [w₀NumA6, w₀DenA6, mk5]
        simp only [evalRat5_mul, evalRat5_X, evalRat5_add, evalRat5_one]
        change w₀VecA6 2 * w₀VecA6 3 * w₀VecA6 4 + w₀VecA6 0 * w₀VecA6 3 + w₀VecA6 0 =
          f₁A6 * (w₀VecA6 0 * w₀VecA6 2 * w₀VecA6 3 * (w₀VecA6 3 + 1))
        dsimp only [w₀VecA6, mk5]
        rw [w₀VecA6_f0_add_one, w₀VecA6_prod]; field_simp [ha₀, hb, hf₀, hf₁, hf₀1, hd]; ring)

theorem fixesC_w₀A6 : FixesC w₀A6 := mkInvA6_fixesC
@[simp] theorem w₀A6_const (z : ℂ) : w₀A6 (const 5 z) = const 5 z := fixesC_w₀A6.apply z
@[simp] theorem w₀A6_a₀ : w₀A6 a₀A6 = 1 / a₀A6 := by rw [a₀A6_def]; exact mkInvA6_apply_gen 0
@[simp] theorem w₀A6_a₁ : w₀A6 a₁A6 = 1 / a₁A6 := by rw [a₁A6_def]; exact mkInvA6_apply_gen 1
@[simp] theorem w₀A6_b : w₀A6 bA6 = bA6 / a₀A6 := by rw [bA6_def]; exact mkInvA6_apply_gen 2
@[simp] theorem w₀A6_f₀ : w₀A6 f₀A6 = a₀A6 * (f₀A6 + 1) / (bA6 * f₀A6 * f₁A6) := by
  rw [f₀A6_def]; exact mkInvA6_apply_gen 3
@[simp] theorem w₀A6_f₁ :
    w₀A6 f₁A6 = (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6) / (a₀A6 * bA6 * f₀A6 * (f₀A6 + 1)) := by
  rw [f₁A6_def]; exact mkInvA6_apply_gen 4
@[simp] theorem w₀A6_q : w₀A6 qA6 = 1 / qA6 := by
  rw [qA6_def, map_mul, w₀A6_a₀, w₀A6_a₁]; field_simp [a₀A6_ne_zero, a₁A6_ne_zero]

theorem w₀A6_f₂ :
    w₀A6 f₂A6 = bA6 ^ 2 * f₀A6 / (f₂A6 * (bA6 * f₀A6 * f₁A6 + a₀A6 * f₀A6 + a₀A6)) := by
  rw [f₂A6_def, map_div₀, map_mul, map_one, w₀A6_f₀, w₀A6_f₁]
  field_simp [a₀A6_ne_zero, bA6_ne_zero, f₀A6_ne_zero, f₁A6_ne_zero, f₀_add_one_ne_zero,
    b_f₀_f₁_add_a₀_f₀_add_a₀_ne_zero]

private def w₁NumA6 : Fin 5 → PolyRing 5 :=
  mk5 1 1 (MvPolynomial.X 2) (MvPolynomial.X 4) (MvPolynomial.X 3)

private def w₁DenA6 : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) 1 1

private def w₁VecA6 : Fin 5 → RatFuncA6 :=
  mk5 (1 / a₀A6) (1 / a₁A6) (bA6 / (a₀A6 ^ 2 * a₁A6)) f₁A6 f₀A6

/-- Birational generator $w_1 \in \widetilde{W}((A_1+A_1')^{(1)})$
(Section 3.1 unnumbered display and Remark 3.1). -/
def w₁A6 : RatFuncA6 ≃+* RatFuncA6 :=
  mkInvA6 w₁NumA6 w₁DenA6 w₁VecA6
    (fun i ↦ by
      fin_cases i <;>
        simp [w₁NumA6, w₁DenA6, w₁VecA6, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6])
    (fun i ↦ poly5_ne_zero pt11A6 (by fin_cases i <;> simp [w₁DenA6, pt11A6]))
    (fun i ↦ by fin_cases i <;> simp [w₁DenA6, w₁VecA6, a₀A6_ne_zero, a₁A6_ne_zero])
    (fun i ↦ by
      fin_cases i <;>
        simp [w₁NumA6, w₁DenA6, w₁VecA6, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6] <;>
        field_simp [a₀A6_ne_zero, a₁A6_ne_zero])

theorem fixesC_w₁A6 : FixesC w₁A6 := mkInvA6_fixesC
@[simp] theorem w₁A6_const (z : ℂ) : w₁A6 (const 5 z) = const 5 z := fixesC_w₁A6.apply z
@[simp] theorem w₁A6_a₀ : w₁A6 a₀A6 = 1 / a₀A6 := by rw [a₀A6_def]; exact mkInvA6_apply_gen 0
@[simp] theorem w₁A6_a₁ : w₁A6 a₁A6 = 1 / a₁A6 := by rw [a₁A6_def]; exact mkInvA6_apply_gen 1
@[simp] theorem w₁A6_b : w₁A6 bA6 = bA6 / (a₀A6 ^ 2 * a₁A6) := by
  rw [bA6_def]; exact mkInvA6_apply_gen 2
@[simp] theorem w₁A6_f₀ : w₁A6 f₀A6 = f₁A6 := by rw [f₀A6_def]; exact mkInvA6_apply_gen 3
@[simp] theorem w₁A6_f₁ : w₁A6 f₁A6 = f₀A6 := by rw [f₁A6_def]; exact mkInvA6_apply_gen 4
@[simp] theorem w₁A6_q : w₁A6 qA6 = 1 / qA6 := by
  rw [qA6_def, map_mul, w₁A6_a₀, w₁A6_a₁]; field_simp [a₀A6_ne_zero, a₁A6_ne_zero]
@[simp] theorem w₁A6_f₂ : w₁A6 f₂A6 = f₂A6 := by
  rw [f₂A6_def, map_div₀, map_mul, map_one, w₁A6_f₀, w₁A6_f₁]
  field_simp [f₀A6_ne_zero, f₁A6_ne_zero]

private def πNumA6 : Fin 5 → PolyRing 5 :=
  mk5 1 1 (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 0 * (MvPolynomial.X 3 + 1))

private def πDenA6 : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 0 * MvPolynomial.X 1) 1
    (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4)

private def πVecA6 : Fin 5 → RatFuncA6 :=
  mk5 (1 / a₁A6) (1 / a₀A6) (bA6 / (a₀A6 * a₁A6)) f₀A6 (a₀A6 * (f₀A6 + 1) / (bA6 * f₀A6 * f₁A6))

/-- Birational diagram automorphism $\pi \in \widetilde{W}((A_1+A_1')^{(1)})$
(Section 3.1 unnumbered display and Remark 3.1). -/
def πA6 : RatFuncA6 ≃+* RatFuncA6 :=
  mkInvA6 πNumA6 πDenA6 πVecA6
    (fun i ↦ by
      fin_cases i <;>
        simp [πNumA6, πDenA6, πVecA6, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6])
    (fun i ↦ poly5_ne_zero pt1A6 (by fin_cases i <;> simp [πDenA6, pt1A6]))
    (fun i ↦ by
      fin_cases i <;> simp [πDenA6, πVecA6, a₀A6_ne_zero, a₁A6_ne_zero, bA6_ne_zero,
        f₀A6_ne_zero, f₁A6_ne_zero, f₀_add_one_ne_zero])
    (fun i ↦ by
      fin_cases i <;>
        simp [πNumA6, πDenA6, πVecA6, gen0_A6, gen1_A6, gen2_A6, gen3_A6, gen4_A6] <;>
        field_simp [a₀A6_ne_zero, a₁A6_ne_zero, bA6_ne_zero, f₀A6_ne_zero, f₁A6_ne_zero,
          f₀_add_one_ne_zero])

theorem fixesC_πA6 : FixesC πA6 := mkInvA6_fixesC
@[simp] theorem πA6_const (z : ℂ) : πA6 (const 5 z) = const 5 z := fixesC_πA6.apply z
@[simp] theorem πA6_a₀ : πA6 a₀A6 = 1 / a₁A6 := by rw [a₀A6_def]; exact mkInvA6_apply_gen 0
@[simp] theorem πA6_a₁ : πA6 a₁A6 = 1 / a₀A6 := by rw [a₁A6_def]; exact mkInvA6_apply_gen 1
@[simp] theorem πA6_b : πA6 bA6 = bA6 / (a₀A6 * a₁A6) := by rw [bA6_def]; exact mkInvA6_apply_gen 2
@[simp] theorem πA6_f₀ : πA6 f₀A6 = f₀A6 := by rw [f₀A6_def]; exact mkInvA6_apply_gen 3
@[simp] theorem πA6_f₁ : πA6 f₁A6 = a₀A6 * (f₀A6 + 1) / (bA6 * f₀A6 * f₁A6) := by
  rw [f₁A6_def]; exact mkInvA6_apply_gen 4
@[simp] theorem πA6_q : πA6 qA6 = 1 / qA6 := by
  rw [qA6_def, map_mul, πA6_a₀, πA6_a₁]; field_simp [a₀A6_ne_zero, a₁A6_ne_zero]

theorem πA6_f₂ : πA6 f₂A6 = bA6 * f₁A6 / (a₀A6 * (f₀A6 + 1)) := by
  rw [f₂A6_def, map_div₀, map_mul, map_one, πA6_f₀, πA6_f₁]
  field_simp [a₀A6_ne_zero, bA6_ne_zero, f₀A6_ne_zero, f₁A6_ne_zero, f₀_add_one_ne_zero]

end GeneratorsA6

end Papers.arxiv_2503_06013
