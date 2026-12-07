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
# Birational Generators of $\widetilde{W}((A_2 + A_1)^{(1)})$

This module formalizes the coordinate ring and the seven birational generators
$s_0, s_1, s_2, \pi, w_0, w_1, r$ of the extended affine Weyl group
$\widetilde{W}((A_2 + A_1)^{(1)})$ acting on $\mathbb{C}(a_0, a_1, c, q, f_0, f_1)$
from Section 3.2 (`\label{subsection:proof_A5}`, Equations (3.23)–(3.26) and unnumbered
generator actions) of Nobutaka Nakazono's paper (`arXiv:2503.06013v4`). All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `RatFuncA5`: the rational function field $\mathbb{C}(a_0, a_1, c, q, f_0, f_1)$.
- `a₀A5`, `a₁A5`, `cA5`, `qA5`, `a₂A5`, `f₀A5`, `f₁A5`, `f₂A5` (with unfolding lemmas `a₀A5_def`,
  `a₁A5_def`, `cA5_def`, `qA5_def`, `a₂A5_def`, `f₀A5_def`, `f₁A5_def`, `f₂A5_def`),
  `a₀A5_mul_a₁A5_mul_a₂A5`, `f₀A5_mul_f₁A5_mul_f₂A5`, and nonvanishing lemmas `a₀A5_ne_zero`,
  `a₁A5_ne_zero`, `cA5_ne_zero`, `qA5_ne_zero`, `a₂A5_ne_zero`, `f₀A5_ne_zero`, `f₁A5_ne_zero`,
  `f₂A5_ne_zero`.
- `s₀A5`, `s₁A5`, `πA5`, `s₂A5`, `w₀A5`, `rA5`, `w₁A5`: the seven birational generators of
  $\widetilde{W}((A_2 + A_1)^{(1)})$, together with scalar invariance (`fixesC_*`) and coordinate
  evaluation lemmas.

## Source correspondence

- `\label{subsection:proof_A5}` (Section 3.2, Equations (3.23)–(3.26) and unnumbered displays):
  `RatFuncA5`, `a₀A5`, `a₁A5`, `cA5`, `qA5`, `a₂A5`, `f₀A5`, `f₁A5`, `f₂A5`, `s₀A5`, `s₁A5`, `πA5`,
  `s₂A5`, `w₀A5`, `rA5`, `w₁A5`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section CoordinatesA5

/-- The rational function field $\mathbb{C}(a_0, a_1, c, q, f_0, f_1)$ supporting the birational
representation of $\widetilde{W}((A_2 + A_1)^{(1)})$. -/
abbrev RatFuncA5 := RatFunc 6

/-- Parameter $a_0$ in `RatFuncA5`. -/
def a₀A5 : RatFuncA5 := gen 0
/-- Unfolding lemma for `a₀A5`. -/
theorem a₀A5_def : a₀A5 = gen 0 := by rfl
/-- Parameter $a_1$ in `RatFuncA5`. -/
def a₁A5 : RatFuncA5 := gen 1
/-- Unfolding lemma for `a₁A5`. -/
theorem a₁A5_def : a₁A5 = gen 1 := by rfl
/-- Parameter $c$ in `RatFuncA5`. -/
def cA5 : RatFuncA5 := gen 2
/-- Unfolding lemma for `cA5`. -/
theorem cA5_def : cA5 = gen 2 := by rfl
/-- Parameter $q$ in `RatFuncA5`. -/
def qA5 : RatFuncA5 := gen 3
/-- Unfolding lemma for `qA5`. -/
theorem qA5_def : qA5 = gen 3 := by rfl
/-- Parameter $a_2 = q / (a_0 a_1)$ determined by $a_0 a_1 a_2 = q$. -/
def a₂A5 : RatFuncA5 := qA5 / (a₀A5 * a₁A5)
/-- Unfolding lemma for `a₂A5`. -/
theorem a₂A5_def : a₂A5 = qA5 / (a₀A5 * a₁A5) := by rfl
/-- Variable $f_0$ in `RatFuncA5`. -/
def f₀A5 : RatFuncA5 := gen 4
/-- Unfolding lemma for `f₀A5`. -/
theorem f₀A5_def : f₀A5 = gen 4 := by rfl
/-- Variable $f_1$ in `RatFuncA5`. -/
def f₁A5 : RatFuncA5 := gen 5
/-- Unfolding lemma for `f₁A5`. -/
theorem f₁A5_def : f₁A5 = gen 5 := by rfl
/-- Variable $f_2 = q c^2 / (f_0 f_1)$ determined by $f_0 f_1 f_2 = q c^2$. -/
def f₂A5 : RatFuncA5 := qA5 * cA5 ^ 2 / (f₀A5 * f₁A5)
/-- Unfolding lemma for `f₂A5`. -/
theorem f₂A5_def : f₂A5 = qA5 * cA5 ^ 2 / (f₀A5 * f₁A5) := by rfl

theorem a₀A5_ne_zero : a₀A5 ≠ 0 := by rw [a₀A5_def]; exact gen_ne_zero 0
theorem a₁A5_ne_zero : a₁A5 ≠ 0 := by rw [a₁A5_def]; exact gen_ne_zero 1
theorem cA5_ne_zero : cA5 ≠ 0 := by rw [cA5_def]; exact gen_ne_zero 2
theorem qA5_ne_zero : qA5 ≠ 0 := by rw [qA5_def]; exact gen_ne_zero 3
theorem a₂A5_ne_zero : a₂A5 ≠ 0 := by
  rw [a₂A5_def]; exact div_ne_zero qA5_ne_zero (mul_ne_zero a₀A5_ne_zero a₁A5_ne_zero)
theorem f₀A5_ne_zero : f₀A5 ≠ 0 := by rw [f₀A5_def]; exact gen_ne_zero 4
theorem f₁A5_ne_zero : f₁A5 ≠ 0 := by rw [f₁A5_def]; exact gen_ne_zero 5
theorem f₂A5_ne_zero : f₂A5 ≠ 0 := by
  rw [f₂A5_def]
  exact div_ne_zero (mul_ne_zero qA5_ne_zero (pow_ne_zero 2 cA5_ne_zero))
    (mul_ne_zero f₀A5_ne_zero f₁A5_ne_zero)

/-- Parameter relation $a_0 a_1 a_2 = q$. -/
theorem a₀A5_mul_a₁A5_mul_a₂A5 : a₀A5 * a₁A5 * a₂A5 = qA5 := by
  rw [a₂A5_def]; field_simp [a₀A5_ne_zero, a₁A5_ne_zero]

/-- Variable relation $f_0 f_1 f_2 = q c^2$. -/
theorem f₀A5_mul_f₁A5_mul_f₂A5 : f₀A5 * f₁A5 * f₂A5 = qA5 * cA5 ^ 2 := by
  rw [f₂A5_def]; field_simp [f₀A5_ne_zero, f₁A5_ne_zero]

end CoordinatesA5

section GeneratorsA5

private def mk6 {α : Type*} (a b c d e f : α) : Fin 6 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f

@[simp] private lemma mk6_0 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 0 = a := rfl
@[simp] private lemma mk6_1 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 1 = b := rfl
@[simp] private lemma mk6_2 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 2 = c := rfl
@[simp] private lemma mk6_3 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 3 = d := rfl
@[simp] private lemma mk6_4 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 4 = e := rfl
@[simp] private lemma mk6_5 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 5 = f := rfl

private def poly6 (P : PolyRing 6) : RatFuncA5 := algebraMap (PolyRing 6) RatFuncA5 P

@[simp] private lemma poly6_X (i : Fin 6) : poly6 (MvPolynomial.X i) = gen i := by
  rw [poly6, gen_def]
@[simp] private lemma poly6_one : poly6 1 = 1 := map_one _
@[simp] private lemma poly6_add (P Q : PolyRing 6) :
    poly6 (P + Q) = poly6 P + poly6 Q := map_add _ P Q
@[simp] private lemma poly6_mul (P Q : PolyRing 6) :
    poly6 (P * Q) = poly6 P * poly6 Q := map_mul _ P Q
@[simp] private lemma poly6_pow (P : PolyRing 6) (n : ℕ) :
    poly6 (P ^ n) = poly6 P ^ n := map_pow _ P n

private lemma gen0_A5 : (gen 0 : RatFuncA5) = a₀A5 := a₀A5_def.symm
private lemma gen1_A5 : (gen 1 : RatFuncA5) = a₁A5 := a₁A5_def.symm
private lemma gen2_A5 : (gen 2 : RatFuncA5) = cA5 := cA5_def.symm
private lemma gen3_A5 : (gen 3 : RatFuncA5) = qA5 := qA5_def.symm
private lemma gen4_A5 : (gen 4 : RatFuncA5) = f₀A5 := f₀A5_def.symm
private lemma gen5_A5 : (gen 5 : RatFuncA5) = f₁A5 := f₁A5_def.symm

private def ptA5 : Fin 6 → ℂ := mk6 2 3 5 7 11 13
private def evalC6 (P : PolyRing 6) : ℂ := MvPolynomial.eval ptA5 P

@[simp] private lemma evalC6_X (i : Fin 6) :
    evalC6 (MvPolynomial.X i) = ptA5 i := MvPolynomial.eval_X _
@[simp] private lemma evalC6_one : evalC6 1 = 1 := map_one _
@[simp] private lemma evalC6_add (p q : PolyRing 6) :
    evalC6 (p + q) = evalC6 p + evalC6 q := map_add _ p q
@[simp] private lemma evalC6_mul (p q : PolyRing 6) :
    evalC6 (p * q) = evalC6 p * evalC6 q := map_mul _ p q
@[simp] private lemma evalC6_pow (p : PolyRing 6) (n : ℕ) :
    evalC6 (p ^ n) = evalC6 p ^ n := map_pow _ p n

private lemma polyA5_ne_zero {P : PolyRing 6} (h : evalC6 P ≠ 0) : P ≠ 0 :=
  poly_ne_zero_of_eval ptA5 h
private lemma ratA5_ne_zero {P : PolyRing 6} (h : evalC6 P ≠ 0) : poly6 P ≠ 0 :=
  rat_ne_zero_of_eval ptA5 h

private def evalRat6 (v : Fin 6 → RatFuncA5) (P : PolyRing 6) : RatFuncA5 :=
  MvPolynomial.eval₂ (algebraMap ℂ RatFuncA5) v P

@[simp] private lemma evalRat6_X (v : Fin 6 → RatFuncA5) (i : Fin 6) :
    evalRat6 v (MvPolynomial.X i) = v i := MvPolynomial.eval₂_X _ _ _
@[simp] private lemma evalRat6_one (v : Fin 6 → RatFuncA5) :
    evalRat6 v 1 = 1 := MvPolynomial.eval₂_one _ _
@[simp] private lemma evalRat6_add (v : Fin 6 → RatFuncA5) (p q : PolyRing 6) :
    evalRat6 v (p + q) = evalRat6 v p + evalRat6 v q := MvPolynomial.eval₂_add _ _
@[simp] private lemma evalRat6_mul (v : Fin 6 → RatFuncA5) (p q : PolyRing 6) :
    evalRat6 v (p * q) = evalRat6 v p * evalRat6 v q := MvPolynomial.eval₂_mul _ _
@[simp] private lemma evalRat6_pow (v : Fin 6 → RatFuncA5) (p : PolyRing 6) (n : ℕ) :
    evalRat6 v (p ^ n) = evalRat6 v p ^ n := MvPolynomial.eval₂_pow _ _

private def mkInvA5 (vNum vDen : Fin 6 → PolyRing 6) (v : Fin 6 → RatFuncA5)
    (hv : ∀ i : Fin 6, poly6 (vNum i) / poly6 (vDen i) = v i)
    (hvDen : ∀ i : Fin 6, vDen i ≠ 0)
    (hevalDen : ∀ i : Fin 6, evalRat6 v (vDen i) ≠ 0)
    (hinv : ∀ i : Fin 6, evalRat6 v (vNum i) = gen i * evalRat6 v (vDen i)) :
    RatFuncA5 ≃+* RatFuncA5 := by
  have hfun :
      (fun j ↦ algebraMap (PolyRing 6) RatFuncA5 (vNum j) /
        algebraMap (PolyRing 6) RatFuncA5 (vDen j)) = v := funext hv
  exact mkBiratInvolution vNum vDen hvDen
    (fun i ↦ by change evalRat6 _ (vDen i) ≠ 0; rw [hfun]; exact hevalDen i)
    (fun i ↦ by change evalRat6 _ (vNum i) = gen i * evalRat6 _ (vDen i); rw [hfun]; exact hinv i)

private lemma mkInvA5_apply_gen {vNum vDen v hv hvDen hevalDen hinv} (i : Fin 6) :
    mkInvA5 vNum vDen v hv hvDen hevalDen hinv (gen i) = v i := by
  dsimp only [mkInvA5]; rw [mkBiratInvolution_apply_gen]; exact hv i

private lemma mkInvA5_fixesC {vNum vDen v hv hvDen hevalDen hinv} :
    FixesC (mkInvA5 vNum vDen v hv hvDen hevalDen hinv) := mkBiratInvolution_fixesC

private def mkEquivA5 (vNum vDen wNum wDen : Fin 6 → PolyRing 6) (v w : Fin 6 → RatFuncA5)
    (hv : ∀ i : Fin 6, poly6 (vNum i) / poly6 (vDen i) = v i)
    (hw : ∀ i : Fin 6, poly6 (wNum i) / poly6 (wDen i) = w i)
    (hvDen : ∀ i : Fin 6, vDen i ≠ 0) (hwDen : ∀ i : Fin 6, wDen i ≠ 0)
    (heval_wDen : ∀ i : Fin 6, evalRat6 v (wDen i) ≠ 0)
    (heval_vDen : ∀ i : Fin 6, evalRat6 w (vDen i) ≠ 0)
    (h_wv : ∀ i : Fin 6, evalRat6 v (wNum i) = gen i * evalRat6 v (wDen i))
    (h_vw : ∀ i : Fin 6, evalRat6 w (vNum i) = gen i * evalRat6 w (vDen i)) :
    RatFuncA5 ≃+* RatFuncA5 := by
  have hfv :
      (fun j ↦ algebraMap (PolyRing 6) RatFuncA5 (vNum j) /
        algebraMap (PolyRing 6) RatFuncA5 (vDen j)) = v := funext hv
  have hfw :
      (fun j ↦ algebraMap (PolyRing 6) RatFuncA5 (wNum j) /
        algebraMap (PolyRing 6) RatFuncA5 (wDen j)) = w := funext hw
  exact mkBiratEquiv vNum vDen wNum wDen hvDen hwDen
    (fun i ↦ by change evalRat6 _ (wDen i) ≠ 0; rw [hfv]; exact heval_wDen i)
    (fun i ↦ by change evalRat6 _ (vDen i) ≠ 0; rw [hfw]; exact heval_vDen i)
    (fun i ↦ by change evalRat6 _ (wNum i) = gen i * evalRat6 _ (wDen i); rw [hfv]; exact h_wv i)
    (fun i ↦ by change evalRat6 _ (vNum i) = gen i * evalRat6 _ (vDen i); rw [hfw]; exact h_vw i)

private lemma mkEquivA5_apply_gen {vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw}
    (i : Fin 6) :
    mkEquivA5 vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw (gen i) = v i := by
  dsimp only [mkEquivA5]; rw [mkBiratEquiv_apply_gen]; exact hv i

private lemma mkEquivA5_fixesC {vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw} :
    FixesC (mkEquivA5 vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw) :=
  mkBiratEquiv_fixesC

private lemma poly_1_add_a₀f₀_ne_zero : (1 : RatFuncA5) + a₀A5 * f₀A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := 1 + MvPolynomial.X 0 * MvPolynomial.X 4) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen4_A5] using h

private lemma poly_a₀_add_f₀_ne_zero : a₀A5 + f₀A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 0 + MvPolynomial.X 4) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen4_A5] using h

private lemma poly_1_add_a₁f₁_ne_zero : (1 : RatFuncA5) + a₁A5 * f₁A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := 1 + MvPolynomial.X 1 * MvPolynomial.X 5) (by simp [ptA5]; norm_num)
  simpa [gen1_A5, gen5_A5] using h

private lemma poly_a₁_add_f₁_ne_zero : a₁A5 + f₁A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 1 + MvPolynomial.X 5) (by simp [ptA5]; norm_num)
  simpa [gen1_A5, gen5_A5] using h

private lemma poly_cycA_ne_zero : a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_cycF_ne_zero : a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 *
    MvPolynomial.X 5 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

private lemma poly_cycC_ne_zero :
    f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 *
    MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 *
    MvPolynomial.X 5) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

private lemma poly_1_cyc_ne_zero :
    (1 : RatFuncA5) + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := 1 + MvPolynomial.X 0 * MvPolynomial.X 4 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_w1_den0_ne_zero :
    a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 + a₀A5 * qA5 ^ 2 * cA5 ^ 2 * f₀A5 ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 *
    MvPolynomial.X 5 + MvPolynomial.X 3 ^ 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 *
    MvPolynomial.X 3 ^ 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 4) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] using h

private lemma poly_w1_num1_ne_zero :
    a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 0 *
    MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 3 ^ 2 *
    MvPolynomial.X 2 ^ 2) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] using h

private def s₀NumA5 : Fin 6 → PolyRing 6 :=
  mk6 1 (MvPolynomial.X 1 * MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)
    (MvPolynomial.X 4) (MvPolynomial.X 5 * (MvPolynomial.X 0 + MvPolynomial.X 4))
private def s₀DenA5 : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 0) 1 1 1 1 (1 + MvPolynomial.X 0 * MvPolynomial.X 4)
private def s₀VecA5 : Fin 6 → RatFuncA5 :=
  mk6 a₀A5⁻¹ (a₁A5 * a₀A5) cA5 qA5 f₀A5 (f₁A5 * (a₀A5 + f₀A5) / (1 + a₀A5 * f₀A5))

/-- Birational generator $s_0$ of $\widetilde{W}((A_2 + A_1)^{(1)})$ (Section 3.2). -/
def s₀A5 : RatFuncA5 ≃+* RatFuncA5 :=
  mkInvA5 s₀NumA5 s₀DenA5 s₀VecA5
    (fun i ↦ by
      fin_cases i <;> simp [s₀NumA5, s₀DenA5, s₀VecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5])
    (fun i ↦ polyA5_ne_zero
      (by fin_cases i <;> dsimp only <;> simp [s₀DenA5, mk6, ptA5]; norm_num))
    (fun i ↦ by
      fin_cases i
      · simp [s₀DenA5, s₀VecA5, a₀A5_ne_zero]
      · simp [s₀DenA5, s₀VecA5]
      · simp [s₀DenA5, s₀VecA5]
      · simp [s₀DenA5, s₀VecA5]
      · simp [s₀DenA5, s₀VecA5]
      · dsimp only [s₀DenA5, mk6]; simp only [evalRat6_add, evalRat6_one, evalRat6_mul, evalRat6_X]
        change (1 : RatFuncA5) + s₀VecA5 0 * s₀VecA5 4 ≠ 0
        dsimp only [s₀VecA5, mk6]
        have h1 : (1 : RatFuncA5) + a₀A5⁻¹ * f₀A5 = (a₀A5 + f₀A5) / a₀A5 :=
          by field_simp [a₀A5_ne_zero]
        rw [h1]; exact div_ne_zero poly_a₀_add_f₀_ne_zero a₀A5_ne_zero)
    (fun i ↦ by
      fin_cases i <;> simp [s₀NumA5, s₀DenA5, s₀VecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] <;>
        field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero])

theorem fixesC_s₀A5 : FixesC s₀A5 := mkInvA5_fixesC
@[simp] theorem s₀A5_const (z : ℂ) : s₀A5 (const 6 z) = const 6 z := fixesC_s₀A5.apply z
@[simp] theorem s₀A5_a₀ : s₀A5 a₀A5 = a₀A5⁻¹ := by rw [a₀A5_def]; exact mkInvA5_apply_gen 0
@[simp] theorem s₀A5_a₁ : s₀A5 a₁A5 = a₁A5 * a₀A5 := by rw [a₁A5_def]; exact mkInvA5_apply_gen 1
@[simp] theorem s₀A5_c : s₀A5 cA5 = cA5 := by rw [cA5_def]; exact mkInvA5_apply_gen 2
@[simp] theorem s₀A5_q : s₀A5 qA5 = qA5 := by rw [qA5_def]; exact mkInvA5_apply_gen 3
@[simp] theorem s₀A5_f₀ : s₀A5 f₀A5 = f₀A5 := by rw [f₀A5_def]; exact mkInvA5_apply_gen 4
@[simp] theorem s₀A5_f₁ : s₀A5 f₁A5 = f₁A5 * (a₀A5 + f₀A5) / (1 + a₀A5 * f₀A5) := by
  rw [f₁A5_def]; exact mkInvA5_apply_gen 5
@[simp] theorem s₀A5_a₂ : s₀A5 a₂A5 = a₂A5 * a₀A5 := by
  rw [a₂A5_def, map_div₀, map_mul, s₀A5_q, s₀A5_a₀, s₀A5_a₁]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero]
@[simp] theorem s₀A5_f₂ : s₀A5 f₂A5 = f₂A5 * (1 + a₀A5 * f₀A5) / (a₀A5 + f₀A5) := by
  rw [f₂A5_def, map_div₀, map_mul, map_pow, map_mul, s₀A5_q, s₀A5_c, s₀A5_f₀, s₀A5_f₁]
  field_simp [f₀A5_ne_zero, f₁A5_ne_zero, poly_1_add_a₀f₀_ne_zero, poly_a₀_add_f₀_ne_zero]

private def s₁NumA5 : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 0 * MvPolynomial.X 1) 1 (MvPolynomial.X 2) (MvPolynomial.X 3)
    (MvPolynomial.X 4 * (1 + MvPolynomial.X 1 * MvPolynomial.X 5)) (MvPolynomial.X 5)
private def s₁DenA5 : Fin 6 → PolyRing 6 :=
  mk6 1 (MvPolynomial.X 1) 1 1 (MvPolynomial.X 1 + MvPolynomial.X 5) 1
private def s₁VecA5 : Fin 6 → RatFuncA5 :=
  mk6 (a₀A5 * a₁A5) a₁A5⁻¹ cA5 qA5 (f₀A5 * (1 + a₁A5 * f₁A5) / (a₁A5 + f₁A5)) f₁A5

/-- Birational generator $s_1$ of $\widetilde{W}((A_2 + A_1)^{(1)})$ (Section 3.2). -/
def s₁A5 : RatFuncA5 ≃+* RatFuncA5 :=
  mkInvA5 s₁NumA5 s₁DenA5 s₁VecA5
    (fun i ↦ by
      fin_cases i <;> simp [s₁NumA5, s₁DenA5, s₁VecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5])
    (fun i ↦ polyA5_ne_zero
      (by fin_cases i <;> dsimp only <;> simp [s₁DenA5, mk6, ptA5]; norm_num))
    (fun i ↦ by
      fin_cases i
      · simp [s₁DenA5, s₁VecA5]
      · simp [s₁DenA5, s₁VecA5, a₁A5_ne_zero]
      · simp [s₁DenA5, s₁VecA5]
      · simp [s₁DenA5, s₁VecA5]
      · dsimp only [s₁DenA5, mk6]; simp only [evalRat6_add, evalRat6_X]
        change s₁VecA5 1 + s₁VecA5 5 ≠ 0
        dsimp only [s₁VecA5, mk6]
        have h1 : a₁A5⁻¹ + f₁A5 = (1 + a₁A5 * f₁A5) / a₁A5 := by field_simp [a₁A5_ne_zero]
        rw [h1]; exact div_ne_zero poly_1_add_a₁f₁_ne_zero a₁A5_ne_zero
      · simp [s₁DenA5, s₁VecA5])
    (fun i ↦ by
      fin_cases i <;> simp [s₁NumA5, s₁DenA5, s₁VecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] <;>
        field_simp [a₁A5_ne_zero, poly_a₁_add_f₁_ne_zero])

theorem fixesC_s₁A5 : FixesC s₁A5 := mkInvA5_fixesC
@[simp] theorem s₁A5_const (z : ℂ) : s₁A5 (const 6 z) = const 6 z := fixesC_s₁A5.apply z
@[simp] theorem s₁A5_a₀ : s₁A5 a₀A5 = a₀A5 * a₁A5 := by rw [a₀A5_def]; exact mkInvA5_apply_gen 0
@[simp] theorem s₁A5_a₁ : s₁A5 a₁A5 = a₁A5⁻¹ := by rw [a₁A5_def]; exact mkInvA5_apply_gen 1
@[simp] theorem s₁A5_c : s₁A5 cA5 = cA5 := by rw [cA5_def]; exact mkInvA5_apply_gen 2
@[simp] theorem s₁A5_q : s₁A5 qA5 = qA5 := by rw [qA5_def]; exact mkInvA5_apply_gen 3
@[simp] theorem s₁A5_f₀ : s₁A5 f₀A5 = f₀A5 * (1 + a₁A5 * f₁A5) / (a₁A5 + f₁A5) := by
  rw [f₀A5_def]; exact mkInvA5_apply_gen 4
@[simp] theorem s₁A5_f₁ : s₁A5 f₁A5 = f₁A5 := by rw [f₁A5_def]; exact mkInvA5_apply_gen 5
@[simp] theorem s₁A5_a₂ : s₁A5 a₂A5 = a₂A5 * a₁A5 := by
  rw [a₂A5_def, map_div₀, map_mul, s₁A5_q, s₁A5_a₀, s₁A5_a₁]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero]
@[simp] theorem s₁A5_f₂ : s₁A5 f₂A5 = f₂A5 * (a₁A5 + f₁A5) / (1 + a₁A5 * f₁A5) := by
  rw [f₂A5_def, map_div₀, map_mul, map_pow, map_mul, s₁A5_q, s₁A5_c, s₁A5_f₀, s₁A5_f₁]
  field_simp [f₀A5_ne_zero, f₁A5_ne_zero, poly_1_add_a₁f₁_ne_zero, poly_a₁_add_f₁_ne_zero]

private def πNumA5 : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 1) (MvPolynomial.X 3) (MvPolynomial.X 2) (MvPolynomial.X 3)
    (MvPolynomial.X 5) (MvPolynomial.X 3 * MvPolynomial.X 2 ^ 2)
private def πDenA5 : Fin 6 → PolyRing 6 :=
  mk6 1 (MvPolynomial.X 0 * MvPolynomial.X 1) 1 1 1 (MvPolynomial.X 4 * MvPolynomial.X 5)
private def πInvNumA5 : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 3) (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)
    (MvPolynomial.X 3 * MvPolynomial.X 2 ^ 2) (MvPolynomial.X 4)
private def πInvDenA5 : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 0 * MvPolynomial.X 1) 1 1 1 (MvPolynomial.X 4 * MvPolynomial.X 5) 1
private def πVecA5 : Fin 6 → RatFuncA5 := mk6 a₁A5 a₂A5 cA5 qA5 f₁A5 f₂A5
private def πInvVecA5 : Fin 6 → RatFuncA5 :=
  mk6 (qA5 / (a₀A5 * a₁A5)) a₀A5 cA5 qA5 (qA5 * cA5 ^ 2 / (f₀A5 * f₁A5)) f₀A5

/-- Birational diagram automorphism $\pi$ of $\widetilde{W}((A_2 + A_1)^{(1)})$ (Section 3.2). -/
def πA5 : RatFuncA5 ≃+* RatFuncA5 :=
  mkEquivA5 πNumA5 πDenA5 πInvNumA5 πInvDenA5 πVecA5 πInvVecA5
    (fun i ↦ by
      fin_cases i <;> simp [πNumA5, πDenA5, πVecA5, ← a₂A5_def, ← f₂A5_def,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5])
    (fun i ↦ by
      fin_cases i <;> simp [πInvNumA5, πInvDenA5, πInvVecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5])
    (fun i ↦ polyA5_ne_zero (by fin_cases i <;> simp [πDenA5, ptA5]))
    (fun i ↦ polyA5_ne_zero (by fin_cases i <;> simp [πInvDenA5, ptA5]))
    (fun i ↦ by fin_cases i <;> simp [πInvDenA5, πVecA5, a₁A5_ne_zero, a₂A5_ne_zero,
      f₁A5_ne_zero, f₂A5_ne_zero])
    (fun i ↦ by fin_cases i <;> simp [πDenA5, πInvVecA5, a₀A5_ne_zero, a₁A5_ne_zero,
      cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero])
    (fun i ↦ by
      fin_cases i <;> simp [πInvNumA5, πInvDenA5, πVecA5, a₂A5_def, f₂A5_def,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] <;>
        field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero,
          f₀A5_ne_zero, f₁A5_ne_zero])
    (fun i ↦ by
      fin_cases i <;> simp [πNumA5, πDenA5, πInvVecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] <;>
        field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero,
          f₀A5_ne_zero, f₁A5_ne_zero])

theorem fixesC_πA5 : FixesC πA5 := mkEquivA5_fixesC
@[simp] theorem πA5_const (z : ℂ) : πA5 (const 6 z) = const 6 z := fixesC_πA5.apply z
@[simp] theorem πA5_a₀ : πA5 a₀A5 = a₁A5 := by rw [a₀A5_def]; exact mkEquivA5_apply_gen 0
@[simp] theorem πA5_a₁ : πA5 a₁A5 = a₂A5 := by rw [a₁A5_def]; exact mkEquivA5_apply_gen 1
@[simp] theorem πA5_c : πA5 cA5 = cA5 := by rw [cA5_def]; exact mkEquivA5_apply_gen 2
@[simp] theorem πA5_q : πA5 qA5 = qA5 := by rw [qA5_def]; exact mkEquivA5_apply_gen 3
@[simp] theorem πA5_f₀ : πA5 f₀A5 = f₁A5 := by rw [f₀A5_def]; exact mkEquivA5_apply_gen 4
@[simp] theorem πA5_f₁ : πA5 f₁A5 = f₂A5 := by rw [f₁A5_def]; exact mkEquivA5_apply_gen 5
@[simp] theorem πA5_a₂ : πA5 a₂A5 = a₀A5 := by
  rw [a₂A5_def, map_div₀, map_mul, πA5_q, πA5_a₀, πA5_a₁, a₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, qA5_ne_zero]
@[simp] theorem πA5_f₂ : πA5 f₂A5 = f₀A5 := by
  rw [f₂A5_def, map_div₀, map_mul, map_pow, map_mul, πA5_q, πA5_c, πA5_f₀, πA5_f₁, f₂A5_def]
  field_simp [cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]

/-- Birational generator $s_2 = \pi s_1 \pi^2$ of $\widetilde{W}((A_2 + A_1)^{(1)})$
(Section 3.2). -/
def s₂A5 : RatFuncA5 ≃+* RatFuncA5 := compAut πA5 (compAut s₁A5 (compAut πA5 πA5))
/-- Unfolding lemma for `s₂A5`. -/
theorem s₂A5_def : s₂A5 = compAut πA5 (compAut s₁A5 (compAut πA5 πA5)) := by rfl

theorem fixesC_s₂A5 : FixesC s₂A5 := by
  rw [s₂A5_def]
  exact fixesC_comp fixesC_πA5 (fixesC_comp fixesC_s₁A5 (fixesC_comp fixesC_πA5 fixesC_πA5))

@[simp] theorem s₂A5_const (z : ℂ) : s₂A5 (const 6 z) = const 6 z := fixesC_s₂A5.apply z
@[simp] theorem s₂A5_a₀ : s₂A5 a₀A5 = a₀A5 * a₂A5 := by
  dsimp only [s₂A5]; simp only [compAut_apply, πA5_a₀, πA5_a₁, s₁A5_a₂, map_mul, πA5_a₂]
@[simp] theorem s₂A5_a₁ : s₂A5 a₁A5 = a₁A5 * a₂A5 := by
  dsimp only [s₂A5]; simp only [compAut_apply, πA5_a₁, πA5_a₂, s₁A5_a₀, map_mul, πA5_a₀]
@[simp] theorem s₂A5_a₂ : s₂A5 a₂A5 = a₂A5⁻¹ := by
  dsimp only [s₂A5]; simp only [compAut_apply, πA5_a₂, πA5_a₀, s₁A5_a₁, map_inv₀, πA5_a₁]
@[simp] theorem s₂A5_c : s₂A5 cA5 = cA5 := by
  dsimp only [s₂A5]; simp only [compAut_apply, πA5_c, s₁A5_c]
@[simp] theorem s₂A5_q : s₂A5 qA5 = qA5 := by
  dsimp only [s₂A5]; simp only [compAut_apply, πA5_q, s₁A5_q]
@[simp] theorem s₂A5_f₀ : s₂A5 f₀A5 = f₀A5 * (a₂A5 + f₂A5) / (1 + a₂A5 * f₂A5) := by
  dsimp only [s₂A5]
  simp only [compAut_apply, πA5_f₀, πA5_f₁, s₁A5_f₂, map_div₀, map_mul, map_add, map_one,
    πA5_f₂, πA5_a₁]
@[simp] theorem s₂A5_f₁ : s₂A5 f₁A5 = f₁A5 * (1 + a₂A5 * f₂A5) / (a₂A5 + f₂A5) := by
  dsimp only [s₂A5]
  simp only [compAut_apply, πA5_f₁, πA5_f₂, s₁A5_f₀, map_div₀, map_mul, map_add, map_one,
    πA5_f₀, πA5_a₁]
@[simp] theorem s₂A5_f₂ : s₂A5 f₂A5 = f₂A5 := by
  dsimp only [s₂A5]; simp only [compAut_apply, πA5_f₂, πA5_f₀, s₁A5_f₁, πA5_f₁]

private def w₀NumA5 : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 0) (MvPolynomial.X 1) 1 (MvPolynomial.X 3)
    (MvPolynomial.X 4 * (MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2))
    (MvPolynomial.X 5 * (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 5 +
      MvPolynomial.X 4 * MvPolynomial.X 5))
private def w₀DenA5 : Fin 6 → PolyRing 6 :=
  mk6 1 1 (MvPolynomial.X 2) 1
    (MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5))
    (MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 * MvPolynomial.X 1 *
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5)
private def w₀VecA5 : Fin 6 → RatFuncA5 :=
  mk6 a₀A5 a₁A5 cA5⁻¹ qA5
    ((f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2)) /
      (cA5 ^ 2 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)))
    ((f₁A5 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)) /
      (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5))

private lemma poly_w0_ev4_ne_zero :
    cA5 ^ 2 * (a₀A5 * a₁A5) * (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) +
      cA5 ^ 2 * (a₀A5 * f₁A5) * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) +
      f₀A5 * f₁A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 0 * MvPolynomial.X 1) *
    (MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 * MvPolynomial.X 1 *
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5) +
    MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 0 * MvPolynomial.X 5) * (MvPolynomial.X 0 *
      MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 *
      MvPolynomial.X 5) + MvPolynomial.X 4 * MvPolynomial.X 5 * (MvPolynomial.X 0 *
      MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 *
      MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2)) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

private lemma poly_w0_ev5_ne_zero :
    f₀A5 * f₁A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) +
      a₀A5 * a₁A5 * (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) +
      a₀A5 * f₁A5 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) ≠ 0 := by
  have h := ratA5_ne_zero (P := MvPolynomial.X 4 * MvPolynomial.X 5 * (MvPolynomial.X 0 *
    MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 * MvPolynomial.X 1 *
      MvPolynomial.X 2 ^ 2) + MvPolynomial.X 0 * MvPolynomial.X 1 *
    (MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 * MvPolynomial.X 1 *
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5) +
    MvPolynomial.X 0 * MvPolynomial.X 5 * (MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5))
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

/-- Birational generator $w_0$ of $\widetilde{W}((A_2 + A_1)^{(1)})$ (Section 3.2). -/
def w₀A5 : RatFuncA5 ≃+* RatFuncA5 :=
  mkInvA5 w₀NumA5 w₀DenA5 w₀VecA5
    (fun i ↦ by
      fin_cases i <;> simp [w₀NumA5, w₀DenA5, w₀VecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5])
    (fun i ↦ polyA5_ne_zero (by fin_cases i <;> simp [w₀DenA5, ptA5] <;> norm_num))
    (fun i ↦ by
      have hdA := poly_cycA_ne_zero
      have hdC := poly_cycC_ne_zero
      have hdA' : f₀A5 * f₁A5 + f₁A5 * a₀A5 + a₀A5 * a₁A5 ≠ 0 := by convert hdA using 1; ring
      have hdC' : f₀A5 * f₁A5 + f₁A5 * a₀A5 * cA5 ^ 2 + a₀A5 * a₁A5 * cA5 ^ 2 ≠ 0 := by
        convert hdC using 1; ring
      have hc := cA5_ne_zero
      fin_cases i
      · simp [w₀DenA5, w₀VecA5]
      · simp [w₀DenA5, w₀VecA5]
      · simp [w₀DenA5, w₀VecA5, hc]
      · simp [w₀DenA5, w₀VecA5]
      · dsimp only [w₀DenA5, mk6]
        simp only [evalRat6_mul, evalRat6_pow, evalRat6_X, evalRat6_add]
        change w₀VecA5 2 ^ 2 * (w₀VecA5 0 * w₀VecA5 1 + w₀VecA5 0 * w₀VecA5 5 +
          w₀VecA5 4 * w₀VecA5 5) ≠ 0
        dsimp only [w₀VecA5, mk6]
        intro hz
        have hmul := congrArg (· * (cA5 ^ 4 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) *
          (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5))) hz
        rw [zero_mul] at hmul
        set DA := a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5
        set DC := f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5
        have hDA : DA ≠ 0 := hdA
        have hDC : DC ≠ 0 := hdC
        change (cA5⁻¹ ^ 2 * (a₀A5 * a₁A5 + a₀A5 * (f₁A5 * DA / DC) +
              (f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) /
                (cA5 ^ 2 * DA)) * (f₁A5 * DA / DC))) * (cA5 ^ 4 * DA * DC) = 0 at hmul
        have hnum_eq :
            (cA5⁻¹ ^ 2 * (a₀A5 * a₁A5 + a₀A5 * (f₁A5 * DA / DC) +
              (f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) /
                (cA5 ^ 2 * DA)) * (f₁A5 * DA / DC))) * (cA5 ^ 4 * DA * DC) =
            (cA5 ^ 2 * (a₀A5 * a₁A5) * DC + cA5 ^ 2 * (a₀A5 * f₁A5) * DA +
              f₀A5 * f₁A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2)) * DA := by
          rw [inv_pow]; field_simp [hc, hDA, hDC]
        rw [hnum_eq, mul_eq_zero] at hmul
        exact poly_w0_ev4_ne_zero (hmul.resolve_right hDA)
      · dsimp only [w₀DenA5, mk6]
        simp only [evalRat6_mul, evalRat6_pow, evalRat6_X, evalRat6_add]
        change w₀VecA5 4 * w₀VecA5 5 + w₀VecA5 0 * w₀VecA5 1 * w₀VecA5 2 ^ 2 +
          w₀VecA5 0 * w₀VecA5 2 ^ 2 * w₀VecA5 5 ≠ 0
        dsimp only [w₀VecA5, mk6]
        intro hz
        have hmul := congrArg (· * (cA5 ^ 4 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) *
          (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5))) hz
        rw [zero_mul] at hmul
        set DA := a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5
        set DC := f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5
        have hDA : DA ≠ 0 := hdA
        have hDC : DC ≠ 0 := hdC
        change ((f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) /
                (cA5 ^ 2 * DA)) * (f₁A5 * DA / DC) +
              a₀A5 * a₁A5 * cA5⁻¹ ^ 2 +
              a₀A5 * cA5⁻¹ ^ 2 * (f₁A5 * DA / DC)) * (cA5 ^ 4 * DA * DC) = 0 at hmul
        have hnum_eq :
            ((f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) /
                (cA5 ^ 2 * DA)) * (f₁A5 * DA / DC) +
              a₀A5 * a₁A5 * cA5⁻¹ ^ 2 +
              a₀A5 * cA5⁻¹ ^ 2 * (f₁A5 * DA / DC)) * (cA5 ^ 4 * DA * DC) =
            (f₀A5 * f₁A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) +
              a₀A5 * a₁A5 * DC + a₀A5 * f₁A5 * DA) * (cA5 ^ 2 * DA) := by
          rw [inv_pow]; field_simp [hc, hDA, hDC]
        rw [hnum_eq, mul_eq_zero] at hmul
        exact poly_w0_ev5_ne_zero (hmul.resolve_right (mul_ne_zero (pow_ne_zero 2 hc) hDA)))
    (fun i ↦ by
      fin_cases i
      · simp only [w₀NumA5, w₀DenA5, w₀VecA5, mk6, evalRat6_X, evalRat6_one, a₀A5_def]
        field_simp; rfl
      · simp only [w₀NumA5, w₀DenA5, w₀VecA5, mk6, evalRat6_X, evalRat6_one, a₁A5_def]
        field_simp; rfl
      · simp only [w₀NumA5, w₀DenA5, w₀VecA5, mk6, evalRat6_X, evalRat6_one]
        rw [show (gen ⟨2, by decide⟩ : RatFuncA5) = cA5 from gen2_A5]
        field_simp [cA5_ne_zero]
      · simp only [w₀NumA5, w₀DenA5, w₀VecA5, mk6, evalRat6_X, evalRat6_one, qA5_def]
        field_simp; rfl
      · simp only [w₀NumA5, w₀DenA5, w₀VecA5, mk6, evalRat6_mul, evalRat6_pow, evalRat6_X,
          evalRat6_add, inv_pow]
        change _ = f₀A5 * _
        set DA := a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5
        set DC := f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5
        have hDA : DA ≠ 0 := poly_cycA_ne_zero
        have hDC : DC ≠ 0 := poly_cycC_ne_zero
        field_simp [cA5_ne_zero, hDA, hDC]; ring
      · simp only [w₀NumA5, w₀DenA5, w₀VecA5, mk6, evalRat6_mul, evalRat6_pow, evalRat6_X,
          evalRat6_add, inv_pow]
        change _ = f₁A5 * _
        set DA := a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5
        set DC := f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5
        have hDA : DA ≠ 0 := poly_cycA_ne_zero
        have hDC : DC ≠ 0 := poly_cycC_ne_zero
        field_simp [cA5_ne_zero, hDA, hDC]; ring)

theorem fixesC_w₀A5 : FixesC w₀A5 := mkInvA5_fixesC
@[simp] theorem w₀A5_const (z : ℂ) : w₀A5 (const 6 z) = const 6 z := fixesC_w₀A5.apply z
@[simp] theorem w₀A5_a₀ : w₀A5 a₀A5 = a₀A5 := by rw [a₀A5_def]; exact mkInvA5_apply_gen 0
@[simp] theorem w₀A5_a₁ : w₀A5 a₁A5 = a₁A5 := by rw [a₁A5_def]; exact mkInvA5_apply_gen 1
@[simp] theorem w₀A5_c : w₀A5 cA5 = cA5⁻¹ := by rw [cA5_def]; exact mkInvA5_apply_gen 2
@[simp] theorem w₀A5_q : w₀A5 qA5 = qA5 := by rw [qA5_def]; exact mkInvA5_apply_gen 3
@[simp] theorem w₀A5_a₂ : w₀A5 a₂A5 = a₂A5 := by
  rw [a₂A5_def, map_div₀, map_mul, w₀A5_q, w₀A5_a₀, w₀A5_a₁]

private lemma w₀A5_f₀_raw :
    w₀A5 f₀A5 = (f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2)) /
      (cA5 ^ 2 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)) := by
  rw [f₀A5_def]; exact mkInvA5_apply_gen 4

private lemma w₀A5_f₁_raw :
    w₀A5 f₁A5 = (f₁A5 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)) /
      (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) := by
  rw [f₁A5_def]; exact mkInvA5_apply_gen 5

@[simp] theorem w₀A5_f₀ :
    w₀A5 f₀A5 = (a₀A5 * a₁A5 * (a₂A5 * a₀A5 + a₂A5 * f₀A5 + f₂A5 * f₀A5)) /
      (f₂A5 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)) := by
  rw [w₀A5_f₀_raw, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_cycA_ne_zero, poly_cycF_ne_zero]

@[simp] theorem w₀A5_f₁ :
    w₀A5 f₁A5 = (a₁A5 * a₂A5 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)) /
      (f₀A5 * (a₁A5 * a₂A5 + a₁A5 * f₂A5 + f₁A5 * f₂A5)) := by
  rw [w₀A5_f₁_raw, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_cycA_ne_zero, poly_cycC_ne_zero]

@[simp] theorem w₀A5_f₂ :
    w₀A5 f₂A5 = (a₂A5 * a₀A5 * (a₁A5 * a₂A5 + a₁A5 * f₂A5 + f₁A5 * f₂A5)) /
      (f₁A5 * (a₂A5 * a₀A5 + a₂A5 * f₀A5 + f₂A5 * f₀A5)) := by
  have hnum_eq : a₂A5 * a₀A5 + a₂A5 * f₀A5 + f₂A5 * f₀A5 =
      (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) * qA5 / (a₀A5 * a₁A5 * f₁A5) := by
    rw [a₂A5_def, f₂A5_def]
    field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]
  have hden_eq : a₁A5 * a₂A5 + a₁A5 * f₂A5 + f₁A5 * f₂A5 =
      (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) * qA5 /
        (a₀A5 * f₀A5 * f₁A5) := by
    rw [a₂A5_def, f₂A5_def]
    field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]
  have hF' : a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * f₁A5 + f₁A5 * f₀A5 ≠ 0 := by
    convert poly_cycF_ne_zero using 1; ring
  have hC' : a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5 + f₁A5 * f₀A5 ≠ 0 := by
    convert poly_cycC_ne_zero using 1; ring
  rw [hnum_eq, hden_eq, f₂A5_def, map_div₀, map_mul, map_pow, map_mul, w₀A5_q, w₀A5_c,
    w₀A5_f₀_raw, w₀A5_f₁_raw, a₂A5_def]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 a₀A5_ne_zero) (pow_ne_zero 2 a₁A5_ne_zero))
    (pow_ne_zero 2 cA5_ne_zero)) (mul_ne_zero f₀A5_ne_zero f₁A5_ne_zero))
    (mul_ne_zero (mul_ne_zero poly_cycA_ne_zero poly_cycF_ne_zero) poly_cycC_ne_zero))
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_cycA_ne_zero, poly_cycF_ne_zero, poly_cycC_ne_zero, hF', hC']

private def rNumA5 : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 0) (MvPolynomial.X 1) 1 (MvPolynomial.X 3) 1 1
private def rDenA5 : Fin 6 → PolyRing 6 :=
  mk6 1 1 (MvPolynomial.X 3 * MvPolynomial.X 2) 1 (MvPolynomial.X 4) (MvPolynomial.X 5)
private def rVecA5 : Fin 6 → RatFuncA5 :=
  mk6 a₀A5 a₁A5 (qA5 * cA5)⁻¹ qA5 f₀A5⁻¹ f₁A5⁻¹

/-- Birational diagram automorphism $r$ of $\widetilde{W}((A_2 + A_1)^{(1)})$ (Section 3.2). -/
def rA5 : RatFuncA5 ≃+* RatFuncA5 :=
  mkInvA5 rNumA5 rDenA5 rVecA5
    (fun i ↦ by
      fin_cases i <;> simp [rNumA5, rDenA5, rVecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5])
    (fun i ↦ polyA5_ne_zero (by fin_cases i <;> simp [rDenA5, ptA5]))
    (fun i ↦ by fin_cases i <;> simp [rDenA5, rVecA5, cA5_ne_zero, qA5_ne_zero,
      f₀A5_ne_zero, f₁A5_ne_zero])
    (fun i ↦ by
      fin_cases i <;> simp [rNumA5, rDenA5, rVecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] <;>
      field_simp [cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero])

theorem fixesC_rA5 : FixesC rA5 := mkInvA5_fixesC
@[simp] theorem rA5_const (z : ℂ) : rA5 (const 6 z) = const 6 z := fixesC_rA5.apply z
@[simp] theorem rA5_a₀ : rA5 a₀A5 = a₀A5 := by rw [a₀A5_def]; exact mkInvA5_apply_gen 0
@[simp] theorem rA5_a₁ : rA5 a₁A5 = a₁A5 := by rw [a₁A5_def]; exact mkInvA5_apply_gen 1
@[simp] theorem rA5_c : rA5 cA5 = qA5⁻¹ * cA5⁻¹ := by
  have h := mkInvA5_apply_gen (vNum := rNumA5) (vDen := rDenA5) (v := rVecA5)
    (hv := fun i ↦ by
      fin_cases i <;> simp [rNumA5, rDenA5, rVecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5])
    (hvDen := fun i ↦ polyA5_ne_zero (by fin_cases i <;> simp [rDenA5, ptA5]))
    (hevalDen := fun i ↦ by fin_cases i <;> simp [rDenA5, rVecA5, cA5_ne_zero, qA5_ne_zero,
      f₀A5_ne_zero, f₁A5_ne_zero])
    (hinv := fun i ↦ by
      fin_cases i <;> simp [rNumA5, rDenA5, rVecA5,
        gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] <;>
      field_simp [cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]) 2
  change rA5 (gen 2) = qA5⁻¹ * cA5⁻¹
  unfold rA5
  rw [h]; dsimp only [rVecA5, mk6_2]; field_simp [cA5_ne_zero, qA5_ne_zero]
@[simp] theorem rA5_q : rA5 qA5 = qA5 := by rw [qA5_def]; exact mkInvA5_apply_gen 3
@[simp] theorem rA5_a₂ : rA5 a₂A5 = a₂A5 := by
  rw [a₂A5_def, map_div₀, map_mul, rA5_q, rA5_a₀, rA5_a₁]
@[simp] theorem rA5_f₀ : rA5 f₀A5 = f₀A5⁻¹ := by rw [f₀A5_def]; exact mkInvA5_apply_gen 4
@[simp] theorem rA5_f₁ : rA5 f₁A5 = f₁A5⁻¹ := by rw [f₁A5_def]; exact mkInvA5_apply_gen 5
@[simp] theorem rA5_f₂ : rA5 f₂A5 = f₂A5⁻¹ := by
  rw [f₂A5_def, map_div₀, map_mul, map_pow, map_mul, rA5_q, rA5_c, rA5_f₀, rA5_f₁]
  field_simp [cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]

/-- Birational generator $w_1 = r w_0 r$ of $\widetilde{W}((A_2 + A_1)^{(1)})$ (Section 3.2). -/
def w₁A5 : RatFuncA5 ≃+* RatFuncA5 := compAut rA5 (compAut w₀A5 rA5)
/-- Unfolding lemma for `w₁A5`. -/
theorem w₁A5_def : w₁A5 = compAut rA5 (compAut w₀A5 rA5) := by rfl

theorem fixesC_w₁A5 : FixesC w₁A5 := by
  rw [w₁A5_def]
  exact fixesC_comp fixesC_rA5 (fixesC_comp fixesC_w₀A5 fixesC_rA5)

@[simp] theorem w₁A5_const (z : ℂ) : w₁A5 (const 6 z) = const 6 z := fixesC_w₁A5.apply z
@[simp] theorem w₁A5_a₀ : w₁A5 a₀A5 = a₀A5 := by
  dsimp only [w₁A5]; simp only [compAut_apply, rA5_a₀, w₀A5_a₀]
@[simp] theorem w₁A5_a₁ : w₁A5 a₁A5 = a₁A5 := by
  dsimp only [w₁A5]; simp only [compAut_apply, rA5_a₁, w₀A5_a₁]
@[simp] theorem w₁A5_a₂ : w₁A5 a₂A5 = a₂A5 := by
  dsimp only [w₁A5]; simp only [compAut_apply, rA5_a₂, w₀A5_a₂]
@[simp] theorem w₁A5_q : w₁A5 qA5 = qA5 := by
  dsimp only [w₁A5]; simp only [compAut_apply, rA5_q, w₀A5_q]
@[simp] theorem w₁A5_c : w₁A5 cA5 = qA5⁻¹ ^ 2 * cA5⁻¹ := by
  dsimp only [w₁A5]
  simp only [compAut_apply, rA5_c, map_mul, map_inv₀, rA5_q, w₀A5_c, w₀A5_q]
  field_simp [cA5_ne_zero, qA5_ne_zero]
@[simp] theorem w₁A5_f₀ :
    w₁A5 f₀A5 = (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5) /
      (a₀A5 * a₁A5 * f₁A5 * (1 + a₂A5 * f₂A5 + a₂A5 * a₀A5 * f₂A5 * f₀A5)) := by
  dsimp only [w₁A5]
  simp only [compAut_apply, rA5_f₀, map_inv₀, w₀A5_f₀_raw, map_div₀, map_mul, map_add, map_pow,
    rA5_a₀, rA5_a₁, rA5_c, rA5_f₁, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_1_cyc_ne_zero, poly_w1_den0_ne_zero]; ring
@[simp] theorem w₁A5_f₁ :
    w₁A5 f₁A5 = (1 + a₁A5 * f₁A5 + a₁A5 * a₂A5 * f₁A5 * f₂A5) /
      (a₁A5 * a₂A5 * f₂A5 * (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5)) := by
  dsimp only [w₁A5]
  simp only [compAut_apply, rA5_f₁, map_inv₀, w₀A5_f₁_raw, map_div₀, map_mul, map_add, map_pow,
    rA5_a₀, rA5_a₁, rA5_c, rA5_f₀, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_1_cyc_ne_zero, poly_w1_num1_ne_zero]; ring
@[simp] theorem w₁A5_f₂ :
    w₁A5 f₂A5 = (1 + a₂A5 * f₂A5 + a₂A5 * a₀A5 * f₂A5 * f₀A5) /
      (a₂A5 * a₀A5 * f₀A5 * (1 + a₁A5 * f₁A5 + a₁A5 * a₂A5 * f₁A5 * f₂A5)) := by
  have hnum_eq : 1 + a₂A5 * f₂A5 + a₂A5 * a₀A5 * f₂A5 * f₀A5 =
      (a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 + a₀A5 * qA5 ^ 2 * cA5 ^ 2 * f₀A5) /
        (a₀A5 * a₁A5 * f₀A5 * f₁A5) := by
    rw [a₂A5_def, f₂A5_def]
    field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]
  have hden_eq : 1 + a₁A5 * f₁A5 + a₁A5 * a₂A5 * f₁A5 * f₂A5 =
      (a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2) / (a₀A5 * f₀A5) := by
    rw [a₂A5_def, f₂A5_def]
    field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]
  have hw1d0' : f₀A5 * f₁A5 * a₀A5 * a₁A5 + qA5 ^ 2 * cA5 ^ 2 +
      qA5 ^ 2 * cA5 ^ 2 * a₀A5 * f₀A5 ≠ 0 := by
    convert poly_w1_den0_ne_zero using 1; ring
  have hw1n1' : f₀A5 * f₁A5 * a₀A5 * a₁A5 + f₀A5 * a₀A5 + qA5 ^ 2 * cA5 ^ 2 ≠ 0 := by
    convert poly_w1_num1_ne_zero using 1; ring
  rw [hnum_eq, hden_eq, f₂A5_def, map_div₀, map_mul, map_pow, map_mul, w₁A5_q, w₁A5_c,
    w₁A5_f₀, w₁A5_f₁, a₂A5_def, f₂A5_def]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 a₀A5_ne_zero) (pow_ne_zero 2 a₁A5_ne_zero))
    (pow_ne_zero 2 cA5_ne_zero)) (mul_ne_zero f₀A5_ne_zero f₁A5_ne_zero))
    (mul_ne_zero (mul_ne_zero poly_1_cyc_ne_zero poly_w1_den0_ne_zero) poly_w1_num1_ne_zero))
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_1_cyc_ne_zero, poly_w1_den0_ne_zero, poly_w1_num1_ne_zero, hw1d0', hw1n1']

end GeneratorsA5

end Papers.arxiv_2503_06013
