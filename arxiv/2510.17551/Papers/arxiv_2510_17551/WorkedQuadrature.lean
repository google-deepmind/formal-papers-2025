module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v5), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.WorkedInstance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Affine-Piece Quadrature for the Worked Bounce Schedule

Analytical variation-of-constants and rational polynomial quadrature combinators supporting the
9-digit realized frontier enclosure in `WorkedInstanceFrontier.lean` (Section 8,
`main.tex:1816–1828`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `workedZeroModel`, `workedZeroStops`, `wfAffFlow`, `wfPieceRisk`, `wfBox`, `wfEY`:
  zero-tail (`H_surf = 0`) specialization of the worked three-compartment schedule and exact
  affine-input compartment trajectory and piece-risk kernels.
* `wf_pInit_box`, `wf_ey_mk`, `wf_step_mk`, `wf_trans_inact`, `wf_trans_allpos`, `wf_trans_cross`,
  `wf_hold_inact`, `wf_hold_allpos`, `wf_hold_cross`, `wf_sum3_err`: certified rational enclosure
  combinators for propagating compartment states and integrating active, crossing, and inactive
  stages.

## Source correspondence

* `main.tex`: Section 8, lines 1711–1828 (`sec:worked-example`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-- Zero-tail (`H_surf = 0`) worked three-compartment decompression model (`main.tex:1817`). -/
@[expose, reducible] noncomputable def workedZeroModel : DecompressionModel WorkedGas :=
  workedModel 0 le_rfl

/-- Six-stop fixed-depth schedule on `workedZeroModel` (`H_surf = 0`, `main.tex:1817`). -/
noncomputable def workedZeroStops : FixedStopSequence workedZeroModel 6 :=
  workedFixedStops 0 le_rfl

/-- Definitional equality `workedZeroStops = workedFixedStops 0 le_rfl`. -/
theorem workedZeroStops_def : workedZeroStops = workedFixedStops 0 le_rfl := by rfl

/-- Compartment rate constant `k_i = log 2 / τ_i` of `workedZeroModel`. -/
@[expose] noncomputable def wfK (i : Fin 3) : ℝ := workedZeroModel.rateConst i
/-- Definitional formula for `wfK`. -/
theorem wfK_def (i : Fin 3) : wfK i = workedZeroModel.rateConst i := by rfl

/-- Rational compartment penalty weights `(1, 2, 4)`. -/
@[expose] def wfCQ : Fin 3 → ℚ := ![1, 2, 4]
/-- Definitional formula for `wfCQ`. -/
@[simp] theorem wfCQ_def : wfCQ = ![1, 2, 4] := by rfl
/-- Definitional formula for `wfCQ` (preserved legacy theorem name). -/
theorem wfC_Q_def : wfCQ = ![1, 2, 4] := wfCQ_def

/-- Rational compartment ceiling intercepts `(0.95, 0.80, 0.65)`. -/
@[expose] def wfAQ : Fin 3 → ℚ := ![95 / 100, 8 / 10, 65 / 100]
/-- Definitional formula for `wfAQ`. -/
@[simp] theorem wfAQ_def : wfAQ = ![95 / 100, 8 / 10, 65 / 100] := by rfl
/-- Definitional formula for `wfAQ` (preserved legacy theorem name). -/
theorem wfA_Q_def : wfAQ = ![95 / 100, 8 / 10, 65 / 100] := wfAQ_def

/-- Rational compartment ceiling slopes `(0.60, 0.55, 0.50)`. -/
@[expose] def wfBQ : Fin 3 → ℚ := ![6 / 10, 55 / 100, 5 / 10]
/-- Definitional formula for `wfBQ`. -/
@[simp] theorem wfBQ_def : wfBQ = ![6 / 10, 55 / 100, 5 / 10] := by rfl
/-- Definitional formula for `wfBQ` (preserved legacy theorem name). -/
theorem wfB_Q_def : wfBQ = ![6 / 10, 55 / 100, 5 / 10] := wfBQ_def

/-- Rational compartment half-times `(5, 20, 80)` min. -/
@[expose] def wfTauQ : Fin 3 → ℚ := ![5, 20, 80]
/-- Definitional formula for `wfTauQ`. -/
@[simp] theorem wfTauQ_def : wfTauQ = ![5, 20, 80] := by rfl
/-- Definitional formula for `wfTauQ` (preserved legacy theorem name). -/
theorem wfTau_Q_def : wfTauQ = ![5, 20, 80] := wfTauQ_def

/-- 11-digit rational approximations to `wfK`. -/
@[expose] def wfK0 : Fin 3 → ℚ :=
  ![13862943611 / 10 ^ 11, 3465735903 / 10 ^ 11, 866433976 / 10 ^ 11]
/-- Definitional formula for `wfK0`. -/
@[simp] theorem wfK0_def : wfK0 =
    ![13862943611 / 10 ^ 11, 3465735903 / 10 ^ 11, 866433976 / 10 ^ 11] := by rfl

/-- Certified rational error radii for `wfK0`. -/
@[expose] def wfDk : Fin 3 → ℚ := ![3 / 10 ^ 12, 3 / 10 ^ 12, 5 / 10 ^ 12]
/-- Definitional formula for `wfDk`. -/
@[simp] theorem wfDk_def : wfDk = ![3 / 10 ^ 12, 3 / 10 ^ 12, 5 / 10 ^ 12] := by rfl

/-- Componentwise rational interval enclosure `|P i - pm i| ≤ pe i` for `i : Fin 3`. -/
@[expose] def wfBox (P : EuclideanSpace ℝ (Fin 3)) (pm pe : Fin 3 → ℚ) : Prop :=
  ∀ i : Fin 3, |P i - (pm i : ℝ)| ≤ (pe i : ℝ)

/-- Certified rational enclosure for `exp(-k_i s)` and `(1 - exp(-k_i s)) / k_i` at `s ≥ 0`. -/
@[expose] def wfEY (i : Fin 3) (s e0 de0 y0 dy0 : ℚ) : Prop :=
  0 ≤ s ∧
  |Real.exp (-wfK i * (s : ℝ)) - (e0 : ℝ)| ≤ (de0 : ℝ) ∧
  |(1 - Real.exp (-wfK i * (s : ℝ))) / wfK i - (y0 : ℝ)| ≤ (dy0 : ℝ)

/-- Closed-form tissue coordinate under affine input `q(u) = q0 + β u`. -/
@[expose] noncomputable def wfAffFlow (k p0 q0 β s : ℝ) : ℝ :=
  q0 + β * s + (p0 - q0) * Real.exp (-k * s) - β * ((1 - Real.exp (-k * s)) / k)
/-- Definitional formula for `wfAffFlow`. -/
theorem wfAffFlow_def (k p0 q0 β s : ℝ) :
    wfAffFlow k p0 q0 β s =
      q0 + β * s + (p0 - q0) * Real.exp (-k * s) - β * ((1 - Real.exp (-k * s)) / k) := by rfl

/-- Single-compartment risk integral over `[0, L]` under affine input and affine ceiling. -/
@[expose] noncomputable def wfPieceRisk (c k p0 q0 β M0 μ L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L,
    c * (max 0 ((wfAffFlow k p0 q0 β s - (M0 - μ * s)) / (M0 - μ * s))) ^ 2
/-- Definitional formula for `wfPieceRisk`. -/
theorem wfPieceRisk_def (c k p0 q0 β M0 μ L : ℝ) :
    wfPieceRisk c k p0 q0 β M0 μ L =
      ∫ s in (0 : ℝ)..L,
        c * (max 0 ((wfAffFlow k p0 q0 β s - (M0 - μ * s)) / (M0 - μ * s))) ^ 2 := by rfl

/-! ## Rational Polynomial Quadrature Primitives -/

/-- Add two rational polynomials represented as ascending coefficient lists. -/
@[expose] def wfAdd : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: wfAdd xs ys

/-- Left-nil equation for `wfAdd`. -/
@[simp] theorem wfAdd_nil_left (ys : List ℚ) : wfAdd [] ys = ys := by rfl
/-- Right-nil equation for `wfAdd` on non-empty left list. -/
@[simp] theorem wfAdd_cons_nil (x : ℚ) (xs : List ℚ) : wfAdd (x :: xs) [] = x :: xs := by rfl
/-- Cons-cons equation for `wfAdd`. -/
@[simp] theorem wfAdd_cons (x : ℚ) (xs : List ℚ) (y : ℚ) (ys : List ℚ) :
    wfAdd (x :: xs) (y :: ys) = (x + y) :: wfAdd xs ys := by rfl

/-- Scale a rational polynomial by a rational scalar. -/
@[expose] def wfScale (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | x :: xs => (c * x) :: wfScale c xs

/-- Nil equation for `wfScale`. -/
@[simp] theorem wfScale_nil (c : ℚ) : wfScale c [] = [] := by rfl
/-- Cons equation for `wfScale`. -/
@[simp] theorem wfScale_cons (c x : ℚ) (xs : List ℚ) :
    wfScale c (x :: xs) = (c * x) :: wfScale c xs := by rfl

/-- Subtract two rational polynomials. -/
@[expose] def wfSub (xs ys : List ℚ) : List ℚ := wfAdd xs (wfScale (-1) ys)
/-- Definitional formula for `wfSub`. -/
@[simp] theorem wfSub_def (xs ys : List ℚ) : wfSub xs ys = wfAdd xs (wfScale (-1) ys) := by rfl

/-- Multiply two rational polynomials. -/
@[expose] def wfMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: xs, ys => wfAdd (wfScale x ys) (0 :: wfMul xs ys)

/-- Nil equation for `wfMul`. -/
@[simp] theorem wfMul_nil (ys : List ℚ) : wfMul [] ys = [] := by rfl
/-- Cons equation for `wfMul`. -/
@[simp] theorem wfMul_cons (x : ℚ) (xs ys : List ℚ) :
    wfMul (x :: xs) ys = wfAdd (wfScale x ys) (0 :: wfMul xs ys) := by rfl

/-- Evaluate a rational polynomial at a rational argument via Horner's rule. -/
@[expose] def wfEvalQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: as, x => a + x * wfEvalQ as x

/-- Nil equation for `wfEvalQ`. -/
@[simp] theorem wfEvalQ_nil (x : ℚ) : wfEvalQ [] x = 0 := by rfl
/-- Cons equation for `wfEvalQ`. -/
@[simp] theorem wfEvalQ_cons (a : ℚ) (as : List ℚ) (x : ℚ) :
    wfEvalQ (a :: as) x = a + x * wfEvalQ as x := by rfl

/-- Evaluate the `ℓ₁` majorant `∑ |a_m| h^m` of a rational polynomial on `[-h, h]`. -/
@[expose] def wfAbsEval : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: as, h => |a| + h * wfAbsEval as h

/-- Nil equation for `wfAbsEval`. -/
@[simp] theorem wfAbsEval_nil (h : ℚ) : wfAbsEval [] h = 0 := by rfl
/-- Cons equation for `wfAbsEval`. -/
@[simp] theorem wfAbsEval_cons (a : ℚ) (as : List ℚ) (h : ℚ) :
    wfAbsEval (a :: as) h = |a| + h * wfAbsEval as h := by rfl

/-- Shifted formal antiderivative helper dividing coefficient `m` by `n + m`. -/
@[expose] def wfPrimAux (n : ℕ) : List ℚ → List ℚ
  | [] => []
  | a :: as => (a / (n : ℚ)) :: wfPrimAux (n + 1) as

/-- Nil equation for `wfPrimAux`. -/
@[simp] theorem wfPrimAux_nil (n : ℕ) : wfPrimAux n [] = [] := by rfl
/-- Cons equation for `wfPrimAux`. -/
@[simp] theorem wfPrimAux_cons (n : ℕ) (a : ℚ) (as : List ℚ) :
    wfPrimAux n (a :: as) = (a / (n : ℚ)) :: wfPrimAux (n + 1) as := by rfl

/-- Exact symmetric definite integral `∫_{-h}^{h} p(u) du` over `[-h, h]`. -/
@[expose] def wfIntSymm (p : List ℚ) (h : ℚ) : ℚ :=
  h * wfEvalQ (wfPrimAux 1 p) h - (-h) * wfEvalQ (wfPrimAux 1 p) (-h)

/-- Definitional formula for `wfIntSymm`. -/
@[simp] theorem wfIntSymm_def (p : List ℚ) (h : ℚ) :
    wfIntSymm p h = h * wfEvalQ (wfPrimAux 1 p) h - (-h) * wfEvalQ (wfPrimAux 1 p) (-h) := by rfl

/-- Tabulate `n` rational coefficients `f k, ..., f (k + n - 1)`. -/
@[expose] def wfFrom (f : ℕ → ℚ) (k : ℕ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => f k :: wfFrom f (k + 1) n

/-- Zero equation for `wfFrom`. -/
@[simp] theorem wfFrom_zero (f : ℕ → ℚ) (k : ℕ) : wfFrom f k 0 = [] := by rfl
/-- Successor equation for `wfFrom`. -/
@[simp] theorem wfFrom_succ (f : ℕ → ℚ) (k n : ℕ) :
    wfFrom f k (n + 1) = f k :: wfFrom f (k + 1) n := by rfl

/-- Order-`n` rational Taylor polynomial for `u ↦ exp (c * u)`. -/
@[expose] def wfExpTaylor (c : ℚ) (n : ℕ) : List ℚ :=
  wfFrom (fun m => c ^ m / (Nat.factorial m : ℚ)) 0 n

/-- Definitional formula for `wfExpTaylor`. -/
@[simp] theorem wfExpTaylor_def (c : ℚ) (n : ℕ) :
    wfExpTaylor c n = wfFrom (fun m => c ^ m / (Nat.factorial m : ℚ)) 0 n := by rfl

/-- Order-`n` rational Taylor polynomial for `u ↦ (1 - exp (-c * u)) / c`. -/
@[expose] def wfOneSubExpDiv (c : ℚ) (n : ℕ) : List ℚ :=
  wfFrom (fun m => if m = 0 then 0 else (-1) ^ (m - 1) * c ^ (m - 1) / (Nat.factorial m : ℚ))
    0 (n + 1)

/-- Definitional formula for `wfOneSubExpDiv`. -/
@[simp] theorem wfOneSubExpDiv_def (c : ℚ) (n : ℕ) :
    wfOneSubExpDiv c n = wfFrom (fun m => if m = 0 then 0 else
      (-1) ^ (m - 1) * c ^ (m - 1) / (Nat.factorial m : ℚ)) 0 (n + 1) := by rfl

/-- Rational Taylor-plus-rate-perturbation remainder bound for `exp(-k u)` on `[-h, h]`. -/
@[expose] def wfErrExp (k0 dk h : ℚ) (n : ℕ) : ℚ :=
  (k0 * h) ^ n * ((n + 1 : ℕ) / ((Nat.factorial n : ℚ) * n)) + 2 * dk * h

/-- Definitional formula for `wfErrExp`. -/
@[simp] theorem wfErrExp_def (k0 dk h : ℚ) (n : ℕ) :
    wfErrExp k0 dk h n =
      (k0 * h) ^ n * ((n + 1 : ℕ) / ((Nat.factorial n : ℚ) * n)) + 2 * dk * h := by rfl

/-- Rational Taylor-plus-rate-perturbation remainder bound for `(1 - exp(-k u)) / k`. -/
@[expose] def wfErrOneSub (k0 dk h : ℚ) (n : ℕ) : ℚ :=
  k0 ^ n * h ^ (n + 1) * ((n + 2 : ℕ) / ((Nat.factorial (n + 1) : ℚ) * (n + 1))) + dk * h ^ 2

/-- Definitional formula for `wfErrOneSub`. -/
@[simp] theorem wfErrOneSub_def (k0 dk h : ℚ) (n : ℕ) :
    wfErrOneSub k0 dk h n = k0 ^ n * h ^ (n + 1) *
      ((n + 2 : ℕ) / ((Nat.factorial (n + 1) : ℚ) * (n + 1))) + dk * h ^ 2 := by rfl

/-- Rational derivative-sign certificate ensuring `P_i(s) - M_i(s)` is nondecreasing on `[0, L]`. -/
@[expose] def wfMonoCert (i : Fin 3) (p_m p_e q0 β μ L : ℚ) : Prop :=
  0 ≤ L ∧ (wfK0 i + wfDk i) * L ≤ 1 / 2 ∧
  max ((wfK0 i - wfDk i) * (p_m + p_e - q0))
    ((wfK0 i + wfDk i) * (p_m + p_e - q0)) + β ≤ β + μ ∧
  (max ((wfK0 i - wfDk i) * (p_m + p_e - q0))
    ((wfK0 i + wfDk i) * (p_m + p_e - q0)) + β) *
    (1 - (wfK0 i + wfDk i) * L) ≤ β + μ

/-- Definitional formula for `wfMonoCert`. -/
@[simp] theorem wfMonoCert_def (i : Fin 3) (p_m p_e q0 β μ L : ℚ) :
    wfMonoCert i p_m p_e q0 β μ L =
      (0 ≤ L ∧ (wfK0 i + wfDk i) * L ≤ 1 / 2 ∧
      max ((wfK0 i - wfDk i) * (p_m + p_e - q0))
        ((wfK0 i + wfDk i) * (p_m + p_e - q0)) + β ≤ β + μ ∧
      (max ((wfK0 i - wfDk i) * (p_m + p_e - q0))
        ((wfK0 i + wfDk i) * (p_m + p_e - q0)) + β) *
        (1 - (wfK0 i + wfDk i) * L) ≤ β + μ) := by rfl

/-- Rational polynomial quadrature certificate on an active interval `[a, b]`. -/
@[expose] def wfQuadCert (i : Fin 3) (p_m p_e q0 β M0 μ a b e0 de0 y0 dy0 c_exp c_one : ℚ)
    (D_round S_poly : List ℚ) (I_mid I_err : ℚ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ 0 ≤ μ ∧ 0 < M0 - μ * b ∧
  (wfK0 i + wfDk i) * ((b - a) / 2) ≤ 1 / 2 ∧
  let t0 := (a + b) / 2
  let hw := (b - a) / 2
  let c_const := q0 - M0 + (β + μ) * t0 - β * y0
  let dc_exp := p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|
  let dc_one := |β| * de0 + |-β * e0 - c_one|
  let D_poly := wfAdd (wfAdd [c_const, β + μ] (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
    (wfScale c_one (wfOneSubExpDiv (wfK0 i) 7))
  let dD := |β| * dy0 + 2 * dc_exp + |c_exp| * wfErrExp (wfK0 i) (wfDk i) hw 7 +
    2 * hw * dc_one + |c_one| * wfErrOneSub (wfK0 i) (wfDk i) hw 7 +
    wfAbsEval (wfSub D_poly D_round) hw
  let m_c := M0 - μ * t0
  let dS := (dD + wfAbsEval (wfSub D_round (wfMul [m_c, -μ] S_poly)) hw) / (M0 - μ * b)
  |wfIntSymm (wfScale (wfCQ i) (wfMul S_poly S_poly)) hw - I_mid| +
    2 * hw * wfCQ i * dS * (2 * wfAbsEval S_poly hw + dS) ≤ I_err

/-- Definitional formula for `wfQuadCert`. -/
@[simp] theorem wfQuadCert_def (i : Fin 3) (p_m p_e q0 β M0 μ a b e0 de0 y0 dy0 c_exp c_one : ℚ)
    (D_round S_poly : List ℚ) (I_mid I_err : ℚ) :
    wfQuadCert i p_m p_e q0 β M0 μ a b e0 de0 y0 dy0 c_exp c_one D_round S_poly I_mid I_err =
      (0 ≤ a ∧ a ≤ b ∧ 0 ≤ μ ∧ 0 < M0 - μ * b ∧
      (wfK0 i + wfDk i) * ((b - a) / 2) ≤ 1 / 2 ∧
      let t0 := (a + b) / 2
      let hw := (b - a) / 2
      let c_const := q0 - M0 + (β + μ) * t0 - β * y0
      let dc_exp := p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|
      let dc_one := |β| * de0 + |-β * e0 - c_one|
      let D_poly := wfAdd (wfAdd [c_const, β + μ] (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
        (wfScale c_one (wfOneSubExpDiv (wfK0 i) 7))
      let dD := |β| * dy0 + 2 * dc_exp + |c_exp| * wfErrExp (wfK0 i) (wfDk i) hw 7 +
        2 * hw * dc_one + |c_one| * wfErrOneSub (wfK0 i) (wfDk i) hw 7 +
        wfAbsEval (wfSub D_poly D_round) hw
      let m_c := M0 - μ * t0
      let dS := (dD + wfAbsEval (wfSub D_round (wfMul [m_c, -μ] S_poly)) hw) / (M0 - μ * b)
      |wfIntSymm (wfScale (wfCQ i) (wfMul S_poly S_poly)) hw - I_mid| +
        2 * hw * wfCQ i * dS * (2 * wfAbsEval S_poly hw + dS) ≤ I_err) := by rfl

/-! ## Rate, Initial-State, and Taylor Remainder Bounds -/

section Bounds

private def wfEval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => (a : ℝ) + x * wfEval as x

private lemma wfEval_add (p q : List ℚ) (x : ℝ) :
    wfEval (wfAdd p q) x = wfEval p x + wfEval q x := by
  induction p generalizing q with
  | nil => simp [wfAdd, wfEval]
  | cons a as ih => cases q <;> simp only [wfAdd, wfEval, Rat.cast_add, ih] <;> ring

private lemma wfEval_scale (c : ℚ) (p : List ℚ) (x : ℝ) :
    wfEval (wfScale c p) x = (c : ℝ) * wfEval p x := by
  induction p with
  | nil => simp [wfScale, wfEval]
  | cons a as ih => simp only [wfScale, wfEval, Rat.cast_mul, ih]; ring

private lemma wfEval_sub (p q : List ℚ) (x : ℝ) :
    wfEval (wfSub p q) x = wfEval p x - wfEval q x := by
  simp only [wfSub, wfEval_add, wfEval_scale, Rat.cast_neg, Rat.cast_one]; ring

private lemma wfEval_mul (p q : List ℚ) (x : ℝ) :
    wfEval (wfMul p q) x = wfEval p x * wfEval q x := by
  induction p with
  | nil => simp [wfMul, wfEval]
  | cons a as ih =>
    simp only [wfMul, wfEval_add, wfEval_scale, wfEval, Rat.cast_zero, zero_add, ih]; ring

private lemma coe_wfEvalQ (p : List ℚ) (x : ℚ) : (wfEvalQ p x : ℝ) = wfEval p (x : ℝ) := by
  induction p with
  | nil => simp [wfEvalQ, wfEval]
  | cons _ _ ih => simp [wfEvalQ, wfEval, ih]

private lemma wfEval_abs_le (p : List ℚ) {x : ℝ} {h : ℚ} (hx : |x| ≤ (h : ℝ)) :
    |wfEval p x| ≤ (wfAbsEval p h : ℝ) := by
  induction p with
  | nil => simp [wfEval, wfAbsEval]
  | cons a as ih =>
    simp only [wfEval, wfAbsEval, Rat.cast_add, Rat.cast_abs, Rat.cast_mul]
    calc |(a : ℝ) + x * wfEval as x|
        ≤ |(a : ℝ)| + |x| * |wfEval as x| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ |(a : ℝ)| + (h : ℝ) * (wfAbsEval as h : ℝ) :=
          add_le_add_right (mul_le_mul hx ih (abs_nonneg _) ((abs_nonneg x).trans hx)) _

private lemma wfEval_continuous (p : List ℚ) : Continuous (wfEval p) := by
  induction p with
  | nil => simpa [wfEval] using continuous_const
  | cons _ _ ih => exact continuous_const.add (continuous_id.mul ih)

private lemma wfEval_wfPrimAux_hasDerivAt (p : List ℚ) (x : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      HasDerivAt (fun y => y ^ n * wfEval (wfPrimAux n p) y) (x ^ (n - 1) * wfEval p x) x := by
  induction p with
  | nil => intro n _; simpa [wfPrimAux, wfEval] using hasDerivAt_const x (0 : ℝ)
  | cons a as ih =>
    intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : HasDerivAt (fun y => ((a / (n : ℚ) : ℚ) : ℝ) * y ^ n)
        ((a : ℝ) * x ^ (n - 1)) x := by
      convert ((hasDerivAt_pow n x).const_mul ((a / (n : ℚ) : ℚ) : ℝ)) using 1
      push_cast; field_simp [hn_ne]
    have hsum : (fun y : ℝ => y ^ n * wfEval (wfPrimAux n (a :: as)) y) = fun y =>
        ((a / (n : ℚ) : ℚ) : ℝ) * y ^ n + y ^ (n + 1) * wfEval (wfPrimAux (n + 1) as) y := by
      ext y; simp only [wfPrimAux, wfEval]; ring
    rw [hsum]; convert hd1.add (ih (n + 1) (by omega)) using 1
    cases n with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel, wfEval, pow_succ]; ring

private lemma integral_wfEval_symm (p : List ℚ) (t0 : ℝ) (h : ℚ) :
    ∫ t in (t0 - h)..(t0 + h), wfEval p (t - t0) = (wfIntSymm p h : ℝ) := by
  have hsub : ∫ t in (t0 - h)..(t0 + h), wfEval p (t - t0) =
      ∫ u in (-(h : ℝ))..(h : ℝ), wfEval p u := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => wfEval p u) t0]; congr 1 <;> ring
  rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => y ^ 1 * wfEval (wfPrimAux 1 p) y) (f' := wfEval p)
    (fun x _ => by simpa using wfEval_wfPrimAux_hasDerivAt p x 1 le_rfl)
    ((wfEval_continuous p).intervalIntegrable _ _)]
  simp only [wfIntSymm, pow_one, Rat.cast_sub, Rat.cast_mul, Rat.cast_neg, coe_wfEvalQ]

private lemma wfEval_wfFrom (f : ℕ → ℚ) (x : ℝ) :
    ∀ n k : ℕ, x ^ k * wfEval (wfFrom f k n) x =
      ∑ m ∈ Finset.range n, (f (k + m) : ℝ) * x ^ (k + m) := by
  intro n; induction n with
  | zero => intro k; simp [wfFrom, wfEval]
  | succ n ih =>
    intro k
    rw [wfFrom, wfEval, mul_add, show x ^ k * (x * wfEval (wfFrom f (k + 1) n) x) =
        x ^ (k + 1) * wfEval (wfFrom f (k + 1) n) x by rw [pow_succ]; ring,
      ih (k + 1), Finset.sum_range_succ']
    have hshift : ∑ m ∈ Finset.range n, (f (k + 1 + m) : ℝ) * x ^ (k + 1 + m) =
        ∑ m ∈ Finset.range n, (f (k + (m + 1)) : ℝ) * x ^ (k + (m + 1)) :=
      Finset.sum_congr rfl fun m _ => by simp only [add_assoc, add_comm 1 m]
    rw [hshift]; simp only [Nat.add_zero]; ring

private lemma wf_rateConst_val (i : Fin 3) :
    workedZeroModel.rateConst i = Real.log 2 / workedZeroModel.tau i := rfl

private lemma wf_tau_val (i : Fin 3) :
    workedZeroModel.tau i = (![5, 20, 80] : Fin 3 → ℝ) i := rfl

private lemma wf_exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hb := Real.exp_bound_div_one_sub_of_interval (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  linarith

private lemma wf_abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)]
  calc Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    _ ≤ Real.exp M * (a - b) := mul_le_mul (Real.exp_le_exp.mpr ha)
        (by linarith [Real.add_one_le_exp (b - a)])
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hba))) (Real.exp_pos M).le

private lemma wf_one_sub_exp_div_eq_int {k : ℝ} (hk : k ≠ 0) (u : ℝ) :
    (1 - Real.exp (-k * u)) / k = ∫ s in (0 : ℝ)..u, Real.exp (-k * s) := by
  have hc : Continuous fun s => Real.exp (-k * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -Real.exp (-k * s) / k) (f' := fun s => Real.exp (-k * s)) (a := 0) (b := u)
    (fun s _ => by
      have hd : HasDerivAt (fun x => Real.exp (-k * x)) ((-k) * Real.exp (-k * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-k)).exp
      exact (hd.neg.div_const k).congr_deriv (by field_simp [hk]))
    (hc.intervalIntegrable 0 u)
  simp only [mul_zero, Real.exp_zero] at h; rw [h]; field_simp [hk]; ring

private lemma wf_exp_taylor_err {k u : ℝ} {k0 dk h : ℚ} {n : ℕ}
    (hk : 0 ≤ k) (hk0 : 0 ≤ k0) (hdk : |k - (k0 : ℝ)| ≤ (dk : ℝ)) (hu : |u| ≤ (h : ℝ))
    (hkh : k * (h : ℝ) ≤ 1 / 2) (hk0h : (k0 : ℝ) * (h : ℝ) ≤ 1 / 2) (hn : 0 < n) :
    |Real.exp (-k * u) - wfEval (wfExpTaylor (-k0) n) u| ≤ (wfErrExp k0 dk h n : ℝ) := by
  have hk0r : (0 : ℝ) ≤ k0 := Rat.cast_nonneg.mpr hk0
  have h1 : |Real.exp (-k * u) - Real.exp (-(k0 : ℝ) * u)| ≤ 2 * (dk : ℝ) * (h : ℝ) := by
    have ha : -k * u ≤ 1 / 2 := by nlinarith [(neg_le_abs u).trans hu, (le_abs_self u).trans hu]
    have hb : -(k0 : ℝ) * u ≤ 1 / 2 := by
      nlinarith [(neg_le_abs u).trans hu, (le_abs_self u).trans hu]
    refine (wf_abs_exp_sub_exp_le ha hb).trans ?_
    rw [show -k * u - -(k0 : ℝ) * u = -(k - (k0 : ℝ)) * u by ring, abs_mul, abs_neg]
    calc Real.exp (1 / 2 : ℝ) * (|k - (k0 : ℝ)| * |u|)
        ≤ 2 * ((dk : ℝ) * (h : ℝ)) := mul_le_mul wf_exp_half_le_two
          (mul_le_mul hdk hu (abs_nonneg _) ((abs_nonneg _).trans hdk)) (by positivity) zero_le_two
      _ = 2 * (dk : ℝ) * (h : ℝ) := by ring
  have hku : |-(k0 : ℝ) * u| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hk0r]
    exact (mul_le_mul_of_nonneg_left hu hk0r).trans (hk0h.trans (by norm_num))
  have hq : wfEval (wfExpTaylor (-k0) n) u =
      ∑ m ∈ Finset.range n, (-(k0 : ℝ) * u) ^ m / (Nat.factorial m : ℝ) := by
    have h0 := wfEval_wfFrom (fun m => (-k0) ^ m / (Nat.factorial m : ℚ)) u n 0
    simp only [pow_zero, one_mul, zero_add] at h0; rw [wfExpTaylor, h0]
    exact Finset.sum_congr rfl fun m _ => by push_cast; ring
  have h2 : |Real.exp (-(k0 : ℝ) * u) - wfEval (wfExpTaylor (-k0) n) u| ≤
      ((k0 : ℝ) * (h : ℝ)) ^ n * ((n.succ : ℝ) / ((Nat.factorial n : ℝ) * n)) := by
    rw [hq]
    refine (Real.exp_bound hku hn).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (abs_nonneg _) (by
        rw [abs_mul, abs_neg, abs_of_nonneg hk0r]
        exact mul_le_mul_of_nonneg_left hu hk0r) n) (by positivity))
  refine (abs_sub_le (Real.exp (-k * u)) (Real.exp (-(k0 : ℝ) * u)) _).trans ?_
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at h2
  simp only [wfErrExp]; push_cast; linarith

private lemma wf_onesub_taylor_err {k u : ℝ} {k0 dk h : ℚ} {n : ℕ}
    (hk : 0 < k) (hk0 : 0 < k0) (hdk : |k - (k0 : ℝ)| ≤ (dk : ℝ)) (hu : |u| ≤ (h : ℝ))
    (hkh : k * (h : ℝ) ≤ 1 / 2) (hk0h : (k0 : ℝ) * (h : ℝ) ≤ 1 / 2) (hn : 1 ≤ n) :
    |(1 - Real.exp (-k * u)) / k - wfEval (wfOneSubExpDiv k0 n) u| ≤
      (wfErrOneSub k0 dk h n : ℝ) := by
  have hk0p : (0 : ℝ) < k0 := Rat.cast_pos.mpr hk0
  have h1 : |(1 - Real.exp (-k * u)) / k - (1 - Real.exp (-(k0 : ℝ) * u)) / k0| ≤
      (dk : ℝ) * (h : ℝ) ^ 2 := by
    rw [wf_one_sub_exp_div_eq_int hk.ne', wf_one_sub_exp_div_eq_int hk0p.ne']
    have hc : ∀ r : ℝ, Continuous fun s => Real.exp (-r * s) := fun r =>
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [← intervalIntegral.integral_sub ((hc k).intervalIntegrable 0 u)
      ((hc k0).intervalIntegrable 0 u)]
    have hpt : ∀ s ∈ Set.uIcc 0 u, |Real.exp (-k * s) - Real.exp (-(k0 : ℝ) * s)| ≤
        2 * |k - (k0 : ℝ)| * |s| := fun s hs => by
      have hs_abs : |s| ≤ (h : ℝ) := by
        rcases Set.mem_uIcc.mp hs with h0u | hu0
        · rw [abs_of_nonneg h0u.1]; exact h0u.2.trans ((le_abs_self u).trans hu)
        · rw [abs_of_nonpos hu0.2]; linarith [(neg_le_abs u).trans hu, hu0.1]
      have ha : -k * s ≤ 1 / 2 := by
        nlinarith [(neg_le_abs s).trans hs_abs, (le_abs_self s).trans hs_abs]
      have hb : -(k0 : ℝ) * s ≤ 1 / 2 := by
        nlinarith [(neg_le_abs s).trans hs_abs, (le_abs_self s).trans hs_abs]
      refine (wf_abs_exp_sub_exp_le ha hb).trans ?_
      rw [show -k * s - -(k0 : ℝ) * s = -(k - (k0 : ℝ)) * s by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_right wf_exp_half_le_two (by positivity)).trans_eq (by ring)
    have hdk_h2 : |k - (k0 : ℝ)| * (h : ℝ) ^ 2 ≤ (dk : ℝ) * (h : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hdk (sq_nonneg _)
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hu0).trans ?_
      have hint : IntervalIntegrable (fun s => 2 * |k - (k0 : ℝ)| * s) volume 0 u :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 u
      refine ((intervalIntegral.integral_mono_on hu0
        (((hc k).sub (hc k0)).norm.intervalIntegrable 0 u) hint fun s hs =>
        (hpt s (Set.uIcc_of_le hu0 ▸ hs)).trans_eq (by rw [abs_of_nonneg hs.1])).trans ?_).trans
        hdk_h2
      rw [intervalIntegral.integral_const_mul, integral_id]
      have hu2 : u ^ 2 ≤ (h : ℝ) ^ 2 := by nlinarith [abs_of_nonneg hu0, hu]
      nlinarith [abs_nonneg (k - (k0 : ℝ))]
    · rw [← Real.norm_eq_abs, intervalIntegral.integral_symm, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm hu0.le).trans ?_
      have hint : IntervalIntegrable (fun s => 2 * |k - (k0 : ℝ)| * (-s)) volume u 0 :=
        (continuous_const.mul continuous_id.neg).intervalIntegrable u 0
      refine ((intervalIntegral.integral_mono_on hu0.le
        (((hc k).sub (hc k0)).norm.intervalIntegrable u 0) hint fun s hs =>
        (hpt s (Set.uIcc_of_ge hu0.le ▸ hs)).trans_eq (by rw [abs_of_nonpos hs.2])).trans ?_).trans
        hdk_h2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]
      have hu2 : u ^ 2 ≤ (h : ℝ) ^ 2 := by nlinarith [(neg_le_abs u).trans hu]
      nlinarith [abs_nonneg (k - (k0 : ℝ))]
  have hq : wfEval (wfOneSubExpDiv k0 n) u = ∑ m ∈ Finset.range (n + 1),
      (if m = 0 then (0 : ℝ) else
        (-1) ^ (m - 1) * (k0 : ℝ) ^ (m - 1) * u ^ m / (Nat.factorial m : ℝ)) := by
    have h0 := wfEval_wfFrom
      (fun m => if m = 0 then 0 else (-1) ^ (m - 1) * k0 ^ (m - 1) / (Nat.factorial m : ℚ))
      u (n + 1) 0
    simp only [pow_zero, one_mul, zero_add] at h0; rw [wfOneSubExpDiv, h0]
    refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> [simp; (push_cast; ring)]
  have hmul : (k0 : ℝ) * wfEval (wfOneSubExpDiv k0 n) u =
      1 - ∑ m ∈ Finset.range (n + 1), (-(k0 : ℝ) * u) ^ m / (Nat.factorial m : ℝ) := by
    rw [hq, Finset.mul_sum, Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
    simp only [↓reduceIte, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_zero]
    rw [show (1 : ℝ) - ((∑ j ∈ Finset.range n,
        (-(k0 : ℝ) * u) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) + 1) =
        ∑ j ∈ Finset.range n, -((-(k0 : ℝ) * u) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) by
          rw [Finset.sum_neg_distrib]; ring]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show (-(k0 : ℝ) * u) ^ (j + 1) = (-1) ^ (j + 1) * (k0 : ℝ) ^ (j + 1) * u ^ (j + 1) by ring,
      pow_succ (-1 : ℝ), pow_succ (k0 : ℝ) j]; ring
  have hdiff : (1 - Real.exp (-(k0 : ℝ) * u)) / (k0 : ℝ) - wfEval (wfOneSubExpDiv k0 n) u =
      -(Real.exp (-(k0 : ℝ) * u) -
        ∑ m ∈ Finset.range (n + 1), (-(k0 : ℝ) * u) ^ m / (Nat.factorial m : ℝ)) / (k0 : ℝ) := by
    field_simp [hk0p.ne']; simp only [neg_mul] at hmul; linear_combination -hmul
  have hku : |-(k0 : ℝ) * u| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hk0p.le]
    exact (mul_le_mul_of_nonneg_left hu hk0p.le).trans (hk0h.trans (by norm_num))
  have hpow : |-(k0 : ℝ) * u| ^ (n + 1) ≤ ((k0 : ℝ) * (h : ℝ)) ^ (n + 1) := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (n + 1)
    rw [abs_mul, abs_neg, abs_of_nonneg hk0p.le]; exact mul_le_mul_of_nonneg_left hu hk0p.le
  have hbd' : |Real.exp (-(k0 : ℝ) * u) - ∑ m ∈ Finset.range (n + 1),
        (-(k0 : ℝ) * u) ^ m / (Nat.factorial m : ℝ)| ≤ ((k0 : ℝ) * (h : ℝ)) ^ (n + 1) *
        (((n + 2 : ℕ) : ℝ) / ((Nat.factorial (n + 1) : ℝ) * (n + 1))) := by
    refine (Real.exp_bound hku (Nat.succ_pos n)).trans ?_
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq ?_
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]; ring
  have h2 : |(1 - Real.exp (-(k0 : ℝ) * u)) / (k0 : ℝ) - wfEval (wfOneSubExpDiv k0 n) u| ≤
      (k0 : ℝ) ^ n * (h : ℝ) ^ (n + 1) *
        (((n + 2 : ℕ) : ℝ) / ((Nat.factorial (n + 1) : ℝ) * (n + 1))) := by
    rw [hdiff, abs_div, abs_neg, abs_of_pos hk0p]
    calc _ ≤ ((k0 : ℝ) * (h : ℝ)) ^ (n + 1) *
            (((n + 2 : ℕ) : ℝ) / ((Nat.factorial (n + 1) : ℝ) * (n + 1))) / (k0 : ℝ) :=
          div_le_div_of_nonneg_right hbd' hk0p.le
      _ = _ := by rw [mul_pow, pow_succ (k0 : ℝ) n]; field_simp [hk0p.ne']
  refine (abs_sub_le _ ((1 - Real.exp (-(k0 : ℝ) * u)) / k0) _).trans ?_
  push_cast at h2
  simp only [wfErrOneSub]; push_cast; linarith

private lemma wf_log_two_near_12 :
    |Real.log 2 - ((693147180560 / 10 ^ 12 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 12 : ℚ) : ℝ) := by
  let xLo : ℝ := 693147180559 / 10 ^ 12
  let xHi : ℝ := 693147180561 / 10 ^ 12
  let sLo : ℝ := ∑ m ∈ Finset.range 14, xLo ^ m / (m.factorial : ℝ)
  let eLo : ℝ := |xLo| ^ 14 * (((14 : ℕ).succ : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℕ)))
  let sHi : ℝ := ∑ m ∈ Finset.range 14, xHi ^ m / (m.factorial : ℝ)
  let eHi : ℝ := |xHi| ^ 14 * (((14 : ℕ).succ : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℕ)))
  have hbLo : |Real.exp xLo - sLo| ≤ eLo :=
    Real.exp_bound (x := xLo) (n := 14) (by norm_num [xLo]) (by decide)
  have hbHi : |Real.exp xHi - sHi| ≤ eHi :=
    Real.exp_bound (x := xHi) (n := 14) (by norm_num [xHi]) (by decide)
  have hsumLo : sLo + eLo < 2 := by
    dsimp only [sLo, eLo, xLo]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsumHi : 2 < sHi - eHi := by
    dsimp only [sHi, eHi, xHi]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have heLo : Real.exp xLo < Real.exp (Real.log 2) := by
    rw [Real.exp_log zero_lt_two]; linarith [(abs_le.mp hbLo).2]
  have heHi : Real.exp (Real.log 2) < Real.exp xHi := by
    rw [Real.exp_log zero_lt_two]; linarith [(abs_le.mp hbHi).1]
  have hlLo : xLo < Real.log 2 := Real.exp_lt_exp.mp heLo
  have hlHi : Real.log 2 < xHi := Real.exp_lt_exp.mp heHi
  push_cast; rw [abs_le]; constructor <;> dsimp only [xLo, xHi] at hlLo hlHi <;> linarith

private lemma wf_rate_spec (i : Fin 3) :
    0 < wfK i ∧ 0 < wfK0 i ∧ |wfK i - (wfK0 i : ℝ)| ≤ (wfDk i : ℝ) := by
  have hl := wf_log_two_near_12
  have hpos : 0 < wfK i := workedZeroModel.rateConst_pos i
  refine ⟨hpos, by fin_cases i <;> norm_num [wfK0], ?_⟩
  rw [wfK, wf_rateConst_val, wf_tau_val]
  fin_cases i <;>
    (norm_num [wfK0, wfDk] at hl ⊢; rw [abs_le] at hl ⊢; constructor <;> linarith)

private lemma wf_root_pow_bounds {k : ℕ} (hk : k ≠ 0) {lo hi : ℝ}
    (hlo_pos : 0 < lo) (hhi_pos : 0 ≤ hi) (hlo : lo ^ k < 32) (hhi : 32 < hi ^ k) :
    hi⁻¹ < Real.exp (-((5 : ℝ) * Real.log 2 / k)) ∧
      Real.exp (-((5 : ℝ) * Real.log 2 / k)) < lo⁻¹ := by
  let u : ℝ := Real.exp (5 * Real.log 2 / k)
  have hu_pos : 0 < u := Real.exp_pos _
  have huk : u ^ k = 32 := by
    dsimp [u]; rw [← Real.exp_nat_mul]
    have harg : (k : ℝ) * (5 * Real.log 2 / k) = Real.log ((2 : ℝ) ^ 5) := by
      rw [Real.log_pow]; field_simp [Nat.cast_ne_zero.mpr hk]; ring
    rw [harg, Real.exp_log (by norm_num)]; norm_num
  have hu_lo : lo < u := (pow_lt_pow_iff_left₀ hlo_pos.le hu_pos.le hk).mp (huk ▸ hlo)
  have hu_hi : u < hi := (pow_lt_pow_iff_left₀ hu_pos.le hhi_pos hk).mp (huk ▸ hhi)
  rw [Real.exp_neg]
  exact ⟨(inv_lt_inv₀ (hlo_pos.trans (hu_lo.trans hu_hi)) hu_pos).mpr hu_hi,
    (inv_lt_inv₀ hu_pos hlo_pos).mpr hu_lo⟩

private lemma wf_pInit_val (i : Fin 3) :
    workedZeroModel.pInit i =
      workedQ30 + (workedQ0 - workedQ30) *
        Real.exp (-25 * (Real.log 2 / (![5, 20, 80] : Fin 3 → ℝ) i)) := by
  fin_cases i <;> rfl

/-- Certified 11-digit rational box for `workedZeroModel.pInit`. -/
theorem wf_pInit_box :
    wfBox workedZeroModel.pInit
      ![303640450 / 10 ^ 8, 211400474792 / 10 ^ 11, 120203595664 / 10 ^ 11]
      ![0, 2 / 10 ^ 11, 2 / 10 ^ 11] := by
  intro i; fin_cases i
  · have h0 := (worked_pInit_bounds 0 le_rfl).1
    change |workedZeroModel.pInit 0 - _| ≤ _; rw [h0]; norm_num
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, wf_pInit_val 1]
    norm_num
    obtain ⟨h1, h2⟩ := wf_root_pow_bounds (k := 4) (by decide)
      (lo := 237841423000 / 10 ^ 11) (hi := 237841423001 / 10 ^ 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show -(25 * (Real.log 2 / (20 : ℝ))) = -(5 * Real.log 2 / (4 : ℕ)) by norm_num; ring,
      workedQ0_def, workedQ30_def, abs_le]; constructor <;> linarith
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, wf_pInit_val 2]
    norm_num
    obtain ⟨h1, h2⟩ := wf_root_pow_bounds (k := 16) (by decide)
      (lo := 124185781207 / 10 ^ 11) (hi := 124185781208 / 10 ^ 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show -(25 * (Real.log 2 / (80 : ℝ))) = -(5 * Real.log 2 / (16 : ℕ)) by norm_num; ring,
      workedQ0_def, workedQ30_def, abs_le]; constructor <;> linarith

/-- Constructor for `wfEY` from rational Taylor bounds of order 8. -/
theorem wf_ey_mk (i : Fin 3) (s e0 de0 y0 dy0 : ℚ)
    (h : 0 ≤ s ∧ (wfK0 i + wfDk i) * s ≤ 1 / 2 ∧
      |wfEvalQ (wfExpTaylor (-wfK0 i) 8) s - e0| + wfErrExp (wfK0 i) (wfDk i) s 8 ≤ de0 ∧
      |wfEvalQ (wfOneSubExpDiv (wfK0 i) 8) s - y0| + wfErrOneSub (wfK0 i) (wfDk i) s 8 ≤ dy0) :
    wfEY i s e0 de0 y0 dy0 := by
  obtain ⟨hk_pos, hk0_pos, hdk⟩ := wf_rate_spec i
  have hsr : (0 : ℝ) ≤ s := Rat.cast_nonneg.mpr h.1
  have hkh_r : ((wfK0 i : ℝ) + (wfDk i : ℝ)) * (s : ℝ) ≤ 1 / 2 := by
    have h1 := Rat.cast_le (K := ℝ).mpr h.2.1; push_cast at h1; exact h1
  have hks : wfK i * (s : ℝ) ≤ 1 / 2 := by nlinarith [(abs_le.mp hdk).2]
  have hk0s : (wfK0 i : ℝ) * (s : ℝ) ≤ 1 / 2 := by
    have hdk0 : (0 : ℝ) ≤ wfDk i := (abs_nonneg _).trans hdk; nlinarith
  have he := wf_exp_taylor_err hk_pos.le hk0_pos.le hdk (by rw [abs_of_nonneg hsr])
    hks hk0s (by decide : 0 < 8)
  have hy := wf_onesub_taylor_err hk_pos hk0_pos hdk (by rw [abs_of_nonneg hsr])
    hks hk0s (by decide : 1 ≤ 8)
  rw [← coe_wfEvalQ] at he hy
  have h3 := Rat.cast_le (K := ℝ).mpr h.2.2.1; push_cast at h3
  have h4 := Rat.cast_le (K := ℝ).mpr h.2.2.2; push_cast at h4
  refine ⟨h.1, ?_, ?_⟩
  · exact (abs_sub_le _ (wfEvalQ (wfExpTaylor (-wfK0 i) 8) s : ℝ) _).trans (by linarith)
  · exact (abs_sub_le _ (wfEvalQ (wfOneSubExpDiv (wfK0 i) 8) s : ℝ) _).trans (by linarith)

/-- Step propagation enclosure for `wfAffFlow` using `wfEY`. -/
theorem wf_step_mk {p : ℝ} {p_m p_e : ℚ} (i : Fin 3) (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    {s e0 de0 y0 dy0 : ℚ} (hey : wfEY i s e0 de0 y0 dy0) {q0 β p_next e_next : ℚ}
    (h : |(q0 + β * s + (p_m - q0) * e0 - β * y0) - p_next| + p_e +
      |p_m - q0| * de0 + |β| * dy0 ≤ e_next) :
    |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (s : ℝ) - (p_next : ℝ)| ≤ (e_next : ℝ) := by
  obtain ⟨hk_pos, _, _⟩ := wf_rate_spec i
  have hsr : (0 : ℝ) ≤ s := Rat.cast_nonneg.mpr hey.1
  have he_le1 : |Real.exp (-wfK i * (s : ℝ))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  let mid : ℝ := (q0 : ℝ) + (β : ℝ) * (s : ℝ) + ((p_m : ℝ) - (q0 : ℝ)) * (e0 : ℝ) -
    (β : ℝ) * (y0 : ℝ)
  have hsplit : wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (s : ℝ) - mid =
      (p - (p_m : ℝ)) * Real.exp (-wfK i * (s : ℝ)) +
      ((p_m : ℝ) - (q0 : ℝ)) * (Real.exp (-wfK i * (s : ℝ)) - (e0 : ℝ)) -
      (β : ℝ) * ((1 - Real.exp (-wfK i * (s : ℝ))) / wfK i - (y0 : ℝ)) := by
    dsimp only [wfAffFlow, mid]; ring
  have hd1 : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (s : ℝ) - mid| ≤
      (p_e : ℝ) + |(p_m : ℝ) - (q0 : ℝ)| * (de0 : ℝ) + |(β : ℝ)| * (dy0 : ℝ) := by
    rw [hsplit]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg]
    have ha := abs_add_le ((p - (p_m : ℝ)) * Real.exp (-wfK i * (s : ℝ)))
      (((p_m : ℝ) - (q0 : ℝ)) * (Real.exp (-wfK i * (s : ℝ)) - (e0 : ℝ)))
    simp only [abs_mul] at ha ⊢
    have hp1 : |p - (p_m : ℝ)| * |Real.exp (-wfK i * (s : ℝ))| ≤ (p_e : ℝ) * 1 :=
      mul_le_mul hp he_le1 (abs_nonneg _) ((abs_nonneg _).trans hp)
    have hp2 : |(p_m : ℝ) - (q0 : ℝ)| * |Real.exp (-wfK i * (s : ℝ)) - (e0 : ℝ)| ≤
        |(p_m : ℝ) - (q0 : ℝ)| * (de0 : ℝ) :=
      mul_le_mul_of_nonneg_left hey.2.1 (abs_nonneg _)
    have hp3 : |(β : ℝ)| * |(1 - Real.exp (-wfK i * (s : ℝ))) / wfK i - (y0 : ℝ)| ≤
        |(β : ℝ)| * (dy0 : ℝ) :=
      mul_le_mul_of_nonneg_left hey.2.2 (abs_nonneg _)
    linarith
  have hr := Rat.cast_le (K := ℝ).mpr h
  push_cast at hr
  exact (abs_sub_le _ mid _).trans (by dsimp only [mid]; linarith)

/-! ## Monotonicity and Certified Polynomial Quadrature -/

private lemma wf_affExcess_mono {p : ℝ} {p_m p_e q0 β M0 μ L : ℚ} (i : Fin 3)
    (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ)) (hm : wfMonoCert i p_m p_e q0 β μ L) :
    MonotoneOn (fun s => wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s))
      (Set.Icc 0 (L : ℝ)) := by
  obtain ⟨hL, hkL, h1, h2⟩ := hm
  obtain ⟨hk_pos, _, hdk⟩ := wf_rate_spec i
  have hk_lo : (wfK0 i : ℝ) - (wfDk i : ℝ) ≤ wfK i := by linarith [(abs_le.mp hdk).1]
  have hk_hi : wfK i ≤ (wfK0 i : ℝ) + (wfDk i : ℝ) := by linarith [(abs_le.mp hdk).2]
  let B : ℝ := wfK i * (p - (q0 : ℝ)) + (β : ℝ)
  let bHi : ℝ :=
    max (((wfK0 i : ℝ) - (wfDk i : ℝ)) * ((p_m : ℝ) + (p_e : ℝ) - (q0 : ℝ)))
      (((wfK0 i : ℝ) + (wfDk i : ℝ)) * ((p_m : ℝ) + (p_e : ℝ) - (q0 : ℝ))) + (β : ℝ)
  have hp_hi : p - (q0 : ℝ) ≤ (p_m : ℝ) + (p_e : ℝ) - (q0 : ℝ) := by linarith [(abs_le.mp hp).2]
  have hB_le_bHi : B ≤ bHi := by
    have hmul : wfK i * (p - (q0 : ℝ)) ≤
        max (((wfK0 i : ℝ) - (wfDk i : ℝ)) * ((p_m : ℝ) + (p_e : ℝ) - (q0 : ℝ)))
          (((wfK0 i : ℝ) + (wfDk i : ℝ)) * ((p_m : ℝ) + (p_e : ℝ) - (q0 : ℝ))) := by
      have hle1 : wfK i * (p - (q0 : ℝ)) ≤ wfK i * ((p_m : ℝ) + (p_e : ℝ) - (q0 : ℝ)) :=
        mul_le_mul_of_nonneg_left hp_hi hk_pos.le
      rcases le_or_gt 0 ((p_m : ℝ) + (p_e : ℝ) - (q0 : ℝ)) with hd | hd
      · exact hle1.trans ((mul_le_mul_of_nonneg_right hk_hi hd).trans (le_max_right _ _))
      · exact hle1.trans ((mul_le_mul_of_nonpos_right hk_lo hd.le).trans (le_max_left _ _))
    dsimp only [B, bHi]; linarith
  have hB_hi : B ≤ (β : ℝ) + (μ : ℝ) := by
    have hr1 := Rat.cast_le (K := ℝ).mpr h1; push_cast at hr1
    exact hB_le_bHi.trans hr1
  have hB_lo : B * (1 - ((wfK0 i : ℝ) + (wfDk i : ℝ)) * (L : ℝ)) ≤ (β : ℝ) + (μ : ℝ) := by
    have hr2 := Rat.cast_le (K := ℝ).mpr h2; push_cast at hr2
    have h1m_nn : 0 ≤ 1 - ((wfK0 i : ℝ) + (wfDk i : ℝ)) * (L : ℝ) := by
      have hrk := Rat.cast_le (K := ℝ).mpr hkL; push_cast at hrk; linarith
    exact (mul_le_mul_of_nonneg_right hB_le_bHi h1m_nn).trans hr2
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun x => wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) x - ((M0 : ℝ) - (μ : ℝ) * x))
      (((β : ℝ) + (μ : ℝ)) - B * Real.exp (-wfK i * s)) s := fun s => by
    have he : HasDerivAt (fun x => Real.exp (-wfK i * x)) (-wfK i * Real.exp (-wfK i * s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id' s).const_mul (-wfK i)).exp)
    have hlin1 := ((hasDerivAt_id' s).const_mul (β : ℝ)).const_add (q0 : ℝ)
    have hlin2 := (hasDerivAt_const s (M0 : ℝ)).sub ((hasDerivAt_id' s).const_mul (μ : ℝ))
    have h1s : HasDerivAt (fun x => (1 - Real.exp (-wfK i * x)) / wfK i)
        (Real.exp (-wfK i * s)) s := by
      exact (((hasDerivAt_const s (1 : ℝ)).sub he).div_const (wfK i)).congr_deriv
        (by field_simp [hk_pos.ne']; ring)
    exact ((hlin1.add (he.const_mul (p - (q0 : ℝ)))).sub
      (h1s.const_mul (β : ℝ)) |>.sub hlin2).congr_deriv (by dsimp only [B]; ring)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (L : ℝ))
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s).hasDerivWithinAt) fun s hs => ?_
  have hs_Icc := interior_Icc (a := (0 : ℝ)) (b := (L : ℝ)) ▸ hs
  have hexp_le1 : Real.exp (-wfK i * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs_Icc.1])
  have hexp_ge : 1 - ((wfK0 i : ℝ) + (wfDk i : ℝ)) * (L : ℝ) ≤ Real.exp (-wfK i * s) := by
    have h1' := Real.add_one_le_exp (-wfK i * s)
    have h2' : wfK i * s ≤ ((wfK0 i : ℝ) + (wfDk i : ℝ)) * (L : ℝ) :=
      mul_le_mul hk_hi hs_Icc.2.le hs_Icc.1.le (hk_pos.le.trans hk_hi)
    linarith
  rcases le_or_gt 0 B with hB | hB
  · linarith [mul_le_of_le_one_right hB hexp_le1]
  · linarith [mul_le_mul_of_nonpos_left hexp_ge hB.le]

private lemma wf_quad_mk {p : ℝ} {p_m p_e q0 β M0 μ a b e0 de0 y0 dy0 c_exp c_one : ℚ}
    (i : Fin 3) (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hey : wfEY i ((a + b) / 2) e0 de0 y0 dy0)
    (hpos : ∀ s ∈ Set.Icc (a : ℝ) (b : ℝ),
      0 ≤ wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s))
    (D_round S_poly : List ℚ) {I_mid I_err : ℚ}
    (h : wfQuadCert i p_m p_e q0 β M0 μ a b e0 de0 y0 dy0 c_exp c_one D_round S_poly I_mid I_err) :
    |(∫ s in (a : ℝ)..(b : ℝ), (wfCQ i : ℝ) *
        (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s)) /
          ((M0 : ℝ) - (μ : ℝ) * s))) ^ 2) - (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  obtain ⟨_, hab, hμ, hm_min, hkh, hquad⟩ := h
  obtain ⟨hk_pos, hk0_pos, hdk⟩ := wf_rate_spec i
  let t0 : ℚ := (a + b) / 2
  let hw : ℚ := (b - a) / 2
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr hab
  have hμ_nn : (0 : ℝ) ≤ μ := Rat.cast_nonneg.mpr hμ
  have hm_min_pos : (0 : ℝ) < (M0 : ℝ) - (μ : ℝ) * (b : ℝ) := by
    have h1 := Rat.cast_lt (K := ℝ).mpr hm_min; push_cast at h1; exact h1
  have hkh_r : ((wfK0 i : ℝ) + (wfDk i : ℝ)) * (hw : ℝ) ≤ 1 / 2 := by
    have h1 := Rat.cast_le (K := ℝ).mpr hkh; dsimp only [hw]; push_cast at h1 ⊢; exact h1
  have hhw_nn : (0 : ℝ) ≤ hw := by dsimp only [hw]; push_cast; linarith
  have hkhw : wfK i * (hw : ℝ) ≤ 1 / 2 := by nlinarith [(abs_le.mp hdk).2]
  have hk0hw : (wfK0 i : ℝ) * (hw : ℝ) ≤ 1 / 2 := by
    have hdk0 : (0 : ℝ) ≤ wfDk i := (abs_nonneg _).trans hdk; nlinarith
  have ht0_nn : (0 : ℝ) ≤ t0 := Rat.cast_nonneg.mpr hey.1
  let c_const : ℚ := q0 - M0 + (β + μ) * t0 - β * y0
  let dc_exp : ℚ := p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|
  let dc_one : ℚ := |β| * de0 + |-β * e0 - c_one|
  let D_poly : List ℚ := wfAdd (wfAdd [c_const, β + μ] (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
    (wfScale c_one (wfOneSubExpDiv (wfK0 i) 7))
  let dD : ℚ := |β| * dy0 + 2 * dc_exp + |c_exp| * wfErrExp (wfK0 i) (wfDk i) hw 7 +
    2 * hw * dc_one + |c_one| * wfErrOneSub (wfK0 i) (wfDk i) hw 7 +
    wfAbsEval (wfSub D_poly D_round) hw
  let m_c : ℚ := M0 - μ * t0
  let dS : ℚ := (dD + wfAbsEval (wfSub D_round (wfMul [m_c, -μ] S_poly)) hw) / (M0 - μ * b)
  let Q_poly : List ℚ := wfScale (wfCQ i) (wfMul S_poly S_poly)
  have hc_nn : (0 : ℝ) ≤ wfCQ i := by fin_cases i <;> norm_num [wfCQ]
  have hpt : ∀ s ∈ Set.Icc (a : ℝ) (b : ℝ),
      |(wfCQ i : ℝ) * (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s -
          ((M0 : ℝ) - (μ : ℝ) * s)) / ((M0 : ℝ) - (μ : ℝ) * s))) ^ 2 -
        wfEval Q_poly (s - (t0 : ℝ))| ≤
      (wfCQ i : ℝ) * (dS : ℝ) * (2 * (wfAbsEval S_poly hw : ℝ) + (dS : ℝ)) := by
    intro s hs
    let u : ℝ := s - (t0 : ℝ)
    have hs_eq : s = (t0 : ℝ) + u := by dsimp only [u]; ring
    have hu_abs : |u| ≤ (hw : ℝ) := by
      dsimp only [u, t0, hw]; push_cast; rw [abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hMs_ge : (M0 : ℝ) - (μ : ℝ) * (b : ℝ) ≤ (M0 : ℝ) - (μ : ℝ) * s := by nlinarith [hs.2]
    have hMs_pos : 0 < (M0 : ℝ) - (μ : ℝ) * s := hm_min_pos.trans_le hMs_ge
    rw [max_eq_right (div_nonneg (hpos s hs) hMs_pos.le)]
    set E0 := Real.exp (-wfK i * (t0 : ℝ))
    set Y0 := (1 - Real.exp (-wfK i * (t0 : ℝ))) / wfK i
    set Eu := Real.exp (-wfK i * u)
    set Yu := (1 - Real.exp (-wfK i * u)) / wfK i
    have hD_id : wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s) =
        ((q0 : ℝ) - (M0 : ℝ) + ((β : ℝ) + (μ : ℝ)) * (t0 : ℝ) - (β : ℝ) * Y0) +
        ((β : ℝ) + (μ : ℝ)) * u + ((p - (q0 : ℝ)) * E0) * Eu + (-(β : ℝ) * E0) * Yu := by
      rw [hs_eq]; dsimp only [wfAffFlow, E0, Y0, Eu, Yu]
      have hexp : Real.exp (-wfK i * ((t0 : ℝ) + u)) =
          Real.exp (-wfK i * (t0 : ℝ)) * Real.exp (-wfK i * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; field_simp [hk_pos.ne']; ring
    have hE0_le1 : |E0| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
    have hEu_le2 : |Eu| ≤ 2 := by
      rw [abs_of_pos (Real.exp_pos _)]
      have ha : -wfK i * u ≤ 1 / 2 := by
        nlinarith [(neg_le_abs u).trans hu_abs, (le_abs_self u).trans hu_abs]
      exact (Real.exp_le_exp.mpr ha).trans wf_exp_half_le_two
    have hYu_le : |Yu| ≤ 2 * (hw : ℝ) := by
      dsimp only [Yu]; rw [wf_one_sub_exp_div_eq_int hk_pos.ne']
      have hv_bd : ∀ v ∈ Set.uIcc 0 u, ‖Real.exp (-wfK i * v)‖ ≤ (2 : ℝ) := fun v hv => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hv_abs : |v| ≤ (hw : ℝ) := by
          rcases Set.mem_uIcc.mp hv with h0v | hv0
          · rw [abs_of_nonneg h0v.1]; exact h0v.2.trans ((le_abs_self u).trans hu_abs)
          · rw [abs_of_nonpos hv0.2]; linarith [(neg_le_abs u).trans hu_abs, hv0.1]
        have ha : -wfK i * v ≤ 1 / 2 := by
          nlinarith [(neg_le_abs v).trans hv_abs, (le_abs_self v).trans hv_abs]
        exact (Real.exp_le_exp.mpr ha).trans wf_exp_half_le_two
      rw [← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun v hv =>
        hv_bd v (Set.uIoc_subset_uIcc hv)).trans
        (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hu_abs zero_le_two)
    have hEu_err := wf_exp_taylor_err hk_pos.le hk0_pos.le hdk hu_abs hkhw hk0hw (by decide : 0 < 7)
    have hYu_err := wf_onesub_taylor_err hk_pos hk0_pos hdk hu_abs hkhw hk0hw (by decide : 1 ≤ 7)
    have hdc_exp : |(p - (q0 : ℝ)) * E0 - (c_exp : ℝ)| ≤ (dc_exp : ℝ) := by
      have hid : (p - (q0 : ℝ)) * E0 - (c_exp : ℝ) =
          (p - (p_m : ℝ)) * E0 + ((p_m : ℝ) - (q0 : ℝ)) * (E0 - (e0 : ℝ)) +
          (((p_m : ℝ) - (q0 : ℝ)) * (e0 : ℝ) - (c_exp : ℝ)) := by ring
      rw [hid]; refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hp hE0_le1 (abs_nonneg _) ((abs_nonneg _).trans hp)
      have h2 := mul_le_mul_of_nonneg_left hey.2.1 (abs_nonneg ((p_m : ℝ) - (q0 : ℝ)))
      dsimp only [dc_exp]; push_cast; linarith
    have hdc_one : |-(β : ℝ) * E0 - (c_one : ℝ)| ≤ (dc_one : ℝ) := by
      have hid : -(β : ℝ) * E0 - (c_one : ℝ) =
          -(β : ℝ) * (E0 - (e0 : ℝ)) + (-(β : ℝ) * (e0 : ℝ) - (c_one : ℝ)) := by ring
      rw [hid]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg]
      have h1 := mul_le_mul_of_nonneg_left hey.2.1 (abs_nonneg (β : ℝ))
      dsimp only [dc_one]; push_cast; linarith
    have hDpoly_val : wfEval D_poly u =
        ((c_const : ℝ) + ((β : ℝ) + (μ : ℝ)) * u) +
        (c_exp : ℝ) * wfEval (wfExpTaylor (-wfK0 i) 7) u +
        (c_one : ℝ) * wfEval (wfOneSubExpDiv (wfK0 i) 7) u := by
      simp only [D_poly, wfEval_add, wfEval_scale, wfEval]; push_cast; ring
    have hD_diff : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s) -
        wfEval D_round u| ≤ (dD : ℝ) := by
      have hid1 : wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s) -
          wfEval D_poly u =
          -(β : ℝ) * (Y0 - (y0 : ℝ)) +
          (((p - (q0 : ℝ)) * E0 - (c_exp : ℝ)) * Eu +
            (c_exp : ℝ) * (Eu - wfEval (wfExpTaylor (-wfK0 i) 7) u)) +
          ((-(β : ℝ) * E0 - (c_one : ℝ)) * Yu +
            (c_one : ℝ) * (Yu - wfEval (wfOneSubExpDiv (wfK0 i) 7) u)) := by
        rw [hD_id, hDpoly_val]; dsimp only [c_const]; push_cast; ring
      have h1 : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s) -
          wfEval D_poly u| ≤ |(β : ℝ)| * (dy0 : ℝ) + 2 * (dc_exp : ℝ) +
          |(c_exp : ℝ)| * (wfErrExp (wfK0 i) (wfDk i) hw 7 : ℝ) +
          2 * (hw : ℝ) * (dc_one : ℝ) +
          |(c_one : ℝ)| * (wfErrOneSub (wfK0 i) (wfDk i) hw 7 : ℝ) := by
        rw [hid1]; refine (abs_add_three _ _ _).trans ?_
        have ha1 := abs_add_le (((p - (q0 : ℝ)) * E0 - (c_exp : ℝ)) * Eu)
          ((c_exp : ℝ) * (Eu - wfEval (wfExpTaylor (-wfK0 i) 7) u))
        have ha2 := abs_add_le ((-(β : ℝ) * E0 - (c_one : ℝ)) * Yu)
          ((c_one : ℝ) * (Yu - wfEval (wfOneSubExpDiv (wfK0 i) 7) u))
        simp only [abs_mul, abs_neg] at ha1 ha2 ⊢
        have hb0 := mul_le_mul_of_nonneg_left hey.2.2 (abs_nonneg (β : ℝ))
        have hb1 := mul_le_mul hdc_exp hEu_le2 (abs_nonneg _) ((abs_nonneg _).trans hdc_exp)
        have hb2 := mul_le_mul_of_nonneg_left hEu_err (abs_nonneg (c_exp : ℝ))
        have hb3 := mul_le_mul hdc_one hYu_le (abs_nonneg _) ((abs_nonneg _).trans hdc_one)
        have hb4 := mul_le_mul_of_nonneg_left hYu_err (abs_nonneg (c_one : ℝ))
        linarith
      have h2 : |wfEval D_poly u - wfEval D_round u| ≤
          (wfAbsEval (wfSub D_poly D_round) hw : ℝ) := by
        rw [← wfEval_sub]; exact wfEval_abs_le _ hu_abs
      refine (abs_sub_le _ (wfEval D_poly u) _).trans ?_
      dsimp only [dD]; push_cast; linarith
    have hM_poly : (M0 : ℝ) - (μ : ℝ) * s = wfEval [m_c, -μ] u := by
      rw [hs_eq]; dsimp only [m_c]; simp only [wfEval]; push_cast; ring
    have hS_diff : |(wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s)) /
          ((M0 : ℝ) - (μ : ℝ) * s) - wfEval S_poly u| ≤ (dS : ℝ) := by
      rw [div_sub' hMs_pos.ne', abs_div, abs_of_pos hMs_pos]
      have hnum : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s) -
          ((M0 : ℝ) - (μ : ℝ) * s) * wfEval S_poly u| ≤
          (dD : ℝ) + (wfAbsEval (wfSub D_round (wfMul [m_c, -μ] S_poly)) hw : ℝ) := by
        have hprod : ((M0 : ℝ) - (μ : ℝ) * s) * wfEval S_poly u =
            wfEval (wfMul [m_c, -μ] S_poly) u := by
          rw [hM_poly, wfEval_mul]
        rw [hprod]
        have hr := wfEval_abs_le (wfSub D_round (wfMul [m_c, -μ] S_poly)) hu_abs
        rw [wfEval_sub] at hr
        exact (abs_sub_le _ (wfEval D_round u) _).trans (add_le_add hD_diff hr)
      have hnn : 0 ≤ (dD : ℝ) + (wfAbsEval (wfSub D_round (wfMul [m_c, -μ] S_poly)) hw : ℝ) :=
        (abs_nonneg _).trans hnum
      calc _ ≤ ((dD : ℝ) + (wfAbsEval (wfSub D_round (wfMul [m_c, -μ] S_poly)) hw : ℝ)) /
              ((M0 : ℝ) - (μ : ℝ) * (b : ℝ)) :=
            div_le_div₀ hnn hnum hm_min_pos hMs_ge
        _ = (dS : ℝ) := by dsimp only [dS]; push_cast; rfl
    have hdS_nn : (0 : ℝ) ≤ dS := (abs_nonneg _).trans hS_diff
    set St := (wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s)) /
      ((M0 : ℝ) - (μ : ℝ) * s)
    set Sq := wfEval S_poly u
    have hQ_val : wfEval Q_poly u = (wfCQ i : ℝ) * Sq ^ 2 := by
      simp only [Q_poly, wfEval_scale, wfEval_mul]; dsimp only [Sq]; ring
    rw [hQ_val, ← mul_sub, abs_mul, abs_of_nonneg hc_nn,
      show St ^ 2 - Sq ^ 2 = (St - Sq) * (2 * Sq + (St - Sq)) by ring, abs_mul]
    have hSq_abs : |Sq| ≤ (wfAbsEval S_poly hw : ℝ) := wfEval_abs_le S_poly hu_abs
    have hsum_abs : |2 * Sq + (St - Sq)| ≤ 2 * (wfAbsEval S_poly hw : ℝ) + (dS : ℝ) :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
    calc (wfCQ i : ℝ) * (|St - Sq| * |2 * Sq + (St - Sq)|)
        ≤ (wfCQ i : ℝ) * ((dS : ℝ) * (2 * (wfAbsEval S_poly hw : ℝ) + (dS : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hS_diff hsum_abs (abs_nonneg _) hdS_nn) hc_nn
      _ = _ := by ring
  have hcont_f : ContinuousOn (fun s => (wfCQ i : ℝ) *
      (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s)) /
        ((M0 : ℝ) - (μ : ℝ) * s))) ^ 2) (Set.Icc (a : ℝ) (b : ℝ)) := by
    have hAf : Continuous fun s => wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s := by
      dsimp only [wfAffFlow]; fun_prop
    have hMc : Continuous fun s => (M0 : ℝ) - (μ : ℝ) * s := by fun_prop
    refine continuousOn_const.mul ((continuous_const.max continuous_id).comp_continuousOn
      ((hAf.continuousOn.sub hMc.continuousOn).div hMc.continuousOn fun s hs => ?_) |>.pow 2)
    have : (M0 : ℝ) - (μ : ℝ) * (b : ℝ) ≤ (M0 : ℝ) - (μ : ℝ) * s := by nlinarith [hs.2]
    exact (hm_min_pos.trans_le this).ne'
  have hint_f : IntervalIntegrable (fun s => (wfCQ i : ℝ) *
      (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s)) /
        ((M0 : ℝ) - (μ : ℝ) * s))) ^ 2) volume (a : ℝ) (b : ℝ) :=
    (Set.uIcc_of_le hab_r ▸ hcont_f).intervalIntegrable
  have hint_Q : IntervalIntegrable (fun s => wfEval Q_poly (s - (t0 : ℝ))) volume
      (a : ℝ) (b : ℝ) :=
    ((wfEval_continuous Q_poly).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hsymm : ∫ s in (a : ℝ)..(b : ℝ), wfEval Q_poly (s - (t0 : ℝ)) =
      (wfIntSymm Q_poly hw : ℝ) := by
    have ha_eq : (a : ℝ) = (t0 : ℝ) - (hw : ℝ) := by dsimp only [t0, hw]; push_cast; ring
    have hb_eq : (b : ℝ) = (t0 : ℝ) + (hw : ℝ) := by dsimp only [t0, hw]; push_cast; ring
    rw [ha_eq, hb_eq]; exact integral_wfEval_symm Q_poly (t0 : ℝ) hw
  have hint_diff : |(∫ s in (a : ℝ)..(b : ℝ), (wfCQ i : ℝ) *
        (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s)) /
          ((M0 : ℝ) - (μ : ℝ) * s))) ^ 2) - (wfIntSymm Q_poly hw : ℝ)| ≤
      2 * (hw : ℝ) * (wfCQ i : ℝ) * (dS : ℝ) * (2 * (wfAbsEval S_poly hw : ℝ) + (dS : ℝ)) := by
    rw [← hsymm, ← intervalIntegral.integral_sub hint_f hint_Q, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (wfCQ i : ℝ) * (dS : ℝ) * (2 * (wfAbsEval S_poly hw : ℝ) + (dS : ℝ)))
      fun s hs => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hab_r] at hs; rw [Real.norm_eq_abs]
      exact hpt s ⟨hs.1.le, hs.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hab_r),
        show (b : ℝ) - (a : ℝ) = 2 * (hw : ℝ) by dsimp only [hw]; push_cast; ring]; ring
  change |wfIntSymm Q_poly hw - I_mid| +
    2 * hw * wfCQ i * dS * (2 * wfAbsEval S_poly hw + dS) ≤ I_err at hquad
  have hfin := Rat.cast_le (K := ℝ).mpr hquad
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_abs, Rat.cast_ofNat] at hfin
  exact (abs_sub_le _ (wfIntSymm Q_poly hw : ℝ) _).trans (by linarith)

/-- Inactive transit-piece certificate (`wfPieceRisk = 0`). -/
theorem wf_trans_inact {p : ℝ} {p_m p_e q0 β M0 μ L p_next e_next : ℚ} (i : Fin 3)
    (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hstep : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (L : ℝ) - (p_next : ℝ)| ≤ (e_next : ℝ))
    (h : wfMonoCert i p_m p_e q0 β μ L ∧ 0 ≤ μ ∧ 0 < M0 - μ * L ∧ p_next + e_next ≤ M0 - μ * L) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) (β : ℝ) (M0 : ℝ) (μ : ℝ) (L : ℝ) -
      ((0 : ℚ) : ℝ)| ≤ ((0 : ℚ) : ℝ) := by
  have hmono := wf_affExcess_mono (M0 := M0) i hp h.1
  have hLr : (0 : ℝ) ≤ L := Rat.cast_nonneg.mpr h.1.1
  have hμr : (0 : ℝ) ≤ μ := Rat.cast_nonneg.mpr h.2.1
  have hmL : (0 : ℝ) < (M0 : ℝ) - (μ : ℝ) * (L : ℝ) := by
    have h1 := Rat.cast_lt (K := ℝ).mpr h.2.2.1; push_cast at h1; exact h1
  have hend_le : wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (L : ℝ) -
      ((M0 : ℝ) - (μ : ℝ) * (L : ℝ)) ≤ 0 := by
    have h1 := Rat.cast_le (K := ℝ).mpr h.2.2.2; push_cast at h1
    linarith [(abs_le.mp hstep).2]
  have hz : wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) (β : ℝ) (M0 : ℝ) (μ : ℝ) (L : ℝ) = 0 := by
    dsimp only [wfPieceRisk]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hLr] at hs
    have hMs : 0 < (M0 : ℝ) - (μ : ℝ) * s := hmL.trans_le (by nlinarith [hs.2])
    have hle := (hmono hs ⟨hLr, le_rfl⟩ hs.2).trans hend_le
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hMs.le), zero_pow two_ne_zero, mul_zero]
  rw [hz]; simp

/-- Strictly-active transit-piece certificate on `[0, L]`. -/
theorem wf_trans_allpos {p : ℝ} {p_m p_e q0 β M0 μ L e0 de0 y0 dy0 : ℚ} (i : Fin 3)
    (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hey : wfEY i ((0 + L) / 2) e0 de0 y0 dy0)
    (c_exp c_one : ℚ) (D_round S_poly : List ℚ) {I_mid I_err : ℚ}
    (h : M0 ≤ p_m - p_e ∧ wfMonoCert i p_m p_e q0 β μ L ∧
      wfQuadCert i p_m p_e q0 β M0 μ 0 L e0 de0 y0 dy0 c_exp c_one D_round S_poly I_mid I_err) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) (β : ℝ) (M0 : ℝ) (μ : ℝ) (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  have hmono := wf_affExcess_mono (M0 := M0) i hp h.2.1
  have h0_nn : 0 ≤ wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) 0 - ((M0 : ℝ) - (μ : ℝ) * 0) := by
    dsimp only [wfAffFlow]; simp only [mul_zero, Real.exp_zero, sub_self, zero_div, mul_one,
      sub_zero]
    have h1 := Rat.cast_le (K := ℝ).mpr h.1; push_cast at h1; linarith [(abs_le.mp hp).1]
  have hLr : (0 : ℝ) ≤ L := Rat.cast_nonneg.mpr h.2.1.1
  simpa only [wfPieceRisk, Rat.cast_zero] using wf_quad_mk i hp hey
    (fun s hs => h0_nn.trans (hmono ⟨le_rfl, hLr⟩ (by simpa using hs) (by simpa using hs.1)))
    D_round S_poly h.2.2

/-- Crossing transit-piece certificate on `[0, L]` with root bracket `[r_lo, r_hi]`. -/
theorem wf_trans_cross {p : ℝ} {p_m p_e q0 β M0 μ L r_lo vlo elo r_hi vhi ehi e0 de0 y0 dy0 : ℚ}
    (i : Fin 3) (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hlo : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (r_lo : ℝ) - (vlo : ℝ)| ≤ (elo : ℝ))
    (hhi : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (r_hi : ℝ) - (vhi : ℝ)| ≤ (ehi : ℝ))
    (hey : wfEY i ((r_hi + L) / 2) e0 de0 y0 dy0)
    (c_exp c_one : ℚ) (D_round S_poly : List ℚ) (I_err_act : ℚ) {I_mid I_err : ℚ}
    (h : 0 ≤ r_lo ∧ r_lo ≤ r_hi ∧ r_hi ≤ L ∧
      vlo + elo ≤ M0 - μ * r_lo ∧ M0 - μ * r_hi ≤ vhi - ehi ∧
      wfMonoCert i p_m p_e q0 β μ L ∧
      I_err_act + wfCQ i * (r_hi - r_lo) *
        (((vhi + ehi) - (M0 - μ * r_hi)) / (M0 - μ * r_hi)) ^ 2 ≤ I_err ∧
      wfQuadCert i p_m p_e q0 β M0 μ r_hi L e0 de0 y0 dy0 c_exp c_one
        D_round S_poly I_mid I_err_act) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) (β : ℝ) (M0 : ℝ) (μ : ℝ) (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  obtain ⟨hrlo0, hr_lh, hr_hL, h_vlo, h_vhi, hm_cert, h_tot, hq_cert⟩ := h
  have hmono := wf_affExcess_mono (M0 := M0) i hp hm_cert
  have hrlo_r : (0 : ℝ) ≤ r_lo := Rat.cast_nonneg.mpr hrlo0
  have hr_le : (r_lo : ℝ) ≤ r_hi := Rat.cast_le.mpr hr_lh
  have hrhi_L : (r_hi : ℝ) ≤ L := Rat.cast_le.mpr hr_hL
  have hμ_nn : (0 : ℝ) ≤ μ := Rat.cast_nonneg.mpr hq_cert.2.2.1
  have hmL_pos : 0 < (M0 : ℝ) - (μ : ℝ) * (L : ℝ) := by
    have h1 := Rat.cast_lt (K := ℝ).mpr hq_cert.2.2.2.1; push_cast at h1; exact h1
  let f : ℝ → ℝ := fun s => (wfCQ i : ℝ) *
    (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s - ((M0 : ℝ) - (μ : ℝ) * s)) /
      ((M0 : ℝ) - (μ : ℝ) * s))) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 (L : ℝ)) := by
    have hAf : Continuous fun s => wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s := by
      dsimp only [wfAffFlow]; fun_prop
    have hMc : Continuous fun s => (M0 : ℝ) - (μ : ℝ) * s := by fun_prop
    refine continuousOn_const.mul ((continuous_const.max continuous_id).comp_continuousOn
      ((hAf.continuousOn.sub hMc.continuousOn).div hMc.continuousOn fun s hs => ?_) |>.pow 2)
    have : (M0 : ℝ) - (μ : ℝ) * (L : ℝ) ≤ (M0 : ℝ) - (μ : ℝ) * s := by nlinarith [hs.2]
    exact (hmL_pos.trans_le this).ne'
  have hint : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ (L : ℝ) → IntervalIntegrable f volume x y :=
    fun {x y} hx hxy hy => (Set.uIcc_of_le hxy ▸ hf_cont.mono (Set.Icc_subset_Icc hx hy))
      |>.intervalIntegrable
  have hsplit : wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) (β : ℝ) (M0 : ℝ) (μ : ℝ) (L : ℝ) =
      (∫ s in (0 : ℝ)..(r_lo : ℝ), f s) + (∫ s in (r_lo : ℝ)..(r_hi : ℝ), f s) +
      ∫ s in (r_hi : ℝ)..(L : ℝ), f s := by
    dsimp only [wfPieceRisk, f]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl (hrlo_r.trans hr_le) hrhi_L) (hint (hrlo_r.trans hr_le) hrhi_L le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hrlo_r (hr_le.trans hrhi_L)) (hint hrlo_r hr_le hrhi_L)]
  have hD_lo : wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (r_lo : ℝ) -
      ((M0 : ℝ) - (μ : ℝ) * (r_lo : ℝ)) ≤ 0 := by
    have h1 := Rat.cast_le (K := ℝ).mpr h_vlo; push_cast at h1; linarith [(abs_le.mp hlo).2]
  have hD_hi_ge : 0 ≤ wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (r_hi : ℝ) -
      ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ)) := by
    have h1 := Rat.cast_le (K := ℝ).mpr h_vhi; push_cast at h1; linarith [(abs_le.mp hhi).1]
  have hD_hi_le : wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (r_hi : ℝ) -
      ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ)) ≤
      ((vhi : ℝ) + (ehi : ℝ)) - ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ)) := by
    linarith [(abs_le.mp hhi).2]
  have h1_zero : ∫ s in (0 : ℝ)..(r_lo : ℝ), f s = 0 := by
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hrlo_r] at hs
    have hMs : 0 < (M0 : ℝ) - (μ : ℝ) * s :=
      hmL_pos.trans_le (by nlinarith [hs.2.trans (hr_le.trans hrhi_L)])
    have hle := (hmono ⟨hs.1, hs.2.trans (hr_le.trans hrhi_L)⟩
      ⟨hrlo_r, hr_le.trans hrhi_L⟩ hs.2).trans hD_lo
    dsimp only [f]
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hMs.le), zero_pow two_ne_zero, mul_zero]
  have hc_nn : (0 : ℝ) ≤ wfCQ i := by fin_cases i <;> norm_num [wfCQ]
  have h2_nn : 0 ≤ ∫ s in (r_lo : ℝ)..(r_hi : ℝ), f s :=
    intervalIntegral.integral_nonneg hr_le fun s _ => mul_nonneg hc_nn (sq_nonneg _)
  have h2_le : ∫ s in (r_lo : ℝ)..(r_hi : ℝ), f s ≤ (wfCQ i : ℝ) * ((r_hi : ℝ) - (r_lo : ℝ)) *
      ((((vhi : ℝ) + (ehi : ℝ)) - ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ))) /
        ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ))) ^ 2 := by
    have hm_hi : 0 < (M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ) := hmL_pos.trans_le (by nlinarith)
    refine (intervalIntegral.integral_mono_on hr_le (hint hrlo_r hr_le hrhi_L)
      intervalIntegrable_const (g := fun _ => (wfCQ i : ℝ) *
        ((((vhi : ℝ) + (ehi : ℝ)) - ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ))) /
          ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ))) ^ 2) fun s hs => ?_).trans_eq ?_
    · have hMs_ge : (M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ) ≤ (M0 : ℝ) - (μ : ℝ) * s := by
        nlinarith [hs.2]
      have hDs_le := (hmono ⟨hrlo_r.trans hs.1, hs.2.trans hrhi_L⟩
        ⟨hrlo_r.trans hr_le, hrhi_L⟩ hs.2).trans hD_hi_le
      have hdiv_le : max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) s -
          ((M0 : ℝ) - (μ : ℝ) * s)) / ((M0 : ℝ) - (μ : ℝ) * s)) ≤
          (((vhi : ℝ) + (ehi : ℝ)) - ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ))) /
            ((M0 : ℝ) - (μ : ℝ) * (r_hi : ℝ)) := by
        refine max_le (div_nonneg (hD_hi_ge.trans hD_hi_le) hm_hi.le) ?_
        exact (div_le_div_of_nonneg_right hDs_le (hm_hi.le.trans hMs_ge)).trans
          (div_le_div_of_nonneg_left (hD_hi_ge.trans hD_hi_le) hm_hi hMs_ge)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_left _ _) hdiv_le 2) hc_nn
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h3 := wf_quad_mk i hp hey
    (fun s hs => hD_hi_ge.trans (hmono ⟨hrlo_r.trans hr_le, hrhi_L⟩
      ⟨(hrlo_r.trans hr_le).trans hs.1, hs.2⟩ hs.1))
    D_round S_poly hq_cert
  have htot := Rat.cast_le (K := ℝ).mpr h_tot; push_cast at htot
  rw [hsplit, h1_zero, zero_add, abs_le]
  exact ⟨by linarith [(abs_le.mp h3).1], by linarith [(abs_le.mp h3).2]⟩

/-- Inactive hold-piece certificate (`wfPieceRisk = 0`). -/
theorem wf_hold_inact {p : ℝ} {p_m p_e q0 M0 L : ℚ} (i : Fin 3)
    (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (h : 0 ≤ L ∧ 0 < M0 ∧ q0 ≤ M0 ∧ p_m + p_e ≤ M0) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) 0 (M0 : ℝ) 0 (L : ℝ) -
      ((0 : ℚ) : ℝ)| ≤ ((0 : ℚ) : ℝ) := by
  obtain ⟨hk_pos, _, _⟩ := wf_rate_spec i
  have hLr : (0 : ℝ) ≤ L := Rat.cast_nonneg.mpr h.1
  have hM_pos : (0 : ℝ) < M0 := Rat.cast_pos.mpr h.2.1
  have hq_le : (q0 : ℝ) ≤ M0 := Rat.cast_le.mpr h.2.2.1
  have hp_le : p ≤ M0 := by
    have h1 := Rat.cast_le (K := ℝ).mpr h.2.2.2; push_cast at h1; linarith [(abs_le.mp hp).2]
  have hz : wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) 0 (M0 : ℝ) 0 (L : ℝ) = 0 := by
    dsimp only [wfPieceRisk, wfAffFlow]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hLr] at hs
    simp only [zero_mul, add_zero, sub_zero]
    have he1 : Real.exp (-wfK i * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have he0 : 0 ≤ Real.exp (-wfK i * s) := (Real.exp_pos _).le
    have hle : (q0 : ℝ) + (p - (q0 : ℝ)) * Real.exp (-wfK i * s) - (M0 : ℝ) ≤ 0 := by
      have hid : (q0 : ℝ) + (p - (q0 : ℝ)) * Real.exp (-wfK i * s) - (M0 : ℝ) =
          ((q0 : ℝ) - (M0 : ℝ)) * (1 - Real.exp (-wfK i * s)) +
          (p - (M0 : ℝ)) * Real.exp (-wfK i * s) := by ring
      rw [hid]; nlinarith
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hM_pos.le), zero_pow two_ne_zero, mul_zero]
  rw [hz]; simp

/-- Strictly-active hold-piece certificate on `[0, L]`. -/
theorem wf_hold_allpos {p : ℝ} {p_m p_e q0 M0 L p_end e_end e0 de0 y0 dy0 : ℚ} (i : Fin 3)
    (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hend : |wfAffFlow (wfK i) p (q0 : ℝ) 0 (L : ℝ) - (p_end : ℝ)| ≤ (e_end : ℝ))
    (hey : wfEY i ((0 + L) / 2) e0 de0 y0 dy0)
    (c_exp : ℚ) (D_round S_poly : List ℚ) {I_mid I_err : ℚ}
    (h : q0 ≤ p_m - p_e ∧ M0 ≤ p_end - e_end ∧
      wfQuadCert i p_m p_e q0 0 M0 0 0 L e0 de0 y0 dy0 c_exp 0 D_round S_poly I_mid I_err) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) 0 (M0 : ℝ) 0 (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  obtain ⟨hk_pos, _, _⟩ := wf_rate_spec i
  have hp_ge_q : 0 ≤ p - (q0 : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr h.1; push_cast at h1; linarith [(abs_le.mp hp).1]
  have hend_ge : (M0 : ℝ) ≤ wfAffFlow (wfK i) p (q0 : ℝ) 0 (L : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr h.2.1; push_cast at h1; linarith [(abs_le.mp hend).1]
  simpa only [wfPieceRisk, Rat.cast_zero] using wf_quad_mk (β := 0) (μ := 0) (c_one := 0) i hp hey
    (fun s hs => by
      have hexp : Real.exp (-wfK i * (L : ℝ)) ≤ Real.exp (-wfK i * s) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      have hge : wfAffFlow (wfK i) p (q0 : ℝ) 0 (L : ℝ) ≤ wfAffFlow (wfK i) p (q0 : ℝ) 0 s := by
        dsimp only [wfAffFlow]; simp only [zero_mul, add_zero, sub_zero]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hexp hp_ge_q) _
      simp only [Rat.cast_zero, zero_mul, sub_zero]; linarith)
    D_round S_poly h.2.2

/-- Crossing hold-piece certificate on `[0, L]` with root bracket `[r_lo, r_hi]`. -/
theorem wf_hold_cross {p : ℝ} {p_m p_e q0 M0 L r_lo vlo elo r_hi vhi ehi e0 de0 y0 dy0 : ℚ}
    (i : Fin 3) (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hlo : |wfAffFlow (wfK i) p (q0 : ℝ) 0 (r_lo : ℝ) - (vlo : ℝ)| ≤ (elo : ℝ))
    (hhi : |wfAffFlow (wfK i) p (q0 : ℝ) 0 (r_hi : ℝ) - (vhi : ℝ)| ≤ (ehi : ℝ))
    (hey : wfEY i ((0 + r_lo) / 2) e0 de0 y0 dy0)
    (c_exp : ℚ) (D_round S_poly : List ℚ) (I_err_act : ℚ) {I_mid I_err : ℚ}
    (h : q0 ≤ p_m - p_e ∧ 0 ≤ r_lo ∧ r_lo ≤ r_hi ∧ r_hi ≤ L ∧
      M0 ≤ vlo - elo ∧ vhi + ehi ≤ M0 ∧
      I_err_act + wfCQ i * (r_hi - r_lo) * (((vlo + elo) - M0) / M0) ^ 2 ≤ I_err ∧
      wfQuadCert i p_m p_e q0 0 M0 0 0 r_lo e0 de0 y0 dy0 c_exp 0
        D_round S_poly I_mid I_err_act) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) 0 (M0 : ℝ) 0 (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  obtain ⟨hq_pm, hrlo0, hr_lh, hr_hL, h_vlo, h_vhi, h_tot, hq_cert⟩ := h
  obtain ⟨hk_pos, _, _⟩ := wf_rate_spec i
  have hp_ge_q : 0 ≤ p - (q0 : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr hq_pm; push_cast at h1; linarith [(abs_le.mp hp).1]
  have hanti : Antitone (wfAffFlow (wfK i) p (q0 : ℝ) 0) := fun x y hxy => by
    dsimp only [wfAffFlow]; simp only [zero_mul, add_zero, sub_zero]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hp_ge_q) _
  have hr_le : (r_lo : ℝ) ≤ r_hi := Rat.cast_le.mpr hr_lh
  have hrhi_L : (r_hi : ℝ) ≤ L := Rat.cast_le.mpr hr_hL
  have hM_pos : 0 < (M0 : ℝ) := by
    have h1 := Rat.cast_lt (K := ℝ).mpr hq_cert.2.2.2.1; push_cast at h1; linarith
  let f : ℝ → ℝ := fun s => (wfCQ i : ℝ) *
    (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) 0 s - ((M0 : ℝ) - 0 * s)) / ((M0 : ℝ) - 0 * s))) ^ 2
  have hf_cont : Continuous f := by
    have hf_eq : f = fun s => (wfCQ i : ℝ) *
        (max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) 0 s - (M0 : ℝ)) / (M0 : ℝ))) ^ 2 := by
      ext s; dsimp only [f]; simp
    rw [hf_eq]; dsimp only [wfAffFlow]; fun_prop
  have hsplit : wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) 0 (M0 : ℝ) 0 (L : ℝ) =
      (∫ s in (0 : ℝ)..(r_lo : ℝ), f s) + (∫ s in (r_lo : ℝ)..(r_hi : ℝ), f s) +
      ∫ s in (r_hi : ℝ)..(L : ℝ), f s := by
    dsimp only [wfPieceRisk, f]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (r_hi : ℝ))
        (hf_cont.intervalIntegrable (r_hi : ℝ) (L : ℝ)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (r_lo : ℝ))
        (hf_cont.intervalIntegrable (r_lo : ℝ) (r_hi : ℝ))]
  have hlo_ge : (M0 : ℝ) ≤ wfAffFlow (wfK i) p (q0 : ℝ) 0 (r_lo : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr h_vlo; push_cast at h1; linarith [(abs_le.mp hlo).1]
  have hlo_le : wfAffFlow (wfK i) p (q0 : ℝ) 0 (r_lo : ℝ) ≤ (vlo : ℝ) + (elo : ℝ) := by
    linarith [(abs_le.mp hlo).2]
  have hhi_le : wfAffFlow (wfK i) p (q0 : ℝ) 0 (r_hi : ℝ) ≤ (M0 : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr h_vhi; push_cast at h1; linarith [(abs_le.mp hhi).2]
  have h1 := wf_quad_mk (β := 0) (μ := 0) (c_one := 0) i hp hey
    (fun s hs => by
      simp only [Rat.cast_zero, zero_mul, sub_zero] at hs ⊢
      linarith [hanti hs.2, hlo_ge])
    D_round S_poly hq_cert
  simp only [Rat.cast_zero] at h1
  have h3_zero : ∫ s in (r_hi : ℝ)..(L : ℝ), f s = 0 := by
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hrhi_L] at hs; dsimp only [f]; simp only [zero_mul, sub_zero]
    have hle : wfAffFlow (wfK i) p (q0 : ℝ) 0 s - (M0 : ℝ) ≤ 0 := by
      linarith [hanti hs.1, hhi_le]
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hM_pos.le), zero_pow two_ne_zero, mul_zero]
  have hc_nn : (0 : ℝ) ≤ wfCQ i := by fin_cases i <;> norm_num [wfCQ]
  have h2_nn : 0 ≤ ∫ s in (r_lo : ℝ)..(r_hi : ℝ), f s :=
    intervalIntegral.integral_nonneg hr_le fun s _ => mul_nonneg hc_nn (sq_nonneg _)
  have h2_le : ∫ s in (r_lo : ℝ)..(r_hi : ℝ), f s ≤
      (wfCQ i : ℝ) * ((r_hi : ℝ) - (r_lo : ℝ)) *
        (((vlo : ℝ) + (elo : ℝ) - (M0 : ℝ)) / (M0 : ℝ)) ^ 2 := by
    refine (intervalIntegral.integral_mono_on hr_le (hf_cont.intervalIntegrable _ _)
      intervalIntegrable_const (g := fun _ => (wfCQ i : ℝ) *
        (((vlo : ℝ) + (elo : ℝ) - (M0 : ℝ)) / (M0 : ℝ)) ^ 2) fun s hs => ?_).trans_eq ?_
    · dsimp only [f]; simp only [zero_mul, sub_zero]
      have hdiv_le : max 0 ((wfAffFlow (wfK i) p (q0 : ℝ) 0 s - (M0 : ℝ)) / (M0 : ℝ)) ≤
          ((vlo : ℝ) + (elo : ℝ) - (M0 : ℝ)) / (M0 : ℝ) :=
        max_le (div_nonneg (by linarith) hM_pos.le)
          (div_le_div_of_nonneg_right (by linarith [hanti hs.1]) hM_pos.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hdiv_le 2) hc_nn
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have htot := Rat.cast_le (K := ℝ).mpr h_tot; push_cast at htot
  rw [hsplit, h3_zero, add_zero, abs_le]
  exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩

/-- Sum-of-3 triangle-inequality helper for combining compartment risk bounds. -/
theorem wf_sum3_err {x0 x1 x2 : ℝ} {m0 e0 m1 e1 m2 e2 mTot eTot : ℚ}
    (h0 : |x0 - (m0 : ℝ)| ≤ (e0 : ℝ)) (h1 : |x1 - (m1 : ℝ)| ≤ (e1 : ℝ))
    (h2 : |x2 - (m2 : ℝ)| ≤ (e2 : ℝ))
    (h : |(m0 + m1 + m2) - mTot| + e0 + e1 + e2 ≤ eTot) :
    |(x0 + x1 + x2) - (mTot : ℝ)| ≤ (eTot : ℝ) := by
  have hr := Rat.cast_le (K := ℝ).mpr h; push_cast at hr
  have hm_bd : |(m0 : ℝ) + m1 + m2 - mTot| ≤ |(m0 : ℝ) + m1 + m2 - mTot| := le_rfl
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp hm_bd).1],
    by linarith [(abs_le.mp h0).2, (abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp hm_bd).2]⟩

/-- Combine 3-compartment affine flow and piece-risk bounds at arc top depth `zs`. -/
theorem wf_aff3_mk {P : EuclideanSpace ℝ (Fin 3)} {qs β zs L : ℚ}
    {pn0 en0 pn1 en1 pn2 en2 M0_0 M0_1 M0_2 r0 e0 r1 e1 r2 e2 rTot eTot : ℚ}
    (hs0 : |wfAffFlow (wfK 0) (P 0) (qs : ℝ) (β : ℝ) (L : ℝ) - (pn0 : ℝ)| ≤ (en0 : ℝ))
    (hs1 : |wfAffFlow (wfK 1) (P 1) (qs : ℝ) (β : ℝ) (L : ℝ) - (pn1 : ℝ)| ≤ (en1 : ℝ))
    (hs2 : |wfAffFlow (wfK 2) (P 2) (qs : ℝ) (β : ℝ) (L : ℝ) - (pn2 : ℝ)| ≤ (en2 : ℝ))
    (hr0 : |wfPieceRisk (wfCQ 0 : ℝ) (wfK 0) (P 0) (qs : ℝ) (β : ℝ) (M0_0 : ℝ)
      ((27 / 50 : ℚ) : ℝ) (L : ℝ) - (r0 : ℝ)| ≤ (e0 : ℝ))
    (hr1 : |wfPieceRisk (wfCQ 1 : ℝ) (wfK 1) (P 1) (qs : ℝ) (β : ℝ) (M0_1 : ℝ)
      ((99 / 200 : ℚ) : ℝ) (L : ℝ) - (r1 : ℝ)| ≤ (e1 : ℝ))
    (hr2 : |wfPieceRisk (wfCQ 2 : ℝ) (wfK 2) (P 2) (qs : ℝ) (β : ℝ) (M0_2 : ℝ)
      ((9 / 20 : ℚ) : ℝ) (L : ℝ) - (r2 : ℝ)| ≤ (e2 : ℝ))
    (h : M0_0 = 95 / 100 + 6 / 10 * (1 + zs / 10) ∧
      M0_1 = 8 / 10 + 55 / 100 * (1 + zs / 10) ∧
      M0_2 = 65 / 100 + 5 / 10 * (1 + zs / 10) ∧
      |(r0 + r1 + r2) - rTot| + e0 + e1 + e2 ≤ eTot) :
    wfBox (WithLp.toLp 2 fun i => wfAffFlow (wfK i) (P i) (qs : ℝ) (β : ℝ) (L : ℝ))
      ![pn0, pn1, pn2] ![en0, en1, en2] ∧
    |(∑ i : Fin 3, wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) (qs : ℝ) (β : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zs : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) (L : ℝ)) - (rTot : ℝ)| ≤ (eTot : ℝ) := by
  refine ⟨fun i => by fin_cases i <;> [exact hs0; exact hs1; exact hs2], ?_⟩
  have hm0 : (wfAQ 0 : ℝ) + (wfBQ 0 : ℝ) * (1 + (zs : ℝ) / 10) = (M0_0 : ℝ) ∧
      9 / 10 * (wfBQ 0 : ℝ) = ((27 / 50 : ℚ) : ℝ) := by
    rw [h.1]; norm_num [wfAQ, wfBQ]
  have hm1 : (wfAQ 1 : ℝ) + (wfBQ 1 : ℝ) * (1 + (zs : ℝ) / 10) = (M0_1 : ℝ) ∧
      9 / 10 * (wfBQ 1 : ℝ) = ((99 / 200 : ℚ) : ℝ) := by
    rw [h.2.1]; norm_num [wfAQ, wfBQ]
  have hm2 : (wfAQ 2 : ℝ) + (wfBQ 2 : ℝ) * (1 + (zs : ℝ) / 10) = (M0_2 : ℝ) ∧
      9 / 10 * (wfBQ 2 : ℝ) = ((9 / 20 : ℚ) : ℝ) := by
    rw [h.2.2.1]; norm_num [wfAQ, wfBQ]
  rw [Fin.sum_univ_three, hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2]
  exact wf_sum3_err hr0 hr1 hr2 h.2.2.2

end Bounds

end Papers.arxiv_2510_17551
end
