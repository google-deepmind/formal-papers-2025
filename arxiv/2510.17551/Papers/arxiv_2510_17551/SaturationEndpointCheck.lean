module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.WorkedInstance
public import Papers.arxiv_2510_17551.RobustSaturation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Saturation Endpoint Check and Quadrature Framework

Section 10.1 (`ex:saturation-endpoint-check`, `tab:saturation-endpoint-corners`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms. The certified 9-digit worst-case breakdown `(R_1^{wc}, R_2^{wc}, R_3^{wc})` and all 16
corner enclosures of `tab:saturation-endpoint-corners` are proved in `SaturationEndpointCerts.lean`.

## Main declarations

* `satT`, `satTs`, `satQBar`, `satHNom`, `satA`, `satB`, `satC`, `satM`, `satPhi`, `satKLow`,
  `satKHigh`, `satPClosed`, `satCompRisk`, `satRisk`, `satPClosed_eq_tissueCoord`, `satKLow_bounds`,
  `satPwc_T_bounds`, `satRisk_comp0_eq_zero`, `satCheckTheta`, `satCheckUnc`,
  `satCheck_sSup_eq_wc`: exact saturation endpoint numerical instance, vanishing of compartment 1
  risk (`R_1 = 0`) across the 16-corner box, rational Taylor/polynomial quadrature engine, and
  continuum supremum equality (`ex:saturation-endpoint-check`, `tab:saturation-endpoint-corners`).

## Source correspondence

* `main.tex`: Section 10.1, lines 2011–2120
  (`ex:saturation-endpoint-check`, `tab:saturation-endpoint-corners`).

## Formalization notes

None in this module; the companion 9-digit corner and breakdown quadrature certificates reside in
`SaturationEndpointCerts.lean`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Numerical Saturation Endpoint Verification (`ex:saturation-endpoint-check`) -/

/-- Horizon `T = 22.627 / 9` min of the saturation endpoint check. -/
noncomputable def satT : ℝ := 22627 / 9000
/-- Definitional formula for `satT`. -/
theorem satT_def : satT = 22627 / 9000 := by rfl

/-- Oxygen gas-switch time `t_s = 16 / 9` min. -/
noncomputable def satTs : ℝ := 16 / 9
/-- Definitional formula for `satTs`. -/
theorem satTs_def : satTs = 16 / 9 := by rfl

/-- Upper inspired inert pressure trajectory `\overline q(t)` (`ex:saturation-endpoint-check`). -/
noncomputable def satQBar (t : ℝ) : ℝ := if t < satTs then 16 / 10 - 9 / 20 * t else 0
/-- Definitional formula for `satQBar`. -/
theorem satQBar_def (t : ℝ) : satQBar t = if t < satTs then 16 / 10 - 9 / 20 * t else 0 := by rfl

/-- Nominal half-times `(5, 20, 80)` min. -/
noncomputable def satHNom : Fin 3 → ℝ := ![5, 20, 80]
/-- Definitional formula for `satHNom`. -/
theorem satHNom_def : satHNom = ![5, 20, 80] := by rfl

/-- Compartment ceiling intercepts `a = (0.95, 0.80, 0.65)` bar. -/
noncomputable def satA : Fin 3 → ℝ := ![95 / 100, 8 / 10, 65 / 100]
/-- Definitional formula for `satA`. -/
theorem satA_def : satA = ![95 / 100, 8 / 10, 65 / 100] := by rfl

/-- Compartment ceiling slopes `b = (0.60, 0.55, 0.50)`. -/
noncomputable def satB : Fin 3 → ℝ := ![6 / 10, 55 / 100, 5 / 10]
/-- Definitional formula for `satB`. -/
theorem satB_def : satB = ![6 / 10, 55 / 100, 5 / 10] := by rfl

/-- Compartment risk weights `c = (1, 2, 4)`. -/
noncomputable def satC : Fin 3 → ℝ := ![1, 2, 4]
/-- Definitional formula for `satC`. -/
theorem satC_def : satC = ![1, 2, 4] := by rfl

/-- Affine tissue ceiling `M_i(t) = a_i + b_i (3.2627 - 0.9 t)` along the linear ascent. -/
noncomputable def satM (i : Fin 3) (t : ℝ) : ℝ :=
  satA i + satB i * (32627 / 10000 - 9 / 10 * t)
/-- Definitional formula for `satM`. -/
theorem satM_def (i : Fin 3) (t : ℝ) :
    satM i t = satA i + satB i * (32627 / 10000 - 9 / 10 * t) := by rfl

/-- Quadratic compartment oversaturation penalty `φ_i(s) = c_i s^2`. -/
noncomputable def satPhi (i : Fin 3) (s : ℝ) : ℝ := satC i * s ^ 2
/-- Definitional formula for `satPhi`. -/
theorem satPhi_def (i : Fin 3) (s : ℝ) : satPhi i s = satC i * s ^ 2 := by rfl

/-- Worst-case slow rate constants `\underline k_i = log 2 / (1.2 h_i)`. -/
noncomputable def satKLow (i : Fin 3) : ℝ := Real.log 2 / (6 / 5 * satHNom i)
/-- Definitional formula for `satKLow`. -/
theorem satKLow_def (i : Fin 3) : satKLow i = Real.log 2 / (6 / 5 * satHNom i) := by rfl

/-- Fastest rate constants `\overline k_i = 1.2 log 2 / h_i`. -/
noncomputable def satKHigh (i : Fin 3) : ℝ := 6 / 5 * Real.log 2 / satHNom i
/-- Definitional formula for `satKHigh`. -/
theorem satKHigh_def (i : Fin 3) : satKHigh i = 6 / 5 * Real.log 2 / satHNom i := by rfl

/-- Closed-form tissue tension trajectory `P_i^{β,H}(t)` of `ex:saturation-endpoint-check`. -/
noncomputable def satPClosed (β k t : ℝ) : ℝ :=
  if t ≤ satTs then
    β * (16 / 10 - 9 / 20 * t + (9 / 20) / k * (1 - Real.exp (-k * t)))
  else
    β * (16 / 10 - 9 / 20 * satTs + (9 / 20) / k * (1 - Real.exp (-k * satTs))) *
      Real.exp (-k * (t - satTs))

/-- Definitional formula for `satPClosed`. -/
theorem satPClosed_def (β k t : ℝ) :
    satPClosed β k t =
      if t ≤ satTs then
        β * (16 / 10 - 9 / 20 * t + (9 / 20) / k * (1 - Real.exp (-k * t)))
      else
        β * (16 / 10 - 9 / 20 * satTs + (9 / 20) / k * (1 - Real.exp (-k * satTs))) *
          Real.exp (-k * (t - satTs)) := by rfl

/-- Single-compartment risk integral `R_i^{β,H}` for rate `k = log 2 / H_i`. -/
noncomputable def satCompRisk (i : Fin 3) (β k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..satT, satPhi i (max 0 ((satPClosed β k t - satM i t) / satM i t))

/-- Definitional formula for `satCompRisk`. -/
theorem satCompRisk_def (i : Fin 3) (β k : ℝ) :
    satCompRisk i β k =
      ∫ t in (0 : ℝ)..satT, satPhi i (max 0 ((satPClosed β k t - satM i t) / satM i t)) := by rfl

/-- Total risk `R_{β,H}` summing over all three compartments. -/
noncomputable def satRisk (β : ℝ) (H : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, satCompRisk i β (Real.log 2 / H i)

/-- Definitional formula for `satRisk`. -/
theorem satRisk_def (β : ℝ) (H : Fin 3 → ℝ) :
    satRisk β H = ∑ i : Fin 3, satCompRisk i β (Real.log 2 / H i) := by rfl

private lemma satQBar_anti : AntitoneOn satQBar (Set.Ici 0) := fun s _ t _ hst => by
  rw [satQBar_def, satQBar_def, satTs_def] at *; split_ifs <;> linarith

private lemma satQBar_nonneg {t : ℝ} : 0 ≤ satQBar t := by
  rw [satQBar_def, satTs_def]; split_ifs with h <;> linarith

private lemma satQBar_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable satQBar volume a b := by
  refine (satQBar_anti.mono fun x hx => ?_).intervalIntegrable
  rcases Set.mem_uIcc.mp hx with ⟨hax, _⟩ | ⟨hbx, _⟩
  · exact ha.trans hax
  · exact hb.trans hbx

private lemma sec_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private lemma satPClosed_stage1_eq_tissueCoord {β k t : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t)
    (hts : t ≤ satTs) :
    satPClosed β k t = tissueCoord k (β * (16 / 10)) (fun s => β * satQBar s) t := by
  rw [satPClosed_def, ite_eq_left_iff.mpr (fun h => absurd hts h), sec_tissueCoord_val]
  have he_cont : Continuous fun s => Real.exp (-k * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hcongr : ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * (β * satQBar s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * (β * (16 / 10 - 9 / 20 * s)) := by
    refine intervalIntegral.integral_congr_ae ?_
    exact (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ ∂volume, s ≠ satTs).mono fun s hs hm => by
      rw [Set.uIoc_of_le ht0] at hm
      rw [satQBar_def, ite_eq_left_iff.mpr (fun h => absurd (lt_of_le_of_ne (hm.2.trans hts) hs) h)]
  have hftc : ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * (β * (16 / 10 - 9 / 20 * s)) =
      (β * (16 / 10 - 9 / 20 * t) / k + β * (9 / 20) / k ^ 2) -
        Real.exp (-k * t) * (β * (16 / 10) / k + β * (9 / 20) / k ^ 2) := by
    let F : ℝ → ℝ := fun s =>
      Real.exp (-k * (t - s)) * (β * (16 / 10 - 9 / 20 * s) / k + β * (9 / 20) / k ^ 2)
    have hcontF : Continuous fun s => Real.exp (-k * (t - s)) * (β * (16 / 10 - 9 / 20 * s)) :=
      he_cont.mul (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun s _ => by
      have h2 : HasDerivAt (fun x => β * (16 / 10 - 9 / 20 * x) / k + β * (9 / 20) / k ^ 2)
          (-(β * (9 / 20) / k)) s := by
        have hd : HasDerivAt (fun x => 16 / 10 - 9 / 20 * x) (-(9 / 20)) s := by
          convert (hasDerivAt_const s (16 / 10 : ℝ)).sub ((hasDerivAt_id' s).const_mul (9 / 20))
            using 1; ring
        convert (((hd.const_mul β).div_const k).add_const (β * (9 / 20) / k ^ 2)) using 1; ring
      have hd_exp : HasDerivAt (fun x => -k * (t - x)) k s := by
        simpa only [Pi.sub_apply, id_eq] using
          (((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul (-k)).congr_deriv (by ring)
      have he : HasDerivAt (fun x => Real.exp (-k * (t - x)))
          (k * Real.exp (-k * (t - s))) s := by simpa [mul_comm] using hd_exp.exp
      convert he.mul h2 using 1
      have hk_ne := hk.ne'; field_simp [hk_ne]; ring) (hcontF.intervalIntegrable 0 t)
    simpa [F] using hval
  rw [hcongr, hftc]; have hk_ne := hk.ne'; field_simp [hk_ne]; ring

/-- Closed-form trajectory equivalence (`ex:saturation-endpoint-check`): for `k > 0` and
`t ∈ [0, satT]`, `satPClosed β k t` equals `tissueCoord k (β * 1.6) (β * satQBar) t`. -/
theorem satPClosed_eq_tissueCoord {β k t : ℝ} (hk : 0 < k) (ht : t ∈ Set.Icc 0 satT) :
    satPClosed β k t = tissueCoord k (β * (16 / 10)) (fun s => β * satQBar s) t := by
  by_cases hle : t ≤ satTs
  · exact satPClosed_stage1_eq_tissueCoord hk ht.1 hle
  · have hts_lt : satTs < t := lt_of_not_ge hle
    have hts0 : 0 ≤ satTs := by rw [satTs_def]; norm_num
    have he_cont : Continuous fun s => Real.exp (-k * (t - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hq_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable
        (fun s => Real.exp (-k * (t - s)) * (β * satQBar s)) volume a b := fun a b ha hb =>
      ((satQBar_intervalIntegrable ha hb).const_mul β).continuousOn_mul he_cont.continuousOn
    rw [satPClosed_def, ite_eq_right_iff.mpr (fun h => absurd h hle), sec_tissueCoord_val]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hq_int 0 satTs le_rfl hts0) (hq_int satTs t hts0 ht.1)
    have hzero : ∫ s in satTs..t, Real.exp (-k * (t - s)) * (β * satQBar s) = 0 := by
      rw [← intervalIntegral.integral_zero (a := satTs) (b := t) (μ := volume)]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le hts_lt.le] at hs
      rw [satQBar_def, ite_eq_right_iff.mpr (fun h => absurd hs.1 (not_lt.mpr h.le)),
        mul_zero, mul_zero]
    have hexp_split : ∫ s in (0 : ℝ)..satTs, Real.exp (-k * (t - s)) * (β * satQBar s) =
        Real.exp (-k * (t - satTs)) *
          ∫ s in (0 : ℝ)..satTs, Real.exp (-k * (satTs - s)) * (β * satQBar s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by
        symm; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_mul : Real.exp (-k * t) = Real.exp (-k * (t - satTs)) * Real.exp (-k * satTs) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := satPClosed_stage1_eq_tissueCoord (β := β) (k := k) hk hts0 le_rfl
    rw [satPClosed_def, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), sec_tissueCoord_val] at h1
    rw [← hsplit, hzero, add_zero, hexp_split, hexp_mul, h1]; ring

private lemma satPClosed_at_ts (β k : ℝ) :
    satPClosed β k satTs =
      β * (16 / 10 - 9 / 20 * satTs + (9 / 20) / k * (1 - Real.exp (-k * satTs))) := by
  rw [satPClosed_def, ite_eq_left_iff.mpr (fun h => absurd le_rfl h)]

/-! ## Polynomial Quadrature Engine -/

/-- Add two rational polynomials represented as coefficient lists. -/
@[expose] def qAdd : List ℚ → List ℚ → List ℚ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: qAdd xs ys
/-- Scale a rational polynomial by a rational scalar. -/
@[expose] def qScale (c : ℚ) : List ℚ → List ℚ
  | [] => [] | x :: xs => (c * x) :: qScale c xs
/-- Subtract two rational polynomials. -/
@[expose] def qSub (xs ys : List ℚ) : List ℚ := qAdd xs (qScale (-1) ys)
/-- Multiply two rational polynomials. -/
@[expose] def qMul : List ℚ → List ℚ → List ℚ
  | [], _ => [] | x :: xs, ys => qAdd (qScale x ys) (0 :: qMul xs ys)
/-- Evaluate a rational polynomial at a real argument. -/
def qEval : List ℚ → ℝ → ℝ
  | [], _ => 0 | a :: as, x => (a : ℝ) + x * qEval as x
/-- Evaluate a rational polynomial at a rational argument. -/
@[expose] def qEvalQ : List ℚ → ℚ → ℚ
  | [], _ => 0 | a :: as, x => a + x * qEvalQ as x
/-- Evaluate the `ℓ₁` majorant `∑ |a_i| h^i` of a rational polynomial on `[-h, h]`. -/
@[expose] def qAbsEval : List ℚ → ℚ → ℚ
  | [], _ => 0 | a :: as, h => |a| + h * qAbsEval as h
/-- Formal antiderivative shifted helper dividing coefficient `k` by `n + k`. -/
@[expose] def qPrimAux (n : ℕ) : List ℚ → List ℚ
  | [] => [] | a :: as => (a / (n : ℚ)) :: qPrimAux (n + 1) as
/-- Exact symmetric definite integral `∫_{-h}^{h} p(u) du` over `[-h, h]`. -/
@[expose] def qIntSymm (p : List ℚ) (h : ℚ) : ℚ :=
  h * qEvalQ (qPrimAux 1 p) h - (-h) * qEvalQ (qPrimAux 1 p) (-h)
/-- Tabulate `n` coefficients `f k, ..., f (k + n - 1)`. -/
@[expose] def qFrom (f : ℕ → ℚ) (k : ℕ) : ℕ → List ℚ
  | 0 => [] | n + 1 => f k :: qFrom f (k + 1) n
/-- Order-`n` Taylor polynomial for `u ↦ exp (c * u)`. -/
@[expose] def qExpTaylor (c : ℚ) (n : ℕ) : List ℚ :=
  qFrom (fun m => c ^ m / (Nat.factorial m : ℚ)) 0 n
/-- Order-`n` Taylor polynomial for `u ↦ (1 - exp (-c * u)) / c`. -/
@[expose] def qOneSubExpDiv (c : ℚ) (n : ℕ) : List ℚ :=
  qFrom (fun m => if m = 0 then 0 else (-1) ^ (m - 1) * c ^ (m - 1) / (Nat.factorial m : ℚ))
    0 (n + 1)

/-- Polynomial addition commutes with real evaluation `qEval`. -/
theorem qEval_add (p q : List ℚ) (x : ℝ) : qEval (qAdd p q) x = qEval p x + qEval q x := by
  induction p generalizing q with
  | nil => simp [qAdd, qEval]
  | cons a as ih => cases q <;> simp only [qAdd, qEval, Rat.cast_add, ih] <;> ring

/-- Polynomial scaling commutes with real evaluation `qEval`. -/
theorem qEval_scale (c : ℚ) (p : List ℚ) (x : ℝ) :
    qEval (qScale c p) x = (c : ℝ) * qEval p x := by
  induction p with
  | nil => simp [qScale, qEval]
  | cons a as ih => simp only [qScale, qEval, Rat.cast_mul, ih]; ring

/-- Polynomial subtraction commutes with real evaluation `qEval`. -/
theorem qEval_sub (p q : List ℚ) (x : ℝ) : qEval (qSub p q) x = qEval p x - qEval q x := by
  simp only [qSub, qEval_add, qEval_scale, Rat.cast_neg, Rat.cast_one]; ring

/-- Polynomial multiplication commutes with real evaluation `qEval`. -/
theorem qEval_mul (p q : List ℚ) (x : ℝ) : qEval (qMul p q) x = qEval p x * qEval q x := by
  induction p with
  | nil => simp [qMul, qEval]
  | cons a as ih =>
    simp only [qMul, qEval_add, qEval_scale, qEval, Rat.cast_zero, zero_add, ih]; ring

/-- Coercion from rational evaluation `qEvalQ` to real evaluation `qEval`. -/
theorem coe_qEvalQ (p : List ℚ) (x : ℚ) : (qEvalQ p x : ℝ) = qEval p (x : ℝ) := by
  induction p with | nil => simp [qEvalQ, qEval] | cons _ _ ih => simp [qEvalQ, qEval, ih]

/-- Triangle-inequality bound `|qEval p x| ≤ qAbsEval p h` for `|x| ≤ h`. -/
theorem qEval_abs_le (p : List ℚ) {x : ℝ} {h : ℚ} (hx : |x| ≤ (h : ℝ)) :
    |qEval p x| ≤ (qAbsEval p h : ℝ) := by
  induction p with
  | nil => simp [qEval, qAbsEval]
  | cons a as ih =>
    simp only [qEval, qAbsEval, Rat.cast_add, Rat.cast_abs, Rat.cast_mul]
    calc |(a : ℝ) + x * qEval as x|
        ≤ |(a : ℝ)| + |x| * |qEval as x| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ |(a : ℝ)| + (h : ℝ) * (qAbsEval as h : ℝ) :=
          add_le_add_right (mul_le_mul hx ih (abs_nonneg _) ((abs_nonneg x).trans hx)) _

/-- Continuity of `qEval p`. -/
theorem qEval_continuous (p : List ℚ) : Continuous (qEval p) := by
  induction p with
  | nil => simpa [qEval] using continuous_const
  | cons _ _ ih => exact continuous_const.add (continuous_id.mul ih)

private lemma qEval_qPrimAux_hasDerivAt (p : List ℚ) (x : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      HasDerivAt (fun y => y ^ n * qEval (qPrimAux n p) y) (x ^ (n - 1) * qEval p x) x := by
  induction p with
  | nil => intro n _; simpa [qPrimAux, qEval] using hasDerivAt_const x (0 : ℝ)
  | cons a as ih =>
    intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : HasDerivAt (fun y => ((a / (n : ℚ) : ℚ) : ℝ) * y ^ n)
        ((a : ℝ) * x ^ (n - 1)) x := by
      convert ((hasDerivAt_pow n x).const_mul ((a / (n : ℚ) : ℚ) : ℝ)) using 1
      push_cast; field_simp [hn_ne]
    have hsum : (fun y : ℝ => y ^ n * qEval (qPrimAux n (a :: as)) y) = fun y =>
        ((a / (n : ℚ) : ℚ) : ℝ) * y ^ n + y ^ (n + 1) * qEval (qPrimAux (n + 1) as) y := by
      ext y; simp only [qPrimAux, qEval]; ring
    rw [hsum]; convert hd1.add (ih (n + 1) (by omega)) using 1
    cases n with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel, qEval, pow_succ]; ring

/-- Exact symmetric quadrature formula `∫_{t0 - h}^{t0 + h} qEval p (t - t0) dt = qIntSymm p h`. -/
theorem integral_qEval_symm (p : List ℚ) (t0 : ℝ) (h : ℚ) :
    ∫ t in (t0 - h)..(t0 + h), qEval p (t - t0) = (qIntSymm p h : ℝ) := by
  have hsub : ∫ t in (t0 - h)..(t0 + h), qEval p (t - t0) =
      ∫ u in (-(h : ℝ))..(h : ℝ), qEval p u := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => qEval p u) t0]; congr 1 <;> ring
  rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => y ^ 1 * qEval (qPrimAux 1 p) y)
    (fun x _ => by simpa using qEval_qPrimAux_hasDerivAt p x 1 le_rfl)
    ((qEval_continuous p).intervalIntegrable _ _)]
  simp only [qIntSymm, pow_one, Rat.cast_sub, Rat.cast_mul, Rat.cast_neg, coe_qEvalQ]

private lemma qEval_qFrom (f : ℕ → ℚ) (x : ℝ) :
    ∀ n k : ℕ, x ^ k * qEval (qFrom f k n) x =
      ∑ m ∈ Finset.range n, (f (k + m) : ℝ) * x ^ (k + m) := by
  intro n; induction n with
  | zero => intro k; simp [qFrom, qEval]
  | succ n ih =>
    intro k
    rw [qFrom, qEval, mul_add, show x ^ k * (x * qEval (qFrom f (k + 1) n) x) =
        x ^ (k + 1) * qEval (qFrom f (k + 1) n) x by rw [pow_succ]; ring,
      ih (k + 1), Finset.sum_range_succ']
    have hshift : ∑ m ∈ Finset.range n, (f (k + 1 + m) : ℝ) * x ^ (k + 1 + m) =
        ∑ m ∈ Finset.range n, (f (k + (m + 1)) : ℝ) * x ^ (k + (m + 1)) :=
      Finset.sum_congr rfl fun m _ => by simp only [add_assoc, add_comm 1 m]
    rw [hshift]; simp only [Nat.add_zero]; ring

private lemma abs_exp_sub_exp_le_of_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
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

private lemma one_sub_exp_div_eq_integral {k : ℝ} (hk : k ≠ 0) (u : ℝ) :
    (1 - Real.exp (-k * u)) / k = ∫ s in (0 : ℝ)..u, Real.exp (-k * s) := by
  have hc : Continuous fun s => Real.exp (-k * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -Real.exp (-k * s) / k) (a := 0) (b := u) (fun s _ => by
      have hd : HasDerivAt (fun x => Real.exp (-k * x)) ((-k) * Real.exp (-k * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-k)).exp
      convert hd.neg.div_const k using 1; field_simp [hk]) (hc.intervalIntegrable 0 u)
  simp only [mul_zero, Real.exp_zero] at h; rw [h]; field_simp [hk]; ring

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hb := Real.exp_bound_div_one_sub_of_interval (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  linarith

private lemma abs_exp_neg_sub_qExpTaylor_le {k u : ℝ} {k0 h : ℚ} {n : ℕ}
    (hk : 0 ≤ k) (hk0 : 0 ≤ k0) (hu : |u| ≤ (h : ℝ))
    (hkh : k * (h : ℝ) ≤ 1 / 2) (hk0h : (k0 : ℝ) * (h : ℝ) ≤ 1 / 2) (hn : 0 < n) :
    |Real.exp (-k * u) - qEval (qExpTaylor (-k0) n) u| ≤
      ((k0 : ℝ) * (h : ℝ)) ^ n * ((n.succ : ℝ) / ((Nat.factorial n : ℝ) * n)) +
        2 * |k - (k0 : ℝ)| * (h : ℝ) := by
  have hk0r : (0 : ℝ) ≤ k0 := Rat.cast_nonneg.mpr hk0
  have h1 : |Real.exp (-k * u) - Real.exp (-(k0 : ℝ) * u)| ≤ 2 * |k - (k0 : ℝ)| * (h : ℝ) := by
    have ha : -k * u ≤ 1 / 2 := by
      nlinarith [(neg_le_abs u).trans hu, (le_abs_self u).trans hu]
    have hb : -(k0 : ℝ) * u ≤ 1 / 2 := by
      nlinarith [(neg_le_abs u).trans hu, (le_abs_self u).trans hu]
    refine (abs_exp_sub_exp_le_of_le ha hb).trans ?_
    rw [show -k * u - -(k0 : ℝ) * u = -(k - (k0 : ℝ)) * u by ring, abs_mul, abs_neg]
    calc Real.exp (1 / 2 : ℝ) * (|k - (k0 : ℝ)| * |u|)
        ≤ 2 * (|k - (k0 : ℝ)| * (h : ℝ)) :=
          mul_le_mul exp_half_le_two (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
            (by positivity) (by norm_num)
      _ = 2 * |k - (k0 : ℝ)| * (h : ℝ) := by ring
  have hku : |-(k0 : ℝ) * u| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hk0r]
    exact (mul_le_mul_of_nonneg_left hu hk0r).trans (hk0h.trans (by norm_num))
  have hq : qEval (qExpTaylor (-k0) n) u =
      ∑ m ∈ Finset.range n, (-(k0 : ℝ) * u) ^ m / (Nat.factorial m : ℝ) := by
    have h0 := qEval_qFrom (fun m => (-k0) ^ m / (Nat.factorial m : ℚ)) u n 0
    simp only [pow_zero, one_mul, zero_add] at h0; rw [qExpTaylor, h0]
    exact Finset.sum_congr rfl fun m _ => by push_cast; ring
  have h2 : |Real.exp (-(k0 : ℝ) * u) - qEval (qExpTaylor (-k0) n) u| ≤
      ((k0 : ℝ) * (h : ℝ)) ^ n * ((n.succ : ℝ) / ((Nat.factorial n : ℝ) * n)) := by
    rw [hq]
    refine (Real.exp_bound hku hn).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (abs_nonneg _) (by
        rw [abs_mul, abs_neg, abs_of_nonneg hk0r]
        exact mul_le_mul_of_nonneg_left hu hk0r) n) (by positivity))
  exact (abs_sub_le (Real.exp (-k * u)) (Real.exp (-(k0 : ℝ) * u)) _).trans (by linarith)

private lemma abs_one_sub_exp_div_sub_qOneSubExpDiv_le {k u : ℝ} {k0 h : ℚ} {n : ℕ}
    (hk : 0 < k) (hk0 : 0 < k0) (hu : |u| ≤ (h : ℝ))
    (hkh : k * (h : ℝ) ≤ 1 / 2) (hk0h : (k0 : ℝ) * (h : ℝ) ≤ 1 / 2) (hn : 1 ≤ n) :
    |(1 - Real.exp (-k * u)) / k - qEval (qOneSubExpDiv k0 n) u| ≤
      (k0 : ℝ) ^ n * (h : ℝ) ^ (n + 1) *
        (((n + 2 : ℕ) : ℝ) / ((Nat.factorial (n + 1) : ℝ) * (n + 1))) +
        |k - (k0 : ℝ)| * (h : ℝ) ^ 2 := by
  have hk0p : (0 : ℝ) < k0 := Rat.cast_pos.mpr hk0
  have h1 : |(1 - Real.exp (-k * u)) / k - (1 - Real.exp (-(k0 : ℝ) * u)) / k0| ≤
      |k - (k0 : ℝ)| * (h : ℝ) ^ 2 := by
    rw [one_sub_exp_div_eq_integral hk.ne', one_sub_exp_div_eq_integral hk0p.ne']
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
      refine (abs_exp_sub_exp_le_of_le ha hb).trans ?_
      rw [show -k * s - -(k0 : ℝ) * s = -(k - (k0 : ℝ)) * s by ring, abs_mul, abs_neg]
      calc Real.exp (1 / 2 : ℝ) * (|k - (k0 : ℝ)| * |s|)
          ≤ 2 * (|k - (k0 : ℝ)| * |s|) :=
            mul_le_mul_of_nonneg_right exp_half_le_two (by positivity)
        _ = 2 * |k - (k0 : ℝ)| * |s| := by ring
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hu0).trans ?_
      have hint : IntervalIntegrable (fun s => 2 * |k - (k0 : ℝ)| * s) volume 0 u :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 u
      refine (intervalIntegral.integral_mono_on hu0
        (((hc k).sub (hc k0)).norm.intervalIntegrable 0 u)
        hint fun s hs => (hpt s (Set.uIcc_of_le hu0 ▸ hs)).trans_eq
          (by rw [abs_of_nonneg hs.1])).trans ?_
      rw [intervalIntegral.integral_const_mul, integral_id]
      have hu2 : u ^ 2 ≤ (h : ℝ) ^ 2 := by nlinarith [abs_of_nonneg hu0]
      nlinarith [abs_nonneg (k - (k0 : ℝ))]
    · rw [← Real.norm_eq_abs, intervalIntegral.integral_symm, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm hu0.le).trans ?_
      have hint : IntervalIntegrable (fun s => 2 * |k - (k0 : ℝ)| * (-s)) volume u 0 :=
        (continuous_const.mul continuous_id.neg).intervalIntegrable u 0
      refine (intervalIntegral.integral_mono_on hu0.le
        (((hc k).sub (hc k0)).norm.intervalIntegrable u 0)
        hint fun s hs => (hpt s (Set.uIcc_of_ge hu0.le ▸ hs)).trans_eq
          (by rw [abs_of_nonpos hs.2])).trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]
      have hu2 : u ^ 2 ≤ (h : ℝ) ^ 2 := by nlinarith [(neg_le_abs u).trans hu]
      nlinarith [abs_nonneg (k - (k0 : ℝ))]
  have hq : qEval (qOneSubExpDiv k0 n) u = ∑ m ∈ Finset.range (n + 1),
      (if m = 0 then (0 : ℝ) else
        (-1) ^ (m - 1) * (k0 : ℝ) ^ (m - 1) * u ^ m / (Nat.factorial m : ℝ)) := by
    have h0 := qEval_qFrom
      (fun m => if m = 0 then 0 else (-1) ^ (m - 1) * k0 ^ (m - 1) / (Nat.factorial m : ℚ))
      u (n + 1) 0
    simp only [pow_zero, one_mul, zero_add] at h0; rw [qOneSubExpDiv, h0]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · simp
    · push_cast; ring
  have hmul : (k0 : ℝ) * qEval (qOneSubExpDiv k0 n) u =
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
  have hdiff : (1 - Real.exp (-(k0 : ℝ) * u)) / (k0 : ℝ) - qEval (qOneSubExpDiv k0 n) u =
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
  have h2 : |(1 - Real.exp (-(k0 : ℝ) * u)) / (k0 : ℝ) - qEval (qOneSubExpDiv k0 n) u| ≤
      (k0 : ℝ) ^ n * (h : ℝ) ^ (n + 1) *
        (((n + 2 : ℕ) : ℝ) / ((Nat.factorial (n + 1) : ℝ) * (n + 1))) := by
    rw [hdiff, abs_div, abs_neg, abs_of_pos hk0p]
    calc _ ≤ ((k0 : ℝ) * (h : ℝ)) ^ (n + 1) *
            (((n + 2 : ℕ) : ℝ) / ((Nat.factorial (n + 1) : ℝ) * (n + 1))) / (k0 : ℝ) :=
          div_le_div_of_nonneg_right hbd' hk0p.le
      _ = _ := by rw [mul_pow, pow_succ (k0 : ℝ) n]; field_simp [hk0p.ne']
  exact (abs_sub_le _ ((1 - Real.exp (-(k0 : ℝ) * u)) / k0) _).trans (by linarith)

/-- Verified 9-digit bounds on `\underline k = (0.115524530, 0.028881133, 0.007220283)`
(`ex:saturation-endpoint-check`). -/
theorem satKLow_bounds :
    |satKLow 0 - 115524530 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satKLow 1 - 28881133 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satKLow 2 - 7220283 / 10 ^ 9| < 5 / 10 ^ 10 := by
  have hl := abs_le.mp Real.log_two_near_10
  rw [satKLow_def, satKLow_def, satKLow_def]
  norm_num [satHNom]; rw [abs_lt, abs_lt, abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Rational compartment ceiling intercepts `a` for quadrature. -/
@[expose] def satAQ : Fin 3 → ℚ := ![95 / 100, 8 / 10, 65 / 100]
/-- Rational compartment ceiling slopes `b` for quadrature. -/
@[expose] def satBQ : Fin 3 → ℚ := ![6 / 10, 55 / 100, 5 / 10]
/-- Rational compartment risk weights `c` for quadrature. -/
@[expose] def satCQ : Fin 3 → ℚ := ![1, 2, 4]

/-- Cast equality `(satAQ i : ℝ) = satA i`. -/
theorem satA_cast (i : Fin 3) : (satAQ i : ℝ) = satA i := by
  fin_cases i <;> simp [satAQ, satA_def]
/-- Cast equality `(satBQ i : ℝ) = satB i`. -/
theorem satB_cast (i : Fin 3) : (satBQ i : ℝ) = satB i := by
  fin_cases i <;> simp [satBQ, satB_def]
/-- Cast equality `(satCQ i : ℝ) = satC i`. -/
theorem satC_cast (i : Fin 3) : (satCQ i : ℝ) = satC i := by
  fin_cases i <;> simp [satCQ, satC_def]

/-- Compartment ceiling `satM i` is nonincreasing in time `t`. -/
theorem satM_antitone (i : Fin 3) : Antitone (satM i) := fun s t hst => by
  rw [satM_def, satM_def]
  have hb : 0 ≤ satB i := by fin_cases i <;> norm_num [satB_def]
  nlinarith

/-- Positivity of compartment ceiling `satM i t` on `[0, satT]`. -/
theorem satM_pos (i : Fin 3) {t : ℝ} (ht : t ≤ satT) : 0 < satM i t := by
  have hle : satM i satT ≤ satM i t := satM_antitone i ht
  have hT : 0 < satM i satT := by
    rw [satM_def, satT_def]; fin_cases i <;> norm_num [satA_def, satB_def]
  exact lt_of_lt_of_le hT hle

/-- Shifted linear polynomial representation of `satM i (t0 + u)`. -/
theorem satM_shift_eq (i : Fin 3) (t0 : ℚ) (u : ℝ) :
    satM i ((t0 : ℝ) + u) =
      qEval [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i] u := by
  rw [satM_def, qEval, qEval, qEval, ← satA_cast, ← satB_cast]; push_cast; ring

private lemma satPClosed_stage2_eq {β k t : ℝ} (hts : satTs ≤ t) :
    satPClosed β k t =
      β * (8 / 10 + 9 / 20 * ((1 - Real.exp (-k * satTs)) / k)) *
        Real.exp (-k * (t - satTs)) := by
  rw [satPClosed_def]; split_ifs with h
  · obtain rfl : t = satTs := le_antisymm h hts
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, satTs_def]; ring
  · rw [satTs_def]; ring

/-- Rational error bound for `qExpTaylor`. -/
@[expose] def errExp (k0 dk h : ℚ) (n : ℕ) : ℚ :=
  (k0 * h) ^ n * ((n.succ : ℚ) / ((Nat.factorial n : ℚ) * n)) + 2 * dk * h

/-- Rational error bound for `qOneSubExpDiv`. -/
@[expose] def errOneSub (k0 dk h : ℚ) (n : ℕ) : ℚ :=
  k0 ^ n * h ^ (n + 1) * (((n + 2 : ℕ) : ℚ) / ((Nat.factorial (n + 1) : ℚ) * (n + 1))) +
    dk * h ^ 2

/-- Stage-2 polynomial Taylor enclosure for `satPClosed β k (t0 + u)` on `t0 + u ≥ satTs`. -/
theorem satPClosed_stage2_approx {β k u : ℝ} {k0 dk t0 h c0 δc : ℚ} {nTs nU : ℕ}
    (hβ : 0 ≤ β) (hk : 0 < k) (hk0 : 0 < k0) (hdk : |k - (k0 : ℝ)| ≤ (dk : ℝ))
    (hkh_ts : k * (16 / 9 : ℝ) ≤ 1 / 2) (hk0h_ts : (k0 : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2)
    (hh : 0 ≤ h) (ht0_lo : (16 / 9 : ℚ) ≤ t0 - h) (ht0_hi : t0 ≤ 32 / 9) (hu : |u| ≤ (h : ℝ))
    (hkh : k * (h : ℝ) ≤ 1 / 2) (hk0h : (k0 : ℝ) * (h : ℝ) ≤ 1 / 2)
    (hnTs : 1 ≤ nTs) (hnU : 0 < nU)
    (hc0 : |((8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 nTs) (16 / 9)) *
      qEvalQ (qExpTaylor (-k0) nTs) (t0 - 16 / 9) - c0 : ℚ)| ≤ δc) :
    |satPClosed β k ((t0 : ℝ) + u) - β * (c0 : ℝ) * qEval (qExpTaylor (-k0) nU) u| ≤
      β * (2 * (9 / 20 * (errOneSub k0 dk (16 / 9) nTs : ℝ) +
        |((8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 nTs) (16 / 9) : ℚ) : ℝ)| *
          (errExp k0 dk (t0 - 16 / 9) nTs : ℝ) + (δc : ℝ)) +
        |(c0 : ℝ)| * (errExp k0 dk h nU : ℝ)) := by
  have hts_le : satTs ≤ (t0 : ℝ) + u := by
    rw [satTs_def]
    have ht0r : (16 / 9 : ℝ) ≤ (t0 : ℝ) - (h : ℝ) := by
      have h1 := Rat.cast_le (K := ℝ).mpr ht0_lo; push_cast at h1; exact h1
    linarith [(neg_le_abs u).trans hu]
  rw [satPClosed_stage2_eq hts_le]
  have htm : (t0 : ℝ) + u - satTs = ((t0 : ℝ) - 16 / 9) + u := by rw [satTs_def]; ring
  rw [htm, mul_add (-k), Real.exp_add, ← mul_assoc]
  set Y := (1 - Real.exp (-k * satTs)) / k
  set E1 := Real.exp (-k * ((t0 : ℝ) - 16 / 9))
  set E2 := Real.exp (-k * u)
  set y0 : ℚ := qEvalQ (qOneSubExpDiv k0 nTs) (16 / 9)
  set e1 : ℚ := qEvalQ (qExpTaylor (-k0) nTs) (t0 - 16 / 9)
  have hy_err : |Y - (y0 : ℝ)| ≤ (errOneSub k0 dk (16 / 9) nTs : ℝ) := by
    have h1 := abs_one_sub_exp_div_sub_qOneSubExpDiv_le (u := ((16 / 9 : ℚ) : ℝ)) (h := 16 / 9)
      (n := nTs) hk hk0 (by norm_num) (by push_cast; exact hkh_ts)
      (by push_cast; exact hk0h_ts) hnTs
    rw [← coe_qEvalQ] at h1; push_cast at h1; dsimp only [Y]; rw [satTs_def]
    refine h1.trans ?_
    simp only [errOneSub]; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdk (by norm_num))
  have ht0_sub_lo : (16 / 9 : ℝ) ≤ (t0 : ℝ) - (h : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr ht0_lo; push_cast at h1; exact h1
  have hm0 : 0 ≤ (t0 : ℝ) - 16 / 9 := by
    have hh0 : (0 : ℝ) ≤ h := Rat.cast_nonneg.mpr hh; linarith
  have htm_le : (t0 : ℝ) - 16 / 9 ≤ 16 / 9 := by
    have h1 := Rat.cast_le (K := ℝ).mpr ht0_hi; push_cast at h1; linarith
  have hm_err : |E1 - (e1 : ℝ)| ≤ (errExp k0 dk (t0 - 16 / 9) nTs : ℝ) := by
    have hkm : k * ((t0 : ℝ) - 16 / 9) ≤ 1 / 2 := by nlinarith
    have hk0m : (k0 : ℝ) * ((t0 : ℝ) - 16 / 9) ≤ 1 / 2 := by nlinarith
    have h1 := abs_exp_neg_sub_qExpTaylor_le (u := ((t0 - 16 / 9 : ℚ) : ℝ)) (h := t0 - 16 / 9)
      (n := nTs) hk.le hk0.le (by push_cast; rw [abs_of_nonneg hm0])
      (by push_cast; exact hkm) (by push_cast; exact hk0m) (by omega)
    rw [← coe_qEvalQ] at h1; push_cast at h1
    refine h1.trans ?_
    simp only [errExp]; push_cast
    exact add_le_add le_rfl (by nlinarith [hm0, hdk])
  have he2_err : |E2 - qEval (qExpTaylor (-k0) nU) u| ≤ (errExp k0 dk h nU : ℝ) := by
    have h1 := abs_exp_neg_sub_qExpTaylor_le (u := u) (h := h) (n := nU)
      hk.le hk0.le hu hkh hk0h hnU
    refine h1.trans ?_
    simp only [errExp]; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdk zero_le_two) (Rat.cast_nonneg.mpr hh))
  have hE1_abs : |E1| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  have hE2_abs : |E2| ≤ 2 := by
    rw [abs_of_pos (Real.exp_pos _)]
    have ha : -k * u ≤ 1 / 2 := by nlinarith [(neg_le_abs u).trans hu, (le_abs_self u).trans hu]
    exact (Real.exp_le_exp.mpr ha).trans exp_half_le_two
  have hc0r : |((8 / 10 + 9 / 20 * y0) * e1 : ℝ) - (c0 : ℝ)| ≤ (δc : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr hc0; simpa using h1
  have hAB : |(8 / 10 + 9 / 20 * Y) * E1 - (c0 : ℝ)| ≤
      9 / 20 * (errOneSub k0 dk (16 / 9) nTs : ℝ) +
        |((8 / 10 + 9 / 20 * y0 : ℚ) : ℝ)| * (errExp k0 dk (t0 - 16 / 9) nTs : ℝ) + (δc : ℝ) := by
    have hsplit : (8 / 10 + 9 / 20 * Y) * E1 - ((8 / 10 + 9 / 20 * (y0 : ℝ)) * (e1 : ℝ)) =
        (9 / 20 * (Y - (y0 : ℝ))) * E1 + (8 / 10 + 9 / 20 * (y0 : ℝ)) * (E1 - (e1 : ℝ)) := by ring
    have hy_nn : (0 : ℝ) ≤ (errOneSub k0 dk (16 / 9) nTs : ℝ) := (abs_nonneg _).trans hy_err
    have h1 : |(8 / 10 + 9 / 20 * Y) * E1 - ((8 / 10 + 9 / 20 * (y0 : ℝ)) * (e1 : ℝ))| ≤
        9 / 20 * (errOneSub k0 dk (16 / 9) nTs : ℝ) +
          |((8 / 10 + 9 / 20 * y0 : ℚ) : ℝ)| * (errExp k0 dk (t0 - 16 / 9) nTs : ℝ) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]; rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 20)]
      have hc1 : 9 / 20 * |Y - (y0 : ℝ)| * |E1| ≤
          9 / 20 * (errOneSub k0 dk (16 / 9) nTs : ℝ) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hy_err (by norm_num)) hE1_abs (abs_nonneg _)
          (mul_nonneg (by norm_num) hy_nn)
      have hc2 : |8 / 10 + 9 / 20 * (y0 : ℝ)| * |E1 - (e1 : ℝ)| ≤
          |((8 / 10 + 9 / 20 * y0 : ℚ) : ℝ)| * (errExp k0 dk (t0 - 16 / 9) nTs : ℝ) := by
        rw [show |((8 / 10 + 9 / 20 * y0 : ℚ) : ℝ)| = |8 / 10 + 9 / 20 * (y0 : ℝ)| by
          push_cast; rfl]
        exact mul_le_mul_of_nonneg_left hm_err (abs_nonneg _)
      linarith
    have htri := abs_sub_le ((8 / 10 + 9 / 20 * Y) * E1) ((8 / 10 + 9 / 20 * (y0 : ℝ)) * (e1 : ℝ))
      (c0 : ℝ)
    linarith
  rw [show β * (8 / 10 + 9 / 20 * Y) * E1 * E2 -
      β * (c0 : ℝ) * qEval (qExpTaylor (-k0) nU) u =
      β * (((8 / 10 + 9 / 20 * Y) * E1 - (c0 : ℝ)) * E2 +
        (c0 : ℝ) * (E2 - qEval (qExpTaylor (-k0) nU) u)) by ring,
    abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hβ
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_mul hAB hE2_abs (abs_nonneg _)
    ((abs_nonneg _).trans hAB)).trans_eq (mul_comm _ 2))
    (mul_le_mul_of_nonneg_left he2_err (abs_nonneg _))

/-- Stage-1 polynomial Taylor enclosure for `satPClosed β k (t0 + u)` on `0 ≤ t0 + u ≤ satTs`. -/
theorem satPClosed_stage1_approx {β k u : ℝ} {k0 dk t0 h : ℚ} {n0 nU : ℕ}
    (hβ : 0 ≤ β) (hk : 0 < k) (hk0 : 0 < k0) (hdk : |k - (k0 : ℝ)| ≤ (dk : ℝ))
    (hkh_ts : k * (16 / 9 : ℝ) ≤ 1 / 2) (hk0h_ts : (k0 : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2)
    (hh : 0 ≤ h) (ht0_lo : 0 ≤ t0 - h) (ht0_hi : t0 + h ≤ 16 / 9) (hu : |u| ≤ (h : ℝ))
    (hn0 : 1 ≤ n0) (hnU : 1 ≤ nU) :
    let y0 := qEvalQ (qOneSubExpDiv k0 n0) t0
    let e0 := qEvalQ (qExpTaylor (-k0) n0) t0
    let P0 := qAdd [16 / 10 - 9 / 20 * t0 + 9 / 20 * y0, -9 / 20]
      (qScale (9 / 20 * e0) (qOneSubExpDiv k0 nU))
    |satPClosed β k ((t0 : ℝ) + u) - β * qEval P0 u| ≤
      β * (9 / 20 * ((errOneSub k0 dk t0 n0 : ℝ) +
        (errExp k0 dk t0 n0 : ℝ) * ((qAbsEval (qOneSubExpDiv k0 nU) h : ℝ) +
          (errOneSub k0 dk h nU : ℝ)) +
        |(e0 : ℝ)| * (errOneSub k0 dk h nU : ℝ))) := by
  intro y0 e0 P0
  have hhi_r : (t0 : ℝ) + (h : ℝ) ≤ 16 / 9 := by
    have h1 := Rat.cast_le (K := ℝ).mpr ht0_hi; push_cast at h1; exact h1
  have hts_le : (t0 : ℝ) + u ≤ satTs := by rw [satTs_def]; linarith [(le_abs_self u).trans hu]
  rw [satPClosed_def, ite_eq_left_iff.mpr (fun hnot => absurd hts_le hnot)]
  have hid : (1 - Real.exp (-k * ((t0 : ℝ) + u))) / k =
      (1 - Real.exp (-k * (t0 : ℝ))) / k +
        Real.exp (-k * (t0 : ℝ)) * ((1 - Real.exp (-k * u)) / k) := by
    have hr : Real.exp (-k * ((t0 : ℝ) + u)) =
        Real.exp (-k * (t0 : ℝ)) * Real.exp (-k * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show -k * ((t0 : ℝ) + u) = -(k * ((t0 : ℝ) + u)) by ring] at hr
    field_simp [hk.ne']; rw [hr]; ring
  have hP0 : qEval P0 u = (16 / 10 - 9 / 20 * ((t0 : ℝ) + u) + 9 / 20 * (y0 : ℝ)) +
      9 / 20 * (e0 : ℝ) * qEval (qOneSubExpDiv k0 nU) u := by
    simp only [P0, qEval_add, qEval_scale, qEval]; push_cast; ring
  have ht0_nn : (0 : ℚ) ≤ t0 := by linarith
  have hh0 : (0 : ℝ) ≤ h := Rat.cast_nonneg.mpr hh
  have ht0_le : (t0 : ℝ) ≤ 16 / 9 := by linarith
  have hh_le : (h : ℝ) ≤ 16 / 9 := by
    have h1 := Rat.cast_le (K := ℝ).mpr (by linarith : h ≤ 16 / 9); push_cast at h1; exact h1
  have hk0r : (0 : ℝ) < k0 := Rat.cast_pos.mpr hk0
  have hkt0 : k * (t0 : ℝ) ≤ 1 / 2 := by nlinarith
  have hk0t0 : (k0 : ℝ) * (t0 : ℝ) ≤ 1 / 2 := by nlinarith
  have hkh : k * (h : ℝ) ≤ 1 / 2 := by nlinarith
  have hk0h : (k0 : ℝ) * (h : ℝ) ≤ 1 / 2 := by nlinarith
  have hy0_err : |(1 - Real.exp (-k * (t0 : ℝ))) / k - (y0 : ℝ)| ≤
      (errOneSub k0 dk t0 n0 : ℝ) := by
    have h1 := abs_one_sub_exp_div_sub_qOneSubExpDiv_le (u := (t0 : ℝ)) (h := t0) (n := n0)
      hk hk0 (by rw [abs_of_nonneg (Rat.cast_nonneg.mpr ht0_nn)]) hkt0 hk0t0 hn0
    rw [← coe_qEvalQ] at h1; push_cast at h1
    refine h1.trans ?_
    simp only [errOneSub]; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdk (sq_nonneg _))
  have he0_err : |Real.exp (-k * (t0 : ℝ)) - (e0 : ℝ)| ≤ (errExp k0 dk t0 n0 : ℝ) := by
    have h1 := abs_exp_neg_sub_qExpTaylor_le (u := (t0 : ℝ)) (h := t0) (n := n0)
      hk.le hk0.le (by rw [abs_of_nonneg (Rat.cast_nonneg.mpr ht0_nn)]) hkt0 hk0t0 (by omega)
    rw [← coe_qEvalQ] at h1; push_cast at h1
    refine h1.trans ?_
    simp only [errExp]; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdk zero_le_two) (Rat.cast_nonneg.mpr ht0_nn))
  have hyU_err : |(1 - Real.exp (-k * u)) / k - qEval (qOneSubExpDiv k0 nU) u| ≤
      (errOneSub k0 dk h nU : ℝ) := by
    have h1 := abs_one_sub_exp_div_sub_qOneSubExpDiv_le (u := u) (h := h) (n := nU)
      hk hk0 hu hkh hk0h hnU
    push_cast at h1
    refine h1.trans ?_
    simp only [errOneSub]; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdk (sq_nonneg _))
  have hyU_abs : |(1 - Real.exp (-k * u)) / k| ≤
      (qAbsEval (qOneSubExpDiv k0 nU) h : ℝ) + (errOneSub k0 dk h nU : ℝ) := by
    have hq := qEval_abs_le (qOneSubExpDiv k0 nU) hu
    have htri := abs_sub_le ((1 - Real.exp (-k * u)) / k) (qEval (qOneSubExpDiv k0 nU) u) 0
    simp only [sub_zero] at htri; linarith
  have he0_nn : (0 : ℝ) ≤ (errExp k0 dk t0 n0 : ℝ) := (abs_nonneg _).trans he0_err
  rw [show (9 / 20 : ℝ) / k * (1 - Real.exp (-k * ((t0 : ℝ) + u))) =
      9 / 20 * ((1 - Real.exp (-k * ((t0 : ℝ) + u))) / k) by ring, hid, hP0]
  rw [show β * (16 / 10 - 9 / 20 * ((t0 : ℝ) + u) + 9 / 20 *
      ((1 - Real.exp (-k * (t0 : ℝ))) / k + Real.exp (-k * (t0 : ℝ)) *
        ((1 - Real.exp (-k * u)) / k))) - β * ((16 / 10 - 9 / 20 * ((t0 : ℝ) + u) +
      9 / 20 * (y0 : ℝ)) + 9 / 20 * (e0 : ℝ) * qEval (qOneSubExpDiv k0 nU) u) =
      β * (9 / 20 * (((1 - Real.exp (-k * (t0 : ℝ))) / k - (y0 : ℝ)) +
        (Real.exp (-k * (t0 : ℝ)) - (e0 : ℝ)) * ((1 - Real.exp (-k * u)) / k) +
        (e0 : ℝ) * ((1 - Real.exp (-k * u)) / k - qEval (qOneSubExpDiv k0 nU) u))) by ring,
    abs_mul, abs_of_nonneg hβ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 20)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hβ
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (add_le_add hy0_err (mul_le_mul he0_err hyU_abs (abs_nonneg _) he0_nn))
    (mul_le_mul_of_nonneg_left hyU_err (abs_nonneg _))

/-- Certified rational approximation bound for `log 2 / H`. -/
theorem k_diff_le_of {H k0 dk : ℚ} (hH : 0 < H)
    (h1 : |((287209 / 414355 : ℚ) / H - k0 : ℚ)| + (1 / 10 ^ 10 : ℚ) / H ≤ dk) :
    |Real.log 2 / (H : ℝ) - (k0 : ℝ)| ≤ (dk : ℝ) := by
  have hlog := abs_le.mp Real.log_two_near_10
  have hHp : (0 : ℝ) < H := Rat.cast_pos.mpr hH
  have hq : |((287209 / 414355 : ℝ) / (H : ℝ) - (k0 : ℝ))| +
      (1 / 10 ^ 10 : ℝ) / (H : ℝ) ≤ (dk : ℝ) := by
    have h2 := Rat.cast_le (K := ℝ).mpr h1; push_cast at h2; exact h2
  have hd : |Real.log 2 / (H : ℝ) - (287209 / 414355 : ℝ) / (H : ℝ)| ≤
      (1 / 10 ^ 10 : ℝ) / (H : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hHp]
    exact div_le_div_of_nonneg_right (abs_le.mpr hlog) hHp.le
  exact (abs_sub_le _ ((287209 / 414355 : ℝ) / (H : ℝ)) _).trans (by linarith)

/-- Verified 9-digit bounds on `P^{wc}(T) = (1.398983812, 1.546567604, 1.586430700)`
(`ex:saturation-endpoint-check`). -/
theorem satPwc_T_bounds :
    |satPClosed 1 (satKLow 0) satT - 1398983812 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satPClosed 1 (satKLow 1) satT - 1546567604 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satPClosed 1 (satKLow 2) satT - 1586430700 / 10 ^ 9| < 5 / 10 ^ 10 := by
  have hpt : ∀ (H k0 tgt : ℚ), 0 < H → 0 < k0 →
      |((287209 / 414355 : ℚ) / H - k0 : ℚ)| + (1 / 10 ^ 10 : ℚ) / H ≤ 2 / 10 ^ 11 →
      (k0 + 2 / 10 ^ 11) * (16 / 9) ≤ 1 / 2 →
      |((8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 8) (16 / 9)) *
        qEvalQ (qExpTaylor (-k0) 8) (22627 / 9000 - 16 / 9) - tgt : ℚ)| +
        (2 * (9 / 20 * errOneSub k0 (2 / 10 ^ 11) (16 / 9) 8 +
        |8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 8) (16 / 9)| *
          errExp k0 (2 / 10 ^ 11) (22627 / 9000 - 16 / 9) 8) +
        |(8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 8) (16 / 9)) *
          qEvalQ (qExpTaylor (-k0) 8) (22627 / 9000 - 16 / 9)| *
          errExp k0 (2 / 10 ^ 11) 0 1) < 5 / 10 ^ 10 →
      |satPClosed 1 (Real.log 2 / (H : ℝ)) satT - (tgt : ℝ)| < 5 / 10 ^ 10 := by
    intro H k0 tgt hH hk0 hdk_q hkh_q hfin_q
    have hdk : |Real.log 2 / (H : ℝ) - (k0 : ℝ)| ≤ ((2 / 10 ^ 11 : ℚ) : ℝ) := by
      simpa using k_diff_le_of hH hdk_q
    have hk0r : (0 : ℝ) < k0 := Rat.cast_pos.mpr hk0
    have h1 : ((k0 : ℝ) + 2 / 10 ^ 11) * (16 / 9 : ℝ) ≤ 1 / 2 := by
      have h2 := Rat.cast_le (K := ℝ).mpr hkh_q; push_cast at h2; exact h2
    have hkh_ts : (Real.log 2 / (H : ℝ)) * (16 / 9 : ℝ) ≤ 1 / 2 := by
      have hk_le : Real.log 2 / (H : ℝ) ≤ (k0 : ℝ) + 2 / 10 ^ 11 := by
        push_cast at hdk; linarith [(abs_le.mp hdk).2]
      nlinarith
    have hk0h_ts : (k0 : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2 := by nlinarith
    have hbd := satPClosed_stage2_approx (β := 1) (k := Real.log 2 / (H : ℝ)) (u := 0)
      (k0 := k0) (dk := 2 / 10 ^ 11) (t0 := 22627 / 9000) (h := 0)
      (c0 := (8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 8) (16 / 9)) *
        qEvalQ (qExpTaylor (-k0) 8) (22627 / 9000 - 16 / 9)) (δc := 0)
      (nTs := 8) (nU := 1) zero_le_one (div_pos (Real.log_pos one_lt_two) (Rat.cast_pos.mpr hH))
      hk0 hdk hkh_ts hk0h_ts le_rfl (by norm_num) (by norm_num) (by simp) (by simp) (by simp)
      (by norm_num) one_pos (by simp)
    have hq1 : qEval (qExpTaylor (-k0) 1) 0 = 1 := by simp [qExpTaylor, qFrom, qEval]
    rw [satT_def]
    simp only [add_zero, one_mul, Rat.cast_zero, hq1, mul_one] at hbd ⊢
    have hfin := Rat.cast_lt (K := ℝ).mpr hfin_q; push_cast at hfin
    have htri := abs_sub_le (satPClosed 1 (Real.log 2 / (H : ℝ)) (22627 / 9000))
      ((8 / 10 + 9 / 20 * (qEvalQ (qOneSubExpDiv k0 8) (16 / 9) : ℝ)) *
        (qEvalQ (qExpTaylor (-k0) 8) (22627 / 9000 - 16 / 9) : ℝ)) (tgt : ℝ)
    push_cast at htri hbd; linarith
  have hk0_eq : satKLow 0 = Real.log 2 / ((6 : ℚ) : ℝ) := by
    rw [satKLow_def]; norm_num [satHNom]
  have hk1_eq : satKLow 1 = Real.log 2 / ((24 : ℚ) : ℝ) := by
    rw [satKLow_def]; norm_num [satHNom]
  have hk2_eq : satKLow 2 = Real.log 2 / ((96 : ℚ) : ℝ) := by
    rw [satKLow_def]; norm_num [satHNom]
  refine ⟨?_, ?_, ?_⟩
  · rw [hk0_eq]
    have h := hpt 6 (11552453009 / 10 ^ 11) (1398983812 / 10 ^ 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [qEvalQ, qFrom, qExpTaylor, qOneSubExpDiv, errOneSub, errExp]; norm_num)
    push_cast at h; exact h
  · rw [hk1_eq]
    have h := hpt 24 (722028313 / 25000000000) (1546567604 / 10 ^ 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [qEvalQ, qFrom, qExpTaylor, qOneSubExpDiv, errOneSub, errExp]; norm_num)
    push_cast at h; exact h
  · rw [hk2_eq]
    have h := hpt 96 (722028313 / 10 ^ 11) (1586430700 / 10 ^ 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [qEvalQ, qFrom, qExpTaylor, qOneSubExpDiv, errOneSub, errExp]; norm_num)
    push_cast at h; exact h

/-- Compartment 1 never exceeds its M-value ceiling across the entire parameter box
`β ∈ [0.98, 1]`, `H₁ ∈ [5/1.2, 1.2 * 5]`, justifying why `tab:saturation-endpoint-corners`
collapses 16 corners to 8 rows (`ex:saturation-endpoint-check`). -/
theorem satRisk_comp0_eq_zero :
    ∀ β ∈ Set.Icc (98 / 100 : ℝ) 1,
    ∀ H₁ ∈ Set.Icc (satHNom 0 / (6 / 5)) (6 / 5 * satHNom 0),
      satCompRisk 0 β (Real.log 2 / H₁) = 0 := by
  intro β hβ H₁ hH₁
  have hH₁_pos : 0 < H₁ := by
    have : (0 : ℝ) < satHNom 0 / (6 / 5) := by norm_num [satHNom]
    exact lt_of_lt_of_le this hH₁.1
  have hk_pos : 0 < Real.log 2 / H₁ := div_pos (Real.log_pos one_lt_two) hH₁_pos
  have hkLow0 : 0 < satKLow 0 := by
    rw [satKLow_def]; have hnom0 : (0 : ℝ) < satHNom 0 := by norm_num [satHNom]
    exact div_pos (Real.log_pos one_lt_two) (by positivity)
  have hk_ge : satKLow 0 ≤ Real.log 2 / H₁ := by
    rw [satKLow_def]
    exact div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le hH₁_pos hH₁.2
  have hts0 : (0 : ℝ) ≤ satTs := by rw [satTs_def]; norm_num
  have hts_le_T : satTs ≤ satT := by rw [satTs_def, satT_def]; norm_num
  have hP_ts_bd : satPClosed 1 (satKLow 0) satTs < 155 / 100 := by
    have hk0 := abs_lt.mp satKLow_bounds.1
    have hdk : |satKLow 0 - (115524530 / 10 ^ 9 : ℚ)| ≤ ((5 / 10 ^ 10 : ℚ) : ℝ) := by
      push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hkl : satKLow 0 * (16 / 9 : ℝ) ≤ 1 / 2 := by linarith [hk0.2]
    have h1 := abs_one_sub_exp_div_sub_qOneSubExpDiv_le (k0 := 115524530 / 10 ^ 9)
      (u := ((16 / 9 : ℚ) : ℝ)) (h := 16 / 9) (n := 4) hkLow0 (by norm_num) (by norm_num)
      (by push_cast; exact hkl) (by norm_num) (by decide)
    rw [← coe_qEvalQ] at h1; push_cast at h1
    rw [satPClosed_at_ts, satTs_def, one_mul]
    have hq : |(qEvalQ (qOneSubExpDiv (115524530 / 10 ^ 9) 4) (16 / 9) : ℝ) - 16072 / 10000| <
        1 / 1000 := by
      simp only [qEvalQ, qFrom, qOneSubExpDiv]; norm_num
    have herr : (115524530 / 10 ^ 9 : ℝ) ^ 4 * (16 / 9 : ℝ) ^ (4 + 1) *
          (((4 + 2 : ℕ) : ℝ) / ((Nat.factorial (4 + 1) : ℝ) * (4 + 1))) +
        |satKLow 0 - (115524530 / 10 ^ 9 : ℚ)| * (16 / 9 : ℝ) ^ 2 < 1 / 100 := by
      norm_num [Nat.factorial]; nlinarith [hk0.1, hk0.2, (abs_le.mp hdk).1, (abs_le.mp hdk).2]
    have h1r := (abs_le.mp h1).2
    push_cast at herr
    rw [show (9 / 20 : ℝ) / satKLow 0 * (1 - Real.exp (-satKLow 0 * (16 / 9))) =
        9 / 20 * ((1 - Real.exp (-satKLow 0 * (16 / 9))) / satKLow 0) by ring]
    linarith [(abs_lt.mp hq).2]
  have hle : ∀ t ∈ Set.Icc 0 satT, satPClosed β (Real.log 2 / H₁) t ≤ satM 0 t := by
    intro t ht
    by_cases hts : t ≤ satTs
    · have hexp : 1 - Real.exp (-(Real.log 2 / H₁) * t) ≤ Real.log 2 / H₁ * t := by
        linarith [Real.add_one_le_exp (-(Real.log 2 / H₁) * t)]
      have hdiv : (9 / 20 : ℝ) / (Real.log 2 / H₁) *
          (1 - Real.exp (-(Real.log 2 / H₁) * t)) ≤ 9 / 20 * t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]; nlinarith
      have hP_le : satPClosed β (Real.log 2 / H₁) t ≤ 16 / 10 := by
        rw [satPClosed_def, ite_eq_left_iff.mpr (fun h => absurd hts h)]
        nlinarith [hβ.1, hβ.2]
      have hM_ge : 16 / 10 ≤ satM 0 t := by
        have := satM_antitone 0 hts
        rw [satM_def, satTs_def] at this; norm_num [satA_def, satB_def] at this; linarith
      exact hP_le.trans hM_ge
    · have hts_lt : satTs < t := lt_of_not_ge hts
      have hP_pos : 0 ≤ 8 / 10 + 9 / 20 * ((1 - Real.exp (-(Real.log 2 / H₁) * satTs)) /
          (Real.log 2 / H₁)) := by
        have he : Real.exp (-(Real.log 2 / H₁) * satTs) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        exact add_nonneg (by norm_num) (mul_nonneg (by norm_num)
          (div_nonneg (sub_nonneg.mpr he) hk_pos.le))
      have hP_le_ts : satPClosed β (Real.log 2 / H₁) t ≤ satPClosed 1 (Real.log 2 / H₁) satTs := by
        rw [satPClosed_stage2_eq hts_lt.le, satPClosed_at_ts, one_mul]
        have he1 : Real.exp (-(Real.log 2 / H₁) * (t - satTs)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc β * (8 / 10 + 9 / 20 * ((1 - Real.exp (-(Real.log 2 / H₁) * satTs)) /
              (Real.log 2 / H₁))) * Real.exp (-(Real.log 2 / H₁) * (t - satTs))
            ≤ 1 * (8 / 10 + 9 / 20 * ((1 - Real.exp (-(Real.log 2 / H₁) * satTs)) /
              (Real.log 2 / H₁))) * 1 := by
              refine mul_le_mul (mul_le_mul hβ.2 le_rfl hP_pos zero_le_one) he1
                (Real.exp_pos _).le (by linarith)
          _ = _ := by rw [satTs_def]; ring
      have hts_anti : satPClosed 1 (Real.log 2 / H₁) satTs ≤ satPClosed 1 (satKLow 0) satTs := by
        rw [satPClosed_eq_tissueCoord hk_pos ⟨hts0, hts_le_T⟩,
          satPClosed_eq_tissueCoord hkLow0 ⟨hts0, hts_le_T⟩]
        exact tissueCoord_antitone_rate_of_antitone hts0 hkLow0.le hk_ge
          (fun _ ha _ hb hab => mul_le_mul_of_nonneg_left (satQBar_anti ha.1 hb.1 hab)
            zero_le_one) (by simp [satQBar_def, satTs_def])
      have hM_ge : 155 / 100 ≤ satM 0 t := by
        have := satM_antitone 0 ht.2
        rw [satM_def, satT_def] at this; norm_num [satA_def, satB_def] at this; linarith
      exact (hP_le_ts.trans (hts_anti.trans hP_ts_bd.le)).trans hM_ge
  rw [satCompRisk_def]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le (hts0.trans hts_le_T)] at ht
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ht))
    (satM_pos 0 ht.2).le), satPhi_def, zero_pow two_ne_zero, mul_zero]

/-- Continuity of `satPClosed β k` on `[0, satT]` for `0 < k`. -/
theorem satPClosed_continuousOn {β k : ℝ} (hk : 0 < k) :
    ContinuousOn (satPClosed β k) (Set.Icc 0 satT) := by
  have hT0 : (0 : ℝ) ≤ satT := by rw [satT_def]; norm_num
  have h1 := continuousOn_tissueCoord ((satQBar_intervalIntegrable le_rfl hT0).const_mul β)
    (k := k) (p0 := β * (16 / 10))
  rw [Set.uIcc_of_le hT0] at h1
  exact h1.congr fun t ht => satPClosed_eq_tissueCoord hk ht

/-- Parameter box `β ∈ [0.98, 1] × ∏_i [h_i / 1.2, 1.2 h_i]` of `ex:saturation-endpoint-check`. -/
@[expose] def satCheckTheta : Type :=
  { p : ℝ × (Fin 3 → ℝ) //
    p.1 ∈ Set.Icc (98 / 100 : ℝ) 1 ∧
    ∀ i : Fin 3, p.2 i ∈ Set.Icc (satHNom i / (6 / 5)) (6 / 5 * satHNom i) }

/-- `SaturationUncertainty` realization of `ex:saturation-endpoint-check`. -/
noncomputable def satCheckUnc : SaturationUncertainty 3 satCheckTheta where
  horizon := satT
  hhorizon := by rw [satT_def]; norm_num
  p0 θ := WithLp.toLp 2 fun _ => θ.1.1 * (16 / 10)
  k θ i := Real.log 2 / θ.1.2 i
  q θ t := θ.1.1 * satQBar t
  M _ := satM
  p0Bar := WithLp.toLp 2 fun _ => 16 / 10
  kLow := satKLow
  kHigh := satKHigh
  qBar := satQBar
  MLow := satM
  phi := satPhi
  psi _ := 0
  hq_nonneg θ t _ := mul_nonneg (by linarith [θ.2.1.1]) satQBar_nonneg
  hq_anti θ s hs t ht hst := mul_le_mul_of_nonneg_left
    (satQBar_anti hs.1 ht.1 hst) (by linarith [θ.2.1.1])
  hq_le_p0 θ _ := by rw [satQBar_def, satTs_def]; norm_num
  hp0_le θ _ := by change θ.1.1 * (16 / 10) ≤ 16 / 10; linarith [θ.2.1.2]
  hkLow_nonneg i := by
    rw [satKLow_def]; have : (0 : ℝ) < satHNom i := by fin_cases i <;> norm_num [satHNom]
    positivity
  hk_mem θ i := by
    have hH := θ.2.2 i
    have hnom : 0 < satHNom i := by fin_cases i <;> norm_num [satHNom]
    have hH_pos : 0 < θ.1.2 i := lt_of_lt_of_le (by positivity) hH.1
    rw [satKLow_def, satKHigh_def]
    refine ⟨div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le hH_pos hH.2, ?_⟩
    rw [div_le_div_iff₀ hH_pos hnom]; nlinarith [Real.log_pos one_lt_two, hH.1]
  hq_le θ t _ := mul_le_of_le_one_left satQBar_nonneg θ.2.1.2
  hMLow_pos i _ ht := satM_pos i ht.2
  hM_ge _ _ _ _ := le_rfl
  hM_cont _ i := continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
  hMLow_cont i := continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
  hqBar_nonneg _ _ := satQBar_nonneg
  hqBar_anti _ ha _ hb hab := satQBar_anti ha.1 hb.1 hab
  hqBar_le_p0Bar _ := by rw [satQBar_def, satTs_def]; norm_num
  hphi_nonneg i s _ := mul_nonneg (by fin_cases i <;> norm_num [satC]) (sq_nonneg s)
  hphi_mono i x hx y hy hxy :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (by fin_cases i <;> norm_num [satC])
  hphi_cont i := (continuous_const.mul (continuous_pow 2)).continuousOn
  hpsi_nonneg _ _ := le_rfl
  hpsi_mono _ _ _ _ := le_rfl

private lemma satCheckUnc_isRectangular : satCheckUnc.IsRectangular := by
  rw [SaturationUncertainty.isRectangular_iff]
  refine ⟨⟨(1, fun i => 6 / 5 * satHNom i), ⟨⟨by norm_num, le_rfl⟩, fun i => by
    have hnom : 0 ≤ satHNom i := by fin_cases i <;> norm_num [satHNom]
    constructor <;> nlinarith⟩⟩, ?_, ?_, ?_, fun _ _ _ => rfl⟩
  · apply PiLp.ext (p := 2); intro i; change 1 * (16 / 10 : ℝ) = 16 / 10; ring
  · ext i; simp [satCheckUnc, satKLow_def]
  · intro t _; simp [satCheckUnc]

private lemma satCheckUnc_risk_eq (θ : satCheckTheta) :
    satCheckUnc.risk θ = satRisk θ.1.1 θ.1.2 := by
  rw [SaturationUncertainty.risk_def, satRisk_def]
  have hT0 : (0 : ℝ) ≤ satCheckUnc.horizon := satCheckUnc.hhorizon
  have hrp : ∀ t ∈ Set.Icc 0 satT, satCheckUnc.runningPenalty θ t =
      ∑ i : Fin 3, satPhi i (max 0 ((satPClosed θ.1.1 (Real.log 2 / θ.1.2 i) t - satM i t) /
        satM i t)) := fun t ht => by
    rw [SaturationUncertainty.runningPenalty_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk_pos : 0 < Real.log 2 / θ.1.2 i := by
      have hnom : 0 < satHNom i := by fin_cases i <;> norm_num [satHNom]
      have hH_pos : 0 < θ.1.2 i := lt_of_lt_of_le (by positivity) (θ.2.2 i).1
      exact div_pos (Real.log_pos one_lt_two) hH_pos
    rw [SaturationUncertainty.state_apply]
    change satPhi i (max 0 ((tissueCoord (Real.log 2 / θ.1.2 i) (θ.1.1 * (16 / 10))
      (fun s => θ.1.1 * satQBar s) t - satM i t) / satM i t)) = _
    rw [← satPClosed_eq_tissueCoord hk_pos ht]
  have hint_eq : ∫ t in (0 : ℝ)..satCheckUnc.horizon, satCheckUnc.runningPenalty θ t =
      ∫ t in (0 : ℝ)..satT, ∑ i : Fin 3, satPhi i
        (max 0 ((satPClosed θ.1.1 (Real.log 2 / θ.1.2 i) t - satM i t) / satM i t)) := by
    refine intervalIntegral.integral_congr fun t ht => hrp t (Set.uIcc_of_le hT0 ▸ ht)
  have hint_term : ∀ i : Fin 3, IntervalIntegrable (fun t => satPhi i (max 0
      ((satPClosed θ.1.1 (Real.log 2 / θ.1.2 i) t - satM i t) / satM i t))) volume 0 satT := by
    intro i
    have hk_pos : 0 < Real.log 2 / θ.1.2 i := by
      have hnom : 0 < satHNom i := by fin_cases i <;> norm_num [satHNom]
      exact div_pos (Real.log_pos one_lt_two) (lt_of_lt_of_le (by positivity) (θ.2.2 i).1)
    have hP : ContinuousOn (satPClosed θ.1.1 (Real.log 2 / θ.1.2 i)) (Set.Icc 0 satT) :=
      satPClosed_continuousOn hk_pos
    have hM : ContinuousOn (satM i) (Set.Icc 0 satT) := continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    have hS : ContinuousOn (fun t => max 0 ((satPClosed θ.1.1 (Real.log 2 / θ.1.2 i) t - satM i t) /
        satM i t)) (Set.Icc 0 satT) :=
      (continuous_const.max continuous_id).comp_continuousOn
        ((hP.sub hM).div hM fun t ht => (satM_pos i ht.2).ne')
    have hC : ContinuousOn (fun t => satPhi i (max 0
        ((satPClosed θ.1.1 (Real.log 2 / θ.1.2 i) t - satM i t) / satM i t)))
        (Set.Icc 0 satT) := by
      simp_rw [satPhi_def]
      exact (continuous_const.mul (continuous_pow 2)).continuousOn.comp hS
        fun _ _ => Set.mem_univ _
    exact (Set.uIcc_of_le hT0 ▸ hC).intervalIntegrable
  rw [hint_eq, intervalIntegral.integral_finsetSum fun i _ => hint_term i]
  change _ + (0 : ℝ) = _
  rw [add_zero]; rfl

/-- Exact continuous-box supremum equality (`ex:saturation-endpoint-check`, boxed formula):
`\sup_{β ∈ [0.98, 1], H_i ∈ [h_i/1.2, 1.2 h_i]} R_{β,H} = R_{1, 1.2 h}`. -/
theorem satCheck_sSup_eq_wc :
    sSup (Set.range fun θ : satCheckTheta => satRisk θ.1.1 θ.1.2) =
      satRisk 1 (fun i => 6 / 5 * satHNom i) := by
  have h1 : (Set.range fun θ : satCheckTheta => satRisk θ.1.1 θ.1.2) =
      Set.range fun θ : satCheckTheta => satCheckUnc.risk θ := by
    ext x; simp only [Set.mem_range, satCheckUnc_risk_eq]
  rw [h1, robust_endpoint_sSup_eq satCheckUnc satCheckUnc_isRectangular]
  obtain ⟨θ_wc, hp0, hk, hq, hM⟩ :=
    (SaturationUncertainty.isRectangular_iff satCheckUnc).mp satCheckUnc_isRectangular
  have hθ : satCheckUnc.wcRisk = satCheckUnc.risk θ_wc := by
    rw [SaturationUncertainty.wcRisk_def, SaturationUncertainty.risk_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le satCheckUnc.hhorizon] at ht
    rw [SaturationUncertainty.wcRunningPenalty_def, SaturationUncertainty.runningPenalty_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hst : satCheckUnc.state θ_wc t i = satCheckUnc.wcState t i := by
      rw [SaturationUncertainty.state_apply, SaturationUncertainty.wcState_apply, hp0, hk]
      have hq1 : IntervalIntegrable (satCheckUnc.q θ_wc) volume 0 t :=
        ((satCheckUnc.hq_anti θ_wc).mono
          (Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hq2 : IntervalIntegrable satCheckUnc.qBar volume 0 t :=
        (satCheckUnc.hqBar_anti.mono
          (Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
      refine le_antisymm (tissueCoord_mono ht.1 (satCheckUnc.hkLow_nonneg i) hq1 hq2 le_rfl ?_)
        (tissueCoord_mono ht.1 (satCheckUnc.hkLow_nonneg i) hq2 hq1 le_rfl ?_)
      · rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun s hs => (hq s ⟨hs.1, hs.2.trans ht.2⟩).le
      · rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun s hs => (hq s ⟨hs.1, hs.2.trans ht.2⟩).symm.le
    rw [hst, hM i t ht]
  rw [hθ, satCheckUnc_risk_eq]
  rw [satRisk_def, satRisk_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hki : satCheckUnc.k θ_wc i = satKLow i := by rw [hk]; rfl
  change satCompRisk i θ_wc.1.1 (satCheckUnc.k θ_wc i) =
    satCompRisk i 1 (Real.log 2 / (6 / 5 * satHNom i))
  rw [hki, satKLow_def]
  have hp0_i : (satCheckUnc.p0 θ_wc) i = satCheckUnc.p0Bar i := by rw [hp0]
  have hβ_wc : θ_wc.1.1 = 1 := by
    change θ_wc.1.1 * (16 / 10 : ℝ) = 16 / 10 at hp0_i; linarith
  rw [hβ_wc]

end Papers.arxiv_2510_17551
end
