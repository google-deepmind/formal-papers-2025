module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.GeneralizedHukuhara
public import Mathlib.Algebra.Algebra.Basic
public import Papers.arxiv_2511_21696.IntervalSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-!
# Interval Subtraction, Multiplication, Powers, Division, and Real Embedding

This module formalizes Subsections 2.2.3–2.2.5 and Section 2.3 of Liu, Ali, and An, *New Interval
Calculus with Application to Interval Differential Equations* (`arXiv:2511.21696v1`):

- Subtraction and comparisons against Moore subtraction
  `\ominus`, Hukuhara difference `\ominus_H` (`hSub?`), and generalized Hukuhara difference
  `\ominus_{gH}` (`NumericalAnalysis.RealInterval.gHSub`).
- Multiplication, $n$-th powers, and division, establishing `CommRing RI` and
  `Algebra ℝ RI` (the real-number embedding `\ol \lambda = \lambda \cdot \ol 1`), together with
  comparisons against Moore multiplication `\otimes` and division `\oslash`.

## Main declarations

- `Papers.arxiv_2511_21696.RI.hSub?`, `RI.sub_eq_add_neg_smul`,
  `RI.eq_sub_of_add_eq`, `RI.sub_vs_moore_ghSub`, `RI.example_sub_cases`.
- `Papers.arxiv_2511_21696.RI.instCommRing`, `RI.instAlgebraReal`, `RI.ofReal`,
  `RI.existsUnique_one`, `RI.existsUnique_mul_inv`, `RI.mul_le_mul_iff_of_pos`,
  `RI.mul_le_mul_iff_of_neg`, `RI.pow_identities`, `RI.add_pow_binomial`.
- `Papers.arxiv_2511_21696.RI.div?`, `RI.inv?`, `RI.div_eq_mul_inv_of_ne`,
  `RI.eq_div_of_mul_eq`, `RI.example_real_ops`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L570–965):
- Definition 2.21–Example 2.27 (L571–677): subtraction identities, `RI.hSub?`, `RI.ghSub`,
  `RI.sub_vs_moore_ghSub`, `RI.example_sub_cases`.
- Definition 2.28–Definition 2.31 (L680–855): `RI.instCommRing`, `RI.existsUnique_one`,
  `RI.existsUnique_mul_inv` (repaired Proposition 2.29 (4)), `RI.mul_le_mul_iff_of_pos` /
  `RI.mul_le_mul_iff_of_neg` (repaired Proposition 2.29 (5)), Table 1 non-comparability, powers,
  `RI.add_pow_binomial` (repaired binomial formula).
- Definition 2.33–Proposition 2.35 (L861–926): `RI.inv?`, `RI.div?`, `RI.div_eq_mul_inv_of_ne`,
  `RI.eq_div_of_mul_eq`, Table 2 division comparisons.
- Definition 2.38–L964: `RI.ofReal`, `RI.example_real_ops`.

## Formalization Notes

- Proposition 2.29 (4) (L700): asserts existence of a multiplicative inverse for every
  `\bar a \in \RI`; false whenever `a_c = 0` or `a_w = 1`. Repaired in `RI.existsUnique_mul_inv`
  with hypotheses `a.c ≠ 0` and `a.w ≠ 1` (disproved in `ErrataCounterexamples.lean`).
- Proposition 2.29 (5) (L702): asserts
  `\bar a \bar c \le \bar b \bar c ↔ (\bar a \le \bar b ∧ \bar c \ge \bar 0) ∨ ...`; false in
  both directions unless `c` has matched signs in center and log-radius (`0 < c.c ∧ 1 < c.w` or
  `c.c < 0 ∧ c.w < 1`). Repaired in `RI.mul_le_mul_iff_of_pos` and `RI.mul_le_mul_iff_of_neg`.
- Proposition (L840, item (4)): omits the `i = 0` (`\bar b^n`) term from the binomial expansion.
  Repaired in `RI.add_pow_binomial` using `Finset.range (n + 1)`.
-/

public section

namespace Papers.arxiv_2511_21696

open Real
open NumericalAnalysis (RealInterval)

noncomputable section

namespace RI

/-! ### Subsection 2.2.3: Subtraction and Comparisons -/

/-- Lemma following Definition 2.21: `a - b = a + (-b) = a + ((-1 : ℝ) • b)`. -/
theorem sub_eq_add_neg_smul (a b : RI) : a - b = a + (-b) ∧ a - b = a + (-1 : ℝ) • b :=
  ⟨sub_eq_add_neg a b, by rw [sub_eq_add_neg, neg_eq_neg_one_smul]⟩

/-- Theorem 2.23: `a + b = c → a = c - b`. -/
theorem eq_sub_of_add_eq {a b c : RI} (h : a + b = c) : a = c - b :=
  _root_.eq_sub_of_add_eq h

/-- Proposition (L602–634): subtraction and scalar-difference identities. -/
theorem sub_identities (a b c : RI) (k l : ℝ) :
    (a + (b - c) = a + b - c ∧ a + b - c = a - c + b ∧ a - c + b = a - (c - b)) ∧
    a - (b + c) = a - b - c ∧
    k • (a - b) = k • a - k • b ∧
    (k - l) • a = k • a - l • a := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, smul_sub k a b, ?_⟩
  · abel
  · abel
  · abel
  · abel
  · rw [sub_smul]

/-- Partial Hukuhara difference `I ⊖_H J = [I.lo - J.lo, I.hi - J.hi]`, defined when
`J.rad ≤ I.rad`. -/
@[expose]
def hSub? (I J : RealInterval) : Option RealInterval :=
  if h : J.rad ≤ I.rad then
    some ⟨I.lo - J.lo, I.hi - J.hi, by
      rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad, J.lo_eq_mid_sub_rad, J.hi_eq_mid_add_rad]
      linarith⟩
  else none

@[simp]
theorem gHSub_mid (I J : RealInterval) : (I.gHSub J).mid = I.mid - J.mid := by
  rw [RealInterval.mid_def, RealInterval.gHSub_lo, RealInterval.gHSub_hi, min_add_max,
    I.mid_def, J.mid_def]
  ring

@[simp]
theorem gHSub_rad (I J : RealInterval) : (I.gHSub J).rad = |I.rad - J.rad| := by
  rw [RealInterval.rad_def, RealInterval.gHSub_lo, RealInterval.gHSub_hi, max_sub_min_eq_abs,
    I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad, J.lo_eq_mid_sub_rad, J.hi_eq_mid_add_rad]
  have h : (I.mid + I.rad - (J.mid + J.rad)) - (I.mid - I.rad - (J.mid - J.rad)) =
      2 * (I.rad - J.rad) := by ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem realIntervalSSubset_of_mid_eq_rad_lt' {I J : RealInterval}
    (hmid : I.mid = J.mid) (hrad : I.rad < J.rad) : realIntervalSSubset I J := by
  refine ⟨⟨?_, ?_⟩, fun h ↦ by linarith [congrArg RealInterval.rad h]⟩
  · rw [I.lo_eq_mid_sub_rad, J.lo_eq_mid_sub_rad, hmid]; linarith
  · rw [I.hi_eq_mid_add_rad, J.hi_eq_mid_add_rad, hmid]; linarith

private theorem realIntervalSubset_of_mid_eq_rad_le {I J : RealInterval}
    (hmid : I.mid = J.mid) (hrad : I.rad ≤ J.rad) : realIntervalSubset I J := by
  constructor
  · rw [I.lo_eq_mid_sub_rad, J.lo_eq_mid_sub_rad, hmid]; linarith
  · rw [I.hi_eq_mid_add_rad, J.hi_eq_mid_add_rad, hmid]; linarith

/-- Proposition (L644–651): inclusion comparisons among `c = a - b`, `d = a ⊖ b`, and
`e = a ⊖_{gH} b`. -/
theorem sub_vs_moore_ghSub (a b : RI) :
    let c := (a - b).toRealInterval
    let d := a.toRealInterval.sub b.toRealInterval
    let e := a.toRealInterval.gHSub b.toRealInterval
    (a.w / b.w ≤ |a.w - b.w| → realIntervalSubset c e ∧ realIntervalSSubset e d) ∧
    (|a.w - b.w| < a.w / b.w ∧ a.w / b.w < a.w + b.w →
      realIntervalSSubset e c ∧ realIntervalSSubset c d) ∧
    (a.w + b.w ≤ a.w / b.w → realIntervalSSubset e d ∧ realIntervalSubset d c) := by
  intro ivNew d e
  have hmc : ivNew.mid = a.c - b.c := by simp [ivNew]
  have hmd : d.mid = a.c - b.c := by simp [d, RealInterval.mid_sub]
  have hme : e.mid = a.c - b.c := by simp [e]
  have hrc : ivNew.rad = a.w / b.w := by simp [ivNew]
  have hrd : d.rad = a.w + b.w := by simp [d, RealInterval.rad_sub]
  have hre : e.rad = |a.w - b.w| := by simp [e]
  have hed : e.rad < d.rad := by
    rw [hre, hrd]
    exact abs_lt.mpr ⟨by linarith [a.w_pos, b.w_pos], by linarith [a.w_pos, b.w_pos]⟩
  refine ⟨fun h1 ↦ ⟨realIntervalSubset_of_mid_eq_rad_le (hmc.trans hme.symm) (by rwa [hrc, hre]),
      realIntervalSSubset_of_mid_eq_rad_lt' (hme.trans hmd.symm) hed⟩,
    fun ⟨h1, h2⟩ ↦ ⟨realIntervalSSubset_of_mid_eq_rad_lt' (hme.trans hmc.symm) (by rwa [hre, hrc]),
      realIntervalSSubset_of_mid_eq_rad_lt' (hmc.trans hmd.symm) (by rwa [hrc, hrd])⟩,
    fun h1 ↦ ⟨realIntervalSSubset_of_mid_eq_rad_lt' (hme.trans hmd.symm) hed,
      realIntervalSubset_of_mid_eq_rad_le (hmd.trans hmc.symm) (by rwa [hrd, hrc])⟩⟩

/-- Example 2.27 (L652–677): all five numerical comparison cases. -/
theorem example_sub_cases :
    let a₁ : RI := ⟨-3, -1, by norm_num⟩
    let b₁ : RI := ⟨-4, 0, by norm_num⟩
    let a₂ : RI := ⟨1, 9, by norm_num⟩
    let b₂ : RI := ⟨-2, 2, by norm_num⟩
    let a₃ : RI := ⟨-4, 0, by norm_num⟩
    let b₃ : RI := ⟨-3, -1, by norm_num⟩
    let a₄ : RI := ⟨1 / 2, 5, by norm_num⟩
    let b₄ : RI := ⟨0, 3 / 2, by norm_num⟩
    let a₅ : RI := ⟨1 / 2, 7 / 2, by norm_num⟩
    let b₅ : RI := ⟨3 / 2, 5 / 2, by norm_num⟩
    (realIntervalSSubset (a₁ - b₁).toRealInterval (a₁.toRealInterval.gHSub b₁.toRealInterval) ∧
      realIntervalSSubset (a₁.toRealInterval.gHSub b₁.toRealInterval)
        (a₁.toRealInterval.sub b₁.toRealInterval)) ∧
    ((a₂ - b₂).toRealInterval = a₂.toRealInterval.gHSub b₂.toRealInterval ∧
      realIntervalSSubset (a₂.toRealInterval.gHSub b₂.toRealInterval)
        (a₂.toRealInterval.sub b₂.toRealInterval)) ∧
    (realIntervalSSubset (a₃.toRealInterval.gHSub b₃.toRealInterval) (a₃ - b₃).toRealInterval ∧
      realIntervalSSubset (a₃ - b₃).toRealInterval (a₃.toRealInterval.sub b₃.toRealInterval)) ∧
    (realIntervalSSubset (a₄.toRealInterval.gHSub b₄.toRealInterval) (a₄ - b₄).toRealInterval ∧
      (a₄ - b₄).toRealInterval = a₄.toRealInterval.sub b₄.toRealInterval) ∧
    (realIntervalSSubset (a₅.toRealInterval.gHSub b₅.toRealInterval)
        (a₅.toRealInterval.sub b₅.toRealInterval) ∧
      realIntervalSSubset (a₅.toRealInterval.sub b₅.toRealInterval) (a₅ - b₅).toRealInterval) := by
  intro a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅
  have h1 := sub_vs_moore_ghSub a₁ b₁
  have h2 := sub_vs_moore_ghSub a₂ b₂
  have h3 := sub_vs_moore_ghSub a₃ b₃
  have h5 := sub_vs_moore_ghSub a₅ b₅
  refine ⟨⟨?_, (h1.1 (by simp [w_def]; norm_num)).2⟩, ⟨?_, (h2.1 (by simp [w_def]; norm_num)).2⟩,
    h3.2.1 (by simp [w_def]; norm_num), ⟨?_, ?_⟩,
    ⟨(h5.2.2 (by simp [w_def]; norm_num)).1, ?_⟩⟩
  · refine realIntervalSSubset_of_mid_eq_rad_lt' (by simp) ?_
    rw [toRealInterval_rad, sub_w, gHSub_rad, toRealInterval_rad, toRealInterval_rad]
    simp [a₁, b₁, w_def]; norm_num
  · ext
    · rw [RealInterval.lo_eq_mid_sub_rad, RealInterval.lo_eq_mid_sub_rad,
        toRealInterval_mid, toRealInterval_rad, sub_c, sub_w, gHSub_mid, gHSub_rad,
        toRealInterval_rad, toRealInterval_rad]
      simp [a₂, b₂, c_def, w_def]; norm_num
    · rw [RealInterval.hi_eq_mid_add_rad, RealInterval.hi_eq_mid_add_rad,
        toRealInterval_mid, toRealInterval_rad, sub_c, sub_w, gHSub_mid, gHSub_rad,
        toRealInterval_rad, toRealInterval_rad]
      simp [a₂, b₂, c_def, w_def]; norm_num
  · refine realIntervalSSubset_of_mid_eq_rad_lt' (by simp) ?_
    rw [gHSub_rad, toRealInterval_rad, toRealInterval_rad, toRealInterval_rad, sub_w]
    simp [a₄, b₄, w_def]; norm_num
  · ext
    · rw [RealInterval.lo_eq_mid_sub_rad, RealInterval.lo_eq_mid_sub_rad,
        toRealInterval_mid, toRealInterval_rad, sub_c, sub_w,
        RealInterval.mid_sub, RealInterval.rad_sub, toRealInterval_mid, toRealInterval_mid,
        toRealInterval_rad, toRealInterval_rad]
      simp [a₄, b₄, c_def, w_def]; norm_num
    · rw [RealInterval.hi_eq_mid_add_rad, RealInterval.hi_eq_mid_add_rad,
        toRealInterval_mid, toRealInterval_rad, sub_c, sub_w,
        RealInterval.mid_sub, RealInterval.rad_sub, toRealInterval_mid, toRealInterval_mid,
        toRealInterval_rad, toRealInterval_rad]
      simp [a₄, b₄, c_def, w_def]; norm_num
  · refine realIntervalSSubset_of_mid_eq_rad_lt' (by simp [RealInterval.mid_sub]) ?_
    rw [RealInterval.rad_sub, toRealInterval_rad, toRealInterval_rad, toRealInterval_rad, sub_w]
    simp [a₅, b₅, w_def]; norm_num

/-! ### Subsection 2.2.4: Multiplication and Powers -/

/-- Interval multiplication `\bar a \bar b = \langle a_c b_c; \exp(\ln a_w \ln b_w)\rangle`. -/
instance instMul : Mul RI where
  mul a b := ofCR (a.c * b.c) (Real.exp (Real.log a.w * Real.log b.w)) (Real.exp_pos _)

/-- Multiplicative identity `\bar 1 = \langle 1; e\rangle = [1 - e, 1 + e]`. -/
instance instOne : One RI where
  one := ofCR 1 (Real.exp 1) (Real.exp_pos 1)

@[simp]
theorem mul_c (a b : RI) : (a * b).c = a.c * b.c := ofCR_c _ _ _

@[simp]
theorem mul_w (a b : RI) : (a * b).w = Real.exp (Real.log a.w * Real.log b.w) := ofCR_w _ _ _

theorem mul_log_w (a b : RI) : Real.log (a * b).w = Real.log a.w * Real.log b.w := by
  simp [Real.log_exp]

@[simp]
theorem one_c : (1 : RI).c = 1 := ofCR_c 1 (Real.exp 1) (Real.exp_pos 1)

@[simp]
theorem one_w : (1 : RI).w = Real.exp 1 := ofCR_w 1 (Real.exp 1) (Real.exp_pos 1)

theorem one_log_w : Real.log (1 : RI).w = 1 := by
  rw [show (1 : RI).w = Real.exp 1 from one_w, Real.log_exp]

theorem zero_log_w : Real.log (0 : RI).w = 0 := by
  rw [show (0 : RI).w = 1 from zero_w, Real.log_one]

theorem add_log_w (a b : RI) : Real.log (a + b).w = Real.log a.w + Real.log b.w := by
  simp [Real.log_mul a.w_ne_zero b.w_ne_zero]

theorem neg_log_w (a : RI) : Real.log (-a).w = -Real.log a.w := by simp [neg_w a]

theorem sub_log_w (a b : RI) : Real.log (a - b).w = Real.log a.w - Real.log b.w := by
  simp [Real.log_div a.w_ne_zero b.w_ne_zero]

theorem smul_log_w (k : ℝ) (a : RI) : Real.log (k • a).w = k * Real.log a.w := by
  simp [Real.log_rpow a.w_pos]

private theorem ext_clog {a b : RI} (hc : a.c = b.c) (hlw : Real.log a.w = Real.log b.w) :
    a = b :=
  ext_cr hc ((Real.log_injOn_pos a.w_pos b.w_pos) hlw)

private theorem npow_formula (n : ℕ) (a : RI) :
    (Nat.rec (1 : RI) (fun _ acc ↦ acc * a) n) =
      ofCR (a.c ^ n) (Real.exp ((Real.log a.w) ^ n)) (Real.exp_pos _) := by
  induction n with
  | zero => apply ext_clog <;> simp
  | succ n ih =>
      apply ext_clog
      · change ((Nat.rec 1 (fun _ acc ↦ acc * a) n) * a).c = _
        rw [mul_c, ih, ofCR_c, ofCR_c, pow_succ]
      · change Real.log ((Nat.rec 1 (fun _ acc ↦ acc * a) n) * a).w = _
        rw [mul_log_w, ih, ofCR_w, ofCR_w, Real.log_exp, Real.log_exp, pow_succ]

instance instCommRing : CommRing RI where
  mul_assoc a b c := by apply ext_clog <;> simp [mul_assoc]
  one_mul a := by apply ext_clog <;> simp
  mul_one a := by apply ext_clog <;> simp
  zero_mul a := by apply ext_clog <;> simp
  mul_zero a := by apply ext_clog <;> simp
  mul_comm a b := by apply ext_clog <;> simp [mul_comm]
  left_distrib a b c := by
    apply ext_clog
    · simp only [mul_c, add_c, mul_add]
    · simp only [mul_log_w, add_log_w, mul_add]
  right_distrib a b c := by
    apply ext_clog
    · simp only [mul_c, add_c, add_mul]
    · simp only [mul_log_w, add_log_w, add_mul]
  natCast n := (n : ℝ) • (1 : RI)
  natCast_zero := by
    change ((0 : ℕ) : ℝ) • (1 : RI) = 0
    apply ext_clog <;> simp
  natCast_succ n := by
    change (((n + 1 : ℕ) : ℝ) • (1 : RI)) = ((n : ℕ) : ℝ) • (1 : RI) + 1
    apply ext_clog
    · simp
    · simp only [smul_w, one_w, ← Real.exp_mul, Real.log_exp, add_w]
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      push_cast; ring
  intCast k := (k : ℝ) • (1 : RI)
  intCast_ofNat n := by
    change ((n : ℤ) : ℝ) • (1 : RI) = ((n : ℕ) : ℝ) • (1 : RI)
    apply ext_clog <;> simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : ℝ) • (1 : RI) = -(((n.succ : ℕ) : ℝ) • (1 : RI))
    apply ext_clog
    · simp [neg_c]
    · simp
  npow n a := ofCR (a.c ^ n) (Real.exp ((Real.log a.w) ^ n)) (Real.exp_pos _)
  npow_zero a := by
    change ofCR (a.c ^ 0) (Real.exp ((Real.log a.w) ^ 0)) _ = 1
    apply ext_clog <;> simp
  npow_succ n a := by
    change ofCR (a.c ^ (n + 1)) (Real.exp ((Real.log a.w) ^ (n + 1))) _ =
      ofCR (a.c ^ n) (Real.exp ((Real.log a.w) ^ n)) _ * a
    apply ext_clog
    · simp [pow_succ]
    · simp [pow_succ]

instance instIsScalarTowerReal : IsScalarTower ℝ RI RI where
  smul_assoc k a b := by
    change (k • a) * b = k • (a * b)
    apply ext_clog
    · simp [mul_assoc]
    · rw [mul_log_w, smul_log_w, smul_log_w, mul_log_w, mul_assoc]

instance instSMulCommClassReal : SMulCommClass ℝ RI RI where
  smul_comm k a b := by
    change k • (a * b) = a * (k • b)
    apply ext_clog
    · simp [mul_left_comm]
    · rw [smul_log_w, mul_log_w, mul_log_w, smul_log_w, mul_left_comm]

instance instAlgebraReal : Algebra ℝ RI :=
  Algebra.ofModule (fun k a b ↦ smul_mul_assoc k a b) (fun k a b ↦ mul_smul_comm k a b)

/-- Real-number embedding `\ol \lambda := \lambda \ol 1 = \langle \lambda; e^\lambda \rangle`
(Section 2.3). -/
@[expose]
def ofReal (r : ℝ) : RI := algebraMap ℝ RI r

theorem ofReal_eq_smul_one (r : ℝ) : ofReal r = r • (1 : RI) := rfl

@[simp]
theorem ofReal_c (r : ℝ) : (ofReal r).c = r := by
  change (r • (1 : RI)).c = r; simp

@[simp]
theorem ofReal_w (r : ℝ) : (ofReal r).w = Real.exp r := by
  change (r • (1 : RI)).w = Real.exp r
  rw [smul_w, one_w, ← Real.exp_mul, one_mul]

theorem ofReal_log_w (r : ℝ) : Real.log (ofReal r).w = r := by simp

@[simp]
theorem ofReal_zero : ofReal 0 = (0 : RI) := (map_zero (algebraMap ℝ RI) : ofReal 0 = (0 : RI))

@[simp]
theorem ofReal_one : ofReal 1 = (1 : RI) := (map_one (algebraMap ℝ RI) : ofReal 1 = (1 : RI))

@[simp]
theorem pow_c (a : RI) (n : ℕ) : (a ^ n).c = a.c ^ n :=
  ofCR_c (a.c ^ n) (Real.exp ((Real.log a.w) ^ n)) (Real.exp_pos _)

@[simp]
theorem pow_w (a : RI) (n : ℕ) : (a ^ n).w = Real.exp ((Real.log a.w) ^ n) :=
  ofCR_w (a.c ^ n) (Real.exp ((Real.log a.w) ^ n)) (Real.exp_pos _)

theorem pow_log_w (a : RI) (n : ℕ) : Real.log (a ^ n).w = (Real.log a.w) ^ n := by
  simp [Real.log_exp]

/-- Proposition 2.29 (3): unique multiplicative identity `\bar 1 = [1 - e, 1 + e]`. -/
theorem existsUnique_one :
    (∃! o : RI, ∀ a : RI, o * a = a) ∧
      (1 : RI) = ofCR 1 (Real.exp 1) (Real.exp_pos 1) ∧
      (1 : RI) = ⟨1 - Real.exp 1, 1 + Real.exp 1, by linarith [Real.exp_pos 1]⟩ ∧
      ∀ a : RI, (1 : RI) * a = a :=
  ⟨⟨1, one_mul, fun o ho ↦ (mul_one o).symm.trans (ho 1)⟩,
    rfl, rfl, one_mul⟩

/-- Totalized reciprocal `\bar a^{-1} = \langle a_c^{-1}; \exp((\ln a_w)^{-1})\rangle`
(matches exact reciprocal when `a.c ≠ 0` and `a.w ≠ 1`). -/
instance instInv : Inv RI where
  inv a := ofCR a.c⁻¹ (Real.exp (Real.log a.w)⁻¹) (Real.exp_pos _)

/-- Totalized division `\bar a / \bar b = \langle a_c / b_c; \exp(\ln a_w / \ln b_w)\rangle`
(Definition 2.33, exact when `b.c ≠ 0` and `b.w ≠ 1`). -/
instance instDiv : Div RI where
  div a b := ofCR (a.c / b.c) (Real.exp (Real.log a.w / Real.log b.w)) (Real.exp_pos _)

/-- Partial reciprocal returning `some a⁻¹` iff `a.c ≠ 0` and `a.w ≠ 1`. -/
@[expose]
def inv? (a : RI) : Option RI :=
  if a.c ≠ 0 ∧ a.w ≠ 1 then some a⁻¹ else none

/-- Partial division returning `some (a / b)` iff `b.c ≠ 0` and `b.w ≠ 1`. -/
@[expose]
def div? (a b : RI) : Option RI :=
  if b.c ≠ 0 ∧ b.w ≠ 1 then some (a / b) else none

@[simp]
theorem inv_c (a : RI) : a⁻¹.c = a.c⁻¹ := ofCR_c a.c⁻¹ (Real.exp (Real.log a.w)⁻¹) (Real.exp_pos _)

@[simp]
theorem inv_w (a : RI) : a⁻¹.w = Real.exp (Real.log a.w)⁻¹ :=
  ofCR_w a.c⁻¹ (Real.exp (Real.log a.w)⁻¹) (Real.exp_pos _)

theorem inv_log_w (a : RI) : Real.log a⁻¹.w = (Real.log a.w)⁻¹ := by rw [inv_w a, Real.log_exp]

@[simp]
theorem div_c (a b : RI) : (a / b).c = a.c / b.c := ofCR_c _ _ _

@[simp]
theorem div_w (a b : RI) : (a / b).w = Real.exp (Real.log a.w / Real.log b.w) := ofCR_w _ _ _

theorem div_log_w (a b : RI) : Real.log (a / b).w = Real.log a.w / Real.log b.w := by simp

/-- Repaired Proposition 2.29 (4): unique multiplicative inverse exists under
`a.c ≠ 0` and `a.w ≠ 1`. -/
theorem existsUnique_mul_inv {a : RI} (hc : a.c ≠ 0) (hw : a.w ≠ 1) :
    ∃! b : RI, a * b = 1 := by
  have hlw : Real.log a.w ≠ 0 := by
    intro h
    exact hw ((Real.log_eq_zero.mp h).elim (fun h0 ↦ absurd h0 a.w_ne_zero)
      (fun h' ↦ h'.elim id (fun hm ↦ by linarith [a.w_pos])))
  refine ⟨a⁻¹, ?_, fun b hb ↦ ?_⟩
  · apply ext_clog
    · simp [mul_inv_cancel₀ hc]
    · simp [mul_inv_cancel₀ hlw]
  · have hbc : a.c * b.c = 1 := by simpa using congrArg RI.c hb
    have hbw : Real.log a.w * Real.log b.w = 1 := by
      have := congrArg (fun x : RI ↦ Real.log x.w) hb
      simpa [mul_log_w, one_log_w] using this
    apply ext_clog
    · simp [eq_inv_of_mul_eq_one_right hbc]
    · simp [eq_inv_of_mul_eq_one_right hbw]

/-- Repaired Proposition 2.29 (5), order-preserving case: `0 < c.c` and `1 < c.w`. -/
theorem mul_le_mul_iff_of_pos {c : RI} (hc : 0 < c.c) (hw : 1 < c.w) (a b : RI) :
    a * c ≤ b * c ↔ a ≤ b := by
  have hlw : 0 < Real.log c.w := Real.log_pos hw
  simp only [le_iff, mul_c, mul_lt_mul_iff_left₀ hc, mul_eq_mul_right_iff, hc.ne', or_false]
  have hwiff : (a * c).w ≤ (b * c).w ↔ a.w ≤ b.w := by
    rw [mul_w, mul_w, Real.exp_le_exp, mul_le_mul_iff_left₀ hlw,
      Real.log_le_log_iff a.w_pos b.w_pos]
  rw [hwiff]

/-- Repaired Proposition 2.29 (5), order-reversing case: `c.c < 0` and `c.w < 1`. -/
theorem mul_le_mul_iff_of_neg {c : RI} (hc : c.c < 0) (hw : c.w < 1) (a b : RI) :
    a * c ≤ b * c ↔ b ≤ a := by
  have hlw : Real.log c.w < 0 := Real.log_neg c.w_pos hw
  simp only [le_iff, mul_c, mul_lt_mul_right_of_neg hc, mul_eq_mul_right_iff, hc.ne, or_false]
  have hwiff : (a * c).w ≤ (b * c).w ↔ b.w ≤ a.w := by
    rw [mul_w, mul_w, Real.exp_le_exp, mul_le_mul_right_of_neg hlw,
      Real.log_le_log_iff b.w_pos a.w_pos]
  rw [hwiff, eq_comm (a := a.c)]

/-- Proposition (L763–772): distributivity and scalar bilinearity of multiplication. -/
theorem mul_algebra_identities (a b c : RI) (k : ℝ) :
    (a + b) * c = a * c + b * c ∧
    (a - b) * c = a * c - b * c ∧
    k • (a * b) = (k • a) * b ∧
    k • (a * b) = a * (k • b) :=
  ⟨add_mul a b c, sub_mul a b c, (smul_mul_assoc k a b).symm, (mul_smul_comm k a b).symm⟩

/-- Non-comparability of `RI` multiplication with Moore multiplication (`Table 1`):
`[-10, 5] * [-10, 5]` and `[-10, 5] ⊗ [-10, 5]` are incomparable by inclusion. -/
theorem mul_mooreMul_incomparable :
    ∃ a b : RI,
      ¬ realIntervalSubset (a * b).toRealInterval (a.toRealInterval.mul b.toRealInterval) ∧
      ¬ realIntervalSubset (a.toRealInterval.mul b.toRealInterval) (a * b).toRealInterval := by
  let a : RI := ⟨-10, 5, by norm_num⟩
  have he1_low : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_high : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  have he2_low : (7.389 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have he2_high : Real.exp 2 < 7.3892 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have he4_low : (54.59 : ℝ) < Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 2]
  have he4_high : Real.exp 4 < 54.61 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 2]
  refine ⟨a, a, ?_, ?_⟩
  · intro hsub
    have hlo : (a.toRealInterval.mul a.toRealInterval).lo ≤ (a * a).lo := hsub.1
    have hmul_lo : (a.toRealInterval.mul a.toRealInterval).lo = -50 := by
      simp [a, RealInterval.mul_lo]; norm_num
    have haa_c : (a * a).c = 25 / 4 := by
      rw [mul_c, c_def]; norm_num
    have hexp_2014 : Real.exp (2014 / 1000 : ℝ) < 15 / 2 := by
      have he014 : Real.exp (14 / 1000 : ℝ) ≤ 1 / (1 - 14 / 1000) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      rw [show (2014 / 1000 : ℝ) = 2 + 14 / 1000 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 2, Real.exp_pos (14 / 1000 : ℝ)]
    have hlog : (2014 / 1000 : ℝ) < Real.log (15 / 2) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_2014
    have haa_w : Real.exp (4055 / 1000 : ℝ) < (a * a).w := by
      rw [mul_w, w_def, Real.exp_lt_exp]; norm_num
      nlinarith
    have hexp_4055 : (57 : ℝ) < Real.exp (4055 / 1000 : ℝ) := by
      have he055 : (55 / 1000 : ℝ) + 1 < Real.exp (55 / 1000 : ℝ) :=
        Real.add_one_lt_exp (by norm_num)
      rw [show (4055 / 1000 : ℝ) = 4 + 55 / 1000 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 4, Real.exp_pos (55 / 1000 : ℝ)]
    have haa_lo_lt : (a * a).lo < -50 := by
      rw [lo_eq_c_sub_w, haa_c]; linarith
    linarith [hlo, hmul_lo, haa_lo_lt]
  · intro hsub
    have hhi : (a.toRealInterval.mul a.toRealInterval).hi ≤ (a * a).hi := hsub.2
    have hmul_hi : (a.toRealInterval.mul a.toRealInterval).hi = 100 := by
      simp [a, RealInterval.mul_hi]; norm_num
    have haa_c : (a * a).c = 25 / 4 := by
      rw [mul_c, c_def]; norm_num
    have haa_w : (a * a).w < Real.exp (9 / 2) := by
      rw [mul_w, w_def, Real.exp_lt_exp]; norm_num
      have hlog : Real.log (15 / 2) < 2.1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h21 : Real.exp (21 / 10 : ℝ) = Real.exp 2 * Real.exp (1 / 10 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        have he01 : (1.1 : ℝ) < Real.exp (1 / 10 : ℝ) := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 / 10 : ℝ) ≠ 0)]
        rw [show (2.1 : ℝ) = 21 / 10 by norm_num, h21]
        nlinarith [Real.exp_pos 2]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 15 / 2)]
    have hehalf_high : Real.exp (1 / 2 : ℝ) < 1.65 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp45 : Real.exp (9 / 2 : ℝ) < 92 := by
      rw [show (9 / 2 : ℝ) = 4 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 4, Real.exp_pos (1 / 2 : ℝ)]
    have hhi_lt : (a * a).hi < 99 := by
      rw [hi_eq_c_add_w, haa_c]; linarith
    linarith [hhi, hmul_hi, hhi_lt]

/-- Power properties (L831–842), items (1)–(3). -/
theorem pow_identities (a b : RI) (k : ℝ) (n l : ℕ) :
    a ^ n * a ^ l = a ^ (n + l) ∧
    (k • a) ^ n = (k ^ n) • (a ^ n) ∧
    (a * b) ^ n = a ^ n * b ^ n := by
  refine ⟨(pow_add a n l).symm, ?_, mul_pow a b n⟩
  rw [← algebraMap_smul RI k a, smul_eq_mul, mul_pow, ← map_pow, ← smul_eq_mul, algebraMap_smul]

/-- Repaired Binomial Theorem (L840, item (4)): sum runs from `i = 0` to `n`. -/
theorem add_pow_binomial (a b : RI) (n : ℕ) :
    (a + b) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) • (a ^ i * b ^ (n - i)) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (a ^ i * b ^ (n - i)), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]

/-! ### Subsection 2.2.5: Division and Comparisons -/

/-- Lemma 2.34: `a / b = a * b⁻¹ = a * (1 / b)` when `b.c ≠ 0` and `b.w ≠ 1`. -/
theorem div_eq_mul_inv_of_ne (a b : RI) :
    a / b = a * b⁻¹ ∧ a / b = a * (1 / b) := by
  refine ⟨?_, ?_⟩ <;> apply ext_clog <;> simp [div_eq_mul_inv]

/-- Proposition 2.35: `a * b = c` with `b.c ≠ 0` and `b.w ≠ 1` implies `a = c / b`. -/
theorem eq_div_of_mul_eq {a b c : RI} (hab : a * b = c) (hbc : b.c ≠ 0) (hbw : b.w ≠ 1) :
    a = c / b := by
  have hlw : Real.log b.w ≠ 0 := by
    intro h
    exact hbw ((Real.log_eq_zero.mp h).elim (fun h0 ↦ absurd h0 b.w_ne_zero)
      (fun h' ↦ h'.elim id (fun hm ↦ by linarith [b.w_pos])))
  apply ext_clog
  · have hc : a.c * b.c = c.c := by simpa using congrArg RI.c hab
    simp [← hc, mul_div_cancel_right₀ _ hbc]
  · have hw : Real.log a.w * Real.log b.w = Real.log c.w := by
      have := congrArg (fun x : RI ↦ Real.log x.w) hab
      simpa [mul_log_w] using this
    simp [← hw, mul_div_cancel_right₀ _ hlw]

/-- Exact verification of all seven rows of Table 2. -/
theorem example_table2_div :
    let a₁ : RI := ⟨-7, -5, by norm_num⟩
    let b₁ : RI := ⟨-10, -2, by norm_num⟩
    let a₂ : RI := ⟨2, 4, by norm_num⟩
    let b₂ : RI := ⟨1, 5, by norm_num⟩
    let a₃ : RI := ⟨7, 9, by norm_num⟩
    let b₃ : RI := ⟨-10, -6, by norm_num⟩
    let a₄ : RI := ⟨-6, -4, by norm_num⟩
    let b₄ : RI := ⟨-10, 0, by norm_num⟩
    let a₅ : RI := ⟨-10, 0, by norm_num⟩
    let b₅ : RI := ⟨-6, -4, by norm_num⟩
    let a₆ : RI := ⟨-1, 1, by norm_num⟩
    let b₆ : RI := ⟨-1, 2, by norm_num⟩
    let a₇ : RI := ⟨-1, 2, by norm_num⟩
    let b₇ : RI := ⟨-2, 2, by norm_num⟩
    (div? a₁ b₁ = some ⟨0, 2, by norm_num⟩ ∧
      a₁.toRealInterval.div? b₁.toRealInterval = some ⟨1 / 2, 7 / 2, by norm_num⟩) ∧
    (div? a₂ b₂ = some ⟨0, 2, by norm_num⟩ ∧
      a₂.toRealInterval.div? b₂.toRealInterval = some ⟨2 / 5, 4, by norm_num⟩) ∧
    (div? a₃ b₃ = some ⟨-2, 0, by norm_num⟩ ∧
      a₃.toRealInterval.div? b₃.toRealInterval = some ⟨-3 / 2, -7 / 10, by norm_num⟩) ∧
    (div? a₄ b₄ = some ⟨0, 2, by norm_num⟩ ∧
      a₄.toRealInterval.div? b₄.toRealInterval = none) ∧
    (div? a₅ b₅ = none ∧
      a₅.toRealInterval.div? b₅.toRealInterval = some ⟨0, 5 / 2, by norm_num⟩) ∧
    (div? a₆ b₆ = some (0 : RI) ∧
      a₆.toRealInterval.div? b₆.toRealInterval = none) ∧
    (div? a₇ b₇ = none ∧
      a₇.toRealInterval.div? b₇.toRealInterval = none) := by
  intro a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : b₁.c ≠ 0 ∧ b₁.w ≠ 1 := by simp [b₁, c_def, w_def]; norm_num
    rw [div?]; split_ifs; congr 1
    apply ext_clog
    · rw [div_c]; simp [a₁, b₁, c_def]; norm_num
    · rw [div_log_w]; simp [a₁, w_def]; norm_num
  · rw [RealInterval.div?_eq_some_iff]
    refine ⟨⟨-1 / 2, -1 / 10, by norm_num⟩, ?_, ?_⟩
    · rw [RealInterval.inv?_eq_some_iff]
      refine ⟨Or.inr (by simp [b₁]), ?_, ?_⟩ <;> simp [b₁] <;> norm_num
    · ext <;> simp [a₁, RealInterval.mul_lo, RealInterval.mul_hi] <;> norm_num
  · have h2 : b₂.c ≠ 0 ∧ b₂.w ≠ 1 := by simp [b₂, c_def, w_def]; norm_num
    rw [div?]; split_ifs; congr 1
    apply ext_clog
    · rw [div_c]; simp [a₂, b₂, c_def]; norm_num
    · rw [div_log_w]; simp [a₂, w_def]; norm_num
  · rw [RealInterval.div?_eq_some_iff]
    refine ⟨⟨1 / 5, 1, by norm_num⟩, ?_, ?_⟩
    · rw [RealInterval.inv?_eq_some_iff]
      refine ⟨Or.inl (by simp [b₂]), ?_, ?_⟩ <;> simp [b₂]
    · ext <;> simp [a₂, RealInterval.mul_lo, RealInterval.mul_hi] <;> norm_num
  · have h3 : b₃.c ≠ 0 ∧ b₃.w ≠ 1 := by simp [b₃, c_def, w_def]; norm_num
    rw [div?]; split_ifs; congr 1
    apply ext_clog
    · rw [div_c]; simp [a₃, b₃, c_def]; norm_num
    · rw [div_log_w]; simp [a₃, w_def]; norm_num
  · rw [RealInterval.div?_eq_some_iff]
    refine ⟨⟨-1 / 6, -1 / 10, by norm_num⟩, ?_, ?_⟩
    · rw [RealInterval.inv?_eq_some_iff]
      refine ⟨Or.inr (by simp [b₃]), ?_, ?_⟩ <;> simp [b₃] <;> norm_num
    · ext <;> simp [a₃, RealInterval.mul_lo, RealInterval.mul_hi] <;> norm_num
  · have h4 : b₄.c ≠ 0 ∧ b₄.w ≠ 1 := by simp [b₄, c_def, w_def]; norm_num
    rw [div?]; split_ifs; congr 1
    apply ext_clog
    · rw [div_c]; simp [a₄, b₄, c_def]; norm_num
    · rw [div_log_w]; simp [a₄, w_def]; norm_num
  · rw [RealInterval.div?_eq_none_iff, RealInterval.mem_def]; simp [b₄]
  · simp [div?, b₅, c_def, w_def]; norm_num
  · rw [RealInterval.div?_eq_some_iff]
    refine ⟨⟨-1 / 4, -1 / 6, by norm_num⟩, ?_, ?_⟩
    · rw [RealInterval.inv?_eq_some_iff]
      refine ⟨Or.inr (by simp [b₅]), ?_, ?_⟩ <;> simp [b₅] <;> norm_num
    · ext <;> simp [a₅, RealInterval.mul_lo, RealInterval.mul_hi] <;> norm_num
  · have h6 : b₆.c ≠ 0 ∧ b₆.w ≠ 1 := by simp [b₆, c_def, w_def]; norm_num
    rw [div?]; split_ifs; congr 1
    apply ext_clog
    · rw [div_c, zero_c]; simp [a₆, b₆, c_def]
    · rw [div_log_w, zero_log_w]; simp [a₆, w_def]
  · rw [RealInterval.div?_eq_none_iff, RealInterval.mem_def]; simp [b₆]
  · simp [div?, b₇, c_def, w_def]
  · rw [RealInterval.div?_eq_none_iff, RealInterval.mem_def]; simp [b₇]

/-! ### Section 2.3: Arithmetic Operations Between Interval and Real Numbers -/

/-- Mixed real-interval operations coincide with `ofReal` arithmetic (Definition 2.38).
-/
theorem mixed_real_mul_eq_smul (a : RI) (r : ℝ) :
    a * ofReal r = r • a ∧ ofReal r * a = r • a :=
  ⟨by rw [ofReal_eq_smul_one, mul_smul_comm, mul_one],
   by rw [ofReal_eq_smul_one, smul_mul_assoc, one_mul]⟩

/-- Numerical verification of Example (L945–964) for `a = [-1, 3]` and `λ = 2`. -/
theorem example_real_ops :
    let a : RI := ⟨-1, 3, by norm_num⟩
    let r : ℝ := 2
    (a + ofReal r = ofCR 3 (2 * Real.exp 2) (by positivity) ∧
      a - ofReal r = ofCR (-1) (2 * Real.exp (-2)) (by positivity) ∧
      ofReal r - a = ofCR 1 ((1 / 2) * Real.exp 2) (by positivity) ∧
      a * ofReal r = ⟨-2, 6, by norm_num⟩ ∧
      a / ofReal r = ofCR (1 / 2) (Real.sqrt 2) (by positivity) ∧
      ofReal r / a = ofCR 2 (Real.exp (2 / Real.log 2)) (Real.exp_pos _)) ∧
    (a.toRealInterval.add (RealInterval.singleton r) = ⟨1, 5, by norm_num⟩ ∧
      a.toRealInterval.sub (RealInterval.singleton r) = ⟨-3, 1, by norm_num⟩ ∧
      a.toRealInterval.gHSub (RealInterval.singleton r) = ⟨-3, 1, by norm_num⟩ ∧
      (RealInterval.singleton r).gHSub a.toRealInterval = ⟨-1, 3, by norm_num⟩ ∧
      a.toRealInterval.mul (RealInterval.singleton r) = ⟨-2, 6, by norm_num⟩ ∧
      a.toRealInterval.div? (RealInterval.singleton r) = some ⟨-1 / 2, 3 / 2, by norm_num⟩ ∧
      (RealInterval.singleton r).div? a.toRealInterval = none) := by
  intro a r
  have hac : a.c = 1 := by simp [a, c_def]; norm_num
  have haw : a.w = 2 := by simp [a, w_def]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply ext_cr <;> simp [hac, haw, r]; norm_num
  · apply ext_cr
    · simp [hac, r]; norm_num
    · simp [haw, r, Real.exp_neg]; ring
  · apply ext_cr
    · simp [hac, r]; norm_num
    · simp [haw, r, div_eq_mul_inv]; ring
  · rw [(mixed_real_mul_eq_smul a r).1]
    apply ext_cr
    · rw [smul_c, hac]; simp [r, c_def]; norm_num
    · rw [smul_w, haw]; simp [r, w_def]; norm_num
  · apply ext_cr
    · simp [hac, r]
    · rw [div_w, haw, ofReal_log_w]
      simp [r, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        div_eq_mul_inv, mul_comm]
  · apply ext_cr
    · simp [hac, r]
    · rw [div_w, haw, ofReal_log_w]; simp [r]
  · ext <;> simp [a, r] <;> norm_num
  · ext <;> simp [a, r] <;> norm_num
  · ext <;> simp [a, r] <;> norm_num
  · ext <;> simp [a, r] <;> norm_num
  · ext <;> simp [a, r, RealInterval.mul_lo, RealInterval.mul_hi] <;> norm_num
  · rw [RealInterval.div?_eq_some_iff]
    refine ⟨RealInterval.singleton (1 / 2), ?_, ?_⟩
    · rw [RealInterval.inv?_eq_some_iff]; refine ⟨Or.inl (by simp [r]), ?_, ?_⟩ <;> simp [r]
    · ext <;> simp [a, RealInterval.mul_lo, RealInterval.mul_hi] <;> norm_num
  · rw [RealInterval.div?_eq_none_iff, RealInterval.mem_def]
    simp [a]

end RI

end

end Papers.arxiv_2511_21696
