module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.NumberTheory.Height.House

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Pell
import Papers.arxiv_2502_03154.MainResults

/-!
# Auxiliary Pell-Stepped Double Array for Full Item IV Counterexamples

This module builds the Pell-stepped antidiagonal array `bFull`, `αFull` and proves its basic
integrality, non-vanishing, house, norm, monotonicity, and equational API lemmas for
`Papers.arxiv_2502_03154.CounterexamplesItemIVFull`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set
open scoped Topology

/-! ### 1. Pell-equation step -/

private lemma pell_y_ge_nat {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a) :
    ∀ n : ℕ, (n : ℤ) ≤ (a ^ (n : ℤ)).y := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hlt : (a ^ (k : ℤ)).y < (a ^ ((k : ℤ) + 1)).y :=
      ha.y_strictMono (lt_add_one (k : ℤ))
    push_cast
    linarith

private lemma exists_pell_step (u v B : ℕ) (hu : 1 ≤ u) (hvu : u + 1 ≤ v) :
    ∃ p r s : ℕ, 0 < s ∧ s < r ∧ 2 * r * s < r ^ 2 - s ^ 2 ∧
      p = r ^ 2 + s ^ 2 ∧ B ≤ p ∧
      2 * ((u : ℤ) * (-((2 * (u : ℤ) + 1) * ((r : ℤ) ^ 2 - (s : ℤ) ^ 2))) +
        (v : ℤ) * (2 * (2 * (u : ℤ) + 1) * (r : ℤ) * (s : ℤ))) +
        (2 * (u : ℤ) + 1) ^ 2 =
      (2 * (u : ℤ) + 1) * (p : ℤ) := by
  let d : ℤ := 4 * (u : ℤ) ^ 2 + 4 * (v : ℤ) ^ 2 - 1
  have hd_pos : 0 < d := by
    have hu1 : (1 : ℤ) ≤ u := by exact_mod_cast hu
    have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    dsimp only [d]; nlinarith
  have hd_nsq : ¬ IsSquare d := by
    rintro ⟨m, hm⟩
    have hmod : (d : ZMod 4) = (m : ZMod 4) * (m : ZMod 4) := by
      have := congrArg (Int.castRingHom (ZMod 4)) hm
      simpa using this
    have hd_mod : (d : ZMod 4) = 3 := by
      dsimp only [d]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      rw [h4, zero_mul, zero_mul, zero_add, zero_sub]
      decide
    rw [hd_mod] at hmod
    have hno : ∀ x : ZMod 4, (3 : ZMod 4) ≠ x * x := by decide
    exact hno (m : ZMod 4) hmod
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hd_pos hd_nsq
  let b := a ^ ((B + 1 : ℕ) : ℤ)
  let t : ℤ := b.x
  let w : ℤ := b.y
  have ht_pos : 0 < t := Pell.Solution₁.x_zpow_pos ha.x_pos _
  have hw_pos : 0 < w := Pell.Solution₁.y_zpow_pos ha.x_pos ha.2.1 (by positivity)
  have hw_ge : ((B + 1 : ℕ) : ℤ) ≤ w := pell_y_ge_nat ha (B + 1)
  have hprop : t ^ 2 - d * w ^ 2 = 1 := b.prop
  let r : ℕ := (t + 2 * (v : ℤ) * w).toNat
  let s : ℕ := ((2 * (u : ℤ) + 1) * w).toNat
  let p : ℕ := r ^ 2 + s ^ 2
  have hr_eq : (r : ℤ) = t + 2 * (v : ℤ) * w := Int.toNat_of_nonneg (by positivity)
  have hs_eq : (s : ℤ) = (2 * (u : ℤ) + 1) * w := Int.toNat_of_nonneg (by positivity)
  have hs_pos : 0 < s := by
    have : (0 : ℤ) < (s : ℤ) := by rw [hs_eq]; positivity
    exact_mod_cast this
  have hwt : w < t := by
    have hd3 : 3 ≤ d := by
      have hu1 : (1 : ℤ) ≤ u := by exact_mod_cast hu
      have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
      dsimp only [d]; nlinarith
    nlinarith [sq_nonneg w]
  have hBp : B ≤ p := by
    have hBr : (B : ℤ) ≤ r := by
      rw [hr_eq]
      have hvw : (0 : ℤ) ≤ 2 * (v : ℤ) * w := by positivity
      linarith [show (B : ℤ) < w by exact_mod_cast (by omega : (B : ℤ) + 1 ≤ w)]
    have hBrN : B ≤ r := by exact_mod_cast hBr
    exact hBrN.trans (Nat.le_add_right _ _ |> le_trans (Nat.le_self_pow two_ne_zero r))
  have hsectorR : (Real.sqrt 2 + 1) * (s : ℝ) < (r : ℝ) := by
    let uR : ℝ := u
    let vR : ℝ := v
    let dR : ℝ := d
    have huR1 : 1 ≤ uR := by dsimp only [uR]; exact_mod_cast hu
    have hvuR1 : 1 ≤ vR - uR := by
      have : (u : ℝ) + 1 ≤ v := by exact_mod_cast hvu
      dsimp only [uR, vR]; linarith
    have hdR_pos : 0 < dR := by dsimp only [dR]; exact_mod_cast hd_pos
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h6sq2 : 8 < 6 * Real.sqrt 2 := by
      have hsq : (8 : ℝ) ^ 2 < (6 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    have hX_pos : 0 < 2 * vR + (2 * uR - 1) * (Real.sqrt 2 - 1) := by nlinarith
    have hdiff_sq : (2 * vR + (2 * uR - 1) * (Real.sqrt 2 - 1)) ^ 2 - dR =
        (2 * uR - 1) * (4 * (vR - uR) * (Real.sqrt 2 - 1) - (4 - 2 * Real.sqrt 2)) := by
      have hdR_def : dR = 4 * uR ^ 2 + 4 * vR ^ 2 - 1 := by
        dsimp only [dR, d, uR, vR]; push_cast; ring
      rw [hdR_def]
      calc (2 * vR + (2 * uR - 1) * (Real.sqrt 2 - 1)) ^ 2 - (4 * uR ^ 2 + 4 * vR ^ 2 - 1)
          = 4 * vR * (2 * uR - 1) * (Real.sqrt 2 - 1) +
              (2 * uR - 1) ^ 2 * ((Real.sqrt 2) ^ 2 - 2 * Real.sqrt 2 + 1) -
              (4 * uR ^ 2 - 1) := by ring
        _ = 4 * vR * (2 * uR - 1) * (Real.sqrt 2 - 1) +
              (2 * uR - 1) ^ 2 * (3 - 2 * Real.sqrt 2) - (4 * uR ^ 2 - 1) := by
            rw [Real.sq_sqrt (by norm_num)]; ring
        _ = (2 * uR - 1) * (4 * (vR - uR) * (Real.sqrt 2 - 1) - (4 - 2 * Real.sqrt 2)) := by
            ring
    have hdiff_pos : 0 < (2 * vR + (2 * uR - 1) * (Real.sqrt 2 - 1)) ^ 2 - dR := by
      rw [hdiff_sq]
      have hfac1 : 0 < 2 * uR - 1 := by linarith
      have hfac2 : 0 < 4 * (vR - uR) * (Real.sqrt 2 - 1) - (4 - 2 * Real.sqrt 2) := by
        have h1 : 4 * (Real.sqrt 2 - 1) ≤ 4 * (vR - uR) * (Real.sqrt 2 - 1) := by nlinarith
        linarith
      exact mul_pos hfac1 hfac2
    have hsqrt_d : Real.sqrt dR < 2 * vR + (2 * uR - 1) * (Real.sqrt 2 - 1) :=
      (Real.sqrt_lt' hX_pos).mpr (by linarith)
    have hprod_lt : (Real.sqrt dR - 2 * vR) * ((Real.sqrt dR + 2 * vR) * (Real.sqrt 2 + 1)) <
        ((2 * uR - 1) * (Real.sqrt 2 - 1)) * ((Real.sqrt dR + 2 * vR) * (Real.sqrt 2 + 1)) := by
      refine mul_lt_mul_of_pos_right (by linarith) ?_
      exact mul_pos (by linarith [Real.sqrt_pos.mpr hdR_pos]) (by linarith)
    have hlhs_eq : (Real.sqrt dR - 2 * vR) * ((Real.sqrt dR + 2 * vR) * (Real.sqrt 2 + 1)) =
        (2 * uR - 1) * (2 * uR + 1) * (Real.sqrt 2 + 1) := by
      have hdR_def : dR = 4 * uR ^ 2 + 4 * vR ^ 2 - 1 := by
        dsimp only [dR, d, uR, vR]; push_cast; ring
      calc (Real.sqrt dR - 2 * vR) * ((Real.sqrt dR + 2 * vR) * (Real.sqrt 2 + 1))
          = ((Real.sqrt dR) ^ 2 - 4 * vR ^ 2) * (Real.sqrt 2 + 1) := by ring
        _ = (dR - 4 * vR ^ 2) * (Real.sqrt 2 + 1) := by rw [Real.sq_sqrt hdR_pos.le]
        _ = (2 * uR - 1) * (2 * uR + 1) * (Real.sqrt 2 + 1) := by rw [hdR_def]; ring
    have hrhs_eq : ((2 * uR - 1) * (Real.sqrt 2 - 1)) *
          ((Real.sqrt dR + 2 * vR) * (Real.sqrt 2 + 1)) =
        (2 * uR - 1) * (Real.sqrt dR + 2 * vR) := by
      calc ((2 * uR - 1) * (Real.sqrt 2 - 1)) * ((Real.sqrt dR + 2 * vR) * (Real.sqrt 2 + 1))
          = (2 * uR - 1) * (Real.sqrt dR + 2 * vR) * ((Real.sqrt 2) ^ 2 - 1) := by ring
        _ = (2 * uR - 1) * (Real.sqrt dR + 2 * vR) := by
            rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hlhs_eq, hrhs_eq] at hprod_lt
    have hlin : (2 * uR + 1) * (Real.sqrt 2 + 1) < Real.sqrt dR + 2 * vR := by
      have : 0 < 2 * uR - 1 := by linarith
      nlinarith
    have hwR_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have ht_gt : Real.sqrt dR * (w : ℝ) < (t : ℝ) := by
      have hsq_lt : (Real.sqrt dR * (w : ℝ)) ^ 2 < (t : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hdR_pos.le]
        have hpropR : (t : ℝ) ^ 2 - dR * (w : ℝ) ^ 2 = 1 := by
          dsimp only [dR]; exact_mod_cast hprop
        linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg dR) hwR_pos.le]
    have hrR_eq : (r : ℝ) = (t : ℝ) + 2 * vR * (w : ℝ) := by
      dsimp only [vR]; exact_mod_cast hr_eq
    have hsR_eq : (s : ℝ) = (2 * uR + 1) * (w : ℝ) := by
      dsimp only [uR]; exact_mod_cast hs_eq
    calc (Real.sqrt 2 + 1) * (s : ℝ)
        = (2 * uR + 1) * (Real.sqrt 2 + 1) * (w : ℝ) := by rw [hsR_eq]; ring
      _ < (Real.sqrt dR + 2 * vR) * (w : ℝ) := mul_lt_mul_of_pos_right hlin hwR_pos
      _ = Real.sqrt dR * (w : ℝ) + 2 * vR * (w : ℝ) := by ring
      _ < (t : ℝ) + 2 * vR * (w : ℝ) := by linarith
      _ = (r : ℝ) := hrR_eq.symm
  have hsr : s < r := by
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (s : ℝ) < (r : ℝ) := by
      nlinarith [show (0 : ℝ) < s by exact_mod_cast hs_pos]
    exact_mod_cast h1
  have h2rs : 2 * r * s < r ^ 2 - s ^ 2 := by
    have hR : 2 * (r : ℝ) * (s : ℝ) < (r : ℝ) ^ 2 - (s : ℝ) ^ 2 := by
      have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hdiff : Real.sqrt 2 * (s : ℝ) < (r : ℝ) - (s : ℝ) := by linarith
      have hsq : (Real.sqrt 2 * (s : ℝ)) ^ 2 < ((r : ℝ) - (s : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hdiff (mul_nonneg hsq2_pos.le hsR.le) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith
    have hZ : 2 * (r : ℤ) * (s : ℤ) < (r : ℤ) ^ 2 - (s : ℤ) ^ 2 := by exact_mod_cast hR
    have hs2 : s ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hsr.le 2
    rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs2, Nat.cast_pow, Nat.cast_pow]
    exact_mod_cast hZ
  refine ⟨p, r, s, hs_pos, hsr, h2rs, rfl, hBp, ?_⟩
  have hrZ : (r : ℤ) = t + 2 * (v : ℤ) * w := hr_eq
  have hsZ : (s : ℤ) = (2 * (u : ℤ) + 1) * w := hs_eq
  have hpZ : (p : ℤ) = (r : ℤ) ^ 2 + (s : ℤ) ^ 2 := by exact_mod_cast rfl
  rw [hpZ, hrZ, hsZ]
  have hprop' : t ^ 2 - (4 * (u : ℤ) ^ 2 + 4 * (v : ℤ) ^ 2 - 1) * w ^ 2 = 1 := hprop
  linear_combination -(2 * (u : ℤ) + 1) ^ 2 * hprop'

/-! ### 2. Recursive antidiagonal state and double-array definitions -/

/-- State carried across antidiagonal levels `k + 5` for the full-hypothesis Item IV witness. -/
structure StepState (k : ℕ) where
  /-- Common rational denominator of the partial sums in rows `1` and `2`. -/
  Q : ℕ
  /-- Real-part numerator of row `1` partial sum (`-Re` gives `u / Q`). -/
  u : ℕ
  /-- Imaginary-part numerator of row `1` partial sum. -/
  v : ℕ
  /-- Current partial-sum rational factors `1 + rowPartialSum αFull bFull m` for `3 ≤ m ≤ k + 4`. -/
  factors : ℕ → ℚ
  /-- Lower bound matching `‖αFull (k + 4) 1‖`. -/
  prevNormBound : ℕ
  hQ_ge : 200 ≤ Q
  hprev_ge : 200 ≤ prevNormBound
  hu_lo : (98 / 200 : ℚ) + (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ k ≤ (u : ℚ) / (Q : ℚ)
  hu_hi : (u : ℚ) / (Q : ℚ) ≤ 99 / 200
  hv_lo : (101 / 200 : ℚ) ≤ (v : ℚ) / (Q : ℚ)
  hv_hi : (v : ℚ) / (Q : ℚ) ≤ (102 / 200 : ℚ) - (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ k
  hc_gt : k + 4 < 2 * u + 1
  hfac : ∀ m : ℕ, 3 ≤ m → m ≤ k + 4 →
    (4 / 5 : ℚ) + (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ k ≤ factors m ∧ factors m < 1

/-- Pell transition data from antidiagonal level `k + 4` to `k + 5`. -/
structure StepTrans (k : ℕ) (st : StepState k) where
  /-- Prime-sum Pell modulus `r ^ 2 + s ^ 2`. -/
  p : ℕ
  /-- Larger Gaussian-integer component for the Pell step. -/
  r : ℕ
  /-- Smaller Gaussian-integer component for the Pell step. -/
  s : ℕ
  /-- Target denominator parameter `p * (u ^ 2 + v ^ 2) + c` for row `1` updates. -/
  T : ℕ
  /-- Numerator `bFull (k + 5) 1 = 2 * st.u + 1`. -/
  c : ℕ
  hc_def : c = 2 * st.u + 1
  hs_pos : 0 < s
  hsr : s < r
  h2rs : 2 * r * s < r ^ 2 - s ^ 2
  hp_eq : p = r ^ 2 + s ^ 2
  hT_def : T = p * (st.u ^ 2 + st.v ^ 2) + c
  hpell : 2 * ((st.u : ℤ) * (-((c : ℤ) * ((r : ℤ) ^ 2 - (s : ℤ) ^ 2))) +
    (st.v : ℤ) * (2 * (c : ℤ) * (r : ℤ) * (s : ℤ))) + (c : ℤ) ^ 2 = (c : ℤ) * (p : ℤ)
  hprev_le : st.prevNormBound ≤ st.Q * p
  hElim_le : 2 ^ ((8 * (k + 6)) ^ (k + 6) * (k + 6).factorial) ≤ st.Q * p
  hCprod_le : 2 ^ (2 ^ (max 25 (max
    ((3 * st.Q) ^ (k + 3) * ∏ m ∈ Finset.Icc 3 (k + 4), (st.factors m).den)
    (3 * c + (k + 4))))) ≤ st.Q * p
  hp_small : 2 ^ (k + 24) * c * 400 ≤ p
  hT_ge : 2 ^ (k + 24) * 400 ≤ T - (k + 4)
  /-- Updated antidiagonal state at level `k + 1`. -/
  next : StepState (k + 1)

private def initStepState : StepState 0 where
  Q := 200
  u := 99
  v := 101
  factors := fun m ↦ if m = 3 then 989 / 1000 else if m = 4 then 99 / 100 else 0
  prevNormBound := 200
  hQ_ge := le_rfl
  hprev_ge := le_rfl
  hu_lo := by norm_num
  hu_hi := by norm_num
  hv_lo := by norm_num
  hv_hi := by norm_num
  hc_gt := by omega
  hfac := by
    intro m hm3 hm4
    have : m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl <;> norm_num

/-- Next numerator `c` in row 1/2 at step `k`. -/
def nextC {k : ℕ} (st : StepState k) : ℕ := 2 * st.u + 1

/-- Next telescoping denominator `T` at step `k`. -/
def nextT {k : ℕ} (st : StepState k) (p : ℕ) : ℕ :=
  p * (st.u ^ 2 + st.v ^ 2) + nextC st

/-- Updated middle-row partial-sum factor `factors m = 1 + rowPartialSum m (k + 5 - m)` after
step `k`. -/
def nextFactors {k : ℕ} (st : StepState k) (T : ℕ) (m : ℕ) : ℚ :=
  if m ≤ k + 4 then st.factors m * ((T - m + 2 : ℚ) / (T - m + 3 : ℚ))
  else if m = k + 5 then 1 - ((nextC st - (k + 4) + 2 : ℚ) / (T - (k + 4) + 2 : ℚ))
  else 0

private lemma stepState_u_ge98 {k : ℕ} (st : StepState k) : 98 ≤ st.u := by
  have hQ1 : 1 ≤ st.Q := (by decide : 1 ≤ 200).trans st.hQ_ge
  have hQ_pos : (0 : ℚ) < st.Q := Nat.cast_pos.mpr hQ1
  have h1 : (98 / 200 : ℚ) ≤ (st.u : ℚ) / (st.Q : ℚ) := by
    have : (0 : ℚ) ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ k := by positivity
    linarith [st.hu_lo]
  rw [le_div_iff₀ hQ_pos] at h1
  have hQ200 : (200 : ℚ) ≤ st.Q := by exact_mod_cast st.hQ_ge
  have h2 : (98 : ℚ) ≤ (st.u : ℚ) :=
    calc (98 : ℚ) = (98 / 200 : ℚ) * 200 := by norm_num
      _ ≤ (98 / 200 : ℚ) * st.Q := mul_le_mul_of_nonneg_left hQ200 (by norm_num)
      _ ≤ st.u := h1
  exact_mod_cast h2

private lemma stepState_v_ge101 {k : ℕ} (st : StepState k) : 101 ≤ st.v := by
  have hQ1 : 1 ≤ st.Q := (by decide : 1 ≤ 200).trans st.hQ_ge
  have hQ_pos : (0 : ℚ) < st.Q := Nat.cast_pos.mpr hQ1
  have h1 : (101 / 200 : ℚ) ≤ (st.v : ℚ) / (st.Q : ℚ) := st.hv_lo
  rw [le_div_iff₀ hQ_pos] at h1
  have hQ200 : (200 : ℚ) ≤ st.Q := by exact_mod_cast st.hQ_ge
  have h2 : (101 : ℚ) ≤ (st.v : ℚ) :=
    calc (101 : ℚ) = (101 / 200 : ℚ) * 200 := by norm_num
      _ ≤ (101 / 200 : ℚ) * st.Q := mul_le_mul_of_nonneg_left hQ200 (by norm_num)
      _ ≤ st.v := h1
  exact_mod_cast h2

private lemma nextFactors_bounds {k : ℕ} (st : StepState k) (p : ℕ)
    (hk4_le_p : k + 4 ≤ p) (hT_big : 10000 * p ≤ nextT st p)
    (hT_ge : 2 ^ (k + 24) * 400 ≤ nextT st p - (k + 4))
    (hc_lt_p : nextC st < p) :
    ∀ m : ℕ, 3 ≤ m → m ≤ k + 1 + 4 →
      (4 / 5 : ℚ) + (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) ≤ nextFactors st (nextT st p) m ∧
        nextFactors st (nextT st p) m < 1 := by
  intro m hm3 hm5
  set c := nextC st
  set T := nextT st p
  have hTk : k + 4 ≤ T := hk4_le_p.trans
    ((Nat.le_mul_of_pos_left p (by decide : 1 ≤ 10000)).trans hT_big)
  have h2_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 24) * 400 := by positivity
  by_cases hm4 : m ≤ k + 4
  · have hfm := st.hfac m hm3 hm4
    have hden_ge : (2 : ℚ) ^ (k + 24) * 400 ≤ (T : ℚ) - (m : ℚ) + 3 := by
      have h1 : (2 ^ (k + 24) * 400 : ℚ) ≤ ((T - (k + 4) : ℕ) : ℚ) := by exact_mod_cast hT_ge
      rw [Nat.cast_sub hTk] at h1
      have hmQ : (m : ℚ) ≤ (k : ℚ) + 4 := by exact_mod_cast hm4
      push_cast at h1 ⊢
      linarith
    have hden_pos : (0 : ℚ) < (T : ℚ) - (m : ℚ) + 3 := h2_pos.trans_le hden_ge
    have hinv_le : 1 / ((T : ℚ) - (m : ℚ) + 3) ≤ (1 / 20 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by
      have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ (k + 24) :=
        pow_le_pow_right₀ one_le_two (by omega)
      rw [one_div_pow]
      have h2 : 20 * (2 : ℚ) ^ (k + 1) ≤ (T : ℚ) - (m : ℚ) + 3 :=
        (by linarith [hpow] : 20 * (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ (k + 24) * 400).trans hden_ge
      calc 1 / ((T : ℚ) - (m : ℚ) + 3) ≤ 1 / (20 * (2 : ℚ) ^ (k + 1)) :=
            one_div_le_one_div_of_le (by positivity) h2
        _ = (1 / 20 : ℚ) * (1 / (2 : ℚ) ^ (k + 1)) := by ring
    have hrat_eq : ((T : ℚ) - (m : ℚ) + 2) / ((T : ℚ) - (m : ℚ) + 3) =
        1 - 1 / ((T : ℚ) - (m : ℚ) + 3) := by
      field_simp [hden_pos.ne']; ring
    have hfm_eq : nextFactors st T m = st.factors m * (1 - 1 / ((T : ℚ) - (m : ℚ) + 3)) := by
      simp only [nextFactors, hm4, ↓reduceIte, hrat_eq]
    rw [hfm_eq]
    have hfac_pos : 0 < st.factors m := by
      have : (0 : ℚ) ≤ (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ k := by positivity
      linarith [hfm.1]
    have h1_sub_lt : 1 - 1 / ((T : ℚ) - (m : ℚ) + 3) < 1 := by
      have : 0 < 1 / ((T : ℚ) - (m : ℚ) + 3) := by positivity
      linarith
    constructor
    · have hprod_ge : st.factors m * (1 - 1 / ((T : ℚ) - (m : ℚ) + 3)) ≥
          st.factors m - 1 / ((T : ℚ) - (m : ℚ) + 3) := by
        have : st.factors m * (1 / ((T : ℚ) - (m : ℚ) + 3)) ≤
            1 * (1 / ((T : ℚ) - (m : ℚ) + 3)) :=
          mul_le_mul_of_nonneg_right hfm.2.le (by positivity)
        linarith
      have hpow : (1 / 2 : ℚ) ^ k = 2 * (1 / 2 : ℚ) ^ (k + 1) := by rw [pow_succ']; ring
      linarith [hfm.1]
    · exact (mul_le_mul_of_nonneg_left h1_sub_lt.le hfac_pos.le).trans_lt (by linarith [hfm.2])
  · have hm_eq : m = k + 5 := by omega
    subst hm_eq
    have hfm_eq : nextFactors st T (k + 5) =
        1 - ((c : ℚ) - ((k : ℚ) + 4) + 2) / ((T : ℚ) - ((k : ℚ) + 4) + 2) := by
      simp only [nextFactors, show ¬(k + 5 ≤ k + 4) by omega, ↓reduceIte, c]
    rw [hfm_eq]
    have hnum_pos : 0 < (c : ℚ) - ((k : ℚ) + 4) + 2 := by
      have : (k : ℚ) + 4 < c := by exact_mod_cast st.hc_gt
      linarith
    have hden_ge : (2 : ℚ) ^ (k + 24) * 400 ≤ (T : ℚ) - ((k : ℚ) + 4) + 2 := by
      have h1 : (2 ^ (k + 24) * 400 : ℚ) ≤ ((T - (k + 4) : ℕ) : ℚ) := by exact_mod_cast hT_ge
      rw [Nat.cast_sub hTk] at h1
      push_cast at h1; linarith
    have hden_pos : 0 < (T : ℚ) - ((k : ℚ) + 4) + 2 := h2_pos.trans_le hden_ge
    have hrat_le : ((c : ℚ) - ((k : ℚ) + 4) + 2) / ((T : ℚ) - ((k : ℚ) + 4) + 2) ≤ 1 / 10 := by
      have hnum_le : (c : ℚ) - ((k : ℚ) + 4) + 2 ≤ c := by
        have : (4 : ℚ) ≤ (k : ℚ) + 4 := by linarith [show (0 : ℚ) ≤ k from Nat.cast_nonneg k]
        linarith
      have h10000c : 10000 * c ≤ T := (Nat.mul_le_mul_left 10000 hc_lt_p.le).trans hT_big
      have hT_big2 : (10 : ℚ) * c ≤ (T : ℚ) - ((k : ℚ) + 4) + 2 := by
        have h1 : (10000 : ℚ) * c ≤ T := by exact_mod_cast h10000c
        have hk4_le : (k : ℚ) + 4 < c := by exact_mod_cast st.hc_gt
        linarith
      rw [div_le_iff₀ hden_pos]
      linarith
    have hpow_le : (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) ≤ 1 / 10 := by
      have h1 : (1 / 2 : ℚ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    constructor
    · linarith
    · have : 0 < ((c : ℚ) - ((k : ℚ) + 4) + 2) / ((T : ℚ) - ((k : ℚ) + 4) + 2) :=
        div_pos hnum_pos hden_pos
      linarith

private lemma buildNextStepT_ge (k : ℕ) (st : StepState k) (p : ℕ)
    (hp_small : 2 ^ (k + 24) * nextC st * 400 ≤ p) :
    2 ^ (k + 24) * 400 ≤ nextT st p - (k + 4) := by
  have hu_ge98 : 98 ≤ st.u := stepState_u_ge98 st
  have hv_ge101 : 101 ≤ st.v := stepState_v_ge101 st
  have hp_ge_400 : 2 ^ (k + 24) * 400 ≤ p :=
    (Nat.mul_le_mul_right 400 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans hp_small
  have hT_big : 10000 * p ≤ nextT st p := by
    have huv : 10000 ≤ st.u ^ 2 + st.v ^ 2 :=
      calc 10000 ≤ 98 ^ 2 + 101 ^ 2 := by decide
        _ ≤ st.u ^ 2 + st.v ^ 2 :=
            Nat.add_le_add (Nat.pow_le_pow_left hu_ge98 2) (Nat.pow_le_pow_left hv_ge101 2)
    calc 10000 * p ≤ (st.u ^ 2 + st.v ^ 2) * p := Nat.mul_le_mul_right p huv
      _ = p * (st.u ^ 2 + st.v ^ 2) := mul_comm _ p
      _ ≤ nextT st p := Nat.le_add_right _ _
  have hk4_le_p : k + 4 ≤ p := by
    have hlt : k + 4 < 2 ^ (k + 4) := Nat.lt_two_pow_self
    have hpow : 2 ^ (k + 4) ≤ 2 ^ (k + 24) := Nat.pow_le_pow_right zero_lt_two (by omega)
    exact (hlt.le.trans (hpow.trans (Nat.le_mul_of_pos_right _ (by decide)))).trans hp_ge_400
  exact Nat.le_sub_of_add_le (Nat.add_le_add hp_ge_400 hk4_le_p |>.trans (by
    calc p + p = 2 * p := by ring
      _ ≤ 10000 * p := Nat.mul_le_mul_right p (by decide)
      _ ≤ nextT st p := hT_big))

private noncomputable def buildNextStepState (k : ℕ) (st : StepState k)
    (p r s : ℕ) (hs_pos : 0 < s) (hsr : s < r) (hp_eq : p = r ^ 2 + s ^ 2)
    (hp_small : 2 ^ (k + 24) * nextC st * 400 ≤ p) : StepState (k + 1) :=
  have hQ1 : 1 ≤ st.Q := (by decide : 1 ≤ 200).trans st.hQ_ge
  have hQ_pos : (0 : ℚ) < st.Q := Nat.cast_pos.mpr hQ1
  have hu_ge98 : 98 ≤ st.u := stepState_u_ge98 st
  have hv_ge101 : 101 ≤ st.v := stepState_v_ge101 st
  have hp_ge_400 : 2 ^ (k + 24) * 400 ≤ p :=
    (Nat.mul_le_mul_right 400 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans hp_small
  have hT_big : 10000 * p ≤ nextT st p := by
    have huv : 10000 ≤ st.u ^ 2 + st.v ^ 2 :=
      calc 10000 ≤ 98 ^ 2 + 101 ^ 2 := by decide
        _ ≤ st.u ^ 2 + st.v ^ 2 :=
            Nat.add_le_add (Nat.pow_le_pow_left hu_ge98 2) (Nat.pow_le_pow_left hv_ge101 2)
    calc 10000 * p ≤ (st.u ^ 2 + st.v ^ 2) * p := Nat.mul_le_mul_right p huv
      _ = p * (st.u ^ 2 + st.v ^ 2) := mul_comm _ p
      _ ≤ nextT st p := Nat.le_add_right _ _
  have hk4_le_p : k + 4 ≤ p := by
    have hlt : k + 4 < 2 ^ (k + 4) := Nat.lt_two_pow_self
    have hpow : 2 ^ (k + 4) ≤ 2 ^ (k + 24) := Nat.pow_le_pow_right zero_lt_two (by omega)
    exact (hlt.le.trans (hpow.trans (Nat.le_mul_of_pos_right _ (by decide)))).trans hp_ge_400
  have hT_ge : 2 ^ (k + 24) * 400 ≤ nextT st p - (k + 4) := buildNextStepT_ge k st p hp_small
  have hp_pos : 1 ≤ p :=
    ((by decide : 1 ≤ 400).trans
      (Nat.le_mul_of_pos_left 400 (Nat.one_le_pow _ _ zero_lt_two))).trans hp_ge_400
  have hc_lt_p_nat : nextC st < p := by
    have h2p : 2 ≤ 2 ^ (k + 24) := (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right zero_lt_two (by omega))
    exact lt_of_lt_of_le (by
      dsimp only [nextC]
      calc 2 * st.u + 1 < 2 * (2 * st.u + 1) * 400 := by omega
        _ ≤ 2 ^ (k + 24) * (2 * st.u + 1) * 400 :=
            Nat.mul_le_mul_right 400 (Nat.mul_le_mul_right _ h2p)) hp_small
  have hc_lt_p : nextC st * (r ^ 2 - s ^ 2) < p ^ 2 * st.u := by
    have hrs_le : r ^ 2 - s ^ 2 ≤ p := (Nat.sub_le (r ^ 2) (s ^ 2)).trans
      (hp_eq ▸ Nat.le_add_right (r ^ 2) (s ^ 2))
    have h1 : nextC st * (r ^ 2 - s ^ 2) ≤ nextC st * p := Nat.mul_le_mul_left _ hrs_le
    have h2 : nextC st < p * st.u := hc_lt_p_nat.trans_le (Nat.le_mul_of_pos_right p (by omega))
    have h3 : nextC st * p < p * st.u * p := Nat.mul_lt_mul_of_pos_right h2 hp_pos
    exact h1.trans_lt (h3.trans_eq (by ring))
  let Q' : ℕ := st.Q * p ^ 2
  let u' : ℕ := p ^ 2 * st.u - nextC st * (r ^ 2 - s ^ 2)
  let v' : ℕ := p ^ 2 * st.v + 2 * nextC st * r * s
  have hQ'_ge : 200 ≤ Q' :=
    st.hQ_ge.trans (Nat.le_mul_of_pos_right st.Q (Nat.one_le_pow 2 p hp_pos))
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
  have hQ'_eq : (Q' : ℚ) = (st.Q : ℚ) * (p : ℚ) ^ 2 := by dsimp only [Q']; push_cast; rfl
  have hu'_eq : (u' : ℚ) =
      (p : ℚ) ^ 2 * (st.u : ℚ) - (nextC st : ℚ) * ((r ^ 2 - s ^ 2 : ℕ) : ℚ) := by
    dsimp only [u']
    rw [Nat.cast_sub hc_lt_p.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  have hv'_eq : (v' : ℚ) =
      (p : ℚ) ^ 2 * (st.v : ℚ) + 2 * (nextC st : ℚ) * (r : ℚ) * (s : ℚ) := by
    dsimp only [v']; push_cast; ring
  have hcp_le : (nextC st : ℚ) / ((st.Q : ℚ) * (p : ℚ)) ≤
      (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by
    have h1 : (2 : ℚ) ^ (k + 24) * (nextC st : ℚ) * 400 ≤ (p : ℚ) := by exact_mod_cast hp_small
    have hQ200 : (200 : ℚ) ≤ st.Q := by exact_mod_cast st.hQ_ge
    have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ (k + 24) :=
      pow_le_pow_right₀ one_le_two (by omega)
    rw [div_le_iff₀ (by positivity)]
    have h2 : (nextC st : ℚ) ≤ (p : ℚ) / (400 * (2 : ℚ) ^ (k + 24)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (nextC st : ℚ) ≤ (p : ℚ) / (400 * (2 : ℚ) ^ (k + 24)) := h2
      _ ≤ (p : ℚ) / (400 * (2 : ℚ) ^ (k + 1)) := by gcongr
      _ ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) * ((st.Q : ℚ) * (p : ℚ)) := by
          rw [one_div_pow, show (1 / 200 : ℚ) * (1 / (2 : ℚ) ^ (k + 1)) * ((st.Q : ℚ) * (p : ℚ)) =
            (p : ℚ) * ((st.Q : ℚ) / 200) / (2 : ℚ) ^ (k + 1) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : (1 : ℚ) ≤ ((st.Q : ℚ) / 200) * 400 := by linarith
          calc (p : ℚ) * (2 : ℚ) ^ (k + 1)
              = (p : ℚ) * (2 : ℚ) ^ (k + 1) * 1 := (mul_one _).symm
            _ ≤ (p : ℚ) * (2 : ℚ) ^ (k + 1) * (((st.Q : ℚ) / 200) * 400) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = (p : ℚ) * ((st.Q : ℚ) / 200) * (400 * (2 : ℚ) ^ (k + 1)) := by ring
  have hstep_u_pos : 0 <
      (nextC st : ℚ) * ((r ^ 2 - s ^ 2 : ℕ) : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) := by
    have hrs_pos : 0 < r ^ 2 - s ^ 2 :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hsr two_ne_zero)
    have hc_pos : 0 < nextC st := Nat.succ_pos _
    positivity
  have hstep_u_le :
      (nextC st : ℚ) * ((r ^ 2 - s ^ 2 : ℕ) : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) ≤
        (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by
    have hrs_le : ((r ^ 2 - s ^ 2 : ℕ) : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast (Nat.sub_le (r ^ 2) (s ^ 2)).trans (hp_eq ▸ Nat.le_add_right _ _)
    calc (nextC st : ℚ) * ((r ^ 2 - s ^ 2 : ℕ) : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2)
        ≤ (nextC st : ℚ) * (p : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) := by gcongr
      _ = (nextC st : ℚ) / ((st.Q : ℚ) * (p : ℚ)) := by field_simp [hpQ.ne', hQ_pos.ne']
      _ ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := hcp_le
  have hstep_v_pos : 0 < 2 * (nextC st : ℚ) * (r : ℚ) * (s : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) := by
    have hr1 : 1 ≤ r := by omega
    have hc_pos : 0 < nextC st := Nat.succ_pos _
    positivity
  have hstep_v_le : 2 * (nextC st : ℚ) * (r : ℚ) * (s : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) ≤
      (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by
    have h2rs_le : 2 * (r : ℚ) * (s : ℚ) ≤ (p : ℚ) := by
      have hpQ_eq : (p : ℚ) = (r : ℚ) ^ 2 + (s : ℚ) ^ 2 := by exact_mod_cast hp_eq
      nlinarith [sq_nonneg ((r : ℚ) - s)]
    calc 2 * (nextC st : ℚ) * (r : ℚ) * (s : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2)
        = (nextC st : ℚ) * (2 * (r : ℚ) * (s : ℚ)) / ((st.Q : ℚ) * (p : ℚ) ^ 2) := by ring
      _ ≤ (nextC st : ℚ) * (p : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) := by gcongr
      _ = (nextC st : ℚ) / ((st.Q : ℚ) * (p : ℚ)) := by field_simp [hpQ.ne', hQ_pos.ne']
      _ ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := hcp_le
  have hu'_div : (u' : ℚ) / (Q' : ℚ) = (st.u : ℚ) / (st.Q : ℚ) -
      (nextC st : ℚ) * ((r ^ 2 - s ^ 2 : ℕ) : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) := by
    rw [hu'_eq, hQ'_eq]; field_simp [hQ_pos.ne', hpQ.ne']
  have hv'_div : (v' : ℚ) / (Q' : ℚ) = (st.v : ℚ) / (st.Q : ℚ) +
      2 * (nextC st : ℚ) * (r : ℚ) * (s : ℚ) / ((st.Q : ℚ) * (p : ℚ) ^ 2) := by
    rw [hv'_eq, hQ'_eq]; field_simp [hQ_pos.ne', hpQ.ne']
  have hu'_lo : (98 / 200 : ℚ) + (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) ≤ (u' : ℚ) / (Q' : ℚ) := by
    have hpow : (1 / 2 : ℚ) ^ k = 2 * (1 / 2 : ℚ) ^ (k + 1) := by rw [pow_succ']; ring
    linarith [st.hu_lo]
  have hu'_hi : (u' : ℚ) / (Q' : ℚ) ≤ 99 / 200 := by linarith [st.hu_hi]
  have hv'_lo : (101 / 200 : ℚ) ≤ (v' : ℚ) / (Q' : ℚ) := by linarith [st.hv_lo]
  have hv'_hi : (v' : ℚ) / (Q' : ℚ) ≤ (102 / 200 : ℚ) - (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by
    have hpow : (1 / 2 : ℚ) ^ k = 2 * (1 / 2 : ℚ) ^ (k + 1) := by rw [pow_succ']; ring
    linarith [st.hv_hi]
  have hc'_gt : k + 1 + 4 < 2 * u' + 1 := by
    have h1 : (98 / 200 : ℚ) ≤ (u' : ℚ) / (Q' : ℚ) := by
      have : (0 : ℚ) ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by positivity
      linarith
    have hQ'_big : 2 ^ (k + 24) * 400 ≤ Q' :=
      hp_ge_400.trans ((Nat.le_mul_of_pos_right p hp_pos).trans_eq (by ring) |>.trans
        (Nat.le_mul_of_pos_left (p ^ 2) hQ1))
    have hk5_le : 200 * (k + 5) ≤ Q' := by
      have hlt : k + 5 < 2 ^ (k + 5) := Nat.lt_two_pow_self
      have hpow : 2 ^ (k + 5) ≤ 2 ^ (k + 24) := Nat.pow_le_pow_right zero_lt_two (by omega)
      calc 200 * (k + 5) ≤ 400 * (k + 5) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 400 * 2 ^ (k + 5) := Nat.mul_le_mul_left 400 hlt.le
        _ ≤ 400 * 2 ^ (k + 24) := Nat.mul_le_mul_left 400 hpow
        _ = 2 ^ (k + 24) * 400 := mul_comm _ _
        _ ≤ Q' := hQ'_big
    have hu'_ge : 98 * (k + 5) ≤ u' := by
      have hQ'pos : (0 : ℚ) < Q' := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 200) hQ'_ge)
      rw [le_div_iff₀ hQ'pos] at h1
      have hk5Q : (200 : ℚ) * ((k : ℚ) + 5) ≤ Q' := by exact_mod_cast hk5_le
      have : (98 : ℚ) * ((k : ℚ) + 5) ≤ u' :=
        calc (98 : ℚ) * ((k : ℚ) + 5)
            = (98 / 200 : ℚ) * (200 * ((k : ℚ) + 5)) := by ring
          _ ≤ (98 / 200 : ℚ) * Q' := mul_le_mul_of_nonneg_left hk5Q (by norm_num)
          _ ≤ u' := h1
      exact_mod_cast this
    exact lt_of_lt_of_le (by omega : k + 1 + 4 < 98 * (k + 5))
      ((Nat.le_mul_of_pos_left u' (by decide : 1 ≤ 2) |>.trans' hu'_ge).trans (Nat.le_succ _))
  { Q := Q'
    u := u'
    v := v'
    factors := nextFactors st (nextT st p)
    prevNormBound := st.Q * p
    hQ_ge := hQ'_ge
    hprev_ge := st.hQ_ge.trans (Nat.le_mul_of_pos_right st.Q hp_pos)
    hu_lo := hu'_lo
    hu_hi := hu'_hi
    hv_lo := hv'_lo
    hv_hi := hv'_hi
    hc_gt := hc'_gt
    hfac := nextFactors_bounds st p hk4_le_p hT_big hT_ge hc_lt_p_nat }

private noncomputable def buildNextStepTrans (k : ℕ) (st : StepState k)
    (p r s : ℕ) (hs_pos : 0 < s) (hsr : s < r) (h2rs : 2 * r * s < r ^ 2 - s ^ 2)
    (hp_eq : p = r ^ 2 + s ^ 2)
    (hprev_le : st.prevNormBound ≤ st.Q * p)
    (hElim_le : 2 ^ ((8 * (k + 6)) ^ (k + 6) * (k + 6).factorial) ≤ st.Q * p)
    (hCprod_le : 2 ^ (2 ^ (max 25 (max
      ((3 * st.Q) ^ (k + 3) * ∏ m ∈ Finset.Icc 3 (k + 4), (st.factors m).den)
      (3 * (2 * st.u + 1) + (k + 4))))) ≤ st.Q * p)
    (hp_small : 2 ^ (k + 24) * (2 * st.u + 1) * 400 ≤ p)
    (hpell : 2 * ((st.u : ℤ) * (-((2 * (st.u : ℤ) + 1) * ((r : ℤ) ^ 2 - (s : ℤ) ^ 2))) +
      (st.v : ℤ) * (2 * (2 * (st.u : ℤ) + 1) * (r : ℤ) * (s : ℤ))) +
      (2 * (st.u : ℤ) + 1) ^ 2 = (2 * (st.u : ℤ) + 1) * (p : ℤ)) :
    StepTrans k st :=
  { p := p
    r := r
    s := s
    T := nextT st p
    c := nextC st
    hc_def := rfl
    hs_pos := hs_pos
    hsr := hsr
    h2rs := h2rs
    hp_eq := hp_eq
    hT_def := rfl
    hpell := hpell
    hprev_le := hprev_le
    hElim_le := hElim_le
    hCprod_le := hCprod_le
    hp_small := hp_small
    hT_ge := buildNextStepT_ge k st p hp_small
    next := buildNextStepState k st p r s hs_pos hsr hp_eq hp_small }

private noncomputable def nextStepTrans (k : ℕ) (st : StepState k) : StepTrans k st := by
  have hQ1 : 1 ≤ st.Q := (by decide : 1 ≤ 200).trans st.hQ_ge
  have hQ_pos : (0 : ℚ) < st.Q := Nat.cast_pos.mpr hQ1
  have hu_ge98 : 98 ≤ st.u := stepState_u_ge98 st
  have hv_gt_u : st.u + 1 ≤ st.v := by
    have h1 : (st.u : ℚ) ≤ (99 / 200 : ℚ) * st.Q := (div_le_iff₀ hQ_pos).mp st.hu_hi
    have h2 : (101 / 200 : ℚ) * st.Q ≤ st.v := (le_div_iff₀ hQ_pos).mp st.hv_lo
    have hQ200 : (200 : ℚ) ≤ st.Q := by exact_mod_cast st.hQ_ge
    exact_mod_cast (by linarith : (st.u : ℚ) + 1 ≤ st.v)
  let c : ℕ := 2 * st.u + 1
  let C_prod : ℕ := (3 * st.Q) ^ (k + 3) * ∏ m ∈ Finset.Icc 3 (k + 4), (st.factors m).den
  let C_sum : ℕ := 3 * c + (k + 4)
  let e_idx : ℕ := max 25 (max C_prod C_sum)
  let E_lim : ℕ := (8 * (k + 6)) ^ (k + 6) * (k + 6).factorial
  let B : ℕ := max st.prevNormBound (max (2 ^ E_lim) (max (2 ^ (2 ^ e_idx))
    (2 ^ (k + 24) * c * 400)))
  have hex := exists_pell_step st.u st.v B (by omega) hv_gt_u
  let p : ℕ := Classical.choose hex
  have hp_spec := Classical.choose_spec hex
  let r : ℕ := Classical.choose hp_spec
  have hr_spec := Classical.choose_spec hp_spec
  let s : ℕ := Classical.choose hr_spec
  obtain ⟨hs_pos, hsr, h2rs, hp_eq, hBp, hpell⟩ := Classical.choose_spec hr_spec
  have hprev_le : st.prevNormBound ≤ st.Q * p :=
    ((le_max_left _ _).trans hBp).trans (Nat.le_mul_of_pos_left p hQ1)
  have hElim_le : 2 ^ E_lim ≤ st.Q * p :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hBp).trans (Nat.le_mul_of_pos_left p hQ1)
  have hCprod_le : 2 ^ (2 ^ e_idx) ≤ st.Q * p :=
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBp).trans
      (Nat.le_mul_of_pos_left p hQ1)
  have hp_small : 2 ^ (k + 24) * c * 400 ≤ p :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBp
  exact buildNextStepTrans k st p r s hs_pos hsr h2rs hp_eq hprev_le hElim_le hCprod_le
    hp_small hpell

/-- Recursive sequence of antidiagonal states starting at `k = 0` (`N = 4`). -/
noncomputable def stepState : (k : ℕ) → StepState k
  | 0 => initStepState
  | k + 1 => (nextStepTrans k (stepState k)).next

/-- Recursive sequence of Pell transitions starting at `k = 0`. -/
noncomputable def stepTrans (k : ℕ) : StepTrans k (stepState k) :=
  nextStepTrans k (stepState k)

lemma stepState_succ (k : ℕ) : stepState (k + 1) = (stepTrans k).next := by rfl

lemma stepState_0_Q : (stepState 0).Q = 200 := by rfl
lemma stepState_0_u : (stepState 0).u = 99 := by rfl
lemma stepState_0_v : (stepState 0).v = 101 := by rfl
lemma stepState_0_factors_3 : (stepState 0).factors 3 = 989 / 1000 := by rfl
lemma stepState_0_factors_4 : (stepState 0).factors 4 = 99 / 100 := by rfl

lemma stepState_succ_Q (k : ℕ) :
    (stepState (k + 1)).Q = (stepState k).Q * (stepTrans k).p ^ 2 := by rfl

lemma stepState_succ_u (k : ℕ) :
    (stepState (k + 1)).u =
      (stepTrans k).p ^ 2 * (stepState k).u -
        (stepTrans k).c * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) := by rfl

lemma stepState_succ_v (k : ℕ) :
    (stepState (k + 1)).v =
      (stepTrans k).p ^ 2 * (stepState k).v +
        2 * (stepTrans k).c * (stepTrans k).r * (stepTrans k).s := by rfl

lemma stepState_succ_factors (k m : ℕ) :
    (stepState (k + 1)).factors m = nextFactors (stepState k) (stepTrans k).T m := by rfl

lemma stepState_succ_prevNormBound (k : ℕ) :
    (stepState (k + 1)).prevNormBound = (stepState k).Q * (stepTrans k).p := by rfl

lemma nextFactors_le {k : ℕ} {st : StepState k} {T m : ℕ} (hm : m ≤ k + 4) :
    nextFactors st T m = st.factors m * ((T - m + 2 : ℚ) / (T - m + 3 : ℚ)) := by
  simp only [nextFactors, hm, ↓reduceIte]

lemma nextFactors_succ {k : ℕ} {st : StepState k} {T : ℕ} :
    nextFactors st T (k + 5) = 1 - ((nextC st - (k + 4) + 2 : ℚ) / (T - (k + 4) + 2 : ℚ)) := by
  simp only [nextFactors, show ¬(k + 5 ≤ k + 4) by omega, ↓reduceIte]

lemma nextC_eq_c (k : ℕ) : nextC (stepState k) = (stepTrans k).c :=
  ((stepTrans k).hc_def).symm

lemma stepState_succ_u_sub (k : ℕ) :
    (stepTrans k).c * ((stepTrans k).r ^ 2 - (stepTrans k).s ^ 2) <
      (stepTrans k).p ^ 2 * (stepState k).u := by
  set st := stepState k
  set tr := stepTrans k
  have hu_ge98 : 98 ≤ st.u := stepState_u_ge98 st
  have hgt : k + 4 < tr.c := by rw [tr.hc_def]; exact st.hc_gt
  have hc : 1 ≤ tr.c := (by omega : 1 ≤ k + 4).trans hgt.le
  have h1 : 1 ≤ 2 ^ (k + 24) * tr.c * 400 :=
    Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ zero_lt_two) hc) (by decide)
  have hp_pos : 1 ≤ tr.p := h1.trans (by simpa only [← tr.hc_def] using tr.hp_small)
  have h2p : 2 ≤ 2 ^ (k + 24) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right zero_lt_two (by omega))
  have hc_lt_p_nat : tr.c < tr.p := by
    refine lt_of_lt_of_le ?_ (by simpa only [← tr.hc_def] using tr.hp_small)
    calc tr.c < 2 * tr.c * 400 := by omega
      _ ≤ 2 ^ (k + 24) * tr.c * 400 := Nat.mul_le_mul_right 400 (Nat.mul_le_mul_right tr.c h2p)
  have hrs_le : tr.r ^ 2 - tr.s ^ 2 ≤ tr.p :=
    (Nat.sub_le (tr.r ^ 2) (tr.s ^ 2)).trans (tr.hp_eq ▸ Nat.le_add_right _ _)
  have h_le : tr.c * (tr.r ^ 2 - tr.s ^ 2) ≤ tr.c * tr.p := Nat.mul_le_mul_left _ hrs_le
  have h2 : tr.c < tr.p * st.u := hc_lt_p_nat.trans_le (Nat.le_mul_of_pos_right tr.p (by omega))
  have h3 : tr.c * tr.p < tr.p * st.u * tr.p := Nat.mul_lt_mul_of_pos_right h2 hp_pos
  exact h_le.trans_lt (h3.trans_eq (by ring))

/-- Positive integer numerators `b n m` for the full-hypothesis Item IV counterexample. -/
noncomputable def bFull (n m : ℕ) : ℕ :=
  if m = 1 then
    if n ≤ 4 then 1
    else (stepTrans (n - 5)).c
  else if m = 2 then
    if n ≤ 2 then 1
    else if n = 3 then 103
    else (stepTrans (n - 4)).c
  else if n + m - 1 ≤ 4 then 1
  else if n = 1 then
    (stepTrans (m - 5)).c - (m - 1) + 2
  else
    ((stepState (n + m - 6)).factors m).num.natAbs

/-- Algebraic-integer denominators `α n m ∈ ℤ[i]` for the full-hypothesis Item IV
counterexample. -/
noncomputable def αFull (n m : ℕ) : ℂ :=
  if m = 1 then
    if n ≤ 3 then -((3 : ℂ) * (1 + Complex.I))
    else if n = 4 then -((100 : ℂ) * (1 + Complex.I))
    else
      (let tr := stepTrans (n - 5);
       ((stepState (n - 5)).Q : ℂ) *
         (-(((tr.r ^ 2 - tr.s ^ 2 : ℕ) : ℂ)) - ((2 * tr.r * tr.s : ℕ) : ℂ) * Complex.I))
  else if m = 2 then
    if n ≤ 2 then -((3 : ℂ) * (1 - Complex.I))
    else if n = 3 then -((300 : ℂ) * (1 - Complex.I))
    else
      (let tr := stepTrans (n - 4);
       ((stepState (n - 4)).Q : ℂ) *
         (-(((tr.r ^ 2 - tr.s ^ 2 : ℕ) : ℂ)) + ((2 * tr.r * tr.s : ℕ) : ℂ) * Complex.I))
  else if n + m - 1 ≤ 4 then
    (if m = 3 ∧ n = 1 then -(100 : ℂ)
     else if m = 3 ∧ n = 2 then -(1000 : ℂ)
     else -(100 : ℂ))
  else if n = 1 then
    (let tr := stepTrans (m - 5);
     -(((tr.T - (m - 1) + 2 : ℕ) : ℂ)))
  else
    (let k := n + m - 6;
     let tr := stepTrans k;
     -((((stepState k).factors m).den * (tr.T - m + 3) : ℕ) : ℂ))

/-! ### 3. Basic properties, Gaussian-integer representation, norms, and monotonicity -/

lemma norm_one_add_I_eq_sqrt_two_full : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  have hre : ((1 : ℂ) + Complex.I).re = 1 := by simp
  have him : ((1 : ℂ) + Complex.I).im = 1 := by simp
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  norm_num

lemma norm_one_sub_I_eq_sqrt_two_full : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  have hre : ((1 : ℂ) - Complex.I).re = 1 := by simp
  have him : ((1 : ℂ) - Complex.I).im = -1 := by simp
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  norm_num

lemma stepTrans_c_gt (k : ℕ) : k + 4 < (stepTrans k).c := by
  rw [(stepTrans k).hc_def]
  exact (stepState k).hc_gt

lemma stepTrans_p_pos (k : ℕ) : 1 ≤ (stepTrans k).p := by
  have hc : 1 ≤ (stepTrans k).c := (by omega : 1 ≤ k + 4).trans (stepTrans_c_gt k).le
  have h1 : 1 ≤ 2 ^ (k + 24) * (stepTrans k).c * 400 :=
    Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ zero_lt_two) hc) (by decide)
  exact h1.trans (by simpa only [← (stepTrans k).hc_def] using (stepTrans k).hp_small)

lemma stepTrans_T_sub_ge (k m : ℕ) (hm : m ≤ k + 5) :
    2 ^ (k + 24) * 400 ≤ (stepTrans k).T - m + 3 := by
  have h1 := (stepTrans k).hT_ge
  omega

lemma stepTrans_T_ge (k : ℕ) : k + 5 ≤ (stepTrans k).T := by
  have h1 := (stepTrans k).hT_ge
  have h2 : 400 ≤ 2 ^ (k + 24) * 400 :=
    Nat.le_mul_of_pos_left 400 (Nat.one_le_pow _ _ zero_lt_two)
  omega

lemma bFull_col1_le3 {n : ℕ} (hn : n ≤ 3) : bFull n 1 = 1 := by
  dsimp only [bFull]; simp only [↓reduceIte, show n ≤ 4 by omega]

lemma bFull_col1_4 : bFull 4 1 = 1 := by
  dsimp only [bFull]; simp only [↓reduceIte, le_rfl]

lemma bFull_col1_ge5 {n : ℕ} (hn : 5 ≤ n) : bFull n 1 = (stepTrans (n - 5)).c := by
  dsimp only [bFull]; simp only [↓reduceIte, show ¬(n ≤ 4) by omega]

lemma αFull_col1_le3 {n : ℕ} (hn : n ≤ 3) :
    αFull n 1 = -((3 : ℂ) * (1 + Complex.I)) := by
  dsimp only [αFull]; simp only [↓reduceIte, hn]

lemma αFull_col1_4 : αFull 4 1 = -((100 : ℂ) * (1 + Complex.I)) := by
  dsimp only [αFull]; simp only [↓reduceIte, show ¬(4 ≤ 3) by decide]

lemma αFull_col1_ge5 {n : ℕ} (hn : 5 ≤ n) :
    αFull n 1 = ((stepState (n - 5)).Q : ℂ) *
      (-((((stepTrans (n - 5)).r ^ 2 - (stepTrans (n - 5)).s ^ 2 : ℕ) : ℂ)) -
        ((2 * (stepTrans (n - 5)).r * (stepTrans (n - 5)).s : ℕ) : ℂ) * Complex.I) := by
  dsimp only [αFull]; simp only [↓reduceIte, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega]

lemma bFull_col2_le2 {n : ℕ} (hn : n ≤ 2) : bFull n 2 = 1 := by
  dsimp only [bFull]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hn]

lemma bFull_col2_3 : bFull 3 2 = 103 := by
  dsimp only [bFull]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show ¬(3 ≤ 2) by decide]

lemma bFull_col2_ge4 {n : ℕ} (hn : 4 ≤ n) : bFull n 2 = (stepTrans (n - 4)).c := by
  dsimp only [bFull]
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show ¬(n ≤ 2) by omega, show n ≠ 3 by omega]

lemma αFull_col2_le2 {n : ℕ} (hn : n ≤ 2) :
    αFull n 2 = -((3 : ℂ) * (1 - Complex.I)) := by
  dsimp only [αFull]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hn]

lemma αFull_col2_3 : αFull 3 2 = -((300 : ℂ) * (1 - Complex.I)) := by
  dsimp only [αFull]
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show ¬(3 ≤ 2) by decide]

lemma αFull_col2_ge4 {n : ℕ} (hn : 4 ≤ n) :
    αFull n 2 = ((stepState (n - 4)).Q : ℂ) *
      (-((((stepTrans (n - 4)).r ^ 2 - (stepTrans (n - 4)).s ^ 2 : ℕ) : ℂ)) +
        ((2 * (stepTrans (n - 4)).r * (stepTrans (n - 4)).s : ℕ) : ℂ) * Complex.I) := by
  dsimp only [αFull]
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show ¬(n ≤ 2) by omega, show n ≠ 3 by omega]

lemma bFull_1_3 : bFull 1 3 = 1 := by dsimp only [bFull]; decide
lemma bFull_2_3 : bFull 2 3 = 1 := by dsimp only [bFull]; decide
lemma bFull_1_4 : bFull 1 4 = 1 := by dsimp only [bFull]; decide
lemma αFull_1_3 : αFull 1 3 = -(100 : ℂ) := by dsimp only [αFull]; norm_num
lemma αFull_2_3 : αFull 2 3 = -(1000 : ℂ) := by dsimp only [αFull]; norm_num
lemma αFull_1_4 : αFull 1 4 = -(100 : ℂ) := by dsimp only [αFull]; norm_num

lemma bFull_row_n1 {m : ℕ} (hm : 5 ≤ m) :
    bFull 1 m = (stepTrans (m - 5)).c - (m - 1) + 2 := by
  dsimp only [bFull]
  simp only [show m ≠ 1 by omega, show m ≠ 2 by omega, show ¬(1 + m - 1 ≤ 4) by omega,
    ↓reduceIte]

lemma αFull_row_n1 {m : ℕ} (hm : 5 ≤ m) :
    αFull 1 m = -((((stepTrans (m - 5)).T - (m - 1) + 2 : ℕ) : ℂ)) := by
  dsimp only [αFull]
  simp only [show m ≠ 1 by omega, show m ≠ 2 by omega, show ¬(1 + m - 1 ≤ 4) by omega,
    ↓reduceIte]

lemma bFull_mid {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hnm : 5 ≤ n + m - 1) :
    bFull n m = ((stepState (n + m - 6)).factors m).num.natAbs := by
  dsimp only [bFull]
  simp only [show m ≠ 1 by omega, show m ≠ 2 by omega, show ¬(n + m - 1 ≤ 4) by omega,
    show n ≠ 1 by omega, ↓reduceIte]

lemma αFull_mid {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hnm : 5 ≤ n + m - 1) :
    αFull n m = -((((stepState (n + m - 6)).factors m).den *
      ((stepTrans (n + m - 6)).T - m + 3) : ℕ) : ℂ) := by
  dsimp only [αFull]
  simp only [show m ≠ 1 by omega, show m ≠ 2 by omega, show ¬(n + m - 1 ≤ 4) by omega,
    show n ≠ 1 by omega, ↓reduceIte]

lemma bFull_div_αFull_mid {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hnm : 6 ≤ n + m) :
    (bFull n m : ℂ) / αFull n m =
      -(((stepState (n + m - 6)).factors m : ℚ) : ℂ) /
        (((stepTrans (n + m - 6)).T - m + 3 : ℕ) : ℂ) := by
  have h5 : 5 ≤ n + m - 1 := by omega
  rw [bFull_mid hn hm h5, αFull_mid hn hm h5]
  set k := n + m - 6
  set q := (stepState k).factors m
  have hmk : m ≤ k + 4 := by omega
  have hfac := ((stepState k).hfac m hm hmk).1
  have hpos : (0 : ℚ) < q := by
    have : (0 : ℚ) ≤ (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ k := by positivity
    linarith
  have hnum_nn : 0 ≤ q.num := (Rat.num_pos.mpr hpos).le
  have hnum_eqZ : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
  have hnum_eq : ((q.num.natAbs : ℕ) : ℂ) = (q.num : ℂ) := by
    rw [← Int.cast_natCast, hnum_eqZ]
  have hq_eq : (q : ℂ) = (q.num : ℂ) / (q.den : ℂ) := by
    simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg ((↑) : ℚ → ℂ) (Rat.num_div_den q).symm
  have hden0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hT_ge : 1 ≤ (stepTrans k).T - m + 3 :=
    ((by decide : 1 ≤ 400).trans (Nat.le_mul_of_pos_left 400
      (Nat.one_le_pow _ _ zero_lt_two))).trans (stepTrans_T_sub_ge k m (by omega))
  have hT0 : (((stepTrans k).T - m + 3 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, hnum_eq, hq_eq]
  field_simp [hden0, hT0]

lemma bFull_pos (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 ≤ bFull n m := by
  dsimp only [bFull]
  split_ifs with hm1 hn4 hm2 hn2 hn3 hdiag hn1
  · exact le_rfl
  · rw [(stepTrans (n - 5)).hc_def]; omega
  · exact le_rfl
  · omega
  · rw [(stepTrans (n - 4)).hc_def]; omega
  · exact le_rfl
  · have hlt := stepTrans_c_gt (m - 5)
    omega
  · have hm3 : 3 ≤ m := by omega
    have hmk : m ≤ (n + m - 6) + 4 := by omega
    have hfac := ((stepState (n + m - 6)).hfac m hm3 hmk).1
    have hpos : (0 : ℚ) < (stepState (n + m - 6)).factors m := by
      have : (0 : ℚ) ≤ (1 / 10 : ℚ) * (1 / 2 : ℚ) ^ (n + m - 6) := by positivity
      linarith
    exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hpos.ne')

lemma αFull_gaussian (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ x y : ℤ, αFull n m = (x : ℂ) + (y : ℂ) * Complex.I ∧ (x ≠ 0 ∨ y ≠ 0) := by
  dsimp only [αFull]
  split_ifs with hm1 hn3 hn4 hm2 hn2 hn3' hdiag h31 h32 hn1
  · refine ⟨-3, -3, by push_cast; ring, Or.inl (by decide)⟩
  · refine ⟨-100, -100, by push_cast; ring, Or.inl (by decide)⟩
  · set tr := stepTrans (n - 5)
    set Q := (stepState (n - 5)).Q
    have hQ : 200 ≤ Q := (stepState (n - 5)).hQ_ge
    have hrs : tr.s ^ 2 < tr.r ^ 2 := Nat.pow_lt_pow_left tr.hsr two_ne_zero
    refine ⟨-(Q : ℤ) * ((tr.r ^ 2 - tr.s ^ 2 : ℕ) : ℤ), -(Q : ℤ) * (2 * tr.r * tr.s : ℕ),
      by push_cast; ring, Or.inl ?_⟩
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (by omega : Q ≠ 0)))
      (by exact_mod_cast (Nat.sub_pos_of_lt hrs).ne')
  · refine ⟨-3, 3, by push_cast; ring, Or.inl (by decide)⟩
  · refine ⟨-300, 300, by push_cast; ring, Or.inl (by decide)⟩
  · set tr := stepTrans (n - 4)
    set Q := (stepState (n - 4)).Q
    have hQ : 200 ≤ Q := (stepState (n - 4)).hQ_ge
    have hrs : tr.s ^ 2 < tr.r ^ 2 := Nat.pow_lt_pow_left tr.hsr two_ne_zero
    refine ⟨-(Q : ℤ) * ((tr.r ^ 2 - tr.s ^ 2 : ℕ) : ℤ), (Q : ℤ) * (2 * tr.r * tr.s : ℕ),
      by push_cast; ring, Or.inl ?_⟩
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (by omega : Q ≠ 0)))
      (by exact_mod_cast (Nat.sub_pos_of_lt hrs).ne')
  · exact ⟨-100, 0, by push_cast; ring, Or.inl (by decide)⟩
  · exact ⟨-1000, 0, by push_cast; ring, Or.inl (by decide)⟩
  · exact ⟨-100, 0, by push_cast; ring, Or.inl (by decide)⟩
  · set tr := stepTrans (m - 5)
    have hT := stepTrans_T_ge (m - 5)
    refine ⟨-((tr.T - (m - 1) + 2 : ℕ) : ℤ), 0, by push_cast; ring, Or.inl ?_⟩
    exact neg_ne_zero.mpr (by exact_mod_cast (by omega : tr.T - (m - 1) + 2 ≠ 0))
  · set k := n + m - 6
    set tr := stepTrans k
    have hden : 1 ≤ ((stepState k).factors m).den := ((stepState k).factors m).pos
    have hT : 1 ≤ tr.T - m + 3 :=
      ((by decide : 1 ≤ 400).trans (Nat.le_mul_of_pos_left 400
        (Nat.one_le_pow _ _ zero_lt_two))).trans (stepTrans_T_sub_ge k m (by omega))
    refine ⟨-((((stepState k).factors m).den * (tr.T - m + 3) : ℕ) : ℤ), 0, by push_cast; ring,
      Or.inl ?_⟩
    exact neg_ne_zero.mpr (by exact_mod_cast (Nat.mul_pos hden hT).ne')

lemma αFull_isIntegral (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsIntegral ℤ (αFull n m) := by
  obtain ⟨x, y, hxy, -⟩ := αFull_gaussian n m hn hm
  rw [hxy]
  exact isIntegral_gaussian x y

lemma αFull_ne_zero (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : αFull n m ≠ 0 := by
  obtain ⟨x, y, hxy, hne⟩ := αFull_gaussian n m hn hm
  rw [hxy]
  intro h0
  rcases hne with hx | hy
  · have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at this
    exact hx (by exact_mod_cast this)
  · have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, add_zero, zero_add, Complex.zero_im] at this
    exact hy (by exact_mod_cast this)

lemma αFull_house_eq_norm (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    TauCeti.house (αFull n m) = ‖αFull n m‖ := by
  obtain ⟨x, y, hxy, -⟩ := αFull_gaussian n m hn hm
  rw [hxy, house_gaussian_eq_norm]

private lemma norm_pell_vec {r s p : ℕ} (hsr : s < r) (hp_eq : p = r ^ 2 + s ^ 2) :
    ‖-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I‖ = (p : ℝ) ∧
      ‖-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I‖ = (p : ℝ) := by
  have hs2 : s ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hsr.le 2
  have hcast : ((r ^ 2 - s ^ 2 : ℕ) : ℝ) = (r : ℝ) ^ 2 - (s : ℝ) ^ 2 := by
    rw [Nat.cast_sub hs2, Nat.cast_pow, Nat.cast_pow]
  have hp_cast : (p : ℝ) = (r : ℝ) ^ 2 + (s : ℝ) ^ 2 := by exact_mod_cast hp_eq
  have hsq : (-((r : ℝ) ^ 2 - (s : ℝ) ^ 2)) * (-((r : ℝ) ^ 2 - (s : ℝ) ^ 2)) +
      (-(2 * (r : ℝ) * (s : ℝ))) * (-(2 * (r : ℝ) * (s : ℝ))) = (p : ℝ) ^ 2 := by
    rw [hp_cast]; ring
  have hsq' : (-((r : ℝ) ^ 2 - (s : ℝ) ^ 2)) * (-((r : ℝ) ^ 2 - (s : ℝ) ^ 2)) +
      (2 * (r : ℝ) * (s : ℝ)) * (2 * (r : ℝ) * (s : ℝ)) = (p : ℝ) ^ 2 := by
    rw [hp_cast]; ring
  constructor
  · have hre : (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I).re =
        -((r : ℝ) ^ 2 - (s : ℝ) ^ 2) := by simp [hcast]
    have him : (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) - ((2 * r * s : ℕ) : ℂ) * Complex.I).im =
        -(2 * (r : ℝ) * (s : ℝ)) := by simp
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, hsq, Real.sqrt_sq (Nat.cast_nonneg p)]
  · have hre : (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I).re =
        -((r : ℝ) ^ 2 - (s : ℝ) ^ 2) := by simp [hcast]
    have him : (-(((r ^ 2 - s ^ 2 : ℕ) : ℂ)) + ((2 * r * s : ℕ) : ℂ) * Complex.I).im =
        2 * (r : ℝ) * (s : ℝ) := by simp
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, hsq', Real.sqrt_sq (Nat.cast_nonneg p)]

lemma αFull_col1_norm {n : ℕ} (hn : 5 ≤ n) :
    ‖αFull n 1‖ = ((stepState (n - 5)).Q : ℝ) * ((stepTrans (n - 5)).p : ℝ) := by
  rw [αFull_col1_ge5 hn, norm_mul, Complex.norm_natCast,
    (norm_pell_vec (stepTrans (n - 5)).hsr (stepTrans (n - 5)).hp_eq).1]

lemma αFull_col2_norm {n : ℕ} (hn : 4 ≤ n) :
    ‖αFull n 2‖ = ((stepState (n - 4)).Q : ℝ) * ((stepTrans (n - 4)).p : ℝ) := by
  rw [αFull_col2_ge4 hn, norm_mul, Complex.norm_natCast,
    (norm_pell_vec (stepTrans (n - 4)).hsr (stepTrans (n - 4)).hp_eq).2]

lemma αFull_mono : ∀ n : ℕ, 1 ≤ n → ‖αFull n 1‖ ≤ ‖αFull (n + 1) 1‖ := by
  intro n _
  have h123 : ∀ k : ℕ, k ≤ 3 → ‖αFull k 1‖ = 3 * Real.sqrt 2 := fun k hk ↦ by
    rw [αFull_col1_le3 hk, norm_neg, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
      norm_one_add_I_eq_sqrt_two_full]
  have h4 : ‖αFull 4 1‖ = 100 * Real.sqrt 2 := by
    rw [αFull_col1_4, norm_neg, norm_mul, show ‖(100 : ℂ)‖ = 100 by norm_num,
      norm_one_add_I_eq_sqrt_two_full]
  rcases lt_or_ge n 3 with hn3 | hn3
  · rw [h123 n (by omega), h123 (n + 1) (by omega)]
  · rcases eq_or_lt_of_le hn3 with rfl | hn4
    · rw [h123 3 le_rfl, h4]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn4) with rfl | hn5
      · rw [h4, αFull_col1_norm (by decide : 5 ≤ 5)]
        have h200 : (200 : ℝ) ≤ ((stepState 0).Q : ℝ) * ((stepTrans 0).p : ℝ) := by
          exact_mod_cast (stepTrans 0).hprev_le
        have hsq : (100 * Real.sqrt 2) ^ 2 ≤ (200 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      · rw [αFull_col1_norm hn5, αFull_col1_norm (by omega)]
        have hsucc : n + 1 - 5 = (n - 5) + 1 := by omega
        rw [hsucc]
        have hprev := (stepTrans ((n - 5) + 1)).hprev_le
        rw [stepState_succ_prevNormBound] at hprev
        exact_mod_cast hprev

lemma stepState_u_sq_add_v_sq_bounds {k : ℕ} (st : StepState k) :
    st.Q ≤ st.u ^ 2 + st.v ^ 2 ∧ st.u ^ 2 + st.v ^ 2 ≤ st.Q ^ 2 := by
  have hQ1 : 1 ≤ st.Q := (by decide : 1 ≤ 200).trans st.hQ_ge
  have hQ_pos : (0 : ℚ) < st.Q := Nat.cast_pos.mpr hQ1
  have hu_ge : (98 / 200 : ℚ) * st.Q ≤ st.u := by
    have : (0 : ℚ) ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ k := by positivity
    exact (le_div_iff₀ hQ_pos).mp (by linarith [st.hu_lo])
  have hu_le : (st.u : ℚ) ≤ (99 / 200 : ℚ) * st.Q := (div_le_iff₀ hQ_pos).mp st.hu_hi
  have hv_ge : (101 / 200 : ℚ) * st.Q ≤ st.v := (le_div_iff₀ hQ_pos).mp st.hv_lo
  have hv_le : (st.v : ℚ) ≤ (102 / 200 : ℚ) * st.Q := by
    have : (0 : ℚ) ≤ (1 / 200 : ℚ) * (1 / 2 : ℚ) ^ k := by positivity
    exact (div_le_iff₀ hQ_pos).mp (by linarith [st.hv_hi])
  constructor
  · have hQ200 : (200 : ℚ) ≤ st.Q := by exact_mod_cast st.hQ_ge
    have hsq : (st.Q : ℚ) ≤ (st.u : ℚ) ^ 2 + (st.v : ℚ) ^ 2 := by
      have hu2 : (98 / 200 * st.Q) ^ 2 ≤ (st.u : ℚ) ^ 2 := by nlinarith
      have hv2 : (101 / 200 * st.Q) ^ 2 ≤ (st.v : ℚ) ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast hsq
  · have hsq : (st.u : ℚ) ^ 2 + (st.v : ℚ) ^ 2 ≤ (st.Q : ℚ) ^ 2 := by
      have hu2 : (st.u : ℚ) ^ 2 ≤ (99 / 200 * st.Q) ^ 2 := by nlinarith
      have hv2 : (st.v : ℚ) ^ 2 ≤ (102 / 200 * st.Q) ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast hsq

lemma rpow_inv_loglog_pow4_mono {y₁ y₂ : ℝ} (hy₁ : (2 : ℝ) ^ (400 : ℕ) ≤ y₁)
    (hy₁₂ : y₁ ≤ y₂) :
    y₁ ^ (1 / (Real.log (Real.log y₁)) ^ (3 + (1 : ℝ))) ≤
      y₂ ^ (1 / (Real.log (Real.log y₂)) ^ (3 + (1 : ℝ))) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hinv := inv_anti₀ (by norm_num) h1
      rw [Real.exp_neg, inv_inv] at hinv; linarith
    have hl := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at hl
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hy₁
  have hy₂_pos : 0 < y₂ := lt_of_lt_of_le hy₁_pos hy₁₂
  set u₁ : ℝ := Real.log y₁
  set u₂ : ℝ := Real.log y₂
  have hu₁_ge : (200 : ℝ) ≤ u₁ := by
    have h := Real.log_le_log (by positivity) hy₁
    rw [Real.log_pow, Nat.cast_ofNat] at h
    have h400 : (200 : ℝ) ≤ 400 * Real.log 2 := by nlinarith
    exact h400.trans h
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₁₂ : u₁ ≤ u₂ := Real.log_le_log hy₁_pos hy₁₂
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu₁₂
  have hexp4_le : Real.exp 4 ≤ 200 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hinv := inv_anti₀ (by norm_num) h1
      rw [Real.exp_neg, inv_inv] at hinv; linarith
    have h16 : (16 : ℕ) * (1 / 4 : ℝ) = 4 := by norm_num
    calc Real.exp 4 = (Real.exp (1 / 4 : ℝ)) ^ 16 := by rw [← Real.exp_nat_mul, h16]
      _ ≤ (4 / 3 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le h4 16
      _ ≤ 200 := by norm_num
  have hlog_u₁_ge4 : (4 : ℝ) ≤ Real.log u₁ := by
    have h := Real.log_le_log (Real.exp_pos 4) (hexp4_le.trans hu₁_ge)
    rwa [Real.log_exp] at h
  have hlog_u₁_pos : 0 < Real.log u₁ := by linarith
  have hlog_u₁₂ : Real.log u₁ ≤ Real.log u₂ := Real.log_le_log hu₁_pos hu₁₂
  have hlog_u₂_pos : 0 < Real.log u₂ := lt_of_lt_of_le hlog_u₁_pos hlog_u₁₂
  set s : ℝ := (Real.log u₂ - Real.log u₁) / 4
  have hdiv_le : Real.log u₂ / Real.log u₁ ≤ Real.exp s := by
    have h1 : Real.log u₂ / Real.log u₁ = 1 + (Real.log u₂ - Real.log u₁) / Real.log u₁ := by
      field_simp [hlog_u₁_pos.ne']; ring
    have h2 : (Real.log u₂ - Real.log u₁) / Real.log u₁ ≤ s := by
      dsimp only [s]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hlog_u₁₂) (by norm_num) hlog_u₁_ge4
    rw [h1]
    linarith [Real.add_one_le_exp s]
  have hpow4 : (Real.log u₂ / Real.log u₁) ^ 4 ≤ u₂ / u₁ := by
    have hexp_eq : (Real.exp s) ^ 4 = u₂ / u₁ := by
      rw [← Real.exp_nat_mul]
      have h4s : (4 : ℕ) * s = Real.log u₂ - Real.log u₁ := by dsimp only [s]; push_cast; ring
      rw [h4s, Real.exp_sub, Real.exp_log hu₂_pos, Real.exp_log hu₁_pos]
    calc (Real.log u₂ / Real.log u₁) ^ 4 ≤ (Real.exp s) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg hlog_u₂_pos.le hlog_u₁_pos.le) hdiv_le 4
      _ = u₂ / u₁ := hexp_eq
  have hrat : u₁ / (Real.log u₁) ^ 4 ≤ u₂ / (Real.log u₂) ^ 4 := by
    rw [div_pow] at hpow4
    rw [div_le_div_iff₀ (pow_pos hlog_u₁_pos 4) (pow_pos hlog_u₂_pos 4)]
    have hmul := (div_le_div_iff₀ (pow_pos hlog_u₁_pos 4) hu₁_pos).mp hpow4
    linarith
  rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_def_of_pos hy₁_pos, Real.rpow_def_of_pos hy₂_pos, mul_one_div, mul_one_div]
  exact Real.exp_le_exp.mpr hrat

private lemma two_mul_pow5_le_two_pow {k : ℕ} (hk : 25 ≤ k) : 2 * k ^ 5 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 1) ^ 5 ≤ 2 * m ^ 5 := by
      have h25 : 25 * (m + 1) ≤ 26 * m := by omega
      have h26' : (m + 1 : ℚ) ≤ (26 : ℚ) / 25 * m := by
        have hmQ : (25 : ℚ) * ((m : ℚ) + 1) ≤ 26 * (m : ℚ) := by exact_mod_cast h25
        linarith
      have hq : ((m + 1 : ℕ) : ℚ) ^ 5 ≤ 2 * (m : ℚ) ^ 5 := by
        have h1 : ((m + 1 : ℕ) : ℚ) ^ 5 ≤ ((26 / 25 : ℚ) * m) ^ 5 := by
          push_cast
          exact pow_le_pow_left₀ (by positivity) h26' 5
        have h2 : ((26 / 25 : ℚ) ^ 5) ≤ 2 := by norm_num
        calc ((m + 1 : ℕ) : ℚ) ^ 5 ≤ ((26 / 25 : ℚ) * m) ^ 5 := h1
          _ = (26 / 25 : ℚ) ^ 5 * (m : ℚ) ^ 5 := by ring
          _ ≤ 2 * (m : ℚ) ^ 5 := mul_le_mul_of_nonneg_right h2 (by positivity)
      exact_mod_cast hq
    calc 2 * (m + 1) ^ 5 ≤ 2 * (2 * m ^ 5) := Nat.mul_le_mul_left 2 hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

lemma nat_le_rpow_inv_loglog_pow4_two_pow_two_pow {k : ℕ} (hk : 25 ≤ k) :
    (k : ℝ) ≤
      ((2 ^ (2 ^ k) : ℕ) : ℝ) ^
        (1 / (Real.log (Real.log ((2 ^ (2 ^ k) : ℕ) : ℝ))) ^ (3 + (1 : ℝ))) := by
  set y : ℝ := ((2 ^ (2 ^ k) : ℕ) : ℝ)
  have hy_pos : 0 < y := by positivity
  set u : ℝ := Real.log y
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hinv := inv_anti₀ (by norm_num) h1
      rw [Real.exp_neg, inv_inv] at hinv; linarith
    have hl := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at hl
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  have hu_eq : u = ((2 ^ k : ℕ) : ℝ) * Real.log 2 := by
    dsimp only [u, y]; rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hu_ge : ((2 ^ k : ℕ) : ℝ) / 2 ≤ u := by rw [hu_eq]; nlinarith
  have hu_le : u ≤ ((2 ^ k : ℕ) : ℝ) := by rw [hu_eq]; nlinarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have h2k_ge : (4 : ℝ) ≤ u := by
    have h1 : 8 ≤ 2 ^ k :=
      (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right zero_lt_two (by omega))
    have h2 : (8 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hlogu_pos : 0 < Real.log u :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
      (Real.log_le_log (by norm_num) h2k_ge)
  have hlogu_le : Real.log u ≤ (k : ℝ) := by
    calc Real.log u ≤ Real.log ((2 ^ k : ℕ) : ℝ) := Real.log_le_log hu_pos hu_le
      _ = (k : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hpow5 : (k : ℝ) * (Real.log u) ^ 4 ≤ u := by
    have h1 : 2 * (k : ℝ) ^ 5 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast two_mul_pow5_le_two_pow hk
    have h2 : (Real.log u) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ hlogu_pos.le hlogu_le 4
    calc (k : ℝ) * (Real.log u) ^ 4 ≤ (k : ℝ) * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
      _ = (k : ℝ) ^ 5 := by ring
      _ ≤ ((2 ^ k : ℕ) : ℝ) / 2 := by linarith
      _ ≤ u := hu_ge
  have hdiv_ge : (k : ℝ) ≤ u / (Real.log u) ^ 4 :=
    (le_div_iff₀ (pow_pos hlogu_pos 4)).mpr hpow5
  rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_def_of_pos hy_pos,
    mul_one_div]
  have hk_exp : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
  exact hk_exp.trans (Real.exp_le_exp.mpr hdiv_ge)

end Papers.arxiv_2502_03154
