module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta, Yasuyuki Kachi,
   "Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434,
   https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta and Yasuyuki Kachi,
"Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434 (v2),
https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, algorithms, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07434.DualPow
public import Papers.arxiv_2505_07434.PrimePowerOrder

import Mathlib.Tactic.Linarith

/-!
# Prime-Power Discrete-Logarithm Lifting Algorithms and Multiplication Counters

Executable formalization of the discrete-logarithm lifting algorithms of Giovanni Viglietta and
Yasuyuki Kachi, *Efficient Lifting of Discrete Logarithms Modulo Prime Powers*
(`arXiv:2505.07434v2`), formalized in Lean under standard Lean axioms.

This module defines the truncated $p$-adic valuation extraction loop, the single-step digit and
exponentiation updates for the basic and optimized loops, the unified lifting core parameterized by
the exponent modulus $s$ (instantiated at $s = p - 1$ for Listings 1 and 3 and at
$s = \mathrm{ord}_p(a)$ for the Section 5 minimal-solution variant), and exact counters for
modular multiplications modulo $p^k$.

## Main declarations

- **Truncated $p$-adic valuation loop**:
  - `valuationLoop`, `valuationLoop_def`, `valuationLoop_of_ge`, `valuationLoop_of_not_dvd`,
    `valuationLoop_step`: iterative division by `p` bounded by `k`.
  - `valuationLoop_mul`, `valuationLoop_r_ge`, `valuationLoop_r_le`,
    `valuationLoop_not_dvd_of_lt`, `valuationLoop_r_eq_min_emultiplicity`,
    `valuationLoop_fst_eq_ediv`: exact loop invariants identifying
    `r = min (emultiplicity (p : ℤ) h) k` and `p ^ r * h' = h`.
- **Main lifting steps, loops, and entry points**:
  - `liftDigit`, `liftStepPair`, `liftStepPairOpt`: base-`p` digit extraction and `(f, e')`
    exponentiation updates for Listings 1 and 3.
  - `liftLoop`, `liftLoop_def`, `liftLoop_stop`, `liftLoop_step`: basic main loop (Listing 1).
  - `liftLoopOpt`, `liftLoopOpt_def`, `liftLoopOpt_stop`, `liftLoopOpt_step`: optimized main loop
    combining linear truncation (`k ≤ 2 * r`), quadratic truncation (`k ≤ 3 * r`), and `powDual`
    (`3 * r < k`) (Listing 3).
  - `discreteLogLiftCore`, `discreteLogLift`, `discreteLogLiftOpt`, `discreteLogLiftOrder`,
    `discreteLogLiftOptOrder`: unified lifting entry points for Listings 1 and 3 and their
    Section 5 minimal-solution variants using `orderOf (a : ZMod p)`.
- **Exact modular-multiplication counters**:
  - `prelimMulCount`, `liftStepCost`, `liftStepCostOpt`, `liftLoopMulCount`,
    `liftLoopOptMulCount`, `discreteLogLiftMulCountCore`, `discreteLogLiftMulCount`,
    `discreteLogLiftOptMulCount`: exact counts of multiplications modulo `p ^ k`.

## Source correspondence

- Section 2, Listing 1 (`\label{alg:1}`, `lines 93–133`): `valuationLoop`, `liftDigit`,
  `liftStepPair`, `liftLoop`, `discreteLogLift`.
- Section 4 (`\label{s:4}`, `lines 371–387, 445–448`): `prelimMulCount`, `liftStepCost`,
  `liftStepCostOpt`, `liftLoopMulCount`, `liftLoopOptMulCount`, `discreteLogLiftMulCount`,
  `discreteLogLiftOptMulCount`.
- Section 4, Listing 3 (`\label{alg:3}`, `lines 425–442`): `liftStepPairOpt`, `liftLoopOpt`,
  `discreteLogLiftOpt`.
- Section 5 (`\label{s:5}`, `line 458`): `discreteLogLiftCore`, `discreteLogLiftOrder`,
  `discreteLogLiftOptOrder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_07434

/-! ### Truncated $p$-adic valuation extraction loop -/

/-- Repeatedly divides `h` by `p` and increments `r` while `(p : ℤ) ∣ h` and `r < k`, returning
the truncated quotient-exponent pair `(h', r')`. -/
def valuationLoop (p k : ℕ) (h : ℤ) (r : ℕ) : ℤ × ℕ :=
  if h % (p : ℤ) = 0 ∧ r < k then
    valuationLoop p k (h / (p : ℤ)) (r + 1)
  else
    (h, r)
termination_by k - r
decreasing_by omega

/-- Unfolding equation for `valuationLoop`. -/
theorem valuationLoop_def (p k : ℕ) (h : ℤ) (r : ℕ) :
    valuationLoop p k h r =
      if h % (p : ℤ) = 0 ∧ r < k then
        valuationLoop p k (h / (p : ℤ)) (r + 1)
      else
        (h, r) := by
  rw [valuationLoop]

/-- Stopping condition for `valuationLoop` when `k ≤ r`. -/
theorem valuationLoop_of_ge (p : ℕ) {k r : ℕ} (h : ℤ) (hr : k ≤ r) :
    valuationLoop p k h r = (h, r) := by
  rw [valuationLoop_def, ite_eq_right]
  omega

/-- Stopping condition for `valuationLoop` when `h % (p : ℤ) ≠ 0`. -/
theorem valuationLoop_of_not_dvd (p k : ℕ) {h : ℤ} (r : ℕ) (hnd : h % (p : ℤ) ≠ 0) :
    valuationLoop p k h r = (h, r) := by
  rw [valuationLoop_def, ite_eq_right]
  tauto

/-- Single iteration step of `valuationLoop` when `h % (p : ℤ) = 0` and `r < k`. -/
theorem valuationLoop_step (p k : ℕ) {h : ℤ} {r : ℕ}
    (hd : h % (p : ℤ) = 0) (hr : r < k) :
    valuationLoop p k h r = valuationLoop p k (h / (p : ℤ)) (r + 1) := by
  rw [valuationLoop_def, ite_eq_left ⟨hd, hr⟩]

/-- Lower bound on the final exponent returned by `valuationLoop`. -/
theorem valuationLoop_r_ge (p k : ℕ) (h : ℤ) (r : ℕ) :
    r ≤ (valuationLoop p k h r).2 := by
  generalize hn : k - r = n
  induction n using Nat.strong_induction_on generalizing h r with
  | ind n ih =>
    by_cases hcond : h % (p : ℤ) = 0 ∧ r < k
    · rw [valuationLoop_step p k hcond.1 hcond.2]
      have hlt : k - (r + 1) < n := by omega
      exact (Nat.le_succ r).trans (ih (k - (r + 1)) hlt (h / (p : ℤ)) (r + 1) rfl)
    · rw [valuationLoop_def, ite_eq_right hcond]

/-- Upper bound on the final exponent returned by `valuationLoop` when `r ≤ k`. -/
theorem valuationLoop_r_le (p k : ℕ) (h : ℤ) {r : ℕ} (hr : r ≤ k) :
    (valuationLoop p k h r).2 ≤ k := by
  generalize hn : k - r = n
  induction n using Nat.strong_induction_on generalizing h r with
  | ind n ih =>
    by_cases hcond : h % (p : ℤ) = 0 ∧ r < k
    · rw [valuationLoop_step p k hcond.1 hcond.2]
      have hlt : k - (r + 1) < n := by omega
      exact ih (k - (r + 1)) hlt (h / (p : ℤ)) (r := r + 1) (by omega) rfl
    · rw [valuationLoop_def, ite_eq_right hcond]
      exact hr

/-- Exact factorization invariant of `valuationLoop`: multiplying the output quotient by
`(p : ℤ) ^ ((valuationLoop p k h r).2 - r)` recovers `h`. -/
theorem valuationLoop_mul (p k : ℕ) (h : ℤ) (r : ℕ) :
    (p : ℤ) ^ ((valuationLoop p k h r).2 - r) * (valuationLoop p k h r).1 = h := by
  generalize hn : k - r = n
  induction n using Nat.strong_induction_on generalizing h r with
  | ind n ih =>
    by_cases hcond : h % (p : ℤ) = 0 ∧ r < k
    · rw [valuationLoop_step p k hcond.1 hcond.2]
      have hlt : k - (r + 1) < n := by omega
      have hge := valuationLoop_r_ge p k (h / (p : ℤ)) (r + 1)
      have ih' := ih (k - (r + 1)) hlt (h / (p : ℤ)) (r + 1) rfl
      have hexp :
          (valuationLoop p k (h / (p : ℤ)) (r + 1)).2 - r =
            (valuationLoop p k (h / (p : ℤ)) (r + 1)).2 - (r + 1) + 1 := by omega
      have hdvd : (p : ℤ) ∣ h := Int.dvd_of_emod_eq_zero hcond.1
      rw [hexp, pow_succ', mul_assoc, ih', Int.mul_ediv_cancel' hdvd]
    · rw [valuationLoop_def, ite_eq_right hcond, Nat.sub_self, pow_zero, one_mul]

/-- When `valuationLoop` stops strictly below `k`, `p` does not divide the output quotient. -/
theorem valuationLoop_not_dvd_of_lt (p k : ℕ) (h : ℤ) (r : ℕ)
    (hlt : (valuationLoop p k h r).2 < k) :
    ¬ (p : ℤ) ∣ (valuationLoop p k h r).1 := by
  generalize hn : k - r = n
  induction n using Nat.strong_induction_on generalizing h r with
  | ind n ih =>
    by_cases hcond : h % (p : ℤ) = 0 ∧ r < k
    · rw [valuationLoop_step p k hcond.1 hcond.2] at hlt ⊢
      have hlt' : k - (r + 1) < n := by omega
      exact ih (k - (r + 1)) hlt' (h / (p : ℤ)) (r + 1) hlt rfl
    · rw [valuationLoop_def, ite_eq_right hcond] at hlt ⊢
      intro hdvd
      exact hcond ⟨Int.emod_eq_zero_of_dvd hdvd, hlt⟩

/-- Starting from `r = 0`, `valuationLoop p k h 0` produces `r' = min (emultiplicity (p : ℤ) h) k`
in `ℕ∞`. -/
theorem valuationLoop_r_eq_min_emultiplicity {p : ℕ} (hp : p.Prime) (k : ℕ) (h : ℤ) :
    ((valuationLoop p k h 0).2 : ℕ∞) = min (emultiplicity (p : ℤ) h) (k : ℕ∞) := by
  set r := (valuationLoop p k h 0).2
  set q := (valuationLoop p k h 0).1
  have hr_le : r ≤ k := valuationLoop_r_le p k h (Nat.zero_le k)
  have hmul : (p : ℤ) ^ r * q = h := by
    simpa only [Nat.sub_zero] using valuationLoop_mul p k h 0
  have hdvd : (p : ℤ) ^ r ∣ h := ⟨q, hmul.symm⟩
  have hr_le_val : (r : ℕ∞) ≤ emultiplicity (p : ℤ) h :=
    pow_dvd_iff_le_emultiplicity.mp hdvd
  rcases eq_or_lt_of_le hr_le with hrk | hr_lt
  · rw [hrk]
    exact (min_eq_right (hrk ▸ hr_le_val)).symm
  · have hndvd_q : ¬ (p : ℤ) ∣ q := valuationLoop_not_dvd_of_lt p k h 0 hr_lt
    have hndvd_succ : ¬ (p : ℤ) ^ (r + 1) ∣ h := by
      intro hd
      rw [← hmul, pow_succ] at hd
      have hp_ne : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (Int.natCast_ne_zero.mpr hp.ne_zero)
      exact hndvd_q (Int.dvd_of_mul_dvd_mul_left hp_ne hd)
    have hval : emultiplicity (p : ℤ) h = (r : ℕ∞) :=
      emultiplicity_eq_coe.mpr ⟨hdvd, hndvd_succ⟩
    rw [hval]
    exact (min_eq_left (Nat.cast_le.mpr hr_le)).symm

/-- Starting from `r = 0`, `valuationLoop p k h 0` extracts quotient `h / (p : ℤ) ^ r`. -/
theorem valuationLoop_fst_eq_ediv {p : ℕ} (hp : p.Prime) (k : ℕ) (h : ℤ) :
    (valuationLoop p k h 0).1 = h / (p : ℤ) ^ (valuationLoop p k h 0).2 := by
  have hmul : (p : ℤ) ^ (valuationLoop p k h 0).2 * (valuationLoop p k h 0).1 = h := by
    simpa only [Nat.sub_zero] using valuationLoop_mul p k h 0
  have hne : (p : ℤ) ^ (valuationLoop p k h 0).2 ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hdiv : ((p : ℤ) ^ (valuationLoop p k h 0).2 * (valuationLoop p k h 0).1) /
      (p : ℤ) ^ (valuationLoop p k h 0).2 = (valuationLoop p k h 0).1 :=
    Int.mul_ediv_cancel_left _ hne
  rw [hmul] at hdiv
  exact hdiv.symm

/-! ### Single-step digit extraction and exponentiation updates -/

/-- Extracts the next base-`p` digit `d = (g * ((b - c) / v)) % p` as a natural number. -/
def liftDigit (p : ℕ) (b c v g : ℤ) : ℕ :=
  ((g * ((b - c) / v)) % (p : ℤ)).toNat

/-- Unfolding equation for `liftDigit`. -/
theorem liftDigit_def (p : ℕ) (b c v g : ℤ) :
    liftDigit p b c v g = ((g * ((b - c) / v)) % (p : ℤ)).toNat := by rfl

/-- For `0 < p`, casting `liftDigit p b c v g` back to `ℤ` equals `(g * ((b - c) / v)) % p`. -/
theorem liftDigit_coe {p : ℕ} (hp : 0 < p) (b c v g : ℤ) :
    (liftDigit p b c v g : ℤ) = (g * ((b - c) / v)) % (p : ℤ) := by
  rw [liftDigit_def, Int.toNat_of_nonneg]
  exact Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne')

/-- For `0 < p`, `liftDigit p b c v g` is strictly less than `p`. -/
theorem liftDigit_lt {p : ℕ} (hp : 0 < p) (b c v g : ℤ) :
    liftDigit p b c v g < p := by
  rw [← Nat.cast_lt (α := ℤ), liftDigit_coe hp]
  exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hp)

/-- Basic single-iteration `(f, e')` update: linear binomial truncation when `k ≤ r + r`, and
`f = e ^ d mod m`, `e' = (f * (e ^ (p - d) mod m)) mod m` otherwise. -/
def liftStepPair (p k : ℕ) (m e : ℤ) (d r : ℕ) : ℤ × ℤ :=
  if k ≤ r + r then
    ((1 + (e - 1) * (d : ℤ)) % m, (1 + (e - 1) * (p : ℤ)) % m)
  else
    let f := (e ^ d) % m
    (f, (f * ((e ^ (p - d)) % m)) % m)

/-- Unfolding equation for `liftStepPair`. -/
theorem liftStepPair_def (p k : ℕ) (m e : ℤ) (d r : ℕ) :
    liftStepPair p k m e d r =
      if k ≤ r + r then
        ((1 + (e - 1) * (d : ℤ)) % m, (1 + (e - 1) * (p : ℤ)) % m)
      else
        let f := (e ^ d) % m
        (f, (f * ((e ^ (p - d)) % m)) % m) := by rfl

/-- Optimized single-iteration `(f, e')` update: linear binomial truncation for `k ≤ r + r`,
quadratic binomial truncation for `k ≤ r + r + r`, and `powDual e d p m` otherwise. -/
def liftStepPairOpt (p k : ℕ) (m e : ℤ) (d r : ℕ) : ℤ × ℤ :=
  if k ≤ r + r then
    ((1 + (e - 1) * (d : ℤ)) % m, (1 + (e - 1) * (p : ℤ)) % m)
  else if k ≤ r + r + r then
    let f :=
      (1 + (e - 1) * ((d : ℤ) + (e - 1) * (((d : ℤ) * ((d : ℤ) - 1)) / 2))) % m
    let e' :=
      (1 + (e - 1) * ((p : ℤ) + (e - 1) * (((p : ℤ) * ((p : ℤ) - 1)) / 2))) % m
    (f, e')
  else
    powDual e d p m

/-- Unfolding equation for `liftStepPairOpt`. -/
theorem liftStepPairOpt_def (p k : ℕ) (m e : ℤ) (d r : ℕ) :
    liftStepPairOpt p k m e d r =
      if k ≤ r + r then
        ((1 + (e - 1) * (d : ℤ)) % m, (1 + (e - 1) * (p : ℤ)) % m)
      else if k ≤ r + r + r then
        let f :=
          (1 + (e - 1) * ((d : ℤ) + (e - 1) * (((d : ℤ) * ((d : ℤ) - 1)) / 2))) % m
        let e' :=
          (1 + (e - 1) * ((p : ℤ) + (e - 1) * (((p : ℤ) * ((p : ℤ) - 1)) / 2))) % m
        (f, e')
      else
        powDual e d p m := by rfl

/-- Single-iteration modular-multiplication cost modulo `p ^ k` for `liftLoop` (base-`p` shifts
free). -/
def liftStepCost (p k d r : ℕ) : ℕ :=
  if k ≤ r + r then 2 else powMulCount d + powMulCount (p - d) + 2

/-- Unfolding equation for `liftStepCost`. -/
theorem liftStepCost_def (p k d r : ℕ) :
    liftStepCost p k d r =
      if k ≤ r + r then 2 else powMulCount d + powMulCount (p - d) + 2 := by rfl

/-- Single-iteration modular-multiplication cost modulo `p ^ k` for `liftLoopOpt` (base-`p` shifts
free: `1 + 1` in the linear branch, `2 + 1` in the quadratic branch, and `powDualMulCount d p + 1`
in the dual-exponentiation branch). -/
def liftStepCostOpt (p k d r : ℕ) : ℕ :=
  if k ≤ r + r then 2
  else if k ≤ r + r + r then 3
  else powDualMulCount d p + 1

/-- Unfolding equation for `liftStepCostOpt`. -/
theorem liftStepCostOpt_def (p k d r : ℕ) :
    liftStepCostOpt p k d r =
      if k ≤ r + r then 2
      else if k ≤ r + r + r then 3
      else powDualMulCount d p + 1 := by rfl

/-! ### Main lifting loops (Listings 1 and 3) -/

/-- Basic base-`p` digit-lifting loop iterating `liftDigit` and `liftStepPair` until `b = c` or
`r = k`. On valid inputs, the loop invariant guarantees `b ≠ c → r < k`, so the termination guard
`r < k` never alters execution. -/
def liftLoop (p k : ℕ) (m b g : ℤ) (c e v : ℤ) (y r u : ℕ) : ℕ :=
  if b ≠ c ∧ r < k then
    let d := liftDigit p b c v g
    let fe := liftStepPair p k m e d r
    liftLoop p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (y + d * u) (r + 1) (u * p)
  else
    y
termination_by k - r
decreasing_by omega

/-- Unfolding equation for `liftLoop`. -/
theorem liftLoop_def (p k : ℕ) (m b g c e v : ℤ) (y r u : ℕ) :
    liftLoop p k m b g c e v y r u =
      if b ≠ c ∧ r < k then
        let d := liftDigit p b c v g
        let fe := liftStepPair p k m e d r
        liftLoop p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (y + d * u) (r + 1) (u * p)
      else
        y := by
  rw [liftLoop]

/-- Stopping condition for `liftLoop`. -/
theorem liftLoop_stop (p k : ℕ) (m b g c e v : ℤ) (y r u : ℕ)
    (h : ¬ (b ≠ c ∧ r < k)) :
    liftLoop p k m b g c e v y r u = y := by
  rw [liftLoop_def, ite_eq_right h]

/-- Single iteration step of `liftLoop`. -/
theorem liftLoop_step (p k : ℕ) (m b g c e v : ℤ) (y r u : ℕ)
    (hbc : b ≠ c) (hrk : r < k) :
    liftLoop p k m b g c e v y r u =
      let d := liftDigit p b c v g
      let fe := liftStepPair p k m e d r
      liftLoop p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (y + d * u) (r + 1) (u * p) := by
  rw [liftLoop_def, ite_eq_left ⟨hbc, hrk⟩]

/-- Optimized base-`p` digit-lifting loop iterating `liftDigit` and `liftStepPairOpt` until
`b = c` or `r = k`. -/
def liftLoopOpt (p k : ℕ) (m b g : ℤ) (c e v : ℤ) (y r u : ℕ) : ℕ :=
  if b ≠ c ∧ r < k then
    let d := liftDigit p b c v g
    let fe := liftStepPairOpt p k m e d r
    liftLoopOpt p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (y + d * u) (r + 1) (u * p)
  else
    y
termination_by k - r
decreasing_by omega

/-- Unfolding equation for `liftLoopOpt`. -/
theorem liftLoopOpt_def (p k : ℕ) (m b g c e v : ℤ) (y r u : ℕ) :
    liftLoopOpt p k m b g c e v y r u =
      if b ≠ c ∧ r < k then
        let d := liftDigit p b c v g
        let fe := liftStepPairOpt p k m e d r
        liftLoopOpt p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (y + d * u) (r + 1) (u * p)
      else
        y := by
  rw [liftLoopOpt]

/-- Stopping condition for `liftLoopOpt`. -/
theorem liftLoopOpt_stop (p k : ℕ) (m b g c e v : ℤ) (y r u : ℕ)
    (h : ¬ (b ≠ c ∧ r < k)) :
    liftLoopOpt p k m b g c e v y r u = y := by
  rw [liftLoopOpt_def, ite_eq_right h]

/-- Single iteration step of `liftLoopOpt`. -/
theorem liftLoopOpt_step (p k : ℕ) (m b g c e v : ℤ) (y r u : ℕ)
    (hbc : b ≠ c) (hrk : r < k) :
    liftLoopOpt p k m b g c e v y r u =
      let d := liftDigit p b c v g
      let fe := liftStepPairOpt p k m e d r
      liftLoopOpt p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (y + d * u) (r + 1) (u * p) := by
  rw [liftLoopOpt_def, ite_eq_left ⟨hbc, hrk⟩]

/-! ### Unified entry points (Listings 1, 3, and Section 5 minimal-solution variants) -/

/-- Unified discrete-logarithm lifting core parameterized by `opt` (selecting `liftLoopOpt` when
`true` and `liftLoop` when `false`) and exponent modulus `s` (for example `p - 1` or
`orderOf (a : ZMod p)`). -/
def discreteLogLiftCore (opt : Bool) (s : ℕ) (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : Option ℕ :=
  let m : ℤ := (p : ℤ) ^ k
  let z' : ℕ := z % s
  let a' : ℤ := a % m
  let b' : ℤ := b % m
  let c0 : ℤ := (a' ^ z') % m
  let u0 : ℕ := if p = 2 then 2 else 1
  let e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ s) % m
  let hr := valuationLoop p k (e0 - 1) 0
  let h : ℤ := hr.1
  let r : ℕ := hr.2
  let v : ℤ := (p : ℤ) ^ r
  if (b' - c0) % v ≠ 0 then
    if 2 < p ∨ (b' - a') % v ≠ 0 then
      none
    else
      let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
      let y :=
        if opt then liftLoopOpt p k m b' g a' e0 v 1 r u0
        else liftLoop p k m b' g a' e0 v 1 r u0
      some (s * y + z')
  else
    let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
    let y :=
      if opt then liftLoopOpt p k m b' g c0 e0 v 0 r u0
      else liftLoop p k m b' g c0 e0 v 0 r u0
    some (s * y + z')

/-- Unfolding equation for `discreteLogLiftCore`. -/
theorem discreteLogLiftCore_def (opt : Bool) (s : ℕ) (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) :
    discreteLogLiftCore opt s a z b p k =
      let m : ℤ := (p : ℤ) ^ k
      let z' : ℕ := z % s
      let a' : ℤ := a % m
      let b' : ℤ := b % m
      let c0 : ℤ := (a' ^ z') % m
      let u0 : ℕ := if p = 2 then 2 else 1
      let e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ s) % m
      let hr := valuationLoop p k (e0 - 1) 0
      let h : ℤ := hr.1
      let r : ℕ := hr.2
      let v : ℤ := (p : ℤ) ^ r
      if (b' - c0) % v ≠ 0 then
        if 2 < p ∨ (b' - a') % v ≠ 0 then
          none
        else
          let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
          let y :=
            if opt then liftLoopOpt p k m b' g a' e0 v 1 r u0
            else liftLoop p k m b' g a' e0 v 1 r u0
          some (s * y + z')
      else
        let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
        let y :=
          if opt then liftLoopOpt p k m b' g c0 e0 v 0 r u0
          else liftLoop p k m b' g c0 e0 v 0 r u0
        some (s * y + z') := by rfl

/-- Basic prime-power discrete-logarithm lifting algorithm using exponent modulus `p - 1` and
`liftLoop`. -/
def discreteLogLift (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : Option ℕ :=
  discreteLogLiftCore false (p - 1) a z b p k

/-- Unfolding equation for `discreteLogLift`. -/
theorem discreteLogLift_def (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) :
    discreteLogLift a z b p k = discreteLogLiftCore false (p - 1) a z b p k := by rfl

/-- Optimized prime-power discrete-logarithm lifting algorithm using exponent modulus `p - 1` and
`liftLoopOpt`. -/
def discreteLogLiftOpt (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : Option ℕ :=
  discreteLogLiftCore true (p - 1) a z b p k

/-- Unfolding equation for `discreteLogLiftOpt`. -/
theorem discreteLogLiftOpt_def (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) :
    discreteLogLiftOpt a z b p k = discreteLogLiftCore true (p - 1) a z b p k := by rfl

/-- Order-parameterized basic discrete-logarithm lifting algorithm replacing `p - 1` by
`orderOf (a : ZMod p)`. -/
noncomputable def discreteLogLiftOrder (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : Option ℕ :=
  discreteLogLiftCore false (orderOf (a : ZMod p)) a z b p k

/-- Unfolding equation for `discreteLogLiftOrder`. -/
theorem discreteLogLiftOrder_def (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) :
    discreteLogLiftOrder a z b p k =
      discreteLogLiftCore false (orderOf (a : ZMod p)) a z b p k := by rfl

/-- Order-parameterized optimized discrete-logarithm lifting algorithm replacing `p - 1` by
`orderOf (a : ZMod p)`. -/
noncomputable def discreteLogLiftOptOrder (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : Option ℕ :=
  discreteLogLiftCore true (orderOf (a : ZMod p)) a z b p k

/-- Unfolding equation for `discreteLogLiftOptOrder`. -/
theorem discreteLogLiftOptOrder_def (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) :
    discreteLogLiftOptOrder a z b p k =
      discreteLogLiftCore true (orderOf (a : ZMod p)) a z b p k := by rfl

/-! ### Exact modular-multiplication counters modulo `p ^ k` -/

/-- Number of modular multiplications modulo `p ^ k` in the preliminary computations before the
main loop (`c0 = a ^ (z % s) mod m` and `e0 = a ^ (2 or s) mod m`). -/
def prelimMulCount (p s z : ℕ) : ℕ :=
  powMulCount (z % s) + powMulCount (if p = 2 then 2 else s)

/-- Unfolding equation for `prelimMulCount`. -/
theorem prelimMulCount_def (p s z : ℕ) :
    prelimMulCount p s z = powMulCount (z % s) + powMulCount (if p = 2 then 2 else s) := by rfl

/-- Exact number of modular multiplications modulo `m = p ^ k` executed by `liftLoop`. -/
def liftLoopMulCount (p k : ℕ) (m b g : ℤ) (c e v : ℤ) (r : ℕ) : ℕ :=
  if b ≠ c ∧ r < k then
    let d := liftDigit p b c v g
    let fe := liftStepPair p k m e d r
    liftStepCost p k d r +
      liftLoopMulCount p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (r + 1)
  else
    0
termination_by k - r
decreasing_by omega

/-- Unfolding equation for `liftLoopMulCount`. -/
theorem liftLoopMulCount_def (p k : ℕ) (m b g c e v : ℤ) (r : ℕ) :
    liftLoopMulCount p k m b g c e v r =
      if b ≠ c ∧ r < k then
        let d := liftDigit p b c v g
        let fe := liftStepPair p k m e d r
        liftStepCost p k d r +
          liftLoopMulCount p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (r + 1)
      else
        0 := by
  rw [liftLoopMulCount]

/-- Stopping condition for `liftLoopMulCount`. -/
theorem liftLoopMulCount_stop (p k : ℕ) (m b g c e v : ℤ) (r : ℕ)
    (h : ¬ (b ≠ c ∧ r < k)) :
    liftLoopMulCount p k m b g c e v r = 0 := by
  rw [liftLoopMulCount_def, ite_eq_right h]

/-- Single iteration step of `liftLoopMulCount`. -/
theorem liftLoopMulCount_step (p k : ℕ) (m b g c e v : ℤ) (r : ℕ)
    (hbc : b ≠ c) (hrk : r < k) :
    liftLoopMulCount p k m b g c e v r =
      let d := liftDigit p b c v g
      let fe := liftStepPair p k m e d r
      liftStepCost p k d r +
        liftLoopMulCount p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (r + 1) := by
  rw [liftLoopMulCount_def, ite_eq_left ⟨hbc, hrk⟩]

/-- Exact number of modular multiplications modulo `m = p ^ k` executed by `liftLoopOpt`. -/
def liftLoopOptMulCount (p k : ℕ) (m b g : ℤ) (c e v : ℤ) (r : ℕ) : ℕ :=
  if b ≠ c ∧ r < k then
    let d := liftDigit p b c v g
    let fe := liftStepPairOpt p k m e d r
    liftStepCostOpt p k d r +
      liftLoopOptMulCount p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (r + 1)
  else
    0
termination_by k - r
decreasing_by omega

/-- Unfolding equation for `liftLoopOptMulCount`. -/
theorem liftLoopOptMulCount_def (p k : ℕ) (m b g c e v : ℤ) (r : ℕ) :
    liftLoopOptMulCount p k m b g c e v r =
      if b ≠ c ∧ r < k then
        let d := liftDigit p b c v g
        let fe := liftStepPairOpt p k m e d r
        liftStepCostOpt p k d r +
          liftLoopOptMulCount p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (r + 1)
      else
        0 := by
  rw [liftLoopOptMulCount]

/-- Stopping condition for `liftLoopOptMulCount`. -/
theorem liftLoopOptMulCount_stop (p k : ℕ) (m b g c e v : ℤ) (r : ℕ)
    (h : ¬ (b ≠ c ∧ r < k)) :
    liftLoopOptMulCount p k m b g c e v r = 0 := by
  rw [liftLoopOptMulCount_def, ite_eq_right h]

/-- Single iteration step of `liftLoopOptMulCount`. -/
theorem liftLoopOptMulCount_step (p k : ℕ) (m b g c e v : ℤ) (r : ℕ)
    (hbc : b ≠ c) (hrk : r < k) :
    liftLoopOptMulCount p k m b g c e v r =
      let d := liftDigit p b c v g
      let fe := liftStepPairOpt p k m e d r
      liftStepCostOpt p k d r +
        liftLoopOptMulCount p k m b g ((c * fe.1) % m) fe.2 (v * (p : ℤ)) (r + 1) := by
  rw [liftLoopOptMulCount_def, ite_eq_left ⟨hbc, hrk⟩]

/-- Total modular multiplications modulo `p ^ k` executed by `discreteLogLiftCore`. -/
def discreteLogLiftMulCountCore (opt : Bool) (s : ℕ) (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : ℕ :=
  let m : ℤ := (p : ℤ) ^ k
  let z' : ℕ := z % s
  let a' : ℤ := a % m
  let b' : ℤ := b % m
  let c0 : ℤ := (a' ^ z') % m
  let e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ s) % m
  let hr := valuationLoop p k (e0 - 1) 0
  let h : ℤ := hr.1
  let r : ℕ := hr.2
  let v : ℤ := (p : ℤ) ^ r
  let prelim := prelimMulCount p s z
  if (b' - c0) % v ≠ 0 then
    if 2 < p ∨ (b' - a') % v ≠ 0 then
      prelim
    else
      let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
      prelim +
        if opt then liftLoopOptMulCount p k m b' g a' e0 v r
        else liftLoopMulCount p k m b' g a' e0 v r
  else
    let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
    prelim +
      if opt then liftLoopOptMulCount p k m b' g c0 e0 v r
      else liftLoopMulCount p k m b' g c0 e0 v r

/-- Unfolding equation for `discreteLogLiftMulCountCore`. -/
theorem discreteLogLiftMulCountCore_def (opt : Bool) (s : ℕ) (a : ℤ) (z : ℕ) (b : ℤ)
    (p k : ℕ) :
    discreteLogLiftMulCountCore opt s a z b p k =
      let m : ℤ := (p : ℤ) ^ k
      let z' : ℕ := z % s
      let a' : ℤ := a % m
      let b' : ℤ := b % m
      let c0 : ℤ := (a' ^ z') % m
      let e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ s) % m
      let hr := valuationLoop p k (e0 - 1) 0
      let h : ℤ := hr.1
      let r : ℕ := hr.2
      let v : ℤ := (p : ℤ) ^ r
      let prelim := prelimMulCount p s z
      if (b' - c0) % v ≠ 0 then
        if 2 < p ∨ (b' - a') % v ≠ 0 then
          prelim
        else
          let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
          prelim +
            if opt then liftLoopOptMulCount p k m b' g a' e0 v r
            else liftLoopMulCount p k m b' g a' e0 v r
      else
        let g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
        prelim +
          if opt then liftLoopOptMulCount p k m b' g c0 e0 v r
          else liftLoopMulCount p k m b' g c0 e0 v r := by rfl

/-- Total modular multiplications modulo `p ^ k` executed by `discreteLogLift`. -/
def discreteLogLiftMulCount (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : ℕ :=
  discreteLogLiftMulCountCore false (p - 1) a z b p k

/-- Unfolding equation for `discreteLogLiftMulCount`. -/
theorem discreteLogLiftMulCount_def (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) :
    discreteLogLiftMulCount a z b p k =
      discreteLogLiftMulCountCore false (p - 1) a z b p k := by rfl

/-- Total modular multiplications modulo `p ^ k` executed by `discreteLogLiftOpt`. -/
def discreteLogLiftOptMulCount (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) : ℕ :=
  discreteLogLiftMulCountCore true (p - 1) a z b p k

/-- Unfolding equation for `discreteLogLiftOptMulCount`. -/
theorem discreteLogLiftOptMulCount_def (a : ℤ) (z : ℕ) (b : ℤ) (p k : ℕ) :
    discreteLogLiftOptMulCount a z b p k =
      discreteLogLiftMulCountCore true (p - 1) a z b p k := by rfl

end Papers.arxiv_2505_07434
