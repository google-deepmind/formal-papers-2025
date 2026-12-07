module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, "Semantics of Instability in Networked
Control", arXiv:2501.13226 (v2), https://arxiv.org/abs/2501.13226. Original paper copyright (c)
2025 Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_13226.TrajectoryObjective

/-!
# Induced DTMC Parameters and Stationary Distribution (Proposition 1)

This module formalizes Section III.B.1 (line 361) and Proposition 1 (Eqs. (7)–(9)) of Kriouile,
Assaad, and Soleymani (`arXiv:2501.13226v2`):

* The six one-step DTMC increment parameters `dtmcA`, `dtmcB`, `dtmcC`, `dtmcD`, `dtmcE`, `dtmcF`
  under a multi-threshold policy `(n₁, n₂)`, together with `dtmcFPaper` recording the literal
  line-361 formula `(1 - r₀)(1 - ρ)`.
* The closed-form stationary distribution `stationaryZeroProb` and `stationaryDist` across all
  three threshold regimes (`n₁, n₂ > 0`; `n₁ = 0, n₂ > 0`; `n₁ = n₂ = 0`), plus `paperZeroCaseDist`.
* Normalization `tsum_stationaryDist`, full balance `stationaryDist_balance`, the induced
  stationary `PMF` and `Measure`, and kernel invariance `aosiPolicyKernel_bind_stationaryMeasure`
  (using geometric series helpers `tsum_geom_of_nonneg_lt_one` and `tsum_mul_geom`).

## Main declarations

* `Papers.arxiv_2501_13226.dtmcA`, `Papers.arxiv_2501_13226.dtmcB`,
  `Papers.arxiv_2501_13226.dtmcC`, `Papers.arxiv_2501_13226.dtmcD`,
  `Papers.arxiv_2501_13226.dtmcE`, `Papers.arxiv_2501_13226.dtmcF`,
  `Papers.arxiv_2501_13226.dtmcFPaper`.
* `Papers.arxiv_2501_13226.stationaryZeroProb`, `Papers.arxiv_2501_13226.stationaryDist`,
  `Papers.arxiv_2501_13226.paperZeroCaseDist`,
  `Papers.arxiv_2501_13226.tsum_stationaryDist`,
  `Papers.arxiv_2501_13226.stationaryDist_balance`,
  `Papers.arxiv_2501_13226.stationaryPMF`, `Papers.arxiv_2501_13226.stationaryMeasure`,
  `Papers.arxiv_2501_13226.aosiPolicyKernel_bind_stationaryMeasure`.

## Source correspondence

`arXiv:2501.13226v2` (`main_appendix_conf.tex`), Section III.B.1 (line 361) and Proposition 1
(Eqs. (7)–(9), lines 362–415).

## Formalization notes

In Section III.B.1 (line 361), the paper writes `f = (1 - r_0)(1 - ρ)` for the transition
probability `Pr(s(t+1) = 1 | s(t) = 0, δ(t) = 2)`, omitting the stabilization factor `q`;
Section II.B (line 250) gives the true value `f = (1 - r_0)(1 - ρ q)` (`dtmcF`), while
`dtmcFPaper` and `paperZeroCaseDist` retain the literal line-361 expression. See `README.md` for
this note and Proposition 1's case-header typos.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13226

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### DTMC Parameters Under Multi-Threshold Policies -/

/-- DTMC increment probability `a = r₁` at positive AoSI under idle action `δ = 0`. -/
@[nolint defsWithUnderscore]
def dtmcA (r₁ : ℝ) : ℝ := r₁

theorem dtmcA_def (r₁ : ℝ) : dtmcA r₁ = r₁ := by unfold dtmcA; rfl

/-- DTMC increment probability `b = r₁ (1 - ρ p)` at positive AoSI under compressed action `1`. -/
@[nolint defsWithUnderscore]
def dtmcB (r₁ ρ p : ℝ) : ℝ := r₁ * (1 - ρ * p)

theorem dtmcB_def (r₁ ρ p : ℝ) : dtmcB r₁ ρ p = r₁ * (1 - ρ * p) := by unfold dtmcB; rfl

/-- DTMC increment probability `c = r₁ (1 - ρ q)` at positive AoSI under uncompressed action `2`. -/
@[nolint defsWithUnderscore]
def dtmcC (r₁ ρ q : ℝ) : ℝ := r₁ * (1 - ρ * q)

theorem dtmcC_def (r₁ ρ q : ℝ) : dtmcC r₁ ρ q = r₁ * (1 - ρ * q) := by unfold dtmcC; rfl

/-- DTMC increment probability `d = 1 - r₀` from AoSI `0` under idle action `δ = 0`. -/
@[nolint defsWithUnderscore]
def dtmcD (r₀ : ℝ) : ℝ := 1 - r₀

theorem dtmcD_def (r₀ : ℝ) : dtmcD r₀ = 1 - r₀ := by unfold dtmcD; rfl

/-- DTMC increment probability `e = (1 - r₀)(1 - ρ p)` from AoSI `0` under compressed action `1`. -/
@[nolint defsWithUnderscore]
def dtmcE (r₀ ρ p : ℝ) : ℝ := (1 - r₀) * (1 - ρ * p)

theorem dtmcE_def (r₀ ρ p : ℝ) : dtmcE r₀ ρ p = (1 - r₀) * (1 - ρ * p) := by unfold dtmcE; rfl

/-- True DTMC increment probability `f = (1 - r₀)(1 - ρ q)` from AoSI `0` under uncompressed
action `δ = 2` (Section II.B, line 250). -/
@[nolint defsWithUnderscore]
def dtmcF (r₀ ρ q : ℝ) : ℝ := (1 - r₀) * (1 - ρ * q)

theorem dtmcF_def (r₀ ρ q : ℝ) : dtmcF r₀ ρ q = (1 - r₀) * (1 - ρ * q) := by unfold dtmcF; rfl

/-- Typographical expression `f_paper = (1 - r₀)(1 - ρ)` written in Section III.B.1 (line 361)
for the `n₁ = n₂ = 0` regime. -/
@[nolint defsWithUnderscore]
def dtmcFPaper (r₀ ρ : ℝ) : ℝ := (1 - r₀) * (1 - ρ)

theorem dtmcFPaper_def (r₀ ρ : ℝ) : dtmcFPaper r₀ ρ = (1 - r₀) * (1 - ρ) := by
  unfold dtmcFPaper; rfl

private theorem one_sub_mul_nonneg {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₁ : y ≤ 1) :
    0 ≤ 1 - x * y := by nlinarith

private theorem one_sub_mul_le_one {x y : ℝ} (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y) :
    1 - x * y ≤ 1 := by nlinarith

/-- Nonnegativity of `dtmcB r₁ ρ p` for `0 ≤ r₁`, `0 ≤ ρ ≤ 1`, and `p ≤ 1`. -/
theorem dtmcB_nonneg {r₁ ρ p : ℝ} (hr₁ : 0 ≤ r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) :
    0 ≤ dtmcB r₁ ρ p := mul_nonneg hr₁ (one_sub_mul_nonneg hρ₀ hρ₁ hp₁)

/-- Strict upper bound `dtmcB r₁ ρ p < 1` for `0 ≤ r₁ < 1` and `0 ≤ ρ, p`. -/
theorem dtmcB_lt_one {r₁ ρ p : ℝ} (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hρ₀ : 0 ≤ ρ) (hp₀ : 0 ≤ p) :
    dtmcB r₁ ρ p < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right hr₁ (one_sub_mul_le_one hρ₀ hp₀)) hr₁lt

/-- Nonnegativity of `dtmcC r₁ ρ q` for `0 ≤ r₁`, `0 ≤ ρ ≤ 1`, and `q ≤ 1`. -/
theorem dtmcC_nonneg {r₁ ρ q : ℝ} (hr₁ : 0 ≤ r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hq₁ : q ≤ 1) :
    0 ≤ dtmcC r₁ ρ q := mul_nonneg hr₁ (one_sub_mul_nonneg hρ₀ hρ₁ hq₁)

/-- Strict upper bound `dtmcC r₁ ρ q < 1` for `0 ≤ r₁ < 1` and `0 ≤ ρ, q`. -/
theorem dtmcC_lt_one {r₁ ρ q : ℝ} (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hρ₀ : 0 ≤ ρ) (hq₀ : 0 ≤ q) :
    dtmcC r₁ ρ q < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right hr₁ (one_sub_mul_le_one hρ₀ hq₀)) hr₁lt

/-- Nonnegativity of `dtmcD r₀` for `r₀ ≤ 1`. -/
theorem dtmcD_nonneg {r₀ : ℝ} (hr₀₁ : r₀ ≤ 1) : 0 ≤ dtmcD r₀ := sub_nonneg.mpr hr₀₁

/-- Nonnegativity of `dtmcE r₀ ρ p` for `r₀ ≤ 1`, `0 ≤ ρ ≤ 1`, and `p ≤ 1`. -/
theorem dtmcE_nonneg {r₀ ρ p : ℝ} (hr₀₁ : r₀ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) :
    0 ≤ dtmcE r₀ ρ p := mul_nonneg (sub_nonneg.mpr hr₀₁) (one_sub_mul_nonneg hρ₀ hρ₁ hp₁)

/-- Nonnegativity of `dtmcF r₀ ρ q` for `r₀ ≤ 1`, `0 ≤ ρ ≤ 1`, and `q ≤ 1`. -/
theorem dtmcF_nonneg {r₀ ρ q : ℝ} (hr₀₁ : r₀ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hq₁ : q ≤ 1) :
    0 ≤ dtmcF r₀ ρ q := mul_nonneg (sub_nonneg.mpr hr₀₁) (one_sub_mul_nonneg hρ₀ hρ₁ hq₁)

/-- At state `0`, when `0 < n₁`, the increment probability under `multiThresholdPolicy n₁ n₂`
equals `dtmcD r₀`. -/
theorem aosiIncrementProb_multiThreshold_zero_of_pos (r₀ r₁ ρ p q : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) :
    aosiIncrementProb r₀ r₁ ρ p q 0 (multiThresholdPolicy n₁ n₂ 0) = dtmcD r₀ := by
  rw [multiThresholdPolicy_of_lt n₁ n₂ hn₁, aosiIncrementProb_zero_zero, dtmcD_def]

/-- At state `0`, when `n₁ = 0` and `0 < n₂`, the increment probability under
`multiThresholdPolicy n₁ n₂` equals `dtmcE r₀ ρ p`. -/
theorem aosiIncrementProb_multiThreshold_zero_of_zero_pos (r₀ r₁ ρ p q : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : n₁ = 0) (hn₂ : 0 < n₂) :
    aosiIncrementProb r₀ r₁ ρ p q 0 (multiThresholdPolicy n₁ n₂ 0) = dtmcE r₀ ρ p := by
  rw [multiThresholdPolicy_of_ge_of_lt n₁ n₂ (by omega) hn₂, aosiIncrementProb_zero_one, dtmcE_def]
  ring

/-- At state `0`, when `n₁ = 0` and `n₂ = 0`, the increment probability under
`multiThresholdPolicy n₁ n₂` equals `dtmcF r₀ ρ q`. -/
theorem aosiIncrementProb_multiThreshold_zero_of_zero_zero (r₀ r₁ ρ p q : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : n₁ = 0) (hn₂ : n₂ = 0) :
    aosiIncrementProb r₀ r₁ ρ p q 0 (multiThresholdPolicy n₁ n₂ 0) = dtmcF r₀ ρ q := by
  rw [multiThresholdPolicy_of_ge n₁ n₂ (by omega) (by omega), aosiIncrementProb_zero_two, dtmcF_def]
  ring

/-- At `0 < s < n₁`, the increment probability under `multiThresholdPolicy n₁ n₂` is `dtmcA r₁`. -/
theorem aosiIncrementProb_multiThreshold_of_pos_lt (r₀ r₁ ρ p q : ℝ) {n₁ n₂ s : ℕ}
    (hs : 0 < s) (hs₁ : s < n₁) :
    aosiIncrementProb r₀ r₁ ρ p q s (multiThresholdPolicy n₁ n₂ s) = dtmcA r₁ := by
  rw [multiThresholdPolicy_of_lt n₁ n₂ hs₁, aosiIncrementProb_of_pos_zero r₀ r₁ ρ p q hs, dtmcA_def]

/-- At `0 < s` with `n₁ ≤ s < n₂`, the increment probability under `multiThresholdPolicy n₁ n₂`
is `dtmcB r₁ ρ p`. -/
theorem aosiIncrementProb_multiThreshold_of_pos_ge_lt (r₀ r₁ ρ p q : ℝ) {n₁ n₂ s : ℕ}
    (hs : 0 < s) (hs₁ : n₁ ≤ s) (hs₂ : s < n₂) :
    aosiIncrementProb r₀ r₁ ρ p q s (multiThresholdPolicy n₁ n₂ s) = dtmcB r₁ ρ p := by
  rw [multiThresholdPolicy_of_ge_of_lt n₁ n₂ hs₁ hs₂,
    aosiIncrementProb_of_pos_one r₀ r₁ ρ p q hs, dtmcB_def]; ring

/-- At `0 < s` with `n₁ ≤ n₂ ≤ s`, the increment probability under `multiThresholdPolicy n₁ n₂`
is `dtmcC r₁ ρ q`. -/
theorem aosiIncrementProb_multiThreshold_of_pos_ge (r₀ r₁ ρ p q : ℝ) {n₁ n₂ s : ℕ}
    (hs : 0 < s) (hn : n₁ ≤ n₂) (hs₂ : n₂ ≤ s) :
    aosiIncrementProb r₀ r₁ ρ p q s (multiThresholdPolicy n₁ n₂ s) = dtmcC r₁ ρ q := by
  rw [multiThresholdPolicy_of_ge n₁ n₂ hn hs₂,
    aosiIncrementProb_of_pos_two r₀ r₁ ρ p q hs, dtmcC_def]; ring

/-! ### Proposition 1: Stationary Distribution of the Induced DTMC -/

/-- Stationary probability `u_n(0)` of the zero-AoSI state under multi-threshold policy `(n₁, n₂)`
(Proposition 1, Eqs. (7)–(9)). -/
@[nolint defsWithUnderscore]
def stationaryZeroProb (r₀ r₁ ρ p q : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
  let d := dtmcD r₀; let e := dtmcE r₀ ρ p; let f := dtmcF r₀ ρ q
  if 0 < n₁ ∧ 0 < n₂ then
    (1 - a) * (1 - b) * (1 - c) /
      ((1 - a + d) * (1 - c) * (1 - b) + (1 - c) * (b - a) * d * a ^ (n₁ - 1) +
        d * (1 - a) * (c - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1))
  else if n₁ = 0 ∧ 0 < n₂ then
    (1 - b) * (1 - c) / ((1 - b + e) * (1 - c) + (c - b) * e * b ^ (n₂ - 1))
  else
    (1 - c) / (1 - c + f)

theorem stationaryZeroProb_def (r₀ r₁ ρ p q : ℝ) (n₁ n₂ : ℕ) :
    stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ =
      let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
      let d := dtmcD r₀; let e := dtmcE r₀ ρ p; let f := dtmcF r₀ ρ q
      if 0 < n₁ ∧ 0 < n₂ then
        (1 - a) * (1 - b) * (1 - c) /
          ((1 - a + d) * (1 - c) * (1 - b) + (1 - c) * (b - a) * d * a ^ (n₁ - 1) +
            d * (1 - a) * (c - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1))
      else if n₁ = 0 ∧ 0 < n₂ then
        (1 - b) * (1 - c) / ((1 - b + e) * (1 - c) + (c - b) * e * b ^ (n₂ - 1))
      else
        (1 - c) / (1 - c + f) := by
  unfold stationaryZeroProb; rfl

/-- Stationary distribution `u_n(i)` of the AoSI Markov chain under multi-threshold policy
`(n₁, n₂)` (Proposition 1, Eqs. (7)–(9)). -/
@[nolint defsWithUnderscore]
def stationaryDist (r₀ r₁ ρ p q : ℝ) (n₁ n₂ i : ℕ) : ℝ :=
  let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
  let d := dtmcD r₀; let e := dtmcE r₀ ρ p; let f := dtmcF r₀ ρ q
  let u₀ := stationaryZeroProb r₀ r₁ ρ p q n₁ n₂
  if i = 0 then u₀
  else if 0 < n₁ ∧ 0 < n₂ then
    if i ≤ n₁ then d * a ^ (i - 1) * u₀
    else if i ≤ n₂ then d * a ^ (n₁ - 1) * b ^ (i - n₁) * u₀
    else d * a ^ (n₁ - 1) * b ^ (n₂ - n₁) * c ^ (i - n₂) * u₀
  else if n₁ = 0 ∧ 0 < n₂ then
    if i ≤ n₂ then e * b ^ (i - 1) * u₀ else e * b ^ (n₂ - 1) * c ^ (i - n₂) * u₀
  else f * c ^ (i - 1) * u₀

theorem stationaryDist_def (r₀ r₁ ρ p q : ℝ) (n₁ n₂ i : ℕ) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
      let d := dtmcD r₀; let e := dtmcE r₀ ρ p; let f := dtmcF r₀ ρ q
      let u₀ := stationaryZeroProb r₀ r₁ ρ p q n₁ n₂
      if i = 0 then u₀
      else if 0 < n₁ ∧ 0 < n₂ then
        if i ≤ n₁ then d * a ^ (i - 1) * u₀
        else if i ≤ n₂ then d * a ^ (n₁ - 1) * b ^ (i - n₁) * u₀
        else d * a ^ (n₁ - 1) * b ^ (n₂ - n₁) * c ^ (i - n₂) * u₀
      else if n₁ = 0 ∧ 0 < n₂ then
        if i ≤ n₂ then e * b ^ (i - 1) * u₀ else e * b ^ (n₂ - 1) * c ^ (i - n₂) * u₀
      else f * c ^ (i - 1) * u₀ := by
  unfold stationaryDist; rfl

@[simp] theorem stationaryDist_zero (r₀ r₁ ρ p q : ℝ) (n₁ n₂ : ℕ) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ 0 = stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  simp [stationaryDist]

/-- Closed form of `stationaryZeroProb` when `0 < n₁` and `0 < n₂`. -/
theorem stationaryZeroProb_of_pos (r₀ r₁ ρ p q : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ =
      (1 - dtmcA r₁) * (1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) /
        ((1 - dtmcA r₁ + dtmcD r₀) * (1 - dtmcC r₁ ρ q) * (1 - dtmcB r₁ ρ p) +
          (1 - dtmcC r₁ ρ q) * (dtmcB r₁ ρ p - dtmcA r₁) * dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) +
          dtmcD r₀ * (1 - dtmcA r₁) * (dtmcC r₁ ρ q - dtmcB r₁ ρ p) *
            dtmcB r₁ ρ p ^ (n₂ - n₁) * dtmcA r₁ ^ (n₁ - 1)) := by
  rw [stationaryZeroProb_def]; simp only [hn₁, hn₂, and_self, ↓reduceIte]

/-- Closed form of `stationaryZeroProb` when `n₁ = 0` and `0 < n₂`. -/
theorem stationaryZeroProb_of_zero_pos (r₀ r₁ ρ p q : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : n₁ = 0) (hn₂ : 0 < n₂) :
    stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ =
      (1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) /
        ((1 - dtmcB r₁ ρ p + dtmcE r₀ ρ p) * (1 - dtmcC r₁ ρ q) +
          (dtmcC r₁ ρ q - dtmcB r₁ ρ p) * dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1)) := by
  rw [stationaryZeroProb_def]
  simp only [hn₁, lt_self_iff_false, false_and, ↓reduceIte, hn₂, and_self]

/-- Closed form of `stationaryZeroProb` when `n₁ = 0` and `n₂ = 0`. -/
theorem stationaryZeroProb_of_zero_zero (r₀ r₁ ρ p q : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : n₁ = 0) (hn₂ : n₂ = 0) :
    stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ =
      (1 - dtmcC r₁ ρ q) / (1 - dtmcC r₁ ρ q + dtmcF r₀ ρ q) := by
  rw [stationaryZeroProb_def]
  simp only [hn₁, hn₂, lt_self_iff_false, true_and, and_self, ↓reduceIte]

/-- Branch `0 < i ≤ n₁` of `stationaryDist` when `0 < n₁ ≤ n₂`. -/
theorem stationaryDist_of_pos_le (r₀ r₁ ρ p q : ℝ) {n₁ n₂ i : ℕ}
    (hn₁ : 0 < n₁) (hn : n₁ ≤ n₂) (hi₀ : 0 < i) (hi₁ : i ≤ n₁) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      dtmcD r₀ * dtmcA r₁ ^ (i - 1) * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  rw [stationaryDist_def]
  simp only [hi₀.ne', ↓reduceIte, hn₁, lt_of_lt_of_le hn₁ hn, and_self, hi₁]

/-- Branch `n₁ < i ≤ n₂` of `stationaryDist` when `0 < n₁`. -/
theorem stationaryDist_of_pos_gt_le (r₀ r₁ ρ p q : ℝ) {n₁ n₂ i : ℕ}
    (hn₁ : 0 < n₁) (hi₁ : n₁ < i) (hi₂ : i ≤ n₂) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (i - n₁) *
        stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  rw [stationaryDist_def]
  simp only [show i ≠ 0 by omega, ↓reduceIte, hn₁, lt_of_lt_of_le (lt_trans hn₁ hi₁) hi₂,
    and_self, not_le.mpr hi₁, hi₂]

/-- Branch `n₂ < i` of `stationaryDist` when `0 < n₁ ≤ n₂`. -/
theorem stationaryDist_of_pos_gt (r₀ r₁ ρ p q : ℝ) {n₁ n₂ i : ℕ}
    (hn₁ : 0 < n₁) (hn : n₁ ≤ n₂) (hi₂ : n₂ < i) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) * dtmcC r₁ ρ q ^ (i - n₂) *
        stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  rw [stationaryDist_def]
  simp only [show i ≠ 0 by omega, ↓reduceIte, hn₁, lt_of_lt_of_le hn₁ hn, and_self,
    show ¬(i ≤ n₁) by omega, not_le.mpr hi₂]

/-- Branch `0 < i ≤ n₂` of `stationaryDist` when `n₁ = 0` and `0 < n₂`. -/
theorem stationaryDist_of_zero_pos_le (r₀ r₁ ρ p q : ℝ) {n₁ n₂ i : ℕ}
    (hn₁ : n₁ = 0) (hn₂ : 0 < n₂) (hi₀ : 0 < i) (hi₂ : i ≤ n₂) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (i - 1) * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  rw [stationaryDist_def]
  simp only [hi₀.ne', ↓reduceIte, hn₁, lt_self_iff_false, false_and, hn₂, and_self, hi₂]

/-- Branch `n₂ < i` of `stationaryDist` when `n₁ = 0` and `0 < n₂`. -/
theorem stationaryDist_of_zero_pos_gt (r₀ r₁ ρ p q : ℝ) {n₁ n₂ i : ℕ}
    (hn₁ : n₁ = 0) (hn₂ : 0 < n₂) (hi₂ : n₂ < i) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q ^ (i - n₂) *
        stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  rw [stationaryDist_def]
  simp only [show i ≠ 0 by omega, ↓reduceIte, hn₁, lt_self_iff_false, false_and, hn₂,
    and_self, not_le.mpr hi₂]

/-- Branch `0 < i` of `stationaryDist` when `n₁ = 0` and `n₂ = 0`. -/
theorem stationaryDist_of_zero_zero_pos (r₀ r₁ ρ p q : ℝ) {n₁ n₂ i : ℕ}
    (hn₁ : n₁ = 0) (hn₂ : n₂ = 0) (hi₀ : 0 < i) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      dtmcF r₀ ρ q * dtmcC r₁ ρ q ^ (i - 1) * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  rw [stationaryDist_def]
  simp only [hi₀.ne', ↓reduceIte, hn₁, hn₂, lt_self_iff_false, true_and, and_self]

/-- Literal line-361 expression for `u_(0,0)(i)` using `dtmcFPaper r₀ ρ = (1 - r₀)(1 - ρ)`. -/
@[nolint defsWithUnderscore]
def paperZeroCaseDist (r₀ r₁ ρ q : ℝ) (i : ℕ) : ℝ :=
  let c := dtmcC r₁ ρ q; let fp := dtmcFPaper r₀ ρ; let u₀ := (1 - c) / (1 - c + fp)
  if i = 0 then u₀ else fp * c ^ (i - 1) * u₀

theorem paperZeroCaseDist_def (r₀ r₁ ρ q : ℝ) (i : ℕ) :
    paperZeroCaseDist r₀ r₁ ρ q i =
      let c := dtmcC r₁ ρ q; let fp := dtmcFPaper r₀ ρ; let u₀ := (1 - c) / (1 - c + fp)
      if i = 0 then u₀ else fp * c ^ (i - 1) * u₀ := by
  unfold paperZeroCaseDist; rfl

/-- Finite geometric series formula `∑_{k < N} x^k = (1 - x^N) / (1 - x)` for `x ≠ 1`. -/
theorem geom_finset_sum_eq {x : ℝ} (hx : x ≠ 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, x ^ k) = (1 - x ^ N) / (1 - x) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx.symm)]
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- Finite arithmetic-geometric series formula `∑_{k < N} (k + 1) x^k` for `x ≠ 1`. -/
theorem arith_geom_finset_sum_eq {x : ℝ} (hx : x ≠ 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k) =
      (x ^ (N + 1) * (N : ℝ) - (N : ℝ) * x ^ N - x ^ N + 1) / (1 - x) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hx.symm))]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

/-- Infinite geometric series `∑' k, x^k = 1 / (1 - x)` for `0 ≤ x < 1`. -/
theorem tsum_geom_of_nonneg_lt_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    (∑' k : ℕ, x ^ k) = 1 / (1 - x) := by
  rw [tsum_geometric_of_lt_one hx₀ hx₁, one_div]

private theorem hasSum_coe_mul_geom {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * x ^ k) (x / (1 - x) ^ 2) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hx₀] using
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hx₀]; exact hx₁)

/-- Summability of `k ↦ (k + 1) x^k` for `0 ≤ x < 1`. -/
theorem summable_succ_mul_geom {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * x ^ k) := by
  simpa [add_mul] using (hasSum_coe_mul_geom hx₀ hx₁).summable.add
    (summable_geometric_of_lt_one hx₀ hx₁)

/-- Infinite shifted arithmetic-geometric series `∑' k, (k + 1) x^k = 1 / (1 - x)^2`. -/
theorem tsum_succ_mul_geom {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ k) = 1 / (1 - x) ^ 2 := by
  calc
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ k) =
        (∑' k : ℕ, (k : ℝ) * x ^ k) + ∑' k : ℕ, x ^ k := by
      simpa [add_mul] using
        (hasSum_coe_mul_geom hx₀ hx₁).summable.tsum_add (summable_geometric_of_lt_one hx₀ hx₁)
    _ = x / (1 - x) ^ 2 + 1 / (1 - x) := by
      rw [(hasSum_coe_mul_geom hx₀ hx₁).tsum_eq, tsum_geom_of_nonneg_lt_one hx₀ hx₁]
    _ = 1 / (1 - x) ^ 2 := by field_simp [sub_ne_zero.mpr hx₁.ne']; ring

/-- Infinite offset arithmetic-geometric series `∑' k, (k + M) x^k = (-x M + M + x) / (1 - x)^2`. -/
theorem tsum_nat_add_mul_geom {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (M : ℕ) :
    (∑' k : ℕ, ((k + M : ℕ) : ℝ) * x ^ k) = (-x * (M : ℝ) + (M : ℝ) + x) / (1 - x) ^ 2 := by
  have hrew : (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) * x ^ k) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * x ^ k + ((M : ℝ) - 1) * x ^ k := by
    funext k; push_cast; ring
  rw [hrew, (summable_succ_mul_geom hx₀ hx₁).tsum_add
      ((summable_geometric_of_lt_one hx₀ hx₁).mul_left _),
    tsum_succ_mul_geom hx₀ hx₁, tsum_mul_left, tsum_geom_of_nonneg_lt_one hx₀ hx₁]
  field_simp [sub_ne_zero.mpr hx₁.ne']; ring

/-- Scaled finite geometric sum helper. -/
theorem sum_range_mul_geom {f : ℕ → ℝ} {c x : ℝ} (hx : x ≠ 1) (N : ℕ)
    (h : ∀ k < N, f k = c * x ^ k) : (∑ k ∈ Finset.range N, f k) = c * ((1 - x ^ N) / (1 - x)) := by
  rw [← geom_finset_sum_eq hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- Scaled infinite geometric sum helper. -/
theorem tsum_mul_geom {f : ℕ → ℝ} {c x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (h : ∀ k : ℕ, f k = c * x ^ k) : (∑' k : ℕ, f k) = c * (1 / (1 - x)) := by
  rw [← tsum_geom_of_nonneg_lt_one hx₀ hx₁, ← tsum_mul_left]; exact tsum_congr h

/-- Scaled finite arithmetic-geometric sum helper. -/
theorem sum_range_mul_arith_geom {f : ℕ → ℝ} {c x : ℝ} (hx : x ≠ 1) (N : ℕ)
    (h : ∀ k < N, f k = c * (((k + 1 : ℕ) : ℝ) * x ^ k)) :
    (∑ k ∈ Finset.range N, f k) =
      c * ((x ^ (N + 1) * (N : ℝ) - (N : ℝ) * x ^ N - x ^ N + 1) / (1 - x) ^ 2) := by
  rw [← arith_geom_finset_sum_eq hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_range.mp hk)

private theorem denom_case1_eq {a b c d : ℝ} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    {n₁ : ℕ} (hn₁ : 0 < n₁) (n₂ : ℕ) :
    (1 - a + d) * (1 - c) * (1 - b) + (1 - c) * (b - a) * d * a ^ (n₁ - 1) +
      d * (1 - a) * (c - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1) =
    (1 - a) * (1 - b) * (1 - c) *
      (1 + d * (1 - a ^ n₁) / (1 - a) +
        d * a ^ (n₁ - 1) * b * (1 - b ^ (n₂ - n₁)) / (1 - b) +
        d * a ^ (n₁ - 1) * b ^ (n₂ - n₁) * c / (1 - c)) := by
  have ha_pow : a ^ n₁ = a * a ^ (n₁ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn₁, pow_succ']
  field_simp [sub_ne_zero.mpr ha.symm, sub_ne_zero.mpr hb.symm, sub_ne_zero.mpr hc.symm]
  rw [ha_pow]; ring

/-- Positivity of the denominator in `stationaryZeroProb` and `closedFormCost` for `n₁, n₂ > 0`. -/
theorem denom_case1_pos {a b c d : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hd₀ : 0 ≤ d)
    {n₁ : ℕ} (hn₁ : 0 < n₁) (n₂ : ℕ) :
    0 < (1 - a + d) * (1 - c) * (1 - b) + (1 - c) * (b - a) * d * a ^ (n₁ - 1) +
      d * (1 - a) * (c - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1) := by
  rw [denom_case1_eq ha₁.ne hb₁.ne hc₁.ne hn₁ n₂]
  have h1a : 0 < 1 - a := sub_pos.mpr ha₁
  have h1b : 0 < 1 - b := sub_pos.mpr hb₁
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  have ha_le : 0 ≤ 1 - a ^ n₁ := sub_nonneg.mpr (pow_le_one₀ ha₀ ha₁.le)
  have hb_le : 0 ≤ 1 - b ^ (n₂ - n₁) := sub_nonneg.mpr (pow_le_one₀ hb₀ hb₁.le)
  positivity

private theorem denom_case2_eq {b c e : ℝ} (hb : b ≠ 1) (hc : c ≠ 1) {n₂ : ℕ} (hn₂ : 0 < n₂) :
    (1 - b + e) * (1 - c) + (c - b) * e * b ^ (n₂ - 1) =
    (1 - b) * (1 - c) * (1 + e * (1 - b ^ n₂) / (1 - b) + e * b ^ (n₂ - 1) * c / (1 - c)) := by
  have hb_pow : b ^ n₂ = b * b ^ (n₂ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn₂, pow_succ']
  field_simp [sub_ne_zero.mpr hb.symm, sub_ne_zero.mpr hc.symm]
  rw [hb_pow]; ring

/-- Positivity of the denominator in `stationaryZeroProb` and `closedFormCost` for
`n₁ = 0, n₂ > 0`. -/
theorem denom_case2_pos {b c e : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (he₀ : 0 ≤ e) {n₂ : ℕ} (hn₂ : 0 < n₂) :
    0 < (1 - b + e) * (1 - c) + (c - b) * e * b ^ (n₂ - 1) := by
  rw [denom_case2_eq hb₁.ne hc₁.ne hn₂]
  have h1b : 0 < 1 - b := sub_pos.mpr hb₁
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  have hb_le : 0 ≤ 1 - b ^ n₂ := sub_nonneg.mpr (pow_le_one₀ hb₀ hb₁.le)
  positivity

/-- Strict positivity of `stationaryZeroProb` for `r₀ ≤ 1`, `r₁ ∈ [0, 1)`, `ρ, p, q ∈ [0, 1]`. -/
theorem stationaryZeroProb_pos {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (n₁ n₂ : ℕ) :
    0 < stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ := by
  rw [stationaryZeroProb_def]
  have hb₀ := dtmcB_nonneg hr₁ hρ₀ hρ₁ hp₁; have hb₁ := dtmcB_lt_one hr₁ hr₁lt hρ₀ hp₀
  have hc₀ := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁; have hc₁ := dtmcC_lt_one hr₁ hr₁lt hρ₀ hq₀
  have hd₀ := dtmcD_nonneg hr₀₁; have he₀ := dtmcE_nonneg hr₀₁ hρ₀ hρ₁ hp₁
  have hf₀ := dtmcF_nonneg hr₀₁ hρ₀ hρ₁ hq₁
  split_ifs with h1 h2
  · exact div_pos (mul_pos (mul_pos (sub_pos.mpr hr₁lt) (sub_pos.mpr hb₁)) (sub_pos.mpr hc₁))
      (denom_case1_pos hr₁ hr₁lt hb₀ hb₁ hc₀ hc₁ hd₀ h1.1 n₂)
  · exact div_pos (mul_pos (sub_pos.mpr hb₁) (sub_pos.mpr hc₁))
      (denom_case2_pos hb₀ hb₁ hc₀ hc₁ he₀ h2.2)
  · have h1c : 0 < 1 - dtmcC r₁ ρ q := sub_pos.mpr hc₁
    exact div_pos h1c (by linarith)

/-- Nonnegativity of `stationaryDist` at every state `i : ℕ`. -/
theorem stationaryDist_nonneg {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (n₁ n₂ i : ℕ) :
    0 ≤ stationaryDist r₀ r₁ ρ p q n₁ n₂ i := by
  have hu₀ := (stationaryZeroProb_pos hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂).le
  have ha₀ : 0 ≤ dtmcA r₁ := hr₁; have hb₀ := dtmcB_nonneg hr₁ hρ₀ hρ₁ hp₁
  have hc₀ := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁; have hd₀ := dtmcD_nonneg hr₀₁
  have he₀ := dtmcE_nonneg hr₀₁ hρ₀ hρ₁ hp₁; have hf₀ := dtmcF_nonneg hr₀₁ hρ₀ hρ₁ hq₁
  rw [stationaryDist_def]; split_ifs <;> positivity

/-- Summability of `stationaryDist r₀ r₁ ρ p q n₁ n₂`. -/
theorem summable_stationaryDist (r₀ : ℝ) {r₁ ρ : ℝ} (p : ℝ) {q : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    Summable (stationaryDist r₀ r₁ ρ p q n₁ n₂) := by
  have hc₀ := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁; have hc₁ := dtmcC_lt_one hr₁ hr₁lt hρ₀ hq₀
  rw [← summable_nat_add_iff (n₂ + 1)]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · exact ((summable_geometric_of_lt_one hc₀ hc₁).mul_left
        (dtmcF r₀ ρ q * stationaryZeroProb r₀ r₁ ρ p q 0 0)).congr fun k ↦ by
        rw [stationaryDist_of_zero_zero_pos r₀ r₁ ρ p q rfl rfl (by omega),
          Nat.add_sub_cancel]; ring
    · exact ((summable_geometric_of_lt_one hc₀ hc₁).mul_left
        (dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q *
          stationaryZeroProb r₀ r₁ ρ p q 0 n₂)).congr fun k ↦ by
        rw [stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ (by omega),
          show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; ring
  · exact ((summable_geometric_of_lt_one hc₀ hc₁).mul_left
      (dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) * dtmcC r₁ ρ q *
        stationaryZeroProb r₀ r₁ ρ p q n₁ n₂)).congr fun k ↦ by
      rw [stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hn (by omega),
        show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; ring

/-- Splitting `∑_{i ≤ n₂} f i` into `i = 0`, `1 ≤ i ≤ n₁`, and `n₁ < i ≤ n₂` for `n₁ ≤ n₂`. -/
theorem sum_range_split_three {f : ℕ → ℝ} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (∑ i ∈ Finset.range (n₂ + 1), f i) =
      f 0 + (∑ k ∈ Finset.range n₁, f (k + 1)) +
        ∑ k ∈ Finset.range (n₂ - n₁), f (k + (n₁ + 1)) := by
  have h1 : n₂ + 1 = (n₁ + 1) + (n₂ - n₁) := by omega
  rw [h1, Finset.sum_range_add, Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range n₁, _)]
  congr 1; congr 1; exact funext fun k ↦ by congr 1; omega

/-- Normalization `∑' i, stationaryDist r₀ r₁ ρ p q n₁ n₂ i = 1`
(Proposition 1, Eqs. (7)–(9)). -/
theorem tsum_stationaryDist {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (∑' i, stationaryDist r₀ r₁ ρ p q n₁ n₂ i) = 1 := by
  have ha₁ : dtmcA r₁ < 1 := hr₁lt; have hb₀ := dtmcB_nonneg hr₁ hρ₀ hρ₁ hp₁
  have hb₁ := dtmcB_lt_one hr₁ hr₁lt hρ₀ hp₀; have hc₀ := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁
  have hc₁ := dtmcC_lt_one hr₁ hr₁lt hρ₀ hq₀
  rw [← (summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn).sum_add_tsum_nat_add (n₂ + 1)]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, stationaryDist_zero]
      rw [tsum_mul_geom (c := dtmcF r₀ ρ q * stationaryZeroProb r₀ r₁ ρ p q 0 0) hc₀ hc₁ fun k ↦ by
        rw [stationaryDist_of_zero_zero_pos r₀ r₁ ρ p q rfl rfl (by omega),
          Nat.add_sub_cancel]; ring,
        stationaryZeroProb_of_zero_zero r₀ r₁ ρ p q rfl rfl]
      have hf₀ := dtmcF_nonneg hr₀₁ hρ₀ hρ₁ hq₁; have h1c : 0 < 1 - dtmcC r₁ ρ q := sub_pos.mpr hc₁
      field_simp [h1c.ne', show 1 - dtmcC r₁ ρ q + dtmcF r₀ ρ q ≠ 0 by linarith]
    · rw [Finset.sum_range_succ', stationaryDist_zero, add_comm (∑ k ∈ Finset.range n₂, _),
        sum_range_mul_geom (c := dtmcE r₀ ρ p * stationaryZeroProb r₀ r₁ ρ p q 0 n₂)
          hb₁.ne n₂ fun k hk ↦ by
          rw [stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ (by omega) (by omega),
            Nat.add_sub_cancel]; ring,
        tsum_mul_geom (c := dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q *
          stationaryZeroProb r₀ r₁ ρ p q 0 n₂) hc₀ hc₁ fun k ↦ by
          rw [stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ (by omega),
            show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; ring,
        stationaryZeroProb_of_zero_pos r₀ r₁ ρ p q rfl hn₂,
        denom_case2_eq hb₁.ne hc₁.ne hn₂]
      have hP : (1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hb₁.ne') (sub_ne_zero.mpr hc₁.ne')
      have hS : 1 + dtmcE r₀ ρ p * (1 - dtmcB r₁ ρ p ^ n₂) / (1 - dtmcB r₁ ρ p) +
          dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q / (1 - dtmcC r₁ ρ q) ≠ 0 := by
        have h1b : 0 < 1 - dtmcB r₁ ρ p := sub_pos.mpr hb₁
        have h1c : 0 < 1 - dtmcC r₁ ρ q := sub_pos.mpr hc₁
        have hb_le : 0 ≤ 1 - dtmcB r₁ ρ p ^ n₂ := sub_nonneg.mpr (pow_le_one₀ hb₀ hb₁.le)
        have he₀ := dtmcE_nonneg hr₀₁ hρ₀ hρ₁ hp₁
        positivity
      calc
        _ = ((1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) /
              ((1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) *
                (1 + dtmcE r₀ ρ p * (1 - dtmcB r₁ ρ p ^ n₂) / (1 - dtmcB r₁ ρ p) +
                  dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q /
                    (1 - dtmcC r₁ ρ q)))) *
              (1 + dtmcE r₀ ρ p * (1 - dtmcB r₁ ρ p ^ n₂) / (1 - dtmcB r₁ ρ p) +
                dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q /
                  (1 - dtmcC r₁ ρ q)) := by ring
        _ = 1 := by rw [div_mul_cancel_left₀ hP _, inv_mul_cancel₀ hS]
  · have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hn
    rw [sum_range_split_three hn, stationaryDist_zero,
      sum_range_mul_geom (c := dtmcD r₀ * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂)
        ha₁.ne n₁ fun k hk ↦ by
        rw [stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ hn (by omega) (by omega),
          Nat.add_sub_cancel]; ring,
      sum_range_mul_geom (c := dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p *
        stationaryZeroProb r₀ r₁ ρ p q n₁ n₂) hb₁.ne (n₂ - n₁) fun k hk ↦ by
        rw [stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ (by omega) (by omega),
          show k + (n₁ + 1) - n₁ = k + 1 by omega, pow_succ]; ring,
      tsum_mul_geom (c := dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) *
        dtmcC r₁ ρ q * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂) hc₀ hc₁ fun k ↦ by
        rw [stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hn (by omega),
          show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; ring,
      stationaryZeroProb_of_pos r₀ r₁ ρ p q hn₁ hn₂,
      denom_case1_eq ha₁.ne hb₁.ne hc₁.ne hn₁ n₂]
    have hP : (1 - dtmcA r₁) * (1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha₁.ne') (sub_ne_zero.mpr hb₁.ne'))
        (sub_ne_zero.mpr hc₁.ne')
    have hS : 1 + dtmcD r₀ * (1 - dtmcA r₁ ^ n₁) / (1 - dtmcA r₁) +
        dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p *
          (1 - dtmcB r₁ ρ p ^ (n₂ - n₁)) / (1 - dtmcB r₁ ρ p) +
        dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) *
          dtmcC r₁ ρ q / (1 - dtmcC r₁ ρ q) ≠ 0 := by
      have ha₀ : 0 ≤ dtmcA r₁ := hr₁
      have h1a : 0 < 1 - dtmcA r₁ := sub_pos.mpr ha₁
      have h1b : 0 < 1 - dtmcB r₁ ρ p := sub_pos.mpr hb₁
      have h1c : 0 < 1 - dtmcC r₁ ρ q := sub_pos.mpr hc₁
      have ha_le : 0 ≤ 1 - dtmcA r₁ ^ n₁ := sub_nonneg.mpr (pow_le_one₀ ha₀ hr₁lt.le)
      have hb_le : 0 ≤ 1 - dtmcB r₁ ρ p ^ (n₂ - n₁) := sub_nonneg.mpr (pow_le_one₀ hb₀ hb₁.le)
      have hd₀ := dtmcD_nonneg hr₀₁
      positivity
    calc
      _ = ((1 - dtmcA r₁) * (1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) /
            ((1 - dtmcA r₁) * (1 - dtmcB r₁ ρ p) * (1 - dtmcC r₁ ρ q) *
              (1 + dtmcD r₀ * (1 - dtmcA r₁ ^ n₁) / (1 - dtmcA r₁) +
                dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p *
                  (1 - dtmcB r₁ ρ p ^ (n₂ - n₁)) / (1 - dtmcB r₁ ρ p) +
                dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) *
                  dtmcC r₁ ρ q / (1 - dtmcC r₁ ρ q)))) *
            (1 + dtmcD r₀ * (1 - dtmcA r₁ ^ n₁) / (1 - dtmcA r₁) +
              dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p *
                (1 - dtmcB r₁ ρ p ^ (n₂ - n₁)) / (1 - dtmcB r₁ ρ p) +
              dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) *
                dtmcC r₁ ρ q / (1 - dtmcC r₁ ρ q)) := by ring
      _ = 1 := by rw [div_mul_cancel_left₀ hP _, inv_mul_cancel₀ hS]

/-- Local forward balance `Pr(j → j + 1) * u_n(j) = u_n(j + 1)` for every `j : ℕ`. -/
theorem stationaryDist_succ_eq (r₀ r₁ ρ p q : ℝ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (j : ℕ) :
    aosiIncrementProb r₀ r₁ ρ p q j (multiThresholdPolicy n₁ n₂ j) *
        stationaryDist r₀ r₁ ρ p q n₁ n₂ j =
      stationaryDist r₀ r₁ ρ p q n₁ n₂ (j + 1) := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [aosiIncrementProb_multiThreshold_zero_of_zero_zero r₀ r₁ ρ p q rfl rfl,
          stationaryDist_zero, stationaryDist_of_zero_zero_pos r₀ r₁ ρ p q rfl rfl (by omega)]; simp
      · rw [aosiIncrementProb_multiThreshold_of_pos_ge r₀ r₁ ρ p q hj le_rfl (by omega),
          stationaryDist_of_zero_zero_pos r₀ r₁ ρ p q rfl rfl hj,
          stationaryDist_of_zero_zero_pos r₀ r₁ ρ p q rfl rfl (by omega),
          show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']; ring
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [aosiIncrementProb_multiThreshold_zero_of_zero_pos r₀ r₁ ρ p q rfl hn₂,
          stationaryDist_zero, stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ (by omega)
          (by omega)]; simp
      · by_cases hj₂ : j < n₂
        · rw [aosiIncrementProb_multiThreshold_of_pos_ge_lt r₀ r₁ ρ p q hj (by omega) hj₂,
            stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ hj (by omega),
            stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ (by omega) (by omega),
            show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']; ring
        · have hj₂' : n₂ ≤ j := not_lt.mp hj₂
          rw [aosiIncrementProb_multiThreshold_of_pos_ge r₀ r₁ ρ p q hj hn hj₂']
          rcases eq_or_lt_of_le hj₂' with rfl | hjgt
          · rw [stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ hj le_rfl,
              stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ (by omega),
              Nat.add_sub_cancel_left, pow_one]; ring
          · rw [stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ hjgt,
              stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ (by omega),
              show j + 1 - n₂ = (j - n₂) + 1 by omega, pow_succ']; ring
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [aosiIncrementProb_multiThreshold_zero_of_pos r₀ r₁ ρ p q hn₁, stationaryDist_zero,
        stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ hn (by omega) (by omega)]; simp
    · by_cases hj₁ : j < n₁
      · rw [aosiIncrementProb_multiThreshold_of_pos_lt r₀ r₁ ρ p q hj hj₁,
          stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ hn hj (by omega),
          stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ hn (by omega) (by omega),
          show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']; ring
      · have hj₁' : n₁ ≤ j := not_lt.mp hj₁
        by_cases hj₂ : j < n₂
        · rw [aosiIncrementProb_multiThreshold_of_pos_ge_lt r₀ r₁ ρ p q hj hj₁' hj₂]
          rcases eq_or_lt_of_le hj₁' with rfl | hj₁gt
          · rw [stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ hn hj le_rfl,
              stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ (by omega) (by omega),
              Nat.add_sub_cancel_left, pow_one]; ring
          · rw [stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ hj₁gt (by omega),
              stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ (by omega) (by omega),
              show j + 1 - n₁ = (j - n₁) + 1 by omega, pow_succ']; ring
        · have hj₂' : n₂ ≤ j := not_lt.mp hj₂
          rw [aosiIncrementProb_multiThreshold_of_pos_ge r₀ r₁ ρ p q hj hn hj₂']
          rcases eq_or_lt_of_le hj₂' with rfl | hj₂gt
          · rcases eq_or_lt_of_le hn with rfl | hlt
            · rw [stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ le_rfl hj le_rfl,
                stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ le_rfl (by omega),
                Nat.sub_self, pow_zero, Nat.add_sub_cancel_left, pow_one]; ring
            · rw [stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ hlt le_rfl,
                stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hlt.le (by omega),
                Nat.add_sub_cancel_left, pow_one]; ring
          · rw [stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hn hj₂gt,
              stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hn (by omega),
              show j + 1 - n₂ = (j - n₂) + 1 by omega, pow_succ']; ring

/-- Full balance equation (line 413 of `main_appendix_conf.tex`) for `stationaryDist`:
`u_n(i) = ∑' j, Pr(j → i | π_n(j)) u_n(j)` for every `i : ℕ`. -/
theorem stationaryDist_balance {r₀ r₁ ρ p q : ℝ} (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i : ℕ) :
    stationaryDist r₀ r₁ ρ p q n₁ n₂ i =
      ∑' j, aosiTransProb r₀ r₁ ρ p q j (multiThresholdPolicy n₁ n₂ j) i *
        stationaryDist r₀ r₁ ρ p q n₁ n₂ j := by
  let σ := multiThresholdPolicy n₁ n₂; let u := stationaryDist r₀ r₁ ρ p q n₁ n₂
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hsum_u : Summable u := summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
    have hterm : (fun j : ℕ ↦ aosiTransProb r₀ r₁ ρ p q j (σ j) 0 * u j) =
        fun j : ℕ ↦ u j - u (j + 1) := funext fun j ↦ by
      rw [aosiTransProb_zero, aosiResetProb_def, sub_mul, one_mul,
        stationaryDist_succ_eq r₀ r₁ ρ p q hn j]
    rw [hterm, hsum_u.tsum_sub ((summable_nat_add_iff 1).mpr hsum_u), hsum_u.tsum_eq_zero_add]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [tsum_eq_single k]
    · rw [aosiTransProb_succ, stationaryDist_succ_eq r₀ r₁ ρ p q hn k]
    · intro j hj
      rw [aosiTransProb_of_ne r₀ r₁ ρ p q (σ j) (by omega) (Nat.succ_ne_zero k), zero_mul]

/-! ### Stationary PMF and Measure-Theoretic Kernel Invariance -/

/-- Stationary probability mass function on `ℕ` induced by `stationaryDist`. -/
@[nolint defsWithUnderscore]
def stationaryPMF (r₀ r₁ ρ p q : ℝ) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : PMF ℕ :=
  ⟨fun i ↦ ENNReal.ofReal (stationaryDist r₀ r₁ ρ p q n₁ n₂ i),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂)
        (summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn),
        tsum_stationaryDist hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn, ENNReal.ofReal_one])⟩

/-- Stationary probability measure on `ℕ` induced by `stationaryDist`. -/
@[nolint defsWithUnderscore]
def stationaryMeasure (r₀ r₁ ρ p q : ℝ) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : Measure ℕ :=
  (stationaryPMF r₀ r₁ ρ p q hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn).toMeasure

/-- `stationaryMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureStationaryMeasure (r₀ r₁ ρ p q : ℝ)
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    IsProbabilityMeasure
      (stationaryMeasure r₀ r₁ ρ p q hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

@[simp] theorem stationaryMeasure_apply_singleton {r₀ r₁ ρ p q : ℝ}
    {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁lt : r₁ < 1} {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1}
    {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1} {n₁ n₂ : ℕ} {hn : n₁ ≤ n₂} (i : ℕ) :
    stationaryMeasure r₀ r₁ ρ p q hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn {i} =
      ENNReal.ofReal (stationaryDist r₀ r₁ ρ p q n₁ n₂ i) := by
  rw [stationaryMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; rfl

/-- Kernel invariance `(aosiPolicyKernel ... (multiThresholdPolicy n₁ n₂)) ∘ₘ stationaryMeasure =
stationaryMeasure`. -/
theorem aosiPolicyKernel_bind_stationaryMeasure {r₀ r₁ ρ p q : ℝ}
    {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁lt : r₁ < 1} {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1}
    {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1} {n₁ n₂ : ℕ} {hn : n₁ ≤ n₂} :
    (aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        (multiThresholdPolicy n₁ n₂)) ∘ₘ
      stationaryMeasure r₀ r₁ ρ p q hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn =
    stationaryMeasure r₀ r₁ ρ p q hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn := by
  let κ := aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
    (multiThresholdPolicy n₁ n₂)
  let μ := stationaryMeasure r₀ r₁ ρ p q hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn
  have htsum : (∑' i : ℕ, μ {i}) = 1 := by
    simp_rw [μ, stationaryMeasure_apply_singleton]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂)
      (summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn),
      tsum_stationaryDist hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn, ENNReal.ofReal_one]
  refine Measure.ext_of_singleton_of_tsum_eq_one htsum (fun i ↦ ?_) (fun _ ↦ rfl)
  rw [Measure.bind_apply (measurableSet_singleton i) κ.aemeasurable, lintegral_countable']
  simp_rw [μ, κ, stationaryMeasure_apply_singleton, aosiPolicyKernel_apply_singleton]
  have hnonneg : ∀ j : ℕ, 0 ≤ aosiTransProb r₀ r₁ ρ p q j (multiThresholdPolicy n₁ n₂ j) i *
      stationaryDist r₀ r₁ ρ p q n₁ n₂ j := fun j ↦
    mul_nonneg (aosiTransProb_nonneg hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ _ _ _)
      (stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ j)
  have hsumm := (summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn).of_nonneg_of_le
    hnonneg fun j ↦ mul_le_of_le_one_left
      (stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ j)
      (aosiTransProb_le_one hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ _ _ _)
  simp_rw [fun j ↦ (ENNReal.ofReal_mul (aosiTransProb_nonneg hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁
    hp₀ hp₁ hq₀ hq₁ j (multiThresholdPolicy n₁ n₂ j) i)).symm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm,
    ← stationaryDist_balance hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn i]

end Papers.arxiv_2501_13226
