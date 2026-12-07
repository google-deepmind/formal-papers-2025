module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninoslav Truhar, Krešimir Veselić,
   "Damping optimization of discrete mechanical systems -- rod/string model", arXiv:2505.15640v1,
   https://arxiv.org/abs/2505.15640. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15640.AsymptoticSlopes
public import Papers.arxiv_2505_15640.ModalReduction

import Papers.arxiv_2505_15640.HarmonicTrigBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Damping Optimization Theorems for the String/Rod Chain

Combines the finite-`n` primal-dual Lyapunov minimization formulas (`ModalReduction.lean`) with
the `n → ∞` dominated-convergence slope limits (`AsymptoticSlopes.lean`) to establish the main
theorems of Truhar and Veselić (`arXiv:2505.15640v1`):

## Main declarations

* **Theorem 1 (Eq. (58))**:
  `optimalEnergyTrace`, `energyOptimalTraceSlope`, `energyOptimalTraceSlope_pos`,
  `isLeast_primalEnergyTrace`, `isLeast_primalEnergyTrace_of_irrational`,
  `isLeast_primalEnergyTrace_of_unitFraction`, `tendsto_optimalEnergyTrace_div_n`,
  `tendsto_optimalEnergyTrace_div_n_of_irrational`,
  `tendsto_optimalEnergyTrace_div_n_of_unitFraction`, `tendsto_optimalEnergyTrace_two_half_atTop`.
* **Theorem 2 (Eq. (71))**:
  `optimalDispTraceTrue`, `optimalDispTracePaper`, `dispOptimalTraceSlopeTrue`,
  `dispOptimalTraceSlopePaper`, `optimalDispTracePaper_eq_sqrt_two_mul_true`,
  `dispOptimalTraceSlopePaper_eq_sqrt_two_mul_true`, `dispOptimalTraceSlopeTrue_pos`,
  `isLeast_primalDispTrace`, `isLeast_primalDispTrace_of_irrational`,
  `isLeast_primalDispTrace_of_unitFraction`, `tendsto_optimalDispTraceTrue_div_n_cube`,
  `tendsto_optimalDispTraceTrue_div_n_cube_of_irrational`,
  `tendsto_optimalDispTraceTrue_div_n_cube_of_unitFraction`,
  `tendsto_optimalDispTracePaper_div_n_cube`,
  `tendsto_optimalDispTracePaper_div_n_cube_of_irrational`,
  `tendsto_optimalDispTracePaper_div_n_cube_of_unitFraction`,
  `tendsto_optimalDispTraceTrue_two_half_atTop`.
* **Section 4 Spectral Band-Cut Minimization (`Z_{(i₀, s)}`)**:
  `isLeast_trace_stringEnergyBandCutPrimalLyapSol`,
  `isLeast_trace_stringDisplacementBandCutPrimalLyapSol`.
* **Spatial Reflection Symmetry (`p ↔ 1 - p`)**:
  `sin_pi_mul_one_sub_sq`, `energyLimitA_one_sub`, `energyLimitB_one_sub`,
  `energyOptimalTraceSlope_one_sub`, `dispLimitATrue_one_sub`, `dispLimitB_one_sub`,
  `dispOptimalTraceSlopeTrue_one_sub`.

## Source correspondence

* `OptDampPositMC2025.tex`:
  * Section 3.3 (Theorem 1, Eq. (58), lines 1144–1162).
  * Section 3.4 (Theorem 2, Eq. (71), lines 1294–1311).
  * Section 4 (lines 1428–1562): spectral band-cut projections `Z_{(i₀, s)}` and `p ↔ 1 - p`
    chain reflection symmetry.
-/

public noncomputable section

namespace Papers.arxiv_2505_15640

open Filter Topology

private lemma stringEnergyA_nonneg (s n : ℕ) (p : ℝ) : 0 ≤ stringEnergyA s n p := by
  rw [stringEnergyA_def]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

private lemma stringEnergyB_nonneg (s n : ℕ) (p : ℝ) : 0 ≤ stringEnergyB s n p := by
  rw [stringEnergyB_def, stringEnergyB1_def, stringEnergyB2_def, stringEnergyB3_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun k _ ↦ by positivity
  · exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by
      rw [stringEnergyGamma_def]; positivity
  · exact Finset.sum_nonneg fun k _ ↦ by positivity

private lemma stringDispATrue_nonneg (s n : ℕ) (p : ℝ) : 0 ≤ stringDispATrue s n p := by
  rw [stringDispATrue_def]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

private lemma stringDispB_nonneg (s n : ℕ) (p : ℝ) : 0 ≤ stringDispB s n p := by
  rw [stringDispB_def, stringDispB1_def, stringDispB2_def, stringDispB3_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun k _ ↦ by positivity
  · exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  · exact Finset.sum_nonneg fun k _ ↦ by positivity

/-! ### 1. Theorem 1: Optimal Total Average Energy Trace and `n → ∞` Slope -/

section TheoremOne

/-- Minimal finite-`n` Lyapunov trace `2 * √(a(n) b(n))` for the average total energy criterion
over the first `s` modes at damper position `p`. -/
def optimalEnergyTrace (s n : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (stringEnergyA s n p * stringEnergyB s n p)

theorem optimalEnergyTrace_def (s n : ℕ) (p : ℝ) :
    optimalEnergyTrace s n p = 2 * Real.sqrt (stringEnergyA s n p * stringEnergyB s n p) := by rfl

/-- Dimension-independent asymptotic energy trace slope
`η₁(p, s) = 2 * √(α₁(s, p) β₁(s, p))` (Eq. (58)). -/
def energyOptimalTraceSlope (s : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (energyLimitA s p * energyLimitB s p)

theorem energyOptimalTraceSlope_def (s : ℕ) (p : ℝ) :
    energyOptimalTraceSlope s p = 2 * Real.sqrt (energyLimitA s p * energyLimitB s p) := by rfl

/-- Positivity of `energyOptimalTraceSlope s p` for `1 ≤ s` and `sin(π p) ≠ 0`. -/
theorem energyOptimalTraceSlope_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ}
    (hp : Real.sin (Real.pi * p) ≠ 0) :
    0 < energyOptimalTraceSlope s p :=
  mul_pos zero_lt_two
    (Real.sqrt_pos.mpr (mul_pos (energyLimitA_pos hs hp) (energyLimitB_pos hs hp)))

/-- Finite-`n` optimality characterization for Theorem 1:
`min_{v > 0} tr(X(p, v, s)) = optimalEnergyTrace s n p`. -/
theorem isLeast_primalEnergyTrace {p : ℝ} {s n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (energyBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (optimalEnergyTrace s n p) :=
  isLeast_trace_stringEnergyPrimalLyapSol hs hsn hc

/-- Finite-`n` energy trace minimization at any irrational damper position `p`. -/
theorem isLeast_primalEnergyTrace_of_irrational {p : ℝ} (hp : Irrational p) {s n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (energyBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (optimalEnergyTrace s n p) :=
  isLeast_primalEnergyTrace hs hsn (stringModeVec_ne_zero_of_irrational (lt_of_lt_of_le hs hsn) hp)

/-- Finite-`n` energy trace minimization at any unit-fraction damper position `p = 1 / q`
(`2 ≤ q`). -/
theorem isLeast_primalEnergyTrace_of_unitFraction {q s n : ℕ} (hq : 2 ≤ q)
    (hs : 1 ≤ s) (hsn : s ≤ n) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n (1 / (q : ℝ)))
        (energyBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (optimalEnergyTrace s n (1 / (q : ℝ))) :=
  isLeast_primalEnergyTrace hs hsn
    (stringModeVec_ne_zero_of_unitFraction (lt_of_lt_of_le hs hsn) hq)

/-- **Theorem 1 (`OptDampPositMC2025.tex:1144–1152`, Eq. (58))**:
For any non-nodal continuous damper position `p` (`∀ k ∈ {1, …, s}, sin(π k p) ≠ 0`),
`lim_{n → ∞} tr(X(p, v_opt, s)) / n = η₁(p, s) = 2 * √(α₁(s, p) β₁(s, p))`. -/
theorem tendsto_optimalEnergyTrace_div_n (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ optimalEnergyTrace s n p / (n : ℝ))
      atTop (nhds (energyOptimalTraceSlope s p)) := by
  rw [energyOptimalTraceSlope]
  have hlim := ((Real.continuous_sqrt.tendsto _).comp
    ((tendsto_stringEnergyA_div_n s hp).mul (tendsto_stringEnergyB_div_n s hp))).const_mul 2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [Function.comp_apply]
  rw [optimalEnergyTrace_def, mul_div_assoc]
  congr 1
  rw [← Real.sqrt_sq hn_pos.le,
    ← Real.sqrt_div (mul_nonneg (stringEnergyA_nonneg s n p) (stringEnergyB_nonneg s n p))]
  congr 1
  rw [Real.sqrt_sq hn_pos.le]; ring

/-- Theorem 1 specialized to any irrational damper position `p` (`p ∉ ℚ`). -/
theorem tendsto_optimalEnergyTrace_div_n_of_irrational (s : ℕ) {p : ℝ} (hp : Irrational p) :
    Tendsto (fun n : ℕ ↦ optimalEnergyTrace s n p / (n : ℝ))
      atTop (nhds (energyOptimalTraceSlope s p)) :=
  tendsto_optimalEnergyTrace_div_n s fun _ hk ↦
    sin_pi_mul_pos_ne_zero_of_irrational hp (Finset.mem_Icc.mp hk).1

/-- Theorem 1 specialized to any unit-fraction damper position `p = 1 / q` with `s < q`. -/
theorem tendsto_optimalEnergyTrace_div_n_of_unitFraction {s q : ℕ} (hsq : s < q) :
    Tendsto (fun n : ℕ ↦ optimalEnergyTrace s n (1 / (q : ℝ)) / (n : ℝ))
      atTop (nhds (energyOptimalTraceSlope s (1 / (q : ℝ)))) :=
  tendsto_optimalEnergyTrace_div_n s fun _ hk ↦
    sin_pi_mul_pos_ne_zero_of_unitFraction (Finset.mem_Icc.mp hk).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hsq)

/-- Failure of the unguarded `p ∈ (0, 1)` Theorem 1 limit at `p = 1 / 2 ∈ (0, 1)` for `s = 2`:
`optimalEnergyTrace 2 n (1 / 2) / n → +∞` as `n → ∞`. -/
theorem tendsto_optimalEnergyTrace_two_half_atTop :
    Tendsto (fun n : ℕ ↦ optimalEnergyTrace 2 n (1 / 2) / (n : ℝ)) atTop atTop := by
  have hb1_val : energyLimitB1 2 (1 / 2) = 1 / Real.pi ^ 2 := by
    rw [energyLimitB1_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    push_cast
    rw [show Real.pi * 1 * (1 / 2) = Real.pi / 2 by ring,
      show Real.pi * 2 * (1 / 2) = Real.pi by ring,
      Real.sin_pi_div_two, Real.sin_pi]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp; norm_num
  have hb1_lim := tendsto_stringEnergyB1_div_n 2 (1 / 2)
  rw [hb1_val] at hb1_lim
  have hb_ev : ∀ᶠ n : ℕ in atTop,
      1 / (2 * Real.pi ^ 2) ≤ stringEnergyB 2 n (1 / 2) / (n : ℝ) := by
    have hhalf : 1 / (2 * Real.pi ^ 2) < 1 / Real.pi ^ 2 := by
      have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
      rw [div_lt_div_iff₀ (by positivity) hpi2]
      linarith
    filter_upwards [hb1_lim.eventually (Ici_mem_nhds hhalf), eventually_ge_atTop 1] with
        n hn_b1 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb2_nn : 0 ≤ stringEnergyB2 2 n (1 / 2) := by
      rw [stringEnergyB2_def]
      refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
      rw [stringEnergyGamma_def]; positivity
    have hb3_nn : 0 ≤ stringEnergyB3 2 n (1 / 2) := by
      rw [stringEnergyB3_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hle : stringEnergyB1 2 n (1 / 2) / (n : ℝ) ≤ stringEnergyB 2 n (1 / 2) / (n : ℝ) := by
      rw [stringEnergyB_def]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have ha_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 / Real.pi ^ 2 ≤ stringEnergyA 2 n (1 / 2) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hterm_le :
        ((n : ℝ) + 1) / Real.sin (Real.pi * (2 : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1)) ^ 2 ≤
          stringEnergyA 2 n (1 / 2) := by
      rw [stringEnergyA_def]
      simpa using Finset.single_le_sum
        (f := fun k : ℕ ↦ ((n : ℝ) + 1) /
          Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1)) ^ 2)
        (fun _ _ ↦ by positivity) (by decide : 2 ∈ Finset.Icc 1 2)
    have harg : Real.pi * (2 : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1) =
        Real.pi - Real.pi / ((n : ℝ) + 1) := by field_simp; ring
    have hsin_eq : Real.sin (Real.pi * (2 : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1)) =
        Real.sin (Real.pi / ((n : ℝ) + 1)) := by rw [harg, Real.sin_pi_sub]
    have hsin_pos : 0 < Real.sin (Real.pi / ((n : ℝ) + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn1_pos)
        (div_lt_self Real.pi_pos (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))
    have hsin_le : Real.sin (Real.pi / ((n : ℝ) + 1)) ≤ Real.pi / ((n : ℝ) + 1) :=
      Real.sin_le (div_pos Real.pi_pos hn1_pos).le
    have hsin_sq : Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2 ≤ (Real.pi / ((n : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hsin_pos.le hsin_le 2
    have hinv : ((n : ℝ) + 1) ^ 2 / Real.pi ^ 2 ≤
        1 / Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2 := by
      have hdiv : 1 / (Real.pi / ((n : ℝ) + 1)) ^ 2 ≤
          1 / Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hsin_pos 2) hsin_sq
      rwa [div_pow, one_div_div] at hdiv
    have hlow : ((n : ℝ) + 1) ^ 3 / Real.pi ^ 2 ≤ stringEnergyA 2 n (1 / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hinv hn1_pos.le
      rw [hsin_eq] at hterm_le
      nlinarith [show ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 / Real.pi ^ 2) =
          ((n : ℝ) + 1) ^ 3 / Real.pi ^ 2 by ring,
        show ((n : ℝ) + 1) * (1 / Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2) =
          ((n : ℝ) + 1) / Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 2 by ring]
    have hcube : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := by
      have : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le; nlinarith
    calc (n : ℝ) ^ 2 / Real.pi ^ 2
        = ((n : ℝ) ^ 3 / Real.pi ^ 2) / (n : ℝ) := by field_simp
      _ ≤ (((n : ℝ) + 1) ^ 3 / Real.pi ^ 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcube (by positivity)) hn_pos.le
      _ ≤ stringEnergyA 2 n (1 / 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlow hn_pos.le
  have hlin : Tendsto (fun n : ℕ ↦ (Real.sqrt 2 / Real.pi ^ 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hb_ev, ha_ev, eventually_ge_atTop 1] with n hbn han hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod : (n : ℝ) ^ 2 / (2 * Real.pi ^ 4) ≤
      (stringEnergyA 2 n (1 / 2) / (n : ℝ)) * (stringEnergyB 2 n (1 / 2) / (n : ℝ)) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / Real.pi ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2) := by positivity
    nlinarith [mul_le_mul han hbn h2 (le_trans h1 han),
      show ((n : ℝ) ^ 2 / Real.pi ^ 2) * (1 / (2 * Real.pi ^ 2)) =
        (n : ℝ) ^ 2 / (2 * Real.pi ^ 4) by ring]
  have hsqrt_le := Real.sqrt_le_sqrt hprod
  have hlhs : 2 * Real.sqrt ((n : ℝ) ^ 2 / (2 * Real.pi ^ 4)) =
      (Real.sqrt 2 / Real.pi ^ 2) * (n : ℝ) := by
    rw [show (n : ℝ) ^ 2 / (2 * Real.pi ^ 4) =
        2 * ((n : ℝ) / (2 * Real.pi ^ 2)) ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
    ring
  have hrhs : optimalEnergyTrace 2 n (1 / 2) / (n : ℝ) =
      2 * Real.sqrt ((stringEnergyA 2 n (1 / 2) / (n : ℝ)) *
        (stringEnergyB 2 n (1 / 2) / (n : ℝ))) := by
    rw [optimalEnergyTrace_def, mul_div_assoc]
    congr 1
    rw [← Real.sqrt_sq hn_pos.le,
      ← Real.sqrt_div (mul_nonneg (stringEnergyA_nonneg 2 n (1 / 2))
        (stringEnergyB_nonneg 2 n (1 / 2)))]
    congr 1
    rw [Real.sqrt_sq hn_pos.le]; ring
  linarith

end TheoremOne

/-! ### 2. Theorem 2: Optimal Total Average Displacement Trace and `n → ∞` Slope -/

section TheoremTwo

/-- Exact minimal finite-`n` Lyapunov trace `2 * √(a_K^{true}(n) b_K(n))` for the total average
displacement criterion over the first `s` modes. -/
def optimalDispTraceTrue (s n : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (stringDispATrue s n p * stringDispB s n p)

theorem optimalDispTraceTrue_def (s n : ℕ) (p : ℝ) :
    optimalDispTraceTrue s n p = 2 * Real.sqrt (stringDispATrue s n p * stringDispB s n p) := by rfl

/-- Printed finite-`n` formula `2 * √(a_K(n) b_K(n))` (Eq. (60)), which
equals `√2 * optimalDispTraceTrue s n p`. -/
def optimalDispTracePaper (s n : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (stringDispAPaper s n p * stringDispB s n p)

theorem optimalDispTracePaper_def (s n : ℕ) (p : ℝ) :
    optimalDispTracePaper s n p =
      2 * Real.sqrt (stringDispAPaper s n p * stringDispB s n p) := by rfl

theorem optimalDispTracePaper_eq_sqrt_two_mul_true (s n : ℕ) (p : ℝ) :
    optimalDispTracePaper s n p = Real.sqrt 2 * optimalDispTraceTrue s n p := by
  rw [optimalDispTracePaper_def, optimalDispTraceTrue_def,
    stringDispAPaper_eq_two_mul_stringDispATrue]
  have hmul : 2 * stringDispATrue s n p * stringDispB s n p =
      2 * (stringDispATrue s n p * stringDispB s n p) := by ring
  rw [hmul, Real.sqrt_mul zero_le_two]
  ring

/-- Exact dimension-independent asymptotic displacement trace slope
`ξ^{true}(p, s) = 2 * √(γ₁^{true}(s, p) γ₂(s, p))`. -/
def dispOptimalTraceSlopeTrue (s : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (dispLimitATrue s p * dispLimitB s p)

theorem dispOptimalTraceSlopeTrue_def (s : ℕ) (p : ℝ) :
    dispOptimalTraceSlopeTrue s p = 2 * Real.sqrt (dispLimitATrue s p * dispLimitB s p) := by rfl

/-- Printed asymptotic displacement trace slope `ξ(p, s) = 2 * √(γ₁(s, p) γ₂(s, p))`
(Eq. (71)). -/
def dispOptimalTraceSlopePaper (s : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (dispLimitAPaper s p * dispLimitB s p)

theorem dispOptimalTraceSlopePaper_def (s : ℕ) (p : ℝ) :
    dispOptimalTraceSlopePaper s p =
      2 * Real.sqrt (dispLimitAPaper s p * dispLimitB s p) := by rfl

theorem dispOptimalTraceSlopePaper_eq_sqrt_two_mul_true (s : ℕ) (p : ℝ) :
    dispOptimalTraceSlopePaper s p = Real.sqrt 2 * dispOptimalTraceSlopeTrue s p := by
  rw [dispOptimalTraceSlopePaper_def, dispOptimalTraceSlopeTrue_def,
    dispLimitAPaper_eq_two_mul_dispLimitATrue]
  have hmul : 2 * dispLimitATrue s p * dispLimitB s p =
      2 * (dispLimitATrue s p * dispLimitB s p) := by ring
  rw [hmul, Real.sqrt_mul zero_le_two]
  ring

/-- Positivity of `dispOptimalTraceSlopeTrue s p` for `1 ≤ s` and `sin(π p) ≠ 0`. -/
theorem dispOptimalTraceSlopeTrue_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ}
    (hp : Real.sin (Real.pi * p) ≠ 0) :
    0 < dispOptimalTraceSlopeTrue s p :=
  mul_pos zero_lt_two
    (Real.sqrt_pos.mpr (mul_pos (dispLimitATrue_pos hs hp) (dispLimitB_pos hs hp)))

/-- Finite-`n` optimality characterization for Theorem 2:
`min_{v > 0} tr(X_disp(p, v, s)) = optimalDispTraceTrue s n p`. -/
theorem isLeast_primalDispTrace {p : ℝ} {s n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (displacementBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (optimalDispTraceTrue s n p) :=
  isLeast_trace_stringDisplacementPrimalLyapSol hs hsn hc

/-- Finite-`n` displacement trace minimization at any irrational damper position `p`. -/
theorem isLeast_primalDispTrace_of_irrational {p : ℝ} (hp : Irrational p) {s n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (displacementBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (optimalDispTraceTrue s n p) :=
  isLeast_primalDispTrace hs hsn (stringModeVec_ne_zero_of_irrational (lt_of_lt_of_le hs hsn) hp)

/-- Finite-`n` displacement trace minimization at any unit-fraction damper position `p = 1 / q`
(`2 ≤ q`). -/
theorem isLeast_primalDispTrace_of_unitFraction {q s n : ℕ} (hq : 2 ≤ q)
    (hs : 1 ≤ s) (hsn : s ≤ n) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n (1 / (q : ℝ)))
        (displacementBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (optimalDispTraceTrue s n (1 / (q : ℝ))) :=
  isLeast_primalDispTrace hs hsn
    (stringModeVec_ne_zero_of_unitFraction (lt_of_lt_of_le hs hsn) hq)

/-- **Theorem 2 (`OptDampPositMC2025.tex:1294–1301`, exact constant)**:
For any non-nodal continuous damper position `p` (`∀ k ∈ {1, …, s}, sin(π k p) ≠ 0`),
`lim_{n → ∞} tr(X_disp(p, v_opt, s)) / n³ = ξ^{true}(p, s) = 2 * √(γ₁^{true}(s, p) γ₂(s, p))`. -/
theorem tendsto_optimalDispTraceTrue_div_n_cube (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ optimalDispTraceTrue s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispOptimalTraceSlopeTrue s p)) := by
  rw [dispOptimalTraceSlopeTrue]
  have hlim := ((Real.continuous_sqrt.tendsto _).comp
    ((tendsto_stringDispATrue_div_n_cube s hp).mul
      (tendsto_stringDispB_div_n_cube s hp))).const_mul 2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (by omega)) 3
  dsimp only [Function.comp_apply]
  rw [optimalDispTraceTrue_def, mul_div_assoc]
  congr 1
  rw [← Real.sqrt_sq hn3_pos.le,
    ← Real.sqrt_div (mul_nonneg (stringDispATrue_nonneg s n p) (stringDispB_nonneg s n p))]
  congr 1
  rw [Real.sqrt_sq hn3_pos.le]; ring

/-- Theorem 2 (exact constant) specialized to any irrational damper position `p` (`p ∉ ℚ`). -/
theorem tendsto_optimalDispTraceTrue_div_n_cube_of_irrational (s : ℕ) {p : ℝ} (hp : Irrational p) :
    Tendsto (fun n : ℕ ↦ optimalDispTraceTrue s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispOptimalTraceSlopeTrue s p)) :=
  tendsto_optimalDispTraceTrue_div_n_cube s fun _ hk ↦
    sin_pi_mul_pos_ne_zero_of_irrational hp (Finset.mem_Icc.mp hk).1

/-- Theorem 2 (exact constant) specialized to any unit-fraction damper position `p = 1 / q` with
`s < q`. -/
theorem tendsto_optimalDispTraceTrue_div_n_cube_of_unitFraction {s q : ℕ} (hsq : s < q) :
    Tendsto (fun n : ℕ ↦ optimalDispTraceTrue s n (1 / (q : ℝ)) / (n : ℝ) ^ 3)
      atTop (nhds (dispOptimalTraceSlopeTrue s (1 / (q : ℝ)))) :=
  tendsto_optimalDispTraceTrue_div_n_cube s fun _ hk ↦
    sin_pi_mul_pos_ne_zero_of_unitFraction (Finset.mem_Icc.mp hk).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hsq)

/-- **Theorem 2 (`OptDampPositMC2025.tex:1294–1301`, printed formula Eq. (71))**:
`lim_{n → ∞} optimalDispTracePaper s n p / n³ = ξ(p, s)` for any non-nodal `p`
(`∀ k ∈ {1, …, s}, sin(π k p) ≠ 0`). -/
theorem tendsto_optimalDispTracePaper_div_n_cube (s : ℕ) {p : ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0) :
    Tendsto (fun n : ℕ ↦ optimalDispTracePaper s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispOptimalTraceSlopePaper s p)) := by
  rw [dispOptimalTraceSlopePaper_eq_sqrt_two_mul_true]
  have hlim := (tendsto_optimalDispTraceTrue_div_n_cube s hp).const_mul (Real.sqrt 2)
  refine hlim.congr fun n ↦ ?_
  rw [optimalDispTracePaper_eq_sqrt_two_mul_true]; ring

/-- Theorem 2 (printed formula) specialized to any irrational damper position `p` (`p ∉ ℚ`). -/
theorem tendsto_optimalDispTracePaper_div_n_cube_of_irrational (s : ℕ) {p : ℝ}
    (hp : Irrational p) :
    Tendsto (fun n : ℕ ↦ optimalDispTracePaper s n p / (n : ℝ) ^ 3)
      atTop (nhds (dispOptimalTraceSlopePaper s p)) :=
  tendsto_optimalDispTracePaper_div_n_cube s fun _ hk ↦
    sin_pi_mul_pos_ne_zero_of_irrational hp (Finset.mem_Icc.mp hk).1

/-- Theorem 2 (printed formula) specialized to any unit-fraction damper position `p = 1 / q` with
`s < q`. -/
theorem tendsto_optimalDispTracePaper_div_n_cube_of_unitFraction {s q : ℕ} (hsq : s < q) :
    Tendsto (fun n : ℕ ↦ optimalDispTracePaper s n (1 / (q : ℝ)) / (n : ℝ) ^ 3)
      atTop (nhds (dispOptimalTraceSlopePaper s (1 / (q : ℝ)))) :=
  tendsto_optimalDispTracePaper_div_n_cube s fun _ hk ↦
    sin_pi_mul_pos_ne_zero_of_unitFraction (Finset.mem_Icc.mp hk).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hsq)

/-- Failure of the unguarded `p ∈ (0, 1)` Theorem 2 limit at `p = 1 / 2 ∈ (0, 1)` for `s = 2`:
`optimalDispTraceTrue 2 n (1 / 2) / n³ → +∞` as `n → ∞`. -/
theorem tendsto_optimalDispTraceTrue_two_half_atTop :
    Tendsto (fun n : ℕ ↦ optimalDispTraceTrue 2 n (1 / 2) / (n : ℝ) ^ 3) atTop atTop := by
  have hb1_val : dispLimitB1 2 (1 / 2) = 1 / Real.pi ^ 4 := by
    rw [dispLimitB1_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    push_cast
    rw [show Real.pi * 1 * (1 / 2) = Real.pi / 2 by ring,
      show Real.pi * 2 * (1 / 2) = Real.pi by ring,
      Real.sin_pi_div_two, Real.sin_pi]
    have hpi : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
    field_simp; norm_num
  have hb1_lim := tendsto_stringDispB1_div_n_cube 2 (1 / 2)
  rw [hb1_val] at hb1_lim
  have hb_ev : ∀ᶠ n : ℕ in atTop,
      1 / (2 * Real.pi ^ 4) ≤ stringDispB 2 n (1 / 2) / (n : ℝ) ^ 3 := by
    have hhalf : 1 / (2 * Real.pi ^ 4) < 1 / Real.pi ^ 4 := by
      have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
      rw [div_lt_div_iff₀ (by positivity) hpi4]
      linarith
    filter_upwards [hb1_lim.eventually (Ici_mem_nhds hhalf), eventually_ge_atTop 1] with
        n hn_b1 hn1
    have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (by omega)) 3
    have hb2_nn : 0 ≤ stringDispB2 2 n (1 / 2) := by
      rw [stringDispB2_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hb3_nn : 0 ≤ stringDispB3 2 n (1 / 2) := by
      rw [stringDispB3_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hle : stringDispB1 2 n (1 / 2) / (n : ℝ) ^ 3 ≤
        stringDispB 2 n (1 / 2) / (n : ℝ) ^ 3 := by
      rw [stringDispB_def]
      exact div_le_div_of_nonneg_right (by linarith) hn3_pos.le
    linarith
  have ha_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 / (8 * Real.pi ^ 4) ≤ stringDispATrue 2 n (1 / 2) / (n : ℝ) ^ 3 := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hterm_le :
        ((n : ℝ) + 1) / (8 * Real.sin (Real.pi * (2 : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 *
          Real.sin (Real.pi * (2 : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1)) ^ 2) ≤
          stringDispATrue 2 n (1 / 2) := by
      rw [stringDispATrue_def]
      simpa using Finset.single_le_sum
        (f := fun k : ℕ ↦ ((n : ℝ) + 1) /
          (8 * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 *
            Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1)) ^ 2))
        (fun _ _ ↦ by positivity) (by decide : 2 ∈ Finset.Icc 1 2)
    have harg1 : Real.pi * (2 : ℝ) / (2 * ((n : ℝ) + 1)) = Real.pi / ((n : ℝ) + 1) := by
      field_simp
    have harg2 : Real.pi * (2 : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1) =
        Real.pi - Real.pi / ((n : ℝ) + 1) := by field_simp; ring
    have hsin_eq :
        Real.sin (Real.pi * (2 : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 *
          Real.sin (Real.pi * (2 : ℝ) * (n : ℝ) * (1 / 2) / ((n : ℝ) + 1)) ^ 2 =
        Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 4 := by
      rw [harg1, harg2, Real.sin_pi_sub]; ring
    have hsin_pos : 0 < Real.sin (Real.pi / ((n : ℝ) + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn1_pos)
        (div_lt_self Real.pi_pos (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))
    have hsin_le : Real.sin (Real.pi / ((n : ℝ) + 1)) ≤ Real.pi / ((n : ℝ) + 1) :=
      Real.sin_le (div_pos Real.pi_pos hn1_pos).le
    have hsin_pow : Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 4 ≤ (Real.pi / ((n : ℝ) + 1)) ^ 4 :=
      pow_le_pow_left₀ hsin_pos.le hsin_le 4
    have hinv : ((n : ℝ) + 1) ^ 4 / (8 * Real.pi ^ 4) ≤
        1 / (8 * Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 4) := by
      have hdiv : 1 / (8 * (Real.pi / ((n : ℝ) + 1)) ^ 4) ≤
          1 / (8 * Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 4) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hsin_pow (by positivity))
      have heq : 1 / (8 * (Real.pi / ((n : ℝ) + 1)) ^ 4) =
          ((n : ℝ) + 1) ^ 4 / (8 * Real.pi ^ 4) := by
        rw [div_pow]; field_simp
      rwa [heq] at hdiv
    have hlow : ((n : ℝ) + 1) ^ 5 / (8 * Real.pi ^ 4) ≤ stringDispATrue 2 n (1 / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hinv hn1_pos.le
      rw [mul_assoc 8, hsin_eq] at hterm_le
      have hl : ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 4 / (8 * Real.pi ^ 4)) =
          ((n : ℝ) + 1) ^ 5 / (8 * Real.pi ^ 4) := by ring
      have hr : ((n : ℝ) + 1) * (1 / (8 * Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 4)) =
          ((n : ℝ) + 1) / (8 * Real.sin (Real.pi / ((n : ℝ) + 1)) ^ 4) := by ring
      linarith
    have hpow5 : (n : ℝ) ^ 5 ≤ ((n : ℝ) + 1) ^ 5 := by
      have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      exact pow_le_pow_left₀ hn_pos.le hle 5
    calc (n : ℝ) ^ 2 / (8 * Real.pi ^ 4)
        = ((n : ℝ) ^ 5 / (8 * Real.pi ^ 4)) / (n : ℝ) ^ 3 := by field_simp
      _ ≤ (((n : ℝ) + 1) ^ 5 / (8 * Real.pi ^ 4)) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpow5 (by positivity))
            (by positivity)
      _ ≤ stringDispATrue 2 n (1 / 2) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hlow (by positivity)
  have hlin : Tendsto (fun n : ℕ ↦ (1 / (2 * Real.pi ^ 4)) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hb_ev, ha_ev, eventually_ge_atTop 1] with n hbn han hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hprod : (n : ℝ) ^ 2 / (16 * Real.pi ^ 8) ≤
      (stringDispATrue 2 n (1 / 2) / (n : ℝ) ^ 3) * (stringDispB 2 n (1 / 2) / (n : ℝ) ^ 3) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (8 * Real.pi ^ 4) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 4) := by positivity
    nlinarith [mul_le_mul han hbn h2 (le_trans h1 han),
      show ((n : ℝ) ^ 2 / (8 * Real.pi ^ 4)) * (1 / (2 * Real.pi ^ 4)) =
        (n : ℝ) ^ 2 / (16 * Real.pi ^ 8) by ring]
  have hsqrt_le := Real.sqrt_le_sqrt hprod
  have hlhs : 2 * Real.sqrt ((n : ℝ) ^ 2 / (16 * Real.pi ^ 8)) =
      (1 / (2 * Real.pi ^ 4)) * (n : ℝ) := by
    rw [show (n : ℝ) ^ 2 / (16 * Real.pi ^ 8) =
        ((n : ℝ) / (4 * Real.pi ^ 4)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  have hrhs : optimalDispTraceTrue 2 n (1 / 2) / (n : ℝ) ^ 3 =
      2 * Real.sqrt ((stringDispATrue 2 n (1 / 2) / (n : ℝ) ^ 3) *
        (stringDispB 2 n (1 / 2) / (n : ℝ) ^ 3)) := by
    rw [optimalDispTraceTrue_def, mul_div_assoc]
    congr 1
    rw [← Real.sqrt_sq hn3_pos.le,
      ← Real.sqrt_div (mul_nonneg (stringDispATrue_nonneg 2 n (1 / 2))
        (stringDispB_nonneg 2 n (1 / 2)))]
    congr 1
    rw [Real.sqrt_sq hn3_pos.le]; ring
  linarith

end TheoremTwo

/-! ### 3. Section 4 Spectral Band-Cut Minimization (`Z_{(i₀, s)}`) -/

section BandCutMinimization

/-- Minimal finite-`n` primal energy trace over `v > 0` for an arbitrary spectral window
`ω_{i₀ + 1} < … < ω_{i₀ + s}` (`Z_{(i₀, s)} ⊕ Z_{(i₀, s)}`, Section 4 lines 1428–1433). -/
theorem isLeast_trace_stringEnergyBandCutPrimalLyapSol {p : ℝ} {i₀ s n : ℕ}
    (hs : 1 ≤ s) (hisn : i₀ + s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (energyBandCutProjection i₀ s n)).trace) '' Set.Ioi 0)
      (2 * Real.sqrt
        (veselicCoeffA (stringModeVec n p) (bandCutDiagWeight i₀ s n) *
          veselicCoeffB (stringEigenfreq n) (stringModeVec n p) (bandCutDiagWeight i₀ s n))) := by
  have himg :
      (fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
          (energyBandCutProjection i₀ s n)).trace) '' Set.Ioi 0 =
        (fun v ↦ (Matrix.fromBlocks (Matrix.diagonal (bandCutDiagWeight i₀ s n)) 0 0
          (Matrix.diagonal (bandCutDiagWeight i₀ s n)) *
            rankOneLyapSol v (stringEigenfreq n) (stringModeVec n p)).trace) '' Set.Ioi 0 :=
    Set.image_congr fun v (hv : 0 < v) ↦ by
      rw [trace_rankOnePrimalLyapSol_eq hv (stringEigenfreq_pos n)
        (strictMono_stringEigenfreq n).injective hc, energyBandCutProjection_def]
  rw [himg]
  have hω := stringEigenfreq_pos n
  have hω_inj : Function.Injective (fun j : Fin n ↦ stringEigenfreq n j ^ 2) := fun a b hab ↦
    (strictMono_stringEigenfreq n).injective (by nlinarith [hω a, hω b, hab])
  exact isLeast_trace_diag_mul_rankOneLyapSol (fun j ↦ (hω j).ne') hω_inj hc
    (bandCutDiagWeight_nonneg i₀ s n)
    ⟨⟨i₀, by omega⟩, by simp [bandCutDiagWeight_apply, show 0 < s by omega]⟩

/-- Minimal finite-`n` primal displacement trace over `v > 0` for an arbitrary spectral window
`ω_{i₀ + 1} < … < ω_{i₀ + s}` (Section 4, Tables 4–6). -/
theorem isLeast_trace_stringDisplacementBandCutPrimalLyapSol {p : ℝ} {i₀ s n : ℕ}
    (hs : 1 ≤ s) (hisn : i₀ + s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (displacementBandCutProjection i₀ s n)).trace) '' Set.Ioi 0)
      (2 * Real.sqrt
        (veselicTopCoeffA (stringModeVec n p) (displacementBandCutWeight i₀ s n) *
          veselicTopCoeffB (stringEigenfreq n) (stringModeVec n p)
            (displacementBandCutWeight i₀ s n))) := by
  have himg :
      (fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
          (displacementBandCutProjection i₀ s n)).trace) '' Set.Ioi 0 =
        (fun v ↦ (Matrix.fromBlocks (Matrix.diagonal (displacementBandCutWeight i₀ s n)) 0 0 0 *
          rankOneLyapSol v (stringEigenfreq n) (stringModeVec n p)).trace) '' Set.Ioi 0 :=
    Set.image_congr fun v (hv : 0 < v) ↦ by
      rw [trace_rankOnePrimalLyapSol_eq hv (stringEigenfreq_pos n)
        (strictMono_stringEigenfreq n).injective hc, displacementBandCutProjection_def]
  rw [himg]
  have hω := stringEigenfreq_pos n
  have hω_inj : Function.Injective (fun j : Fin n ↦ stringEigenfreq n j ^ 2) := fun a b hab ↦
    (strictMono_stringEigenfreq n).injective (by nlinarith [hω a, hω b, hab])
  refine isLeast_trace_topDiag_mul_rankOneLyapSol (fun j ↦ (hω j).ne') hω_inj hc
    (displacementBandCutWeight_nonneg i₀ s n) ⟨⟨i₀, by omega⟩, ?_⟩
  rw [displacementBandCutWeight_apply, ite_eq_left ⟨le_refl i₀, Nat.lt_add_of_pos_right hs⟩]
  exact one_div_pos.mpr (sq_pos_of_pos (hω _))

end BandCutMinimization

/-! ### 4. Spatial Reflection Symmetry `p ↔ 1 - p` (Section 4) -/

section ReflectionSymmetry

/-- Reflection invariance of continuous squared mode amplitudes:
`sin²(π k (1 - p)) = sin²(π k p)` for every `k : ℕ` and `p : ℝ`. -/
theorem sin_pi_mul_one_sub_sq (k : ℕ) (p : ℝ) :
    Real.sin (Real.pi * (k : ℝ) * (1 - p)) ^ 2 = Real.sin (Real.pi * (k : ℝ) * p) ^ 2 := by
  have harg : Real.pi * (k : ℝ) * (1 - p) = (k : ℝ) * Real.pi - Real.pi * (k : ℝ) * p := by ring
  rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub, neg_sq,
    mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Reflection symmetry `α₁(s, 1 - p) = α₁(s, p)`. -/
theorem energyLimitA_one_sub (s : ℕ) (p : ℝ) :
    energyLimitA s (1 - p) = energyLimitA s p := by
  simp only [energyLimitA_def, sin_pi_mul_one_sub_sq]

/-- Reflection symmetry `β₁(s, 1 - p) = β₁(s, p)`. -/
theorem energyLimitB_one_sub (s : ℕ) (p : ℝ) :
    energyLimitB s (1 - p) = energyLimitB s p := by
  simp only [energyLimitB_def, energyLimitB1_def, energyLimitB2_def, energyLimitB3_def,
    sin_pi_mul_one_sub_sq]

/-- Reflection symmetry `η₁(1 - p, s) = η₁(p, s)` for the optimal energy trace slope. -/
theorem energyOptimalTraceSlope_one_sub (s : ℕ) (p : ℝ) :
    energyOptimalTraceSlope s (1 - p) = energyOptimalTraceSlope s p := by
  simp only [energyOptimalTraceSlope_def, energyLimitA_one_sub, energyLimitB_one_sub]

/-- Reflection symmetry `γ₁^{true}(s, 1 - p) = γ₁^{true}(s, p)`. -/
theorem dispLimitATrue_one_sub (s : ℕ) (p : ℝ) :
    dispLimitATrue s (1 - p) = dispLimitATrue s p := by
  simp only [dispLimitATrue_def, sin_pi_mul_one_sub_sq]

/-- Reflection symmetry `γ₂(s, 1 - p) = γ₂(s, p)`. -/
theorem dispLimitB_one_sub (s : ℕ) (p : ℝ) :
    dispLimitB s (1 - p) = dispLimitB s p := by
  simp only [dispLimitB_def, dispLimitB1_def, dispLimitB2_def, dispLimitB3_def,
    sin_pi_mul_one_sub_sq]

/-- Reflection symmetry `ξ^{true}(1 - p, s) = ξ^{true}(p, s)` for the optimal displacement trace
slope. -/
theorem dispOptimalTraceSlopeTrue_one_sub (s : ℕ) (p : ℝ) :
    dispOptimalTraceSlopeTrue s (1 - p) = dispOptimalTraceSlopeTrue s p := by
  simp only [dispOptimalTraceSlopeTrue_def, dispLimitATrue_one_sub, dispLimitB_one_sub]

end ReflectionSymmetry

end Papers.arxiv_2505_15640

end
