module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v5),
   https://arxiv.org/abs/2503.05249v5, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.DualExtendedHammingDistance

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Code Rates, Table I Comparisons, Fidelity Expansions, and Thresholds

Formalization of the encoding-rate analysis (Introduction, Table I, lines 193-215), the
`r = 2` vs `r = 3` parameter check (Section III.A, line 314), and the worst-case fidelity and
code-capacity threshold analysis (Section III.A, Eqs. (11)-(13), lines 380-400) of
`arXiv:2503.05249v5`:
1. Code rate `dualCodeRate r = (2^r - (r+1)) / 2^{r+1}`, strict monotonicity for `1 ≤ r`, range
   `[1/8, 1/2)` for `2 ≤ r`, limit `1/2` as `r → ∞`, and Table I comparisons with `[[5,1,2]]`,
   `[[15,1,4]]`, and `w`-codes (`wCodeRate`).
2. Parameter verification showing `dualCode 2` gives `[[8, 1, 3]]` (`finrank = 2`, rate `1/8`),
   whereas `dualCode 3` gives `[[16, 4, 3]]` (`finrank = 16`, rate `1/4`).
3. Exact polynomial expansions of `fidelityTwo` (Eqs. (11), (13)) and `fidelityOne`, proving
   `coeff 2 (fidelityTwoPoly n) = 0 ≠ -n(n-2)` for `3 ≤ n` with concrete counterexamples
   exceeding the claimed `1/48` threshold, together with the sharp repaired weight-`≤ 1` bound
   `fidelityOne n p ≥ 1 - (n*(n-1)/2) * p^2` and threshold `p ≤ 2 / (n*(n-1))` (`1/28` at
   `n = 8`).

## Source correspondence

- `arxiv.tex`, Introduction & Table I (lines 193-215),
  Section III.A (line 314, Eqs. (11)-(13), lines 380-400) (formalized for `arXiv:2503.05249v5`).

## Formalization Notes

- Section III.A (line 314) writes `r = 3` for the `[[8, 1, 3]]` code; `r = 2` gives `N = 8` and
  `K = 1` whereas `r = 3` gives `[[16, 4, 3]]` (`erratum2_dualCode_two_vs_three`).
- Eqs. (11)-(13) (lines 382-395) claim `(1-p)^8 + 8p(1-p)^7 + 28p^2(1-p)^6 = 1 - 48p^2 + O(p^3)`
  and `∑_{i=0}^2 \binom{n}{i} p^i (1-p)^{n-i} + O(p^3) \ge 1 - p \Rightarrow p \le 1/(n(n-2))`.
  In fact the `p^2`-coefficient of `fidelityTwoPoly n` is identically `0` for `3 ≤ n`
  (`fidelityTwoPoly_coeff_two`) and `fidelityTwo 8 (1/20) ≥ 1 - 1/20` with `¬(1/20 ≤ 1/48)`.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset Filter Topology

/-! ### 1. Code Rate Family, Asymptotics, and Table I Comparisons -/

section CodeRates

/-- Code rate `K / N = (2^r - (r + 1)) / 2^{r+1}` of `dualCode r hr`. -/
@[nolint defsWithUnderscore]
noncomputable def dualCodeRate (r : ℕ) : ℝ :=
  ((2 ^ r - (r + 1) : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ)

theorem dualCodeRate_def (r : ℕ) :
    dualCodeRate r = ((2 ^ r - (r + 1) : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ) := by rfl

/-- Link between `dualCodeRate r` and `dualCode r hr` via `log2 (dim codespace) / 2^{r+1}`. -/
theorem dualCodeRate_eq_log2_finrank_div (r : ℕ) (hr : 1 ≤ r) :
    (Nat.log2 (Module.finrank ℂ (dualCode r hr).codespace) : ℝ) / (2 ^ (r + 1) : ℝ) =
      dualCodeRate r := by
  rw [dualCode_finrank r hr, Nat.log2_two_pow, dualCodeRate_def]

/-- Exact code rate `1 / 8` for the `[[8, 1, 3]]` instance (`r = 2`). -/
theorem dualCodeRate_two : dualCodeRate 2 = 1 / 8 := by
  rw [dualCodeRate_def]; norm_num

private lemma r_add_one_le_two_pow_rate (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ']; omega

/-- Closed form `dualCodeRate r = 1 / 2 - (r + 1) / 2^{r+1}` (Table I, line 207). -/
theorem dualCodeRate_eq_half_sub (r : ℕ) :
    dualCodeRate r = 1 / 2 - ((r + 1 : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ) := by
  rw [dualCodeRate_def, Nat.cast_sub (r_add_one_le_two_pow_rate r)]
  have h2 : (2 ^ (r + 1) : ℝ) = 2 * (2 ^ r : ℝ) := by rw [pow_succ']
  have hne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at h2 ⊢
  field_simp; ring

/-- `dualCodeRate` is strictly increasing for `1 ≤ r`. -/
theorem dualCodeRate_strictMono {r : ℕ} (hr : 1 ≤ r) :
    dualCodeRate r < dualCodeRate (r + 1) := by
  rw [dualCodeRate_eq_half_sub r, dualCodeRate_eq_half_sub (r + 1)]
  have hdiff : ((1 / 2 : ℝ) - ((r + 1 + 1 : ℕ) : ℝ) / (2 ^ (r + 1 + 1) : ℝ)) -
      ((1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ)) =
      (r : ℝ) / (2 ^ (r + 2) : ℝ) := by
    have hpow : (2 : ℝ) ^ (r + 1 + 1) = 2 * (2 : ℝ) ^ (r + 1) := by rw [pow_succ']
    push_cast
    rw [hpow]
    field_simp; ring
  linarith [show (0 : ℝ) < (r : ℝ) / (2 ^ (r + 2) : ℝ) by positivity]

/-- Range `[1 / 8, 1 / 2)` for `dualCodeRate r` when `2 ≤ r` (Table I, line 208). -/
theorem dualCodeRate_bounds {r : ℕ} (hr : 2 ≤ r) :
    1 / 8 ≤ dualCodeRate r ∧ dualCodeRate r < 1 / 2 := by
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => simp [dualCodeRate_two]
    | succ k ih =>
      have hlt := dualCodeRate_strictMono (r := 2 + k) (by omega)
      exact (ih (by omega)).trans hlt.le
  · rw [dualCodeRate_eq_half_sub]
    linarith [show (0 : ℝ) < ((r + 1 : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ) by positivity]

private lemma sq_le_two_pow_add_three (n : ℕ) : n * n ≤ 2 ^ (n + 3) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have hm := ih (m + 3) (by omega)
      have hpow : 2 ^ (m + 4 + 3) = 2 * 2 ^ (m + 3 + 3) := by rw [pow_succ']
      nlinarith

/-- Asymptotic rate limit `dualCodeRate r → 1 / 2` as `r → ∞`. -/
theorem tendsto_dualCodeRate : Tendsto dualCodeRate atTop (𝓝 (1 / 2 : ℝ)) := by
  have hzero : Tendsto (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ)) atTop (𝓝 0) := by
    have h8 : Tendsto (fun r : ℕ ↦ (8 : ℝ) / ((r : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun r ↦ by positivity) (fun r ↦ ?_) h8
    have hsq : ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ≤ (2 ^ (r + 4) : ℝ) := by
      exact_mod_cast sq_le_two_pow_add_three (r + 1)
    have hpow : (2 : ℝ) ^ (r + 4) = 8 * (2 : ℝ) ^ (r + 1) := by
      rw [show r + 4 = (r + 1) + 3 from by omega, pow_add]; norm_num; ring
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hp : (0 : ℝ) < (2 ^ (r + 1) : ℝ) := by positivity
    rw [div_le_div_iff₀ hp hr1]; push_cast at hsq ⊢; linarith
  have hlim : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    convert tendsto_const_nhds.sub hzero using 2; ring
  rwa [show dualCodeRate = fun r : ℕ ↦ (1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ) from
    funext dualCodeRate_eq_half_sub]

/-- Code rate `(1 / (2d)) * (K / (K + d - 1))` of the prior `[[2d(K+d-1), K, d']]` `w`-codes
in Table I (line 205). -/
@[nolint defsWithUnderscore]
noncomputable def wCodeRate (d K : ℕ) : ℝ :=
  (1 / (2 * (d : ℝ))) * ((K : ℝ) / ((K : ℝ) + (d : ℝ) - 1))

theorem wCodeRate_def (d K : ℕ) :
    wCodeRate d K = (1 / (2 * (d : ℝ))) * ((K : ℝ) / ((K : ℝ) + (d : ℝ) - 1)) := by rfl

/-- Exact Table I range `wCodeRate d K ∈ [1 / (2d²), 1 / (2d)]` for `1 ≤ d` and `1 ≤ K`. -/
theorem wCodeRate_bounds {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) :
    1 / (2 * (d : ℝ) ^ 2) ≤ wCodeRate d K ∧ wCodeRate d K ≤ 1 / (2 * (d : ℝ)) := by
  rw [wCodeRate_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK_ge : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hden_pos : (0 : ℝ) < (K : ℝ) + (d : ℝ) - 1 := by linarith
  constructor
  · have hmul : (1 : ℝ) / (d : ℝ) ≤ (K : ℝ) / ((K : ℝ) + (d : ℝ) - 1) := by
      rw [div_le_div_iff₀ hd_pos hden_pos]; nlinarith
    calc 1 / (2 * (d : ℝ) ^ 2) = (1 / (2 * (d : ℝ))) * (1 / (d : ℝ)) := by ring
      _ ≤ (1 / (2 * (d : ℝ))) * ((K : ℝ) / ((K : ℝ) + (d : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  · have hle1 : (K : ℝ) / ((K : ℝ) + (d : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    simpa using mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))

/-- Comparison with Table I entries: `[[8, 1, 3]]` improves on `[[15, 1, 4]]` (`1/15 < 1/8`),
matches `w`-codes at `d = 4` (`1/8`), and beats every `w`-code with `d ≥ 4`. -/
theorem dualCodeRate_two_table_I_comparisons :
    (1 / 15 : ℝ) < dualCodeRate 2 ∧
      ∀ d K : ℕ, 4 ≤ d → 1 ≤ K → wCodeRate d K ≤ dualCodeRate 2 := by
  rw [dualCodeRate_two]
  refine ⟨by norm_num, fun d K hd hK ↦ ?_⟩
  have hup := (wCodeRate_bounds (d := d) (by omega) hK).2
  have hd4 : (4 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have h1 : 1 / (2 * (d : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact hup.trans h1

end CodeRates

/-! ### 2. Parameter Check for Erratum 2 (`r = 2` vs `r = 3`) -/

section ParameterCheck

/-- **Erratum 2 Check (`r = 2` vs `r = 3`)**: `2^{r+1} = 8 ↔ r = 2` (`[[8, 1, 3]]`,
`dim = 2`, rate `1/8`), whereas `r = 3` gives `[[16, 4, 3]]` (`N = 16`, `dim = 16`, rate `1/4`). -/
theorem erratum2_dualCode_two_vs_three :
    (∀ r : ℕ, 2 ^ (r + 1) = 8 ↔ r = 2) ∧
      (Module.finrank ℂ (dualCode 2 (by decide)).codespace = 2 ∧ dualCodeRate 2 = 1 / 8) ∧
      (2 ^ (3 + 1) = 16 ∧ Module.finrank ℂ (dualCode 3 (by decide)).codespace = 16 ∧
        (dualCode 3 (by decide)).codeDistance = 3 ∧ dualCodeRate 3 = 1 / 4) := by
  refine ⟨fun r ↦ ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩, ?_, ?_⟩
  · by_contra hne
    have hlt_or_gt : r ≤ 1 ∨ 3 ≤ r := by omega
    rcases hlt_or_gt with h1 | h3
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_right h1 1); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_right h3 1); omega
  · have h2 := dualCode_finrank 2 (by decide)
    norm_num at h2
    exact ⟨h2, dualCodeRate_two⟩
  · have h3 := dualCode_finrank 3 (by decide)
    have hd3 := (dualCode_dist_eq_three 3 (by decide)).2
    have hr3 : dualCodeRate 3 = 1 / 4 := by rw [dualCodeRate_def]; norm_num
    norm_num at h3
    exact ⟨by norm_num, h3, hd3, hr3⟩

end ParameterCheck

/-! ### 3. Worst-Case Fidelity Polynomials, Thresholds, and Erratum 3 -/

section FidelityAndThresholds

/-- Weight-`≤ 2` binomial tail probability `∑_{i=0}^2 \binom{n}{i} p^i (1 - p)^{n - i}` from
Eqs. (11) and (13). -/
@[nolint defsWithUnderscore]
noncomputable def fidelityTwo (n : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 3, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

theorem fidelityTwo_def (n : ℕ) (p : ℝ) :
    fidelityTwo n p = ∑ i ∈ Finset.range 3, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) :=
  by rfl

/-- Polynomial form of `fidelityTwo n` in `Polynomial ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def fidelityTwoPoly (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range 3,
    Polynomial.C (n.choose i : ℝ) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (n - i)

theorem fidelityTwoPoly_def (n : ℕ) :
    fidelityTwoPoly n = ∑ i ∈ Finset.range 3,
      Polynomial.C (n.choose i : ℝ) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (n - i) := by rfl

/-- Evaluation of `fidelityTwoPoly n` at `p` equals `fidelityTwo n p`. -/
@[simp]
theorem eval_fidelityTwoPoly (n : ℕ) (p : ℝ) :
    Polynomial.eval p (fidelityTwoPoly n) = fidelityTwo n p := by
  rw [fidelityTwoPoly_def, fidelityTwo_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Exact polynomial identity for `n = 8` (correcting Eq. (11)):
`fidelityTwo 8 p = 1 - 56p³ + 210p⁴ - 336p⁵ + 280p⁶ - 120p⁷ + 21p⁸` (its `p²`-coefficient is `0`,
not `-48`). -/
theorem fidelityTwo_eight_eq (p : ℝ) :
    fidelityTwo 8 p =
      1 - 56 * p ^ 3 + 210 * p ^ 4 - 336 * p ^ 5 + 280 * p ^ 6 - 120 * p ^ 7 + 21 * p ^ 8 := by
  rw [fidelityTwo_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]; ring

private lemma one_sub_X_pow_coeff (m k : ℕ) (hk : k ≤ m) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ m).coeff k = (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
  have hlin : (1 - Polynomial.X : Polynomial ℝ) =
      Polynomial.C (-1 : ℝ) * (Polynomial.X + Polynomial.C (-1 : ℝ)) := by
    simp only [map_neg, map_one]; ring
  rw [hlin, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ k := by
    rw [← pow_add]
    have hsplit : m + (m - k) = 2 * (m - k) + k := by omega
    rw [hsplit, pow_add, pow_mul]; norm_num
  rw [← mul_assoc, hpow]

private lemma two_dvd_mul_sub_one (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases m with _ | m
  · simp
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by simp; ring⟩

private lemma choose_two_cast_real {m : ℕ} (hm : 1 ≤ m) :
    (m.choose 2 : ℝ) = ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (two_dvd_mul_sub_one m) (by norm_num), Nat.cast_mul,
    Nat.cast_sub hm]
  push_cast; ring

/-- Exact leading coefficients of `fidelityTwoPoly n` for `3 ≤ n`: constant term `1`, linear
coefficient `0`, and quadratic coefficient `0` (whereas Eqs. (11)-(13) claim `-n(n-2)`). -/
theorem fidelityTwoPoly_coeff_le_two {n : ℕ} (hn : 3 ≤ n) :
    (fidelityTwoPoly n).coeff 0 = 1 ∧ (fidelityTwoPoly n).coeff 1 = 0 ∧
      (fidelityTwoPoly n).coeff 2 = 0 := by
  rw [fidelityTwoPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul,
    Nat.sub_zero, Nat.choose_one_right, Polynomial.coeff_add]
  have h2 : (n.choose 2 : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := choose_two_cast_real (by omega)
  have hc00 := one_sub_X_pow_coeff n 0 (by omega)
  have hc01 := one_sub_X_pow_coeff n 1 (by omega)
  have hc02 := one_sub_X_pow_coeff n 2 (by omega)
  have hc10 := one_sub_X_pow_coeff (n - 1) 0 (by omega)
  have hc11 := one_sub_X_pow_coeff (n - 1) 1 (by omega)
  have hc20 := one_sub_X_pow_coeff (n - 2) 0 (by omega)
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, pow_one, neg_one_mul,
    Nat.choose_one_right, neg_one_sq] at hc00 hc01 hc02 hc10 hc11 hc20
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_pow_mul']
    simp [hc00]
  · rw [mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
    simp [hc01, hc10]
  · rw [mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
    simp only [hc02, hc11, hc20, h2, hsub1]
    ring

/-- **Erratum 3 Counterexample (Eqs. (11)-(13))**:
1. For all `n ≥ 3`, `(fidelityTwoPoly n).coeff 2 = 0 ≠ -(n*(n-2))`.
2. At `n = 8` and `p = 1 / 20`, `fidelityTwo 8 (1/20) ≥ 1 - 1/20` while `¬(1/20 ≤ 1/48)`. -/
theorem erratum3_fidelityTwo_counterexample :
    (∀ n : ℕ, 3 ≤ n → (fidelityTwoPoly n).coeff 2 ≠ -((n : ℝ) * ((n : ℝ) - 2))) ∧
      (fidelityTwo 8 (1 / 20) ≥ 1 - (1 / 20 : ℝ) ∧ ¬ ((1 / 20 : ℝ) ≤ 1 / 48) ∧
        fidelityTwo 8 (1 / 20) ≠ 1 - 48 * (1 / 20 : ℝ) ^ 2) := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [(fidelityTwoPoly_coeff_le_two hn).2.2]
    have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  · rw [fidelityTwo_eight_eq]; norm_num

/-- Exact weight-`≤ 1` success probability `(1 - p)^n + n p (1 - p)^{n-1}` for a distance-`3`
single-error-correcting code on `n` physical qubits (`1 ≤ n`). -/
@[nolint defsWithUnderscore]
noncomputable def fidelityOne (n : ℕ) (p : ℝ) : ℝ :=
  (1 - p) ^ n + (n : ℝ) * p * (1 - p) ^ (n - 1)

theorem fidelityOne_def (n : ℕ) (p : ℝ) :
    fidelityOne n p = (1 - p) ^ n + (n : ℝ) * p * (1 - p) ^ (n - 1) := by rfl

/-- Polynomial form of `fidelityOne n`. -/
@[nolint defsWithUnderscore]
noncomputable def fidelityOnePoly (n : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.X) ^ n + Polynomial.C (n : ℝ) * Polynomial.X * (1 - Polynomial.X) ^ (n - 1)

theorem fidelityOnePoly_def (n : ℕ) : fidelityOnePoly n =
    (1 - Polynomial.X) ^ n + Polynomial.C (n : ℝ) * Polynomial.X * (1 - Polynomial.X) ^ (n - 1) :=
  by rfl

@[simp]
theorem eval_fidelityOnePoly (n : ℕ) (p : ℝ) :
    Polynomial.eval p (fidelityOnePoly n) = fidelityOne n p := by
  simp [fidelityOnePoly_def, fidelityOne_def]

/-- Exact telescoping identity for `1 - fidelityOne n p` when `1 ≤ n`:
`1 - fidelityOne n p = p^2 * ∑_{j=0}^{n-2} (j + 1) (1 - p)^j`. -/
theorem one_sub_fidelityOne_eq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    1 - fidelityOne n p =
      p ^ 2 * ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℕ) : ℝ) * (1 - p) ^ j := by
  induction n, hn using Nat.le_induction with
  | base => simp [fidelityOne_def]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + m - 1 = m from by omega] at ih
    rw [show 1 + m + 1 - 1 = m + 1 from by omega, Finset.sum_range_succ, mul_add]
    have hstep : (1 - fidelityOne (1 + m + 1) p) - (1 - fidelityOne (1 + m) p) =
        ((m + 1 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ m := by
      rw [show 1 + m = m + 1 from Nat.add_comm 1 m]
      simp only [fidelityOne_def, Nat.add_sub_cancel]
      rw [pow_succ' (1 - p) (m + 1), pow_succ' (1 - p) m]
      push_cast; ring
    have hstep' : 1 - fidelityOne (1 + m + 1) p =
        (1 - fidelityOne (1 + m) p) + ((m + 1 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ m := by linarith
    rw [hstep', ih]; push_cast; ring

/-- Exact coefficients of `fidelityOnePoly n` for `2 ≤ n`: constant term `1`, linear coefficient
`0`, and `p^2`-coefficient `-n(n-1)/2` (`-28` at `n = 8`). -/
theorem fidelityOnePoly_coeff_le_two {n : ℕ} (hn : 2 ≤ n) :
    (fidelityOnePoly n).coeff 0 = 1 ∧ (fidelityOnePoly n).coeff 1 = 0 ∧
      (fidelityOnePoly n).coeff 2 = -((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  rw [fidelityOnePoly_def, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hc00 := one_sub_X_pow_coeff n 0 (by omega)
  have hc01 := one_sub_X_pow_coeff n 1 (by omega)
  have hc02 := one_sub_X_pow_coeff n 2 (by omega)
  have hc10 := one_sub_X_pow_coeff (n - 1) 0 (by omega)
  have hc11 := one_sub_X_pow_coeff (n - 1) 1 (by omega)
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, pow_one, neg_one_mul,
    Nat.choose_one_right, neg_one_sq] at hc00 hc01 hc02 hc10 hc11
  have h2 : (n.choose 2 : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := choose_two_cast_real (by omega)
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_X_mul_zero]; simp [hc00]
  · rw [Polynomial.coeff_X_mul]; simp [hc01, hc10]
  · rw [Polynomial.coeff_X_mul]; simp only [hc02, hc11, h2, hsub1]; ring

private lemma sum_range_succ_cast (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Non-Asymptotic Weight-`≤ 1` Lower Bound**: for all `1 ≤ n` and `p ∈ [0, 1]`,
`fidelityOne n p ≥ 1 - (n * (n - 1) / 2) * p^2`. -/
theorem fidelityOne_ge_one_sub_binom {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2 ≤ fidelityOne n p := by
  have hsum_le : ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℕ) : ℝ) * (1 - p) ^ j ≤
      ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
    have hterm : ∀ j ∈ Finset.range (n - 1),
        ((j + 1 : ℕ) : ℝ) * (1 - p) ^ j ≤ ((j + 1 : ℕ) : ℝ) := fun j _ ↦
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [sum_range_succ_cast, Nat.sub_add_cancel hn, Nat.cast_sub hn]
    push_cast; ring_nf; rfl
  have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg p)
  rw [← one_sub_fidelityOne_eq hn p] at hmul
  linarith

/-- **Repaired Weight-`≤ 1` Code-Capacity Threshold**: for `2 ≤ n` and
`0 ≤ p ≤ 2 / (n * (n - 1))`, `fidelityOne n p ≥ 1 - p` (`p ≤ 1 / 28` for `n = 8`). -/
theorem fidelityOne_ge_one_sub {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hpth : p ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1))) :
    1 - p ≤ fidelityOne n p := by
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hden : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hp1 : p ≤ 1 := hpth.trans (div_le_one_of_le₀ hden (by positivity))
  have hquad : ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2 ≤ p := by
    have hle : ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hpth (by linarith : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1))
      rw [mul_div_cancel₀ _ (by linarith : (n : ℝ) * ((n : ℝ) - 1) ≠ 0)] at hm
      exact hm
    calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2
        = (((n : ℝ) * ((n : ℝ) - 1) / 2) * p) * p := by ring
      _ ≤ 1 * p := mul_le_mul_of_nonneg_right hle hp0
      _ = p := one_mul p
  linarith [fidelityOne_ge_one_sub_binom (by omega : 1 ≤ n) hp0 hp1]

/-- Specialization to `n = 8` (`[[8, 1, 3]]`): weight-`≤ 1` fidelity coefficient `-28` and
threshold `p ≤ 1 / 28`. -/
theorem fidelityOne_eight_threshold {p : ℝ} (hp0 : 0 ≤ p) (hpth : p ≤ 1 / 28) :
    1 - 28 * p ^ 2 ≤ fidelityOne 8 p ∧ 1 - p ≤ fidelityOne 8 p := by
  have h1 := fidelityOne_ge_one_sub_binom (n := 8) (by decide) hp0 (by linarith)
  have h2 := fidelityOne_ge_one_sub (n := 8) (by decide) hp0 (by norm_num; exact hpth)
  exact ⟨by linarith, h2⟩

/-- Exact ratio `(15 * 13) / (8 * 6) = 65 / 16` from Section III.A (line 398), together with the
repaired weight-`≤ 1` ratio `(15 * 14) / (8 * 7) = 15 / 4`. -/
theorem threshold_improvement_ratios :
    ((15 * 13 : ℕ) : ℝ) / ((8 * 6 : ℕ) : ℝ) = 65 / 16 ∧
      ((15 * 14 : ℕ) : ℝ) / ((8 * 7 : ℕ) : ℝ) = 15 / 4 := by
  norm_num

end FidelityAndThresholds

end Papers.arxiv_2503_05249
