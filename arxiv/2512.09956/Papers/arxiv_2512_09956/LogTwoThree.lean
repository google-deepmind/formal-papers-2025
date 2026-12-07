module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Vanessa Jelmyer, "The
   Two-Step Property and the Mathematics of Musical Scale Size", arXiv:2512.09956 (v2),
   https://arxiv.org/abs/2512.09956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Semiconvergents
public import Papers.arxiv_2512_09956.Scale

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continued Fraction of $\log_2(3)$ and Convergent Step Sizes

This module develops the arithmetic of the regular continued fraction expansion of
$\log_2(3) = [1; 1, 1, 2, 2, 3, \dots]$, its convergents $a_i / b_i$, its semi-convergents,
and the convergent step ratios $I_i = 3^{b_{i-1}} / 2^{a_{i-1}}$ and
$J_i = 3^{b_{i-1} - b_i} / 2^{a_{i-1} - a_i}$ from Sections 2.1 and 2.2 of Clader and Jelmyer
(`arXiv:2512.09956v2`).

## Main declarations

- `Papers.arxiv_2512_09956.log2Three`: the irrational constant $\log_2(3)$.
- `Papers.arxiv_2512_09956.convNum`, `Papers.arxiv_2512_09956.convDen`,
  `Papers.arxiv_2512_09956.cfDigit`: the convergent numerators $a_i$, convergent denominators
  $b_i$, and partial quotients $k_i$ of $\log_2(3)$.
- `Papers.arxiv_2512_09956.stepI`, `Papers.arxiv_2512_09956.stepJ`: the step sizes
  $I_i$ and $J_i$ associated to the $i$-th convergent of $\log_2(3)$.
- `Papers.arxiv_2512_09956.initial_cfDigits`, `Papers.arxiv_2512_09956.initial_convNum_convDen`:
  exact values of $k_i, a_i, b_i$ for $0 \le i \le 5$.
- `Papers.arxiv_2512_09956.not_hasTwoStepProperty_one`: explicit counterexample showing that
  $P_1 = \{1, 2\}$ has the $1$-step property rather than the $2$-step property.

## Source correspondence

- `2StepProperty.tex` (Section 2.1 & Section 2.2, lines 136–250):
  recurrence relations, initial convergent table, step ratios $I_i$ and $J_i$, and basic
  properties of $P_1, P_2, P_5, P_6$.

## Formalization notes

- In `2StepProperty.tex`, Theorem `\ref{thm:old}` (line 244) and Proposition `\ref{prop:deletion}`
  (line 485) state the $2$-step property for all $i \ge 1$ (with $k = 0$ at $i = 1$), whereas
  at $i = 1$ we have $b_1 = 1$ and $P_1 = \{1, 2\}$, which has $1$ distinct step ratio (`2`)
  rather than $2$. See `not_hasTwoStepProperty_one` and `Papers/arxiv_2512_09956/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2512_09956

/-! ### Convergents and partial quotients of $\log_2(3)$ -/

/-- The irrational constant $\log_2(3)$. -/
noncomputable def log2Three : ℝ :=
  Real.logb 2 3

/-- Definitional equality for `log2Three`. -/
theorem log2Three_def : log2Three = Real.logb 2 3 := rfl

/-- The `i`-th convergent numerator $a_i$ of $\log_2(3)$. -/
noncomputable def convNum (i : ℕ) : ℤ :=
  (log2Three.convergent i).num

/-- The `i`-th convergent denominator $b_i$ of $\log_2(3)$. -/
noncomputable def convDen (i : ℕ) : ℕ :=
  (log2Three.convergent i).den

/-- The `i`-th partial quotient $k_i$ of $\log_2(3)$, with `k_0 = ⌊log₂(3)⌋` and
`k_{n+1} = log2Three.partialQuotient n`. -/
noncomputable def cfDigit : ℕ → ℕ
  | 0 => ⌊log2Three⌋.toNat
  | n + 1 => log2Three.partialQuotient n

/-- The continued fraction of `log2Three` never terminates. -/
theorem not_terminatedAt_log2Three (n : ℕ) :
    ¬(GenContFract.of log2Three).TerminatedAt n :=
  irrational_logb_two_three.not_of_terminatedAt n

/-- Rational bounds `p / q < log2Three` from `2 ^ p < 3 ^ q` for `0 < q`. -/
theorem div_lt_log2Three_of_pow_lt {p q : ℕ} (hq : 0 < q) (hpq : 2 ^ p < 3 ^ q) :
    (p : ℝ) / (q : ℝ) < log2Three := by
  unfold log2Three
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpowR : (2 : ℝ) ^ p < (3 : ℝ) ^ q := by exact_mod_cast hpq
  have hlog := (Real.logb_lt_logb_iff h2gt1 (pow_pos h2pos p) (pow_pos (by norm_num) q)).mpr hpowR
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2gt1, mul_one] at hlog
  exact (div_lt_iff₀ hqR).mpr (by linarith)

/-- Rational bounds `log2Three < p / q` from `3 ^ q < 2 ^ p` for `0 < q`. -/
theorem log2Three_lt_div_of_pow_lt {p q : ℕ} (hq : 0 < q) (hqp : 3 ^ q < 2 ^ p) :
    log2Three < (p : ℝ) / (q : ℝ) := by
  unfold log2Three
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpowR : (3 : ℝ) ^ q < (2 : ℝ) ^ p := by exact_mod_cast hqp
  have hlog := (Real.logb_lt_logb_iff h2gt1 (pow_pos (by norm_num) q) (pow_pos h2pos p)).mpr hpowR
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2gt1, mul_one] at hlog
  exact (lt_div_iff₀ hqR).mpr (by linarith)

private lemma floor_eq_of_div_bounds {x : ℝ} {p q p' q' : ℕ} (d : ℕ)
    (hq : 0 < q) (hq' : 0 < q')
    (hlow : (p : ℝ) / (q : ℝ) < x) (hhigh : x < (p' : ℝ) / (q' : ℝ))
    (hd_low : d * q ≤ p) (hd_high : p' ≤ (d + 1) * q') :
    ⌊x⌋ = (d : ℤ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hd_le_x : (d : ℝ) ≤ x := by
    have h1 : (d : ℝ) ≤ (p : ℝ) / (q : ℝ) := (le_div_iff₀ hqR).mpr (by exact_mod_cast hd_low)
    exact h1.trans hlow.le
  have hx_lt_d1 : x < (d : ℝ) + 1 := by
    have h2 : (p' : ℝ) / (q' : ℝ) ≤ (d : ℝ) + 1 :=
      (div_le_iff₀ hq'R).mpr (by exact_mod_cast hd_high)
    exact hhigh.trans_le h2
  exact Int.floor_eq_iff.mpr ⟨hd_le_x, by exact_mod_cast hx_lt_d1⟩

private lemma inv_fract_bounds_of_div_bounds {x : ℝ} {p q p' q' : ℕ} (d : ℕ)
    (hq : 0 < q) (hq' : 0 < q')
    (hlow : (p : ℝ) / (q : ℝ) < x) (hhigh : x < (p' : ℝ) / (q' : ℝ))
    (hd_low : d * q < p) (hd_high : p' ≤ (d + 1) * q') :
    Int.fract x ≠ 0 ∧
      (q' : ℝ) / ((p' - d * q' : ℕ) : ℝ) < (Int.fract x)⁻¹ ∧
      (Int.fract x)⁻¹ < (q : ℝ) / ((p - d * q : ℕ) : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hfl := floor_eq_of_div_bounds d hq hq' hlow hhigh hd_low.le hd_high
  have hd_le_x : (d : ℝ) ≤ x := (Int.floor_eq_iff.mp hfl).1
  have hfr_eq : Int.fract x = x - (d : ℝ) := by
    rw [Int.fract, hfl, Int.cast_natCast]
  have hfr_pos : 0 < Int.fract x := by
    rw [hfr_eq]
    have hlt_d : (d : ℝ) < (p : ℝ) / (q : ℝ) := (lt_div_iff₀ hqR).mpr (by exact_mod_cast hd_low)
    linarith
  have hfr_low : ((p - d * q : ℕ) : ℝ) / (q : ℝ) < Int.fract x := by
    rw [Nat.cast_sub hd_low.le, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hqR.ne', hfr_eq]
    linarith
  have hsub_high : d * q' ≤ p' := by
    have hmul : (d : ℝ) * (q' : ℝ) < (p' : ℝ) := (lt_div_iff₀ hq'R).mp (hd_le_x.trans_lt hhigh)
    exact_mod_cast hmul.le
  have hfr_high : Int.fract x < ((p' - d * q' : ℕ) : ℝ) / (q' : ℝ) := by
    rw [Nat.cast_sub hsub_high, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hq'R.ne', hfr_eq]
    linarith
  have hnum_low_pos : 0 < ((p - d * q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd_low
  refine ⟨hfr_pos.ne', ?_, ?_⟩
  · have hinv := inv_strictAnti₀ hfr_pos hfr_high
    rwa [inv_div] at hinv
  · have hinv := inv_strictAnti₀ (div_pos hnum_low_pos hqR) hfr_low
    rwa [inv_div] at hinv

private lemma stream_succ_of_fract_ne_zero {ξ : ℝ} (hξ : Int.fract ξ ≠ 0) (m : ℕ) :
    GenContFract.IntFractPair.stream ξ (m + 1) =
      GenContFract.IntFractPair.stream (Int.fract ξ)⁻¹ m := by
  induction m with
  | zero =>
    rw [GenContFract.IntFractPair.stream_succ_of_some
      (GenContFract.IntFractPair.stream_zero ξ) hξ,
      GenContFract.IntFractPair.stream_zero]
    rfl
  | succ m ih =>
    rw [GenContFract.IntFractPair.stream, ih]
    rfl

private lemma partDens_get?_eq_stream_map (ξ : ℝ) (n : ℕ) :
    (GenContFract.of ξ).partDens.get? n =
      (GenContFract.IntFractPair.stream ξ (n + 1)).map (fun p ↦ (p.b : ℝ)) := by
  cases hs : (GenContFract.of ξ).s.get? n with
  | none =>
    have ht : (GenContFract.of ξ).TerminatedAt n := hs
    have hnone : GenContFract.IntFractPair.stream ξ (n + 1) = none :=
      GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp ht
    rw [GenContFract.partDens, Stream'.Seq.map_get?, hs, hnone]
    rfl
  | some gp =>
    obtain ⟨ifp, hstream, hb⟩ :=
      GenContFract.IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
    rw [GenContFract.partDen_eq_s_b hs, hstream, Option.map_some, hb]

private lemma partialQuotient_zero_of_floor {ξ : ℝ} (hne : Int.fract ξ ≠ 0) {d : ℕ}
    (hf : ⌊(Int.fract ξ)⁻¹⌋ = (d : ℤ)) :
    ξ.partialQuotient 0 = d := by
  rw [Real.partialQuotient_def, partDens_get?_eq_stream_map,
    stream_succ_of_fract_ne_zero hne 0, GenContFract.IntFractPair.stream_zero]
  simp [GenContFract.IntFractPair.of, hf]

private lemma partialQuotient_succ_of_fract_ne_zero {ξ : ℝ} (hξ : Int.fract ξ ≠ 0) (n : ℕ) :
    ξ.partialQuotient (n + 1) = (Int.fract ξ)⁻¹.partialQuotient n := by
  rw [Real.partialQuotient_def, Real.partialQuotient_def, partDens_get?_eq_stream_map,
    partDens_get?_eq_stream_map, stream_succ_of_fract_ne_zero hξ (n + 1)]

/-- Initial continued-fraction partial quotients `k_0 = 1, k_1 = 1, k_2 = 1, k_3 = 2, k_4 = 2,
k_5 = 3` of $\log_2(3)$. -/
theorem initial_cfDigits :
    cfDigit 0 = 1 ∧ cfDigit 1 = 1 ∧ cfDigit 2 = 1 ∧
      cfDigit 3 = 2 ∧ cfDigit 4 = 2 ∧ cfDigit 5 = 3 := by
  have hlow0 : (84 : ℝ) / 53 < log2Three :=
    div_lt_log2Three_of_pow_lt (by norm_num) (by norm_num)
  have hhigh0 : log2Three < (65 : ℝ) / 41 :=
    log2Three_lt_div_of_pow_lt (by norm_num) (by norm_num)
  have hf0 := floor_eq_of_div_bounds
    1 (by norm_num) (by norm_num) hlow0 hhigh0 (by norm_num) (by norm_num)
  obtain ⟨hne0, hlow1, hhigh1⟩ := inv_fract_bounds_of_div_bounds
    1 (by norm_num) (by norm_num) hlow0 hhigh0 (by norm_num) (by norm_num)
  have hf1 := floor_eq_of_div_bounds
    1 (by norm_num) (by norm_num) hlow1 hhigh1 (by norm_num) (by norm_num)
  obtain ⟨hne1, hlow2, hhigh2⟩ := inv_fract_bounds_of_div_bounds
    1 (by norm_num) (by norm_num) hlow1 hhigh1 (by norm_num) (by norm_num)
  have hf2 := floor_eq_of_div_bounds
    1 (by norm_num) (by norm_num) hlow2 hhigh2 (by norm_num) (by norm_num)
  obtain ⟨hne2, hlow3, hhigh3⟩ := inv_fract_bounds_of_div_bounds
    1 (by norm_num) (by norm_num) hlow2 hhigh2 (by norm_num) (by norm_num)
  have hf3 := floor_eq_of_div_bounds
    2 (by norm_num) (by norm_num) hlow3 hhigh3 (by norm_num) (by norm_num)
  obtain ⟨hne3, hlow4, hhigh4⟩ := inv_fract_bounds_of_div_bounds
    2 (by norm_num) (by norm_num) hlow3 hhigh3 (by norm_num) (by norm_num)
  have hf4 := floor_eq_of_div_bounds
    2 (by norm_num) (by norm_num) hlow4 hhigh4 (by norm_num) (by norm_num)
  obtain ⟨hne4, hlow5, hhigh5⟩ := inv_fract_bounds_of_div_bounds
    2 (by norm_num) (by norm_num) hlow4 hhigh4 (by norm_num) (by norm_num)
  have hf5 := floor_eq_of_div_bounds
    3 (by norm_num) (by norm_num) hlow5 hhigh5 (by norm_num) (by norm_num)
  have hd0 : cfDigit 0 = 1 := by simp [cfDigit, hf0]
  have hd1 : cfDigit 1 = 1 := partialQuotient_zero_of_floor hne0 hf1
  have hd2 : cfDigit 2 = 1 := by
    rw [cfDigit, partialQuotient_succ_of_fract_ne_zero hne0 0,
      partialQuotient_zero_of_floor hne1 hf2]
  have hd3 : cfDigit 3 = 2 := by
    rw [cfDigit, partialQuotient_succ_of_fract_ne_zero hne0 1,
      partialQuotient_succ_of_fract_ne_zero hne1 0, partialQuotient_zero_of_floor hne2 hf3]
  have hd4 : cfDigit 4 = 2 := by
    rw [cfDigit, partialQuotient_succ_of_fract_ne_zero hne0 2,
      partialQuotient_succ_of_fract_ne_zero hne1 1,
      partialQuotient_succ_of_fract_ne_zero hne2 0, partialQuotient_zero_of_floor hne3 hf4]
  have hd5 : cfDigit 5 = 3 := by
    rw [cfDigit, partialQuotient_succ_of_fract_ne_zero hne0 3,
      partialQuotient_succ_of_fract_ne_zero hne1 2,
      partialQuotient_succ_of_fract_ne_zero hne2 1,
      partialQuotient_succ_of_fract_ne_zero hne3 0, partialQuotient_zero_of_floor hne4 hf5]
  exact ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩

/-- Every partial quotient `cfDigit i` of $\log_2(3)$ is at least `1`. -/
theorem one_le_cfDigit (i : ℕ) : 1 ≤ cfDigit i := by
  cases i with
  | zero =>
    rw [initial_cfDigits.1]
  | succ n =>
    exact irrational_logb_two_three.one_le_partialQuotient n

/-- Base values `a_0 = 1`, `b_0 = 1`, `a_1 = 2`, `b_1 = 1` of the convergents of $\log_2(3)$. -/
theorem convNum_convDen_zero_one :
    convNum 0 = 1 ∧ convDen 0 = 1 ∧ convNum 1 = 2 ∧ convDen 1 = 1 := by
  have hfl0 : ⌊log2Three⌋ = 1 := by
    have h0 : ⌊log2Three⌋.toNat = 1 := initial_cfDigits.1
    omega
  have h0 : log2Three.convergent 0 = 1 := by
    rw [Real.convergent_zero, hfl0, Int.cast_one]
  have hne0 : Int.fract log2Three ≠ 0 := by
    rw [Int.fract, hfl0, Int.cast_one, sub_ne_zero]
    exact irrational_logb_two_three.ne_one
  have hfl1 : ⌊(Int.fract log2Three)⁻¹⌋ = 1 := by
    have h1 : log2Three.partialQuotient 0 = 1 := initial_cfDigits.2.1
    have hcast := Real.cast_partialQuotient_of_not_terminatedAt (not_terminatedAt_log2Three 0)
    rw [h1, partDens_get?_eq_stream_map, stream_succ_of_fract_ne_zero hne0 0,
      GenContFract.IntFractPair.stream_zero] at hcast
    simp only [GenContFract.IntFractPair.of, Option.map_some, Option.getD_some,
      Nat.cast_one] at hcast
    exact_mod_cast hcast.symm
  have h1 : log2Three.convergent 1 = 2 := by
    rw [Real.convergent_succ, Real.convergent_zero, hfl0, hfl1]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold convNum; rw [h0]; rfl
  · unfold convDen; rw [h0]; rfl
  · unfold convNum; rw [h1]; rfl
  · unfold convDen; rw [h1]; rfl

/-- Three-term recurrence `a_{i+2} = k_{i+2} * a_{i+1} + a_i`. -/
theorem convNum_add_two (i : ℕ) :
    convNum (i + 2) = (cfDigit (i + 2) : ℤ) * convNum (i + 1) + convNum i :=
  Real.num_convergent_add_two (not_terminatedAt_log2Three (i + 1))

/-- Three-term recurrence `b_{i+2} = k_{i+2} * b_{i+1} + b_i`. -/
theorem convDen_add_two (i : ℕ) :
    convDen (i + 2) = cfDigit (i + 2) * convDen (i + 1) + convDen i :=
  Real.den_convergent_add_two (not_terminatedAt_log2Three (i + 1))

/-- Unimodular determinant identity `a_i * b_{i+1} - b_i * a_{i+1} = (-1)^{i+1}`. -/
theorem convDet (i : ℕ) :
    convNum i * (convDen (i + 1) : ℤ) - (convDen i : ℤ) * convNum (i + 1) =
      (-1 : ℤ) ^ (i + 1) :=
  Real.num_convergent_mul_den_sub (not_terminatedAt_log2Three i)

/-- Every convergent denominator `convDen i` is strictly positive. -/
theorem convDen_pos (i : ℕ) : 0 < convDen i :=
  (log2Three.convergent i).pos

/-- Convergent denominators `b_i` are strictly increasing for `1 ≤ i`. -/
theorem convDen_lt_succ {i : ℕ} (hi : 1 ≤ i) : convDen i < convDen (i + 1) := by
  rcases Nat.exists_eq_add_of_le hi with ⟨m, rfl⟩
  rw [Nat.add_comm 1 m, convDen_add_two m]
  have hk := one_le_cfDigit (m + 2)
  have hb1 := convDen_pos (m + 1)
  have hb0 := convDen_pos m
  nlinarith

/-- Strict monotonicity of `convDen` on `{i | 1 ≤ i}`. -/
theorem convDen_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : convDen i < convDen j := by
  induction hij with
  | refl => exact convDen_lt_succ hi
  | step hlt ih => exact ih.trans (convDen_lt_succ (hi.trans (Nat.le_of_lt hlt)))

/-- Linear lower bound `i ≤ convDen i` for all `i : ℕ`. -/
theorem le_convDen (i : ℕ) : i ≤ convDen i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [convNum_convDen_zero_one.2.2.2]
    · exact Nat.succ_le_of_lt (ih.trans_lt (convDen_lt_succ hm))

/-- Every integer `n ≥ 2` lies in a unique convergent interval `[b_{i-1}, b_i)` with `i ≥ 2`. -/
theorem exists_convDen_interval {n : ℕ} (hn : 2 ≤ n) :
    ∃ i : ℕ, 2 ≤ i ∧ convDen (i - 1) ≤ n ∧ n < convDen i := by
  have hex : ∃ m : ℕ, n < convDen m :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_convDen _)⟩
  let m := Nat.find hex
  have hm_lt : n < convDen m := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hlt
    interval_cases m
    · rw [convNum_convDen_zero_one.2.1] at hm_lt; omega
    · rw [convNum_convDen_zero_one.2.2.2] at hm_lt; omega
  have hm_pred : convDen (m - 1) ≤ n := not_lt.mp (Nat.find_min hex (by omega))
  exact ⟨m, hm2, hm_pred, hm_lt⟩

/-- Initial convergent numerators and denominators for `2 ≤ i ≤ 5`. -/
theorem initial_convNum_convDen :
    (convNum 2 = 3 ∧ convDen 2 = 2) ∧
    (convNum 3 = 8 ∧ convDen 3 = 5) ∧
    (convNum 4 = 19 ∧ convDen 4 = 12) ∧
    (convNum 5 = 65 ∧ convDen 5 = 41) := by
  obtain ⟨ha0, hb0, ha1, hb1⟩ := convNum_convDen_zero_one
  obtain ⟨_, _, hk2, hk3, hk4, hk5⟩ := initial_cfDigits
  have h2n : convNum 2 = 3 := by rw [convNum_add_two 0, hk2, ha1, ha0]; norm_num
  have h2d : convDen 2 = 2 := by rw [convDen_add_two 0, hk2, hb1, hb0]
  have h3n : convNum 3 = 8 := by rw [convNum_add_two 1, hk3, h2n, ha1]; norm_num
  have h3d : convDen 3 = 5 := by rw [convDen_add_two 1, hk3, h2d, hb1]
  have h4n : convNum 4 = 19 := by rw [convNum_add_two 2, hk4, h3n, h2n]; norm_num
  have h4d : convDen 4 = 12 := by rw [convDen_add_two 2, hk4, h3d, h2d]
  have h5n : convNum 5 = 65 := by rw [convNum_add_two 3, hk5, h4n, h3n]; norm_num
  have h5d : convDen 5 = 41 := by rw [convDen_add_two 3, hk5, h4d, h3d]
  exact ⟨⟨h2n, h2d⟩, ⟨h3n, h3d⟩, ⟨h4n, h4d⟩, ⟨h5n, h5d⟩⟩

/-- Initial rational convergents $a_i / b_i$ of $\log_2(3)$ for $0 \le i \le 5$
(`Equation \ref{eq:convergents}` and `Table \ref{eq:tableofks}`, lines 174–193 of
`2StepProperty.tex`). -/
theorem initial_convergents :
    log2Three.convergent 0 = 1 ∧
    log2Three.convergent 1 = 2 ∧
    log2Three.convergent 2 = 3 / 2 ∧
    log2Three.convergent 3 = 8 / 5 ∧
    log2Three.convergent 4 = 19 / 12 ∧
    log2Three.convergent 5 = 65 / 41 := by
  obtain ⟨ha0, hb0, ha1, hb1⟩ := convNum_convDen_zero_one
  obtain ⟨⟨ha2, hb2⟩, ⟨ha3, hb3⟩, ⟨ha4, hb4⟩, ⟨ha5, hb5⟩⟩ := initial_convNum_convDen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Rat.num_div_den (log2Three.convergent 0)]
    change ((convNum 0 : ℚ) / (convDen 0 : ℚ)) = 1
    rw [ha0, hb0]; norm_num
  · rw [← Rat.num_div_den (log2Three.convergent 1)]
    change ((convNum 1 : ℚ) / (convDen 1 : ℚ)) = 2
    rw [ha1, hb1]; norm_num
  · rw [← Rat.num_div_den (log2Three.convergent 2)]
    change ((convNum 2 : ℚ) / (convDen 2 : ℚ)) = 3 / 2
    rw [ha2, hb2]; norm_num
  · rw [← Rat.num_div_den (log2Three.convergent 3)]
    change ((convNum 3 : ℚ) / (convDen 3 : ℚ)) = 8 / 5
    rw [ha3, hb3]; norm_num
  · rw [← Rat.num_div_den (log2Three.convergent 4)]
    change ((convNum 4 : ℚ) / (convDen 4 : ℚ)) = 19 / 12
    rw [ha4, hb4]; norm_num
  · rw [← Rat.num_div_den (log2Three.convergent 5)]
    change ((convNum 5 : ℚ) / (convDen 5 : ℚ)) = 65 / 41
    rw [ha5, hb5]; norm_num

/-! ### Convergent step sizes $I_i$ and $J_i$ and sign alternation -/

/-- The primary convergent step ratio $I_i = 3^{b_{i-1}} / 2^{a_{i-1}}$ for $i \ge 1$. -/
noncomputable def stepI (i : ℕ) : ℚ :=
  pythagoreanNote (convDen (i - 1)) (convNum (i - 1))

/-- Definitional equality for `stepI`. -/
theorem stepI_def (i : ℕ) :
    stepI i = pythagoreanNote (convDen (i - 1)) (convNum (i - 1)) := rfl

/-- The secondary convergent step ratio $J_i = 3^{b_{i-1} - b_i} / 2^{a_{i-1} - a_i}$ for
$i \ge 1$. -/
noncomputable def stepJ (i : ℕ) : ℚ :=
  pythagoreanNote (convDen (i - 1)) (convNum (i - 1)) /
    pythagoreanNote (convDen i) (convNum i)

/-- Definitional equality for `stepJ`. -/
theorem stepJ_def (i : ℕ) :
    stepJ i = pythagoreanNote (convDen (i - 1)) (convNum (i - 1)) /
      pythagoreanNote (convDen i) (convNum i) := rfl

/-- `stepI i` is strictly positive. -/
@[simp]
theorem stepI_pos (i : ℕ) : 0 < stepI i :=
  pythagoreanNote_pos _ _

/-- `stepJ i` is strictly positive. -/
@[simp]
theorem stepJ_pos (i : ℕ) : 0 < stepJ i :=
  div_pos (pythagoreanNote_pos _ _) (pythagoreanNote_pos _ _)

/-- Base-2 logarithm of `stepI i`. -/
theorem logb_two_stepI (i : ℕ) :
    Real.logb 2 (stepI i : ℝ) = (convDen (i - 1) : ℝ) * log2Three - (convNum (i - 1) : ℝ) := by
  rw [stepI_def, pythagoreanNote_def, log2Three_def]
  push_cast
  rw [Real.logb_div (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    Real.logb_pow, ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Base-2 logarithm of `stepJ i`. -/
theorem logb_two_stepJ (i : ℕ) :
    Real.logb 2 (stepJ i : ℝ) =
      ((convDen (i - 1) : ℝ) - (convDen i : ℝ)) * log2Three -
        ((convNum (i - 1) : ℝ) - (convNum i : ℝ)) := by
  rw [stepJ_def, pythagoreanNote_def, pythagoreanNote_def, log2Three_def]
  push_cast
  rw [Real.logb_div (div_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)))
      (div_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))),
    Real.logb_div (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    Real.logb_div (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    Real.logb_pow, Real.logb_pow,
    ← Real.rpow_intCast, ← Real.rpow_intCast,
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- Fundamental logarithmic span identity: across $b_i - b_{i-1}$ steps of $I_i$ and $b_{i-1}$
steps of $J_i$, the base-2 logarithms sum to $(-1)^{i+1}$. -/
theorem logb_step_combination {i : ℕ} (hi : 1 ≤ i) :
    ((convDen i : ℝ) - (convDen (i - 1) : ℝ)) * Real.logb 2 (stepI i : ℝ) +
      (convDen (i - 1) : ℝ) * Real.logb 2 (stepJ i : ℝ) = (-1 : ℝ) ^ (i + 1) := by
  rw [logb_two_stepI, logb_two_stepJ]
  have hdet : ((convNum (i - 1) * (convDen i : ℤ) -
      (convDen (i - 1) : ℤ) * convNum i : ℤ) : ℝ) = ((-1 : ℤ) ^ i : ℝ) := by
    have hd := convDet (i - 1)
    have hidx : i - 1 + 1 = i := Nat.sub_add_cancel hi
    rw [hidx] at hd
    exact_mod_cast hd
  push_cast at hdet
  calc ((convDen i : ℝ) - (convDen (i - 1) : ℝ)) *
        ((convDen (i - 1) : ℝ) * log2Three - (convNum (i - 1) : ℝ)) +
        (convDen (i - 1) : ℝ) * (((convDen (i - 1) : ℝ) - (convDen i : ℝ)) * log2Three -
          ((convNum (i - 1) : ℝ) - (convNum i : ℝ)))
      = -(convNum (i - 1) * (convDen i : ℝ) - (convDen (i - 1) : ℝ) * convNum i) := by ring
    _ = -((-1 : ℝ) ^ i) := by rw [hdet]
    _ = (-1 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring

/-- Concrete counterexample for `Theorem \ref{thm:old}` and `Proposition \ref{prop:deletion}` at
`i = 1`: `b_1 = 1` and $P_1 = \{1, 2\}$ has the $1$-step property rather than the $2$-step
property. -/
theorem not_hasTwoStepProperty_one : ¬HasTwoStepProperty 1 := by
  have hlen := length_pythagoreanScale (n := 1) le_rfl
  have h1 : (1 : ℚ) ∈ pythagoreanScale 1 := by
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
    exact ⟨0, 0, Nat.zero_lt_one, by simp⟩
  have h2 : (2 : ℚ) ∈ pythagoreanScale 1 := by
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
    exact ⟨0, -1, Nat.zero_lt_one, by simp⟩
  have hpair := pairwise_lt_pythagoreanScale 1
  cases hs : pythagoreanScale 1 with
  | nil => simp [hs] at hlen
  | cons x xs =>
    cases xs with
    | nil => simp [hs] at hlen
    | cons y ys =>
      cases ys with
      | cons z zs => simp [hs] at hlen
      | nil =>
        rw [hs] at h1 h2 hpair
        have hxy : x < y := (List.pairwise_cons.mp hpair).1 y (List.mem_cons_self ..)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with hx | hx <;> rcases h2 with hy | hy <;> try linarith
        rw [hasTwoStepProperty_iff, stepCount_def, hs, ← hx, ← hy]
        norm_num

end Papers.arxiv_2512_09956
