module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, "Tribonacci-Lucas numbers
   that are palindromic concatenations of two distinct repdigits", arXiv:2509.05984,
   https://arxiv.org/abs/2509.05984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05984.Step1AndLLLReduction

/-!
# Section 3.3 Step 2 Bound Reduction (`m ≤ 60`) via Convergent `p₁₀₇ / q₁₀₇`

This module completes the Step 2 Dujella--Pethő bound reduction in Section 3.3 of Mahadi
Ddamulira, *"Tribonacci-Lucas numbers that are palindromic concatenations of two distinct
repdigits"* (`arXiv:2509.05984`).

For the `4,535` non-degenerate triples `(d₁, d₂, ℓ)` with `1 ≤ d₁ ≤ 9`, `0 ≤ d₂ ≤ 9`,
`d₁ ≠ d₂`, `1 ≤ ℓ ≤ 56`, and `(d₁, d₂, ℓ) ≠ (1, 0, 1)`, we certify via pure-integer
fixed-point arithmetic at the 107th convergent `p₁₀₇ / q₁₀₇` of `κ = log 10 / log α` that
`Real.distInt (μ₂(d₁, d₂, ℓ) * q₁₀₇) ≥ 1800000 / 10¹⁰ = 1.8 × 10⁻⁴`, yielding
`ε ≥ 1.57 × 10⁻⁴ > 0` at `M = 10⁵¹` and therefore `m ≤ 60` via
`dujellaPetho_rpow_lt_log_div`. Combined with the LLL bound `m ≤ 56` for `(1, 0, 1)`
(`step2_bound_m_case_1_0_1`) and the trivial case `m < 2`, every solution with `n > 500`
satisfies `m ≤ 60`.

We also record a compiling counterexample (`step2_q98_counterexample`) showing that at the
source paper's stated 98th convergent `p₉₈ / q₉₈` (`line 633`), the triple `(d₁, d₂, ℓ) =
(9, 8, 56)` yields `ε < 0` for both `M = 10⁵¹` and `M = 1.8 × 10⁵⁰`.

## Main declarations

* `Papers.arxiv_2509_05984.distInt_mu2_mul_q107_ge`: certified lower bound
  `1800000 / 10¹⁰ ≤ Real.distInt (μ₂(d₁, d₂, ℓ) * q₁₀₇)` across all `4,535` non-degenerate
  triples.
* `Papers.arxiv_2509_05984.step2_bound_m_of_ne_1_0_1`: Dujella--Pethő bound `m ≤ 60` for
  `(d₁, d₂, ℓ) ≠ (1, 0, 1)`.
* `Papers.arxiv_2509_05984.bound_m_le_60`: combined Step 2 bound `m ≤ 60` for all `n > 500`.
* `Papers.arxiv_2509_05984.distInt_kappa_mul_q98_ge`: lower bound
  `330 / 10⁵⁵ ≤ Real.distInt (κ q₉₈)`.
* `Papers.arxiv_2509_05984.step2_q98_counterexample`: counterexample showing `ε < 0` at
  `p₉₈ / q₉₈` for `(d₁, d₂, ℓ) = (9, 8, 56)`.

## Source correspondence

* Section 3.3 (`lines 609–661`): `distInt_mu2_mul_q107_ge`,
  `step2_bound_m_of_ne_1_0_1`, `bound_m_le_60`.

## Formalization Notes

* In Section 3.3 (`line 633`), applying Lemma `\label{DP}` at `p₉₈ / q₉₈` with `M = 10⁵¹` gives
  `M ‖κ q₉₈‖ > 0.033`, which exceeds `‖μ₂(d₁, d₂, ℓ) q₉₈‖` on `364` triples (e.g.
  `(d₁, d₂, ℓ) = (9, 8, 56)`, where `‖μ₂ q₉₈‖ < 0.002`; proved in `step2_q98_counterexample`).
  Advancing to the 107th convergent `p₁₀₇ / q₁₀₇` yields `ε > 1.57 × 10⁻⁴` uniformly over all
  `4,535` non-degenerate triples and proves `m ≤ 60`.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### 1. Digit Shift Enclosures at `q₁₀₇` (Scale `10¹⁰`) -/

private def step2Scale10 : ℤ := (10 : ℤ) ^ 10

private lemma step2Scale10_pos : 0 < step2Scale10 := by decide

private def step2DigitRemLo : ℕ → ℤ
  | 1 => 6537569373
  | 2 => 7186035360
  | 3 => 8268784686
  | 4 => 7834501348
  | 5 => 5889103385
  | 6 => 8917250674
  | 7 => 5434007725
  | 8 => 8482967335
  | _ => 0

private def step2DigitRemHi : ℕ → ℤ
  | 1 => 6537569374
  | 2 => 7186035361
  | 3 => 8268784687
  | 4 => 7834501349
  | 5 => 5889103386
  | 6 => 8917250675
  | 7 => 5434007726
  | 8 => 8482967336
  | _ => 0

private lemma logDigitDivNine_mul_q107_shift_aux {d : ℕ} {nSh rLo rHi : ℤ}
    (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hlo : (nSh * step2Scale10 + rLo) * logAlphaLo130 ≤
      logDigitDivNineLo130 d * (kappaQ107 : ℤ) * step2Scale10)
    (hhi : logDigitDivNineHi130 d * (kappaQ107 : ℤ) * step2Scale10 ≤
      (nSh * step2Scale10 + rHi) * logAlphaHi130)
    (hnonpos : logDigitDivNineHi130 d ≤ 0) :
    (rLo : ℝ) / (step2Scale10 : ℝ) ≤
        Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) - nSh ∧
      Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) - nSh ≤
        (rHi : ℝ) / (step2Scale10 : ℝ) := by
  obtain ⟨hdl, hdu⟩ := logDigitDivNine_enclosure_130 hd1 hd9
  obtain ⟨hαl, hαu⟩ := logAlpha_enclosure_130
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hS10 : (0 : ℝ) < step2Scale10 := by exact_mod_cast step2Scale10_pos
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hαLo_pos : (0 : ℝ) < logAlphaLo130 := by exact_mod_cast (by decide : 0 < logAlphaLo130)
  have hαHi_pos : (0 : ℝ) < logAlphaHi130 := by exact_mod_cast (by decide : 0 < logAlphaHi130)
  have hdu_np : Real.log ((d : ℝ) / 9) ≤ 0 :=
    hdu.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnonpos) hS.le)
  have hq_nn : (0 : ℝ) ≤ (kappaQ107 : ℝ) := Nat.cast_nonneg _
  have hloR : ((nSh : ℝ) * step2Scale10 + rLo) * logAlphaLo130 ≤
      (logDigitDivNineLo130 d : ℝ) * (kappaQ107 : ℝ) * step2Scale10 := by exact_mod_cast hlo
  have hhiR : (logDigitDivNineHi130 d : ℝ) * (kappaQ107 : ℝ) * step2Scale10 ≤
      ((nSh : ℝ) * step2Scale10 + rHi) * logAlphaHi130 := by exact_mod_cast hhi
  have hleft : (nSh : ℝ) + (rLo : ℝ) / step2Scale10 ≤
      Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) := by
    have h1 : (nSh : ℝ) + (rLo : ℝ) / step2Scale10 ≤
        ((logDigitDivNineLo130 d : ℝ) / logScale130) /
          ((logAlphaLo130 : ℝ) / logScale130) * (kappaQ107 : ℝ) := by
      rw [div_div_div_cancel_right₀ hS.ne']
      have hdiv : ((nSh : ℝ) * step2Scale10 + rLo) / step2Scale10 ≤
          (logDigitDivNineLo130 d : ℝ) * (kappaQ107 : ℝ) / logAlphaLo130 := by
        rw [div_le_div_iff₀ hS10 hαLo_pos]; linarith
      have hl : (nSh : ℝ) + (rLo : ℝ) / step2Scale10 =
          ((nSh : ℝ) * step2Scale10 + rLo) / step2Scale10 := by field_simp [hS10.ne']
      rw [hl, div_mul_eq_mul_div]; exact hdiv
    have h2 : ((logDigitDivNineLo130 d : ℝ) / logScale130) /
        ((logAlphaLo130 : ℝ) / logScale130) ≤
        Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha := by
      have hb : ((logDigitDivNineLo130 d : ℝ) / logScale130) / ((logAlphaLo130 : ℝ) / logScale130) ≤
          Real.log ((d : ℝ) / 9) / ((logAlphaLo130 : ℝ) / logScale130) :=
        div_le_div_of_nonneg_right hdl (div_pos hαLo_pos hS).le
      have hc : Real.log ((d : ℝ) / 9) / ((logAlphaLo130 : ℝ) / logScale130) ≤
          Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha := by
        rw [div_le_div_iff₀ (div_pos hαLo_pos hS) hlogα_pos]
        exact mul_le_mul_of_nonpos_left hαl hdu_np
      exact hb.trans hc
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hq_nn)
  have hright : Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) ≤
      (nSh : ℝ) + (rHi : ℝ) / step2Scale10 := by
    have h1 : Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha ≤
        ((logDigitDivNineHi130 d : ℝ) / logScale130) / ((logAlphaHi130 : ℝ) / logScale130) := by
      have ha : Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha ≤
          Real.log ((d : ℝ) / 9) / ((logAlphaHi130 : ℝ) / logScale130) := by
        rw [div_le_div_iff₀ hlogα_pos (div_pos hαHi_pos hS)]
        exact mul_le_mul_of_nonpos_left hαu hdu_np
      have hb : Real.log ((d : ℝ) / 9) / ((logAlphaHi130 : ℝ) / logScale130) ≤
          ((logDigitDivNineHi130 d : ℝ) / logScale130) / ((logAlphaHi130 : ℝ) / logScale130) :=
        div_le_div_of_nonneg_right hdu (div_pos hαHi_pos hS).le
      exact ha.trans hb
    have h2 : ((logDigitDivNineHi130 d : ℝ) / logScale130) /
        ((logAlphaHi130 : ℝ) / logScale130) * (kappaQ107 : ℝ) ≤
        (nSh : ℝ) + (rHi : ℝ) / step2Scale10 := by
      rw [div_div_div_cancel_right₀ hS.ne']
      have hdiv : (logDigitDivNineHi130 d : ℝ) * (kappaQ107 : ℝ) / logAlphaHi130 ≤
          ((nSh : ℝ) * step2Scale10 + rHi) / step2Scale10 := by
        rw [div_le_div_iff₀ hαHi_pos hS10]; linarith
      have hr : (nSh : ℝ) + (rHi : ℝ) / step2Scale10 =
          ((nSh : ℝ) * step2Scale10 + rHi) / step2Scale10 := by field_simp [hS10.ne']
      rw [hr, div_mul_eq_mul_div]; exact hdiv
    exact (mul_le_mul_of_nonneg_right h1 hq_nn).trans h2
  exact ⟨by linarith, by linarith⟩

private lemma exists_logDigitDivNine_mul_q107_shift {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    ∃ nD : ℤ,
      (step2DigitRemLo d : ℝ) / (step2Scale10 : ℝ) ≤
          Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) - nD ∧
        Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) - nD ≤
          (step2DigitRemHi d : ℝ) / (step2Scale10 : ℝ) := by
  interval_cases d
  · refine ⟨-32480451732156508851983021887515672365425739406223052897, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨-22234010028526946856974513775237296010123069188289614040, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨-16240225866078254425991510943757836182712869703111526449, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨-11987568324897384861966005662958919654820398970356175183, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨-8688950867873500519408995284317676383519344431569956878, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨-5993784162448692430983002831479459827410199485178087592, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨-3715053181895755591797994785301525501199668181809714313, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨-1741126621267822866957497550680543299517728752422736326, ?_⟩
    exact logDigitDivNine_mul_q107_shift_aux (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · refine ⟨0, ?_⟩
    simp [step2DigitRemLo, step2DigitRemHi]

/-! ### 2. Pure-Integer Certificate Verifier for Step 2 at `q₁₀₇` -/

private def step2Terms (ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then 55
  else if ℓ ≤ 2 then 22
  else if ℓ ≤ 3 then 13
  else if ℓ ≤ 4 then 9
  else if ℓ ≤ 5 then 7
  else if ℓ ≤ 6 then 6
  else if ℓ ≤ 7 then 5
  else if ℓ ≤ 9 then 4
  else if ℓ ≤ 12 then 3
  else if ℓ ≤ 21 then 2
  else 1

private def step2Threshold10 : ℤ := 1800000

private def step2CheckTriple (d₁ d₂ ℓ : ℕ) : Bool :=
  let nTerms := step2Terms ℓ
  let rLoD := step2DigitRemLo d₁
  let rHiD := step2DigitRemHi d₁
  let qInt : ℤ := 2 * (d₁ : ℤ) * (10 : ℤ) ^ ℓ + ((d₂ : ℤ) - d₁)
  let (lo, hi) :=
    if d₁ < d₂ then
      let pInt : ℤ := (d₂ : ℤ) - d₁
      let aLo := artanhFixedLo kappaKLo10 pInt qInt nTerms
      let aHi := artanhFixedHi kappaKHi10 pInt qInt nTerms
      (rLoD + aLo - 1, rHiD + aHi + 1)
    else
      let pInt : ℤ := (d₁ : ℤ) - d₂
      let aLo := artanhFixedLo kappaKLo10 pInt qInt nTerms
      let aHi := artanhFixedHi kappaKHi10 pInt qInt nTerms
      (rLoD - aHi - 1, rHiD - aLo + 1)
  let remLo := lo.emod step2Scale10
  let remHi := remLo + (hi - lo)
  decide (step2Threshold10 ≤ remLo ∧ remHi ≤ step2Scale10 - step2Threshold10)

private lemma artanh_mul_K107_enclosure {p q : ℤ} {N : ℕ} (hp : 0 ≤ p) (hpq : p < q) :
    (artanhFixedLo kappaKLo10 p q N : ℝ) / (step2Scale10 : ℝ) ≤
        ((kappaQ107 : ℝ) / Real.log tribonacciAlpha) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) ∧
      ((kappaQ107 : ℝ) / Real.log tribonacciAlpha) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) ≤
        (artanhFixedHi kappaKHi10 p q N : ℝ) / (step2Scale10 : ℝ) := by
  have hKlo_pos : (0 : ℤ) < kappaKLo10 := by decide
  have hKhi_pos : (0 : ℤ) < kappaKHi10 := by decide
  have hKloR : (0 : ℝ) < kappaKLo10 := by exact_mod_cast hKlo_pos
  have hKhiR : (0 : ℝ) < kappaKHi10 := by exact_mod_cast hKhi_pos
  have hS10 : (0 : ℝ) < step2Scale10 := by exact_mod_cast step2Scale10_pos
  have hS10_eq : (step2Scale10 : ℝ) = (10 : ℝ) ^ 10 := by
    rw [step2Scale10]; norm_num
  obtain ⟨hKlo, hKhi⟩ := q107_div_logAlpha_enclosure_10
  rw [← hS10_eq] at hKlo hKhi
  have hlog_nn : 0 ≤ Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) := by
    apply Real.log_nonneg
    have hpR : (0 : ℝ) ≤ p := by exact_mod_cast hp
    have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
    rw [one_le_div (by linarith)]; linarith
  have haLo := artanhFixedLo_div_le_log hKlo_pos hp hpq N
  have haHi := log_le_artanhFixedHi_div hKhi_pos hp hpq N
  have hlo1 : (artanhFixedLo kappaKLo10 p q N : ℝ) ≤
      (kappaKLo10 : ℝ) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) := by
    rwa [div_le_iff₀ hKloR, mul_comm] at haLo
  have hhi1 : (kappaKHi10 : ℝ) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) ≤
      (artanhFixedHi kappaKHi10 p q N : ℝ) := by
    rwa [le_div_iff₀ hKhiR, mul_comm] at haHi
  refine ⟨?_, ?_⟩
  · calc (artanhFixedLo kappaKLo10 p q N : ℝ) / step2Scale10
        ≤ ((kappaKLo10 : ℝ) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p))) / step2Scale10 :=
          div_le_div_of_nonneg_right hlo1 hS10.le
      _ = ((kappaKLo10 : ℝ) / step2Scale10) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) := by
          rw [mul_div_right_comm]
      _ ≤ ((kappaQ107 : ℝ) / Real.log tribonacciAlpha) *
            Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) :=
          mul_le_mul_of_nonneg_right hKlo hlog_nn
  · calc ((kappaQ107 : ℝ) / Real.log tribonacciAlpha) *
            Real.log (((q : ℝ) + p) / ((q : ℝ) - p))
        ≤ ((kappaKHi10 : ℝ) / step2Scale10) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p)) :=
          mul_le_mul_of_nonneg_right hKhi hlog_nn
      _ = ((kappaKHi10 : ℝ) * Real.log (((q : ℝ) + p) / ((q : ℝ) - p))) / step2Scale10 := by
          rw [mul_div_right_comm]
      _ ≤ (artanhFixedHi kappaKHi10 p q N : ℝ) / step2Scale10 :=
          div_le_div_of_nonneg_right hhi1 hS10.le

private lemma distInt_mu2_mul_q107_ge_of_step2CheckTriple {d₁ d₂ ℓ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hℓ1 : 1 ≤ ℓ) (hℓ56 : ℓ ≤ 56)
    (hchk : step2CheckTriple d₁ d₂ ℓ = true) :
    let den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
    (1800000 : ℝ) / (10 : ℝ) ^ 10 ≤
      Real.distInt (Real.log (den₂ / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ)) := by
  dsimp only
  set den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
  have hd₁_pos : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
  have h10ℓ : (10 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hℓ1
  have hden₂_pos : 0 < den₂ := by
    have hd1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    have hd2 : (0 : ℝ) ≤ d₂ := Nat.cast_nonneg d₂
    dsimp only [den₂]; nlinarith
  have hd1pow_pos : (0 : ℝ) < (d₁ : ℝ) * (10 : ℝ) ^ ℓ := by positivity
  have hlog_split :
      Real.log (den₂ / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) =
        (ℓ : ℝ) * (kappa * (kappaQ107 : ℝ)) +
        Real.log ((d₁ : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) +
        ((kappaQ107 : ℝ) / Real.log tribonacciAlpha) *
          Real.log (den₂ / ((d₁ : ℝ) * (10 : ℝ) ^ ℓ)) := by
    have hrat : den₂ / 9 = (10 : ℝ) ^ ℓ * ((d₁ : ℝ) / 9) * (den₂ / ((d₁ : ℝ) * (10 : ℝ) ^ ℓ)) := by
      field_simp [hd1pow_pos.ne']
    rw [hrat, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, kappa_def]
    ring
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hS10 : (0 : ℝ) < step2Scale10 := by exact_mod_cast step2Scale10_pos
  have hS10_eq : (step2Scale10 : ℝ) = (10 : ℝ) ^ 10 := by
    rw [step2Scale10]; norm_num
  -- Term 1: ℓ * (κ q₁₀₇ - p₁₀₇) ∈ [-1 / 10^10, 1 / 10^10]
  have hterm1 : |((ℓ : ℝ) * (kappa * (kappaQ107 : ℝ)) - ((ℓ : ℤ) * kappaP107 : ℤ))| ≤
      1 / (step2Scale10 : ℝ) := by
    have hrew : (ℓ : ℝ) * (kappa * (kappaQ107 : ℝ)) - (((ℓ : ℤ) * kappaP107 : ℤ) : ℝ) =
        (ℓ : ℝ) * (kappa * (kappaQ107 : ℝ) - (kappaP107 : ℝ)) := by push_cast; ring
    rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ), hS10_eq]
    have hℓR : (ℓ : ℝ) ≤ 56 := by exact_mod_cast hℓ56
    calc (ℓ : ℝ) * |kappa * (kappaQ107 : ℝ) - (kappaP107 : ℝ)|
        ≤ 56 * (23 / (10 : ℝ) ^ 57) :=
          mul_le_mul hℓR kappa_convergent_107_err (abs_nonneg _) (by norm_num)
      _ ≤ 1 / (10 : ℝ) ^ 10 := by norm_num
  have hterm1_lo : -(1 / (step2Scale10 : ℝ)) ≤
      (ℓ : ℝ) * (kappa * (kappaQ107 : ℝ)) - (ℓ : ℝ) * (kappaP107 : ℝ) := by
    have h := (abs_le.mp hterm1).1; push_cast at h; exact h
  have hterm1_hi : (ℓ : ℝ) * (kappa * (kappaQ107 : ℝ)) - (ℓ : ℝ) * (kappaP107 : ℝ) ≤
      1 / (step2Scale10 : ℝ) := by
    have h := (abs_le.mp hterm1).2; push_cast at h; exact h
  -- Term 2: digit shift enclosure
  obtain ⟨nD, hDlo, hDhi⟩ := exists_logDigitDivNine_mul_q107_shift hd₁ hd₁9
  -- Term 3: artanh enclosure
  set qInt : ℤ := 2 * (d₁ : ℤ) * (10 : ℤ) ^ ℓ + ((d₂ : ℤ) - d₁)
  have h10ℓZ : (10 : ℤ) ≤ (10 : ℤ) ^ ℓ := by
    simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) hℓ1
  set nTerms := step2Terms ℓ
  set pair : ℤ × ℤ :=
    if d₁ < d₂ then
      let pInt : ℤ := (d₂ : ℤ) - d₁
      (step2DigitRemLo d₁ + artanhFixedLo kappaKLo10 pInt qInt nTerms - 1,
        step2DigitRemHi d₁ + artanhFixedHi kappaKHi10 pInt qInt nTerms + 1)
    else
      let pInt : ℤ := (d₁ : ℤ) - d₂
      (step2DigitRemLo d₁ - artanhFixedHi kappaKHi10 pInt qInt nTerms - 1,
        step2DigitRemHi d₁ - artanhFixedLo kappaKLo10 pInt qInt nTerms + 1)
  have hchk' : step2Threshold10 ≤ pair.1.emod step2Scale10 ∧
      pair.1.emod step2Scale10 + (pair.2 - pair.1) ≤ step2Scale10 - step2Threshold10 := by
    simpa only [step2CheckTriple, pair, qInt, nTerms, decide_eq_true_eq] using hchk
  have hsum_encl :
      (pair.1 : ℝ) / step2Scale10 ≤
          Real.log (den₂ / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) -
            ((ℓ : ℝ) * (kappaP107 : ℝ) + (nD : ℝ)) ∧
        Real.log (den₂ / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) -
            ((ℓ : ℝ) * (kappaP107 : ℝ) + (nD : ℝ)) ≤
          (pair.2 : ℝ) / step2Scale10 := by
    rw [hlog_split]
    have hrearr :
        (ℓ : ℝ) * (kappa * (kappaQ107 : ℝ)) +
          Real.log ((d₁ : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) +
          ((kappaQ107 : ℝ) / Real.log tribonacciAlpha) *
            Real.log (den₂ / ((d₁ : ℝ) * (10 : ℝ) ^ ℓ)) -
          ((ℓ : ℝ) * (kappaP107 : ℝ) + (nD : ℝ)) =
        ((ℓ : ℝ) * (kappa * (kappaQ107 : ℝ)) - (ℓ : ℝ) * (kappaP107 : ℝ)) +
        (Real.log ((d₁ : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ) - (nD : ℝ)) +
        ((kappaQ107 : ℝ) / Real.log tribonacciAlpha) *
          Real.log (den₂ / ((d₁ : ℝ) * (10 : ℝ) ^ ℓ)) := by ring
    rw [hrearr]
    by_cases hlt : d₁ < d₂
    · simp only [pair, hlt, ↓reduceIte]
      set pInt : ℤ := (d₂ : ℤ) - d₁
      have hp_nn : 0 ≤ pInt := by dsimp only [pInt]; omega
      have hpq : pInt < qInt := by dsimp only [pInt, qInt]; nlinarith
      have harg : den₂ / ((d₁ : ℝ) * (10 : ℝ) ^ ℓ) =
          ((qInt : ℝ) + pInt) / ((qInt : ℝ) - pInt) := by
        dsimp only [den₂, qInt, pInt]; push_cast
        have hqp : 2 * (d₁ : ℝ) * (10 : ℝ) ^ ℓ + ((d₂ : ℝ) - d₁) - ((d₂ : ℝ) - d₁) ≠ 0 := by
          nlinarith
        field_simp [hd1pow_pos.ne', hqp]; ring
      obtain ⟨haLo, haHi⟩ := artanh_mul_K107_enclosure (N := nTerms) hp_nn hpq
      rw [← harg] at haLo haHi
      push_cast
      refine ⟨?_, ?_⟩
      · have h1 : ((step2DigitRemLo d₁ : ℝ) + artanhFixedLo kappaKLo10 pInt qInt nTerms - 1) /
            step2Scale10 = (step2DigitRemLo d₁ : ℝ) / step2Scale10 +
            (artanhFixedLo kappaKLo10 pInt qInt nTerms : ℝ) / step2Scale10 - 1 / step2Scale10 := by
          ring
        linarith
      · have h2 : ((step2DigitRemHi d₁ : ℝ) + artanhFixedHi kappaKHi10 pInt qInt nTerms + 1) /
            step2Scale10 = (step2DigitRemHi d₁ : ℝ) / step2Scale10 +
            (artanhFixedHi kappaKHi10 pInt qInt nTerms : ℝ) / step2Scale10 + 1 / step2Scale10 := by
          ring
        linarith
    · simp only [pair, hlt, ↓reduceIte]
      set pInt : ℤ := (d₁ : ℤ) - d₂
      have hp_nn : 0 ≤ pInt := by dsimp only [pInt]; omega
      have hpq : pInt < qInt := by dsimp only [pInt, qInt]; nlinarith
      have harg : den₂ / ((d₁ : ℝ) * (10 : ℝ) ^ ℓ) =
          (((qInt : ℝ) + pInt) / ((qInt : ℝ) - pInt))⁻¹ := by
        rw [inv_div]
        dsimp only [den₂, qInt, pInt]; push_cast
        have hqp : 2 * (d₁ : ℝ) * (10 : ℝ) ^ ℓ + ((d₂ : ℝ) - d₁) + ((d₁ : ℝ) - d₂) ≠ 0 := by
          nlinarith
        rw [div_eq_div_iff hd1pow_pos.ne' hqp]; ring
      obtain ⟨haLo, haHi⟩ := artanh_mul_K107_enclosure (N := nTerms) hp_nn hpq
      have hlog_neg : Real.log (den₂ / ((d₁ : ℝ) * (10 : ℝ) ^ ℓ)) =
          -Real.log (((qInt : ℝ) + pInt) / ((qInt : ℝ) - pInt)) := by
        rw [harg, Real.log_inv]
      rw [hlog_neg, mul_neg]
      push_cast
      refine ⟨?_, ?_⟩
      · have h1 : ((step2DigitRemLo d₁ : ℝ) - artanhFixedHi kappaKHi10 pInt qInt nTerms - 1) /
            step2Scale10 = (step2DigitRemLo d₁ : ℝ) / step2Scale10 -
            (artanhFixedHi kappaKHi10 pInt qInt nTerms : ℝ) / step2Scale10 - 1 / step2Scale10 := by
          ring
        linarith
      · have h2 : ((step2DigitRemHi d₁ : ℝ) - artanhFixedLo kappaKLo10 pInt qInt nTerms + 1) /
            step2Scale10 = (step2DigitRemHi d₁ : ℝ) / step2Scale10 -
            (artanhFixedLo kappaKLo10 pInt qInt nTerms : ℝ) / step2Scale10 + 1 / step2Scale10 := by
          ring
        linarith
  set qSh : ℤ := pair.1.ediv step2Scale10
  set remLo : ℤ := pair.1.emod step2Scale10
  set remHi : ℤ := remLo + (pair.2 - pair.1)
  have hdivmod : pair.1 = step2Scale10 * qSh + remLo := (Int.mul_ediv_add_emod _ _).symm
  have hlo_shift : (remLo : ℝ) / step2Scale10 = (pair.1 : ℝ) / step2Scale10 - (qSh : ℝ) := by
    have hR : (pair.1 : ℝ) = (step2Scale10 : ℝ) * qSh + remLo := by exact_mod_cast hdivmod
    rw [hR]; field_simp [hS10.ne']; ring
  have hhi_shift : (remHi : ℝ) / step2Scale10 = (pair.2 : ℝ) / step2Scale10 - (qSh : ℝ) := by
    have hR : (remHi : ℝ) = (remLo : ℝ) + ((pair.2 : ℝ) - (pair.1 : ℝ)) := by
      dsimp only [remHi]; push_cast; ring
    have hR1 : (pair.1 : ℝ) = (step2Scale10 : ℝ) * qSh + remLo := by exact_mod_cast hdivmod
    rw [hR, hR1]; field_simp [hS10.ne']; ring
  have hres := distInt_ge_of_shift_enclosure
    (x := Real.log (den₂ / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ))
    (n := (ℓ : ℤ) * kappaP107 + nD + qSh) (rLo := remLo) (rHi := remHi)
    (S := step2Scale10) (T := step2Threshold10) step2Scale10_pos
    (by push_cast; linarith [hsum_encl.1, hlo_shift])
    (by push_cast; linarith [hsum_encl.2, hhi_shift])
    hchk'.1 hchk'.2
  simpa only [step2Threshold10, hS10_eq, Int.cast_ofNat] using hres

/-! ### 3. Exhaustive Verification Over All `4,535` Non-Degenerate Triples -/

private def step2CheckForEll (ℓ : ℕ) : Bool :=
  (List.range 9).all fun i =>
    let d₁ := i + 1
    (List.range 10).all fun d₂ =>
      if d₁ == d₂ then true
      else if d₁ == 1 && d₂ == 0 && ℓ == 1 then true
      else step2CheckTriple d₁ d₂ ℓ

private def step2CheckRange (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun k => step2CheckForEll (lo + k)

private lemma step2CheckTriple_of_range {lo hi d₁ d₂ ℓ : ℕ}
    (hrange : step2CheckRange lo hi = true)
    (hℓ_lo : lo ≤ ℓ) (hℓ_hi : ℓ ≤ hi) (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9)
    (hd₁₂ : d₁ ≠ d₂) (hne : ¬(d₁ = 1 ∧ d₂ = 0 ∧ ℓ = 1)) :
    step2CheckTriple d₁ d₂ ℓ = true := by
  rw [step2CheckRange, List.all_eq_true] at hrange
  have hℓ_chk := hrange (ℓ - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (ℓ - lo) = ℓ by omega, step2CheckForEll, List.all_eq_true] at hℓ_chk
  have hd1_chk := hℓ_chk (d₁ - 1) (List.mem_range.mpr (by omega))
  rw [show d₁ - 1 + 1 = d₁ by omega, List.all_eq_true] at hd1_chk
  have hd2_chk := hd1_chk d₂ (List.mem_range.mpr (by omega))
  have h1 : (d₁ == d₂) = false := beq_false_of_ne hd₁₂
  have h2 : (d₁ == 1 && d₂ == 0 && ℓ == 1) = false := by
    by_contra h
    have ht : (d₁ == 1 && d₂ == 0 && ℓ == 1) = true := Bool.eq_true_of_not_eq_false h
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hne ⟨ht.1.1, ht.1.2, ht.2⟩
  simpa only [h1, h2, Bool.false_eq_true, ↓reduceIte] using hd2_chk

private lemma step2CheckRange_1_1 : step2CheckRange 1 1 = true := by decide
private lemma step2CheckRange_2_4 : step2CheckRange 2 4 = true := by decide
private lemma step2CheckRange_5_10 : step2CheckRange 5 10 = true := by decide
private lemma step2CheckRange_11_22 : step2CheckRange 11 22 = true := by decide
private lemma step2CheckRange_23_40 : step2CheckRange 23 40 = true := by decide
private lemma step2CheckRange_41_56 : step2CheckRange 41 56 = true := by decide

/-- Certified lower bound `1800000 / 10¹⁰ ≤ Real.distInt (μ₂(d₁, d₂, ℓ) * q₁₀₇)` across all
`4,535` non-degenerate triples `(d₁, d₂, ℓ)` with `1 ≤ d₁ ≤ 9`, `0 ≤ d₂ ≤ 9`, `d₁ ≠ d₂`,
`1 ≤ ℓ ≤ 56`, and `(d₁, d₂, ℓ) ≠ (1, 0, 1)`. -/
theorem distInt_mu2_mul_q107_ge {d₁ d₂ ℓ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁₂ : d₁ ≠ d₂)
    (hℓ1 : 1 ≤ ℓ) (hℓ56 : ℓ ≤ 56) (hne : ¬(d₁ = 1 ∧ d₂ = 0 ∧ ℓ = 1)) :
    let den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
    (1800000 : ℝ) / (10 : ℝ) ^ 10 ≤
      Real.distInt (Real.log (den₂ / 9) / Real.log tribonacciAlpha * (kappaQ107 : ℝ)) := by
  have hchk : step2CheckTriple d₁ d₂ ℓ = true := by
    by_cases h1 : ℓ ≤ 1
    · exact step2CheckTriple_of_range step2CheckRange_1_1 (by omega) h1 hd₁ hd₁9 hd₂9 hd₁₂ hne
    · by_cases h4 : ℓ ≤ 4
      · exact step2CheckTriple_of_range step2CheckRange_2_4 (by omega) h4 hd₁ hd₁9 hd₂9 hd₁₂ hne
      · by_cases h10 : ℓ ≤ 10
        · exact step2CheckTriple_of_range step2CheckRange_5_10 (by omega) h10 hd₁ hd₁9 hd₂9 hd₁₂
            hne
        · by_cases h22 : ℓ ≤ 22
          · exact step2CheckTriple_of_range step2CheckRange_11_22 (by omega) h22 hd₁ hd₁9 hd₂9
              hd₁₂ hne
          · by_cases h40 : ℓ ≤ 40
            · exact step2CheckTriple_of_range step2CheckRange_23_40 (by omega) h40 hd₁ hd₁9 hd₂9
                hd₁₂ hne
            · exact step2CheckTriple_of_range step2CheckRange_41_56 (by omega) hℓ56 hd₁ hd₁9 hd₂9
                hd₁₂ hne
  exact distInt_mu2_mul_q107_ge_of_step2CheckTriple hd₁ hd₁9 hℓ1 hℓ56 hchk

/-! ### 4. Step 2 Bound `m ≤ 60` and Counterexample at `p₉₈ / q₉₈` -/

/-- **Step 2 Dujella--Pethő reduction (`(d₁, d₂, ℓ) ≠ (1, 0, 1)`)**: every solution with `n > 500`,
`m ≥ 2`, and `(d₁, d₂, ℓ) ≠ (1, 0, 1)` satisfies `m ≤ 60`. -/
theorem step2_bound_m_of_ne_1_0_1 {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm2 : 2 ≤ m)
    (hne : ¬(d₁ = 1 ∧ d₂ = 0 ∧ ℓ = 1))
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) : m ≤ 60 := by
  have hℓ56 : ℓ ≤ 56 := bound_ell_le_56 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ (by omega) heq
  obtain ⟨hlen_ub, -⟩ := initial_bounds_solution hd₁9 hd₂9 hd₁ hd₁₂ hℓ (by omega) heq
  have hlm_le_M : ℓ + m ≤ 10 ^ 51 := by
    have hR : ((ℓ + m : ℕ) : ℝ) < (10 : ℝ) ^ 51 := by push_cast; linarith
    exact_mod_cast hR.le
  have hineq := step2_reduction_ineq hn hd₁9 hd₂9 hd₁ hℓ hm2 heq
  dsimp only at hineq
  set den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
  set μ : ℝ := Real.log (den₂ / 9) / Real.log tribonacciAlpha
  have hdist_mu := distInt_mu2_mul_q107_ge hd₁ hd₁9 hd₂9 hd₁₂ hℓ hℓ56 hne
  dsimp only at hdist_mu
  have hdist_k := distInt_kappa_mul_q107_le
  set ε : ℝ := dujellaPethoEps (10 ^ 51) kappa μ (kappa.convergent 107).den
  have hε_ge : (1570000 : ℝ) / (10 : ℝ) ^ 10 ≤ ε := by
    dsimp only [ε]; rw [dujellaPethoEps_def, kappa_convergent_107_den]
    have hmul : ((10 ^ 51 : ℕ) : ℝ) * Real.distInt (kappa * (kappaQ107 : ℝ)) ≤
        (230000 : ℝ) / (10 : ℝ) ^ 10 := by
      have h1 := mul_le_mul_of_nonneg_left hdist_k
        (by positivity : (0 : ℝ) ≤ ((10 ^ 51 : ℕ) : ℝ))
      have h2 : ((10 ^ 51 : ℕ) : ℝ) * (23 / (10 : ℝ) ^ 57) = (230000 : ℝ) / (10 : ℝ) ^ 10 := by
        push_cast; norm_num
      linarith
    linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) hε_ge
  have hdp := dujellaPetho_rpow_lt_log_div (M := 10 ^ 51)
    (q := (kappa.convergent 107).den) (kappa.convergent 107).pos
    (A := 38 / Real.log tribonacciAlpha) (B := 10) (κ := (m : ℝ))
    (by norm_num) hε_pos
    (m := ((ℓ + m : ℕ) : ℤ)) (n := (n : ℤ))
    (by simpa only [Int.natAbs_natCast] using hlm_le_M)
    (by simpa only [Int.cast_natCast] using hineq)
  have hq107_lt : ((kappa.convergent 107).den : ℝ) < 9.01 * (10 : ℝ) ^ 54 := by
    rw [kappa_convergent_107_den]
    have hnat : 100 * kappaQ107 < 901 * 10 ^ 54 := by decide
    have hR : (100 : ℝ) * (kappaQ107 : ℝ) < 901 * (10 : ℝ) ^ 54 := by exact_mod_cast hnat
    linarith
  have hlogα_gt := log_tribonacciAlpha_gt_0609
  have hA_lt : 38 / Real.log tribonacciAlpha < 63 := by
    rw [div_lt_iff₀ (Real.log_pos one_lt_tribonacciAlpha)]; linarith
  have harg_lt : (38 / Real.log tribonacciAlpha) * ((kappa.convergent 107).den : ℝ) / ε <
      (10 : ℝ) ^ (61 : ℕ) := by
    rw [div_lt_iff₀ hε_pos]
    have hnum : (38 / Real.log tribonacciAlpha) * ((kappa.convergent 107).den : ℝ) <
        63 * (9.01 * (10 : ℝ) ^ 54) :=
      mul_lt_mul'' hA_lt hq107_lt (by positivity) (Nat.cast_nonneg _)
    have hden : 63 * (9.01 * (10 : ℝ) ^ 54) <
        (10 : ℝ) ^ (61 : ℕ) * ((1570000 : ℝ) / (10 : ℝ) ^ 10) := by norm_num
    nlinarith [hε_ge]
  have hlog_lt : Real.log ((38 / Real.log tribonacciAlpha) * ((kappa.convergent 107).den : ℝ) / ε) /
      Real.log 10 < 61 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    have h1 := Real.log_lt_log (by positivity) harg_lt
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hm_lt61 : (m : ℝ) < 61 := hdp.trans hlog_lt
  have hm_nat : m < 61 := by exact_mod_cast hm_lt61
  omega

/-- **Section 3.3, Step 2**: every solution `(n, d₁, d₂, ℓ, m)` with `n > 500` satisfies
`m ≤ 60`. -/
theorem bound_m_le_60 {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) : m ≤ 60 := by
  by_cases hm2 : 2 ≤ m
  · by_cases h101 : d₁ = 1 ∧ d₂ = 0 ∧ ℓ = 1
    · obtain ⟨rfl, rfl, rfl⟩ := h101
      exact (step2_bound_m_case_1_0_1 hn hm2 heq).trans (by decide)
    · exact step2_bound_m_of_ne_1_0_1 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm2 h101 heq
  · omega

/-- Lower bound `330 / 10⁵⁵ ≤ Real.distInt (κ q₉₈)` certifying the exact magnitude of
`‖κ q₉₈‖`. -/
theorem distInt_kappa_mul_q98_ge :
    330 / (10 : ℝ) ^ 55 ≤ Real.distInt (kappa * (kappaQ98 : ℝ)) := by
  obtain ⟨hkl, _⟩ := kappa_enclosure_130
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hq_nn : (0 : ℝ) ≤ (kappaQ98 : ℝ) := Nat.cast_nonneg _
  have hloZ : (330 : ℤ) * logScale130 ≤
      (kappaLo130 * (kappaQ98 : ℤ) - kappaP98 * logScale130) * (10 : ℤ) ^ 55 := by decide
  have hloR : (330 : ℝ) * logScale130 ≤
      ((kappaLo130 : ℝ) * (kappaQ98 : ℝ) - (kappaP98 : ℝ) * logScale130) * (10 : ℝ) ^ 55 := by
    exact_mod_cast hloZ
  have hdiff_ge : 330 / (10 : ℝ) ^ 55 ≤ kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ) := by
    have h1 : (kappaLo130 : ℝ) / logScale130 * (kappaQ98 : ℝ) ≤ kappa * (kappaQ98 : ℝ) :=
      mul_le_mul_of_nonneg_right hkl hq_nn
    have h2 : 330 / (10 : ℝ) ^ 55 ≤
        (kappaLo130 : ℝ) / logScale130 * (kappaQ98 : ℝ) - (kappaP98 : ℝ) := by
      have hid : (kappaLo130 : ℝ) / logScale130 * (kappaQ98 : ℝ) - (kappaP98 : ℝ) =
          ((kappaLo130 : ℝ) * (kappaQ98 : ℝ) - (kappaP98 : ℝ) * logScale130) / logScale130 := by
        field_simp [hS.ne']
      rw [hid, div_le_div_iff₀ (by positivity) hS]; linarith
    linarith
  have hdiff_le : kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ) < 1 / 2 := by
    have herr := (abs_le.mp kappa_convergent_98_err).2
    linarith [show (331 : ℝ) / (10 : ℝ) ^ 55 < 1 / 2 by norm_num]
  have h330_pos : (0 : ℝ) < 330 / (10 : ℝ) ^ 55 := by positivity
  have hround : round (kappa * (kappaQ98 : ℝ)) = kappaP98 := by
    rw [round_eq]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [Real.distInt_def, hround, abs_of_pos (by linarith)]
  exact hdiff_ge

/-- **Source erratum counterexample (Section 3.3, `line 633`)**: at the 98th convergent `p₉₈ / q₉₈`
and triple `(d₁, d₂, ℓ) = (9, 8, 56)`, the Dujella--Pethő quantity
`ε = ‖μ₂(9, 8, 56) q₉₈‖ - M ‖κ q₉₈‖` is strictly negative for both `M = 10⁵¹` (as stated on
`line 633`) and `M = 1.8 × 10⁵⁰`. -/
theorem step2_q98_counterexample :
    let den₂ : ℝ := 9 * (10 : ℝ) ^ 56 - (9 - 8)
    let μ₂ : ℝ := Real.log (den₂ / 9) / Real.log tribonacciAlpha
    Real.distInt (μ₂ * ((kappa.convergent 98).den : ℝ)) -
        ((10 ^ 51 : ℕ) : ℝ) * Real.distInt (kappa * ((kappa.convergent 98).den : ℝ)) < 0 ∧
      Real.distInt (μ₂ * ((kappa.convergent 98).den : ℝ)) -
        ((18 * 10 ^ 49 : ℕ) : ℝ) *
          Real.distInt (kappa * ((kappa.convergent 98).den : ℝ)) < 0 := by
  dsimp only
  rw [kappa_convergent_98_den]
  set u : ℝ := 1 / (9 * (10 : ℝ) ^ 56)
  have hu_pos : 0 < u := by positivity
  have hu_lt : |u| < 1 := by rw [abs_of_pos hu_pos]; dsimp only [u]; norm_num
  have hden_eq : (9 * (10 : ℝ) ^ 56 - (9 - 8)) / 9 = (10 : ℝ) ^ 56 * (1 - u) := by
    dsimp only [u]; field_simp; ring
  have hlog_eq :
      Real.log ((9 * (10 : ℝ) ^ 56 - (9 - 8)) / 9) / Real.log tribonacciAlpha * (kappaQ98 : ℝ) -
          (56 * kappaP98 : ℤ) =
        56 * (kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ)) +
        ((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * Real.log (1 - u) := by
    have h1u : 0 < 1 - u := by dsimp only [u]; norm_num
    rw [hden_eq, Real.log_mul (by positivity) h1u.ne', Real.log_pow, kappa_def]
    push_cast; ring
  have hlog1u : |Real.log (1 - u)| ≤ u / (1 - u) := by
    have h := abs_log_one_sub_add_sum_le hu_lt 0
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, pow_one,
      Nat.cast_zero, one_mul, abs_of_pos hu_pos] at h
    exact h
  have hq98_lt : (kappaQ98 : ℝ) < 1.05 * (10 : ℝ) ^ 52 := by
    have hR : (100 : ℝ) * (kappaQ98 : ℝ) < 105 * (10 : ℝ) ^ 52 := by
      exact_mod_cast (by decide : 100 * kappaQ98 < 105 * 10 ^ 52)
    linarith
  have hlogα_gt := log_tribonacciAlpha_gt_0609
  have hK98_lt : (kappaQ98 : ℝ) / Real.log tribonacciAlpha < 2 * (10 : ℝ) ^ 52 := by
    rw [div_lt_iff₀ (Real.log_pos one_lt_tribonacciAlpha)]; linarith
  have hu_bound : u / (1 - u) < 1 / (4 * (10 : ℝ) ^ 56) := by
    dsimp only [u]; norm_num
  have hmu_lt :
      Real.distInt (Real.log ((9 * (10 : ℝ) ^ 56 - (9 - 8)) / 9) /
        Real.log tribonacciAlpha * (kappaQ98 : ℝ)) < 1 / 1000 := by
    calc Real.distInt (Real.log ((9 * (10 : ℝ) ^ 56 - (9 - 8)) / 9) /
            Real.log tribonacciAlpha * (kappaQ98 : ℝ))
        ≤ |Real.log ((9 * (10 : ℝ) ^ 56 - (9 - 8)) / 9) /
            Real.log tribonacciAlpha * (kappaQ98 : ℝ) - (56 * kappaP98 : ℤ)| :=
          Real.distInt_le_abs_sub_int _ (56 * kappaP98)
      _ ≤ |56 * (kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ))| +
          |((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * Real.log (1 - u)| := by
          rw [hlog_eq]; exact abs_add_le _ _
      _ = 56 * |kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ)| +
          ((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * |Real.log (1 - u)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 56),
            abs_of_pos (div_pos (by exact_mod_cast (by decide : 0 < kappaQ98))
              (Real.log_pos one_lt_tribonacciAlpha))]
      _ ≤ 56 * (331 / (10 : ℝ) ^ 55) +
          (2 * (10 : ℝ) ^ 52) * (1 / (4 * (10 : ℝ) ^ 56)) := by
          have h1 := mul_le_mul_of_nonneg_left kappa_convergent_98_err (by norm_num : (0 : ℝ) ≤ 56)
          have h2 : ((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * |Real.log (1 - u)| ≤
              (2 * (10 : ℝ) ^ 52) * (1 / (4 * (10 : ℝ) ^ 56)) :=
            mul_le_mul hK98_lt.le (hlog1u.trans hu_bound.le) (abs_nonneg _) (by positivity)
          linarith
      _ < 1 / 1000 := by norm_num
  have hk_ge := distInt_kappa_mul_q98_ge
  have hM1 : (33 : ℝ) / 1000 ≤
      ((10 ^ 51 : ℕ) : ℝ) * Real.distInt (kappa * (kappaQ98 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hk_ge (by positivity : (0 : ℝ) ≤ ((10 ^ 51 : ℕ) : ℝ))
    have h2 : ((10 ^ 51 : ℕ) : ℝ) * (330 / (10 : ℝ) ^ 55) = 33 / 1000 := by push_cast; norm_num
    linarith
  have hM2 : (5 : ℝ) / 1000 ≤
      ((18 * 10 ^ 49 : ℕ) : ℝ) * Real.distInt (kappa * (kappaQ98 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hk_ge (by positivity : (0 : ℝ) ≤ ((18 * 10 ^ 49 : ℕ) : ℝ))
    have h2 : (5 : ℝ) / 1000 ≤ ((18 * 10 ^ 49 : ℕ) : ℝ) * (330 / (10 : ℝ) ^ 55) := by
      push_cast; norm_num
    linarith
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2509_05984
