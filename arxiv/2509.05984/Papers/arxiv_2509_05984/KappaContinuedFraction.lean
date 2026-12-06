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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2509_05984.ContinuedFractionCert
public import Papers.arxiv_2509_05984.LogApproximation
public import Papers.arxiv_2509_05984.TribonacciField
public import Papers.arxiv_2509_05984.WeilHeightAndLegendre

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Certified Enclosures and Continued Fraction of `κ = log 10 / log α`

This module certifies 130-decimal-digit enclosures for the dominant Tribonacci-Lucas root
`tribonacciAlpha`, its logarithm `Real.log tribonacciAlpha`, and the ratio
`kappa = Real.log 10 / Real.log tribonacciAlpha`, and verifies the first 108 regular
continued-fraction partial quotients of `kappa` along with convergents `p₉₈ / q₉₈` and
`p₁₀₇ / q₁₀₇`, the partial-quotient maximum `a(M) = 44`, and the rounded LLL scaling integers
`⌊10¹¹⁰ log 10⌉` and `⌊10¹¹⁰ log α⌉` used in Section 3.3 of Mahadi Ddamulira, *"Tribonacci-Lucas
numbers that are palindromic concatenations of two distinct repdigits"* (`arXiv:2509.05984`).

## Main declarations

* `Papers.arxiv_2509_05984.kappa`: the continued-fraction target `Real.log 10 / Real.log α`.
* `Papers.arxiv_2509_05984.tribonacciAlpha_enclosure_136`,
  `Papers.arxiv_2509_05984.logAlpha_enclosure_130`,
  `Papers.arxiv_2509_05984.log_tribonacciAlpha_gt_0609`,
  `Papers.arxiv_2509_05984.kappa_enclosure_130`: certified high-precision fixed-point bounds.
* `Papers.arxiv_2509_05984.cfDenScan`,
  `Papers.arxiv_2509_05984.den_convergent_eq_cfDenScan_of_cfVerifyDigits`: recurrence certifying
  exact convergent denominators from `cfVerifyDigits`.
* `Papers.arxiv_2509_05984.kappaCFDigits108`, `Papers.arxiv_2509_05984.kappaP98`,
  `Papers.arxiv_2509_05984.kappaQ98`, `Papers.arxiv_2509_05984.kappaP107`,
  `Papers.arxiv_2509_05984.kappaQ107`, `Papers.arxiv_2509_05984.kappa_convergent_98_den`,
  `Papers.arxiv_2509_05984.cfMaxPartialQuotient_kappa_98`,
  `Papers.arxiv_2509_05984.kappa_convergent_107_den`,
  `Papers.arxiv_2509_05984.distInt_kappa_mul_q98_le`,
  `Papers.arxiv_2509_05984.distInt_kappa_mul_q107_le`: verified continued-fraction data
  for `κ`.
* `Papers.arxiv_2509_05984.lllB1`, `Papers.arxiv_2509_05984.lllB2`,
  `Papers.arxiv_2509_05984.round_lllC110_mul_log10`,
  `Papers.arxiv_2509_05984.round_lllC110_mul_logAlpha`: exact rounded lattice entries at
  `C = 10¹¹⁰`.
* `Papers.arxiv_2509_05984.logDigitDivNine_enclosure_130`,
  `Papers.arxiv_2509_05984.q107_div_logAlpha_enclosure_10`: auxiliary fixed-point enclosures for
  Section 3.3 bound reductions.

## Source correspondence

* Section 3.3 (`lines 583–605`, `641–646`): `kappa`, `kappaCFDigits108`, `kappaP98`, `kappaQ98`,
  `kappa_convergent_98_den`, `cfMaxPartialQuotient_kappa_98`, `round_lllC110_mul_log10`,
  `round_lllC110_mul_logAlpha`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### 1. The Ratio `κ = log 10 / log α` and 130-Digit Certified Enclosures -/

/-- The continued-fraction ratio `κ = log 10 / log α` appearing throughout Section 3.3. -/
noncomputable def kappa : ℝ := Real.log 10 / Real.log tribonacciAlpha

theorem kappa_def : kappa = Real.log 10 / Real.log tribonacciAlpha := by rfl

/-- `kappa` is strictly positive. -/
theorem kappa_pos : 0 < kappa :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_tribonacciAlpha)

/-- Fixed-point scale `10 ^ 136`, factored as `10 ^ 68 * 10 ^ 68`. -/
@[expose] def alphaScale136 : ℤ := (10 : ℤ) ^ 68 * (10 : ℤ) ^ 68
theorem alphaScale136_def : alphaScale136 = (10 : ℤ) ^ 68 * (10 : ℤ) ^ 68 := rfl

/-- Certified 136-digit lower integer bound `⌊10 ^ 136 * α⌋`. -/
@[expose] def alphaLo136 : ℤ :=
  183928675521416113255185256465328660042417874609759224677875863940420 * (10 : ℤ) ^ 68 +
    32220819664257384354194283070141419798268592409741641784507465074369

/-- Certified 136-digit upper integer bound `⌊10 ^ 136 * α⌋ + 1`. -/
@[expose] def alphaHi136 : ℤ :=
  183928675521416113255185256465328660042417874609759224677875863940420 * (10 : ℤ) ^ 68 +
    32220819664257384354194283070141419798268592409741641784507465074370

private lemma alphaScale136_pos : 0 < alphaScale136 := by rw [alphaScale136_def]; positivity

/-- Certified 136-digit enclosure `alphaLo136 / 10^136 < α < alphaHi136 / 10^136`. -/
theorem tribonacciAlpha_enclosure_136 :
    (alphaLo136 : ℝ) / alphaScale136 < tribonacciAlpha ∧
      tribonacciAlpha < (alphaHi136 : ℝ) / alphaScale136 := by
  have hS : (0 : ℝ) < alphaScale136 := by exact_mod_cast alphaScale136_pos
  have hS3 : (0 : ℝ) < (alphaScale136 : ℝ) ^ 3 := pow_pos hS 3
  have hlo1 : (1 : ℝ) ≤ (alphaLo136 : ℝ) / alphaScale136 :=
    (one_le_div hS).mpr (by exact_mod_cast (by decide : alphaScale136 ≤ alphaLo136))
  have hhi1 : (1 : ℝ) ≤ (alphaHi136 : ℝ) / alphaScale136 :=
    (one_le_div hS).mpr (by exact_mod_cast (by decide : alphaScale136 ≤ alphaHi136))
  have hlo_int : alphaLo136 ^ 3 <
      alphaLo136 ^ 2 * alphaScale136 + alphaLo136 * alphaScale136 ^ 2 + alphaScale136 ^ 3 := by
    decide
  have hhi_int : alphaHi136 ^ 2 * alphaScale136 + alphaHi136 * alphaScale136 ^ 2 +
      alphaScale136 ^ 3 < alphaHi136 ^ 3 := by
    decide
  have hloR : (alphaLo136 : ℝ) ^ 3 < (alphaLo136 : ℝ) ^ 2 * alphaScale136 +
      (alphaLo136 : ℝ) * (alphaScale136 : ℝ) ^ 2 + (alphaScale136 : ℝ) ^ 3 := by
    exact_mod_cast hlo_int
  have hhiR : (alphaHi136 : ℝ) ^ 2 * alphaScale136 +
      (alphaHi136 : ℝ) * (alphaScale136 : ℝ) ^ 2 + (alphaScale136 : ℝ) ^ 3 <
      (alphaHi136 : ℝ) ^ 3 := by
    exact_mod_cast hhi_int
  have heval_eq (a : ℝ) :
      (a / alphaScale136) ^ 3 - (a / alphaScale136) ^ 2 - (a / alphaScale136) - 1 =
        (a ^ 3 - a ^ 2 * alphaScale136 - a * (alphaScale136 : ℝ) ^ 2 - (alphaScale136 : ℝ) ^ 3) /
          (alphaScale136 : ℝ) ^ 3 := by
    field_simp [hS.ne']
  refine ⟨lt_tribonacciAlpha_of_eval_neg hlo1 ?_, tribonacciAlpha_lt_of_eval_pos hhi1 ?_⟩
  · rw [heval_eq]; exact div_neg_of_neg_of_pos (by linarith) hS3
  · rw [heval_eq]; exact div_pos (by linarith) hS3

/-- Certified 130-digit lower integer bound for `10 ^ 130 * Real.log tribonacciAlpha`. -/
@[expose] def logAlphaLo130 : ℤ :=
  60937786343600623153680337116839869542853927931285414777628923662 * (10 : ℤ) ^ 65 +
    25152051203195768397057073419585497249233347078073628047232737994

/-- Certified 130-digit upper integer bound for `10 ^ 130 * Real.log tribonacciAlpha`. -/
@[expose] def logAlphaHi130 : ℤ :=
  60937786343600623153680337116839869542853927931285414777628923662 * (10 : ℤ) ^ 65 +
    25152051203195768397057073419585497249233347078073628047232738026

private def artanhAlphaLo130 : ℤ :=
  97191133115154220054046641840744333448115403592105751818253255 * (10 : ℤ) ^ 65 +
    76146619840087014443601414313377679188021443341455210733738512309

private def artanhAlphaHi130 : ℤ :=
  97191133115154220054046641840744333448115403592105751818253255 * (10 : ℤ) ^ 65 +
    76146619840087014443601414313377679188021443341455210733738512333

/-- Certified 130-digit enclosure for `Real.log tribonacciAlpha`, proved by splitting at `147 / 80`
and applying `artanhFixed_enclosure` with 23 terms. -/
theorem logAlpha_enclosure_130 :
    (logAlphaLo130 : ℝ) / logScale130 ≤ Real.log tribonacciAlpha ∧
      Real.log tribonacciAlpha ≤ (logAlphaHi130 : ℝ) / logScale130 := by
  obtain ⟨hαlo, hαhi⟩ := tribonacciAlpha_enclosure_136
  have hS136 : (0 : ℝ) < alphaScale136 := by exact_mod_cast alphaScale136_pos
  have hlo_pos : (0 : ℝ) < (alphaLo136 : ℝ) / alphaScale136 :=
    div_pos (by exact_mod_cast (by decide : 0 < alphaLo136)) hS136
  have hlog_lo : Real.log ((alphaLo136 : ℝ) / alphaScale136) ≤ Real.log tribonacciAlpha :=
    Real.log_le_log hlo_pos hαlo.le
  have hlog_hi : Real.log tribonacciAlpha ≤ Real.log ((alphaHi136 : ℝ) / alphaScale136) :=
    Real.log_le_log tribonacciAlpha_pos hαhi.le
  have h147 : Real.log (147 / 80 : ℝ) =
      2 * Real.log 7 + Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    have heq : (147 / 80 : ℝ) = (7 ^ 2 * 3) / (2 ^ 4 * 5) := by norm_num
    rw [heq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hsplit (a : ℤ) (ha : 0 < a) :
      Real.log ((a : ℝ) / alphaScale136) = Real.log (147 / 80 : ℝ) +
        Real.log ((((80 * a + 147 * alphaScale136 : ℤ) : ℝ) +
            ((80 * a - 147 * alphaScale136 : ℤ) : ℝ)) /
          (((80 * a + 147 * alphaScale136 : ℤ) : ℝ) -
            ((80 * a - 147 * alphaScale136 : ℤ) : ℝ))) := by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hrat : ((((80 * a + 147 * alphaScale136 : ℤ) : ℝ) +
          ((80 * a - 147 * alphaScale136 : ℤ) : ℝ)) /
        (((80 * a + 147 * alphaScale136 : ℤ) : ℝ) -
          ((80 * a - 147 * alphaScale136 : ℤ) : ℝ))) = (80 * (a : ℝ)) / (147 * alphaScale136) := by
      push_cast; field_simp [hS136.ne']; ring
    rw [hrat, ← Real.log_mul (by norm_num) (by positivity)]
    congr 1; field_simp [hS136.ne']
  have hlo_art := artanhFixedLo_div_le_log (S := logScale130)
    (p := 80 * alphaLo136 - 147 * alphaScale136) (q := 80 * alphaLo136 + 147 * alphaScale136)
    logScale130_pos (by decide) (by decide) 23
  have hhi_art := log_le_artanhFixedHi_div (S := logScale130)
    (p := 80 * alphaHi136 - 147 * alphaScale136) (q := 80 * alphaHi136 + 147 * alphaScale136)
    logScale130_pos (by decide) (by decide) 23
  have hlo_eq : artanhFixedLo logScale130 (80 * alphaLo136 - 147 * alphaScale136)
      (80 * alphaLo136 + 147 * alphaScale136) 23 = artanhAlphaLo130 := by decide
  have hhi_eq : artanhFixedHi logScale130 (80 * alphaHi136 - 147 * alphaScale136)
      (80 * alphaHi136 + 147 * alphaScale136) 23 = artanhAlphaHi130 := by decide
  rw [hlo_eq] at hlo_art; rw [hhi_eq] at hhi_art
  have hsum_lo : logAlphaLo130 =
      2 * log7Lo130 + log3Lo130 - 4 * log2Hi130 - log5Hi130 + artanhAlphaLo130 := by decide
  have hsum_hi : logAlphaHi130 =
      2 * log7Hi130 + log3Hi130 - 4 * log2Lo130 - log5Lo130 + artanhAlphaHi130 := by decide
  obtain ⟨h2l, h2u⟩ := log2_enclosure_130; obtain ⟨h3l, h3u⟩ := log3_enclosure_130
  obtain ⟨h5l, h5u⟩ := log5_enclosure_130; obtain ⟨h7l, h7u⟩ := log7_enclosure_130
  have hlo_step := hsplit alphaLo136 (by decide)
  have hhi_step := hsplit alphaHi136 (by decide)
  have hcast_lo : (logAlphaLo130 : ℝ) / logScale130 =
      2 * ((log7Lo130 : ℝ) / logScale130) + (log3Lo130 : ℝ) / logScale130 -
      4 * ((log2Hi130 : ℝ) / logScale130) - (log5Hi130 : ℝ) / logScale130 +
      (artanhAlphaLo130 : ℝ) / logScale130 := by
    rw [hsum_lo]; push_cast; ring
  have hcast_hi : (logAlphaHi130 : ℝ) / logScale130 =
      2 * ((log7Hi130 : ℝ) / logScale130) + (log3Hi130 : ℝ) / logScale130 -
      4 * ((log2Lo130 : ℝ) / logScale130) - (log5Lo130 : ℝ) / logScale130 +
      (artanhAlphaHi130 : ℝ) / logScale130 := by
    rw [hsum_hi]; push_cast; ring
  exact ⟨by linarith, by linarith⟩

/-- Lower bound `0.609 < Real.log tribonacciAlpha` from the 130-digit enclosure. -/
theorem log_tribonacciAlpha_gt_0609 : (0.609 : ℝ) < Real.log tribonacciAlpha := by
  obtain ⟨hlo, _⟩ := logAlpha_enclosure_130
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hint : (609 : ℤ) * logScale130 < 1000 * logAlphaLo130 := by decide
  have hR : (609 : ℝ) * logScale130 < 1000 * logAlphaLo130 := by exact_mod_cast hint
  have hdiv : (0.609 : ℝ) < (logAlphaLo130 : ℝ) / logScale130 := by
    rw [lt_div_iff₀ hS]; linarith
  exact hdiv.trans_le hlo

/-- Certified 130-digit lower integer bound for `10 ^ 130 * kappa`. -/
@[expose] def kappaLo130 : ℤ :=
  377858342278928462700030775106348827082673447746913083102787076000 * (10 : ℤ) ^ 65 +
    49357296974337895599691236722013182994641556854159371662960177562

/-- Certified 130-digit upper integer bound for `10 ^ 130 * kappa`. -/
@[expose] def kappaHi130 : ℤ :=
  377858342278928462700030775106348827082673447746913083102787076000 * (10 : ℤ) ^ 65 +
    49357296974337895599691236722013182994641556854159371662960177763

/-- Certified 130-digit enclosure `kappaLo130 / 10^130 ≤ kappa ≤ kappaHi130 / 10^130`. -/
theorem kappa_enclosure_130 :
    (kappaLo130 : ℝ) / logScale130 ≤ kappa ∧ kappa ≤ (kappaHi130 : ℝ) / logScale130 := by
  obtain ⟨h10l, h10u⟩ := log10_enclosure_130
  obtain ⟨hαl, hαu⟩ := logAlpha_enclosure_130
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hlo_int : kappaLo130 * logAlphaHi130 ≤ log10Lo130 * logScale130 := by decide
  have hhi_int : log10Hi130 * logScale130 ≤ kappaHi130 * logAlphaLo130 := by decide
  have hloR : (kappaLo130 : ℝ) * logAlphaHi130 ≤ (log10Lo130 : ℝ) * logScale130 := by
    exact_mod_cast hlo_int
  have hhiR : (log10Hi130 : ℝ) * logScale130 ≤ (kappaHi130 : ℝ) * logAlphaLo130 := by
    exact_mod_cast hhi_int
  have hαLo_pos : (0 : ℝ) < logAlphaLo130 := by exact_mod_cast (by decide : 0 < logAlphaLo130)
  have hαHi_pos : (0 : ℝ) < logAlphaHi130 := by exact_mod_cast (by decide : 0 < logAlphaHi130)
  have h10Lo_nn : (0 : ℝ) ≤ (log10Lo130 : ℝ) / logScale130 :=
    div_nonneg (by exact_mod_cast (by decide : 0 ≤ log10Lo130)) hS.le
  rw [kappa_def]
  refine ⟨?_, ?_⟩
  · calc (kappaLo130 : ℝ) / logScale130
        ≤ ((log10Lo130 : ℝ) / logScale130) / ((logAlphaHi130 : ℝ) / logScale130) := by
          rw [div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hS hαHi_pos]; exact hloR
      _ ≤ Real.log 10 / Real.log tribonacciAlpha :=
          div_le_div₀ (Real.log_nonneg (by norm_num)) h10l hlogα_pos hαu
  · calc Real.log 10 / Real.log tribonacciAlpha
        ≤ ((log10Hi130 : ℝ) / logScale130) / ((logAlphaLo130 : ℝ) / logScale130) :=
          div_le_div₀ (div_nonneg (by exact_mod_cast (by decide : 0 ≤ log10Hi130)) hS.le)
            h10u (div_pos hαLo_pos hS) hαl
      _ ≤ (kappaHi130 : ℝ) / logScale130 := by
          rw [div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hαLo_pos hS]; exact hhiR

/-! ### 2. Convergent Denominator Recurrence from `cfVerifyDigits` -/

/-- Linear-time scan computing consecutive regular continued-fraction convergent denominators
`(q_{j+k-1}, q_{j+k})` from the tail of the partial-quotient list. -/
@[expose] def cfDenScan : ℕ → List ℤ → ℤ → ℤ → ℤ × ℤ
  | 0, _, qPrev, qCurr => (qPrev, qCurr)
  | k + 1, [], qPrev, qCurr => cfDenScan k [] qCurr qPrev
  | k + 1, a :: rest, qPrev, qCurr => cfDenScan k rest qCurr (a * qCurr + qPrev)

@[simp] theorem cfDenScan_zero (l : List ℤ) (qPrev qCurr : ℤ) :
    cfDenScan 0 l qPrev qCurr = (qPrev, qCurr) := rfl
@[simp] theorem cfDenScan_succ_cons (k : ℕ) (a : ℤ) (rest : List ℤ) (qPrev qCurr : ℤ) :
    cfDenScan (k + 1) (a :: rest) qPrev qCurr = cfDenScan k rest qCurr (a * qCurr + qPrev) := rfl

private lemma of_s_get?_eq_some_of_cfVerifyDigits {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) {k : ℕ} (hk : k + 1 < ds.length) :
    (GenContFract.of ξ).s.get? k = some ⟨1, (ds[k + 1] : ℝ)⟩ := by
  obtain ⟨ifp, hstream, hb⟩ := exists_intFractPair_stream_of_cfVerifyDigits hver hξ hk
  have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hstream
  simpa [hb] using hs

private lemma cfDenScan_sound_aux {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) :
    ∀ (k j : ℕ) (qPrev qCurr : ℤ),
      j + k < ds.length →
      ((ξ.convergent j).den : ℝ) = (qCurr : ℝ) →
      (j = 0 → qPrev = 0) →
      (0 < j → ((ξ.convergent (j - 1)).den : ℝ) = (qPrev : ℝ)) →
      ((ξ.convergent (j + k)).den : ℝ) = ((cfDenScan k (ds.drop (j + 1)) qPrev qCurr).2 : ℝ)
  | 0, j, qPrev, qCurr, _, hcurr, _, _ => by simpa using hcurr
  | k + 1, j, qPrev, qCurr, hlt, hcurr, h0, hpos => by
    have hlt1 : j + 1 < ds.length := by omega
    have hdrop : ds.drop (j + 1) = ds[j + 1] :: ds.drop (j + 2) := List.drop_eq_getElem_cons hlt1
    rw [hdrop, cfDenScan_succ_cons]
    have hnext : ((ξ.convergent (j + 1)).den : ℝ) = ((ds[j + 1] * qCurr + qPrev : ℤ) : ℝ) := by
      cases j with
      | zero =>
        have hq0 : qPrev = 0 := h0 rfl
        have hq1 : (qCurr : ℝ) = 1 := by
          rw [← hcurr, Real.den_convergent, GenContFract.zeroth_den_eq_one]
        have hs0 := of_s_get?_eq_some_of_cfVerifyDigits hver hξ hlt1
        rw [Real.den_convergent, GenContFract.first_den_eq hs0]
        push_cast [hq0]; rw [hq1]; ring
      | succ m =>
        have hprev := hpos (Nat.succ_pos m)
        simp only [Nat.add_sub_cancel] at hprev
        have hs := of_s_get?_eq_some_of_cfVerifyDigits hver hξ hlt1
        have hrec := GenContFract.dens_recurrence hs
          ((Real.den_convergent ξ m).symm.trans hprev)
          ((Real.den_convergent ξ (m + 1)).symm.trans hcurr)
        rw [Real.den_convergent, hrec]; push_cast; ring
    have hih := cfDenScan_sound_aux hver hξ k (j + 1) qCurr (ds[j + 1] * qCurr + qPrev)
      (by omega) hnext (by omega) (fun _ ↦ by simpa using hcurr)
    rwa [show j + 1 + k = j + (k + 1) by omega] at hih

/-- If `cfVerifyDigits S lo hi ds = true` on `ξ ∈ [lo / S, hi / S]` and `k < ds.length`, then the
`k`-th convergent denominator `(ξ.convergent k).den` equals `(cfDenScan k (ds.drop 1) 0 1).2`. -/
theorem den_convergent_eq_cfDenScan_of_cfVerifyDigits {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) {k : ℕ} (hk : k < ds.length) :
    ((ξ.convergent k).den : ℤ) = (cfDenScan k (ds.drop 1) 0 1).2 := by
  have h0 : ((ξ.convergent 0).den : ℝ) = ((1 : ℤ) : ℝ) := by
    rw [Real.den_convergent, GenContFract.zeroth_den_eq_one]; simp
  have hR := cfDenScan_sound_aux hver hξ k 0 0 1 (by omega) h0 (fun _ ↦ rfl) (by omega)
  simp only [Nat.zero_add] at hR
  exact_mod_cast hR

/-! ### 3. Continued Fraction of `κ`: `p₉₈ / q₉₈`, `a(M) = 44`, and `p₁₀₇ / q₁₀₇` -/

/-- The first 108 partial quotients `[a₀, a₁, …, a₁₀₇]` of `κ = log 10 / log α`. -/
@[expose] def kappaCFDigits108 : List ℤ :=
  [3, 1, 3, 1, 1, 14, 1, 3, 3, 6, 1, 13, 3, 4, 2, 1, 1, 2, 3, 3, 2, 2, 1, 2, 5, 1, 1, 39, 2, 1,
   25, 1, 1, 44, 1, 1, 11, 1, 1, 7, 3, 1, 22, 4, 1, 4, 42, 2, 1, 35, 12, 5, 5, 1, 5, 4, 10, 1, 8,
   4, 1, 2, 3, 3, 1, 4, 1, 1, 1, 1, 12, 3, 3, 1, 7, 11, 1, 1, 19, 12, 2, 17, 2, 3, 6, 4, 1, 7, 3,
   5, 4, 1, 1, 6, 3, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1, 3, 9, 1]

/-- Numerator `p₉₈` of the 98th convergent of `κ = log 10 / log α`. -/
@[expose] def kappaP98 : ℤ := 39444948689252707738489528190760067813905266021850462

/-- Denominator `q₉₈` of the 98th convergent of `κ = log 10 / log α`. -/
@[expose] def kappaQ98 : ℕ := 10439083718875559984715310681234336679649552673602845

/-- Numerator `p₁₀₇` of the 107th convergent of `κ = log 10 / log α`. -/
@[expose] def kappaP107 : ℤ := 34037942567912570327582534715476372337209065192586534876

/-- Denominator `q₁₀₇` of the 107th convergent of `κ = log 10 / log α`. -/
@[expose] def kappaQ107 : ℕ := 9008122557946954776657122159336951250961303149625774831

/-- Pure-integer certification of the first 108 partial quotients of `κ`. -/
theorem cfVerifyDigits_kappa_108 :
    cfVerifyDigits logScale130 kappaLo130 kappaHi130 kappaCFDigits108 = true := by
  decide

/-- For every `i < 108`, `cfPartialQuotient kappa i = kappaCFDigits108[i]`. -/
theorem cfPartialQuotient_kappa_eq {i : ℕ} (hi : i < kappaCFDigits108.length) :
    cfPartialQuotient kappa i = kappaCFDigits108[i] := by
  rw [cfPartialQuotient_def]
  exact cfVerifyDigits_stream_getD_eq cfVerifyDigits_kappa_108 kappa_enclosure_130 hi

private lemma cfDenScan_add (a b : ℕ) (l : List ℤ) (qPrev qCurr : ℤ) :
    cfDenScan (a + b) l qPrev qCurr =
      cfDenScan b (l.drop a) (cfDenScan a l qPrev qCurr).1 (cfDenScan a l qPrev qCurr).2 := by
  induction a generalizing l qPrev qCurr with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil =>
      rw [Nat.succ_add]; simp only [List.drop_nil, cfDenScan]; simpa using ih [] qCurr qPrev
    | cons x rest =>
      rw [Nat.succ_add]; simp only [List.drop_succ_cons, cfDenScan]; exact ih rest _ _

private lemma cfDenScan_kappa_98 :
    cfDenScan 98 (kappaCFDigits108.drop 1) 0 1 =
      (2869792528540746404679411131855484242130880911214607, (kappaQ98 : ℤ)) := by
  have h1 : cfDenScan 35 (kappaCFDigits108.drop 1) 0 1 =
      (27322920455620785, 54045463219510114) := by decide
  have h2 : cfDenScan 35 ((kappaCFDigits108.drop 1).drop 35)
      27322920455620785 54045463219510114 =
      (519177861622564059143891475986673032, 6545510227282302847795149857310310981) := by decide
  have h3 : cfDenScan 28 (((kappaCFDigits108.drop 1).drop 35).drop 35)
      519177861622564059143891475986673032 6545510227282302847795149857310310981 =
      (2869792528540746404679411131855484242130880911214607, (kappaQ98 : ℤ)) := by decide
  rw [show (98 : ℕ) = 35 + (35 + 28) by decide, cfDenScan_add, h1, cfDenScan_add, h2, h3]

/-- Exact denominator `(kappa.convergent 98).den = kappaQ98`. -/
theorem kappa_convergent_98_den : (kappa.convergent 98).den = kappaQ98 := by
  have hZ := den_convergent_eq_cfDenScan_of_cfVerifyDigits cfVerifyDigits_kappa_108
    kappa_enclosure_130 (k := 98) (by decide)
  have hval : (cfDenScan 98 (kappaCFDigits108.drop 1) 0 1).2 = (kappaQ98 : ℤ) := by
    rw [cfDenScan_kappa_98]
  exact_mod_cast hZ.trans hval

/-- Exact denominator `(kappa.convergent 107).den = kappaQ107`. -/
theorem kappa_convergent_107_den : (kappa.convergent 107).den = kappaQ107 := by
  have hZ := den_convergent_eq_cfDenScan_of_cfVerifyDigits cfVerifyDigits_kappa_108
    kappa_enclosure_130 (k := 107) (by decide)
  have h4 : cfDenScan 9 ((kappaCFDigits108.drop 1).drop 98)
      2869792528540746404679411131855484242130880911214607 (kappaQ98 : ℤ) =
      (8131528211984730572083055624739332620286141600006735008, (kappaQ107 : ℤ)) := by decide
  have hval : (cfDenScan 107 (kappaCFDigits108.drop 1) 0 1).2 = (kappaQ107 : ℤ) := by
    rw [show (107 : ℕ) = 98 + 9 by decide, cfDenScan_add, cfDenScan_kappa_98, h4]
  exact_mod_cast hZ.trans hval

/-- Maximum partial quotient `a(M) = max_{0 ≤ i ≤ 98} aᵢ = 44` for `κ = log 10 / log α`. -/
theorem cfMaxPartialQuotient_kappa_98 : cfMaxPartialQuotient kappa 98 = 44 := by
  apply le_antisymm
  · rw [cfMaxPartialQuotient_le_iff]
    intro i hi
    have hlt : i < kappaCFDigits108.length := by
      have : kappaCFDigits108.length = 108 := by decide
      omega
    rw [cfPartialQuotient_kappa_eq hlt]
    have hall : ∀ j : Fin 99, kappaCFDigits108.getD j.1 0 ≤ 44 := by decide
    have hget := hall ⟨i, by omega⟩
    simpa [List.getD_eq_getElem?_getD, hlt] using hget
  · have h33 : cfPartialQuotient kappa 33 = 44 := by
      rw [cfPartialQuotient_kappa_eq (by decide)]; decide
    rw [← h33]
    exact cfPartialQuotient_le_cfMaxPartialQuotient (by decide)

private lemma abs_kappa_mul_sub_le_of_enclosure {q : ℕ} {p N : ℤ} {e : ℕ}
    (hlo : |kappaLo130 * (q : ℤ) - p * logScale130| * (10 : ℤ) ^ e ≤ N * logScale130)
    (hhi : |kappaHi130 * (q : ℤ) - p * logScale130| * (10 : ℤ) ^ e ≤ N * logScale130) :
    |kappa * (q : ℝ) - (p : ℝ)| ≤ (N : ℝ) / (10 : ℝ) ^ e := by
  obtain ⟨hkl, hku⟩ := kappa_enclosure_130
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hmul_lo : (kappaLo130 : ℝ) / logScale130 * q - p ≤ kappa * q - p := by
    have := mul_le_mul_of_nonneg_right hkl hq_nn; linarith
  have hmul_hi : kappa * q - p ≤ (kappaHi130 : ℝ) / logScale130 * q - p := by
    have := mul_le_mul_of_nonneg_right hku hq_nn; linarith
  have hbound (m : ℤ) (hm : |m * (q : ℤ) - p * logScale130| * (10 : ℤ) ^ e ≤ N * logScale130) :
      |(m : ℝ) / logScale130 * q - p| ≤ (N : ℝ) / (10 : ℝ) ^ e := by
    have hid : (m : ℝ) / logScale130 * q - p = ((m : ℝ) * q - p * logScale130) / logScale130 := by
      field_simp [hS.ne']
    rw [hid, abs_div, abs_of_pos hS, div_le_div_iff₀ hS (by positivity)]
    have hmR : |(m : ℝ) * (q : ℝ) - (p : ℝ) * (logScale130 : ℝ)| * (10 : ℝ) ^ e ≤
        (N : ℝ) * (logScale130 : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr hm
      simpa only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
        Int.cast_ofNat] using h
    exact hmR
  rw [abs_le]
  have hb_lo := abs_le.mp (hbound kappaLo130 hlo)
  have hb_hi := abs_le.mp (hbound kappaHi130 hhi)
  exact ⟨hb_lo.1.trans hmul_lo, hmul_hi.trans hb_hi.2⟩

/-- Approximation error `|κ q₉₈ - p₉₈| ≤ 331 / 10⁵⁵` at the 98th convergent of `κ`. -/
theorem kappa_convergent_98_err :
    |kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ)| ≤ 331 / (10 : ℝ) ^ 55 :=
  abs_kappa_mul_sub_le_of_enclosure (by decide) (by decide)

/-- Nearest-integer distance bound `‖κ q₉₈‖ ≤ 331 / 10⁵⁵`. -/
theorem distInt_kappa_mul_q98_le :
    Real.distInt (kappa * (kappaQ98 : ℝ)) ≤ 331 / (10 : ℝ) ^ 55 :=
  (Real.distInt_le_abs_sub_int _ kappaP98).trans kappa_convergent_98_err

/-- Approximation error `|κ q₁₀₇ - p₁₀₇| ≤ 23 / 10⁵⁷` at the 107th convergent of `κ`. -/
theorem kappa_convergent_107_err :
    |kappa * (kappaQ107 : ℝ) - (kappaP107 : ℝ)| ≤ 23 / (10 : ℝ) ^ 57 :=
  abs_kappa_mul_sub_le_of_enclosure (by decide) (by decide)

/-- Nearest-integer distance bound `‖κ q₁₀₇‖ ≤ 23 / 10⁵⁷`. -/
theorem distInt_kappa_mul_q107_le :
    Real.distInt (kappa * (kappaQ107 : ℝ)) ≤ 23 / (10 : ℝ) ^ 57 :=
  (Real.distInt_le_abs_sub_int _ kappaP107).trans kappa_convergent_107_err

/-! ### 4. Exact Rounded LLL Entries at `C = 10¹¹⁰` and Auxiliary Step-2 Enclosures -/

/-- Exact rounded integer `⌊10¹¹⁰ log 10⌉` for the LLL approximation lattice. -/
@[expose] def lllB1 : ℤ :=
  23025850929940456840179914546843642076011014886287729760 * (10 : ℤ) ^ 55 +
    3332790096757260967735248023599720508959829834196778404

/-- Exact rounded integer `⌊10¹¹⁰ log α⌉` for the LLL approximation lattice. -/
@[expose] def lllB2 : ℤ :=
  6093778634360062315368033711683986954285392793128541477 * (10 : ℤ) ^ 55 +
    7628923662251520512031957683970570734195854972492333471

private lemma round_ten_pow110_mul_of_enclosure130 {x : ℝ} {lo hi b : ℤ}
    (hx : (lo : ℝ) / logScale130 ≤ x ∧ x ≤ (hi : ℝ) / logScale130)
    (hlo : (2 * b - 1) * (10 : ℤ) ^ 20 < 2 * lo)
    (hhi : 2 * hi < (2 * b + 1) * (10 : ℤ) ^ 20) :
    round ((10 : ℝ) ^ 110 * x) = b := by
  have hS : (logScale130 : ℝ) = (10 : ℝ) ^ 110 * (10 : ℝ) ^ 20 := by
    rw [cast_logScale130, ← pow_add]
  have h20 : (0 : ℝ) < (10 : ℝ) ^ 20 := by positivity
  have h110 : (0 : ℝ) < (10 : ℝ) ^ 110 := by positivity
  have hloR : (2 * (b : ℝ) - 1) * (10 : ℝ) ^ 20 < 2 * (lo : ℝ) := by exact_mod_cast hlo
  have hhiR : 2 * (hi : ℝ) < (2 * (b : ℝ) + 1) * (10 : ℝ) ^ 20 := by exact_mod_cast hhi
  have hx_lo : (lo : ℝ) / (10 : ℝ) ^ 20 ≤ (10 : ℝ) ^ 110 * x := by
    have h := mul_le_mul_of_nonneg_left hx.1 h110.le
    rwa [hS, ← mul_div_assoc, mul_div_mul_left _ _ h110.ne'] at h
  have hx_hi : (10 : ℝ) ^ 110 * x ≤ (hi : ℝ) / (10 : ℝ) ^ 20 := by
    have h := mul_le_mul_of_nonneg_left hx.2 h110.le
    rwa [hS, ← mul_div_assoc, mul_div_mul_left _ _ h110.ne'] at h
  have hlt1 : (b : ℝ) - 1 / 2 < (lo : ℝ) / (10 : ℝ) ^ 20 := by
    rw [lt_div_iff₀ h20]; linarith
  have hlt2 : (hi : ℝ) / (10 : ℝ) ^ 20 < (b : ℝ) + 1 / 2 := by
    rw [div_lt_iff₀ h20]; linarith
  rw [round_eq]
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Exact rounded value `round (10¹¹⁰ * Real.log 10) = lllB1`. -/
theorem round_lllC110_mul_log10 : round ((10 : ℝ) ^ 110 * Real.log 10) = lllB1 :=
  round_ten_pow110_mul_of_enclosure130 log10_enclosure_130 (by decide) (by decide)

/-- Exact rounded value `round (10¹¹⁰ * Real.log tribonacciAlpha) = lllB2`. -/
theorem round_lllC110_mul_logAlpha :
    round ((10 : ℝ) ^ 110 * Real.log tribonacciAlpha) = lllB2 :=
  round_ten_pow110_mul_of_enclosure130 logAlpha_enclosure_130 (by decide) (by decide)

/-- Certified 130-digit lower integer bound for `10 ^ 130 * Real.log (d / 9)` (`1 ≤ d ≤ 9`). -/
@[expose] def logDigitDivNineLo130 : ℕ → ℤ
  | 1 => -2 * log3Hi130
  | 2 => log2Lo130 - 2 * log3Hi130
  | 3 => -log3Hi130
  | 4 => 2 * log2Lo130 - 2 * log3Hi130
  | 5 => log5Lo130 - 2 * log3Hi130
  | 6 => log2Lo130 - log3Hi130
  | 7 => log7Lo130 - 2 * log3Hi130
  | 8 => 3 * log2Lo130 - 2 * log3Hi130
  | _ => 0

/-- Certified 130-digit upper integer bound for `10 ^ 130 * Real.log (d / 9)` (`1 ≤ d ≤ 9`). -/
@[expose] def logDigitDivNineHi130 : ℕ → ℤ
  | 1 => -2 * log3Lo130
  | 2 => log2Hi130 - 2 * log3Lo130
  | 3 => -log3Lo130
  | 4 => 2 * log2Hi130 - 2 * log3Lo130
  | 5 => log5Hi130 - 2 * log3Lo130
  | 6 => log2Hi130 - log3Lo130
  | 7 => log7Hi130 - 2 * log3Lo130
  | 8 => 3 * log2Hi130 - 2 * log3Lo130
  | _ => 0

/-- Certified 130-digit enclosure for `Real.log (d / 9)` for every decimal digit `1 ≤ d ≤ 9`. -/
theorem logDigitDivNine_enclosure_130 {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    (logDigitDivNineLo130 d : ℝ) / logScale130 ≤ Real.log ((d : ℝ) / 9) ∧
      Real.log ((d : ℝ) / 9) ≤ (logDigitDivNineHi130 d : ℝ) / logScale130 := by
  obtain ⟨h2l, h2u⟩ := log2_enclosure_130; obtain ⟨h3l, h3u⟩ := log3_enclosure_130
  obtain ⟨h5l, h5u⟩ := log5_enclosure_130; obtain ⟨h7l, h7u⟩ := log7_enclosure_130
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  interval_cases d <;>
    simp only [logDigitDivNineLo130, logDigitDivNineHi130, Nat.cast_one, Nat.cast_ofNat]
  · rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog9]
    push_cast; simp only [neg_mul, neg_div, mul_div_assoc]; exact ⟨by linarith, by linarith⟩
  · rw [Real.log_div (by norm_num) (by norm_num), hlog9]
    push_cast; simp only [sub_div, mul_div_assoc]; exact ⟨by linarith, by linarith⟩
  · rw [Real.log_div (by norm_num) (by norm_num), hlog9]
    push_cast; simp only [neg_div]; exact ⟨by linarith, by linarith⟩
  · rw [Real.log_div (by norm_num) (by norm_num), hlog4, hlog9]
    push_cast; simp only [sub_div, mul_div_assoc]; exact ⟨by linarith, by linarith⟩
  · rw [Real.log_div (by norm_num) (by norm_num), hlog9]
    push_cast; simp only [sub_div, mul_div_assoc]; exact ⟨by linarith, by linarith⟩
  · rw [Real.log_div (by norm_num) (by norm_num), hlog6, hlog9]
    push_cast; simp only [sub_div]; exact ⟨by linarith, by linarith⟩
  · rw [Real.log_div (by norm_num) (by norm_num), hlog9]
    push_cast; simp only [sub_div, mul_div_assoc]; exact ⟨by linarith, by linarith⟩
  · rw [Real.log_div (by norm_num) (by norm_num), hlog8, hlog9]
    push_cast; simp only [sub_div, mul_div_assoc]; exact ⟨by linarith, by linarith⟩
  · norm_num

/-- Certified 10-decimal-place lower integer bound `⌊10¹⁰ * q₁₀₇ / log α⌋`. -/
@[expose] def kappaKLo10 : ℤ :=
  1478249063258423081774464636996 * (10 : ℤ) ^ 35 + 76113515871082998666329243133061242

/-- Certified 10-decimal-place upper integer bound `⌊10¹⁰ * q₁₀₇ / log α⌋ + 1`. -/
@[expose] def kappaKHi10 : ℤ :=
  1478249063258423081774464636996 * (10 : ℤ) ^ 35 + 76113515871082998666329243133061243

/-- Certified enclosure `kappaKLo10 / 10¹⁰ ≤ q₁₀₇ / log α ≤ kappaKHi10 / 10¹⁰`. -/
theorem q107_div_logAlpha_enclosure_10 :
    (kappaKLo10 : ℝ) / (10 : ℝ) ^ 10 ≤ (kappaQ107 : ℝ) / Real.log tribonacciAlpha ∧
      (kappaQ107 : ℝ) / Real.log tribonacciAlpha ≤ (kappaKHi10 : ℝ) / (10 : ℝ) ^ 10 := by
  obtain ⟨hαl, hαu⟩ := logAlpha_enclosure_130
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hαLo_pos : (0 : ℝ) < logAlphaLo130 := by exact_mod_cast (by decide : 0 < logAlphaLo130)
  have hαHi_pos : (0 : ℝ) < logAlphaHi130 := by exact_mod_cast (by decide : 0 < logAlphaHi130)
  have hloR : (kappaKLo10 : ℝ) * logAlphaHi130 ≤
      (kappaQ107 : ℝ) * logScale130 * (10 : ℝ) ^ 10 := by
    exact_mod_cast (by decide :
      kappaKLo10 * logAlphaHi130 ≤ (kappaQ107 : ℤ) * logScale130 * (10 : ℤ) ^ 10)
  have hhiR : (kappaQ107 : ℝ) * logScale130 * (10 : ℝ) ^ 10 ≤
      (kappaKHi10 : ℝ) * logAlphaLo130 := by
    exact_mod_cast (by decide :
      (kappaQ107 : ℤ) * logScale130 * (10 : ℤ) ^ 10 ≤ kappaKHi10 * logAlphaLo130)
  refine ⟨?_, ?_⟩
  · calc (kappaKLo10 : ℝ) / (10 : ℝ) ^ 10
        ≤ (kappaQ107 : ℝ) / ((logAlphaHi130 : ℝ) / logScale130) := by
          rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hαHi_pos]; linarith
      _ ≤ (kappaQ107 : ℝ) / Real.log tribonacciAlpha :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogα_pos hαu
  · calc (kappaQ107 : ℝ) / Real.log tribonacciAlpha
        ≤ (kappaQ107 : ℝ) / ((logAlphaLo130 : ℝ) / logScale130) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (div_pos hαLo_pos hS) hαl
      _ ≤ (kappaKHi10 : ℝ) / (10 : ℝ) ^ 10 := by
          rw [div_div_eq_mul_div, div_le_div_iff₀ hαLo_pos (by positivity)]; linarith

end Papers.arxiv_2509_05984
