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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Certified High-Precision Logarithms

This module develops certified arbitrary-precision real logarithm enclosures supporting the
Baker--Davenport and LLL bound reductions in Section 3.3 of Mahadi Ddamulira, *Tribonacci-Lucas
numbers that are palindromic concatenations of two distinct repdigits* (`arXiv:2509.05984v1`).

Specifically, we establish:
1. **Truncated Taylor remainder bounds for `artanh` and `log (1 - u)`**: explicit geometric-tail
   bounds `abs_log_one_add_div_one_sub_sub_sum_le` and `abs_log_one_sub_add_sum_le` on `(-1, 1)`,
   together with pure-integer fixed-point evaluators `artanhFixedLo` and `artanhFixedHi` and their
   soundness theorems.
2. **130-decimal-digit integer enclosures for prime and decimal logarithms**: explicit constants
   `log2Lo130`, `log2Hi130`, ..., `log10Lo130`, `log10Hi130` at scale `logScale130 = 10 ^ 130`
   (unit width `Hi - Lo = 1`), proved via the unimodular Machin-type decomposition over
   `128 / 125`, `81 / 80`, `250 / 243`, and `2401 / 2400`, plus 8-decimal-place corollaries.

## Main declarations

* `Papers.arxiv_2509_05984.abs_log_one_add_div_one_sub_sub_sum_le`,
  `Papers.arxiv_2509_05984.abs_log_one_sub_add_sum_le`: truncated Taylor remainder bounds.
* `Papers.arxiv_2509_05984.artanhSeriesLo`, `Papers.arxiv_2509_05984.artanhSeriesHi`,
  `Papers.arxiv_2509_05984.artanhFixedLo`, `Papers.arxiv_2509_05984.artanhFixedHi`,
  `Papers.arxiv_2509_05984.artanhFixed_enclosure`,
  `Papers.arxiv_2509_05984.artanhFixedLo_div_le_log`,
  `Papers.arxiv_2509_05984.log_le_artanhFixedHi_div`: fixed-point `artanh` enclosures.
* `Papers.arxiv_2509_05984.logScale130`, `Papers.arxiv_2509_05984.log2Lo130` ..
  `Papers.arxiv_2509_05984.log10Hi130`, `Papers.arxiv_2509_05984.log2_enclosure_130` ..
  `Papers.arxiv_2509_05984.log10_enclosure_130`,
  `Papers.arxiv_2509_05984.log2_decimal_bounds` ..
  `Papers.arxiv_2509_05984.log10_decimal_bounds`: 130-digit and 8-digit log bounds.

## Source correspondence

* Supports Section 2.3 and Section 3.3 (numerical
  logarithm estimates for Baker--Davenport and LLL reductions) of `arXiv:2509.05984v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### Section 1: Analytic Taylor Remainder Bounds for `log (1 - u)` and `artanh` -/

private lemma abs_le_of_hasSum_abs_le {g b : ℕ → ℝ} {R B : ℝ}
    (hg : HasSum g R) (hb : HasSum b B) (hle : ∀ m, |g m| ≤ b m) : |R| ≤ B := by
  have hgn : Summable (fun m ↦ ‖g m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa [Real.norm_eq_abs] using hle m) hb.summable
  rw [← hg.tsum_eq, ← hb.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hgn).trans
    (Summable.tsum_le_tsum (fun m ↦ by simpa [Real.norm_eq_abs] using hle m) hgn hb.summable)

private lemma hasSum_nat_add_sub {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (k : ℕ) :
    HasSum (fun m ↦ f (m + k)) (S - ∑ i ∈ Finset.range k, f i) := by
  rwa [hasSum_nat_add_iff k, sub_add_cancel]

private lemma hasSum_neg_log_one_sub {u : ℝ} (hu : |u| < 1) :
    HasSum (fun j : ℕ ↦ u ^ (j + 1) / (j + 1 : ℝ)) (-Real.log (1 - u)) := by
  have hz : ‖(u : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hu
  have h1u : 0 ≤ 1 - u := by linarith [(abs_lt.mp hu).2]
  have hC := Complex.hasSum_taylorSeries_neg_log' hz
  have hEqF : (fun j : ℕ ↦ (u : ℂ) ^ (j + 1) / ((j : ℂ) + 1)) =
      (fun j : ℕ ↦ ((u ^ (j + 1) / (j + 1 : ℝ) : ℝ) : ℂ)) := by ext j; push_cast; rfl
  have hEqS : -Complex.log (1 - (u : ℂ)) = ((-Real.log (1 - u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_log h1u, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hEqF, hEqS] at hC
  have hRe := Complex.reCLM.hasSum hC
  rw [Complex.reCLM_apply, Complex.ofReal_re] at hRe
  exact hRe.congr_fun fun j ↦ by rw [Complex.reCLM_apply, Complex.ofReal_re]

private lemma hasSum_two_mul_div_odd_log {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ 2 * (t ^ (2 * k + 1) / (2 * k + 1 : ℝ)))
      (Real.log ((1 + t) / (1 - t))) := by
  have ht_bounds := abs_lt.mp ht
  have hpos := hasSum_neg_log_one_sub ht
  have hneg := hasSum_neg_log_one_sub (u := -t) (by simpa using ht)
  have hsum_eq : -Real.log (1 - t) - -Real.log (1 - -t) = Real.log ((1 + t) / (1 - t)) := by
    rw [show 1 - -t = 1 + t by ring, Real.log_div (by linarith) (by linarith)]; ring
  have hdiff : HasSum
      (fun j : ℕ ↦ t ^ (j + 1) / (j + 1 : ℝ) - (-t) ^ (j + 1) / (j + 1 : ℝ))
      (Real.log ((1 + t) / (1 - t))) := hsum_eq ▸ hpos.sub hneg
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
  have hsupp : ∀ j ∉ Set.range (fun k : ℕ ↦ 2 * k),
      t ^ (j + 1) / (j + 1 : ℝ) - (-t) ^ (j + 1) / (j + 1 : ℝ) = 0 := by
    intro j hj
    have hmod : j % 2 = 1 :=
      (Nat.mod_two_eq_zero_or_one j).resolve_left fun h0 ↦ hj ⟨j / 2, by dsimp only; omega⟩
    have heven : Even (j + 1) := ⟨j / 2 + 1, by omega⟩
    rw [heven.neg_pow, sub_self]
  rw [← hinj.hasSum_iff hsupp] at hdiff
  refine hdiff.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [hodd.neg_pow]; push_cast; ring

/-- Truncated Taylor remainder bound for `Real.log (1 - u)` on `|u| < 1`: the error after `J`
terms of `-∑_{j < J} u ^ (j + 1) / (j + 1)` is at most `|u| ^ (J + 1) / ((J + 1) * (1 - |u|))`. -/
theorem abs_log_one_sub_add_sum_le {u : ℝ} (hu : |u| < 1) (J : ℕ) :
    |Real.log (1 - u) + ∑ j ∈ Finset.range J, u ^ (j + 1) / (j + 1 : ℝ)| ≤
      |u| ^ (J + 1) / ((J + 1 : ℝ) * (1 - |u|)) := by
  have htail := hasSum_nat_add_sub (hasSum_neg_log_one_sub hu) J
  have hgeom_eq : (|u| ^ (J + 1) / (J + 1 : ℝ)) * (1 - |u|)⁻¹ =
      |u| ^ (J + 1) / ((J + 1 : ℝ) * (1 - |u|)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  have hgeom : HasSum (fun m : ℕ ↦ (|u| ^ (J + 1) / (J + 1 : ℝ)) * |u| ^ m)
      (|u| ^ (J + 1) / ((J + 1 : ℝ) * (1 - |u|))) :=
    hgeom_eq ▸ (hasSum_geometric_of_lt_one (abs_nonneg u) hu).mul_left
      (|u| ^ (J + 1) / (J + 1 : ℝ))
  have habs : |Real.log (1 - u) + ∑ j ∈ Finset.range J, u ^ (j + 1) / (j + 1 : ℝ)| =
      |-Real.log (1 - u) - ∑ j ∈ Finset.range J, u ^ (j + 1) / (j + 1 : ℝ)| := by
    rw [← abs_neg]; ring_nf
  rw [habs]
  refine abs_le_of_hasSum_abs_le htail hgeom fun m ↦ ?_
  have hd_pos : (0 : ℝ) < (J + 1 : ℝ) := by positivity
  have hdm_le : (J + 1 : ℝ) ≤ ((m + J : ℕ) + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.le_add_left J m) 1
  rw [abs_div, abs_pow, abs_of_pos (hd_pos.trans_le hdm_le),
    show m + J + 1 = (J + 1) + m by omega, pow_add, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (pow_nonneg (abs_nonneg u) _) (pow_nonneg (abs_nonneg u) _)) hd_pos hdm_le

/-- Truncated `artanh` remainder bound: for `|t| < 1` and `N : ℕ`, the difference between
`Real.log ((1 + t) / (1 - t))` and `2 * ∑_{k < N} t ^ (2 * k + 1) / (2 * k + 1)` is bounded in
absolute value by `2 * |t| ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2))`. -/
theorem abs_log_one_add_div_one_sub_sub_sum_le {t : ℝ} (ht : |t| < 1) (N : ℕ) :
    |Real.log ((1 + t) / (1 - t)) -
        2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)| ≤
      2 * |t| ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) := by
  have htail : HasSum
      (fun m : ℕ ↦ 2 * (t ^ (2 * (m + N) + 1) / (2 * (m + N : ℕ) + 1 : ℝ)))
      (Real.log ((1 + t) / (1 - t)) -
        2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
    rw [Finset.mul_sum]; exact hasSum_nat_add_sub (hasSum_two_mul_div_odd_log ht) N
  have ht2 : t ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_one₀ (abs_nonneg t) ht (by decide : 2 ≠ 0)
  have hgeom_eq : (2 * |t| ^ (2 * N + 1) / (2 * N + 1 : ℝ)) * (1 - t ^ 2)⁻¹ =
      2 * |t| ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  have hgeom : HasSum (fun m : ℕ ↦ (2 * |t| ^ (2 * N + 1) / (2 * N + 1 : ℝ)) * (t ^ 2) ^ m)
      (2 * |t| ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2))) :=
    hgeom_eq ▸ (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left
      (2 * |t| ^ (2 * N + 1) / (2 * N + 1 : ℝ))
  refine abs_le_of_hasSum_abs_le htail hgeom fun m ↦ ?_
  have hd_pos : (0 : ℝ) < (2 * N + 1 : ℝ) := by positivity
  have hdm_le : (2 * N + 1 : ℝ) ≤ (2 * (m + N : ℕ) + 1 : ℝ) := by
    exact_mod_cast (by omega : 2 * N + 1 ≤ 2 * (m + N) + 1)
  have hpow : |t| ^ (2 * (m + N) + 1) = |t| ^ (2 * N + 1) * (t ^ 2) ^ m := by
    rw [show 2 * (m + N) + 1 = (2 * N + 1) + 2 * m by omega, pow_add, pow_mul, sq_abs]
  have hnum_nn : 0 ≤ 2 * |t| ^ (2 * N + 1) :=
    mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg t) _)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_pow,
    abs_of_pos (hd_pos.trans_le hdm_le), hpow, ← mul_div_assoc, ← mul_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg hnum_nn (pow_nonneg (sq_nonneg t) _)) hd_pos hdm_le

private lemma two_mul_sum_le_log_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ) ≤
      Real.log ((1 + t) / (1 - t)) := by
  have ht : |t| < 1 := by rwa [abs_of_nonneg ht0]
  have htail : HasSum
      (fun m : ℕ ↦ 2 * (t ^ (2 * (m + N) + 1) / (2 * (m + N : ℕ) + 1 : ℝ)))
      (Real.log ((1 + t) / (1 - t)) -
        2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
    rw [Finset.mul_sum]; exact hasSum_nat_add_sub (hasSum_two_mul_div_odd_log ht) N
  linarith [htail.nonneg fun m ↦ (by positivity :
    0 ≤ 2 * (t ^ (2 * (m + N) + 1) / (2 * (m + N : ℕ) + 1 : ℝ)))]

/-! ### Section 2: Pure-Integer Fixed-Point `artanh` Evaluators -/

private lemma cast_nat_div_le_div {x d : ℕ} (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Nat.div_mul_le_self x d

private lemma div_le_cast_nat_ceilDiv {x d : ℕ} (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (((x + (d - 1)) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  have hle : x ≤ d * ((x + (d - 1)) / d) := by
    have h1 := Nat.div_add_mod (x + (d - 1)) d
    have h2 := Nat.mod_lt (x + (d - 1)) hd
    omega
  exact_mod_cast hle

/-- Auxiliary downward-rounded natural-number accumulator for the odd-power `artanh` series. -/
@[expose] def artanhSeriesLo (p2 q2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | n + 1, k, acc, w =>
    artanhSeriesLo p2 q2 n (k + 1) (acc + w / (2 * k + 1)) ((w * p2) / q2)

/-- Auxiliary upward-rounded natural-number accumulator and final scaled term for `artanh`. -/
@[expose] def artanhSeriesHi (p2 q2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, acc, w => (acc, w)
  | n + 1, k, acc, w =>
    artanhSeriesHi p2 q2 n (k + 1) (acc + (w + 2 * k) / (2 * k + 1))
      ((w * p2 + (q2 - 1)) / q2)

/-- Pure-integer lower fixed-point approximation to `S * Real.log ((q + p) / (q - p))` using `N`
terms of the `artanh (p / q)` series, rounded down at every integer division. -/
@[expose] def artanhFixedLo (S p q : ℤ) (N : ℕ) : ℤ :=
  let sN := S.toNat; let pN := p.toNat; let qN := q.toNat
  (artanhSeriesLo (pN * pN) (qN * qN) N 0 0 ((2 * sN * pN) / qN) : ℤ)

/-- Pure-integer upper fixed-point approximation to `S * Real.log ((q + p) / (q - p))` using `N`
terms of the `artanh (p / q)` series plus an upper geometric tail bound, rounded up at every
integer division. -/
@[expose] def artanhFixedHi (S p q : ℤ) (N : ℕ) : ℤ :=
  let sN := S.toNat; let pN := p.toNat; let qN := q.toNat
  let q2 := qN * qN; let p2 := pN * pN
  let res := artanhSeriesHi p2 q2 N 0 0 ((2 * sN * pN + (qN - 1)) / qN)
  let remDen := (2 * N + 1) * (q2 - p2)
  ((res.1 + (res.2 * q2 + (remDen - 1)) / remDen : ℕ) : ℤ)

theorem artanhFixedLo_def (S p q : ℤ) (N : ℕ) :
    artanhFixedLo S p q N =
      (artanhSeriesLo (p.toNat * p.toNat) (q.toNat * q.toNat) N 0 0
        ((2 * S.toNat * p.toNat) / q.toNat) : ℤ) := rfl

theorem artanhFixedHi_def (S p q : ℤ) (N : ℕ) :
    artanhFixedHi S p q N =
      let q2 := q.toNat * q.toNat; let p2 := p.toNat * p.toNat
      let res := artanhSeriesHi p2 q2 N 0 0 ((2 * S.toNat * p.toNat + (q.toNat - 1)) / q.toNat)
      let remDen := (2 * N + 1) * (q2 - p2)
      ((res.1 + (res.2 * q2 + (remDen - 1)) / remDen : ℕ) : ℤ) := rfl

private lemma artanhSeriesLo_le {sN pN qN : ℕ} (hq : 0 < qN) :
    ∀ (n k acc w : ℕ),
      (acc : ℝ) ≤ (sN : ℝ) *
        (2 * ∑ i ∈ Finset.range k, ((pN : ℝ) / qN) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) →
      (w : ℝ) ≤ 2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * k + 1) →
      (artanhSeriesLo (pN * pN) (qN * qN) n k acc w : ℝ) ≤ (sN : ℝ) *
        (2 * ∑ i ∈ Finset.range (k + n),
          ((pN : ℝ) / qN) ^ (2 * i + 1) / (2 * i + 1 : ℝ))
  | 0, _, _, _, hacc, _ => by simpa [artanhSeriesLo] using hacc
  | n + 1, k, acc, w, hacc, hw => by
    dsimp only [artanhSeriesLo]
    have hterm : ((w / (2 * k + 1) : ℕ) : ℝ) ≤
        2 * (sN : ℝ) * (((pN : ℝ) / qN) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
      calc ((w / (2 * k + 1) : ℕ) : ℝ)
          ≤ (w : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := cast_nat_div_le_div (by omega)
        _ = (w : ℝ) / (2 * k + 1 : ℝ) := by push_cast; rfl
        _ ≤ (2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * k + 1)) / (2 * k + 1 : ℝ) :=
            div_le_div_of_nonneg_right hw (by positivity)
        _ = 2 * (sN : ℝ) * (((pN : ℝ) / qN) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by ring
    have hacc' : ((acc + w / (2 * k + 1) : ℕ) : ℝ) ≤ (sN : ℝ) *
        (2 * ∑ i ∈ Finset.range (k + 1),
          ((pN : ℝ) / qN) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) := by
      rw [Finset.sum_range_succ, Nat.cast_add]; linarith
    have hw' : (((w * (pN * pN)) / (qN * qN) : ℕ) : ℝ) ≤
        2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * (k + 1) + 1) := by
      calc (((w * (pN * pN)) / (qN * qN) : ℕ) : ℝ)
          ≤ ((w * (pN * pN) : ℕ) : ℝ) / ((qN * qN : ℕ) : ℝ) :=
            cast_nat_div_le_div (mul_pos hq hq)
        _ = (w : ℝ) * ((pN : ℝ) / qN) ^ 2 := by push_cast; ring
        _ ≤ (2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * k + 1)) * ((pN : ℝ) / qN) ^ 2 :=
            mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = 2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * (k + 1) + 1) := by
            rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact artanhSeriesLo_le hq n (k + 1) _ _ hacc' hw'

private lemma le_artanhSeriesHi {sN pN qN : ℕ} (hq : 0 < qN) :
    ∀ (n k acc w : ℕ),
      (sN : ℝ) *
          (2 * ∑ i ∈ Finset.range k, ((pN : ℝ) / qN) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ≤
        (acc : ℝ) →
      2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * k + 1) ≤ (w : ℝ) →
      (sN : ℝ) *
          (2 * ∑ i ∈ Finset.range (k + n),
            ((pN : ℝ) / qN) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ≤
          ((artanhSeriesHi (pN * pN) (qN * qN) n k acc w).1 : ℝ) ∧
        2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * (k + n) + 1) ≤
          ((artanhSeriesHi (pN * pN) (qN * qN) n k acc w).2 : ℝ)
  | 0, _, _, _, hacc, hw => by simpa [artanhSeriesHi] using And.intro hacc hw
  | n + 1, k, acc, w, hacc, hw => by
    dsimp only [artanhSeriesHi]
    have hterm : 2 * (sN : ℝ) * (((pN : ℝ) / qN) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
        (((w + 2 * k) / (2 * k + 1) : ℕ) : ℝ) := by
      calc 2 * (sN : ℝ) * (((pN : ℝ) / qN) ^ (2 * k + 1) / (2 * k + 1 : ℝ))
          = (2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * k + 1)) / (2 * k + 1 : ℝ) := by ring
        _ ≤ (w : ℝ) / (2 * k + 1 : ℝ) := div_le_div_of_nonneg_right hw (by positivity)
        _ = (w : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (((w + ((2 * k + 1) - 1)) / (2 * k + 1) : ℕ) : ℝ) :=
            div_le_cast_nat_ceilDiv (by omega)
        _ = (((w + 2 * k) / (2 * k + 1) : ℕ) : ℝ) := by rfl
    have hacc' : (sN : ℝ) *
        (2 * ∑ i ∈ Finset.range (k + 1),
          ((pN : ℝ) / qN) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ≤
        ((acc + (w + 2 * k) / (2 * k + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, Nat.cast_add]; linarith
    have hw' : 2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * (k + 1) + 1) ≤
        (((w * (pN * pN) + (qN * qN - 1)) / (qN * qN) : ℕ) : ℝ) := by
      calc 2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * (k + 1) + 1)
          = (2 * (sN : ℝ) * ((pN : ℝ) / qN) ^ (2 * k + 1)) * ((pN : ℝ) / qN) ^ 2 := by
            rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
        _ ≤ (w : ℝ) * ((pN : ℝ) / qN) ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = ((w * (pN * pN) : ℕ) : ℝ) / ((qN * qN : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (((w * (pN * pN) + (qN * qN - 1)) / (qN * qN) : ℕ) : ℝ) :=
            div_le_cast_nat_ceilDiv (mul_pos hq hq)
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact le_artanhSeriesHi hq n (k + 1) _ _ hacc' hw'

/-- Soundness of the pure-integer fixed-point `artanh` evaluators: for `0 < S` and `0 ≤ p < q`,
`Real.log ((q + p) / (q - p))` lies in
`[artanhFixedLo S p q N / S, artanhFixedHi S p q N / S]`. -/
theorem artanhFixed_enclosure {S p q : ℤ} (hS : 0 < S) (hp : 0 ≤ p) (hpq : p < q) (N : ℕ) :
    (artanhFixedLo S p q N : ℝ) / S ≤ Real.log ((q + p : ℝ) / (q - p : ℝ)) ∧
      Real.log ((q + p : ℝ) / (q - p : ℝ)) ≤ (artanhFixedHi S p q N : ℝ) / S := by
  have hq : 0 < q := lt_of_le_of_lt hp hpq
  set sN := S.toNat; set pN := p.toNat; set qN := q.toNat
  have hsZ : (sN : ℤ) = S := Int.toNat_of_nonneg hS.le
  have hpZ : (pN : ℤ) = p := Int.toNat_of_nonneg hp
  have hqZ : (qN : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hpqN : pN < qN := by omega
  have hqN : 0 < qN := by omega
  have hsR : (sN : ℝ) = (S : ℝ) := by exact_mod_cast hsZ
  have hpR : (pN : ℝ) = (p : ℝ) := by exact_mod_cast hpZ
  have hqR : (qN : ℝ) = (q : ℝ) := by exact_mod_cast hqZ
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq
  set t : ℝ := (pN : ℝ) / (qN : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hpqN)
  have hrat : (1 + t) / (1 - t) = (q + p : ℝ) / (q - p : ℝ) := by
    simp only [t, hpR, hqR]
    have h1 : 1 + (p : ℝ) / q = (q + p) / q := by field_simp [hqR_pos.ne']
    have h2 : 1 - (p : ℝ) / q = (q - p) / q := by field_simp [hqR_pos.ne']
    rw [h1, h2, div_div_div_cancel_right₀ hqR_pos.ne']
  constructor
  · rw [div_le_iff₀ hSR, mul_comm, ← hrat, ← hsR]
    have hw0 : (((2 * sN * pN) / qN : ℕ) : ℝ) ≤ 2 * (sN : ℝ) * t ^ (2 * 0 + 1) := by
      calc (((2 * sN * pN) / qN : ℕ) : ℝ)
          ≤ ((2 * sN * pN : ℕ) : ℝ) / (qN : ℝ) := cast_nat_div_le_div hqN
        _ = 2 * (sN : ℝ) * t ^ (2 * 0 + 1) := by simp [t]; ring
    have hloop := artanhSeriesLo_le (sN := sN) (pN := pN) hqN N 0 0 ((2 * sN * pN) / qN)
      (by simp) hw0
    simp only [Nat.zero_add] at hloop
    simpa [artanhFixedLo_def] using hloop.trans
      (mul_le_mul_of_nonneg_left (two_mul_sum_le_log_of_nonneg ht0 ht1 N) (by positivity))
  · rw [le_div_iff₀ hSR, ← hrat, ← hsR]
    have hw0 : 2 * (sN : ℝ) * t ^ (2 * 0 + 1) ≤
        (((2 * sN * pN + (qN - 1)) / qN : ℕ) : ℝ) := by
      calc 2 * (sN : ℝ) * t ^ (2 * 0 + 1) = ((2 * sN * pN : ℕ) : ℝ) / (qN : ℝ) := by
            simp [t]; ring
        _ ≤ (((2 * sN * pN + (qN - 1)) / qN : ℕ) : ℝ) := div_le_cast_nat_ceilDiv hqN
    set res := artanhSeriesHi (pN * pN) (qN * qN) N 0 0 ((2 * sN * pN + (qN - 1)) / qN)
    obtain ⟨hacc, hwN⟩ := le_artanhSeriesHi (sN := sN) (pN := pN) hqN N 0 0
      ((2 * sN * pN + (qN - 1)) / qN) (by simp) hw0
    simp only [Nat.zero_add] at hacc hwN
    have ht_abs : |t| < 1 := by rwa [abs_of_nonneg ht0]
    have hrem := (abs_le.mp (abs_log_one_add_div_one_sub_sub_sum_le ht_abs N)).2
    rw [abs_of_nonneg ht0] at hrem
    have hp2_lt : pN * pN < qN * qN := Nat.mul_lt_mul'' hpqN hpqN
    set remDen : ℕ := (2 * N + 1) * (qN * qN - pN * pN)
    have hremDen_pos : 0 < remDen := mul_pos (by omega) (Nat.sub_pos_of_lt hp2_lt)
    have h1t2 : (2 * N + 1 : ℝ) * (1 - t ^ 2) = (remDen : ℝ) / ((qN * qN : ℕ) : ℝ) := by
      have hqN_ne : (qN : ℝ) ≠ 0 := by positivity
      simp only [t, remDen, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub hp2_lt.le]
      field_simp [hqN_ne]
    have hremS : (sN : ℝ) * (2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2))) ≤
        (((res.2 * (qN * qN) + (remDen - 1)) / remDen : ℕ) : ℝ) := by
      have hd_pos : (0 : ℝ) < (2 * N + 1 : ℝ) * (1 - t ^ 2) :=
        mul_pos (by positivity)
          (sub_pos.mpr (by simpa [sq_abs] using pow_lt_one₀ ht0 ht1 (by decide : 2 ≠ 0)))
      calc (sN : ℝ) * (2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)))
          = (2 * (sN : ℝ) * t ^ (2 * N + 1)) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) := by ring
        _ ≤ (res.2 : ℝ) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) :=
            div_le_div_of_nonneg_right hwN hd_pos.le
        _ = ((res.2 * (qN * qN) : ℕ) : ℝ) / (remDen : ℝ) := by
            rw [h1t2, div_div_eq_mul_div]; push_cast; rfl
        _ ≤ (((res.2 * (qN * qN) + (remDen - 1)) / remDen : ℕ) : ℝ) :=
            div_le_cast_nat_ceilDiv hremDen_pos
    have hmul_rem := mul_le_mul_of_nonneg_left hrem (by positivity : (0 : ℝ) ≤ sN)
    rw [mul_sub] at hmul_rem
    change Real.log ((1 + t) / (1 - t)) * (sN : ℝ) ≤
      (((res.1 + (res.2 * (qN * qN) + (remDen - 1)) / remDen : ℕ) : ℤ) : ℝ)
    rw [Int.cast_natCast, Nat.cast_add, mul_comm (Real.log _)]
    linarith

/-- Lower fixed-point `artanh` bound: for `0 < S` and `0 ≤ p < q`,
`artanhFixedLo S p q N / S ≤ Real.log ((q + p) / (q - p))`. -/
theorem artanhFixedLo_div_le_log {S p q : ℤ} (hS : 0 < S) (hp : 0 ≤ p) (hpq : p < q) (N : ℕ) :
    (artanhFixedLo S p q N : ℝ) / S ≤ Real.log ((q + p : ℝ) / (q - p : ℝ)) :=
  (artanhFixed_enclosure hS hp hpq N).1

/-- Upper fixed-point `artanh` bound: for `0 < S` and `0 ≤ p < q`,
`Real.log ((q + p) / (q - p)) ≤ artanhFixedHi S p q N / S`. -/
theorem log_le_artanhFixedHi_div {S p q : ℤ} (hS : 0 < S) (hp : 0 ≤ p) (hpq : p < q) (N : ℕ) :
    Real.log ((q + p : ℝ) / (q - p : ℝ)) ≤ (artanhFixedHi S p q N : ℝ) / S :=
  (artanhFixed_enclosure hS hp hpq N).2

/-! ### Section 3: 130-Digit Fixed-Point Integer Enclosures for `log 2, 3, 5, 7, 10` -/

/-- Decimal fixed-point scale `10 ^ 130`, factored as `10 ^ 65 * 10 ^ 65`. -/
@[expose] def logScale130 : ℤ := (10 : ℤ) ^ 65 * (10 : ℤ) ^ 65
theorem logScale130_def : logScale130 = (10 : ℤ) ^ 65 * (10 : ℤ) ^ 65 := rfl

/-- The scale `logScale130` is strictly positive. -/
theorem logScale130_pos : 0 < logScale130 := by rw [logScale130_def]; positivity

/-- Real cast identity `(logScale130 : ℝ) = 10 ^ 130`. -/
theorem cast_logScale130 : (logScale130 : ℝ) = (10 : ℝ) ^ 130 := by
  rw [logScale130_def, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← pow_add]

private def workScale136 : ℤ := logScale130 * (10 : ℤ) ^ 6
private lemma workScale136_pos : 0 < workScale136 := mul_pos logScale130_pos (by positivity)
private lemma cast_workScale136 : (workScale136 : ℝ) = (logScale130 : ℝ) * (10 : ℝ) ^ 6 := by
  unfold workScale136; rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

/-- Certified 130-digit lower integer bound `⌊10 ^ 130 * Real.log 2⌋`. -/
@[expose] def log2Lo130 : ℤ :=
  69314718055994530941723212145817656807550013436025525412068000949 * (10 : ℤ) ^ 65 +
    33936219696947156058633269964186875420014810205706857336855202357
/-- Certified 130-digit upper integer bound `⌊10 ^ 130 * Real.log 2⌋ + 1`. -/
@[expose] def log2Hi130 : ℤ :=
  69314718055994530941723212145817656807550013436025525412068000949 * (10 : ℤ) ^ 65 +
    33936219696947156058633269964186875420014810205706857336855202358
/-- Certified 130-digit lower integer bound `⌊10 ^ 130 * Real.log 3⌋`. -/
@[expose] def log3Lo130 : ℤ :=
  109861228866810969139524523692252570464749055782274945173469433363 * (10 : ℤ) ^ 65 +
    74942932186089668736157548137320887879700290659578657423680042259
/-- Certified 130-digit upper integer bound `⌊10 ^ 130 * Real.log 3⌋ + 1`. -/
@[expose] def log3Hi130 : ℤ :=
  109861228866810969139524523692252570464749055782274945173469433363 * (10 : ℤ) ^ 65 +
    74942932186089668736157548137320887879700290659578657423680042260
/-- Certified 130-digit lower integer bound `⌊10 ^ 130 * Real.log 5⌋`. -/
@[expose] def log5Lo130 : ℤ :=
  160943791243410037460075933322618763952560135426851772191264789147 * (10 : ℤ) ^ 65 +
    41789877076577646301338780931796107999663030217155628997240052293
/-- Certified 130-digit upper integer bound `⌊10 ^ 130 * Real.log 5⌋ + 1`. -/
@[expose] def log5Hi130 : ℤ :=
  160943791243410037460075933322618763952560135426851772191264789147 * (10 : ℤ) ^ 65 +
    41789877076577646301338780931796107999663030217155628997240052294
/-- Certified 130-digit lower integer bound `⌊10 ^ 130 * Real.log 7⌋`. -/
@[expose] def log7Lo130 : ℤ :=
  194591014905531330510535274344317972963708472958186118845939014993 * (10 : ℤ) ^ 65 +
    75798627520692677876584985878715269930616942058511409117237522576
/-- Certified 130-digit upper integer bound `⌊10 ^ 130 * Real.log 7⌋ + 1`. -/
@[expose] def log7Hi130 : ℤ :=
  194591014905531330510535274344317972963708472958186118845939014993 * (10 : ℤ) ^ 65 +
    75798627520692677876584985878715269930616942058511409117237522577
/-- Certified 130-digit lower integer bound `⌊10 ^ 130 * Real.log 10⌋`. -/
@[expose] def log10Lo130 : ℤ :=
  230258509299404568401799145468436420760110148862877297603332790096 * (10 : ℤ) ^ 65 +
    75726096773524802359972050895982983419677840422862486334095254650

/-- Certified 130-digit upper integer bound `⌊10 ^ 130 * Real.log 10⌋ + 1`. -/
@[expose] def log10Hi130 : ℤ :=
  230258509299404568401799145468436420760110148862877297603332790096 * (10 : ℤ) ^ 65 +
    75726096773524802359972050895982983419677840422862486334095254651

@[simp, grind =] theorem log2Hi130_sub_log2Lo130 : log2Hi130 - log2Lo130 = 1 := by decide
@[simp, grind =] theorem log3Hi130_sub_log3Lo130 : log3Hi130 - log3Lo130 = 1 := by decide
@[simp, grind =] theorem log5Hi130_sub_log5Lo130 : log5Hi130 - log5Lo130 = 1 := by decide
@[simp, grind =] theorem log7Hi130_sub_log7Lo130 : log7Hi130 - log7Lo130 = 1 := by decide
@[simp, grind =] theorem log10Hi130_sub_log10Lo130 : log10Hi130 - log10Lo130 = 1 := by decide

private def u1Lo136 : ℤ :=
  2371652661731604211834685052867305795169687771623361310681639203121 * (10 : ℤ) ^ 68 +
    83906648897153506416546953919803941114580788481114366266259623328837
private def u1Hi136 : ℤ := u1Lo136 + 37
private def u2Lo136 : ℤ :=
  1242251999855715331129312863120890676236033958145906854340940510222 * (10 : ℤ) ^ 68 +
    36972879992404408758331760739941839078891598331571350059307313648792
private def u2Hi136 : ℤ := u2Lo136 + 33
private def u3Lo136 : ℤ :=
  2839947452169797624328393652411096341485140805206116118515201572845 * (10 : ℤ) ^ 68 +
    91189996231751281861872072970760020502447559280457210175147940795580
private def u3Hi136 : ℤ := u3Lo136 + 39
private def u4Lo136 : ℤ :=
  41657988521623273848646310693509447214498016638358767417043569749 * (10 : ℤ) ^ 68 +
    90725258789969874338483693013598743367366111621434366513931673406216
private def u4Hi136 : ℤ := u4Lo136 + 21

private lemma artanhFixed_enclosure_136 (p q : ℤ) {lo hi : ℤ} {u : ℝ} (N : ℕ)
    (hp : 0 ≤ p) (hpq : p < q) (hu : (q + p : ℝ) / (q - p : ℝ) = u)
    (hlo : artanhFixedLo workScale136 p q N = lo)
    (hhi : artanhFixedHi workScale136 p q N = hi) :
    (lo : ℝ) / workScale136 ≤ Real.log u ∧ Real.log u ≤ (hi : ℝ) / workScale136 := by
  rw [← hlo, ← hhi, ← hu]; exact artanhFixed_enclosure workScale136_pos hp hpq N

private lemma u1_enclosure_136 :
    (u1Lo136 : ℝ) / workScale136 ≤ Real.log (128 / 125) ∧
      Real.log (128 / 125) ≤ (u1Hi136 : ℝ) / workScale136 :=
  artanhFixed_enclosure_136 3 253 36
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
private lemma u2_enclosure_136 :
    (u2Lo136 : ℝ) / workScale136 ≤ Real.log (81 / 80) ∧
      Real.log (81 / 80) ≤ (u2Hi136 : ℝ) / workScale136 :=
  artanhFixed_enclosure_136 1 161 32
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
private lemma u3_enclosure_136 :
    (u3Lo136 : ℝ) / workScale136 ≤ Real.log (250 / 243) ∧
      Real.log (250 / 243) ≤ (u3Hi136 : ℝ) / workScale136 :=
  artanhFixed_enclosure_136 7 493 38
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
private lemma u4_enclosure_136 :
    (u4Lo136 : ℝ) / workScale136 ≤ Real.log (2401 / 2400) ∧
      Real.log (2401 / 2400) ≤ (u4Hi136 : ℝ) / workScale136 :=
  artanhFixed_enclosure_136 1 4801 20
    (by decide) (by decide) (by norm_num) (by decide) (by decide)

private lemma log_eq_three_basis {x : ℝ} {a b c : ℕ}
    (hprod : (128 / 125 : ℝ) ^ a * (81 / 80 : ℝ) ^ b * (250 / 243 : ℝ) ^ c = x) :
    Real.log x = (a : ℝ) * Real.log (128 / 125) + (b : ℝ) * Real.log (81 / 80) +
      (c : ℝ) * Real.log (250 / 243) := by
  rw [← hprod, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]

private lemma log_two_eq_basis : Real.log 2 =
    7 * Real.log (128 / 125) + 15 * Real.log (81 / 80) + 12 * Real.log (250 / 243) := by
  simpa using log_eq_three_basis (x := 2) (a := 7) (b := 15) (c := 12) (by norm_num)
private lemma log_three_eq_basis : Real.log 3 =
    11 * Real.log (128 / 125) + 24 * Real.log (81 / 80) + 19 * Real.log (250 / 243) := by
  simpa using log_eq_three_basis (x := 3) (a := 11) (b := 24) (c := 19) (by norm_num)
private lemma log_five_eq_basis : Real.log 5 =
    16 * Real.log (128 / 125) + 35 * Real.log (81 / 80) + 28 * Real.log (250 / 243) := by
  simpa using log_eq_three_basis (x := 5) (a := 16) (b := 35) (c := 28) (by norm_num)

private lemma log_basis_enclosure {x : ℝ} {m a b c d : ℕ} {lo hi : ℤ} (hm : 0 < m)
    (hlog : (m : ℝ) * Real.log x = (a : ℝ) * Real.log (128 / 125) +
      (b : ℝ) * Real.log (81 / 80) + (c : ℝ) * Real.log (250 / 243) +
      (d : ℝ) * Real.log (2401 / 2400))
    (hlo : (m : ℤ) * lo * (10 : ℤ) ^ 6 ≤
      (a : ℤ) * u1Lo136 + (b : ℤ) * u2Lo136 + (c : ℤ) * u3Lo136 + (d : ℤ) * u4Lo136)
    (hhi : (a : ℤ) * u1Hi136 + (b : ℤ) * u2Hi136 + (c : ℤ) * u3Hi136 + (d : ℤ) * u4Hi136 ≤
      (m : ℤ) * hi * (10 : ℤ) ^ 6) :
    (lo : ℝ) / logScale130 ≤ Real.log x ∧ Real.log x ≤ (hi : ℝ) / logScale130 := by
  obtain ⟨hu1_lo, hu1_hi⟩ := u1_enclosure_136; obtain ⟨hu2_lo, hu2_hi⟩ := u2_enclosure_136
  obtain ⟨hu3_lo, hu3_hi⟩ := u3_enclosure_136; obtain ⟨hu4_lo, hu4_hi⟩ := u4_enclosure_136
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hW := cast_workScale136
  have hloR : (m : ℝ) * (lo : ℝ) * (10 : ℝ) ^ 6 ≤
      (a : ℝ) * u1Lo136 + (b : ℝ) * u2Lo136 + (c : ℝ) * u3Lo136 + (d : ℝ) * u4Lo136 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] using Int.cast_le (R := ℝ).mpr hlo
  have hhiR : (a : ℝ) * u1Hi136 + (b : ℝ) * u2Hi136 + (c : ℝ) * u3Hi136 + (d : ℝ) * u4Hi136 ≤
      (m : ℝ) * (hi : ℝ) * (10 : ℝ) ^ 6 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] using Int.cast_le (R := ℝ).mpr hhi
  constructor
  · refine le_of_mul_le_mul_left ?_ hmR
    calc (m : ℝ) * ((lo : ℝ) / logScale130)
        = ((m : ℝ) * (lo : ℝ) * (10 : ℝ) ^ 6) / workScale136 := by rw [hW]; field_simp [hS.ne']
      _ ≤ ((a : ℝ) * u1Lo136 + (b : ℝ) * u2Lo136 + (c : ℝ) * u3Lo136 + (d : ℝ) * u4Lo136) /
            workScale136 :=
          div_le_div_of_nonneg_right hloR (by exact_mod_cast workScale136_pos.le)
      _ = (a : ℝ) * ((u1Lo136 : ℝ) / workScale136) + (b : ℝ) * ((u2Lo136 : ℝ) / workScale136) +
            (c : ℝ) * ((u3Lo136 : ℝ) / workScale136) +
            (d : ℝ) * ((u4Lo136 : ℝ) / workScale136) := by ring
      _ ≤ (a : ℝ) * Real.log (128 / 125) + (b : ℝ) * Real.log (81 / 80) +
            (c : ℝ) * Real.log (250 / 243) + (d : ℝ) * Real.log (2401 / 2400) := by gcongr
      _ = (m : ℝ) * Real.log x := hlog.symm
  · refine le_of_mul_le_mul_left ?_ hmR
    calc (m : ℝ) * Real.log x
        = (a : ℝ) * Real.log (128 / 125) + (b : ℝ) * Real.log (81 / 80) +
            (c : ℝ) * Real.log (250 / 243) + (d : ℝ) * Real.log (2401 / 2400) := hlog
      _ ≤ (a : ℝ) * ((u1Hi136 : ℝ) / workScale136) + (b : ℝ) * ((u2Hi136 : ℝ) / workScale136) +
            (c : ℝ) * ((u3Hi136 : ℝ) / workScale136) +
            (d : ℝ) * ((u4Hi136 : ℝ) / workScale136) := by gcongr
      _ = ((a : ℝ) * u1Hi136 + (b : ℝ) * u2Hi136 + (c : ℝ) * u3Hi136 + (d : ℝ) * u4Hi136) /
            workScale136 := by ring
      _ ≤ ((m : ℝ) * (hi : ℝ) * (10 : ℝ) ^ 6) / workScale136 :=
          div_le_div_of_nonneg_right hhiR (by exact_mod_cast workScale136_pos.le)
      _ = (m : ℝ) * ((hi : ℝ) / logScale130) := by rw [hW]; field_simp [hS.ne']

/-- Certified 130-decimal-digit enclosure for `Real.log 2`. -/
theorem log2_enclosure_130 :
    (log2Lo130 : ℝ) / logScale130 ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi130 : ℝ) / logScale130 :=
  log_basis_enclosure (m := 1) (a := 7) (b := 15) (c := 12) (d := 0) (by decide)
    (by simpa using log_two_eq_basis) (by decide) (by decide)

/-- Certified 130-decimal-digit enclosure for `Real.log 3`. -/
theorem log3_enclosure_130 :
    (log3Lo130 : ℝ) / logScale130 ≤ Real.log 3 ∧ Real.log 3 ≤ (log3Hi130 : ℝ) / logScale130 :=
  log_basis_enclosure (m := 1) (a := 11) (b := 24) (c := 19) (d := 0) (by decide)
    (by simpa using log_three_eq_basis) (by decide) (by decide)

/-- Certified 130-decimal-digit enclosure for `Real.log 5`. -/
theorem log5_enclosure_130 :
    (log5Lo130 : ℝ) / logScale130 ≤ Real.log 5 ∧ Real.log 5 ≤ (log5Hi130 : ℝ) / logScale130 :=
  log_basis_enclosure (m := 1) (a := 16) (b := 35) (c := 28) (d := 0) (by decide)
    (by simpa using log_five_eq_basis) (by decide) (by decide)

/-- Certified 130-decimal-digit enclosure for `Real.log 10`. -/
theorem log10_enclosure_130 :
    (log10Lo130 : ℝ) / logScale130 ≤ Real.log 10 ∧
      Real.log 10 ≤ (log10Hi130 : ℝ) / logScale130 := by
  have h10 : (1 : ℕ) * Real.log 10 =
      (23 : ℕ) * Real.log (128 / 125) + (50 : ℕ) * Real.log (81 / 80) +
        (40 : ℕ) * Real.log (250 / 243) + (0 : ℕ) * Real.log (2401 / 2400) := by
    have hmul : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by positivity) (by positivity)]
    push_cast; linarith [hmul, log_two_eq_basis, log_five_eq_basis]
  exact log_basis_enclosure (by decide) h10 (by decide) (by decide)

/-- Certified 130-decimal-digit enclosure for `Real.log 7`, proved via
`7 ^ 4 = 2 ^ 5 * 3 * 5 ^ 2 * (2401 / 2400)`. -/
theorem log7_enclosure_130 :
    (log7Lo130 : ℝ) / logScale130 ≤ Real.log 7 ∧ Real.log 7 ≤ (log7Hi130 : ℝ) / logScale130 := by
  have hlog7 : (4 : ℕ) * Real.log 7 =
      (78 : ℕ) * Real.log (128 / 125) + (169 : ℕ) * Real.log (81 / 80) +
        (135 : ℕ) * Real.log (250 / 243) + (1 : ℕ) * Real.log (2401 / 2400) := by
    have h := congrArg Real.log
      (by norm_num : (7 : ℝ) ^ 4 = (2 : ℝ) ^ 5 * 3 * (5 : ℝ) ^ 2 * (2401 / 2400))
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h
    push_cast at h ⊢; linarith [h, log_two_eq_basis, log_three_eq_basis, log_five_eq_basis]
  exact log_basis_enclosure (by decide) hlog7 (by decide) (by decide)

private lemma strict_decimal8_of_enclosure130 {x : ℝ} {lo hi a b : ℤ}
    (henc : (lo : ℝ) / logScale130 ≤ x ∧ x ≤ (hi : ℝ) / logScale130)
    (hlo : a * ((10 : ℤ) ^ 57 * (10 : ℤ) ^ 65) < lo)
    (hhi : hi < b * ((10 : ℤ) ^ 57 * (10 : ℤ) ^ 65)) :
    (a : ℝ) / (10 : ℝ) ^ 8 < x ∧ x < (b : ℝ) / (10 : ℝ) ^ 8 := by
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hscale : (logScale130 : ℝ) = (10 : ℝ) ^ 8 * ((10 : ℝ) ^ 57 * (10 : ℝ) ^ 65) := by
    rw [cast_logScale130, ← pow_add, ← pow_add]
  have hloR : (a : ℝ) * ((10 : ℝ) ^ 57 * (10 : ℝ) ^ 65) < lo := by
    have h := Int.cast_lt (R := ℝ).mpr hlo
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
  have hhiR : (hi : ℝ) < (b : ℝ) * ((10 : ℝ) ^ 57 * (10 : ℝ) ^ 65) := by
    have h := Int.cast_lt (R := ℝ).mpr hhi
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
  exact ⟨lt_of_lt_of_le ((div_lt_div_iff₀ (by positivity) hS).mpr (by rw [hscale]; linarith))
      henc.1,
    lt_of_le_of_lt henc.2 ((div_lt_div_iff₀ hS (by positivity)).mpr (by rw [hscale]; linarith))⟩

/-- Convenient 8-decimal-place enclosure `0.69314718 < Real.log 2 < 0.69314719`. -/
theorem log2_decimal_bounds : (0.69314718 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.69314719 := by
  convert strict_decimal8_of_enclosure130 (a := 69314718) (b := 69314719)
    log2_enclosure_130 (by decide) (by decide) <;> norm_num

/-- Convenient 8-decimal-place enclosure `1.09861228 < Real.log 3 < 1.09861229`. -/
theorem log3_decimal_bounds : (1.09861228 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.09861229 := by
  convert strict_decimal8_of_enclosure130 (a := 109861228) (b := 109861229)
    log3_enclosure_130 (by decide) (by decide) <;> norm_num

/-- Convenient 8-decimal-place enclosure `1.60943791 < Real.log 5 < 1.60943792`. -/
theorem log5_decimal_bounds : (1.60943791 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.60943792 := by
  convert strict_decimal8_of_enclosure130 (a := 160943791) (b := 160943792)
    log5_enclosure_130 (by decide) (by decide) <;> norm_num

/-- Convenient 8-decimal-place enclosure `1.94591014 < Real.log 7 < 1.94591015`. -/
theorem log7_decimal_bounds : (1.94591014 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.94591015 := by
  convert strict_decimal8_of_enclosure130 (a := 194591014) (b := 194591015)
    log7_enclosure_130 (by decide) (by decide) <;> norm_num

/-- Convenient 8-decimal-place enclosure `2.30258509 < Real.log 10 < 2.30258510`. -/
theorem log10_decimal_bounds : (2.30258509 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.30258510 := by
  convert strict_decimal8_of_enclosure130 (a := 230258509) (b := 230258510)
    log10_enclosure_130 (by decide) (by decide) <;> norm_num

end Papers.arxiv_2509_05984
