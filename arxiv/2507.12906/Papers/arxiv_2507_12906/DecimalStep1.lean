module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2507_12906.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2507_12906.Preliminaries

/-!
# High-Precision Logarithm Intervals and Decimal Step-1 Reduction

This module proves 75-digit rational interval enclosures for $\log p$
($p \in \{2, 3, 5, 7, 10, 11, 13\}$) and the Step 1 Baker–Davenport reduction bound $w \le 39$
for decimal repdigit bases $g = 10$ and $b \in \{3, 7, 9, 11\}$ under standard Lean axioms,
supporting Subsections 3.1 and 4.1 of Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, and
Jelena Pleština, *Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits*
(`arXiv:2507.12906`).

Two-sided Taylor series bounds for $\log((1 + t) / (1 - t))$ yield 80-digit integer-floor
enclosures for the unimodular Machin basis $\log(16/15)$, $\log(25/24)$, $\log(81/80)$,
$\log(50/49)$, $\log(121/120)$, and $\log(169/168)$, which round to tight $10^{-75}$-width
intervals for $\log 2, \log 3, \log 5, \log 7, \log 10, \log 11, \log 13$. Three coprime
continued-fraction convergents for $\log 3 / \log 10$, $\log 7 / \log 10$, and
$\log 11 / \log 10$ then eliminate all $72$ parameter triples
$(b, s_1, d) \in \{3, 7, 9, 11\} \times \{-1, 1\} \times \{1, \dots, 9\}$ for $w \ge 40$ and
$n \le 10^{32}$.

## Main declarations

- `Papers.arxiv_2507_12906.log_one_add_div_one_sub_bounds`: two-sided Taylor series bounds for
  $\log((1 + t) / (1 - t))$ on $[0, 1)$.
- `Papers.arxiv_2507_12906.log_two_bounds`, `Papers.arxiv_2507_12906.log_three_bounds`,
  `Papers.arxiv_2507_12906.log_five_bounds`, `Papers.arxiv_2507_12906.log_seven_bounds`,
  `Papers.arxiv_2507_12906.log_eleven_bounds`, `Papers.arxiv_2507_12906.log_thirteen_bounds`,
  `Papers.arxiv_2507_12906.log_ten_bounds`: 75-digit rational interval enclosures for
  $\log 2, \log 3, \log 5, \log 7, \log 11, \log 13, \log 10$.
- `Papers.arxiv_2507_12906.step1_decimal_gap_le`: unified Step 1 decimal gap upper bound
  $w \le 39$ for $b \in \{3, 7, 9, 11\}$, $s_1 \in \{-1, 1\}$, $1 \le d \le 9$, and
  $n \le 10^{32}$.

## Source correspondence

- `main.tex` (Subsection 3.1, Eq. (55), lines 789–805; Subsection 4.1, Eq. (90),
  lines 1202–1225): `Papers.arxiv_2507_12906.step1_decimal_gap_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Two-Sided Taylor Series Bounds for $\log((1 + t) / (1 - t))$ -/

/-- Two-sided Taylor series bounds for $\log((1 + t) / (1 - t))$ at order $N$ for $0 \le t < 1$:
$$2 \sum_{k=0}^{N-1} \frac{t^{2k+1}}{2k+1} \le \log\left(\frac{1 + t}{1 - t}\right)
  \le 2 \sum_{k=0}^{N-1} \frac{t^{2k+1}}{2k+1} + \frac{2 t^{2N+1}}{(2N + 1)(1 - t^2)}.$$ -/
theorem log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) := by
  let f : ℝ → ℝ := fun x ↦ 2 * (∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
  let f' : ℝ → ℝ := fun x ↦ 2 * (∑ k ∈ Finset.range N, x ^ (2 * k))
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x)
  let g' : ℝ → ℝ := fun x ↦ (1 + x)⁻¹ + (1 - x)⁻¹
  let c : ℝ := 1 - t ^ 2
  have hc_pos : 0 < c := sub_pos.mpr (by nlinarith)
  let h : ℝ → ℝ := fun x ↦ f x + 2 * x ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * c)
  let h' : ℝ → ℝ := fun x ↦ f' x + 2 * x ^ (2 * N) / c
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hs := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range N) ↦
      ((hasDerivAt_pow (2 * k + 1) x).div_const (2 * (k : ℝ) + 1))
    refine (hs.congr_deriv (Finset.sum_congr rfl fun k _ ↦ ?_)).const_mul 2
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [Nat.add_sub_cancel, hcast, mul_div_cancel_left₀ _ (by positivity)]
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦ by
    have htail : HasDerivAt (fun y : ℝ ↦ 2 * y ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * c))
        (2 * x ^ (2 * N) / c) x := by
      refine (((hasDerivAt_pow (2 * N + 1) x).const_mul 2).div_const
        ((2 * (N : ℝ) + 1) * c)).congr_deriv ?_
      have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
      rw [Nat.add_sub_cancel, hcast]
      field_simp [(by positivity : (2 * (N : ℝ) + 1) ≠ 0), hc_pos.ne']
    exact (hf_deriv x).add htail
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ContinuousOn.sub
      (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun _ hx ↦ by linarith [hx.1])
      (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun _ hx ↦ by linarith [hx.2])
  have hg_deriv : ∀ x ∈ Set.Ico 0 t, HasDerivWithinAt g (g' x) (Set.Ici x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + x)⁻¹ x := by
      simpa using (HasDerivAt.const_add 1 (hasDerivAt_id' x)).log (by linarith [hx.1])
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - x)⁻¹) x :=
      ((HasDerivAt.fun_sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id' x)).log
        (by linarith [hx.2])).congr_deriv (by ring)
    exact (HasDerivAt.fun_sub h1 h2).congr_deriv (by simp [g', sub_neg_eq_add]) |>.hasDerivWithinAt
  have haux : ∀ x ∈ Set.Ico 0 t,
      0 < 1 - x ^ 2 ∧ g' x = 2 / (1 - x ^ 2) ∧ f' x * (1 - x ^ 2) = 2 * (1 - x ^ (2 * N)) := by
    intro x hx
    have h1mx2 : 0 < 1 - x ^ 2 := sub_pos.mpr (by nlinarith [hx.1, hx.2])
    have hg'_eq : g' x = 2 / (1 - x ^ 2) := by
      change (1 + x)⁻¹ + (1 - x)⁻¹ = 2 / (1 - x ^ 2)
      field_simp [(by linarith [hx.1] : 1 + x ≠ 0), (by linarith [hx.2] : 1 - x ≠ 0)]; ring
    have hgeom : (1 - x ^ 2) * (∑ k ∈ Finset.range N, x ^ (2 * k)) = 1 - x ^ (2 * N) := by
      rw [Finset.sum_congr rfl fun k _ ↦ pow_mul x 2 k, mul_comm, geom_sum_mul_neg, ← pow_mul]
    exact ⟨h1mx2, hg'_eq, by calc f' x * (1 - x ^ 2)
        = 2 * ((1 - x ^ 2) * ∑ k ∈ Finset.range N, x ^ (2 * k)) := by simp [f']; ring
      _ = 2 * (1 - x ^ (2 * N)) := by rw [hgeom]⟩
  have hlo : f t ≤ g t := image_le_of_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf_deriv x).hasDerivWithinAt) (by simp [f, g]) hg_cont hg_deriv
    (fun x hx ↦ by
      rcases haux x hx with ⟨h1mx2, hg'_eq, hprod⟩
      rw [hg'_eq, le_div_iff₀ h1mx2]; linarith [pow_nonneg hx.1 (2 * N)])
    (Set.right_mem_Icc.mpr ht0)
  have hhi : g t ≤ h t := image_le_of_deriv_right_le_deriv_boundary
    hg_cont hg_deriv (by simp [h, f, g])
    (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hh_deriv x).hasDerivWithinAt)
    (fun x hx ↦ by
      rcases haux x hx with ⟨h1mx2, hg'_eq, hprod⟩
      rw [hg'_eq, div_le_iff₀ h1mx2]
      have hmul : h' x * (1 - x ^ 2) =
          2 * (1 - x ^ (2 * N)) + 2 * x ^ (2 * N) * ((1 - x ^ 2) / c) := by
        calc h' x * (1 - x ^ 2)
            = f' x * (1 - x ^ 2) + 2 * x ^ (2 * N) / c * (1 - x ^ 2) := by simp [h']; ring
          _ = 2 * (1 - x ^ (2 * N)) + 2 * x ^ (2 * N) * ((1 - x ^ 2) / c) := by rw [hprod]; ring
      have hratio_ge : 1 ≤ (1 - x ^ 2) / c :=
        (one_le_div hc_pos).mpr (by dsimp only [c]; nlinarith [hx.1, hx.2])
      have hpow_nn : 0 ≤ 2 * x ^ (2 * N) := mul_nonneg (by norm_num) (pow_nonneg hx.1 _)
      nlinarith)
    (Set.right_mem_Icc.mpr ht0)
  have hlog : g t = Real.log ((1 + t) / (1 - t)) :=
    (Real.log_div (by linarith : 1 + t ≠ 0) (by linarith : 1 - t ≠ 0)).symm
  exact ⟨hlog ▸ hlo, hlog ▸ hhi⟩

/-! ### Integer-Floor Taylor Evaluator and 75-Digit Logarithm Enclosures -/

private def logSeriesLo (D m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => logSeriesLo D m k + (2 * D) / ((2 * k + 1) * m ^ (2 * k + 1))

private def logSeriesHi (D m N : ℕ) : ℕ :=
  logSeriesLo D m N + N + (2 * D) / ((2 * N + 1) * (m * m - 1) * m ^ (2 * N - 1)) + 1

private lemma natDiv_le_div_real (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast Nat.div_mul_le_self a b

private lemma div_real_le_natDiv_add_one (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast (by have := Nat.mod_lt a hb; have := Nat.div_add_mod a b; nlinarith :
    a ≤ (a / b + 1) * b)

private lemma logSeriesLo_bounds (D : ℕ) {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    (logSeriesLo D m N : ℝ) ≤
      (D : ℝ) * (2 * ∑ k ∈ Finset.range N, (1 / (m : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ∧
    (D : ℝ) * (2 * ∑ k ∈ Finset.range N, (1 / (m : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤
      (logSeriesLo D m N : ℝ) + (N : ℝ) := by
  induction N with
  | zero => simp [logSeriesLo]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, mul_add, logSeriesLo]
    have hden_pos : 0 < (2 * k + 1) * m ^ (2 * k + 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hterm : (D : ℝ) * (2 * ((1 / (m : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1))) =
        ((2 * D : ℕ) : ℝ) / (((2 * k + 1) * m ^ (2 * k + 1) : ℕ) : ℝ) := by
      push_cast; rw [one_div_pow]
      field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (2 * (k : ℝ) + 1) ≠ 0)]
    have hlo := natDiv_le_div_real (2 * D) hden_pos
    have hhi := div_real_le_natDiv_add_one (2 * D) hden_pos
    push_cast; exact ⟨by linarith, by linarith⟩

private lemma log_ratio_scaled_bounds (D : ℕ) {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) :
    (logSeriesLo D m N : ℝ) ≤ (D : ℝ) * Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) ∧
    (D : ℝ) * Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) ≤ (logSeriesHi D m N : ℝ) := by
  have hmR : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have htb := log_one_add_div_one_sub_bounds
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)) ((div_lt_one hm_pos).mpr (by linarith)) N
  have hratio : (1 + 1 / (m : ℝ)) / (1 - 1 / (m : ℝ)) = ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
    field_simp [hm_pos.ne', hm_sub.ne']
  rw [hratio] at htb
  have hser := logSeriesLo_bounds D hm N
  have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have htail_den_pos : 0 < (2 * N + 1) * (m * m - 1) * m ^ (2 * N - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (by nlinarith : 1 < m * m)))
      (Nat.pow_pos (by omega))
  have htail_eq :
      (D : ℝ) * (2 * (1 / (m : ℝ)) ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - (1 / (m : ℝ)) ^ 2))) =
      ((2 * D : ℕ) : ℝ) / (((2 * N + 1) * (m * m - 1) * m ^ (2 * N - 1) : ℕ) : ℝ) := by
    have hpow_split : (m : ℝ) ^ (2 * N + 1) = (m : ℝ) ^ (2 * N - 1) * (m : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hsub_cast : ((m * m - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ m * m)]; push_cast; ring
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hsub_cast]
    rw [one_div_pow, one_div_pow, hpow_split]
    field_simp [hm_pos.ne', (by nlinarith : (m : ℝ) ^ 2 - 1 ≠ 0),
      (by positivity : (2 * (N : ℝ) + 1) ≠ 0)]
  have htail_le := div_real_le_natDiv_add_one (2 * D) htail_den_pos
  have hmul_hi := mul_le_mul_of_nonneg_left htb.2 hD_nn
  rw [mul_add, htail_eq] at hmul_hi
  refine ⟨hser.1.trans (mul_le_mul_of_nonneg_left htb.1 hD_nn), ?_⟩
  simp only [logSeriesHi]; push_cast; linarith

private lemma round_scaled_bounds_abstract {x s Dhi Dlo scale : ℝ} {c lo hi sLo sHi L L1 : ℕ}
    (hc : 0 < c) (hDlo : 0 < Dlo) (hscale : 0 < scale) (hDeq : Dhi = Dlo * scale)
    (hx_lo : (lo : ℝ) ≤ Dhi * ((c : ℝ) * x + s)) (hx_hi : Dhi * ((c : ℝ) * x + s) ≤ (hi : ℝ))
    (hs_lo : (sLo : ℝ) ≤ Dhi * s) (hs_hi : Dhi * s ≤ (sHi : ℝ))
    (hlo : (c : ℝ) * (L : ℝ) * scale + (sHi : ℝ) ≤ (lo : ℝ))
    (hhi : (hi : ℝ) ≤ (c : ℝ) * (L1 : ℝ) * scale + (sLo : ℝ)) :
    (L : ℝ) / Dlo ≤ x ∧ x ≤ (L1 : ℝ) / Dlo := by
  have hcs_pos : 0 < (c : ℝ) * scale := mul_pos (Nat.cast_pos.mpr hc) hscale
  have hcx_lo : (c : ℝ) * (L : ℝ) * scale ≤ Dhi * ((c : ℝ) * x) := by linarith
  have hcx_hi : Dhi * ((c : ℝ) * x) ≤ (c : ℝ) * (L1 : ℝ) * scale := by linarith
  rw [hDeq] at hcx_lo hcx_hi
  exact ⟨(div_le_iff₀ hDlo).mpr (le_of_mul_le_mul_right (by linarith) hcs_pos),
    (le_div_iff₀ hDlo).mpr (le_of_mul_le_mul_right (by linarith) hcs_pos)⟩

private lemma round_scaled_bounds_mul {x s : ℝ} {c lo hi sLo sHi L L1 : ℕ} (hc : 0 < c)
    (hx_lo : (lo : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * ((c : ℝ) * x + s))
    (hx_hi : ((10 ^ 80 : ℕ) : ℝ) * ((c : ℝ) * x + s) ≤ (hi : ℝ))
    (hs_lo : (sLo : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * s)
    (hs_hi : ((10 ^ 80 : ℕ) : ℝ) * s ≤ (sHi : ℝ))
    (hlo : c * L * 10 ^ 5 + sHi ≤ lo) (hhi : hi ≤ c * L1 * 10 ^ 5 + sLo) :
    (L : ℝ) / 10 ^ 75 ≤ x ∧ x ≤ (L1 : ℝ) / 10 ^ 75 :=
  round_scaled_bounds_abstract (Dhi := ((10 ^ 80 : ℕ) : ℝ)) (Dlo := (10 : ℝ) ^ 75)
    (scale := ((10 ^ 5 : ℕ) : ℝ)) hc (by positivity) (by positivity)
    (by push_cast; norm_num) hx_lo hx_hi hs_lo hs_hi (by exact_mod_cast hlo) (by exact_mod_cast hhi)

private def aLo : ℕ := logSeriesLo (10 ^ 80) 31 28
private def aHi : ℕ := logSeriesHi (10 ^ 80) 31 28
private def bLo : ℕ := logSeriesLo (10 ^ 80) 49 24
private def bHi : ℕ := logSeriesHi (10 ^ 80) 49 24
private def cLo : ℕ := logSeriesLo (10 ^ 80) 161 19
private def cHi : ℕ := logSeriesHi (10 ^ 80) 161 19
private def dLo : ℕ := logSeriesLo (10 ^ 80) 99 21
private def dHi : ℕ := logSeriesHi (10 ^ 80) 99 21
private def eLo : ℕ := logSeriesLo (10 ^ 80) 241 17
private def eHi : ℕ := logSeriesHi (10 ^ 80) 241 17
private def fLo : ℕ := logSeriesLo (10 ^ 80) 337 16
private def fHi : ℕ := logSeriesHi (10 ^ 80) 337 16

private def lo2Raw : ℕ := 7 * aLo + 5 * bLo + 3 * cLo
private def hi2Raw : ℕ := 7 * aHi + 5 * bHi + 3 * cHi
private def lo3Raw : ℕ := 11 * aLo + 8 * bLo + 5 * cLo
private def hi3Raw : ℕ := 11 * aHi + 8 * bHi + 5 * cHi
private def lo5Raw : ℕ := 16 * aLo + 12 * bLo + 7 * cLo
private def hi5Raw : ℕ := 16 * aHi + 12 * bHi + 7 * cHi

private lemma basis_bounds {m N : ℕ} {q : ℝ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    (hq : ((m : ℝ) + 1) / ((m : ℝ) - 1) = q) :
    (logSeriesLo (10 ^ 80) m N : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * Real.log q ∧
    ((10 ^ 80 : ℕ) : ℝ) * Real.log q ≤ (logSeriesHi (10 ^ 80) m N : ℝ) :=
  hq ▸ log_ratio_scaled_bounds (10 ^ 80) hm hN

private lemma lin_comb3_bounds {D xa xb xc : ℝ} {la ha lb hb lc hc c1 c2 c3 : ℕ}
    (ha' : (la : ℝ) ≤ D * xa ∧ D * xa ≤ (ha : ℝ))
    (hb' : (lb : ℝ) ≤ D * xb ∧ D * xb ≤ (hb : ℝ))
    (hc' : (lc : ℝ) ≤ D * xc ∧ D * xc ≤ (hc : ℝ)) :
    ((c1 * la + c2 * lb + c3 * lc : ℕ) : ℝ) ≤
      D * ((c1 : ℝ) * xa + (c2 : ℝ) * xb + (c3 : ℝ) * xc) ∧
    D * ((c1 : ℝ) * xa + (c2 : ℝ) * xb + (c3 : ℝ) * xc) ≤
      ((c1 * ha + c2 * hb + c3 * hc : ℕ) : ℝ) := by
  have h1l := mul_le_mul_of_nonneg_left ha'.1 (Nat.cast_nonneg c1)
  have h1h := mul_le_mul_of_nonneg_left ha'.2 (Nat.cast_nonneg c1)
  have h2l := mul_le_mul_of_nonneg_left hb'.1 (Nat.cast_nonneg c2)
  have h2h := mul_le_mul_of_nonneg_left hb'.2 (Nat.cast_nonneg c2)
  have h3l := mul_le_mul_of_nonneg_left hc'.1 (Nat.cast_nonneg c3)
  have h3h := mul_le_mul_of_nonneg_left hc'.2 (Nat.cast_nonneg c3)
  push_cast; exact ⟨by linarith, by linarith⟩

private lemma lin_comb4_bounds {D xa xb xc xd : ℝ} {la ha lb hb lc hc ld hd c1 c2 c3 c4 : ℕ}
    (ha' : (la : ℝ) ≤ D * xa ∧ D * xa ≤ (ha : ℝ))
    (hb' : (lb : ℝ) ≤ D * xb ∧ D * xb ≤ (hb : ℝ))
    (hc' : (lc : ℝ) ≤ D * xc ∧ D * xc ≤ (hc : ℝ))
    (hd' : (ld : ℝ) ≤ D * xd ∧ D * xd ≤ (hd : ℝ)) :
    ((c1 * la + c2 * lb + c3 * lc + c4 * ld : ℕ) : ℝ) ≤
      D * ((c1 : ℝ) * xa + (c2 : ℝ) * xb + (c3 : ℝ) * xc + (c4 : ℝ) * xd) ∧
    D * ((c1 : ℝ) * xa + (c2 : ℝ) * xb + (c3 : ℝ) * xc + (c4 : ℝ) * xd) ≤
      ((c1 * ha + c2 * hb + c3 * hc + c4 * hd : ℕ) : ℝ) := by
  have h3 := lin_comb3_bounds (c1 := c1) (c2 := c2) (c3 := c3) ha' hb' hc'
  have h4l := mul_le_mul_of_nonneg_left hd'.1 (Nat.cast_nonneg c4)
  have h4h := mul_le_mul_of_nonneg_left hd'.2 (Nat.cast_nonneg c4)
  simp only [Nat.cast_add, Nat.cast_mul, mul_add] at h3 ⊢
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

private lemma log_machin_scaled_raw {p : ℝ} {c1 c2 c3 : ℕ}
    (hp : p = (16 / 15 : ℝ) ^ c1 * (25 / 24 : ℝ) ^ c2 * (81 / 80 : ℝ) ^ c3) :
    ((c1 * aLo + c2 * bLo + c3 * cLo : ℕ) : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * Real.log p ∧
    ((10 ^ 80 : ℕ) : ℝ) * Real.log p ≤ ((c1 * aHi + c2 * bHi + c3 * cHi : ℕ) : ℝ) := by
  have hid : Real.log p =
      (c1 : ℝ) * Real.log (16 / 15) + (c2 : ℝ) * Real.log (25 / 24) +
      (c3 : ℝ) * Real.log (81 / 80) := by
    rw [hp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  rw [hid]
  exact lin_comb3_bounds
    (basis_bounds (m := 31) (N := 28) (by omega) (by omega) (by norm_num))
    (basis_bounds (m := 49) (N := 24) (by omega) (by omega) (by norm_num))
    (basis_bounds (m := 161) (N := 19) (by omega) (by omega) (by norm_num))

private lemma log_two_scaled_raw : (lo2Raw : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * Real.log 2 ∧
    ((10 ^ 80 : ℕ) : ℝ) * Real.log 2 ≤ (hi2Raw : ℝ) :=
  log_machin_scaled_raw (c1 := 7) (c2 := 5) (c3 := 3) (by norm_num)
private lemma log_three_scaled_raw : (lo3Raw : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * Real.log 3 ∧
    ((10 ^ 80 : ℕ) : ℝ) * Real.log 3 ≤ (hi3Raw : ℝ) :=
  log_machin_scaled_raw (c1 := 11) (c2 := 8) (c3 := 5) (by norm_num)
private lemma log_five_scaled_raw : (lo5Raw : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * Real.log 5 ∧
    ((10 ^ 80 : ℕ) : ℝ) * Real.log 5 ≤ (hi5Raw : ℝ) :=
  log_machin_scaled_raw (c1 := 16) (c2 := 12) (c3 := 7) (by norm_num)

private lemma round_direct_bounds {x : ℝ} {lo hi L L1 : ℕ}
    (hx : (lo : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * x ∧ ((10 ^ 80 : ℕ) : ℝ) * x ≤ (hi : ℝ))
    (hlo : 1 * L * 10 ^ 5 + 0 ≤ lo) (hhi : hi ≤ 1 * L1 * 10 ^ 5 + 0) :
    (L : ℝ) / 10 ^ 75 ≤ x ∧ x ≤ (L1 : ℝ) / 10 ^ 75 :=
  round_scaled_bounds_mul (c := 1) (s := 0) (sLo := 0) (sHi := 0) (by omega)
    (by simp only [Nat.cast_one, one_mul, add_zero]; exact hx.1)
    (by simp only [Nat.cast_one, one_mul, add_zero]; exact hx.2)
    (by simp) (by simp) hlo hhi

private def logTwoNum : ℕ :=
  693147180559945309417232121458176568075500134360255254120680009493393621969
private def logThreeNum : ℕ :=
  1098612288668109691395245236922525704647490557822749451734694333637494293218
private def logFiveNum : ℕ :=
  1609437912434100374600759333226187639525601354268517721912647891474178987707
private def logSevenNum : ℕ :=
  1945910149055313305105352743443179729637084729581861188459390149937579862752
private def logElevenNum : ℕ :=
  2397895272798370544061943577965129299821706853937417175218567709130573623913
private def logThirteenNum : ℕ :=
  2564949357461536736053487441565318604805267944760207116419045510663464667324
private def logTenNum : ℕ :=
  2302585092994045684017991454684364207601101488628772976033327900967572609677

/-- Tight 75-digit rational interval enclosure for $\log 2$. -/
theorem log_two_bounds :
    (693147180559945309417232121458176568075500134360255254120680009493393621969 : ℝ) / 10 ^ 75 ≤
      Real.log 2 ∧
    Real.log 2 ≤
      (693147180559945309417232121458176568075500134360255254120680009493393621970 : ℝ) /
        10 ^ 75 :=
  round_direct_bounds (L := logTwoNum)
    (L1 := 693147180559945309417232121458176568075500134360255254120680009493393621970)
    log_two_scaled_raw (by decide) (by decide)

/-- Tight 75-digit rational interval enclosure for $\log 3$. -/
theorem log_three_bounds :
    (1098612288668109691395245236922525704647490557822749451734694333637494293218 : ℝ) / 10 ^ 75 ≤
      Real.log 3 ∧
    Real.log 3 ≤
      (1098612288668109691395245236922525704647490557822749451734694333637494293219 : ℝ) /
        10 ^ 75 :=
  round_direct_bounds (L := logThreeNum)
    (L1 := 1098612288668109691395245236922525704647490557822749451734694333637494293219)
    log_three_scaled_raw (by decide) (by decide)

/-- Tight 75-digit rational interval enclosure for $\log 5$. -/
theorem log_five_bounds :
    (1609437912434100374600759333226187639525601354268517721912647891474178987707 : ℝ) / 10 ^ 75 ≤
      Real.log 5 ∧
    Real.log 5 ≤
      (1609437912434100374600759333226187639525601354268517721912647891474178987708 : ℝ) /
        10 ^ 75 :=
  round_direct_bounds (L := logFiveNum)
    (L1 := 1609437912434100374600759333226187639525601354268517721912647891474178987708)
    log_five_scaled_raw (by decide) (by decide)

/-- Tight 75-digit rational interval enclosure for $\log 7$. -/
theorem log_seven_bounds :
    (1945910149055313305105352743443179729637084729581861188459390149937579862752 : ℝ) / 10 ^ 75 ≤
      Real.log 7 ∧
    Real.log 7 ≤
      (1945910149055313305105352743443179729637084729581861188459390149937579862753 : ℝ) /
        10 ^ 75 := by
  have hid : ((2 : ℕ) : ℝ) * Real.log 7 + Real.log (50 / 49) =
      ((1 : ℕ) : ℝ) * Real.log 2 + ((2 : ℕ) : ℝ) * Real.log 5 + ((0 : ℕ) : ℝ) * Real.log 2 := by
    have h : (7 : ℝ) ^ 2 * (50 / 49 : ℝ) = 2 * (5 : ℝ) ^ 2 := by norm_num
    have hl := congrArg Real.log h
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    push_cast at hl ⊢; linarith
  have h25 := lin_comb3_bounds (c1 := 1) (c2 := 2) (c3 := 0)
    log_two_scaled_raw log_five_scaled_raw log_two_scaled_raw
  have hd := basis_bounds (m := 99) (N := 21) (q := 50 / 49) (by omega) (by omega) (by norm_num)
  exact round_scaled_bounds_mul (c := 2) (s := Real.log (50 / 49))
    (lo := 1 * lo2Raw + 2 * lo5Raw + 0 * lo2Raw) (hi := 1 * hi2Raw + 2 * hi5Raw + 0 * hi2Raw)
    (sLo := dLo) (sHi := dHi) (L := logSevenNum)
    (L1 := 1945910149055313305105352743443179729637084729581861188459390149937579862753)
    (by omega) (hid ▸ h25.1) (hid ▸ h25.2) hd.1 hd.2 (by decide) (by decide)

/-- Tight 75-digit rational interval enclosure for $\log 11$. -/
theorem log_eleven_bounds :
    (2397895272798370544061943577965129299821706853937417175218567709130573623913 : ℝ) / 10 ^ 75 ≤
      Real.log 11 ∧
    Real.log 11 ≤
      (2397895272798370544061943577965129299821706853937417175218567709130573623914 : ℝ) /
        10 ^ 75 := by
  have hid : ((2 : ℕ) : ℝ) * Real.log 11 + 0 =
      ((3 : ℕ) : ℝ) * Real.log 2 + ((1 : ℕ) : ℝ) * Real.log 3 +
      ((1 : ℕ) : ℝ) * Real.log 5 + ((1 : ℕ) : ℝ) * Real.log (121 / 120) := by
    have h : (11 : ℝ) ^ 2 = (2 : ℝ) ^ 3 * 3 * 5 * (121 / 120 : ℝ) := by norm_num
    have hl := congrArg Real.log h
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
    push_cast at hl ⊢; linarith
  have he := basis_bounds (m := 241) (N := 17) (q := 121 / 120) (by omega) (by omega) (by norm_num)
  have h4 := lin_comb4_bounds (c1 := 3) (c2 := 1) (c3 := 1) (c4 := 1)
    log_two_scaled_raw log_three_scaled_raw log_five_scaled_raw he
  exact round_scaled_bounds_mul (c := 2) (s := 0)
    (lo := 3 * lo2Raw + 1 * lo3Raw + 1 * lo5Raw + 1 * eLo)
    (hi := 3 * hi2Raw + 1 * hi3Raw + 1 * hi5Raw + 1 * eHi)
    (sLo := 0) (sHi := 0) (L := logElevenNum)
    (L1 := 2397895272798370544061943577965129299821706853937417175218567709130573623914)
    (by omega) (hid ▸ h4.1) (hid ▸ h4.2) (by simp) (by simp) (by decide) (by decide)

/-- Tight 75-digit rational interval enclosure for $\log 13$. -/
theorem log_thirteen_bounds :
    (2564949357461536736053487441565318604805267944760207116419045510663464667324 : ℝ) / 10 ^ 75 ≤
      Real.log 13 ∧
    Real.log 13 ≤
      (2564949357461536736053487441565318604805267944760207116419045510663464667325 : ℝ) /
        10 ^ 75 := by
  have hid : ((4 : ℕ) : ℝ) * Real.log 13 + Real.log (50 / 49) =
      ((7 : ℕ) : ℝ) * Real.log 2 + ((2 : ℕ) : ℝ) * Real.log 3 +
      ((2 : ℕ) : ℝ) * Real.log 5 + ((2 : ℕ) : ℝ) * Real.log (169 / 168) := by
    have h : (13 : ℝ) ^ 4 * (50 / 49 : ℝ) =
        (2 : ℝ) ^ 7 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 2 * (169 / 168 : ℝ) ^ 2 := by norm_num
    have hl := congrArg Real.log h
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
    push_cast at hl ⊢; linarith
  have hd := basis_bounds (m := 99) (N := 21) (q := 50 / 49) (by omega) (by omega) (by norm_num)
  have hf := basis_bounds (m := 337) (N := 16) (q := 169 / 168) (by omega) (by omega) (by norm_num)
  have h4 := lin_comb4_bounds (c1 := 7) (c2 := 2) (c3 := 2) (c4 := 2)
    log_two_scaled_raw log_three_scaled_raw log_five_scaled_raw hf
  exact round_scaled_bounds_mul (c := 4) (s := Real.log (50 / 49))
    (lo := 7 * lo2Raw + 2 * lo3Raw + 2 * lo5Raw + 2 * fLo)
    (hi := 7 * hi2Raw + 2 * hi3Raw + 2 * hi5Raw + 2 * fHi)
    (sLo := dLo) (sHi := dHi) (L := logThirteenNum)
    (L1 := 2564949357461536736053487441565318604805267944760207116419045510663464667325)
    (by omega) (hid ▸ h4.1) (hid ▸ h4.2) hd.1 hd.2 (by decide) (by decide)

/-- Tight 75-digit rational interval enclosure for $\log 10$. -/
theorem log_ten_bounds :
    (2302585092994045684017991454684364207601101488628772976033327900967572609677 : ℝ) / 10 ^ 75 ≤
      Real.log 10 ∧
    Real.log 10 ≤
      (2302585092994045684017991454684364207601101488628772976033327900967572609678 : ℝ) /
        10 ^ 75 := by
  have hid : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h10 : ((lo2Raw + lo5Raw : ℕ) : ℝ) ≤ ((10 ^ 80 : ℕ) : ℝ) * Real.log 10 ∧
      ((10 ^ 80 : ℕ) : ℝ) * Real.log 10 ≤ ((hi2Raw + hi5Raw : ℕ) : ℝ) := by
    rw [hid, mul_add, Nat.cast_add, Nat.cast_add]
    exact ⟨add_le_add log_two_scaled_raw.1 log_five_scaled_raw.1,
      add_le_add log_two_scaled_raw.2 log_five_scaled_raw.2⟩
  exact round_direct_bounds (L := logTenNum)
    (L1 := 2302585092994045684017991454684364207601101488628772976033327900967572609678)
    h10 (by decide) (by decide)

/-! ### Unified Integer-Interval Baker–Davenport Reduction Machinery -/

private def termLo (c : ℤ) (L : ℕ) : ℤ := if 0 ≤ c then c * (L : ℤ) else c * ((L + 1 : ℕ) : ℤ)
private def termHi (c : ℤ) (L : ℕ) : ℤ := if 0 ≤ c then c * ((L + 1 : ℕ) : ℤ) else c * (L : ℤ)

private lemma term_bounds {x D : ℝ} {L : ℕ} (c : ℤ)
    (hlo : (L : ℝ) / D ≤ x) (hhi : x ≤ ((L + 1 : ℕ) : ℝ) / D) :
    (termLo c L : ℝ) / D ≤ (c : ℝ) * x ∧ (c : ℝ) * x ≤ (termHi c L : ℝ) / D := by
  by_cases hc : 0 ≤ c
  · simp only [termLo, termHi, hc, ↓reduceIte, Int.cast_mul, Int.cast_natCast, mul_div_assoc]
    have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
    exact ⟨mul_le_mul_of_nonneg_left hlo hcR, mul_le_mul_of_nonneg_left hhi hcR⟩
  · simp only [termLo, termHi, hc, ↓reduceIte, Int.cast_mul, Int.cast_natCast, mul_div_assoc]
    have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
    exact ⟨mul_le_mul_of_nonpos_left hhi hcR, mul_le_mul_of_nonpos_left hlo hcR⟩

private lemma convergent_err_bound {x y D : ℝ} {p q Lx Ly errNum : ℕ} (hD : 0 < D)
    (hx : (Lx : ℝ) / D ≤ x ∧ x ≤ ((Lx + 1 : ℕ) : ℝ) / D)
    (hy : (Ly : ℝ) / D ≤ y ∧ y ≤ ((Ly + 1 : ℕ) : ℝ) / D)
    (hlo : -(errNum : ℤ) ≤ (q : ℤ) * (Lx : ℤ) - (p : ℤ) * ((Ly + 1 : ℕ) : ℤ))
    (hhi : (q : ℤ) * ((Lx + 1 : ℕ) : ℤ) - (p : ℤ) * (Ly : ℤ) ≤ (errNum : ℤ)) :
    |(q : ℝ) * x - (p : ℝ) * y| ≤ (errNum : ℝ) / D := by
  have hq_lo := mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg q)
  have hq_hi := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg q)
  have hp_lo := mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg p)
  have hp_hi := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg p)
  rw [abs_le]
  constructor
  · have hdiv := div_le_div_of_nonneg_right
      (by exact_mod_cast hlo : -((errNum : ℝ)) ≤ (q : ℝ) * Lx - (p : ℝ) * ((Ly + 1 : ℕ) : ℝ)) hD.le
    rw [sub_div, mul_div_assoc, mul_div_assoc, neg_div] at hdiv; linarith
  · have hdiv := div_le_div_of_nonneg_right
      (by exact_mod_cast hhi : (q : ℝ) * ((Lx + 1 : ℕ) : ℝ) - (p : ℝ) * Ly ≤ (errNum : ℝ)) hD.le
    rw [sub_div, mul_div_assoc, mul_div_assoc] at hdiv; linarith

private lemma comb_real_bound {q M errNum bound : ℕ} {D D40 D35 : ℝ}
    (hD : 0 < D) (hD40 : 0 < D40) (hD35 : 0 < D35) (hDeq : D = D40 * D35)
    (hcomb : 200 * (q : ℝ) * D35 + (M : ℝ) * (errNum : ℝ) ≤ (bound : ℝ)) :
    (q : ℝ) * (200 / D40) + (M : ℝ) * ((errNum : ℝ) / D) ≤ (bound : ℝ) / D := by
  have hdiv := div_le_div_of_nonneg_right hcomb hD.le
  have hsimp : (200 * (q : ℝ) * D35 + (M : ℝ) * (errNum : ℝ)) / D =
      (q : ℝ) * (200 / D40) + (M : ℝ) * ((errNum : ℝ) / D) := by
    rw [hDeq]; field_simp [hD40.ne', hD35.ne']
  linarith

private lemma abs_sub_scaled_le {a b : ℝ} {q k : ℕ} :
    |(q : ℝ) * a - (k : ℝ) * b| ≤ (q : ℝ) * |a| + (k : ℝ) * |b| := by
  have hq : |(q : ℝ)| = q := abs_of_nonneg (Nat.cast_nonneg q)
  have hk : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
  exact (abs_sub _ _).trans (by rw [abs_mul (q : ℝ), abs_mul (k : ℝ), hq, hk])

private lemma nonexact_step1_le_39 {baseX y C D D40 D35 : ℝ}
    {p q M Ly errNum margD k m w r : ℕ} {loC hiC : ℤ}
    (hq_pos : 0 < q) (hk : k ≤ M)
    (hD : 0 < D) (hD40 : 0 < D40) (hD35 : 0 < D35) (hDeq : D = D40 * D35)
    (hD40_eq : D40 = (10 : ℝ) ^ 40) (hy_pos : 0 < y)
    (hy : (Ly : ℝ) / D ≤ y ∧ y ≤ ((Ly + 1 : ℕ) : ℝ) / D)
    (herr : |(q : ℝ) * baseX - (p : ℝ) * y| ≤ (errNum : ℝ) / D)
    (hC : (loC : ℝ) / D ≤ C ∧ C ≤ (hiC : ℝ) / D)
    (hcomb : 200 * (q : ℝ) * D35 + (M : ℝ) * (errNum : ℝ) ≤ (margD : ℝ))
    (hr_lo : (r : ℤ) * ((Ly + 1 : ℕ) : ℤ) + (margD : ℤ) ≤ (q : ℤ) * loC)
    (hr_hi : (q : ℤ) * hiC + (margD : ℤ) ≤ ((r + 1 : ℕ) : ℤ) * (Ly : ℤ))
    (hlt : |(k : ℝ) * baseX - (m : ℝ) * y + C| < 200 / (10 : ℝ) ^ w) : w ≤ 39 := by
  by_contra! hw
  have hlt40 : |(k : ℝ) * baseX - (m : ℝ) * y + C| < 200 / D40 :=
    hlt.trans_le (div_le_div_of_nonneg_left (by norm_num) hD40
      (hD40_eq ▸ pow_le_pow_right₀ (by norm_num) (by omega)))
  set z : ℤ := (k : ℤ) * (p : ℤ) - (q : ℤ) * (m : ℤ)
  have hid : (q : ℝ) * C + (z : ℝ) * y =
      (q : ℝ) * ((k : ℝ) * baseX - (m : ℝ) * y + C) -
      (k : ℝ) * ((q : ℝ) * baseX - (p : ℝ) * y) := by simp only [z]; push_cast; ring
  have htri : |(q : ℝ) * C + (z : ℝ) * y| ≤
      (q : ℝ) * |(k : ℝ) * baseX - (m : ℝ) * y + C| +
      (k : ℝ) * |(q : ℝ) * baseX - (p : ℝ) * y| := hid ▸ abs_sub_scaled_le
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hterm1 := mul_lt_mul_of_pos_left hlt40 hqR_pos
  have hterm2 := mul_le_mul (Nat.cast_le.mpr hk) herr (abs_nonneg _) (Nat.cast_nonneg M)
  have hcombR := comb_real_bound hD hD40 hD35 hDeq hcomb
  have hupper : |(q : ℝ) * C + (z : ℝ) * y| < (margD : ℝ) / D := by linarith
  have hqC_lo : (r : ℝ) * y + (margD : ℝ) / D ≤ (q : ℝ) * C := by
    have h1 := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg r)
    have h2 := mul_le_mul_of_nonneg_left hC.1 hqR_pos.le
    have h3 : ((r : ℝ) * ((Ly + 1 : ℕ) : ℝ) + (margD : ℝ)) / D ≤ ((q : ℝ) * (loC : ℝ)) / D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr_lo) hD.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at h3; linarith
  have hqC_hi : (q : ℝ) * C + (margD : ℝ) / D ≤ ((r + 1 : ℕ) : ℝ) * y := by
    have h1 := mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg (r + 1))
    have h2 := mul_le_mul_of_nonneg_left hC.2 hqR_pos.le
    have h3 : ((q : ℝ) * (hiC : ℝ) + (margD : ℝ)) / D ≤ (((r + 1 : ℕ) : ℝ) * (Ly : ℝ)) / D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr_hi) hD.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at h3; linarith
  have hlower : (margD : ℝ) / D ≤ |(q : ℝ) * C + (z : ℝ) * y| := by
    rcases le_or_gt (-(r : ℤ)) z with hz | hz
    · have hmul : 0 ≤ ((r : ℝ) + (z : ℝ)) * y :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (r : ℤ) + z)) hy_pos.le
      exact (by linarith : (margD : ℝ) / D ≤ (q : ℝ) * C + (z : ℝ) * y).trans (le_abs_self _)
    · have hmul : (((r + 1 : ℕ) : ℝ) + (z : ℝ)) * y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (by exact_mod_cast (by omega : ((r + 1 : ℕ) : ℤ) + z ≤ 0)) hy_pos.le
      exact (le_neg.mp (by linarith : (q : ℝ) * C + (z : ℝ) * y ≤ -((margD : ℝ) / D))).trans
        (neg_le_abs _)
  linarith

private lemma exact_step1_le_39 {baseX y D D40 D35 : ℝ} {p q M Ly errNum k w : ℕ} {j : ℤ}
    (hcop : Nat.Coprime p q) (hk : k ≤ M) (hMq : M < q)
    (hD : 0 < D) (hD40 : 0 < D40) (hD35 : 0 < D35) (hDeq : D = D40 * D35)
    (hD40_eq : D40 = (10 : ℝ) ^ 40) (hy : (Ly : ℝ) / D ≤ y) (hy_gt : (2 : ℝ) < y)
    (herr : |(q : ℝ) * baseX - (p : ℝ) * y| ≤ (errNum : ℝ) / D)
    (hcomb : 200 * (q : ℝ) * D35 + (M : ℝ) * (errNum : ℝ) ≤ (Ly : ℝ))
    (hpos : 0 < |(k : ℝ) * baseX - (j : ℝ) * y|)
    (hlt : |(k : ℝ) * baseX - (j : ℝ) * y| < 200 / (10 : ℝ) ^ w) : w ≤ 39 := by
  by_contra! hw
  have hlt40 : |(k : ℝ) * baseX - (j : ℝ) * y| < 200 / D40 :=
    hlt.trans_le (div_le_div_of_nonneg_left (by norm_num) hD40
      (hD40_eq ▸ pow_le_pow_right₀ (by norm_num) (by omega)))
  have hy_pos : 0 < y := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, zero_mul, zero_sub, abs_neg, abs_mul, abs_of_pos hy_pos] at hpos hlt40
    have hj_ge1 : (1 : ℝ) ≤ |(j : ℝ)| := by
      exact_mod_cast Int.one_le_abs (fun hj0 ↦ by rw [hj0] at hpos; simp at hpos)
    have hge2 : (2 : ℝ) < |(j : ℝ)| * y := by nlinarith
    have hsmall : (200 : ℝ) / D40 < 2 := by rw [hD40_eq]; norm_num
    linarith
  · have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    set z : ℤ := (k : ℤ) * (p : ℤ) - (q : ℤ) * j
    have hid : (z : ℝ) * y =
        (q : ℝ) * ((k : ℝ) * baseX - (j : ℝ) * y) -
        (k : ℝ) * ((q : ℝ) * baseX - (p : ℝ) * y) := by simp only [z]; push_cast; ring
    have htri : |(z : ℝ)| * y ≤
        (q : ℝ) * |(k : ℝ) * baseX - (j : ℝ) * y| +
        (k : ℝ) * |(q : ℝ) * baseX - (p : ℝ) * y| := by
      have hmul_abs : |(z : ℝ)| * y = |(z : ℝ) * y| := by rw [abs_mul, abs_of_pos hy_pos]
      rw [hmul_abs, hid]; exact abs_sub_scaled_le
    have hterm1 := mul_lt_mul_of_pos_left hlt40 hqR_pos
    have hterm2 := mul_le_mul (Nat.cast_le.mpr hk) herr (abs_nonneg _) (Nat.cast_nonneg M)
    have hcombR := comb_real_bound hD hD40 hD35 hDeq hcomb
    have hz_lt1 : |(z : ℝ)| < 1 :=
      lt_of_mul_lt_mul_right (by linarith : |(z : ℝ)| * y < 1 * y) hy_pos.le
    have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hz_lt1)
    have hdvdZ : (q : ℤ) ∣ ((k * p : ℕ) : ℤ) :=
      ⟨j, by push_cast; linarith [show (k : ℤ) * (p : ℤ) - (q : ℤ) * j = 0 from hz0]⟩
    have hq_le_k : q ≤ k :=
      Nat.le_of_dvd hk_pos (hcop.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp hdvdZ))
    omega

/-! ### Prime-Factor Decomposition and Convergent Certificates for $b \in \{3, 7, 9, 11\}$ -/

private def smoothExps : ℕ → ℤ × ℤ × ℤ × ℤ
  | 1 => (0, 0, 0, 0) | 2 => (1, 0, 0, 0) | 3 => (0, 1, 0, 0) | 4 => (2, 0, 0, 0)
  | 5 => (0, 0, 1, 0) | 6 => (1, 1, 0, 0) | 7 => (0, 0, 0, 1) | 8 => (3, 0, 0, 0)
  | 9 => (0, 2, 0, 0) | 10 => (1, 0, 1, 0) | 12 => (2, 1, 0, 0) | _ => (0, 0, 0, 0)

private lemma log_nat_eq_smoothExps {n : ℕ}
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12) :
    Real.log (n : ℝ) =
      ((smoothExps n).1 : ℝ) * Real.log 2 + ((smoothExps n).2.1 : ℝ) * Real.log 3 +
      ((smoothExps n).2.2.1 : ℝ) * Real.log 5 + ((smoothExps n).2.2.2 : ℝ) * Real.log 7 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [smoothExps]
  · simp [smoothExps]
  · simp [smoothExps]
  · rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; simp [smoothExps]
  · simp [smoothExps]
  · rw [show ((6 : ℕ) : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    simp [smoothExps]
  · simp [smoothExps]
  · rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; simp [smoothExps]
  · rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; simp [smoothExps]
  · rw [show ((10 : ℕ) : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    simp [smoothExps]
  · rw [show ((12 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * 3 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]; simp [smoothExps]

private def coeffTuple (bs d : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let e1 := smoothExps bs; let e2 := smoothExps d
  (e1.1 - e2.1, 2 + e1.2.1 - e2.2.1, e1.2.2.1 - e2.2.2.1, e1.2.2.2 - e2.2.2.2)

private lemma log_nine_mul_div_eq_coeffTuple {bs d : ℕ}
    (hbs : bs = 2 ∨ bs = 4 ∨ bs = 6 ∨ bs = 8 ∨ bs = 10 ∨ bs = 12) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9) :
    Real.log (9 * (bs : ℝ) / (d : ℝ)) =
      ((coeffTuple bs d).1 : ℝ) * Real.log 2 + ((coeffTuple bs d).2.1 : ℝ) * Real.log 3 +
      ((coeffTuple bs d).2.2.1 : ℝ) * Real.log 5 + ((coeffTuple bs d).2.2.2 : ℝ) * Real.log 7 := by
  have hbs_pos : (0 : ℝ) < bs := by rcases hbs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlog_bs := log_nat_eq_smoothExps (n := bs) (by
    rcases hbs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hlog_d := log_nat_eq_smoothExps (n := d) (by omega)
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div (by positivity) (Nat.cast_pos.mpr hd₁).ne',
    Real.log_mul (by norm_num) hbs_pos.ne', hlog9, hlog_bs, hlog_d]
  simp only [coeffTuple]; push_cast; ring

private def coeffLo (c : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  termLo c.1 logTwoNum + termLo c.2.1 logThreeNum +
  termLo c.2.2.1 logFiveNum + termLo c.2.2.2 logSevenNum
private def coeffHi (c : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  termHi c.1 logTwoNum + termHi c.2.1 logThreeNum +
  termHi c.2.2.1 logFiveNum + termHi c.2.2.2 logSevenNum

private lemma coeff_bounds_abstract {D : ℝ} {l2 l3 l5 l7 : ℕ}
    (h2 : (l2 : ℝ) / D ≤ Real.log 2 ∧ Real.log 2 ≤ ((l2 + 1 : ℕ) : ℝ) / D)
    (h3 : (l3 : ℝ) / D ≤ Real.log 3 ∧ Real.log 3 ≤ ((l3 + 1 : ℕ) : ℝ) / D)
    (h5 : (l5 : ℝ) / D ≤ Real.log 5 ∧ Real.log 5 ≤ ((l5 + 1 : ℕ) : ℝ) / D)
    (h7 : (l7 : ℝ) / D ≤ Real.log 7 ∧ Real.log 7 ≤ ((l7 + 1 : ℕ) : ℝ) / D)
    (c : ℤ × ℤ × ℤ × ℤ) :
    ((termLo c.1 l2 + termLo c.2.1 l3 + termLo c.2.2.1 l5 + termLo c.2.2.2 l7 : ℤ) : ℝ) / D ≤
      (c.1 : ℝ) * Real.log 2 + (c.2.1 : ℝ) * Real.log 3 +
      (c.2.2.1 : ℝ) * Real.log 5 + (c.2.2.2 : ℝ) * Real.log 7 ∧
    (c.1 : ℝ) * Real.log 2 + (c.2.1 : ℝ) * Real.log 3 +
      (c.2.2.1 : ℝ) * Real.log 5 + (c.2.2.2 : ℝ) * Real.log 7 ≤
      ((termHi c.1 l2 + termHi c.2.1 l3 + termHi c.2.2.1 l5 + termHi c.2.2.2 l7 : ℤ) : ℝ) / D := by
  have t2 := term_bounds c.1 h2.1 h2.2; have t3 := term_bounds c.2.1 h3.1 h3.2
  have t5 := term_bounds c.2.2.1 h5.1 h5.2; have t7 := term_bounds c.2.2.2 h7.1 h7.2
  push_cast; rw [add_div, add_div, add_div, add_div, add_div, add_div]
  exact ⟨by linarith, by linarith⟩

private def checkNonExact (q margD bs d : ℕ) : Bool :=
  let c := coeffTuple bs d; let lo := coeffLo c; let hi := coeffHi c
  let r : ℕ := ((q : ℤ) * lo / (logTenNum : ℤ)).toNat
  decide ((r : ℤ) * ((logTenNum + 1 : ℕ) : ℤ) + (margD : ℤ) ≤ (q : ℤ) * lo) &&
  decide ((q : ℤ) * hi + (margD : ℤ) ≤ ((r + 1 : ℕ) : ℤ) * (logTenNum : ℤ))
private def isExactBaseThree (bs d : ℕ) : Bool :=
  let c := coeffTuple bs d; decide (c.1 = c.2.2.1 ∧ c.2.2.2 = 0 ∧ 0 ≤ c.2.1 ∧ c.2.1 ≤ 2)
private def isExactBaseEleven (bs d : ℕ) : Bool :=
  let c := coeffTuple bs d; decide (c.1 = c.2.2.1 ∧ c.2.1 = 0 ∧ c.2.2.2 = 0)

private def convP3 : ℕ := 10548612934359486047890115027770033
private def convQ3 : ℕ := 22108872388335400080617486741257914
private def errThree : ℕ := 4 * 10 ^ 40
private def marginThree : ℕ := 10 ^ 74
private def convP7 : ℕ := 5794369014847169466021560189756857
private def convQ7 : ℕ := 6856445927562934919532922886126232
private def errSeven : ℕ := 4 * 10 ^ 38
private def marginSeven : ℕ := 10 ^ 72
private def convP11 : ℕ := 5907793057676344822967913114685697
private def convQ11 : ℕ := 5672973453600491122229433310353790
private def errEleven : ℕ := 2 * 10 ^ 41
private def marginEleven : ℕ := 5 * 10 ^ 73

private lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  have h2 : (2 : ℝ) < (logTenNum : ℝ) / 10 ^ 75 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 75)]
    exact_mod_cast (by decide : 2 * 10 ^ 75 < logTenNum)
  exact h2.trans_le log_ten_bounds.1
private lemma log_ten_eq_add : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
private lemma pow75_eq : (10 : ℝ) ^ 75 = (10 : ℝ) ^ 40 * (10 : ℝ) ^ 35 := by norm_num
private lemma mem_digits_list {d : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9) :
    d ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ) := by simp; omega

private lemma err_base3 :
    |(convQ3 : ℝ) * Real.log 3 - (convP3 : ℝ) * Real.log 10| ≤ (errThree : ℝ) / 10 ^ 75 :=
  convergent_err_bound (D := (10 : ℝ) ^ 75) (Lx := logThreeNum) (Ly := logTenNum)
    (by positivity) log_three_bounds log_ten_bounds (by decide) (by decide)
private lemma err_base7 :
    |(convQ7 : ℝ) * Real.log 7 - (convP7 : ℝ) * Real.log 10| ≤ (errSeven : ℝ) / 10 ^ 75 :=
  convergent_err_bound (D := (10 : ℝ) ^ 75) (Lx := logSevenNum) (Ly := logTenNum)
    (by positivity) log_seven_bounds log_ten_bounds (by decide) (by decide)
private lemma err_base11 :
    |(convQ11 : ℝ) * Real.log 11 - (convP11 : ℝ) * Real.log 10| ≤ (errEleven : ℝ) / 10 ^ 75 :=
  convergent_err_bound (D := (10 : ℝ) ^ 75) (Lx := logElevenNum) (Ly := logTenNum)
    (by positivity) log_eleven_bounds log_ten_bounds (by decide) (by decide)

private lemma all_base3_ok :
    ∀ bs ∈ ([2, 4, 8, 10] : List ℕ), ∀ d ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ),
      isExactBaseThree bs d = true ∨ checkNonExact convQ3 marginThree bs d = true := by decide
private lemma all_base7_ok :
    ∀ bs ∈ ([6, 8] : List ℕ), ∀ d ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ),
      checkNonExact convQ7 marginSeven bs d = true := by decide
private lemma all_base11_ok :
    ∀ bs ∈ ([10, 12] : List ℕ), ∀ d ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ),
      isExactBaseEleven bs d = true ∨ checkNonExact convQ11 marginEleven bs d = true := by decide

private lemma nonexact_of_check {baseX : ℝ} {p q M errNum margD bs d k m w : ℕ}
    (hq_pos : 0 < q) (hk : k ≤ M)
    (hbs : bs = 2 ∨ bs = 4 ∨ bs = 6 ∨ bs = 8 ∨ bs = 10 ∨ bs = 12) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9)
    (herr : |(q : ℝ) * baseX - (p : ℝ) * Real.log 10| ≤ (errNum : ℝ) / 10 ^ 75)
    (hcomb : 200 * q * 10 ^ 35 + M * errNum ≤ margD)
    (hcheck : checkNonExact q margD bs d = true)
    (hlt : |(k : ℝ) * baseX - (m : ℝ) * Real.log 10 +
      Real.log (9 * (bs : ℝ) / (d : ℝ))| < 200 / (10 : ℝ) ^ w) : w ≤ 39 := by
  have hC_eq := log_nine_mul_div_eq_coeffTuple hbs hd₁ hd₂
  have hC_b := coeff_bounds_abstract log_two_bounds log_three_bounds log_five_bounds
    log_seven_bounds (coeffTuple bs d)
  simp only [checkNonExact, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact nonexact_step1_le_39 (D := (10 : ℝ) ^ 75) (D40 := (10 : ℝ) ^ 40) (D35 := (10 : ℝ) ^ 35)
    (p := p) (q := q) (M := M) (Ly := logTenNum) (errNum := errNum) (margD := margD)
    (r := ((q : ℤ) * coeffLo (coeffTuple bs d) / (logTenNum : ℤ)).toNat)
    (loC := coeffLo (coeffTuple bs d)) (hiC := coeffHi (coeffTuple bs d))
    hq_pos hk (by positivity) (by positivity) (by positivity) pow75_eq rfl
    (by linarith [log_ten_gt_two]) log_ten_bounds herr (hC_eq.symm ▸ hC_b)
    (by exact_mod_cast hcomb) hcheck.1 hcheck.2 hlt

private lemma exact_of_err {baseX : ℝ} {p q M errNum k w : ℕ} {j : ℤ}
    (hcop : Nat.Coprime p q) (hk : k ≤ M) (hMq : M < q)
    (herr : |(q : ℝ) * baseX - (p : ℝ) * Real.log 10| ≤ (errNum : ℝ) / 10 ^ 75)
    (hcomb : 200 * q * 10 ^ 35 + M * errNum ≤ logTenNum)
    (hpos : 0 < |(k : ℝ) * baseX - (j : ℝ) * Real.log 10|)
    (hlt : |(k : ℝ) * baseX - (j : ℝ) * Real.log 10| < 200 / (10 : ℝ) ^ w) : w ≤ 39 :=
  exact_step1_le_39 (D := (10 : ℝ) ^ 75) (D40 := (10 : ℝ) ^ 40) (D35 := (10 : ℝ) ^ 35)
    (p := p) (q := q) (M := M) (Ly := logTenNum) (errNum := errNum)
    hcop hk hMq (by positivity) (by positivity) (by positivity) pow75_eq rfl
    log_ten_bounds.1 log_ten_gt_two herr (by exact_mod_cast hcomb) hpos hlt

private lemma step1_base3_or_9 {bs d m k w : ℕ}
    (hbs : bs ∈ ([2, 4, 8, 10] : List ℕ)) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9) (hk : k ≤ 2 * 10 ^ 32)
    (hpos : 0 < |(k : ℝ) * Real.log 3 - (m : ℝ) * Real.log 10 +
      Real.log (9 * (bs : ℝ) / (d : ℝ))|)
    (hlt : |(k : ℝ) * Real.log 3 - (m : ℝ) * Real.log 10 +
      Real.log (9 * (bs : ℝ) / (d : ℝ))| < 200 / (10 : ℝ) ^ w) : w ≤ 39 := by
  have hbs_cases : bs = 2 ∨ bs = 4 ∨ bs = 6 ∨ bs = 8 ∨ bs = 10 ∨ bs = 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
    rcases hbs with rfl | rfl | rfl | rfl <;> simp
  rcases all_base3_ok bs hbs d (mem_digits_list hd₁ hd₂) with hex | hnonex
  · have hC_eq := log_nine_mul_div_eq_coeffTuple hbs_cases hd₁ hd₂
    simp only [isExactBaseThree, decide_eq_true_eq] at hex
    rcases hex with ⟨h25, h7, h3_lo, h3_hi⟩
    set u : ℕ := (coeffTuple bs d).2.1.toNat
    have hu_cast : (u : ℤ) = (coeffTuple bs d).2.1 := Int.toNat_of_nonneg h3_lo
    have hform : (k : ℝ) * Real.log 3 - (m : ℝ) * Real.log 10 +
        Real.log (9 * (bs : ℝ) / (d : ℝ)) =
        ((k + u : ℕ) : ℝ) * Real.log 3 -
          (((m : ℤ) - (coeffTuple bs d).1 : ℤ) : ℝ) * Real.log 10 := by
      rw [hC_eq, h25, h7, ← hu_cast, log_ten_eq_add]; push_cast; ring
    rw [hform] at hpos hlt
    exact exact_of_err (p := convP3) (q := convQ3) (M := 2 * 10 ^ 32 + 2) (errNum := errThree)
      (by decide) (by omega) (by decide) err_base3 (by decide) hpos hlt
  · exact nonexact_of_check (p := convP3) (q := convQ3) (M := 2 * 10 ^ 32)
      (errNum := errThree) (margD := marginThree)
      (by decide) hk hbs_cases hd₁ hd₂ err_base3 (by decide) hnonex hlt

private lemma step1_base7 {bs d m n w : ℕ}
    (hbs : bs ∈ ([6, 8] : List ℕ)) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9) (hn : n ≤ 10 ^ 32)
    (hlt : |(n : ℝ) * Real.log 7 - (m : ℝ) * Real.log 10 +
      Real.log (9 * (bs : ℝ) / (d : ℝ))| < 200 / (10 : ℝ) ^ w) : w ≤ 39 := by
  have hbs_cases : bs = 2 ∨ bs = 4 ∨ bs = 6 ∨ bs = 8 ∨ bs = 10 ∨ bs = 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs; rcases hbs with rfl | rfl <;> simp
  exact nonexact_of_check (p := convP7) (q := convQ7) (M := 10 ^ 32)
    (errNum := errSeven) (margD := marginSeven)
    (by decide) hn hbs_cases hd₁ hd₂ err_base7 (by decide)
    (all_base7_ok bs hbs d (mem_digits_list hd₁ hd₂)) hlt

private lemma step1_base11 {bs d m n w : ℕ}
    (hbs : bs ∈ ([10, 12] : List ℕ)) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9) (hn : n ≤ 10 ^ 32)
    (hpos : 0 < |(n : ℝ) * Real.log 11 - (m : ℝ) * Real.log 10 +
      Real.log (9 * (bs : ℝ) / (d : ℝ))|)
    (hlt : |(n : ℝ) * Real.log 11 - (m : ℝ) * Real.log 10 +
      Real.log (9 * (bs : ℝ) / (d : ℝ))| < 200 / (10 : ℝ) ^ w) : w ≤ 39 := by
  have hbs_cases : bs = 2 ∨ bs = 4 ∨ bs = 6 ∨ bs = 8 ∨ bs = 10 ∨ bs = 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs; rcases hbs with rfl | rfl <;> simp
  rcases all_base11_ok bs hbs d (mem_digits_list hd₁ hd₂) with hex | hnonex
  · have hC_eq := log_nine_mul_div_eq_coeffTuple hbs_cases hd₁ hd₂
    simp only [isExactBaseEleven, decide_eq_true_eq] at hex
    rcases hex with ⟨h25, h3, h7⟩
    have hform : (n : ℝ) * Real.log 11 - (m : ℝ) * Real.log 10 +
        Real.log (9 * (bs : ℝ) / (d : ℝ)) =
        (n : ℝ) * Real.log 11 - (((m : ℤ) - (coeffTuple bs d).1 : ℤ) : ℝ) * Real.log 10 := by
      rw [hC_eq, h25, h3, h7, log_ten_eq_add]; push_cast; ring
    rw [hform] at hpos hlt
    exact exact_of_err (p := convP11) (q := convQ11) (M := 10 ^ 32) (errNum := errEleven)
      (by decide) hn (by decide) err_base11 (by decide) hpos hlt
  · exact nonexact_of_check (p := convP11) (q := convQ11) (M := 10 ^ 32)
      (errNum := errEleven) (margD := marginEleven)
      (by decide) hn hbs_cases hd₁ hd₂ err_base11 (by decide) hnonex hlt

private lemma mul_log_nine_eq (n : ℕ) :
    (n : ℝ) * Real.log ((9 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) * Real.log 3 := by
  rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring

/-- **Step 1 decimal Baker–Davenport reduction** for $b \in \{3, 7, 9, 11\}$ and $g = 10$:
if $s_1 \in \{-1, 1\}$, $1 \le d \le 9$, $n \le 10^{32}$, and
$$0 < \left|n \frac{\log b}{\log 10} - m + \frac{\log(9(b + s_1)/d)}{\log 10}\right|
  < \frac{200 / \log 10}{10^w},$$
then $w \le 39$. -/
theorem step1_decimal_gap_le {b d m n w : ℕ} {s₁ : ℤ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11)
    (hs₁ : IsSign s₁) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9)
    (hn : n ≤ 10 ^ 32)
    (hpos : 0 < |(n : ℝ) * (Real.log b / Real.log 10) - (m : ℝ) +
      Real.log (9 * ((b : ℝ) + s₁) / (d : ℝ)) / Real.log 10|)
    (hlt : |(n : ℝ) * (Real.log b / Real.log 10) - (m : ℝ) +
      Real.log (9 * ((b : ℝ) + s₁) / (d : ℝ)) / Real.log 10| <
      (200 / Real.log 10) / (10 : ℝ) ^ w) :
    w ≤ 39 := by
  have hlog10_pos : 0 < Real.log 10 := by linarith [log_ten_gt_two]
  set L : ℝ := (n : ℝ) * (Real.log b / Real.log 10) - (m : ℝ) +
    Real.log (9 * ((b : ℝ) + s₁) / (d : ℝ)) / Real.log 10
  have hid : L * Real.log 10 =
      (n : ℝ) * Real.log b - (m : ℝ) * Real.log 10 + Real.log (9 * ((b : ℝ) + s₁) / (d : ℝ)) := by
    dsimp only [L]; field_simp [hlog10_pos.ne']
  have habs_mul : |L * Real.log 10| = |L| * Real.log 10 := by rw [abs_mul, abs_of_pos hlog10_pos]
  have hpos' : 0 < |(n : ℝ) * Real.log b - (m : ℝ) * Real.log 10 +
      Real.log (9 * ((b : ℝ) + s₁) / (d : ℝ))| := by
    have hmul := mul_pos hpos hlog10_pos; rwa [← habs_mul, hid] at hmul
  have hlt' : |(n : ℝ) * Real.log b - (m : ℝ) * Real.log 10 +
      Real.log (9 * ((b : ℝ) + s₁) / (d : ℝ))| < 200 / (10 : ℝ) ^ w := by
    have hmul := mul_lt_mul_of_pos_right hlt hlog10_pos
    rw [← habs_mul, hid] at hmul
    have hrhs : (200 / Real.log 10) / (10 : ℝ) ^ w * Real.log 10 = 200 / (10 : ℝ) ^ w := by
      field_simp [hlog10_pos.ne']
    rwa [hrhs] at hmul
  rcases isSign_iff.mp hs₁ with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · rw [show ((3 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at hpos' hlt'
    exact step1_base3_or_9 (bs := 2) (k := n) (by decide) hd₁ hd₂ (by omega) hpos' hlt'
  · rw [show ((7 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      show ((7 : ℕ) : ℝ) = (7 : ℝ) by norm_num] at hlt'
    exact step1_base7 (bs := 6) (by decide) hd₁ hd₂ hn hlt'
  · rw [mul_log_nine_eq,
      show ((9 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num] at hpos' hlt'
    exact step1_base3_or_9 (bs := 8) (k := 2 * n) (by decide) hd₁ hd₂ (by omega) hpos' hlt'
  · rw [show ((11 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
      show ((11 : ℕ) : ℝ) = (11 : ℝ) by norm_num] at hpos' hlt'
    exact step1_base11 (bs := 10) (by decide) hd₁ hd₂ hn hpos' hlt'
  · rw [show ((3 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at hpos' hlt'
    exact step1_base3_or_9 (bs := 4) (k := n) (by decide) hd₁ hd₂ (by omega) hpos' hlt'
  · rw [show ((7 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      show ((7 : ℕ) : ℝ) = (7 : ℝ) by norm_num] at hlt'
    exact step1_base7 (bs := 8) (by decide) hd₁ hd₂ hn hlt'
  · rw [mul_log_nine_eq,
      show ((9 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) = ((10 : ℕ) : ℝ) by norm_num] at hpos' hlt'
    exact step1_base3_or_9 (bs := 10) (k := 2 * n) (by decide) hd₁ hd₂ (by omega) hpos' hlt'
  · rw [show ((11 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
      show ((11 : ℕ) : ℝ) = (11 : ℝ) by norm_num] at hpos' hlt'
    exact step1_base11 (bs := 12) (by decide) hd₁ hd₂ hn hpos' hlt'

end Papers.arxiv_2507_12906
