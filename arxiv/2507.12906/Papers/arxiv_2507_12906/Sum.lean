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

public import Papers.arxiv_2507_12906.Defs
public import Papers.arxiv_2507_12906.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sum of Two Base-$g$ Repdigits and Effective Finiteness Bounds

Formalization of Section 3 (*The sum of two $g$-repdigits*, lines 320–767) and Theorem 3
(lines 199–204) of Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, and Jelena Pleština,
*Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits*
(`arXiv:2507.12906v2`, `main.tex`).

All algebraic, prime-factorization, and elementary logarithmic arguments are proved in Lean with
standard axioms; the two applications of Matveev's lower bound for linear forms in three
logarithms use `Papers.arxiv_2507_12906.log_abs_rat_three_gt` from
`Papers.arxiv_2507_12906.Preliminaries`.

## Main declarations and source correspondence

- Lemma 9, Lemma 10 (`\label{lemma:g_3}`, `\label{lemma:g_4}`, lines 327–364):
  `sum_n_lt_two_five_mul_log_g`, `sum_m_lt_one_three_mul_log_ratio_add_one`.
- Linear forms $\Lambda_1, \Lambda_2$ (`\label{lemma:g_5_3}`, `\label{lemma:g_5_3_0}`,
  `\label{lemma:g_5_7}`, `\label{eq:lambda_2}`, lines 375–385, 460–469): `sumLambda₁`,
  `sumLambda₁_def`, `abs_sumLambda₁_lt`, `sumLambda₂`, `sumLambda₂_def`, `abs_sumLambda₂_lt`.
- Lemma 11 (`\label{lemma:lambda_1_0}`, `\label{lemma:g_5_4}`, lines 386–448):
  `sumLambda₁_eq_zero_analysis`, `sumLambda₁_eq_zero_unique`,
  `sum_m_sub_l_lt_of_sumLambda₁_ne_zero`.
- Lemma 12 (`\label{lemma:lambda_2_neq_0}`, lines 470–691): `sumLambda₂_eq_zero_analysis`.
- Theorem 3 (`\label{tm:first}`, `\label{lemma:g_5_9}`, lines 199–204, 721–767):
  `sum_n_lt_of_sumLambda₂_ne_zero`, `sum_bounds`, `finite_sumRepdigitSolution_nonException`,
  `isSumRepdigitSolution_two_ten_nonException`.

## Formalization notes

In `sumLambda₂_eq_zero_analysis`, `sum_bounds`, and `finite_sumRepdigitSolution_nonException`, the
excluded infinite families are packaged by `IsSumOrderedException` / `IsSumException`, which is the
union of `IsProp12OrderedException` (Proposition 1(a), 1(b), and the $b = g \ge 3$ branch of
Proposition 1(c)) and `IsMulDepSubbaseException` (all common-root shift-periodic families with
$b = a^\gamma$, $g = a^\delta$, $1 \le \gamma < \delta$, subsuming the $\beta < \alpha$ branch of
Proposition 1(c), Proposition 1(d), and Proposition 1(e)).
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Shared Private Helpers -/

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_gt
private lemma log_nat_ge_log_two {k : ℕ} (hk : 2 ≤ k) : Real.log 2 ≤ Real.log (k : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hk)
private lemma log_b_gt {b : ℕ} (hb : 2 ≤ b) : (0.6931 : ℝ) < Real.log (b : ℝ) :=
  lt_of_lt_of_le log_two_gt (log_nat_ge_log_two hb)
private lemma log_g_gt {g : ℕ} (hg : 3 ≤ g) : (1.0986 : ℝ) < Real.log (g : ℝ) :=
  lt_of_lt_of_le log_three_gt (Real.log_le_log (by norm_num) (by exact_mod_cast hg))
private lemma log_max_gt {b g : ℕ} (hg : 3 ≤ g) : (1.0986 : ℝ) < Real.log (max (b : ℝ) g) :=
  lt_of_lt_of_le (log_g_gt hg) (Real.log_le_log (by positivity) (le_max_right (b : ℝ) g))
private lemma log_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log (k : ℝ) :=
  lt_trans (by norm_num) (log_b_gt hk)
private lemma log_gt_one_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) :=
  lt_trans (by norm_num) (log_g_gt hk)
private lemma one_add_log_B_gt_one {g m : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m) :
    1 < 1 + Real.log (2.5 * (m : ℝ) * Real.log g) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [Real.log_pos (by nlinarith only [hm1, log_gt_one_of_three_le hg] :
    1 < 2.5 * (m : ℝ) * Real.log g)]
private lemma base_S_gt {b g m : ℕ} (hb : 2 ≤ b) (hg : 3 ≤ g) (hm : 1 ≤ m) :
    (0.6931 : ℝ) <
      (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) * Real.log b * Real.log (max (b : ℝ) g) := by
  nlinarith only [show (0.6931 : ℝ) < (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) * Real.log b by
    nlinarith only [one_add_log_B_gt_one hg hm, log_b_gt hb], log_max_gt (b := b) hg]
private lemma add_sign_pos_int {b : ℕ} {s₁ : ℤ} (hb : 2 ≤ b) (hs₁ : IsSign s₁) :
    (1 : ℤ) ≤ (b : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
private lemma add_sign_pos_real {b : ℕ} {s₁ : ℤ} (hb : 2 ≤ b) (hs₁ : IsSign s₁) :
    (0 : ℝ) < (b : ℝ) + s₁ :=
  lt_of_lt_of_le zero_lt_one (by exact_mod_cast add_sign_pos_int hb hs₁)
private lemma two_le_cast_real {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) ≤ k := by exact_mod_cast hk
private lemma cast_toNat_add_sign {b : ℕ} {s₁ : ℤ} (hb : 2 ≤ b) (hs₁ : IsSign s₁) :
    (((b : ℤ) + s₁).toNat : ℝ) = (b : ℝ) + s₁ := by
  exact_mod_cast Int.toNat_of_nonneg (by linarith [add_sign_pos_int hb hs₁])

private lemma coprime_add_sign_nat {b : ℕ} {s₁ : ℤ} (hb : 2 ≤ b) (hs₁ : IsSign s₁) :
    Nat.Coprime ((b : ℤ) + s₁).toNat b := by
  rcases isSign_iff.mp hs₁ with rfl | rfl
  · rw [show ((b : ℤ) + (-1)).toNat = b - 1 by omega]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using
      (Nat.coprime_self_add_right (m := b - 1) (n := 1)).mpr (by simp)
  · rw [show ((b : ℤ) + 1).toNat = b + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (by simp)

private lemma sum_cleared_denom_eq {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    ((b : ℤ) + s₁) * (b : ℤ) ^ n * ((g : ℤ) - 1) - (d₂ : ℤ) * (g : ℤ) ^ m =
      -s₂ * ((g : ℤ) - 1) + (d₁ : ℤ) * (g : ℤ) ^ l - ((d₁ : ℤ) + (d₂ : ℤ)) := by
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨_, hg2, _, _, _, _, _, _, _, _, heq⟩
  have hmul := congrArg (fun x : ℤ ↦ x * ((g : ℤ) - 1)) heq
  rw [thabitWilliamsVal_def, add_mul (repdigitVal g d₁ l : ℤ),
    intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2] at hmul
  linarith

private lemma absLogHeight₁_nat_le_log {k : ℕ} (hk : 2 ≤ k) :
    max (NumberField.absLogHeight₁ ((k : ℚ) : ℝ)) (max |Real.log ((k : ℚ) : ℝ)| 0.16) ≤
      Real.log (k : ℝ) := by
  refine max_le (by simpa [max_eq_left (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ k)] using
    absLogHeight₁_div_nat_le (by omega : 1 ≤ k) (le_refl 1))
    (max_le ?_ (by linarith [log_two_gt, log_nat_ge_log_two hk]))
  rw [Rat.cast_natCast, abs_of_pos (log_pos_of_two_le hk)]

private lemma matveev_rat_div_A3 {num den : ℕ} {A₃ : ℝ} (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (hlog : Real.log (max (num : ℝ) den) ≤ A₃) (h16 : 0.16 ≤ A₃) :
    max (NumberField.absLogHeight₁ (((num : ℚ) / (den : ℚ) : ℚ) : ℝ))
      (max |Real.log (((num : ℚ) / (den : ℚ) : ℚ) : ℝ)| 0.16) ≤ A₃ := by
  rw [show (((num : ℚ) / (den : ℚ) : ℚ) : ℝ) = (num : ℝ) / (den : ℝ) by simp]
  have habs : |Real.log ((num : ℝ) / den)| ≤ Real.log (max (num : ℝ) den) := by
    have hnp : (0 : ℝ) < num := Nat.cast_pos.mpr hnum
    have hdp : (0 : ℝ) < den := Nat.cast_pos.mpr hden
    rw [Real.log_div hnp.ne' hdp.ne', abs_le]
    exact ⟨by linarith [Real.log_nonneg (by exact_mod_cast hnum : (1 : ℝ) ≤ num),
        Real.log_le_log hdp (le_max_right (num : ℝ) den)],
      by linarith [Real.log_nonneg (by exact_mod_cast hden : (1 : ℝ) ≤ den),
        Real.log_le_log hnp (le_max_left (num : ℝ) den)]⟩
  exact max_le ((absLogHeight₁_div_nat_le hnum hden).trans hlog) (max_le (habs.trans hlog) h16)

private lemma log_lt_074_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < 0.74 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (div_pos hsq (Real.exp_pos 1))
  rw [Real.log_div hsq.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_sqrt hx.le] at h1
  have h2 : 2 / Real.exp 1 < 0.74 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  linarith [mul_lt_mul_of_pos_right h2 hsq,
    show (2 / Real.exp 1) * Real.sqrt x = 2 * (Real.sqrt x / Real.exp 1) by ring]

private lemma exp_le_log_div_of_pow_dvd {p k n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdvd : p ^ k ∣ n) (hle : n ≤ m) : (k : ℝ) ≤ Real.log m / Real.log 2 :=
  (le_div_iff₀ log_two_pos).mpr <| by
    simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      (by exact_mod_cast
        ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_of_dvd hn hdvd)).trans hle)

private lemma exp_lt_log_div_of_pow_dvd_lt {p k n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdvd : p ^ k ∣ n) (hlt : n < m) : (k : ℝ) < Real.log m / Real.log 2 :=
  (lt_div_iff₀ log_two_pos).mpr <| by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      (by exact_mod_cast
        ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_of_dvd hn hdvd)).trans_lt hlt)

private lemma one_le_abs_det {x₁ y₁ x₂ y₂ : ℕ} (hne : x₁ * y₂ ≠ x₂ * y₁) :
    (1 : ℝ) ≤ |(x₁ : ℝ) * (y₂ : ℝ) - (x₂ : ℝ) * (y₁ : ℝ)| := by
  exact_mod_cast Int.one_le_abs (by omega : (x₁ : ℤ) * (y₂ : ℤ) - (x₂ : ℤ) * (y₁ : ℤ) ≠ 0)

private lemma abs_sub_lt_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a < c)
    (hbc : b < c) : |a - b| < c := abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma pow_two_eq_pow_iff_exists_pow {g m n : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m)
    (heq : 2 ^ n = g ^ m) : ∃ k ≥ 2, g = 2 ^ k ∧ n = m * k := by
  have hgdvd : g ∣ 2 ^ n := heq ▸ ⟨g ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm]⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hgdvd
  have hk2 : 2 ≤ k := by by_contra h; push Not at h; interval_cases k <;> simp at hk <;> omega
  have hpow : 2 ^ n = 2 ^ (m * k) := by rw [heq, hk, ← pow_mul, mul_comm k m]
  exact ⟨k, hk2, hk, Nat.pow_right_injective (by omega : 2 ≤ 2) hpow⟩

private lemma mul_pow_eq_pow_bounds {b g m n : ℕ} {s₁ : ℤ} (hb : 2 ≤ b) (hg : 2 ≤ g)
    (hs₁ : IsSign s₁) (hne : ¬ (b = 2 ∧ s₁ = -1))
    (heq : ((b : ℤ) + s₁).toNat * b ^ n = g ^ m) :
    (m : ℝ) ≤ Real.log ((b : ℝ) + s₁) / Real.log 2 ∧
      (n : ℝ) ≤ Real.log g * Real.log ((b : ℝ) + 1) / (Real.log 2 * Real.log b) := by
  set c := ((b : ℤ) + s₁).toNat; have hc_real : (c : ℝ) = (b : ℝ) + s₁ := cast_toNat_add_sign hb hs₁
  have hc2 : 2 ≤ c := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  set p := c.minFac; have hp : p.Prime := Nat.minFac_prime (by omega); have hpc := Nat.minFac_dvd c
  have hpm_dvd : p ^ m ∣ c :=
    (((hp.coprime_iff_not_dvd.mpr fun h ↦ hp.not_dvd_one
      ((coprime_add_sign_nat hb hs₁).gcd_eq_one ▸ Nat.dvd_gcd hpc h)).pow_left m).pow_right n)
      |>.dvd_of_dvd_mul_right (heq ▸ pow_dvd_pow_of_dvd
        (hp.dvd_of_dvd_pow (dvd_trans hpc ⟨b ^ n, heq.symm⟩)) m)
  have hm_le : (m : ℝ) ≤ Real.log ((b : ℝ) + s₁) / Real.log 2 := by
    rw [← hc_real]; exact exp_le_log_div_of_pow_dvd hp (by omega) hpm_dvd le_rfl
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le hg
  have hn_le_m : (n : ℝ) ≤ (m : ℝ) * (Real.log g / Real.log b) := by
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast (heq ▸ Nat.le_mul_of_pos_left (b ^ n) (by omega : 0 < c)) :
        (b : ℝ) ^ n ≤ (g : ℝ) ^ m)
    rw [Real.log_pow, Real.log_pow] at hlog; rw [← mul_div_assoc, le_div_iff₀ hlogb_pos]; exact hlog
  have hlog_c_le : Real.log ((b : ℝ) + s₁) ≤ Real.log ((b : ℝ) + 1) :=
    Real.log_le_log (by rw [← hc_real]; positivity)
      (by rcases isSign_iff.mp hs₁ with rfl | rfl <;> push_cast <;> linarith)
  have h1 := mul_le_mul_of_nonneg_right
    (hm_le.trans (div_le_div_of_nonneg_right hlog_c_le log_two_pos.le))
    (div_nonneg hlogg_pos.le hlogb_pos.le)
  have h2 : Real.log ((b : ℝ) + 1) / Real.log 2 * (Real.log g / Real.log b) =
      Real.log g * Real.log ((b : ℝ) + 1) / (Real.log 2 * Real.log b) := by ring
  exact ⟨hm_le, by linarith⟩

/-! ### Initial Parameter Bounds -/

/-- Every ordered ($l \le m$) sum-of-two-repdigits solution in base $g \ge 3$ satisfies
$n < 2.5 m \log g$. -/
theorem sum_n_lt_two_five_mul_log_g {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    (n : ℝ) < 2.5 * (m : ℝ) * Real.log g := by
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, hg2, hs₁, hs₂, _, hd₁', _, hd₂', _, hm, heq⟩
  have hlt_real : ((b : ℝ) + s₁) * (b : ℝ) ^ n < 2 * (g : ℝ) ^ m := by
    have hgm1 : 1 ≤ g ^ m := Nat.one_le_pow m g (by omega)
    have h1 := (repdigitVal_le_pow_sub_one hg2 hd₁' (m := l)).trans
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hlm) 1)
    have h2 := repdigitVal_le_pow_sub_one hg2 hd₂' (m := m)
    have hsum : ((repdigitVal g d₁ l + repdigitVal g d₂ m + 2 : ℕ) : ℤ) ≤ ((2 * g ^ m : ℕ) : ℤ) :=
      Nat.cast_le.mpr (by omega)
    rw [thabitWilliamsVal_def] at heq; push_cast at hsum heq
    exact_mod_cast (by rcases isSign_iff.mp hs₂ with rfl | rfl <;> linarith :
      ((b : ℤ) + s₁) * (b : ℤ) ^ n < 2 * (g : ℤ) ^ m)
  have hbs_pos := add_sign_pos_real hb hs₁
  have hlog := Real.log_lt_log (mul_pos hbs_pos (by positivity)) hlt_real
  rw [Real.log_mul hbs_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hmg_pos : 0 < (m : ℝ) * Real.log g :=
    mul_pos (Nat.cast_pos.mpr hm) (log_pos_of_two_le (by omega))
  by_cases h2 : b = 2 ∧ s₁ = -1
  · rcases h2 with ⟨rfl, rfl⟩; norm_num at hlog
    have hdiv := (lt_div_iff₀ log_two_pos).mpr
      (by linarith : (n : ℝ) * Real.log 2 < Real.log 2 + (m : ℝ) * Real.log g)
    have h1_lt : (1 : ℝ) < (m : ℝ) * Real.log g := by
      nlinarith only [(by exact_mod_cast hm : (1 : ℝ) ≤ m), log_gt_one_of_three_le hg]
    linarith [mul_lt_mul_of_pos_left inv_log_two_lt hmg_pos,
      show (Real.log 2 + (m : ℝ) * Real.log g) / Real.log 2 =
        1 + (m : ℝ) * Real.log g * (1 / Real.log 2) by field_simp [log_two_pos.ne']]
  · have hlog2_le : Real.log 2 ≤ Real.log ((b : ℝ) + s₁) := Real.log_le_log (by norm_num)
      (by exact_mod_cast (by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega : (2 : ℤ) ≤ b + s₁))
    have hinv_lt : 1 / Real.log (b : ℝ) < 1.5 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le log_two_pos (log_nat_ge_log_two hb)) inv_log_two_lt
    have hn_lt : (n : ℝ) < (m : ℝ) * Real.log g * (1 / Real.log b) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ (log_pos_of_two_le hb)]; linarith
    nlinarith only [hn_lt, mul_lt_mul_of_pos_left hinv_lt hmg_pos, hmg_pos]

/-- Every sum-of-two-repdigits solution satisfies
$m < 1.3 (n + 1.6) (\log b / \log g) + 1$. -/
theorem sum_m_lt_one_three_mul_log_ratio_add_one {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    (m : ℝ) < 1.3 * ((n : ℝ) + 1.6) * (Real.log b / Real.log g) + 1 := by
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, hg2, hs₁, hs₂, hd₁, _, hd₂, _, hl, hm, heq⟩
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le hg2
  by_cases hm1 : m = 1
  · subst hm1; push_cast
    linarith [show 0 < 1.3 * ((n : ℝ) + 1.6) * (Real.log b / Real.log g) by positivity]
  · have hZ : (g : ℤ) ^ (m - 1) < ((b : ℤ) + 1) * (b : ℤ) ^ n + 1 := by
      rw [thabitWilliamsVal_def] at heq
      have h1 : (g : ℤ) ^ (m - 1) ≤ (repdigitVal g d₂ m : ℤ) := by
        exact_mod_cast pow_pred_le_repdigitVal hg2 hd₂ hm
      have h2 : (1 : ℤ) ≤ (repdigitVal g d₁ l : ℤ) := by exact_mod_cast repdigitVal_pos hg2 hd₁ hl
      have hbs : ((b : ℤ) + s₁) * (b : ℤ) ^ n ≤ ((b : ℤ) + 1) * (b : ℤ) ^ n :=
        mul_le_mul_of_nonneg_right (by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega)
          (by positivity)
      rcases isSign_iff.mp hs₂ with rfl | rfl <;> linarith
    have hgm1_lt : (g : ℝ) ^ (m - 1) < (((b : ℝ) + 1) * (b : ℝ) ^ n) ^ (1.3 : ℝ) :=
      lt_trans (by exact_mod_cast hZ) (thabit_upper_lt_rpow hb)
    have hlog := Real.log_lt_log (by positivity) hgm1_lt
    rw [Real.log_pow, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hlog
    have hdiv := (lt_div_iff₀ hlogg_pos).mpr
      (by nlinarith only [hlog, log_add_one_lt_one_point_six_mul_log hb] :
        ((m : ℝ) - 1) * Real.log g < 1.3 * ((n : ℝ) + 1.6) * Real.log b)
    rw [mul_div_assoc] at hdiv; linarith

/-! ### Linear Forms in Logarithms -/

/-- First multiplicative linear form minus one
$\Lambda_1 = ((b + s_1) b^n (g - 1)) / (d_2 g^m) - 1$. -/
@[expose] noncomputable def sumLambda₁ (b g : ℕ) (s₁ : ℤ) (d₂ m n : ℕ) : ℝ :=
  ((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) / ((d₂ : ℝ) * (g : ℝ) ^ m) - 1

/-- Definitional unfolding of `sumLambda₁`. -/
theorem sumLambda₁_def (b g : ℕ) (s₁ : ℤ) (d₂ m n : ℕ) :
    sumLambda₁ b g s₁ d₂ m n =
      ((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) / ((d₂ : ℝ) * (g : ℝ) ^ m) - 1 := rfl

/-- Upper bound $|\Lambda_1| < g^{l + 2 - m}$ for every sum-of-two-repdigits solution. -/
theorem abs_sumLambda₁_lt {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    |sumLambda₁ b g s₁ d₂ m n| < (g : ℝ) ^ ((l : ℤ) + 2 - m) := by
  have hclear := sum_cleared_denom_eq hsol
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨_, hg2, _, hs₂, hd₁, hd₁', hd₂, hd₂', hl, _, _⟩
  have hgl_pos : (0 : ℤ) < (g : ℤ) ^ l := by positivity
  have habs_int : |((b : ℤ) + s₁) * (b : ℤ) ^ n * ((g : ℤ) - 1) - (d₂ : ℤ) * (g : ℤ) ^ m| <
      (g : ℤ) ^ (l + 2) := by
    have hgl_ge_g : (g : ℤ) ≤ (g : ℤ) ^ l := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ g) hl; rw [pow_one] at this; exact_mod_cast this
    have hg2Z : (2 : ℤ) ≤ g := by exact_mod_cast hg2
    have hg_mul : (g : ℤ) * (g : ℤ) ^ l ≤ (g : ℤ) ^ (l + 2) - 2 * (g : ℤ) ^ l := by
      nlinarith only [show (g : ℤ) ^ (l + 2) = (g : ℤ) ^ 2 * (g : ℤ) ^ l by ring,
        show (g : ℤ) + 2 ≤ (g : ℤ) ^ 2 by nlinarith only [hg2Z], hgl_pos]
    have hprod_le : (d₁ : ℤ) * (g : ℤ) ^ l ≤ ((g : ℤ) - 1) * (g : ℤ) ^ l :=
      mul_le_mul_of_nonneg_right (by omega) hgl_pos.le
    have hprod_ge : (g : ℤ) ^ l ≤ (d₁ : ℤ) * (g : ℤ) ^ l := by
      nlinarith only [(by omega : (1 : ℤ) ≤ d₁), hgl_pos]
    rw [hclear, abs_lt]
    rcases isSign_iff.mp hs₂ with rfl | rfl <;>
      exact ⟨by nlinarith only [hg_mul, hgl_ge_g, hprod_ge, (by omega : (d₁ : ℤ) ≤ g - 1),
          (by omega : (d₂ : ℤ) ≤ g - 1), hg2Z],
        by nlinarith only [hg_mul, hgl_ge_g, hprod_le, (by omega : (1 : ℤ) ≤ d₁),
          (by omega : (1 : ℤ) ≤ d₂), hg2Z]⟩
  have hgm_pos : (0 : ℝ) < (g : ℝ) ^ m := by positivity
  have hden_pos : (0 : ℝ) < (d₂ : ℝ) * (g : ℝ) ^ m := mul_pos (Nat.cast_pos.mpr hd₂) hgm_pos
  rw [show sumLambda₁ b g s₁ d₂ m n =
      (((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) - (d₂ : ℝ) * (g : ℝ) ^ m) /
        ((d₂ : ℝ) * (g : ℝ) ^ m) by rw [sumLambda₁_def]; field_simp [hden_pos.ne'],
    abs_div, abs_of_pos hden_pos]
  calc _ < (g : ℝ) ^ (l + 2) / ((d₂ : ℝ) * (g : ℝ) ^ m) :=
      div_lt_div_of_pos_right (by exact_mod_cast habs_int) hden_pos
    _ ≤ (g : ℝ) ^ (l + 2) / (g : ℝ) ^ m := div_le_div_of_nonneg_left (by positivity) hgm_pos
      (by nlinarith only [(by exact_mod_cast hd₂ : (1 : ℝ) ≤ d₂), hgm_pos])
    _ = (g : ℝ) ^ ((l : ℤ) + 2 - m) := by
      have hg_ne : (g : ℝ) ≠ 0 := by positivity
      rw [zpow_sub₀ hg_ne, zpow_add₀ hg_ne, zpow_natCast, zpow_natCast, zpow_ofNat, pow_add]

/-- Second multiplicative linear form minus one
$\Lambda_2 = ((d_1 + d_2 g^{m - l}) g^l) / ((g - 1) (b + s_1) b^n) - 1$. -/
@[expose] noncomputable def sumLambda₂ (b g : ℕ) (s₁ : ℤ) (d₁ d₂ l m n : ℕ) : ℝ :=
  ((d₁ : ℝ) + (d₂ : ℝ) * (g : ℝ) ^ (m - l)) * (g : ℝ) ^ l /
    (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) - 1

/-- Definitional unfolding of `sumLambda₂`. -/
theorem sumLambda₂_def (b g : ℕ) (s₁ : ℤ) (d₁ d₂ l m n : ℕ) :
    sumLambda₂ b g s₁ d₁ d₂ l m n =
      ((d₁ : ℝ) + (d₂ : ℝ) * (g : ℝ) ^ (m - l)) * (g : ℝ) ^ l /
        (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) - 1 := rfl

/-- Upper bound $|\Lambda_2| < b^{2 - n}$ for every ordered ($l \le m$) sum-of-two-repdigits
solution. -/
theorem abs_sumLambda₂_lt {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    |sumLambda₂ b g s₁ d₁ d₂ l m n| < (b : ℝ) ^ (2 - (n : ℤ)) := by
  have hclear := sum_cleared_denom_eq hsol
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, hg2, hs₁, hs₂, _, hd₁', _, hd₂', _, _, _⟩
  have hdiff_real : ((d₁ : ℝ) + (d₂ : ℝ) * (g : ℝ) ^ (m - l)) * (g : ℝ) ^ l -
      ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n =
      (s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) + (d₂ : ℝ)) := by
    have hmul : ((d₁ : ℤ) + (d₂ : ℤ) * (g : ℤ) ^ (m - l)) * (g : ℤ) ^ l =
        (d₁ : ℤ) * (g : ℤ) ^ l + (d₂ : ℤ) * (g : ℤ) ^ m := by
      rw [add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hlm]
    exact_mod_cast (by linarith : ((d₁ : ℤ) + (d₂ : ℤ) * (g : ℤ) ^ (m - l)) * (g : ℤ) ^ l -
      ((g : ℤ) - 1) * ((b : ℤ) + s₁) * (b : ℤ) ^ n =
      s₂ * ((g : ℤ) - 1) + ((d₁ : ℤ) + (d₂ : ℤ)))
  have hgm1_pos : (0 : ℝ) < (g : ℝ) - 1 := by linarith [two_le_cast_real hg2]
  have hbs_ge1 : (1 : ℝ) ≤ (b : ℝ) + s₁ := by exact_mod_cast add_sign_pos_int hb hs₁
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hden_pos : (0 : ℝ) < ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n := by positivity
  have hnum_le : |(s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) + (d₂ : ℝ))| ≤ 3 * ((g : ℝ) - 1) := by
    rw [abs_le]; rcases isSign_iff.mp hs₂ with rfl | rfl <;> push_cast <;>
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) d₁, Nat.cast_nonneg (α := ℝ) d₂],
        by linarith [(by exact_mod_cast (by omega : (d₁ : ℤ) ≤ g - 1) : (d₁ : ℝ) ≤ g - 1),
          (by exact_mod_cast (by omega : (d₂ : ℤ) ≤ g - 1) : (d₂ : ℝ) ≤ g - 1)]⟩
  rw [show sumLambda₂ b g s₁ d₁ d₂ l m n = ((s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) + (d₂ : ℝ))) /
      (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) by
        rw [sumLambda₂_def]; field_simp [hden_pos.ne']; linarith [hdiff_real],
    abs_div, abs_of_pos hden_pos]
  calc _ ≤ (3 * ((g : ℝ) - 1)) / (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) :=
      div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = 3 / (((b : ℝ) + s₁) * (b : ℝ) ^ n) := by
      rw [mul_assoc, mul_comm 3, mul_div_mul_left _ _ hgm1_pos.ne']
    _ ≤ 3 / (b : ℝ) ^ n :=
      div_le_div_of_nonneg_left (by norm_num) hbn_pos (by nlinarith only [hbs_ge1, hbn_pos])
    _ < (b : ℝ) ^ 2 / (b : ℝ) ^ n :=
      div_lt_div_of_pos_right (by nlinarith only [two_le_cast_real hb]) hbn_pos
    _ = (b : ℝ) ^ (2 - (n : ℤ)) := by rw [zpow_sub₀ (by positivity), zpow_ofNat, zpow_natCast]

/-! ### Vanishing Analysis for $\Lambda_1$ and Step 1 Matveev Bound -/

private lemma sumLambda₁_eq_zero_core {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (h0 : sumLambda₁ b g s₁ d₂ m n = 0) :
    d₁ = 2 ∧ d₂ = g - 1 ∧ l = 1 ∧ s₂ = 1 ∧ ((b : ℤ) + s₁).toNat * b ^ n = g ^ m := by
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, hg2, hs₁, hs₂, hd₁, _, hd₂, hd₂', hl, hm, heq⟩
  rw [sumLambda₁_def, sub_eq_zero] at h0
  have hmul_int : ((b : ℤ) + s₁) * (b : ℤ) ^ n * ((g : ℤ) - 1) = (d₂ : ℤ) * (g : ℤ) ^ m := by
    exact_mod_cast (div_eq_one_iff_eq (by positivity : (d₂ : ℝ) * (g : ℝ) ^ m ≠ 0)).mp h0
  set c := ((b : ℤ) + s₁).toNat
  have hc_cast : (c : ℤ) = (b : ℤ) + s₁ :=
    Int.toNat_of_nonneg (by linarith [add_sign_pos_int hb hs₁])
  have hmul_nat : c * b ^ n * (g - 1) = d₂ * g ^ m := Int.ofNat.inj <| by
    change ((c * b ^ n * (g - 1) : ℕ) : ℤ) = ((d₂ * g ^ m : ℕ) : ℤ)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one, hc_cast]
    exact hmul_int
  have hcop_g : Nat.Coprime (g - 1) (g ^ m) :=
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ g)] using
      (Nat.coprime_self_add_right (m := g - 1) (n := 1)).mpr (by simp) :
      Nat.Coprime (g - 1) g).pow_right m
  have hd2_eq : d₂ = g - 1 :=
    le_antisymm hd₂' (Nat.le_of_dvd hd₂ (hcop_g.dvd_of_dvd_mul_right ⟨c * b ^ n, by linarith⟩))
  have hcbn_eq : c * b ^ n = g ^ m :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < g - 1) (by rw [hmul_nat, hd2_eq, mul_comm])
  have hrep2_eq : repdigitVal g d₂ m = g ^ m - 1 :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < g - 1)
      (by rw [repdigitVal_mul_sub_one hg2, hd2_eq, mul_comm])
  have hrep1_eq : (repdigitVal g d₁ l : ℤ) = 1 + s₂ := by
    rw [thabitWilliamsVal_def, ← hc_cast, hrep2_eq,
      Nat.cast_sub (Nat.one_le_pow m g (by omega)), Nat.cast_pow, Nat.cast_one] at heq
    linarith [(by exact_mod_cast hcbn_eq : (c : ℤ) * (b : ℤ) ^ n = (g : ℤ) ^ m)]
  have hrep1_pos := repdigitVal_pos hg2 hd₁ hl
  have hs2_eq : s₂ = 1 := by rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  have hl_eq : l = 1 := by
    by_contra hne
    have hge := ((pow_one g).symm ▸ Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ l - 1)).trans
      (pow_pred_le_repdigitVal hg2 hd₁ hl); omega
  exact ⟨by have h2 : repdigitVal g d₁ l = 2 := by omega
            rwa [hl_eq, repdigitVal_one_right hg2] at h2, hd2_eq, hl_eq, hs2_eq, hcbn_eq⟩

/-- Structural analysis when $\Lambda_1 = 0$ in base $g \ge 3$: forces
$d_1 = 2$, $d_2 = g - 1$, $l = 1$, $s_2 = 1$, and either the parametric infinite family
`IsProp12OrderedException` or explicit logarithmic bounds on $m$ and $n$. -/
theorem sumLambda₁_eq_zero_analysis {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (h0 : sumLambda₁ b g s₁ d₂ m n = 0) :
    d₁ = 2 ∧ d₂ = g - 1 ∧ l = 1 ∧ s₂ = 1 ∧
      (IsProp12OrderedException b g s₁ s₂ d₁ d₂ l m n ∨
        ((m : ℝ) ≤ Real.log ((b : ℝ) + s₁) / Real.log 2 ∧
          (n : ℝ) ≤ Real.log g * Real.log ((b : ℝ) + 1) / (Real.log 2 * Real.log b))) := by
  obtain ⟨hd1, hd2, hl, hs2, hcbn⟩ := sumLambda₁_eq_zero_core hg hsol h0
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, hg2, hs₁, _, _, _, _, _, _, hm, _⟩
  refine ⟨hd1, hd2, hl, hs2, ?_⟩
  by_cases h2 : b = 2 ∧ s₁ = -1
  · left; rcases h2 with ⟨rfl, rfl⟩
    obtain ⟨k, hk2, hgk, hnk⟩ := pow_two_eq_pow_iff_exists_pow hg hm (by simpa using hcbn)
    rw [isProp12OrderedException_iff]; exact Or.inl ⟨rfl, rfl, hs2, k, hk2, hgk, hd1, hd2, hl, hnk⟩
  · right; exact mul_pow_eq_pow_bounds hb hg2 hs₁ h2 hcbn

/-- Uniqueness of solutions with $\Lambda_1 = 0$ in base $g \ge 3$ outside the exceptional base
$(b, s_1) = (2, -1)$. -/
theorem sumLambda₁_eq_zero_unique {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n d₁' d₂' l' m' n' : ℕ}
    (hg : 3 ≤ g) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hsol' : IsSumRepdigitSolution b g s₁ s₂ d₁' d₂' l' m' n')
    (h0 : sumLambda₁ b g s₁ d₂ m n = 0) (h0' : sumLambda₁ b g s₁ d₂' m' n' = 0)
    (hne : ¬ (b = 2 ∧ s₁ = -1)) :
    d₁ = d₁' ∧ d₂ = d₂' ∧ l = l' ∧ m = m' ∧ n = n' := by
  obtain ⟨hd1, hd2, hl, _, hcbn⟩ := sumLambda₁_eq_zero_core hg hsol h0
  obtain ⟨hd1', hd2', hl', _, hcbn'⟩ := sumLambda₁_eq_zero_core hg hsol' h0'
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, _, _, _, _, _, _, _, _⟩
  set c := ((b : ℤ) + s₁).toNat
  have hc2 : 2 ≤ c := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  set p := c.minFac; have hp : p.Prime := Nat.minFac_prime (by omega); have hpc := Nat.minFac_dvd c
  have hbfac : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦
    hp.not_dvd_one ((coprime_add_sign_nat hb hs₁).gcd_eq_one ▸ Nat.dvd_gcd hpc h)
  have hfac : ∀ {k r : ℕ}, c * b ^ r = g ^ k → c.factorization p = k * g.factorization p := by
    intro k r hEq; have h := congrArg (fun x : ℕ ↦ x.factorization p) hEq
    rw [Nat.factorization_mul (by omega) (pow_ne_zero r (by omega)),
      Nat.factorization_pow, Nat.factorization_pow] at h
    simpa [hbfac] using h
  have hfac1 := hfac hcbn; have hfac2 := hfac hcbn'
  have hgfac_pos : 0 < g.factorization p := by
    have := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpc
    rcases Nat.eq_zero_or_pos (g.factorization p) with h0g | hpos
    · rw [h0g, mul_zero] at hfac1; omega
    · exact hpos
  have hm_eq : m = m' := Nat.eq_of_mul_eq_mul_right hgfac_pos (hfac1.symm.trans hfac2)
  exact ⟨hd1.trans hd1'.symm, hd2.trans hd2'.symm, hl.trans hl'.symm, hm_eq,
    Nat.pow_right_injective hb <|
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) (by rw [hcbn, hm_eq, ← hcbn'])⟩

/-- Step 1 Matveev bound when $\Lambda_1 \ne 0$:
$m - l < 3.73 \cdot 10^{11} (1 + \log(2.5 m \log g)) \log b \log(\max(b, g))$. -/
theorem sum_m_sub_l_lt_of_sumLambda₁_ne_zero {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hΛ₁ : sumLambda₁ b g s₁ d₂ m n ≠ 0) :
    ((m - l : ℕ) : ℝ) <
      3.73e11 * (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) * Real.log b *
        Real.log (max (b : ℝ) g) := by
  have hn_lt := sum_n_lt_two_five_mul_log_g hg hlm hsol; have habs_lt := abs_sumLambda₁_lt hsol
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, _, _, _, hd₂, hd₂', _, hm, _⟩
  set c := ((b : ℤ) + s₁).toNat; have hc_pos : 1 ≤ c := by have := add_sign_pos_int hb hs₁; omega
  have hc_real : (c : ℝ) = (b : ℝ) + s₁ := cast_toNat_add_sign hb hs₁
  set num := c * (g - 1); have hnum_pos : 1 ≤ num := Nat.mul_pos hc_pos (by omega)
  let q₁ : ℚ := (b : ℚ); let q₂ : ℚ := (g : ℚ); let q₃ : ℚ := (num : ℚ) / (d₂ : ℚ)
  have hform_eq : (q₁ : ℝ) ^ (n : ℤ) * (q₂ : ℝ) ^ (-(m : ℤ)) * (q₃ : ℝ) ^ (1 : ℤ) - 1 =
      sumLambda₁ b g s₁ d₂ m n := by
    rw [sumLambda₁_def]; dsimp only [q₁, q₂, q₃, num]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one, hc_real,
      zpow_natCast, zpow_neg, zpow_natCast, zpow_one]
    field_simp [(Nat.cast_pos (α := ℝ)).mpr hd₂ |>.ne',
      (pow_pos ((Nat.cast_pos (α := ℝ)).mpr (by omega : 0 < g)) m).ne']
  set B : ℝ := 2.5 * (m : ℝ) * Real.log g; set M : ℝ := max (b : ℝ) g
  have hlogg_gt1 := log_gt_one_of_three_le hg; have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogM_gt1 : 1 < Real.log M := lt_trans (by norm_num) (log_max_gt (b := b) hg)
  have hlog_max_le : Real.log (max (num : ℝ) d₂) ≤ 2.6 * Real.log M := by
    rw [max_eq_left (by exact_mod_cast hd₂'.trans (Nat.le_mul_of_pos_left (g - 1) hc_pos) :
      (d₂ : ℝ) ≤ num)]
    have hnum_le : (num : ℝ) ≤ ((b : ℝ) + 1) * (g : ℝ) := by
      rw [show (num : ℝ) = (c : ℝ) * ((g - 1 : ℕ) : ℝ) by push_cast [num]; rfl]
      exact mul_le_mul (by rw [hc_real]; rcases isSign_iff.mp hs₁ with rfl | rfl <;> push_cast <;>
        linarith) (by rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]; linarith)
        (by positivity) (by positivity)
    have hlog := (Real.log_le_log (Nat.cast_pos.mpr hnum_pos) hnum_le).trans_eq
      (Real.log_mul (by positivity) (by positivity))
    linarith [log_add_one_lt_one_point_six_mul_log hb,
      Real.log_le_log (by positivity : (0 : ℝ) < b) (le_max_left (b : ℝ) g),
      Real.log_le_log (by positivity : (0 : ℝ) < g) (le_max_right (b : ℝ) g)]
  have hmat := log_abs_rat_three_gt (B := B) (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega)) (div_pos (Nat.cast_pos.mpr hnum_pos) (Nat.cast_pos.mpr hd₂))
    (hform_eq.symm ▸ hΛ₁)
    (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]; exact hn_lt.le)
    (by rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        dsimp only [B]; nlinarith only [hm_ge1, hlogg_gt1])
    (by norm_num; dsimp only [B]; nlinarith only [hm_ge1, hlogg_gt1])
    (absLogHeight₁_nat_le_log hb) (absLogHeight₁_nat_le_log (by omega : 2 ≤ g))
    (matveev_rat_div_A3 hnum_pos hd₂ hlog_max_le (by linarith))
  rw [hform_eq] at hmat
  have hlog_upper : Real.log |sumLambda₁ b g s₁ d₂ m n| <
      -(((m - l : ℕ) : ℝ) - 2) * Real.log g := by
    have h := Real.log_lt_log (abs_pos.mpr hΛ₁) habs_lt; rw [Real.log_zpow] at h
    rwa [show (((l : ℤ) + 2 - m : ℤ) : ℝ) = -(((m - l : ℕ) : ℝ) - 2) by
      push_cast [Nat.cast_sub hlm]; ring] at h
  set S : ℝ := (1 + Real.log B) * Real.log b * Real.log M
  have hS_gt : (0.6931 : ℝ) < S := base_S_gt hb hg hm
  have hsub2 : ((m - l : ℕ) : ℝ) - 2 < (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6) * S :=
    lt_of_mul_lt_mul_right (by have := lt_trans hmat hlog_upper; dsimp only [S]; linarith)
      (lt_trans zero_lt_one hlogg_gt1).le
  have hfinal : ((m - l : ℕ) : ℝ) < 3.73e11 * S := by
    linarith [mul_lt_mul_of_pos_right (by linarith [matveev_three_const_lt] :
      1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6 < 3.724e11) (lt_trans (by norm_num) hS_gt)]
  convert hfinal using 1; dsimp only [S, B, M]; ring

/-! ### Vanishing Analysis for $\Lambda_2$ -/

private lemma exists_common_root_of_prop_factorization {b g : ℕ} (hb : 2 ≤ b) (hg : 3 ≤ g)
    (hsame : ∀ p : ℕ, p.Prime → (p ∣ b ↔ p ∣ g))
    (hprop : ∀ p ∈ g.primeFactors, ∀ q ∈ g.primeFactors,
      b.factorization p * g.factorization q = b.factorization q * g.factorization p) :
    ∃ a γ δ : ℕ, 2 ≤ a ∧ 1 ≤ γ ∧ 1 ≤ δ ∧ b = a ^ γ ∧ g = a ^ δ := by
  have hb0 : b ≠ 0 := by omega
  have hg0 : g ≠ 0 := by omega
  have hpf_eq : b.primeFactors = g.primeFactors := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq, hb0, hg0, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, (hsame p hp).mp h⟩, fun ⟨hp, h⟩ ↦ ⟨hp, (hsame p hp).mpr h⟩⟩
  set p₀ := g.minFac; have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
  have hp₀_mem : p₀ ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, Nat.minFac_dvd g, hg0⟩
  have hx_pos := Nat.Prime.factorization_pos_of_dvd hp₀ hb0 ((hsame p₀ hp₀).mpr (Nat.minFac_dvd g))
  have hy_pos := Nat.Prime.factorization_pos_of_dvd hp₀ hg0 (Nat.minFac_dvd g)
  set D := (b.factorization p₀).gcd (g.factorization p₀)
  have hD_pos : 0 < D := Nat.gcd_pos_of_pos_left _ hx_pos
  set γ := b.factorization p₀ / D; set δ := g.factorization p₀ / D
  have hγ_pos : 1 ≤ γ := Nat.div_pos (Nat.gcd_le_left _ hx_pos) hD_pos
  have hδ_pos : 1 ≤ δ := Nat.div_pos (Nat.gcd_le_right _ hy_pos) hD_pos
  have hcop := Nat.coprime_div_gcd_div_gcd hD_pos
  have hγD := Nat.div_mul_cancel (Nat.gcd_dvd_left (b.factorization p₀) (g.factorization p₀))
  have hδD := Nat.div_mul_cancel (Nat.gcd_dvd_right (b.factorization p₀) (g.factorization p₀))
  have hratio : ∀ p ∈ g.primeFactors, g.factorization p = (g.factorization p / δ) * δ ∧
      b.factorization p = (g.factorization p / δ) * γ := fun p hp ↦ by
    have hcross : b.factorization p * δ = γ * g.factorization p :=
      Nat.eq_of_mul_eq_mul_right hD_pos <| by
        rw [mul_assoc, hδD, hprop p hp p₀ hp₀_mem, ← hγD]; ring
    have hg_eq := (Nat.div_mul_cancel
      (hcop.symm.dvd_of_dvd_mul_left ⟨b.factorization p, hcross.symm.trans (mul_comm _ _)⟩)).symm
    exact ⟨hg_eq, Nat.eq_of_mul_eq_mul_right hδ_pos <| by rw [hcross]; nth_rw 1 [hg_eq]; ring⟩
  set a : ℕ := ∏ p ∈ g.primeFactors, p ^ (g.factorization p / δ)
  have hg_eq : g = a ^ δ := by
    rw [← Nat.prod_factorization_pow_eq_self hg0, Finsupp.prod, Nat.support_factorization,
      ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [← pow_mul, ← (hratio p hp).1]
  have hb_eq : b = a ^ γ := by
    rw [← Nat.prod_factorization_pow_eq_self hb0, Finsupp.prod, Nat.support_factorization,
      hpf_eq, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [← pow_mul, ← (hratio p hp).2]
  have ha2 : 2 ≤ a := by
    by_contra h; push Not at h; interval_cases a
    · rw [zero_pow (by omega : δ ≠ 0)] at hg_eq; omega
    · rw [one_pow] at hg_eq; omega
  exact ⟨a, γ, δ, ha2, hγ_pos, hδ_pos, hb_eq, hg_eq⟩

private lemma sumLambda₂_eq_zero_same_base_prop_c {g d₁ d₂ l m n Q : ℕ} {s₁ : ℤ}
    (hg : 3 ≤ g) (hs₁ : IsSign s₁) (hd₂ : 1 ≤ d₂) (hsum : d₁ + d₂ = g - 1)
    (hlt : l < m) (hQg : Q * g ^ l = g ^ n) (hng : ¬ g ∣ Q)
    (hQR : Q * ((g : ℤ) + s₁).toNat = 1 + repdigitVal g d₂ (m - l)) :
    IsProp12OrderedException g g s₁ (-1) d₁ d₂ l m n := by
  have hg2 : 2 ≤ g := by omega
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hQg; exact (pow_ne_zero n (by omega : g ≠ 0)) hQg.symm
  have hl_le_n : l ≤ n := by
    by_contra h; push Not at h
    exact absurd ((Nat.pow_lt_pow_right (by omega : 1 < g) h).trans_le
      (hQg ▸ Nat.le_mul_of_pos_left (g ^ l) hQ_pos)) (lt_irrefl _)
  have hQ_eq : Q = g ^ (n - l) := Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < g) l)
    (by rw [hQg, ← pow_add, Nat.sub_add_cancel hl_le_n])
  have hnl_zero : n - l = 0 := by by_contra hne; exact hng (hQ_eq ▸ dvd_pow_self g hne)
  rw [hQ_eq, hnl_zero, pow_zero, one_mul] at hQR
  have hml1 : m - l = 1 := by
    by_contra hne; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m - l)
    have hrep_ge : g + 1 ≤ repdigitVal g d₂ (m - l) := by
      rw [hk, repdigitVal_succ hg2]
      have hpos := repdigitVal_pos hg2 hd₂ (by omega : 1 ≤ k + 1); nlinarith only [hpos, hd₂, hg]
    rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  rw [hml1, repdigitVal_one_right hg2] at hQR
  have hs1_eq : s₁ = -1 := by
    rcases isSign_iff.mp hs₁ with rfl | rfl
    · rfl
    · rw [show ((g : ℤ) + 1).toNat = g + 1 by omega] at hQR; omega
  rw [show ((g : ℤ) + s₁).toNat = g - 1 by rw [hs1_eq]; omega] at hQR
  rw [isProp12OrderedException_iff]
  exact Or.inr (Or.inr ⟨hg, rfl, hs1_eq, rfl, by omega, by omega, by omega, by omega⟩)

private lemma sumLambda₂_eq_zero_gt_exp_impossible {a γ δ d₁ d₂ l m n Q : ℕ} {s₁ : ℤ}
    (ha : 2 ≤ a) (hδ : 1 ≤ δ) (hδγ : δ < γ) (hs₁ : IsSign s₁)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hsum : d₁ + d₂ = a ^ δ - 1) (hlt : l < m)
    (hQg : Q * (a ^ δ) ^ l = (a ^ γ) ^ n) (hng : ¬ a ^ δ ∣ Q)
    (hmain : Q * ((a ^ γ : ℤ) + s₁).toNat * (a ^ δ - 1) = d₁ + d₂ * (a ^ δ) ^ (m - l)) :
    False := by
  set b := a ^ γ; set g := a ^ δ; set c := ((b : ℤ) + s₁).toNat
  change Q * g ^ l = b ^ n at hQg; change ¬ g ∣ Q at hng
  change Q * c * (g - 1) = d₁ + d₂ * g ^ (m - l) at hmain
  have hg2 : 2 ≤ g :=
    (by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) hδ)
  have hbg_mul : b = a ^ (γ - δ) * g := by
    dsimp only [b, g]; rw [← pow_add, Nat.sub_add_cancel hδγ.le]
  have h2g_le_b : 2 * g ≤ b := by
    rw [hbg_mul]; exact Nat.mul_le_mul_right g
      ((by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hQg; exact (pow_ne_zero n (by omega : b ≠ 0)) hQg.symm
  have hδl_le : δ * l ≤ γ * n := (Nat.pow_le_pow_iff_right (by omega : 1 < a)).mp <| by
    have h1 := Nat.le_mul_of_pos_left (g ^ l) hQ_pos
    rw [hQg] at h1; dsimp only [b, g] at h1; rwa [← pow_mul, ← pow_mul] at h1
  set e := γ * n - δ * l
  have hQ_eq : Q = a ^ e := Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < a) (δ * l)) <| by
    rw [← pow_add, Nat.sub_add_cancel hδl_le]; simpa [b, g, ← pow_mul] using hQg
  have he_lt : e < δ := by by_contra hge; push Not at hge; exact hng (hQ_eq ▸ Nat.pow_dvd_pow a hge)
  set M := a ^ (δ - e)
  have hQM : Q * M = g := by
    rw [hQ_eq]; dsimp only [M, g]; rw [← pow_add, Nat.add_sub_cancel' he_lt.le]
  have hc_cast : (c : ℤ) = (b : ℤ) + s₁ :=
    Int.toNat_of_nonneg (by linarith [add_sign_pos_int (by omega : 2 ≤ b) hs₁])
  by_cases hml1 : m - l = 1
  · rw [hml1, pow_one] at hmain
    have hQc_ge : 2 * g - 1 ≤ Q * c :=
      (by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega : 2 * g - 1 ≤ c).trans
        (Nat.le_mul_of_pos_left c hQ_pos)
    have h1 : (g : ℤ) - 1 < (Q : ℤ) * (c : ℤ) := by
      have h : ((g - 1 : ℕ) : ℤ) < ((Q * c : ℕ) : ℤ) := Nat.cast_lt.mpr (by omega)
      rwa [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one, Nat.cast_mul] at h
    have h3 : ((Q * c * (g - 1) : ℕ) : ℤ) = ((d₁ + d₂ * g : ℕ) : ℤ) := by exact_mod_cast hmain
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one] at h3
    nlinarith only [h1, h3, (by omega : (d₁ : ℤ) + (d₂ : ℤ) = (g : ℤ) - 1),
      (by omega : (d₂ : ℤ) ≤ (g : ℤ) - 2), (by omega : (2 : ℤ) ≤ g)]
  · obtain ⟨z, hz⟩ : Q ∣ d₁ := (Nat.dvd_add_left (dvd_mul_of_dvd_right
      (dvd_trans ⟨M, hQM.symm⟩ (dvd_pow_self g (by omega : m - l ≠ 0))) d₂)).mp
      (hmain ▸ ⟨c * (g - 1), by ring⟩)
    have hz_pos : 1 ≤ z := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hz; omega
    have hz_le : z ≤ g - 2 := by have := Nat.le_mul_of_pos_left z hQ_pos; omega
    have hdivQ_int : ((b : ℤ) + s₁) * ((g : ℤ) - 1) =
        (z : ℤ) + (d₂ : ℤ) * (M : ℤ) * (g : ℤ) ^ (m - l - 1) := by
      have hdivQ : c * (g - 1) = z + d₂ * M * g ^ (m - l - 1) :=
        Nat.eq_of_mul_eq_mul_left hQ_pos <| by
          calc Q * (c * (g - 1)) = Q * z + d₂ * (g * g ^ (m - l - 1)) := by
                rw [← mul_assoc, hmain, hz, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m - l)]
            _ = Q * (z + d₂ * M * g ^ (m - l - 1)) := by rw [← hQM]; ring
      have hZ := congrArg (Nat.cast (R := ℤ)) hdivQ
      rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one, hc_cast, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hZ
    have hb_split : (b : ℤ) = (a ^ (γ - δ) : ℤ) * (g : ℤ) := by exact_mod_cast hbg_mul
    have hg_dvd_zs : (g : ℤ) ∣ (z : ℤ) + s₁ := by
      obtain ⟨v, hv⟩ := dvd_pow_self (g : ℤ) (by omega : m - l - 1 ≠ 0)
      exact ⟨(a ^ (γ - δ) : ℤ) * ((g : ℤ) - 1) + s₁ - (d₂ : ℤ) * (M : ℤ) * v, by
        rw [hb_split, hv] at hdivQ_int; linarith⟩
    have hs1_neg : s₁ = -1 := by
      rcases isSign_iff.mp hs₁ with rfl | rfl
      · rfl
      · have := Int.le_of_dvd (by omega : (0 : ℤ) < (z : ℤ) + 1) hg_dvd_zs; omega
    have hz_one : z = 1 := by
      rw [hs1_neg] at hg_dvd_zs
      have := Int.eq_zero_of_abs_lt_dvd hg_dvd_zs (abs_lt.mpr ⟨by omega, by omega⟩); omega
    rw [hs1_neg, hz_one, Nat.cast_one] at hdivQ_int
    have hdiv_g : (b : ℤ) - (a ^ (γ - δ) : ℤ) - 1 = (d₂ : ℤ) * (M : ℤ) * (g : ℤ) ^ (m - l - 2) :=
      mul_right_cancel₀ (b := (g : ℤ)) (by omega) <| by
        have hpow2 : (g : ℤ) ^ (m - l - 1) = (g : ℤ) * (g : ℤ) ^ (m - l - 2) := by
          rw [← pow_succ', show m - l - 2 + 1 = m - l - 1 by omega]
        linear_combination (sub_mul (b : ℤ) (a ^ (γ - δ) : ℤ) g) + hdivQ_int +
          ((d₂ : ℤ) * (M : ℤ)) * hpow2 + hb_split
    have ha_dvd_one : (a : ℤ) ∣ 1 := by
      have hab : (a : ℤ) ∣ (b : ℤ) := by exact_mod_cast dvd_pow_self a (by omega : γ ≠ 0)
      have h1 := dvd_sub (dvd_sub hab
        (by exact_mod_cast dvd_pow_self a (by omega : γ - δ ≠ 0) : (a : ℤ) ∣ a ^ (γ - δ)))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (by exact_mod_cast dvd_pow_self a (by omega : δ - e ≠ 0) : (a : ℤ) ∣ M) d₂)
          ((g : ℤ) ^ (m - l - 2)))
      rwa [show (b : ℤ) - (a ^ (γ - δ) : ℤ) - (d₂ : ℤ) * (M : ℤ) * (g : ℤ) ^ (m - l - 2) = 1
        by linarith] at h1
    have := Int.le_of_dvd zero_lt_one ha_dvd_one; omega

private lemma cramer_factorization {b g l n Q : ℕ} (hg : 3 ≤ g) (hQ : 1 ≤ Q)
    (hQg : Q * g ^ l = b ^ n) (p q : ℕ) :
    (n : ℝ) * |(b.factorization p : ℝ) * (g.factorization q : ℝ) -
        (b.factorization q : ℝ) * (g.factorization p : ℝ)| =
      |(Q.factorization p : ℝ) * (g.factorization q : ℝ) -
        (Q.factorization q : ℝ) * (g.factorization p : ℝ)| := by
  have hlin : ∀ r : ℕ, (Q.factorization r : ℤ) =
      (n : ℤ) * (b.factorization r : ℤ) - (l : ℤ) * (g.factorization r : ℤ) := fun r ↦ by
    have h := congrArg (fun x : ℕ ↦ x.factorization r) hQg
    rw [Nat.factorization_mul (by omega) (pow_ne_zero l (by omega)), Nat.factorization_pow,
      Nat.factorization_pow] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    omega
  simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using congrArg (fun x : ℤ ↦ |(x : ℝ)|)
    (by rw [hlin p, hlin q]; ring : (n : ℤ) * ((b.factorization p : ℤ) * (g.factorization q : ℤ) -
      (b.factorization q : ℤ) * (g.factorization p : ℤ)) =
      (Q.factorization p : ℤ) * (g.factorization q : ℤ) -
      (Q.factorization q : ℤ) * (g.factorization p : ℤ))

private lemma sumLambda₂_eq_zero_indep_factorization_bound {b g d₁ d₂ l m n Q c : ℕ}
    (hb : 2 ≤ b) (hg : 3 ≤ g) (hd₁ : 1 ≤ d₁) (hd₁_lt : d₁ < g)
    (hQ_pos : 1 ≤ Q) (hQg : Q * g ^ l = b ^ n) (hQ_lt : Q < g ^ (m - l))
    (hmain : Q * c * (g - 1) = d₁ + d₂ * g ^ (m - l))
    (hsame : ∀ p : ℕ, p.Prime → (p ∣ b ↔ p ∣ g))
    (hindep : ∃ p₁ ∈ g.primeFactors, ∃ p₂ ∈ g.primeFactors,
      b.factorization p₁ * g.factorization p₂ ≠ b.factorization p₂ * g.factorization p₁) :
    (n : ℝ) < (2 / (Real.log 2) ^ 3) * Real.log b * (Real.log g) ^ 2 := by
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le (by omega : 2 ≤ g)
  have hmin_dvd : ∀ p ∈ g.primeFactors,
      p ^ (min (Q.factorization p) ((m - l) * g.factorization p)) ∣ d₁ := fun p _ ↦
    (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow p (min_le_right _ _))
      (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd g p) (m - l))) d₂)).mp
      (hmain ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans
        (Nat.pow_dvd_pow p (min_le_left _ _)) (Nat.ordProj_dvd Q p)) c) (g - 1))
  have hkp_lt_ml : ∀ p ∈ g.primeFactors,
      (Q.factorization p : ℝ) < ((m - l : ℕ) : ℝ) * (Real.log g / Real.log 2) := fun p hp ↦ by
    have h := exp_lt_log_div_of_pow_dvd_lt (Nat.prime_of_mem_primeFactors hp) hQ_pos
      (Nat.ordProj_dvd Q p) hQ_lt
    rwa [Nat.cast_pow, Real.log_pow, mul_div_assoc] at h
  have hsq_le : 2 * (Real.log g / Real.log 2) ^ 2 ≤
      (2 / (Real.log 2) ^ 3) * Real.log b * (Real.log g) ^ 2 := by
    rw [show (2 / (Real.log 2) ^ 3) * Real.log b * (Real.log g) ^ 2 =
      2 * (Real.log g / Real.log 2) ^ 2 * (Real.log b / Real.log 2) by field_simp [log_two_pos.ne']]
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_div log_two_pos).mpr (log_nat_ge_log_two hb))
  by_cases hcase : ∀ p ∈ g.primeFactors, Q.factorization p < (m - l) * g.factorization p
  · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hindep
    have hprod_lt : ∀ p ∈ g.primeFactors, ∀ q ∈ g.primeFactors,
        (Q.factorization p : ℝ) * (g.factorization q : ℝ) < (Real.log g / Real.log 2) ^ 2 :=
      fun p hp q hq ↦ by
        have hmin := hmin_dvd p hp; rw [min_eq_left (hcase p hp).le] at hmin
        rw [sq, mul_comm]; exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
          (exp_le_log_div_of_pow_dvd (Nat.prime_of_mem_primeFactors hq) (by omega)
            (Nat.ordProj_dvd g q) le_rfl)
          (exp_lt_log_div_of_pow_dvd_lt (Nat.prime_of_mem_primeFactors hp) hd₁ hmin hd₁_lt)
          (Nat.cast_nonneg _) (div_pos hlogg_pos log_two_pos)
    have hle := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) (one_le_abs_det hne)).trans_eq
      (cramer_factorization hg hQ_pos hQg p₁ p₂)
    have hn_lt := hle.trans_lt (abs_sub_lt_of_nonneg (by positivity) (by positivity)
      (hprod_lt p₁ hp₁ p₂ hp₂) (hprod_lt p₂ hp₂ p₁ hp₁))
    linarith [pow_pos (div_pos hlogg_pos log_two_pos) 2]
  · push Not at hcase; obtain ⟨p₀, hp₀, hr_le⟩ := hcase
    have hp₀_p := Nat.prime_of_mem_primeFactors hp₀
    have hα₀ : 1 ≤ g.factorization p₀ :=
      Nat.Prime.factorization_pos_of_dvd hp₀_p (by omega) (Nat.dvd_of_mem_primeFactors hp₀)
    have hβ₀ : 1 ≤ b.factorization p₀ := Nat.Prime.factorization_pos_of_dvd hp₀_p (by omega)
      ((hsame p₀ hp₀_p).mpr (Nat.dvd_of_mem_primeFactors hp₀))
    have hmlα_lt : ((m - l : ℕ) : ℝ) * (g.factorization p₀ : ℝ) < Real.log g / Real.log 2 := by
      have hmin := hmin_dvd p₀ hp₀; rw [min_eq_right hr_le] at hmin
      simpa [Nat.cast_mul] using exp_lt_log_div_of_pow_dvd_lt hp₀_p hd₁ hmin hd₁_lt
    have hml_lt : ((m - l : ℕ) : ℝ) < Real.log g / Real.log 2 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hα₀)) hmlα_lt
    obtain ⟨q, hq, hne_q⟩ : ∃ q ∈ g.primeFactors,
        b.factorization p₀ * g.factorization q ≠ b.factorization q * g.factorization p₀ := by
      by_contra hall; push Not at hall; obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hindep
      apply hne; apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hα₀ hβ₀)
      have h1 := hall p₁ hp₁; have h2 := hall p₂ hp₂
      zify at h1 h2 ⊢; linear_combination
        (b.factorization p₀ * g.factorization p₂ : ℤ) * h1.symm +
        (b.factorization p₀ * g.factorization p₁ : ℤ) * h2
    set ΔR : ℝ := |(b.factorization p₀ : ℝ) * (g.factorization q : ℝ) -
      (b.factorization q : ℝ) * (g.factorization p₀ : ℝ)|
    have hΔ_ge1 : (1 : ℝ) ≤ ΔR := one_le_abs_det hne_q
    have hΔ_pos : 0 < ΔR := lt_of_lt_of_le zero_lt_one hΔ_ge1
    set Bnd : ℝ := (2 / (Real.log 2) ^ 3) * Real.log b * (Real.log g) ^ 2
    have hBnd_pos : 0 < Bnd := mul_pos
      (mul_pos (div_pos (by norm_num) (pow_pos log_two_pos 3)) hlogb_pos) (pow_pos hlogg_pos 2)
    have hterm2_lt : (Q.factorization q : ℝ) * (g.factorization p₀ : ℝ) < Bnd * ΔR := by
      have hsq_pos : 0 < (Real.log g / Real.log 2) ^ 2 := pow_pos (div_pos hlogg_pos log_two_pos) 2
      rw [sq] at hsq_le hsq_pos
      refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right hBnd_pos.le hΔ_ge1)
      dsimp only [Bnd]; linarith [mul_lt_mul_of_pos_right (hkp_lt_ml q hq) (Nat.cast_pos.mpr hα₀),
        mul_lt_mul_of_pos_right hmlα_lt (div_pos hlogg_pos log_two_pos)]
    have hterm1_lt : (Q.factorization p₀ : ℝ) * (g.factorization q : ℝ) < Bnd * ΔR := by
      by_cases hsplit : g.factorization q ≤ 2 * g.factorization p₀ * b.factorization q
      · have hβq_pos : 0 < b.factorization q :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) (by omega)
            ((hsame q (Nat.prime_of_mem_primeFactors hq)).mpr (Nat.dvd_of_mem_primeFactors hq))
        have h1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast hsplit :
            (g.factorization q : ℝ) ≤ 2 * (g.factorization p₀ : ℝ) * (b.factorization q : ℝ))
          (Nat.cast_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (hkp_lt_ml p₀ hp₀) (by positivity))
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith : 2 * (((m - l : ℕ) : ℝ) * (g.factorization p₀ : ℝ)) ≤
              2 * (Real.log g / Real.log 2))
            (exp_le_log_div_of_pow_dvd (Nat.prime_of_mem_primeFactors hq) (by omega)
              (Nat.ordProj_dvd b q) le_rfl)
            (Nat.cast_nonneg _) (by positivity)) (div_pos hlogg_pos log_two_pos).le
        have hrew : 2 * (Real.log g / Real.log 2) * (Real.log b / Real.log 2) *
            (Real.log g / Real.log 2) = Bnd := by dsimp only [Bnd]; field_simp [log_two_pos.ne']
        exact lt_of_lt_of_le (by linarith) (le_mul_of_one_le_right hBnd_pos.le hΔ_ge1)
      · push Not at hsplit
        have hαq_lt_2Δ : (g.factorization q : ℝ) < 2 * ΔR := by
          have h1 := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (g.factorization q))
            (by exact_mod_cast hβ₀ : (1 : ℝ) ≤ b.factorization p₀)
          have h2 : (b.factorization p₀ : ℝ) * (g.factorization q : ℝ) -
              (b.factorization q : ℝ) * (g.factorization p₀ : ℝ) ≤ ΔR := le_abs_self _
          have h3 : 2 * (g.factorization p₀ : ℝ) * (b.factorization q : ℝ) <
              (g.factorization q : ℝ) := by exact_mod_cast hsplit
          linarith
        have hkp₀_sq : (Q.factorization p₀ : ℝ) < (Real.log g / Real.log 2) ^ 2 := by
          rw [sq]; exact (hkp_lt_ml p₀ hp₀).trans
            (mul_lt_mul_of_pos_right hml_lt (div_pos hlogg_pos log_two_pos))
        have h1 := mul_le_mul_of_nonneg_left hαq_lt_2Δ.le
          (Nat.cast_nonneg (α := ℝ) (Q.factorization p₀))
        have h2 := mul_lt_mul_of_pos_right
          (by linarith : 2 * (Q.factorization p₀ : ℝ) < 2 * (Real.log g / Real.log 2) ^ 2) hΔ_pos
        exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right hsq_le hΔ_pos.le)
    refine lt_of_mul_lt_mul_right ?_ hΔ_pos.le
    rw [cramer_factorization hg hQ_pos hQg p₀ q]
    exact abs_sub_lt_of_nonneg (by positivity) (by positivity) hterm1_lt hterm2_lt

private lemma sumLambda₂_eq_zero_core {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (h0 : sumLambda₂ b g s₁ d₁ d₂ l m n = 0) :
    s₂ = -1 ∧ d₁ + d₂ = g - 1 ∧
      ((b : ℤ) + s₁) * (b : ℤ) ^ n = (g : ℤ) ^ l * (1 + (repdigitVal g d₂ (m - l) : ℤ)) := by
  have hclear := sum_cleared_denom_eq hsol
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, hg2, hs₁, hs₂, _, _, _, _, _, _, _⟩
  rw [sumLambda₂_def, sub_eq_zero] at h0
  have hgm1_pos : (0 : ℝ) < (g : ℝ) - 1 := by linarith [two_le_cast_real hg2]
  have hbs_pos := add_sign_pos_real hb hs₁
  have hnum_int : ((d₁ : ℤ) + (d₂ : ℤ) * (g : ℤ) ^ (m - l)) * (g : ℤ) ^ l =
      ((g : ℤ) - 1) * ((b : ℤ) + s₁) * (b : ℤ) ^ n := by
    exact_mod_cast (div_eq_one_iff_eq (by positivity :
      ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n ≠ 0)).mp h0
  have hexpand : (d₁ : ℤ) * (g : ℤ) ^ l + (d₂ : ℤ) * (g : ℤ) ^ m =
      ((b : ℤ) + s₁) * (b : ℤ) ^ n * ((g : ℤ) - 1) := by
    have hpow : (g : ℤ) ^ (m - l) * (g : ℤ) ^ l = (g : ℤ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hlm]
    linear_combination hnum_int - (d₂ : ℤ) * hpow
  have hsum_eq : -s₂ * ((g : ℤ) - 1) = (d₁ : ℤ) + (d₂ : ℤ) := by linarith
  have hs2_eq : s₂ = -1 := by rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  have hdsum : d₁ + d₂ = g - 1 := by rw [hs2_eq] at hsum_eq; omega
  have hrep_eq : ((b : ℤ) + s₁) * (b : ℤ) ^ n =
      (g : ℤ) ^ l * (1 + (repdigitVal g d₂ (m - l) : ℤ)) :=
    mul_right_cancel₀ (b := (g : ℤ) - 1) (by omega) <| by
      have hd_cast : (d₁ : ℤ) + (d₂ : ℤ) = (g : ℤ) - 1 := by omega
      linear_combination -hnum_int + (g : ℤ) ^ l * hd_cast -
        (g : ℤ) ^ l * intCast_repdigitVal_mul_sub_one (d := d₂) (m := m - l) hg2
  exact ⟨hs2_eq, hdsum, hrep_eq⟩

private lemma sumLambda₂_eq_zero_diff_prime {b g l m n c R : ℕ} {S : ℝ}
    (hb : 2 ≤ b) (hg : 3 ≤ g) (hc_pos : 1 ≤ c) (hc_le : c ≤ b + 1)
    (hR_pos : 1 ≤ R) (hR_lt : R < g ^ (m - l)) (hnat_eq : c * b ^ n = g ^ l * R)
    (hS_gt : (0.6931 : ℝ) < S) (hstep1_S : ((m - l : ℕ) : ℝ) < 3.73e11 * S)
    (hdiff : (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ g) ∨ (∃ p : ℕ, p.Prime ∧ p ∣ g ∧ ¬ p ∣ b)) :
    (n : ℝ) < 5.39e11 * S * Real.log g := by
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le (by omega : 2 ≤ g)
  have hS_pos : 0 < S := lt_trans (by norm_num) hS_gt
  rcases hdiff with ⟨p, hp, hpb, hng⟩ | ⟨p, hp, hpg, hnb⟩
  · have hn_lt : (n : ℝ) < ((m - l : ℕ) : ℝ) * (Real.log g / Real.log 2) := by
      have h := exp_lt_log_div_of_pow_dvd_lt hp hR_pos
        ((((hp.coprime_iff_not_dvd.mpr hng).pow_left n).pow_right l).dvd_of_dvd_mul_left
          (hnat_eq ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpb n) c)) hR_lt
      rwa [Nat.cast_pow, Real.log_pow, mul_div_assoc] at h
    have hcoef : 3.73e11 / Real.log 2 < 5.39e11 := by
      rw [div_lt_iff₀ log_two_pos]; linarith [log_two_gt]
    have h1 := hn_lt.trans (mul_lt_mul_of_pos_right hstep1_S (div_pos hlogg_pos log_two_pos))
    linarith [mul_lt_mul_of_pos_right hcoef (mul_pos hS_pos hlogg_pos),
      show (3.73e11 * S) * (Real.log g / Real.log 2) = (3.73e11 / Real.log 2) * (S * Real.log g)
        by ring]
  · have hl_lt : (l : ℝ) < (1.6 / Real.log 2) * Real.log b := by
      have h1 := exp_le_log_div_of_pow_dvd hp hc_pos
        ((((hp.coprime_iff_not_dvd.mpr hnb).pow_left l).pow_right n).dvd_of_dvd_mul_right
          (hnat_eq.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpg l) R)) hc_le
      rw [Nat.cast_add, Nat.cast_one] at h1
      have h2 := h1.trans_lt
        (div_lt_div_of_pos_right (log_add_one_lt_one_point_six_mul_log hb) log_two_pos)
      rwa [mul_div_right_comm] at h2
    have hn_lt : (n : ℝ) <
        (l : ℝ) * (Real.log g / Real.log b) + ((m - l : ℕ) : ℝ) * (Real.log g / Real.log b) := by
      have hbn : (b : ℝ) ^ n < (g : ℝ) ^ (l + (m - l)) := by
        exact_mod_cast (Nat.le_mul_of_pos_left (b ^ n) hc_pos).trans_lt <| hnat_eq.symm ▸
          (Nat.mul_lt_mul_of_pos_left hR_lt (pow_pos (by omega : 0 < g) l)).trans_eq
            (pow_add g l (m - l)).symm
      have hlog := Real.log_lt_log (by positivity) hbn
      rw [Real.log_pow, Real.log_pow, Nat.cast_add] at hlog
      rw [← add_mul, ← mul_div_assoc, lt_div_iff₀ hlogb_pos]; exact hlog
    have hterm1 : (l : ℝ) * (Real.log g / Real.log b) < (1.6 / 0.6931) * Real.log g := by
      have h1 := mul_lt_mul_of_pos_right hl_lt (div_pos hlogg_pos hlogb_pos)
      rw [show (1.6 / Real.log 2) * Real.log b * (Real.log g / Real.log b) =
        (1.6 / Real.log 2) * Real.log g by field_simp [hlogb_pos.ne']] at h1
      exact h1.trans (mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_left (by norm_num) (by norm_num) log_two_gt) hlogg_pos)
    have hterm2 : ((m - l : ℕ) : ℝ) * (Real.log g / Real.log b) <
        (3.73e11 / 0.6931) * S * Real.log g := by
      have h1 := (mul_lt_mul_of_pos_right hstep1_S (div_pos hlogg_pos hlogb_pos)).trans
        (mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hlogg_pos (by norm_num) (log_b_gt hb))
          (by positivity))
      linarith [show 3.73e11 * S * (Real.log g / 0.6931) = (3.73e11 / 0.6931) * S * Real.log g
        by ring]
    linarith [mul_lt_mul_of_pos_right
      (by linarith : (1.6 / 0.6931 : ℝ) + (3.73e11 / 0.6931) * S < 5.39e11 * S) hlogg_pos]

/-- Analysis when $\Lambda_2 = 0$ and $\Lambda_1 \ne 0$ for an ordered ($l \le m$)
sum-of-two-repdigits solution in base $g \ge 3$: forces $s_2 = -1$ and $d_1 + d_2 = g - 1$, and
either the solution belongs to `IsSumOrderedException` (`IsProp12OrderedException` or the
common-root subbase family `IsMulDepSubbaseException`) or $n$ satisfies
$n < 5.39 \cdot 10^{11} (1 + \log(2.5 m \log g)) \log b \log g \log(\max(b, g))$. -/
theorem sumLambda₂_eq_zero_analysis {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hΛ₁ : sumLambda₁ b g s₁ d₂ m n ≠ 0) (h0 : sumLambda₂ b g s₁ d₁ d₂ l m n = 0) :
    s₂ = -1 ∧ d₁ + d₂ = g - 1 ∧
      (IsSumOrderedException b g s₁ s₂ d₁ d₂ l m n ∨
        (n : ℝ) <
          5.39e11 * (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) * Real.log b * Real.log g *
            Real.log (max (b : ℝ) g)) := by
  obtain ⟨hs2_eq, hdsum, hrep_eq_int⟩ := sumLambda₂_eq_zero_core hlm hsol h0
  have hstep1 := sum_m_sub_l_lt_of_sumLambda₁_ne_zero hg hlm hsol hΛ₁
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, hg2, hs₁, _, hd₁, _, hd₂, _, _, hm, _⟩
  set c := ((b : ℤ) + s₁).toNat; set R := 1 + repdigitVal g d₂ (m - l)
  have hc_pos : 1 ≤ c := by have := add_sign_pos_int hb hs₁; omega
  have hc_le : c ≤ b + 1 := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  have hnat_eq : c * b ^ n = g ^ l * R := Int.ofNat.inj <| by
    change ((c * b ^ n : ℕ) : ℤ) = ((g ^ l * R : ℕ) : ℤ)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, c, R,
      Int.toNat_of_nonneg (by linarith [add_sign_pos_int hb hs₁] : (0 : ℤ) ≤ (b : ℤ) + s₁)]
    exact hrep_eq_int
  set B : ℝ := 2.5 * (m : ℝ) * Real.log g; set M : ℝ := max (b : ℝ) g
  set S : ℝ := (1 + Real.log B) * Real.log b * Real.log M
  have hS_gt : (0.6931 : ℝ) < S := base_S_gt hb hg hm
  have hS_pos : 0 < S := lt_trans (by norm_num) hS_gt
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le hg2
  refine ⟨hs2_eq, hdsum, ?_⟩
  rw [show 5.39e11 * (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) * Real.log b * Real.log g *
      Real.log (max (b : ℝ) g) = 5.39e11 * S * Real.log g by dsimp only [S, B, M]; ring]
  by_cases hml_eq : m = l
  · subst hml_eq
    have hcbn : c * b ^ n = g ^ m := by simpa [R] using hnat_eq
    by_cases h2 : b = 2 ∧ s₁ = -1
    · left; rcases h2 with ⟨rfl, rfl⟩
      obtain ⟨k, hk2, hgk, hnk⟩ := pow_two_eq_pow_iff_exists_pow hg hm (by simpa [c] using hcbn)
      rw [isSumOrderedException_iff, isProp12OrderedException_iff]
      exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, hs2_eq, k, hk2, hgk, hdsum, rfl, hnk⟩))
    · right
      have h1 := lt_of_le_of_lt (mul_pow_eq_pow_bounds hb hg2 hs₁ h2 hcbn).2 <|
        div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left (log_add_one_lt_one_point_six_mul_log hb) hlogg_pos)
          (mul_pos log_two_pos hlogb_pos)
      rw [show Real.log g * (1.6 * Real.log b) / (Real.log 2 * Real.log b) =
        (1.6 / Real.log 2) * Real.log g by field_simp [log_two_pos.ne', hlogb_pos.ne']] at h1
      exact h1.trans (mul_lt_mul_of_pos_right
        ((by rw [div_lt_iff₀ log_two_pos]; linarith [log_two_gt] : 1.6 / Real.log 2 < 2.4).trans
          (by linarith)) hlogg_pos)
  · have hlt : l < m := lt_of_le_of_ne hlm (Ne.symm hml_eq)
    have hpow_ge_g : g ≤ g ^ (m - l) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ g) (by omega : 1 ≤ m - l)
    have hR_lt : R < g ^ (m - l) := by
      have hmul_le : repdigitVal g d₂ (m - l) * (g - 1) ≤ (g ^ (m - l) - 2) * (g - 1) := by
        rw [repdigitVal_mul_sub_one hg2]
        refine (Nat.mul_le_mul_right _ (by omega : d₂ ≤ g - 2)).trans ?_
        zify [(by omega : 1 ≤ g), (by omega : 2 ≤ g), (by omega : 2 ≤ g ^ (m - l)),
          (by omega : 1 ≤ g ^ (m - l))]
        nlinarith only [(by exact_mod_cast hpow_ge_g : (g : ℤ) ≤ (g : ℤ) ^ (m - l))]
      have := Nat.le_of_mul_le_mul_right hmul_le (by omega : 0 < g - 1); dsimp only [R]; omega
    have hng_R : ¬ g ∣ R := fun hdvd ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m - l)
      have hR_eq : R = (1 + d₂) + g * repdigitVal g d₂ k := by
        dsimp only [R]; rw [hk, repdigitVal_succ hg2]; ring
      have := Nat.le_of_dvd (by omega : 0 < 1 + d₂)
        ((Nat.dvd_add_left (dvd_mul_right g _)).mp (hR_eq ▸ hdvd)); omega
    have hstep1_S : ((m - l : ℕ) : ℝ) < 3.73e11 * S := by
      convert hstep1 using 1; dsimp only [S, B, M]; ring
    by_cases hdiff : (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ g) ∨ (∃ p : ℕ, p.Prime ∧ p ∣ g ∧ ¬ p ∣ b)
    · exact Or.inr (sumLambda₂_eq_zero_diff_prime hb hg hc_pos hc_le (by dsimp only [R]; omega)
        hR_lt hnat_eq hS_gt hstep1_S hdiff)
    · push Not at hdiff
      have hsame : ∀ p : ℕ, p.Prime → (p ∣ b ↔ p ∣ g) := fun p hp ↦ ⟨hdiff.1 p hp, hdiff.2 p hp⟩
      have hcop_gc : Nat.Coprime g c := Nat.coprime_of_dvd fun p hp hpg hpc ↦
        hp.not_dvd_one ((coprime_add_sign_nat hb hs₁).gcd_eq_one ▸
          Nat.dvd_gcd hpc ((hsame p hp).mpr hpg))
      set Q : ℕ := b ^ n / g ^ l
      have hQg : Q * g ^ l = b ^ n :=
        Nat.div_mul_cancel ((hcop_gc.pow_left l).dvd_of_dvd_mul_left ⟨R, hnat_eq⟩)
      have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero fun h0Q ↦ by
        rw [h0Q, zero_mul] at hQg; exact (pow_ne_zero n (by omega : b ≠ 0)) hQg.symm
      have hQR : Q * c = R := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < g) l) <| by
        rw [show g ^ l * (Q * c) = c * (Q * g ^ l) by ring, hQg, hnat_eq]
      have hng_Q : ¬ g ∣ Q := fun hdvd ↦ hng_R (hQR ▸ dvd_mul_of_dvd_left hdvd c)
      have hmain : Q * c * (g - 1) = d₁ + d₂ * g ^ (m - l) := by
        rw [hQR, show R * (g - 1) = (g - 1) + d₂ * (g ^ (m - l) - 1) by
          dsimp only [R]; rw [add_mul, one_mul, repdigitVal_mul_sub_one hg2]]
        zify [(by omega : 1 ≤ g), (by omega : 1 ≤ g ^ (m - l))]
        linarith [(by omega : (d₁ : ℤ) + (d₂ : ℤ) = (g : ℤ) - 1)]
      by_cases hprop : ∀ p ∈ g.primeFactors, ∀ q ∈ g.primeFactors,
          b.factorization p * g.factorization q = b.factorization q * g.factorization p
      · obtain ⟨a, γ, δ, ha2, hγ1, hδ1, hb_eq, hg_eq⟩ :=
          exists_common_root_of_prop_factorization hb hg hsame hprop
        rcases lt_trichotomy γ δ with hγδ | rfl | hδγ
        · left; rw [isSumOrderedException_iff, isMulDepSubbaseException_iff]
          exact Or.inr ⟨hs2_eq, hdsum, hlm, hrep_eq_int, a, γ, δ, ha2, hγ1, hγδ, hb_eq, hg_eq⟩
        · left; have hbg : b = g := hb_eq.trans hg_eq.symm
          subst hbg; rw [hs2_eq, isSumOrderedException_iff]
          exact Or.inl (sumLambda₂_eq_zero_same_base_prop_c hg hs₁ hd₂ hdsum hlt hQg hng_Q
            (by simpa [c, R] using hQR))
        · exfalso; subst hb_eq hg_eq
          exact sumLambda₂_eq_zero_gt_exp_impossible ha2 hδ1 hδγ hs₁ hd₁ hd₂ hdsum hlt hQg
            hng_Q (by simpa [c] using hmain)
      · right; push Not at hprop
        have hn_lt := sumLambda₂_eq_zero_indep_factorization_bound hb hg hd₁ (by omega)
          hQ_pos hQg (lt_of_le_of_lt (hQR ▸ Nat.le_mul_of_pos_right Q hc_pos) hR_lt)
          hmain hsame hprop
        have hcoef_lt : (2 / (Real.log 2) ^ 3 : ℝ) < 5.39e11 := by
          rw [div_lt_iff₀ (pow_pos log_two_pos 3)]
          nlinarith only [pow_lt_pow_left₀ log_two_gt (by norm_num) (by decide : 3 ≠ 0)]
        have hprod_le : Real.log b * (Real.log g) ^ 2 ≤ S * Real.log g := by
          have h1 := mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (le_max_right (b : ℝ) g)) hlogb_pos.le
          have h2 : Real.log b * Real.log M ≤ S := by
            have hbm := mul_pos hlogb_pos (lt_trans (by norm_num) (log_max_gt (b := b) hg))
            dsimp only [S, B]; nlinarith only [one_add_log_B_gt_one hg hm, hbm]
          linarith [mul_le_mul_of_nonneg_right (h1.trans h2) hlogg_pos.le]
        have h1 := mul_le_mul_of_nonneg_left hprod_le
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg log_two_pos.le 3))
        linarith [mul_lt_mul_of_pos_right hcoef_lt (mul_pos hS_pos hlogg_pos)]

/-! ### Step 2 Matveev Bound and Effective Finiteness Theorem -/

/-- Step 2 Matveev bound when $\Lambda_1 \ne 0$ and $\Lambda_2 \ne 0$:
$n < 5.38 \cdot 10^{22} (1 + \log(2.5 m \log g))^2 \log^2 g \log b \log(\max(b, g))$. -/
theorem sum_n_lt_of_sumLambda₂_ne_zero {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hΛ₁ : sumLambda₁ b g s₁ d₂ m n ≠ 0) (hΛ₂ : sumLambda₂ b g s₁ d₁ d₂ l m n ≠ 0) :
    (n : ℝ) <
      5.38e22 * (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) ^ 2 * (Real.log g) ^ 2 *
        Real.log b * Real.log (max (b : ℝ) g) := by
  have hn_lt := sum_n_lt_two_five_mul_log_g hg hlm hsol
  have habs_lt := abs_sumLambda₂_lt hlm hsol
  have hstep1 := sum_m_sub_l_lt_of_sumLambda₁_ne_zero hg hlm hsol hΛ₁
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, _, hd₁, _, hd₂, hd₂', _, hm, _⟩
  set c := ((b : ℤ) + s₁).toNat; set num := d₁ + d₂ * g ^ (m - l); set den := (g - 1) * c
  have hc_pos : 1 ≤ c := by have := add_sign_pos_int hb hs₁; omega
  have hc_le : c ≤ b + 1 := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  have hnum_pos : 1 ≤ num := by omega
  have hden_pos : 1 ≤ den := Nat.mul_pos (by omega) hc_pos
  let q₁ : ℚ := (b : ℚ); let q₂ : ℚ := (g : ℚ); let q₃ : ℚ := (num : ℚ) / (den : ℚ)
  have hform_eq : (q₁ : ℝ) ^ (-(n : ℤ)) * (q₂ : ℝ) ^ (l : ℤ) * (q₃ : ℝ) ^ (1 : ℤ) - 1 =
      sumLambda₂ b g s₁ d₁ d₂ l m n := by
    rw [sumLambda₂_def]; dsimp only [q₁, q₂, q₃, num, den]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one, cast_toNat_add_sign hb hs₁,
      zpow_neg, zpow_natCast, zpow_natCast, zpow_one]
    field_simp [sub_ne_zero.mpr (by exact_mod_cast (by omega : g ≠ 1) : (g : ℝ) ≠ 1),
      (add_sign_pos_real hb hs₁).ne',
      (pow_pos ((Nat.cast_pos (α := ℝ)).mpr (by omega : 0 < b)) n).ne']
  set B : ℝ := 2.5 * (m : ℝ) * Real.log g; set M : ℝ := max (b : ℝ) g
  have hlogg_gt1 := log_gt_one_of_three_le hg
  have hlogg_pos := log_pos_of_two_le (by omega : 2 ≤ g); have hlogb_pos := log_pos_of_two_le hb
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogM_gt1 : 1 < Real.log M := lt_trans (by norm_num) (log_max_gt (b := b) hg)
  have h1logB_gt1 : 1 < 1 + Real.log B := one_add_log_B_gt_one hg hm
  have hstep_A3 : ∀ A₃ : ℝ,
      max (NumberField.absLogHeight₁ (q₃ : ℝ)) (max |Real.log (q₃ : ℝ)| 0.16) ≤ A₃ →
      (n : ℝ) - 2 < 1.432e11 * (1 + Real.log B) * A₃ * Real.log g := fun A₃ hA₃ ↦ by
    have hmat := log_abs_rat_three_gt (B := B) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (by omega))
      (div_pos (Nat.cast_pos.mpr hnum_pos) (Nat.cast_pos.mpr hden_pos)) (hform_eq.symm ▸ hΛ₂)
      (by rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
          exact hn_lt.le)
      (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg l)]; dsimp only [B]
          nlinarith only [(by exact_mod_cast hlm : (l : ℝ) ≤ m), hm_ge1, hlogg_gt1])
      (by norm_num; dsimp only [B]; nlinarith only [hm_ge1, hlogg_gt1])
      (absLogHeight₁_nat_le_log hb) (absLogHeight₁_nat_le_log (by omega : 2 ≤ g)) hA₃
    rw [hform_eq] at hmat
    have hlog_upper : Real.log |sumLambda₂ b g s₁ d₁ d₂ l m n| < -((n : ℝ) - 2) * Real.log b := by
      have h := Real.log_lt_log (abs_pos.mpr hΛ₂) habs_lt; rw [Real.log_zpow] at h
      rwa [show ((2 - (n : ℤ) : ℤ) : ℝ) = -((n : ℝ) - 2) by push_cast; ring] at h
    have hlt := lt_of_mul_lt_mul_right (by linarith : ((n : ℝ) - 2) * Real.log b <
      (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * A₃ * Real.log g) * Real.log b)
      hlogb_pos.le
    have hA₃_pos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.16)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hA₃))
    linarith [mul_lt_mul_of_pos_right
      (by linarith [matveev_three_const_lt] : 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) < 1.432e11)
      (mul_pos (mul_pos (lt_trans zero_lt_one h1logB_gt1) hA₃_pos) hlogg_pos)]
  set S : ℝ := (1 + Real.log B) * Real.log b * Real.log M
  set T : ℝ := (1 + Real.log B) ^ 2 * (Real.log g) ^ 2 * Real.log b * Real.log M
  have hS_gt : (0.6931 : ℝ) < S := base_S_gt hb hg hm
  have hT_eq : T = (1 + Real.log B) * (Real.log g) ^ 2 * S := by dsimp only [T, S]; ring
  have hT_gt : (0.6931 : ℝ) < T := by
    rw [hT_eq]; nlinarith only [show 1 < (1 + Real.log B) * (Real.log g) ^ 2 by
      nlinarith only [h1logB_gt1, hlogg_gt1], hS_gt]
  by_cases hcase : b ≤ g ∨ b ≤ g ^ (m - l)
  · have hmax_lt : max (num : ℝ) den < (g : ℝ) ^ (m - l + 2) := by
      have haux : (g - 1) * (g ^ (m - l) + 1) < g ^ (m - l + 2) := by
        rw [show g ^ (m - l + 2) = g ^ 2 * g ^ (m - l) by ring]
        have hgZ : (3 : ℤ) ≤ g := by exact_mod_cast hg
        zify [(by omega : 1 ≤ g)]
        nlinarith only [hgZ, show (g : ℤ) + 1 ≤ (g : ℤ) ^ 2 by nlinarith only [hgZ],
          (by exact_mod_cast Nat.one_le_pow (m - l) g (by omega) : (1 : ℤ) ≤ (g : ℤ) ^ (m - l))]
      have hnum_lt : num < g ^ (m - l + 2) := lt_of_le_of_lt
        (by dsimp only [num]; nlinarith [Nat.mul_le_mul_right (g ^ (m - l)) hd₂']) haux
      have hden_lt : den < g ^ (m - l + 2) := by
        have h1 : den ≤ (g - 1) * (b + 1) := Nat.mul_le_mul_left (g - 1) hc_le
        rcases hcase with hbg | hbpow
        · exact lt_of_le_of_lt h1 <| lt_of_lt_of_le
            ((Nat.mul_le_mul_left (g - 1) (by omega : b + 1 ≤ g + 1)).trans_lt
              (by zify [(by omega : 1 ≤ g)]; nlinarith : (g - 1) * (g + 1) < g ^ 2))
            (Nat.pow_le_pow_right (by omega) (by omega))
        · exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_left _ (by omega))) haux
      exact max_lt (by exact_mod_cast hnum_lt) (by exact_mod_cast hden_lt)
    set A₃ : ℝ := (((m - l : ℕ) : ℝ) + 2) * Real.log g
    have hlog_max_le : Real.log (max (num : ℝ) den) ≤ A₃ := by
      have h := (Real.log_lt_log (lt_of_lt_of_le (Nat.cast_pos.mpr hnum_pos) (le_max_left _ _))
        hmax_lt).le
      rwa [Real.log_pow, Nat.cast_add (m - l) 2, Nat.cast_ofNat] at h
    have hn2 := hstep_A3 A₃ (matveev_rat_div_A3 hnum_pos hden_pos hlog_max_le
      (by dsimp only [A₃]; nlinarith only [Nat.cast_nonneg (α := ℝ) (m - l), hlogg_gt1]))
    have hstep1_S : ((m - l : ℕ) : ℝ) < 3.73e11 * S := by
      convert hstep1 using 1; dsimp only [S, B, M]; ring
    have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith :
      ((m - l : ℕ) : ℝ) + 2 < 3.731e11 * S) hlogg_pos)
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1.432e11) (lt_trans zero_lt_one h1logB_gt1))
        hlogg_pos)
    have hfinal : (n : ℝ) < 5.38e22 * T := by
      dsimp only [A₃] at hn2 h1
      linarith [mul_lt_mul_of_pos_right (by norm_num : (1.432e11 * 3.731e11 : ℝ) < 5.35e22)
        (lt_trans (by norm_num) hT_gt),
        show 1.432e11 * (1 + Real.log B) * Real.log g * (3.731e11 * S * Real.log g) =
          (1.432e11 * 3.731e11) * T by rw [hT_eq]; ring]
    convert hfinal using 1; dsimp only [T, B, M]; ring
  · push Not at hcase; rcases hcase with ⟨hgb, hgpow_lt⟩
    have hmax_lt : max (num : ℝ) den < (b : ℝ) ^ 2 := by
      have hnum_lt : num < b ^ 2 := by
        have h1 : d₁ + d₂ * g ^ (m - l) ≤ (g - 1) * b := by
          have := Nat.mul_le_mul hd₂' (Nat.le_sub_one_of_lt hgpow_lt)
          have : (g - 1) + (g - 1) * (b - 1) = (g - 1) * b := by
            zify [(by omega : 1 ≤ b), (by omega : 1 ≤ g)]; ring
          omega
        exact h1.trans_lt (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
      have hden_lt : den < b ^ 2 := lt_of_le_of_lt
        ((Nat.mul_le_mul_left _ hc_le).trans (Nat.mul_le_mul_right _ (by omega : g - 1 ≤ b - 2)))
        (by zify [hb]; nlinarith)
      exact max_lt (by exact_mod_cast hnum_lt) (by exact_mod_cast hden_lt)
    have hlog_max_le : Real.log (max (num : ℝ) den) ≤ 2 * Real.log b := by
      have h := (Real.log_lt_log (lt_of_lt_of_le (Nat.cast_pos.mpr hnum_pos) (le_max_left _ _))
        hmax_lt).le
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hn2 := hstep_A3 (2 * Real.log b)
      (matveev_rat_div_A3 hnum_pos hden_pos hlog_max_le (by linarith [log_b_gt hb]))
    have hle_T : (1 + Real.log B) * Real.log b * Real.log g ≤ T := by
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul (by nlinarith only [h1logB_gt1] : 1 + Real.log B ≤ (1 + Real.log B) ^ 2)
          (by nlinarith only [hlogg_gt1] : Real.log g ≤ (Real.log g) ^ 2) hlogg_pos.le
          (pow_nonneg (lt_trans zero_lt_one h1logB_gt1).le 2)) hlogb_pos.le
      dsimp only [T]
      linarith [le_mul_of_one_le_right (mul_nonneg (mul_nonneg
        (pow_nonneg (lt_trans zero_lt_one h1logB_gt1).le 2) (pow_nonneg hlogg_pos.le 2))
        hlogb_pos.le) hlogM_gt1.le]
    have hfinal : (n : ℝ) < 5.38e22 * T := by linarith
    convert hfinal using 1; dsimp only [T, B, M]; ring

private lemma log_one_point_six_gt : (0.4 : ℝ) < Real.log 1.6 := by
  rw [lt_iff_not_ge, Real.log_le_iff_le_exp (by norm_num), not_le]
  have hexp01 : Real.exp 0.1 ≤ 10 / 9 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-0.1 : ℝ)) (Real.exp_nonneg 0.1)
    rw [← Real.exp_add] at h; norm_num at h; linarith
  have h4 := pow_le_pow_left₀ (Real.exp_nonneg _) hexp01 4
  rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith

private lemma one_add_log_B_lt {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    1 + Real.log (2.5 * (m : ℝ) * Real.log g) <
      15.81 * Real.log ((n : ℝ) + 1.6) * Real.sqrt (Real.log b) * Real.sqrt (Real.log g) := by
  have hm_lt := sum_m_lt_one_three_mul_log_ratio_add_one hsol
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, _, _, _, _, _, _, _, _, hm, _⟩
  set X : ℝ := (n : ℝ) + 1.6; set u := Real.log b; set v := Real.log g
  have hX_ge : (1.6 : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu_gt : (0.6931 : ℝ) < u := log_b_gt hb; have hv_gt : (1.0986 : ℝ) < v := log_g_gt hg
  have hu_pos : 0 < u := log_pos_of_two_le hb; have hv_pos : 0 < v := log_pos_of_two_le (by omega)
  have hlogX_gt : (0.4 : ℝ) < Real.log X :=
    log_one_point_six_gt.trans_le (Real.log_le_log (by norm_num) hX_ge)
  have hsu_gt : (0.832 : ℝ) < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsv_gt : (1.048 : ℝ) < Real.sqrt v := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have h25m_lt : 2.5 * (m : ℝ) * v < 5.22 * X * u * v := by
    have h1 : 2.5 * (m : ℝ) * v < 3.25 * X * u + 2.5 * v := by
      nlinarith only [mul_lt_mul_of_pos_right hm_lt hv_pos,
        show 1.3 * X * (u / v) * v = 1.3 * X * u by field_simp [hv_pos.ne']]
    linarith [mul_lt_mul_of_pos_left (by linarith : (3.25 : ℝ) < 2.96 * v)
        (mul_pos (by linarith : 0 < X) hu_pos),
      mul_lt_mul_of_pos_right (by nlinarith only [hX_ge, hu_gt] : (2.5 : ℝ) < 2.26 * (X * u))
        hv_pos]
  have hlog_lt : Real.log (2.5 * (m : ℝ) * v) <
      Real.log 5.22 + Real.log X + Real.log u + Real.log v := by
    have hX_pos : 0 < X := by linarith
    have h := Real.log_lt_log (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hm)) hv_pos) h25m_lt
    rwa [Real.log_mul (mul_pos (mul_pos (by norm_num) hX_pos) hu_pos).ne' hv_pos.ne',
      Real.log_mul (mul_pos (by norm_num) hX_pos).ne' hu_pos.ne',
      Real.log_mul (by norm_num) hX_pos.ne'] at h
  have hlog522_lt : Real.log 5.22 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsq := pow_lt_pow_left₀ (lt_trans (by norm_num : (2.718 : ℝ) < _) Real.exp_one_gt_d9)
      (by norm_num) (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
  linarith [log_lt_074_sqrt hu_pos, log_lt_074_sqrt hv_pos,
    show (3 : ℝ) < 8.65 * (Real.log X * Real.sqrt u * Real.sqrt v) by
      nlinarith only [show 0.4 * 0.832 < Real.log X * Real.sqrt u by
        nlinarith only [hlogX_gt, hsu_gt], hsv_gt],
    mul_lt_mul_of_pos_left (by nlinarith only [hsu_gt, hsv_gt] :
      (1 : ℝ) < 1.15 * (Real.sqrt u * Real.sqrt v)) (lt_trans (by norm_num) hlogX_gt),
    mul_lt_mul_of_pos_right (by nlinarith only [hlogX_gt, hsv_gt] :
      (0.74 : ℝ) < 1.92 * (Real.log X * Real.sqrt v)) (Real.sqrt_pos.mpr hu_pos),
    mul_lt_mul_of_pos_right (by nlinarith only [hlogX_gt, hsu_gt] :
      (0.74 : ℝ) < 2.41 * (Real.log X * Real.sqrt u)) (Real.sqrt_pos.mpr hv_pos)]

private lemma log_H_lt_62_sqrt {b g : ℕ} (hb : 2 ≤ b) (hg : 3 ≤ g) :
    Real.log (1.35e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log (max (b : ℝ) g)) <
      62 * Real.sqrt (Real.log (max (b : ℝ) g)) := by
  set M : ℝ := max (b : ℝ) g; set w := Real.log M
  have hw_gt : (1.0986 : ℝ) < w := log_max_gt (b := b) hg
  have hw_pos : 0 < w := lt_trans (by norm_num) hw_gt
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le (by omega : 2 ≤ g)
  have hH_le : 1.35e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * w ≤ 1.35e25 * w ^ 6 := by
    have hprod := mul_le_mul
      (pow_le_pow_left₀ hlogg_pos.le (Real.log_le_log (by positivity) (le_max_right (b : ℝ) g)) 3)
      (pow_le_pow_left₀ hlogb_pos.le (Real.log_le_log (by positivity) (le_max_left (b : ℝ) g)) 2)
      (pow_nonneg hlogb_pos.le 2) (pow_nonneg hw_pos.le 3)
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1.35e25)) hw_pos.le,
      show 1.35e25 * (w ^ 3 * w ^ 2) * w = 1.35e25 * w ^ 6 by ring,
      show 1.35e25 * ((Real.log g) ^ 3 * (Real.log b) ^ 2) * w =
        1.35e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * w by ring]
  have hlog_le : Real.log (1.35e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * w) ≤
      Real.log 1.35e25 + 6 * Real.log w := by
    have h := Real.log_le_log (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1.35e25)
      (pow_pos hlogg_pos 3)) (pow_pos hlogb_pos 2)) hw_pos) hH_le
    rwa [Real.log_mul (by norm_num) (pow_pos hw_pos 6).ne', Real.log_pow, Nat.cast_ofNat] at h
  have hlogC_lt : Real.log (1.35e25 : ℝ) < 58 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow := pow_lt_pow_left₀ (lt_trans (by norm_num : (2.718 : ℝ) < _) Real.exp_one_gt_d9)
      (by norm_num) (by decide : 58 ≠ 0)
    rw [← Real.exp_nat_mul, show ((58 : ℕ) : ℝ) * 1 = 58 by norm_num] at hpow
    exact lt_trans (by norm_num : (1.35e25 : ℝ) < (2.718 : ℝ) ^ 58) hpow
  have hsw_gt : (1.048 : ℝ) < Real.sqrt w := by rw [Real.lt_sqrt (by norm_num)]; linarith
  linarith [log_lt_074_sqrt hw_pos]

private lemma sum_bounds_from_538 {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hn_538 : (n : ℝ) <
      5.38e22 * (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) ^ 2 * (Real.log g) ^ 2 *
        Real.log b * Real.log (max (b : ℝ) g)) :
    (l : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2 ∧
      (m : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2 ∧
      (n : ℝ) < 2.08e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log (max (b : ℝ) g)) ^ 2 := by
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, _, _, _, _, _, _, _, _, hm, _⟩
  set M : ℝ := max (b : ℝ) g; set L : ℝ := (n : ℝ) + 1.6
  set H : ℝ := 1.35e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M
  have hlogb_gt := log_b_gt hb; have hlogg_gt := log_g_gt hg
  have hlogM_gt : (1.0986 : ℝ) < Real.log M := log_max_gt (b := b) hg
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le (by omega : 2 ≤ g)
  have hlogM_pos : 0 < Real.log M := lt_trans (by norm_num) hlogM_gt
  have hlogL_gt : (0.4 : ℝ) < Real.log L := log_one_point_six_gt.trans_le
    (Real.log_le_log (by norm_num) (by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hB_sq_lt : (1 + Real.log (2.5 * (m : ℝ) * Real.log g)) ^ 2 <
      15.81 ^ 2 * (Real.log L) ^ 2 * Real.log b * Real.log g := by
    have hsq := pow_lt_pow_left₀ (one_add_log_B_lt hg hsol)
      (lt_trans zero_lt_one (one_add_log_B_gt_one hg hm)).le (by decide : 2 ≠ 0)
    rwa [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlogb_pos.le, Real.sq_sqrt hlogg_pos.le] at hsq
  have hgb_gt : (0.6 : ℝ) < (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M := by
    have hlg3 := lt_trans (by norm_num : (1.3 : ℝ) < 1.0986 ^ 3)
      (pow_lt_pow_left₀ hlogg_gt (by norm_num) (by decide : 3 ≠ 0))
    nlinarith only [show 0.62 < (Real.log g) ^ 3 * (Real.log b) ^ 2 by
      nlinarith only [hlg3, show 0.48 < (Real.log b) ^ 2 by nlinarith only [hlogb_gt]], hlogM_gt]
  have hL_lt : L < H * (Real.log L) ^ 2 := by
    have hP_gt : (0.09 : ℝ) <
        (Real.log L) ^ 2 * ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M) := by
      nlinarith only [show 0.16 < (Real.log L) ^ 2 by nlinarith only [hlogL_gt], hgb_gt]
    linarith [mul_lt_mul_of_pos_left hB_sq_lt (mul_pos (mul_pos (mul_pos
        (by norm_num : (0 : ℝ) < 5.38e22) (pow_pos hlogg_pos 2)) hlogb_pos) hlogM_pos),
      show H * (Real.log L) ^ 2 =
        1.35e25 * ((Real.log L) ^ 2 * ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M)) by
          dsimp only [H]; ring, show L = (n : ℝ) + 1.6 from rfl]
  have hH_gt : (4 * (2 : ℝ) ^ 2) ^ 2 < H := by dsimp only [H]; linarith
  have hgl := lt_two_pow_mul_log_pow_of_div_log_pow_lt (by omega : 1 ≤ 2) hH_gt
    ((div_lt_iff₀ (pow_pos (lt_trans (by norm_num) hlogL_gt) 2)).mpr hL_lt)
  have hlogH_sq : (Real.log H) ^ 2 < 62 ^ 2 * Real.log M := by
    have hsq := pow_lt_pow_left₀ (log_H_lt_62_sqrt hb hg)
      (Real.log_pos (lt_trans (by norm_num) hH_gt)).le (by decide : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hlogM_pos.le] at hsq
  have hL_final : L < 2.07576e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 := by
    linarith [mul_lt_mul_of_pos_left hlogH_sq
        (mul_pos (by norm_num : (0 : ℝ) < 2 ^ 2) (lt_trans (by norm_num) hH_gt)),
      show 2 ^ 2 * H * (62 ^ 2 * Real.log M) =
        2.07576e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 by dsimp only [H]; ring]
  have hn_final : (n : ℝ) < 2.08e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 := by
    linarith [mul_pos (mul_pos (pow_pos hlogg_pos 3) (pow_pos hlogb_pos 2)) (pow_pos hlogM_pos 2),
      show L = (n : ℝ) + 1.6 from rfl]
  have hm_final : (m : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2 := by
    have hm_lt : (m : ℝ) < 1.3 * L * (Real.log b / Real.log g) + 1 :=
      sum_m_lt_one_three_mul_log_ratio_add_one hsol
    have hQ_gt : (0.4 : ℝ) < (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2 := by
      have hb3 := lt_trans (by norm_num : (0.33 : ℝ) < 0.6931 ^ 3)
        (pow_lt_pow_left₀ hlogb_gt (by norm_num) (by decide : 3 ≠ 0))
      nlinarith only [show 0.39 < (Real.log g) ^ 2 * (Real.log b) ^ 3 by
        nlinarith only [show 1.2 < (Real.log g) ^ 2 by nlinarith only [hlogg_gt], hb3],
        show 1.2 < (Real.log M) ^ 2 by nlinarith only [hlogM_gt]]
    linarith [mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hL_final (by norm_num : (0 : ℝ) < 1.3))
        (div_pos hlogb_pos hlogg_pos),
      show 1.3 * (2.07576e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2) *
          (Real.log b / Real.log g) =
          (1.3 * 2.07576e29) * ((Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2) by
        field_simp [hlogg_pos.ne']]
  exact ⟨lt_of_le_of_lt (by exact_mod_cast hlm) hm_final, hm_final, hn_final⟩

private lemma sum_bounds_ordered_three_le {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hlm : l ≤ m) (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hnotex : ¬ IsSumOrderedException b g s₁ s₂ d₁ d₂ l m n) :
    (l : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2 ∧
      (m : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2 ∧
      (n : ℝ) < 2.08e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log (max (b : ℝ) g)) ^ 2 := by
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, _, _, _, _, _, _, hm, _⟩
  set M : ℝ := max (b : ℝ) g
  have hlogb_gt := log_b_gt hb; have hlogg_gt := log_g_gt hg
  have hlogM_gt : (1.0986 : ℝ) < Real.log M := log_max_gt (b := b) hg
  have hlogb_pos := log_pos_of_two_le hb; have hlogg_pos := log_pos_of_two_le (by omega : 2 ≤ g)
  have hlogM_pos : 0 < Real.log M := lt_trans (by norm_num) hlogM_gt
  by_cases hΛ₁ : sumLambda₁ b g s₁ d₂ m n = 0
  · rcases (sumLambda₁_eq_zero_analysis hg hsol hΛ₁).2.2.2.2 with hex | ⟨hm_le, hn_le⟩
    · exact absurd (isSumOrderedException_iff.mpr (Or.inl hex)) hnotex
    · have h16_lt : 1.6 / Real.log 2 < 2.4 := by rw [div_lt_iff₀ log_two_pos]; linarith [log_two_gt]
      have hm_small : (m : ℝ) < 2.4 * Real.log b := by
        have h1 := hm_le.trans_lt (div_lt_div_of_pos_right
          ((Real.log_le_log (add_sign_pos_real hb hs₁) (by
            rcases isSign_iff.mp hs₁ with rfl | rfl <;> push_cast <;> linarith)).trans_lt
            (log_add_one_lt_one_point_six_mul_log hb)) log_two_pos)
        rw [mul_div_right_comm] at h1; exact h1.trans (mul_lt_mul_of_pos_right h16_lt hlogb_pos)
      have hn_small : (n : ℝ) < 2.4 * Real.log g := by
        have h1 := hn_le.trans_lt (div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left (log_add_one_lt_one_point_six_mul_log hb) hlogg_pos)
          (mul_pos log_two_pos hlogb_pos))
        rw [show Real.log g * (1.6 * Real.log b) / (Real.log 2 * Real.log b) =
          1.6 / Real.log 2 * Real.log g by field_simp [log_two_pos.ne', hlogb_pos.ne']] at h1
        exact h1.trans (mul_lt_mul_of_pos_right h16_lt hlogg_pos)
      set F := (Real.log g) ^ 2 * (Real.log b) ^ 2 * (Real.log M) ^ 2
      have hfac : (0.5 : ℝ) < F := by
        dsimp only [F]; nlinarith only [show 0.48 < (Real.log g) ^ 2 * (Real.log b) ^ 2 by
            nlinarith only [show 1 < (Real.log g) ^ 2 by nlinarith only [hlogg_gt],
              show 0.48 < (Real.log b) ^ 2 by nlinarith only [hlogb_gt]],
          show 1.2 < (Real.log M) ^ 2 by nlinarith only [hlogM_gt]]
      have hm_lt : (m : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2 := by
        have := mul_lt_mul_of_pos_right (by linarith : (2.4 : ℝ) < 2.71e29 * F) hlogb_pos
        dsimp only [F] at this; linarith
      have hn_lt : (n : ℝ) < 2.08e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 := by
        have := mul_lt_mul_of_pos_right (by linarith : (2.4 : ℝ) < 2.08e29 * F) hlogg_pos
        dsimp only [F] at this; linarith
      exact ⟨lt_of_le_of_lt (by exact_mod_cast hlm) hm_lt, hm_lt, hn_lt⟩
  · apply sum_bounds_from_538 hg hlm hsol
    by_cases hΛ₂ : sumLambda₂ b g s₁ d₁ d₂ l m n = 0
    · rcases (sumLambda₂_eq_zero_analysis hg hlm hsol hΛ₁ hΛ₂).2.2 with hex | hn_539
      · exact absurd hex hnotex
      · set B : ℝ := 2.5 * (m : ℝ) * Real.log g
        have h1B : 1 < 1 + Real.log B := one_add_log_B_gt_one hg hm
        linarith [mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith only [h1B] : 1 + Real.log B ≤ (1 + Real.log B) ^ 2)
              (by nlinarith only [hlogg_gt] : Real.log g ≤ (Real.log g) ^ 2) hlogg_pos.le
              (pow_nonneg (lt_trans zero_lt_one h1B).le 2)) (mul_pos hlogb_pos hlogM_pos).le,
          mul_lt_mul_of_pos_right (by norm_num : (5.39e11 : ℝ) < 5.38e22)
            (mul_pos (mul_pos (mul_pos (pow_pos (lt_trans zero_lt_one h1B) 2)
              (pow_pos hlogg_pos 2)) hlogb_pos) hlogM_pos)]
    · exact sum_n_lt_of_sumLambda₂_ne_zero hg hlm hsol hΛ₁ hΛ₂

private lemma sum_bounds_two {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b 2 s₁ s₂ d₁ d₂ l m n) :
    (l : ℝ) < 2.71e29 * (Real.log 2) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) 2)) ^ 2 ∧
      (m : ℝ) < 2.71e29 * (Real.log 2) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) 2)) ^ 2 ∧
      (n : ℝ) < 2.08e29 * (Real.log 2) ^ 3 * (Real.log b) ^ 2 * (Real.log (max (b : ℝ) 2)) ^ 2 := by
  obtain ⟨_, _, hn0, hb_eq⟩ := eq_zero_and_base_eq_of_isSumRepdigitSolution_two hsol
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, hs₂, _, _, _, _, hl, hm, _⟩
  have hlogb_gt := log_b_gt hb; have hlogb_pos := log_pos_of_two_le hb
  have hmax : max (b : ℝ) 2 = (b : ℝ) := max_eq_left (by exact_mod_cast hb)
  have hbound_exp : ∀ k : ℕ, 2 ^ k ≤ 2 * b → (k : ℝ) < 2.71e29 *
      (Real.log 2) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) 2)) ^ 2 := fun k hk ↦ by
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hk : (2 : ℝ) ^ k ≤ 2 * b)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
    have hk_le : (k : ℝ) ≤ (2 / Real.log 2) * Real.log b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ log_two_pos]; linarith [log_nat_ge_log_two hb]
    have hk_lt3 : (k : ℝ) < 3 * Real.log b := hk_le.trans_lt <| mul_lt_mul_of_pos_right
      (by rw [div_lt_iff₀ log_two_pos]; linarith [log_two_gt]) hlogb_pos
    have hfac : (0.1 : ℝ) < (Real.log 2) ^ 2 * (Real.log b) ^ 2 * (Real.log b) ^ 2 := by
      have h2 : 0.48 < (Real.log b) ^ 2 := by nlinarith only [hlogb_gt]
      nlinarith only [show 0.23 < (Real.log 2) ^ 2 * (Real.log b) ^ 2 by
        nlinarith only [show 0.48 < (Real.log 2) ^ 2 by nlinarith only [log_two_gt], h2], h2]
    rw [hmax]
    linarith [mul_lt_mul_of_pos_right
      (by linarith : (3 : ℝ) < 2.71e29 * ((Real.log 2) ^ 2 * (Real.log b) ^ 2 * (Real.log b) ^ 2))
      hlogb_pos]
  have h2ge : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ≤ (2 : ℤ) ^ r := fun r hr ↦ by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr; rw [pow_one] at this; exact_mod_cast this
  have hs_le : s₁ + s₂ ≤ 2 := by
    rcases isSign_iff.mp hs₁ with rfl | rfl <;> rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  refine ⟨hbound_exp l (by exact_mod_cast (by linarith [h2ge m hm] : (2 : ℤ) ^ l ≤ 2 * b)),
    hbound_exp m (by exact_mod_cast (by linarith [h2ge l hl] : (2 : ℤ) ^ m ≤ 2 * b)), ?_⟩
  rw [hn0, Nat.cast_zero, hmax]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos log_two_pos 3)) (pow_pos hlogb_pos 2))
    (pow_pos hlogb_pos 2)

/-- Effective upper bounds for every non-exceptional sum-of-two-repdigits solution in any bases
$b, g \ge 2$:
$l, m < 2.71 \cdot 10^{29} \log^2 g \log^3 b \log^2(\max(b, g))$ and
$n < 2.08 \cdot 10^{29} \log^3 g \log^2 b \log^2(\max(b, g))$. -/
theorem sum_bounds {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hnotex : ¬ IsSumException b g s₁ s₂ d₁ d₂ l m n) :
    (l : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2 ∧
      (m : ℝ) < 2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2 ∧
      (n : ℝ) < 2.08e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log (max (b : ℝ) g)) ^ 2 := by
  have hg2 : 2 ≤ g := (isSumRepdigitSolution_iff.mp hsol).2.1
  by_cases hg_eq2 : g = 2
  · subst hg_eq2; simpa [Nat.cast_ofNat] using sum_bounds_two hsol
  · have hg3 : 3 ≤ g := by omega
    rcases le_total l m with hlm | hml
    · exact sum_bounds_ordered_three_le hg3 hlm hsol
        (fun h ↦ hnotex (isSumException_iff.mpr (Or.inl h)))
    · obtain ⟨hm_lt, hl_lt, hn_lt⟩ := sum_bounds_ordered_three_le hg3 hml hsol.swap
        (fun h ↦ hnotex (isSumException_iff.mpr (Or.inr h)))
      exact ⟨hl_lt, hm_lt, hn_lt⟩

/-- Finiteness of non-exceptional sum-of-two-repdigits solutions for every choice of parameters
$b, g \in \mathbb{N}$ and $s_1, s_2 \in \mathbb{Z}$. -/
theorem finite_sumRepdigitSolution_nonException (b g : ℕ) (s₁ s₂ : ℤ) :
    Set.Finite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      IsSumRepdigitSolution b g s₁ s₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧
        ¬ IsSumException b g s₁ s₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  set B_lm := ⌈2.71e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2⌉₊ + 1
  set B_n := ⌈2.08e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log (max (b : ℝ) g)) ^ 2⌉₊ + 1
  have hfin : (Set.Iio g ×ˢ Set.Iio g ×ˢ Set.Iio B_lm ×ˢ Set.Iio B_lm ×ˢ Set.Iio B_n).Finite :=
    (Set.finite_lt_nat g).prod <| (Set.finite_lt_nat g).prod <|
      (Set.finite_lt_nat B_lm).prod <| (Set.finite_lt_nat B_lm).prod (Set.finite_lt_nat B_n)
  refine hfin.subset ?_
  rintro ⟨d₁, d₂, l, m, n⟩ ⟨hsol, hnotex⟩; dsimp only at hsol hnotex
  obtain ⟨hl_lt, hm_lt, hn_lt⟩ := sum_bounds hsol hnotex
  rcases isSumRepdigitSolution_iff.mp hsol with ⟨_, hg2, _, _, _, hd₁', _, hd₂', _, _, _⟩
  simp only [Set.mem_prod, Set.mem_Iio]
  exact ⟨by omega, by omega, Nat.lt_succ_of_lt (Nat.lt_ceil.mpr hl_lt),
    Nat.lt_succ_of_lt (Nat.lt_ceil.mpr hm_lt), Nat.lt_succ_of_lt (Nat.lt_ceil.mpr hn_lt)⟩

/-- Concrete intended-domain witness verifying that the non-exceptional solution set of
`sum_bounds` is inhabited: $(2 - 1) \cdot 2^8 - 1 = 255 = 33 + 222$ in base $g = 10$. -/
theorem isSumRepdigitSolution_two_ten_nonException :
    IsSumRepdigitSolution 2 10 (-1) (-1) 3 2 2 3 8 ∧
      ¬ IsSumException 2 10 (-1) (-1) 3 2 2 3 8 := by
  constructor
  · rw [isSumRepdigitSolution_iff, isSign_iff, thabitWilliamsVal_def,
      repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10),
      repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10)]
    exact ⟨by omega, by omega, Or.inl rfl, Or.inl rfl, by omega, by omega, by omega, by omega,
      by omega, by omega, by norm_num⟩
  · simp only [isSumException_iff, isSumOrderedException_iff, isProp12OrderedException_iff,
      isMulDepSubbaseException_iff]
    rintro (((⟨_, _, hs2, _⟩ | ⟨_, _, _, _, _, _, _, hlm, _⟩ | ⟨_, hbg, _⟩) | ⟨_, hdsum, _⟩) |
      ((⟨_, _, hs2, _⟩ | ⟨_, _, _, _, _, _, _, hlm, _⟩ | ⟨_, hbg, _⟩) | ⟨_, hdsum, _⟩)) <;> omega

end Papers.arxiv_2507_12906

end
