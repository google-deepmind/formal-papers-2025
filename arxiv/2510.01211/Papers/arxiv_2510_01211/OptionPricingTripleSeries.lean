module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.OptionPricingSeries

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2510_01211.DoubleSidedTripleSeries
import Papers.arxiv_2510_01211.OptionPricingFiberAC
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Double-Sided Tempered Stable Option Pricing: Unconditional Triple-Series Expansions

Continuation of `OptionPricingSeries.lean` for Section 4 (`sections/4_option_pricing_ts.tex`,
Propositions 4.3–4.5 and Remarks 6–7) of Agazzotti and Aguilar (`arXiv:2510.01211v2`) under
standard Lean axioms.

Under `IsDiophantineBetaPair βPos βNeg`, the triple series over `(n₁, n₂, n₃) ∈ ℕ³` converges
unconditionally (`Summable` and `HasSum` over `ℕ × ℕ × ℕ`), upgrading the iterated expansions of
`OptionPricingSeries.lean` to genuine triple `tsum` identities for CN, AN, and EUR calls at both
negative (`k < 0`) and positive (`k > 0`) log-forward moneyness.

## Main declarations

- **Unconditional triple-series master theorem**: `summable_tsOptionSeries_triple`,
  `hasSum_tsOptionSeries_triple`.
- **Proposition 4.3 & Remark 6 (`CN`)**: `hasSum_tsCNPrice_triple_series`,
  `tsCNPrice_eq_tsum_triple`, `hasSum_tsCNPrice_pos_moneyness_triple_series`,
  `tsCNPrice_pos_moneyness_eq_tsum_triple`.
- **Proposition 4.4 & Remark 7 (`AN`)**: `hasSum_tsANPrice_triple_series`,
  `tsANPrice_eq_tsum_triple`, `hasSum_tsANPrice_pos_moneyness_triple_series`,
  `tsANPrice_pos_moneyness_eq_tsum_triple`.
- **Proposition 4.5 (`EUR`)**: `hasSum_tsEURPrice_triple_series`, `tsEURPrice_eq_tsum_triple`,
  `hasSum_tsEURPrice_pos_moneyness_triple_series`, `tsEURPrice_pos_moneyness_eq_tsum_triple`.
- **Discrepancy witness**: `tsOptionCoeff_extra_inv_factorial_ne` refuting the
  extraneous outer `(-1)^{n₁} / n₁!` factor printed outside `c_{\bm{n}}` in Proposition 4.4,
  Remark 7, Proposition 4.5, and Equations `(6.1)` and `(6.3)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Elementary Gamma, Diophantine, and 1D summability helpers -/

private lemma abs_inv_Gamma_add_one_mul_Gamma_neg_le (a : ℝ) :
    |(Real.Gamma (1 + a) * Real.Gamma (-a))⁻¹| ≤ Real.pi⁻¹ := by
  by_cases h0 : Real.Gamma (1 + a) * Real.Gamma (-a) = 0
  · rw [h0, inv_zero, abs_zero]; positivity
  have href := Real.Gamma_mul_Gamma_one_sub (-a)
  rw [sub_neg_eq_add, mul_neg, Real.sin_neg, div_neg] at href
  have hmul : Real.Gamma (1 + a) * Real.Gamma (-a) = -(Real.pi / Real.sin (Real.pi * a)) := by
    rw [mul_comm]; exact href
  rw [hmul, inv_neg, inv_div, abs_neg, abs_div, abs_of_pos Real.pi_pos, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr Real.pi_pos.le) (Real.abs_sin_le_one _)

private lemma abs_inv_Gamma_neg_le {b : ℝ} (hb : 0 < b) :
    |(Real.Gamma (-b))⁻¹| ≤ Real.pi⁻¹ * Real.Gamma (1 + b) := by
  by_cases hGb0 : Real.Gamma (-b) = 0
  · rw [hGb0, inv_zero, abs_zero]; positivity
  have href := Real.Gamma_mul_Gamma_one_sub (-b)
  rw [sub_neg_eq_add, mul_neg, Real.sin_neg, div_neg] at href
  have hG1b : 0 < Real.Gamma (1 + b) := Real.Gamma_pos_of_pos (by linarith)
  have hinv : (Real.Gamma (-b))⁻¹ = -(Real.sin (Real.pi * b) / Real.pi) * Real.Gamma (1 + b) := by
    rw [eq_div_of_mul_eq hG1b.ne' href, inv_div, div_neg, div_div_eq_mul_div]; ring
  rw [hinv, abs_mul, abs_neg, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hG1b, div_eq_mul_inv]
  calc |Real.sin (Real.pi * b)| * Real.pi⁻¹ * Real.Gamma (1 + b)
      ≤ 1 * Real.pi⁻¹ * Real.Gamma (1 + b) := by gcongr; exact Real.abs_sin_le_one _
    _ = Real.pi⁻¹ * Real.Gamma (1 + b) := by ring

private lemma abs_Gamma_one_sub_eq {t : ℝ} (ht : ∀ m : ℤ, t ≠ m) :
    |Real.Gamma (1 - t)| = Real.pi / (|Real.sin (Real.pi * t)| * |Real.Gamma t|) := by
  have href := Real.Gamma_mul_Gamma_one_sub t
  have hsin0 : Real.sin (Real.pi * t) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    have hk' := congrArg (· / Real.pi) hk
    rw [mul_div_cancel_right₀ _ Real.pi_ne_zero, mul_comm Real.pi t,
      mul_div_cancel_right₀ _ Real.pi_ne_zero] at hk'
    exact ht k hk'.symm
  have hGt0 : Real.Gamma t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at href; exact div_ne_zero Real.pi_ne_zero hsin0 href.symm
  have hG1t : Real.Gamma (1 - t) = (Real.pi / Real.sin (Real.pi * t)) / Real.Gamma t :=
    eq_div_of_mul_eq hGt0 (by rwa [mul_comm])
  rw [hG1t, abs_div, abs_div, abs_of_pos Real.pi_pos, div_div]

private lemma abs_sin_pi_mul_ge_of_dist {t δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ m : ℤ, δ ≤ |t - m|) : 2 * δ ≤ |Real.sin (Real.pi * t)| := by
  let m : ℤ := round t
  let r : ℝ := |t - m|
  have hr_ge : δ ≤ r := hdist m
  have hr_le : r ≤ 1 / 2 := abs_sub_round t
  have hpi_r0 : 0 ≤ Real.pi * r := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have hjordan : 2 * r ≤ Real.sin (Real.pi * r) :=
    (by field_simp [Real.pi_ne_zero] : 2 * r = 2 / Real.pi * (Real.pi * r)) ▸
      Real.mul_le_sin hpi_r0 (by nlinarith [Real.pi_pos])
  have hsin_nn : 0 ≤ Real.sin (Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_r0 (by nlinarith [Real.pi_pos])
  have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * r) := by
    rw [show Real.pi * t = Real.pi * (t - m) + (m : ℝ) * Real.pi by ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 (t - m) with htm | htm
    · rw [← abs_of_nonneg htm, abs_of_nonneg hsin_nn]
    · have hr_eq : -r = t - m := by dsimp [r]; rw [abs_of_neg htm]; ring
      rw [show Real.pi * (t - m) = -(Real.pi * r) by rw [← hr_eq]; ring,
        Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_eq]; linarith

private lemma abs_sin_pi_mul_inv_le_dioph {βPos βNeg C : ℝ} {τ : ℕ} (hC : 0 < C)
    (hbd : ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ,
      C / ((n₂ : ℝ) + n₃) ^ τ ≤ |(n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - m|)
    {n₂ n₃ : ℕ} (hn : 0 < n₂ + n₃) :
    |Real.sin (Real.pi * (βPos * n₂ + βNeg * n₃))|⁻¹ ≤ (2 * C)⁻¹ * (n₂ + n₃ : ℝ) ^ τ := by
  have hS_pos : (0 : ℝ) < (n₂ : ℝ) + n₃ := by exact_mod_cast hn
  have hdist : ∀ m : ℤ, C / ((n₂ + n₃ : ℝ) ^ τ) ≤ |(βPos * n₂ + βNeg * n₃) - m| := fun m ↦ by
    rw [mul_comm βPos (n₂ : ℝ), mul_comm βNeg (n₃ : ℝ)]; exact hbd n₂ n₃ hn m
  calc |Real.sin (Real.pi * (βPos * n₂ + βNeg * n₃))|⁻¹
      ≤ (2 * (C / ((n₂ + n₃ : ℝ) ^ τ)))⁻¹ :=
        inv_anti₀ (by positivity) (abs_sin_pi_mul_ge_of_dist (div_pos hC (by positivity)) hdist)
    _ = (2 * C)⁻¹ * (n₂ + n₃ : ℝ) ^ τ := by
        rw [mul_div_assoc', inv_div, div_eq_mul_inv, mul_comm ((n₂ + n₃ : ℝ) ^ τ)]

private lemma Gamma_le_one_of_Icc {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : Real.Gamma u ≤ 1 := by
  simpa [Real.Gamma_one, Real.Gamma_two] using
    Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 2) (by simp) (by simp) ⟨hu1, hu2⟩

private lemma Gamma_le_factorial_of_Icc {s y : ℝ} (hs1 : 1 ≤ s) (hsy : s ≤ 1 + y) :
    Real.Gamma s ≤ ((Nat.floor y + 1).factorial : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  let m : ℕ := Nat.floor y
  let u : ℝ := 1 + y - m
  have hu1 : 1 ≤ u := by dsimp [u, m]; linarith [Nat.floor_le hy0]
  have hu2 : u ≤ 2 := by dsimp [u, m]; linarith [Nat.lt_floor_add_one y]
  have hprod : Real.Gamma (1 + y) = (∏ j ∈ Finset.range m, (u + (j : ℝ))) * Real.Gamma u := by
    have h := Real.prod_range_add_mul_Gamma (by linarith : 0 < u) m
    rw [show u + m = 1 + y by dsimp [u, m]; ring] at h; exact h.symm
  have hfac : ((m + 1).factorial : ℝ) = ∏ j ∈ Finset.range m, (2 + (j : ℝ)) := by
    clear hprod; induction m with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]; push_cast; ring
  have hG1y : Real.Gamma (1 + y) ≤ ((m + 1).factorial : ℝ) := by
    rw [hprod]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Gamma_le_one_of_Icc hu1 hu2)).trans ?_
    rw [hfac]; exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun _ _ ↦ by linarith)
  have hconv := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 1 + y)
    (by simp) (by simp; linarith) ⟨hs1, hsy⟩
  rw [Real.Gamma_one] at hconv
  exact hconv.trans (max_le (by exact_mod_cast (m + 1).factorial_pos) hG1y)

private lemma beta_gamma_div_le_one {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) ≤ 1 := by
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (q : ℂ) (by simp; linarith)
    (by simp; linarith)
  have hnorm_b : ‖Complex.betaIntegral (p : ℂ) (q : ℂ)‖ ≤ 1 := by
    rw [Complex.betaIntegral]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    simpa using intervalIntegral.integral_mono_on zero_le_one
      ((Complex.betaIntegral_convergent (by simp; linarith) (by simp; linarith)).norm)
      intervalIntegrable_const fun t ht ↦ by
        rw [norm_mul]
        have hn1 : ‖(t : ℂ) ^ ((p : ℂ) - 1)‖ ≤ 1 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0'
          · by_cases h0 : (p : ℂ) - 1 = 0 <;> simp [h0]
          · rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0']
            simpa using Real.rpow_le_one ht.1 ht.2 (by linarith)
        have hn2 : ‖(1 - (t : ℂ)) ^ ((q : ℂ) - 1)‖ ≤ 1 := by
          rcases eq_or_lt_of_le ht.2 with rfl | ht1'
          · by_cases h0 : (q : ℂ) - 1 = 0 <;> simp [h0]
          · rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
            simpa using Real.rpow_le_one (by linarith [ht1']) (by linarith [ht.1]) (by linarith)
        calc ‖(t : ℂ) ^ ((p : ℂ) - 1)‖ * ‖(1 - (t : ℂ)) ^ ((q : ℂ) - 1)‖ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
  have hLHS : ‖Complex.betaIntegral (p : ℂ) (q : ℂ)‖ =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
    rw [hbeta, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg
        (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le)
        (Real.Gamma_pos_of_pos (by linarith)).le)]
  exact hLHS ▸ hnorm_b

private lemma exists_abs_inv_Gamma_Ioi_le :
    ∃ C > 0, ∀ {s : ℝ}, 0 < s → |(Real.Gamma s)⁻¹| ≤ C := by
  obtain ⟨C, hC⟩ := Real.exists_abs_inv_Gamma_le 1
  refine ⟨max C 1, by positivity, fun {s} hs ↦ ?_⟩
  rcases le_or_gt 1 s with hs1 | hs1
  · exact (hC s hs1).trans (le_max_left _ _)
  · rw [show (Real.Gamma s)⁻¹ = s * (Real.Gamma (s + 1))⁻¹ by
        rw [Real.Gamma_add_one hs.ne', mul_inv]; field_simp [hs.ne'], abs_mul, abs_of_pos hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1.le).trans
      ((hC (s + 1) (by linarith)).trans (le_max_left _ _))

private lemma add_pow_le_add_one_mul_pow (n₂ n₃ τ : ℕ) :
    (n₂ + n₃ : ℝ) ^ τ ≤ (n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (by nlinarith : n₂ + n₃ ≤ (n₂ + 1) * (n₃ + 1))) τ

private lemma summable_floor_mul_factorial_div_factorial_mul_pow {β R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 ≤ R) (τ : ℕ) :
    Summable fun n : ℕ ↦
      ((Nat.floor (β * n) + 1).factorial : ℝ) / (n.factorial : ℝ) * R ^ n * (n : ℝ) ^ τ := by
  let M : ℝ := max 1 R; let c : ℝ := (1 + β) / 2; let d : ℝ := 1 - c
  have hcβ : β < c := by dsimp [c]; linarith
  have hd : 0 < d := by dsimp [d, c]; linarith
  let K : ℕ := Nat.ceil (2 / d) + 1
  have hKd : 2 ≤ (K : ℝ) * d :=
    (div_le_iff₀ hd).mp ((Nat.le_ceil (2 / d)).trans (by norm_cast; omega))
  let A : ℝ := (4 * M) ^ K
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (K : ℝ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 / (c - β))
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge ((A + 1) / c)
  refine Summable.of_norm_bounded_eventually_nat
    (summable_pow_mul_geometric_of_norm_lt_one τ (r := (1 / 4 : ℝ)) (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop (max N₁ (max N₂ N₃))] with n hn
  have hn1 : (K : ℝ) ≤ n := hN₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hn2 : 2 / (c - β) ≤ n :=
    hN₂.trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn3 : (A + 1) / c ≤ n :=
    hN₃.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  let m : ℕ := Nat.floor (β * n) + 1; let k : ℕ := Nat.floor (d * n); let p : ℕ := n - k
  have hk_le_n : k ≤ n := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ d * n)).trans
      (by dsimp [d, c]; nlinarith [Nat.cast_nonneg (α := ℝ) n] : d * n ≤ n)
  have hm_le_p : m ≤ p := by
    have h1 : (m : ℝ) ≤ β * n + 1 := by
      dsimp [m]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ β * n)]
    have h2 : 2 ≤ (c - β) * n := by linarith [(div_le_iff₀ (sub_pos.mpr hcβ)).mp hn2]
    have h3 : (k : ℝ) ≤ d * n := Nat.floor_le (by positivity)
    exact_mod_cast (show (m : ℝ) ≤ ((n - k : ℕ) : ℝ) by
      rw [Nat.cast_sub hk_le_n]; dsimp [d, c] at h2 h3 ⊢; linarith)
  have hKk_ge_n : n ≤ K * k := by
    have h1 := Nat.sub_one_lt_floor (d * n)
    have h2 : (K : ℝ) * (d * n - 1) ≤ (K : ℝ) * k :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg K)
    exact_mod_cast (by push_cast; nlinarith : (n : ℝ) ≤ ((K * k : ℕ) : ℝ))
  have hp_ge_A : ∀ j ∈ Finset.Ico (p + 1) (n + 1), A ≤ (j : ℝ) := fun j hj ↦ by
    have h1 : (k : ℝ) ≤ d * n := Nat.floor_le (by positivity)
    have h2 : A + 1 ≤ c * n := by linarith [(div_le_iff₀ (by dsimp [c]; linarith)).mp hn3]
    have h3 : A ≤ (p : ℝ) := by dsimp [p]; rw [Nat.cast_sub hk_le_n]; dsimp [d] at h1; linarith
    have h4 : (p : ℝ) ≤ j := by exact_mod_cast (by have := (Finset.mem_Ico.mp hj).1; omega : p ≤ j)
    linarith
  have hfac_prod : m.factorial * (∏ j ∈ Finset.Ico (p + 1) (n + 1), j) ≤ n.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial m, ← Finset.prod_Ico_id_eq_factorial n]
    have hdisj : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (p + 1) (n + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Ico] at hj1 hj2; omega
    rw [← Finset.prod_union hdisj]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun j hj ↦ by simp only [Finset.mem_union, Finset.mem_Ico] at hj ⊢; omega)
      (fun j hj _ ↦ by simp only [Finset.mem_Ico] at hj; omega)
  have hM1 : 1 ≤ M := le_max_left 1 R
  have hprod_ge : (4 * M) ^ n ≤ ∏ j ∈ Finset.Ico (p + 1) (n + 1), (j : ℝ) := by
    calc (4 * M) ^ n ≤ (4 * M) ^ (K * k) := pow_le_pow_right₀ (by linarith) hKk_ge_n
      _ = A ^ k := by dsimp [A]; rw [pow_mul]
      _ = ∏ _ ∈ Finset.Ico (p + 1) (n + 1), A := by
          rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
      _ ≤ ∏ j ∈ Finset.Ico (p + 1) (n + 1), (j : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hp_ge_A
  have hfac_ge : (m.factorial : ℝ) * (4 * M) ^ n ≤ (n.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg _)).trans
      (by rw [← Nat.cast_prod, ← Nat.cast_mul]; exact_mod_cast hfac_prod)
  have hdiv_le : (m.factorial : ℝ) / (n.factorial : ℝ) * R ^ n ≤ (1 / 4 : ℝ) ^ n := by
    have h1 : (m.factorial : ℝ) / (n.factorial : ℝ) ≤ ((4 * M) ^ n)⁻¹ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      exact hfac_ge
    calc (m.factorial : ℝ) / (n.factorial : ℝ) * R ^ n ≤ ((4 * M) ^ n)⁻¹ * M ^ n :=
          mul_le_mul h1 (pow_le_pow_left₀ hR (le_max_right _ _) _) (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) ^ n := by
          rw [mul_pow, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero n (by positivity)),
            one_div, inv_pow]
  rw [Real.norm_of_nonneg (by positivity), mul_comm ((n : ℝ) ^ τ)]
  exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)

private lemma summable_floor_mul_factorial_add_one {β R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 ≤ R) (τ : ℕ) :
    Summable fun n : ℕ ↦
      ((Nat.floor (β * n) + 1).factorial : ℝ) / (n.factorial : ℝ) * R ^ n * (n + 1 : ℝ) ^ τ := by
  have h1 := summable_floor_mul_factorial_div_factorial_mul_pow hβ0 hβ1 hR τ
  have h0 := summable_floor_mul_factorial_div_factorial_mul_pow hβ0 hβ1 hR 0
  refine ((h1.mul_left ((2 : ℝ) ^ τ)).add (h0.mul_left 1)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hpow : (n + 1 : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (n : ℝ) ^ τ + 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have h2 : (n + 1 : ℝ) ^ τ ≤ (2 * (n : ℝ)) ^ τ :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at h2; linarith
  simp only [pow_zero, mul_one, one_mul]
  calc ((Nat.floor (β * n) + 1).factorial : ℝ) / (n.factorial : ℝ) * R ^ n * (n + 1 : ℝ) ^ τ
      ≤ ((Nat.floor (β * n) + 1).factorial : ℝ) / (n.factorial : ℝ) * R ^ n *
          ((2 : ℝ) ^ τ * (n : ℝ) ^ τ + 1) := by gcongr
    _ = _ := by ring

private lemma summable_add_one_pow_mul_pow_div_factorial {R : ℝ} (hR : 0 ≤ R) (τ : ℕ) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ τ * R ^ n / (n.factorial : ℝ) := by
  refine (summable_floor_mul_factorial_add_one le_rfl zero_lt_one hR τ).congr fun n ↦ ?_
  simp only [zero_mul, Nat.floor_zero, zero_add, Nat.factorial_one, Nat.cast_one]
  ring

private lemma summable_triple_product {f₁ f₂ f₃ : ℕ → ℝ}
    (hf₁ : Summable f₁) (hf₂ : Summable f₂) (hf₃ : Summable f₃)
    (h1 : ∀ n, 0 ≤ f₁ n) (h2 : ∀ n, 0 ≤ f₂ n) (h3 : ∀ n, 0 ≤ f₃ n) :
    Summable fun n : ℕ × ℕ × ℕ ↦ f₁ n.1 * f₂ n.2.1 * f₃ n.2.2 := by
  have h23 : Summable fun p : ℕ × ℕ ↦ f₂ p.1 * f₃ p.2 := hf₂.mul_of_nonneg hf₃ h2 h3
  exact (hf₁.mul_of_nonneg h23 h1 fun p ↦ mul_nonneg (h2 p.1) (h3 p.2)).congr
    fun ⟨_, _, _⟩ ↦ by ring

/-! ### Part 2: Bounds for `c^{(1)}`, `c^{(2)}`, and `c^{(3)}` triple series -/

private lemma abs_analyticLowerGammaSeries_le_of_dist {s z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 < δ)
    (hdist : ∀ k : ℕ, δ ≤ |s + k|) :
    |Real.analyticLowerGammaSeries s z| ≤ δ⁻¹ * Real.exp z := by
  have hexp : HasSum (fun k : ℕ ↦ δ⁻¹ * (z ^ k / (k.factorial : ℝ))) (δ⁻¹ * Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).mul_left δ⁻¹
  have hser := Real.hasSum_analyticLowerGammaSeries s z
  rw [← hser.tsum_eq]
  have hnorm_sum : Summable fun k : ℕ ↦ ‖(-z) ^ k / ((k.factorial : ℝ) * (s + k))‖ :=
    hexp.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hz, abs_mul,
        abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)]
      have hinv : |s + (k : ℝ)|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hdist k)
      calc z ^ k / ((k.factorial : ℝ) * |s + (k : ℝ)|)
          = |s + (k : ℝ)|⁻¹ * (z ^ k / (k.factorial : ℝ)) := by ring
        _ ≤ δ⁻¹ * (z ^ k / (k.factorial : ℝ)) := by gcongr
  calc |∑' k : ℕ, (-z) ^ k / ((k.factorial : ℝ) * (s + k))|
      ≤ ∑' k : ℕ, ‖(-z) ^ k / ((k.factorial : ℝ) * (s + k))‖ :=
        (Real.norm_eq_abs _).symm ▸ norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, δ⁻¹ * (z ^ k / (k.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum (fun k ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hz, abs_mul,
            abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)]
          have hinv : |s + (k : ℝ)|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hdist k)
          calc z ^ k / ((k.factorial : ℝ) * |s + (k : ℝ)|)
              = |s + (k : ℝ)|⁻¹ * (z ^ k / (k.factorial : ℝ)) := by ring
            _ ≤ δ⁻¹ * (z ^ k / (k.factorial : ℝ)) := by gcongr) hexp.summable
    _ = δ⁻¹ * Real.exp z := hexp.tsum_eq

private lemma tsOptionCoeffOne_eq_density_mul_series {βPos βNeg ubarLam y x₂ : ℝ}
    {n₁ n₂ n₃ : ℕ} (hn : 0 < n₂ + n₃) (hy : 0 < y) (hx₂ : 0 < x₂) :
    tsOptionCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ (-y) x₂ =
      tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y * y *
        Real.analyticLowerGammaSeries ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) (y * x₂) := by
  have hn' : ¬(n₂ = 0 ∧ n₃ = 0) := by omega
  rw [tsOptionCoeffOne_def, ite_eq_right hn', tsDensityCoeffOne_def, neg_neg,
    Real.analyticLowerGamma_of_pos_right _ (mul_pos hy hx₂), Real.mul_rpow hy.le hx₂.le]
  have hx_cancel : x₂ ^ (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃) *
      x₂ ^ ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) = 1 := by
    rw [← Real.rpow_add hx₂]; ring_nf; exact Real.rpow_zero x₂
  have hy_split : y ^ ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) =
      y ^ (-1 + (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) * y := by
    rw [show (n₁ : ℝ) - βPos * n₂ - βNeg * n₃ = (-1 + (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) + 1 by ring,
      Real.rpow_add hy, Real.rpow_one]
  calc _ = (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
            (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
              (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
            ubarLam ^ n₁ *
            (x₂ ^ (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃) *
              x₂ ^ ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃)) *
            y ^ ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) *
            Real.analyticLowerGammaSeries ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) (y * x₂) := by ring
    _ = _ := by rw [hx_cancel, mul_one, hy_split]; ring

private lemma tsOptionCoeffTwo_eq_density_mul_series {βPos βNeg ubarLam y x₂ : ℝ}
    {n₁ n₂ n₃ : ℕ} (hβPos : 0 < βPos) (hn : 0 < n₂ + n₃) (hy : 0 < y) (hx₂ : 0 < x₂) :
    tsOptionCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ (-y) x₂ =
      tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ y * y *
        Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (y * x₂) := by
  have hn' : ¬(n₂ = 0 ∧ n₃ = 0) := by omega
  have h1a : 0 < 1 + βPos * (n₂ : ℝ) := by positivity
  have hpoch : (ascPochhammer ℝ n₁).eval (1 + βPos * (n₂ : ℝ)) =
      Real.Gamma (1 + (n₁ : ℝ) + βPos * n₂) / Real.Gamma (1 + βPos * n₂) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (1 + βPos * (n₂ : ℝ)) (fun k hk ↦ by linarith),
      show 1 + βPos * (n₂ : ℝ) + n₁ = 1 + (n₁ : ℝ) + βPos * n₂ by ring]
  rw [tsOptionCoeffTwo_def, ite_eq_right hn', tsDensityCoeffTwo_def, hpoch, neg_neg,
    Real.analyticLowerGamma_of_pos_right _ (mul_pos hy hx₂), Real.mul_rpow hy.le hx₂.le]
  have hx_cancel : x₂ ^ (-1 - (n₁ : ℝ)) * x₂ ^ (1 + (n₁ : ℝ)) = 1 := by
    rw [← Real.rpow_add hx₂]; ring_nf; exact Real.rpow_zero x₂
  have hy_split : y ^ (1 + (n₁ : ℝ)) = y ^ n₁ * y := by
    rw [Real.rpow_add hy, Real.rpow_one, Real.rpow_natCast, mul_comm]
  calc _ = (Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) *
              Real.Gamma (1 + (n₁ : ℝ) + βPos * n₂) /
              (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
            ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) *
            (x₂ ^ (-1 - (n₁ : ℝ)) * x₂ ^ (1 + (n₁ : ℝ))) * y ^ (1 + (n₁ : ℝ)) *
            Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (y * x₂) := by ring
    _ = _ := by rw [hx_cancel, mul_one, hy_split]; ring

private lemma summable_tsDensityCoeffTwo_triple {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hdio : IsDiophantineBetaPair βPos βNeg) (hx : 0 < x) :
    let ubarLam := tsLamSum lamPos lamNeg
    Summable fun n : ℕ × ℕ × ℕ ↦
      ((-1 : ℝ) ^ (n.1 + n.2.1 + n.2.2) * tsScalePos αPos βPos ^ n.2.1 *
          tsScaleNeg αNeg βNeg ^ n.2.2 /
          ((n.1.factorial : ℝ) * n.2.1.factorial * n.2.2.factorial)) *
        tsDensityCoeffTwo βPos βNeg ubarLam n.1 n.2.1 n.2.2 x := by
  intro ubarLam
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, C, hC, τ, hbd⟩ := isDiophantineBetaPair_iff.mp hdio
  have hnr_eq := (isNonResonantBetaPair_iff.mp hdio.isNonResonant).2.2
  have haPos : 0 < tsScalePos αPos βPos := tsScalePos_pos hαPos hβPos0 hβPos1
  have haNeg : 0 < tsScaleNeg αNeg βNeg := tsScaleNeg_pos hαNeg hβNeg0 hβNeg1
  have hubar : 0 < ubarLam := tsLamSum_pos hlamPos hlamNeg
  let aPos := tsScalePos αPos βPos; let aNeg := tsScaleNeg αNeg βNeg
  let R : ℝ := max aPos aNeg * max 1 ubarLam
  let K : ℝ := Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹) * ubarLam
  have hdom : Summable fun n : ℕ × ℕ × ℕ ↦
      K * (((ubarLam * x) ^ n.1 / (n.1.factorial : ℝ)) *
        ((n.2.1 + 1 : ℝ) ^ τ * R ^ n.2.1 / (n.2.1.factorial : ℝ)) *
        ((n.2.2 + 1 : ℝ) ^ τ * R ^ n.2.2 / (n.2.2.factorial : ℝ))) :=
    (summable_triple_product (Real.summable_pow_div_factorial (ubarLam * x))
      (summable_add_one_pow_mul_pow_div_factorial (by positivity) τ)
      (summable_add_one_pow_mul_pow_div_factorial (by positivity) τ)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left K
  refine hdom.of_norm_bounded fun ⟨n₁, n₂, n₃⟩ ↦ ?_
  rcases eq_or_ne n₂ 0 with rfl | hn₂_ne
  · simp only [tsDensityCoeffTwo_def, Nat.cast_zero, mul_zero, Real.Gamma_zero, zero_mul, div_zero,
      mul_zero, norm_zero]; positivity
  rcases eq_or_ne n₃ 0 with rfl | hn₃_ne
  · simp only [tsDensityCoeffTwo_def, Nat.cast_zero, mul_zero, Real.Gamma_zero, mul_zero, div_zero,
      zero_mul, norm_zero]; positivity
  let a : ℝ := βPos * n₂; let b : ℝ := βNeg * n₃
  have ha : 0 < a := mul_pos hβPos0 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₂_ne)
  have hb : 0 < b := mul_pos hβNeg0 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₃_ne)
  have hS : 0 < n₂ + n₃ := by omega
  have hab : ∀ m : ℤ, a + b ≠ m := fun m h ↦ hnr_eq n₂ n₃ hS m (by dsimp [a, b] at h; linarith)
  have hG_m1 : |Real.Gamma (-1 - (n₁ : ℝ) - a - b)| =
      Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) := by
    have h := abs_Gamma_one_sub_eq (t := 2 + (n₁ : ℝ) + a + b) fun m hm ↦
      hab (m - 2 - n₁) (by push_cast; linarith)
    rw [show 1 - (2 + (n₁ : ℝ) + a + b) = -1 - (n₁ : ℝ) - a - b by ring,
      show Real.pi * (2 + (n₁ : ℝ) + a + b) =
        Real.pi * (a + b) + ((n₁ + 2 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
    exact h
  have hG1 : 0 < Real.Gamma (1 + (n₁ : ℝ) + a) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (2 + (n₁ : ℝ) + a + b) := Real.Gamma_pos_of_pos (by positivity)
  have hbeta := beta_gamma_div_le_one (p := 1 + (n₁ : ℝ) + a) (q := 1 + b)
    (by linarith [Nat.cast_nonneg (α := ℝ) n₁]) (by linarith)
  rw [show (1 + (n₁ : ℝ) + a) + (1 + b) = 2 + (n₁ : ℝ) + a + b by ring] at hbeta
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hbet : Real.Gamma (1 + (n₁ : ℝ) + a) * |(Real.Gamma (-b))⁻¹| /
      Real.Gamma (2 + (n₁ : ℝ) + a + b) ≤ 1 :=
    calc _ ≤ Real.Gamma (1 + (n₁ : ℝ) + a) * (Real.pi⁻¹ * Real.Gamma (1 + b)) /
            Real.Gamma (2 + (n₁ : ℝ) + a + b) := by gcongr; exact abs_inv_Gamma_neg_le hb
      _ = Real.pi⁻¹ * (Real.Gamma (1 + (n₁ : ℝ) + a) * Real.Gamma (1 + b) /
            Real.Gamma (2 + (n₁ : ℝ) + a + b)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hpi1 hbeta (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hsin' : Real.pi * |Real.sin (Real.pi * (a + b))|⁻¹ ≤
      Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ) :=
    calc Real.pi * |Real.sin (Real.pi * (a + b))|⁻¹
        ≤ Real.pi * ((2 * C)⁻¹ * (n₂ + n₃ : ℝ) ^ τ) := by
          gcongr; exact abs_sin_pi_mul_inv_le_dioph hC hbd hS
      _ ≤ Real.pi * ((2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ)) := by
          gcongr; exact add_pow_le_add_one_mul_pow n₂ n₃ τ
      _ = _ := by ring
  have hgam : Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) *
        Real.Gamma (1 + (n₁ : ℝ) + a) /
      (|Real.Gamma (-a) * Real.Gamma (1 + a)| * |Real.Gamma (-b)|) ≤
      Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ)) := by
    calc _ = |(Real.Gamma (1 + a) * Real.Gamma (-a))⁻¹| *
              (Real.pi * |Real.sin (Real.pi * (a + b))|⁻¹) *
              (Real.Gamma (1 + (n₁ : ℝ) + a) * |(Real.Gamma (-b))⁻¹| /
                Real.Gamma (2 + (n₁ : ℝ) + a + b)) := by
            rw [abs_of_pos hG2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
              mul_comm (Real.Gamma (-a)), abs_inv, abs_inv]; ring
      _ ≤ (Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ))) * 1 :=
            mul_le_mul (mul_le_mul (abs_inv_Gamma_add_one_mul_Gamma_neg_le a) hsin'
              (by positivity) (by positivity)) hbet (by positivity) (by positivity)
      _ = _ := mul_one _
  have hubar_pow : ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x ^ n₁ ≤
      ubarLam * (ubarLam * x) ^ n₁ * (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃ := by
    rw [show 1 + (n₁ : ℝ) + a + b = 1 + (n₁ : ℝ) + (a + b) by ring,
      Real.rpow_add hubar, Real.rpow_add hubar, Real.rpow_one, Real.rpow_natCast,
      Real.rpow_add hubar, mul_pow]
    have hpa : ubarLam ^ a ≤ (max 1 ubarLam) ^ n₂ :=
      (Real.rpow_le_rpow hubar.le (le_max_right _ _) ha.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
          (by dsimp [a]; nlinarith [hβPos1.le])).trans_eq (Real.rpow_natCast _ _))
    have hpb : ubarLam ^ b ≤ (max 1 ubarLam) ^ n₃ :=
      (Real.rpow_le_rpow hubar.le (le_max_right _ _) hb.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
          (by dsimp [b]; nlinarith [hβNeg1.le])).trans_eq (Real.rpow_natCast _ _))
    calc ubarLam * ubarLam ^ n₁ * (ubarLam ^ a * ubarLam ^ b) * x ^ n₁
        ≤ ubarLam * ubarLam ^ n₁ * ((max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃) * x ^ n₁ := by
          gcongr
      _ = _ := by ring
  dsimp only; rw [tsDensityCoeffTwo_def, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos haPos _),
    abs_of_pos (pow_pos haNeg _), abs_of_pos (by positivity : (0 : ℝ) <
      (n₁.factorial : ℝ) * n₂.factorial * n₃.factorial),
    show -βPos * (n₂ : ℝ) = -a by ring, show -βNeg * (n₃ : ℝ) = -b by ring,
    show (1 + βPos * (n₂ : ℝ) : ℝ) = 1 + a by rfl,
    show 1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃ = 1 + (n₁ : ℝ) + a + b by ring,
    abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hG1,
    abs_of_nonneg (Real.rpow_nonneg hubar.le _), abs_of_pos (pow_pos hx n₁), hG_m1]
  have haP : aPos ≤ max aPos aNeg := le_max_left _ _
  have haN : aNeg ≤ max aPos aNeg := le_max_right _ _
  calc (aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        ((Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) *
            Real.Gamma (1 + (n₁ : ℝ) + a) /
          (|Real.Gamma (-a) * Real.Gamma (1 + a)| * |Real.Gamma (-b)|)) *
          ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x ^ n₁)
      = (aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
          ((Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) *
              Real.Gamma (1 + (n₁ : ℝ) + a) /
            (|Real.Gamma (-a) * Real.Gamma (1 + a)| * |Real.Gamma (-b)|)) *
            (ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x ^ n₁)) := by ring
    _ ≤ ((max aPos aNeg) ^ n₂ * (max aPos aNeg) ^ n₃ /
            ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
          ((Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ))) *
            (ubarLam * (ubarLam * x) ^ n₁ * (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃)) := by
          gcongr
    _ = K * (((ubarLam * x) ^ n₁ / (n₁.factorial : ℝ)) *
          ((n₂ + 1 : ℝ) ^ τ * R ^ n₂ / (n₂.factorial : ℝ)) *
          ((n₃ + 1 : ℝ) ^ τ * R ^ n₃ / (n₃.factorial : ℝ))) := by
          dsimp only [K, R]; rw [mul_pow, mul_pow]; ring

private lemma summable_tsOptionCoeffThree_triple {αPos βPos lamPos αNeg βNeg lamNeg T x₂ : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hdio : IsDiophantineBetaPair βPos βNeg)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < tsLamSum lamPos lamNeg) :
    let ubarLam := tsLamSum lamPos lamNeg
    Summable fun n : ℕ × ℕ × ℕ ↦
      ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
        (tsScalePos αPos βPos * T) ^ n.2.1 * (tsScaleNeg αNeg βNeg * T) ^ n.2.2 *
        tsOptionCoeffThree βPos βNeg ubarLam n.1 n.2.1 n.2.2 x₂ := by
  intro ubarLam
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, C, hC, τ, hbd⟩ := isDiophantineBetaPair_iff.mp hdio
  have hnr_eq := (isNonResonantBetaPair_iff.mp hdio.isNonResonant).2.2
  have haPos : 0 < tsScalePos αPos βPos * T := mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) hT
  have haNeg : 0 < tsScaleNeg αNeg βNeg * T := mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) hT
  have hubar : 0 < ubarLam := tsLamSum_pos hlamPos hlamNeg
  obtain ⟨C_G, hC_G0, hC_G⟩ := exists_abs_inv_Gamma_Ioi_le
  let R₂ : ℝ := tsScalePos αPos βPos * T * max 1 ubarLam
  let R₃ : ℝ := tsScaleNeg αNeg βNeg * T * max 1 ubarLam
  let K : ℝ := Real.pi⁻¹ + Real.pi⁻¹ * (2 * C)⁻¹ + C_G * (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)
  have hK : 0 < K := by positivity
  let f : ℕ × ℕ × ℕ → ℝ := fun n ↦
    K * ((x₂ / ubarLam) ^ n.1 *
      ((n.2.1 + 1 : ℝ) ^ τ * R₂ ^ n.2.1 / (n.2.1.factorial : ℝ)) *
      (((Nat.floor (βNeg * n.2.2) + 1).factorial : ℝ) / (n.2.2.factorial : ℝ) *
        R₃ ^ n.2.2 * (n.2.2 + 1 : ℝ) ^ τ))
  have hf_sum : Summable f :=
    (summable_triple_product
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hubar).mpr hx₂_lt))
      (summable_add_one_pow_mul_pow_div_factorial (by positivity) τ)
      (summable_floor_mul_factorial_add_one hβNeg0.le hβNeg1 (by positivity) τ)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left K
  let C₀ : ℝ := |tsOptionCoeffThree βPos βNeg ubarLam 0 0 0 x₂|
  have h0_sum : Summable fun n : ℕ × ℕ × ℕ ↦ if n = (0, 0, 0) then C₀ else 0 :=
    summable_of_ne_finset_zero (s := {(0, 0, 0)}) fun n hn ↦ by simp_all
  refine (hf_sum.add h0_sum).of_norm_bounded fun ⟨n₁, n₂, n₃⟩ ↦ ?_
  by_cases h000 : n₁ = 0 ∧ n₂ = 0 ∧ n₃ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h000
    have hnn : 0 ≤ f (0, 0, 0) := by dsimp [f]; positivity
    simp only [Nat.factorial_zero, Nat.cast_one, add_zero, pow_zero, mul_one, div_one, one_mul,
      Real.norm_eq_abs, ↓reduceIte, C₀]
    linarith
  have hne_pt : (n₁, n₂, n₃) ≠ (0, 0, 0) := fun h ↦
    h000 ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩
  rw [ite_eq_right hne_pt, add_zero]
  rcases eq_or_ne n₃ 0 with rfl | hn₃_ne
  · dsimp only
    rw [tsOptionCoeffThree_def, ite_eq_right h000]
    simp only [Nat.cast_zero, mul_zero, Real.Gamma_zero, div_zero, zero_mul, mul_zero, norm_zero]
    dsimp [f]; positivity
  let a : ℝ := βPos * n₂; let b : ℝ := βNeg * n₃; let N : ℕ := n₂ + n₃
  have hb : 0 < b := mul_pos hβNeg0 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₃_ne)
  have hS : 0 < N := by dsimp [N]; omega
  have hab : ∀ m : ℤ, a + b ≠ m := fun m h ↦ hnr_eq n₂ n₃ hS m (by dsimp [a, b] at h; linarith)
  have hfac_ge1 : (1 : ℝ) ≤ ((Nat.floor b + 1).factorial : ℝ) := by
    exact_mod_cast (Nat.floor b + 1).factorial_pos
  have hN_pow1 : (1 : ℝ) ≤ (N : ℝ) ^ τ :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hGb_le : |(Real.Gamma (-b))⁻¹| ≤ Real.pi⁻¹ * Real.Gamma (1 + b) := abs_inv_Gamma_neg_le hb
  have hG1b_le : Real.Gamma (1 + b) ≤ ((Nat.floor b + 1).factorial : ℝ) :=
    Gamma_le_factorial_of_Icc (by linarith) (by linarith)
  have hsin : |Real.sin (Real.pi * (a + b))|⁻¹ ≤ (2 * C)⁻¹ * (N : ℝ) ^ τ := by
    simpa only [a, b, N, Nat.cast_add] using abs_sin_pi_mul_inv_le_dioph hC hbd hS
  have hgamma_ratio :
      |Real.Gamma ((n₁ : ℝ) - a - b) / (Real.Gamma (1 + (n₁ : ℝ) - a) * Real.Gamma (-b))| ≤
        K * (N : ℝ) ^ τ * ((Nat.floor b + 1).factorial : ℝ) := by
    rcases le_or_gt (1 + a + b) (n₁ : ℝ) with hbig | hlt
    · have hp1 : 1 ≤ (n₁ : ℝ) - a - b := by linarith
      have hq1 : 1 ≤ 1 + b := by linarith
      have hbeta := beta_gamma_div_le_one hp1 hq1
      rw [show (n₁ : ℝ) - a - b + (1 + b) = 1 + (n₁ : ℝ) - a by ring] at hbeta
      have hGnum : 0 < Real.Gamma ((n₁ : ℝ) - a - b) := Real.Gamma_pos_of_pos (by linarith)
      have hGden : 0 < Real.Gamma (1 + (n₁ : ℝ) - a) := Real.Gamma_pos_of_pos (by linarith)
      rw [abs_div, abs_mul, abs_of_pos hGnum, abs_of_pos hGden]
      calc Real.Gamma ((n₁ : ℝ) - a - b) / (Real.Gamma (1 + (n₁ : ℝ) - a) * |Real.Gamma (-b)|)
          = (Real.Gamma ((n₁ : ℝ) - a - b) / Real.Gamma (1 + (n₁ : ℝ) - a)) *
              |(Real.Gamma (-b))⁻¹| := by rw [abs_inv]; ring
        _ ≤ (Real.Gamma ((n₁ : ℝ) - a - b) / Real.Gamma (1 + (n₁ : ℝ) - a)) *
              (Real.pi⁻¹ * Real.Gamma (1 + b)) := by gcongr
        _ = Real.pi⁻¹ * (Real.Gamma ((n₁ : ℝ) - a - b) * Real.Gamma (1 + b) /
              Real.Gamma (1 + (n₁ : ℝ) - a)) := by ring
        _ ≤ Real.pi⁻¹ * 1 := by gcongr
        _ = Real.pi⁻¹ * 1 * 1 := by ring
        _ ≤ K * (N : ℝ) ^ τ * ((Nat.floor b + 1).factorial : ℝ) := by
            have : Real.pi⁻¹ ≤ K := by dsimp [K]; linarith [show (0 : ℝ) ≤
              Real.pi⁻¹ * (2 * C)⁻¹ + C_G * (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) by positivity]
            gcongr
    · rcases le_or_gt (1 + (n₁ : ℝ) - a) 0 with hneg | hpos
      · have ha_gt : 1 < a - (n₁ : ℝ) := by
          have hne : 1 + (n₁ : ℝ) - a ≠ 0 := fun h0 ↦ by
            rcases eq_or_ne n₂ 0 with rfl | hn₂_ne
            · dsimp [a] at h0; simp only [Nat.cast_zero, mul_zero, sub_zero] at h0
              linarith [Nat.cast_nonneg (α := ℝ) n₁]
            · exact hnr_eq n₂ 0 (by omega) ((1 + n₁ : ℕ) : ℤ) (by
                push_cast; dsimp [a] at h0; linarith)
          linarith [lt_of_le_of_ne hneg hne]
        have hGnum : |Real.Gamma ((n₁ : ℝ) - a - b)| =
            Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (1 + a + b - n₁)|) := by
          have h := abs_Gamma_one_sub_eq (t := 1 + a + b - n₁) fun m hm ↦
            hab (m + n₁ - 1) (by push_cast; linarith)
          rw [show 1 - (1 + a + b - (n₁ : ℝ)) = (n₁ : ℝ) - a - b by ring,
            show Real.pi * (1 + a + b - (n₁ : ℝ)) =
              Real.pi * (a + b) + (((1 - (n₁ : ℤ) : ℤ) : ℝ) * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at h
          exact h
        have hGden_inv : |(Real.Gamma (1 + (n₁ : ℝ) - a))⁻¹| ≤
            Real.pi⁻¹ * Real.Gamma (a - n₁) := by
          have h := abs_inv_Gamma_neg_le (b := a - n₁ - 1) (by linarith)
          rwa [show -(a - (n₁ : ℝ) - 1) = 1 + (n₁ : ℝ) - a by ring,
            show 1 + (a - (n₁ : ℝ) - 1) = a - (n₁ : ℝ) by ring] at h
        have hbeta := beta_gamma_div_le_one (p := a - n₁) (q := 1 + b) ha_gt.le (by linarith)
        rw [show a - (n₁ : ℝ) + (1 + b) = 1 + a + b - n₁ by ring] at hbeta
        have hGden2 : 0 < Real.Gamma (1 + a + b - n₁) := Real.Gamma_pos_of_pos (by linarith)
        rw [abs_div, abs_mul, hGnum, abs_of_pos hGden2]
        calc Real.pi / (|Real.sin (Real.pi * (a + b))| * Real.Gamma (1 + a + b - n₁)) /
              (|Real.Gamma (1 + (n₁ : ℝ) - a)| * |Real.Gamma (-b)|)
            = Real.pi * |Real.sin (Real.pi * (a + b))|⁻¹ *
                |(Real.Gamma (1 + (n₁ : ℝ) - a))⁻¹| * |(Real.Gamma (-b))⁻¹| /
                Real.Gamma (1 + a + b - n₁) := by rw [abs_inv, abs_inv]; ring
          _ ≤ Real.pi * ((2 * C)⁻¹ * (N : ℝ) ^ τ) * (Real.pi⁻¹ * Real.Gamma (a - n₁)) *
                (Real.pi⁻¹ * Real.Gamma (1 + b)) / Real.Gamma (1 + a + b - n₁) := by gcongr
          _ = (Real.pi⁻¹ * (2 * C)⁻¹ * (N : ℝ) ^ τ) *
                (Real.Gamma (a - n₁) * Real.Gamma (1 + b) / Real.Gamma (1 + a + b - n₁)) := by
                field_simp [Real.pi_ne_zero]
          _ ≤ (Real.pi⁻¹ * (2 * C)⁻¹ * (N : ℝ) ^ τ) * 1 := by gcongr
          _ ≤ K * (N : ℝ) ^ τ * ((Nat.floor b + 1).factorial : ℝ) := by
                have : Real.pi⁻¹ * (2 * C)⁻¹ ≤ K := by dsimp [K]; linarith [show (0 : ℝ) ≤
                  Real.pi⁻¹ + C_G * (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) by positivity]
                gcongr
      · have hGden_inv : |(Real.Gamma (1 + (n₁ : ℝ) - a))⁻¹| ≤ C_G := hC_G hpos
        have hGnum_le : |Real.Gamma ((n₁ : ℝ) - a - b)| ≤
            (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) * (N : ℝ) ^ τ := by
          have hs_ne : (n₁ : ℝ) - a - b ≠ 0 := fun h0 ↦ hab (n₁ : ℤ) (by push_cast; linarith)
          rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
          · have hGref : |Real.Gamma ((n₁ : ℝ) - a - b)| =
                Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (1 + a + b - n₁)|) := by
              have h := abs_Gamma_one_sub_eq (t := 1 + a + b - n₁) fun m hm ↦
                hab (m + n₁ - 1) (by push_cast; linarith)
              rw [show 1 - (1 + a + b - (n₁ : ℝ)) = (n₁ : ℝ) - a - b by ring,
                show Real.pi * (1 + a + b - (n₁ : ℝ)) =
                  Real.pi * (a + b) + (((1 - (n₁ : ℤ) : ℤ) : ℝ) * Real.pi) by push_cast; ring,
                Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
                one_mul] at h
              exact h
            have hC_s : |(Real.Gamma (1 + a + b - n₁))⁻¹| ≤ C_G := hC_G (by linarith)
            rw [hGref, div_eq_mul_inv, mul_inv,
              show |Real.Gamma (1 + a + b - n₁)|⁻¹ = |(Real.Gamma (1 + a + b - n₁))⁻¹| from
                (abs_inv _).symm]
            calc Real.pi * (|Real.sin (Real.pi * (a + b))|⁻¹ *
                    |(Real.Gamma (1 + a + b - n₁))⁻¹|)
                ≤ Real.pi * (((2 * C)⁻¹ * (N : ℝ) ^ τ) * C_G) := by gcongr
              _ = (Real.pi * (2 * C)⁻¹ * C_G) * (N : ℝ) ^ τ := by ring
              _ ≤ (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) * (N : ℝ) ^ τ := by
                  gcongr; linarith [inv_pos.mpr hC]
          · have hrec : Real.Gamma ((n₁ : ℝ) - a - b) =
                Real.Gamma ((n₁ : ℝ) - a - b + 1) / ((n₁ : ℝ) - a - b) := by
              rw [Real.Gamma_add_one hs_pos.ne', mul_div_cancel_left₀ _ hs_pos.ne']
            have hG1 : Real.Gamma ((n₁ : ℝ) - a - b + 1) ≤ 1 :=
              Gamma_le_one_of_Icc (by linarith) (by linarith)
            have hs_dist : C / (N : ℝ) ^ τ ≤ (n₁ : ℝ) - a - b := by
              have h := hbd n₂ n₃ hS (n₁ : ℤ)
              push_cast at h
              rw [show (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - (n₁ : ℝ) = -((n₁ : ℝ) - a - b) by
                dsimp [a, b]; ring, abs_neg, abs_of_pos hs_pos] at h
              dsimp [N]; push_cast; exact h
            rw [abs_of_pos (Real.Gamma_pos_of_pos hs_pos), hrec]
            calc Real.Gamma ((n₁ : ℝ) - a - b + 1) / ((n₁ : ℝ) - a - b)
                ≤ 1 / (C / (N : ℝ) ^ τ) := div_le_div₀ zero_le_one hG1 (by positivity) hs_dist
              _ = C⁻¹ * (N : ℝ) ^ τ := by rw [one_div, inv_div, div_eq_mul_inv, mul_comm]
              _ ≤ (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) * (N : ℝ) ^ τ := by
                  gcongr; linarith [show (0 : ℝ) ≤ Real.pi * (2 * C)⁻¹ * C_G by positivity]
        have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
        rw [abs_div, abs_mul]
        calc |Real.Gamma ((n₁ : ℝ) - a - b)| / (|Real.Gamma (1 + (n₁ : ℝ) - a)| * |Real.Gamma (-b)|)
            = |Real.Gamma ((n₁ : ℝ) - a - b)| * |(Real.Gamma (1 + (n₁ : ℝ) - a))⁻¹| *
                |(Real.Gamma (-b))⁻¹| := by rw [abs_inv, abs_inv]; ring
          _ ≤ ((C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) * (N : ℝ) ^ τ) * C_G *
                (Real.pi⁻¹ * ((Nat.floor b + 1).factorial : ℝ)) := by
                gcongr; exact hGb_le.trans (by gcongr)
          _ ≤ ((C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) * (N : ℝ) ^ τ) * C_G *
                (1 * ((Nat.floor b + 1).factorial : ℝ)) := by gcongr
          _ = (C_G * (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) * (N : ℝ) ^ τ *
                ((Nat.floor b + 1).factorial : ℝ) := by ring
          _ ≤ K * (N : ℝ) ^ τ * ((Nat.floor b + 1).factorial : ℝ) := by
                have : C_G * (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) ≤ K := by
                  dsimp [K]; linarith [show (0 : ℝ) ≤ Real.pi⁻¹ + Real.pi⁻¹ * (2 * C)⁻¹ by
                    positivity]
                gcongr
  have hpow_split : ubarLam ^ (-(n₁ : ℝ) + a + b) * x₂ ^ n₁ ≤
      (x₂ / ubarLam) ^ n₁ * (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃ := by
    rw [show -(n₁ : ℝ) + a + b = (-(n₁ : ℝ)) + (a + b) by ring, Real.rpow_add hubar,
      Real.rpow_neg hubar.le, Real.rpow_natCast, Real.rpow_add hubar, div_pow, div_eq_mul_inv]
    have hpa : ubarLam ^ a ≤ (max 1 ubarLam) ^ n₂ :=
      (Real.rpow_le_rpow hubar.le (le_max_right _ _) (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
          (by dsimp [a]; nlinarith [hβPos1.le])).trans_eq (Real.rpow_natCast _ _))
    have hpb : ubarLam ^ b ≤ (max 1 ubarLam) ^ n₃ :=
      (Real.rpow_le_rpow hubar.le (le_max_right _ _) hb.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
          (by dsimp [b]; nlinarith [hβNeg1.le])).trans_eq (Real.rpow_natCast _ _))
    calc (ubarLam ^ n₁)⁻¹ * (ubarLam ^ a * ubarLam ^ b) * x₂ ^ n₁
        ≤ (ubarLam ^ n₁)⁻¹ * ((max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃) * x₂ ^ n₁ := by gcongr
      _ = _ := by ring
  dsimp only [f]
  rw [tsOptionCoeffThree_def, ite_eq_right h000, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (pow_pos haPos _),
    abs_of_pos (pow_pos haNeg _), abs_of_pos (by positivity : (0 : ℝ) <
      (n₂.factorial : ℝ) * n₃.factorial),
    abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hubar _), abs_of_pos (pow_pos hx₂ _)]
  have hN_split : (N : ℝ) ^ τ ≤ (n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ := by
    dsimp [N]; push_cast; exact add_pow_le_add_one_mul_pow n₂ n₃ τ
  calc 1 / ((n₂.factorial : ℝ) * n₃.factorial) * (tsScalePos αPos βPos * T) ^ n₂ *
        (tsScaleNeg αNeg βNeg * T) ^ n₃ *
        (|Real.Gamma ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
            (Real.Gamma (1 + (n₁ : ℝ) - βPos * n₂) * Real.Gamma (-βNeg * n₃))| *
          ubarLam ^ (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * x₂ ^ n₁)
      = ((tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ /
            ((n₂.factorial : ℝ) * n₃.factorial)) *
          |Real.Gamma ((n₁ : ℝ) - a - b) / (Real.Gamma (1 + (n₁ : ℝ) - a) * Real.Gamma (-b))| *
          (ubarLam ^ (-(n₁ : ℝ) + a + b) * x₂ ^ n₁) := by dsimp [a, b]; ring
    _ ≤ ((tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ /
            ((n₂.factorial : ℝ) * n₃.factorial)) *
          (K * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ) * ((Nat.floor b + 1).factorial : ℝ)) *
          ((x₂ / ubarLam) ^ n₁ * (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃) := by
          gcongr; exact hgamma_ratio.trans (by gcongr)
    _ = K * ((x₂ / ubarLam) ^ n₁ * ((n₂ + 1 : ℝ) ^ τ * R₂ ^ n₂ / (n₂.factorial : ℝ)) *
          (((Nat.floor (βNeg * n₃) + 1).factorial : ℝ) / (n₃.factorial : ℝ) *
            R₃ ^ n₃ * (n₃ + 1 : ℝ) ^ τ)) := by
          dsimp only [R₂, R₃, b]; rw [mul_pow, mul_pow]; ring

/-! ### Part 3: Master triple-series convergence (`IsDiophantineBetaPair`) -/

/-- Under `IsDiophantineBetaPair βPos βNeg`, the option-pricing triple series over
`(n₁, n₂, n₃) ∈ ℕ³` is unconditionally summable for all $0 < x_2 < \underline{\lambda}$ and
$y > 0$. -/
theorem summable_tsOptionSeries_triple {αPos βPos lamPos αNeg βNeg lamNeg T y x₂ : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hdio : IsDiophantineBetaPair βPos βNeg)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < tsLamSum lamPos lamNeg) (hy : 0 < y) :
    Summable fun n : ℕ × ℕ × ℕ ↦
      tsOptionSeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) T
        n.1 n.2.1 n.2.2 (-y) x₂ := by
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, C, hC, τ, hbd⟩ := isDiophantineBetaPair_iff.mp hdio
  let ubarLam := tsLamSum lamPos lamNeg
  have hsum_dens := (summable_tsDensity_triple_series (αPos := 2 * αPos * T) (αNeg := 2 * αNeg * T)
    (by positivity) hlamPos (by positivity) hlamNeg hdio hy).norm
  have hsum_d2 := (summable_tsDensityCoeffTwo_triple (αPos := 2 * αPos * T) (αNeg := 2 * αNeg * T)
    (by positivity) hlamPos (by positivity) hlamNeg hdio hy).norm
  have hscale_pos : tsScalePos (2 * αPos * T) βPos = 2 * (tsScalePos αPos βPos * T) := by
    rw [tsScalePos_def, tsScalePos_def]; ring
  have hscale_neg : tsScaleNeg (2 * αNeg * T) βNeg = 2 * (tsScaleNeg αNeg βNeg * T) := by
    rw [tsScaleNeg_def, tsScaleNeg_def]; ring
  have hsum_d1_norm : Summable fun n : ℕ × ℕ × ℕ ↦
      ‖((-1 : ℝ) ^ (n.1 + n.2.1 + n.2.2) * tsScalePos (2 * αPos * T) βPos ^ n.2.1 *
          tsScaleNeg (2 * αNeg * T) βNeg ^ n.2.2 /
          ((n.1.factorial : ℝ) * n.2.1.factorial * n.2.2.factorial)) *
        tsDensityCoeffOne βPos βNeg ubarLam n.1 n.2.1 n.2.2 y‖ := by
    refine (hsum_dens.add hsum_d2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hsub : ((-1 : ℝ) ^ (n.1 + n.2.1 + n.2.2) * tsScalePos (2 * αPos * T) βPos ^ n.2.1 *
          tsScaleNeg (2 * αNeg * T) βNeg ^ n.2.2 /
          ((n.1.factorial : ℝ) * n.2.1.factorial * n.2.2.factorial)) *
        tsDensityCoeffOne βPos βNeg ubarLam n.1 n.2.1 n.2.2 y =
        tsDensitySeriesTerm (2 * αPos * T) βPos (2 * αNeg * T) βNeg ubarLam n.1 n.2.1 n.2.2 y -
          ((-1 : ℝ) ^ (n.1 + n.2.1 + n.2.2) * tsScalePos (2 * αPos * T) βPos ^ n.2.1 *
            tsScaleNeg (2 * αNeg * T) βNeg ^ n.2.2 /
            ((n.1.factorial : ℝ) * n.2.1.factorial * n.2.2.factorial)) *
          tsDensityCoeffTwo βPos βNeg ubarLam n.1 n.2.1 n.2.2 y := by
      rw [tsDensitySeriesTerm_def]; ring
    rw [hsub]; exact norm_sub_le _ _
  obtain ⟨Mτ, hMτ⟩ := (summable_pow_mul_geometric_of_norm_lt_one τ (r := (1 / 2 : ℝ))
    (by norm_num)).tendsto_atTop_zero.bddAbove_range
  let M : ℝ := max Mτ 1
  have hM_ge : ∀ N : ℕ, (N : ℝ) ^ τ * (1 / 2 : ℝ) ^ N ≤ M := fun N ↦
    (hMτ ⟨N, rfl⟩).trans (le_max_left _ _)
  let C₁ : ℝ := y * C⁻¹ * Real.exp (y * x₂) * M
  let C₂ : ℝ := y * Real.exp (y * x₂)
  let K₀ : ℝ := |tsOptionCoeffOne βPos βNeg ubarLam 0 0 0 (-y) x₂|
  have h0_sum : Summable fun n : ℕ × ℕ × ℕ ↦ if n = (0, 0, 0) then K₀ else 0 :=
    summable_of_ne_finset_zero (s := {(0, 0, 0)}) fun n hn ↦ by simp_all
  have hsum_c1 : Summable fun n : ℕ × ℕ × ℕ ↦
      ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
        (tsScalePos αPos βPos * T) ^ n.2.1 * (tsScaleNeg αNeg βNeg * T) ^ n.2.2 *
        (((-1 : ℝ) ^ n.1 / (n.1.factorial : ℝ)) *
          tsOptionCoeffOne βPos βNeg ubarLam n.1 n.2.1 n.2.2 (-y) x₂) := by
    refine ((hsum_d1_norm.mul_left C₁).add h0_sum).of_norm_bounded fun ⟨n₁, n₂, n₃⟩ ↦ ?_
    rcases eq_or_ne (n₂ + n₃) 0 with hN0 | hN_ne
    · have hn₂ : n₂ = 0 := by omega
      have hn₃ : n₃ = 0 := by omega
      subst hn₂; subst hn₃
      rcases eq_or_ne n₁ 0 with rfl | hn₁
      · simp only [Nat.factorial_zero, Nat.cast_one, add_zero, pow_zero, mul_one, div_one, one_mul,
          Real.norm_eq_abs, ↓reduceIte, K₀]
        exact le_add_of_nonneg_left (mul_nonneg (by dsimp [C₁, M]; positivity) (abs_nonneg _))
      · simp only [tsOptionCoeffOne_n2_zero_n3_zero, ite_eq_right hn₁, mul_zero, norm_zero]
        exact add_nonneg (mul_nonneg (by dsimp [C₁, M]; positivity) (norm_nonneg _))
          (by split_ifs <;> positivity)
    have hS : 0 < n₂ + n₃ := Nat.pos_of_ne_zero hN_ne
    have hne0 : (n₁, n₂, n₃) ≠ (0, 0, 0) := fun h ↦ by
      rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; omega
    dsimp only
    rw [ite_eq_right hne0, add_zero, tsOptionCoeffOne_eq_density_mul_series hS hy hx₂]
    have hser_bd : |Real.analyticLowerGammaSeries ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) (y * x₂)| ≤
        C⁻¹ * ((n₂ + n₃ : ℕ) : ℝ) ^ τ * Real.exp (y * x₂) := by
      have h := abs_analyticLowerGammaSeries_le_of_dist (s := (n₁ : ℝ) - βPos * n₂ - βNeg * n₃)
        (z := y * x₂) (δ := C / ((n₂ + n₃ : ℕ) : ℝ) ^ τ) (by positivity) (by positivity) fun k ↦ by
          have hb := hbd n₂ n₃ hS ((n₁ + k : ℕ) : ℤ)
          push_cast at hb
          rw [show (n₁ : ℝ) - βPos * n₂ - βNeg * n₃ + k =
              -((n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - ((n₁ : ℝ) + k)) by ring, abs_neg]
          simpa only [Nat.cast_add] using hb
      rwa [inv_div, div_eq_mul_inv, mul_comm (((n₂ + n₃ : ℕ) : ℝ) ^ τ)] at h
    have haP : 0 < tsScalePos αPos βPos * T := mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) hT
    have haN : 0 < tsScaleNeg αNeg βNeg * T := mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) hT
    have hfac_eq : ‖((-1 : ℝ) ^ (n₁ + n₂ + n₃) * tsScalePos (2 * αPos * T) βPos ^ n₂ *
          tsScaleNeg (2 * αNeg * T) βNeg ^ n₃ /
          ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y‖ =
        (2 : ℝ) ^ (n₂ + n₃) * ((tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ /
          ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
          |tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y| := by
      rw [hscale_pos, hscale_neg, mul_pow 2, mul_pow 2, Real.norm_eq_abs, abs_mul, abs_div,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n₂ * (tsScalePos αPos βPos * T) ^ n₂),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n₃ * (tsScaleNeg αNeg βNeg * T) ^ n₃),
        abs_of_pos (by positivity : (0 : ℝ) < (n₁.factorial : ℝ) * n₂.factorial * n₃.factorial),
        pow_add]
      ring
    rw [hfac_eq]
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n₂.factorial : ℝ) * n₃.factorial),
      abs_of_pos haP, abs_of_pos haN,
      abs_of_pos (by positivity : (0 : ℝ) < (n₁.factorial : ℝ)), abs_of_pos hy]
    have h2inv : (1 / 2 : ℝ) ^ (n₂ + n₃) * (2 : ℝ) ^ (n₂ + n₃) = 1 := by
      rw [← mul_pow]; norm_num
    calc 1 / ((n₂.factorial : ℝ) * n₃.factorial) * (tsScalePos αPos βPos * T) ^ n₂ *
          (tsScaleNeg αNeg βNeg * T) ^ n₃ *
          (1 / (n₁.factorial : ℝ) *
            (|tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y| * y *
              |Real.analyticLowerGammaSeries ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) (y * x₂)|))
        ≤ 1 / ((n₂.factorial : ℝ) * n₃.factorial) * (tsScalePos αPos βPos * T) ^ n₂ *
            (tsScaleNeg αNeg βNeg * T) ^ n₃ *
            (1 / (n₁.factorial : ℝ) *
              (|tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y| * y *
                (C⁻¹ * ((n₂ + n₃ : ℕ) : ℝ) ^ τ * Real.exp (y * x₂)))) := by gcongr
      _ = y * C⁻¹ * Real.exp (y * x₂) *
            (((n₂ + n₃ : ℕ) : ℝ) ^ τ * (1 / 2 : ℝ) ^ (n₂ + n₃)) *
            ((2 : ℝ) ^ (n₂ + n₃) * ((tsScalePos αPos βPos * T) ^ n₂ *
              (tsScaleNeg αNeg βNeg * T) ^ n₃ /
              ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
              |tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y|) := by
            symm
            trans ((1 / 2 : ℝ) ^ (n₂ + n₃) * (2 : ℝ) ^ (n₂ + n₃)) *
              (1 / ((n₂.factorial : ℝ) * n₃.factorial) * (tsScalePos αPos βPos * T) ^ n₂ *
                (tsScaleNeg αNeg βNeg * T) ^ n₃ *
                (1 / (n₁.factorial : ℝ) *
                  (|tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y| * y *
                    (C⁻¹ * ((n₂ + n₃ : ℕ) : ℝ) ^ τ * Real.exp (y * x₂)))))
            · ring
            · rw [h2inv, one_mul]
      _ ≤ C₁ * ((2 : ℝ) ^ (n₂ + n₃) * ((tsScalePos αPos βPos * T) ^ n₂ *
            (tsScaleNeg αNeg βNeg * T) ^ n₃ /
            ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
            |tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ y|) := by
            dsimp only [C₁]; gcongr; exact hM_ge (n₂ + n₃)
  have hsum_c2 : Summable fun n : ℕ × ℕ × ℕ ↦
      ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
        (tsScalePos αPos βPos * T) ^ n.2.1 * (tsScaleNeg αNeg βNeg * T) ^ n.2.2 *
        (((-1 : ℝ) ^ n.1 / (n.1.factorial : ℝ)) *
          tsOptionCoeffTwo βPos βNeg ubarLam n.1 n.2.1 n.2.2 (-y) x₂) := by
    refine (hsum_d2.mul_left C₂).of_norm_bounded fun ⟨n₁, n₂, n₃⟩ ↦ ?_
    rcases eq_or_ne (n₂ + n₃) 0 with hN0 | hN_ne
    · have hn₂ : n₂ = 0 := by omega
      have hn₃ : n₃ = 0 := by omega
      subst hn₂; subst hn₃
      simp only [tsOptionCoeffTwo_n2_zero_n3_zero, mul_zero, norm_zero]
      exact mul_nonneg (by dsimp [C₂]; positivity) (norm_nonneg _)
    have hS : 0 < n₂ + n₃ := Nat.pos_of_ne_zero hN_ne
    dsimp only
    rw [tsOptionCoeffTwo_eq_density_mul_series hβPos0 hS hy hx₂]
    have hser_bd : |Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (y * x₂)| ≤ Real.exp (y * x₂) := by
      simpa only [inv_one, one_mul] using
        abs_analyticLowerGammaSeries_le_of_dist (s := 1 + (n₁ : ℝ)) (z := y * x₂) (δ := 1)
          (by positivity) one_pos fun k ↦ by
            rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + (n₁ : ℝ) + k)]
            linarith [Nat.cast_nonneg (α := ℝ) n₁, Nat.cast_nonneg (α := ℝ) k]
    have haP : 0 < tsScalePos αPos βPos * T := mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) hT
    have haN : 0 < tsScaleNeg αNeg βNeg * T := mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) hT
    have hfac_eq : ‖((-1 : ℝ) ^ (n₁ + n₂ + n₃) * tsScalePos (2 * αPos * T) βPos ^ n₂ *
          tsScaleNeg (2 * αNeg * T) βNeg ^ n₃ /
          ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ y‖ =
        (2 : ℝ) ^ (n₂ + n₃) * ((tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ /
          ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
          |tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ y| := by
      rw [hscale_pos, hscale_neg, mul_pow 2, mul_pow 2, Real.norm_eq_abs, abs_mul, abs_div,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n₂ * (tsScalePos αPos βPos * T) ^ n₂),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n₃ * (tsScaleNeg αNeg βNeg * T) ^ n₃),
        abs_of_pos (by positivity : (0 : ℝ) < (n₁.factorial : ℝ) * n₂.factorial * n₃.factorial),
        pow_add]
      ring
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n₂ + n₃) := one_le_pow₀ (by norm_num)
    rw [hfac_eq]
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n₂.factorial : ℝ) * n₃.factorial),
      abs_of_pos haP, abs_of_pos haN,
      abs_of_pos (by positivity : (0 : ℝ) < (n₁.factorial : ℝ)), abs_of_pos hy]
    calc 1 / ((n₂.factorial : ℝ) * n₃.factorial) * (tsScalePos αPos βPos * T) ^ n₂ *
          (tsScaleNeg αNeg βNeg * T) ^ n₃ *
          (1 / (n₁.factorial : ℝ) *
            (|tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ y| * y *
              |Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (y * x₂)|))
        ≤ 1 / ((n₂.factorial : ℝ) * n₃.factorial) * (tsScalePos αPos βPos * T) ^ n₂ *
            (tsScaleNeg αNeg βNeg * T) ^ n₃ *
            (1 / (n₁.factorial : ℝ) *
              (|tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ y| * y * Real.exp (y * x₂))) := by
            gcongr
      _ = C₂ * (1 * ((tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ /
            ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
            |tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ y|) := by dsimp [C₂]; ring
      _ ≤ C₂ * ((2 : ℝ) ^ (n₂ + n₃) * ((tsScalePos αPos βPos * T) ^ n₂ *
            (tsScaleNeg αNeg βNeg * T) ^ n₃ /
            ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
            |tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ y|) := by gcongr
  have hsum_c3 := summable_tsOptionCoeffThree_triple hαPos hlamPos hαNeg hlamNeg hT hdio hx₂ hx₂_lt
  refine ((hsum_c1.add hsum_c2).add hsum_c3).congr fun ⟨n₁, n₂, n₃⟩ ↦ ?_
  dsimp only; rw [tsOptionSeriesTerm_def, tsOptionCoeff_def]; ring

private lemma hasSum_triple_of_summable_of_iterated {f : ℕ × ℕ × ℕ → ℝ} {L : ℝ}
    (hsum : Summable f)
    (hiter : HasSum (fun n₂ : ℕ ↦ ∑' n₃ : ℕ, ∑' n₁ : ℕ, f (n₁, n₂, n₃)) L) :
    HasSum f L := by
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × ℕ × ℕ :=
    ⟨fun p ↦ (p.2.2, p.1, p.2.1), fun n ↦ (n.2.1, (n.2.2, n.1)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hfe : HasSum (f ∘ e) (∑' n : ℕ × ℕ × ℕ, f n) := e.hasSum_iff.mpr hsum.hasSum
  have hiter' : HasSum (fun n₂ : ℕ ↦ ∑' n₃ : ℕ, ∑' n₁ : ℕ, f (n₁, n₂, n₃))
      (∑' n : ℕ × ℕ × ℕ, f n) := by
    refine (hfe.prod_fiberwise fun n₂ ↦ (hfe.summable.prod_factor n₂).hasSum).congr_fun fun n₂ ↦ ?_
    exact ((hfe.summable.prod_factor n₂).tsum_prod' fun n₃ ↦
      (hfe.summable.prod_factor n₂).prod_factor n₃).symm
  rw [← hiter'.unique hiter]
  exact hsum.hasSum

/-- Master triple-series `HasSum` theorem over `(n₁, n₂, n₃) ∈ ℕ³` under `IsDiophantineBetaPair`. -/
theorem hasSum_tsOptionSeries_triple {αPos βPos lamPos αNeg βNeg lamNeg T y x₂ : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hdio : IsDiophantineBetaPair βPos βNeg)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < tsLamSum lamPos lamNeg) (hy : 0 < y) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    HasSum (fun n : ℕ × ℕ × ℕ ↦
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n.1 n.2.1 n.2.2 (-y) x₂)
      (Real.exp (-γ * T) *
        (Real.exp (T * (γ - tsScalePos αPos βPos * x₂ ^ βPos -
            tsScaleNeg αNeg βNeg * (ubarLam - x₂) ^ βNeg)) -
          ∫ t in Set.Ioi y, Real.exp ((lamPos - x₂) * t) *
            tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg t)) :=
  hasSum_triple_of_summable_of_iterated
    (summable_tsOptionSeries_triple hαPos hlamPos hαNeg hlamNeg hT hdio hx₂ hx₂_lt hy)
    (hasSum_tsOptionSeries_fiber hαPos hlamPos hαNeg hlamNeg hT hdio.isNonResonant hx₂ hx₂_lt hy)

/-! ### Part 4: Unconditional triple-series pricing formulas (Props 4.3–4.5, Remarks 6–7) -/

/-- **Proposition 4.3**, unconditional triple-series `HasSum` over
$\mathbb{N}^3$ for $k < 0$ under `IsDiophantineBetaPair`. -/
theorem hasSum_tsCNPrice_triple_series {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ × ℕ × ℕ ↦ Real.exp ((γ - r) * T) *
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n.1 n.2.1 n.2.2 k lamPos)
      (Real.exp (-r * T) - tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ k
  have hsum := (summable_tsOptionSeries_triple hαPos hlamPos hαNeg hlamNeg hT hdio
    hlamPos (by rw [tsLamSum_def]; linarith) (neg_pos.mpr hk)).mul_left (Real.exp ((γ - r) * T))
  have hiter := hasSum_tsCNPrice_series (S₀ := S₀) (K := K) (r := r) (q := q) (ζ := ζ)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio.isNonResonant hk
  refine hasSum_triple_of_summable_of_iterated (by simpa only [neg_neg] using hsum) ?_
  simpa only [tsum_mul_left] using hiter

/-- **Proposition 4.3**, unconditional triple `tsum` over
$\mathbb{N}^3$ for $k < 0$. -/
theorem tsCNPrice_eq_tsum_triple {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp (-r * T) - Real.exp ((γ - r) * T) * ∑' n : ℕ × ℕ × ℕ,
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n.1 n.2.1 n.2.2 k lamPos := by
  intro ubarLam γ k
  have h := (hasSum_tsCNPrice_triple_series (S₀ := S₀) (K := K) (r := r) (q := q) (ζ := ζ)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk).tsum_eq
  rw [tsum_mul_left] at h; linarith

/-- **Remark 6**, unconditional triple-series `HasSum` over
$\mathbb{N}^3$ for $k > 0$. -/
theorem hasSum_tsCNPrice_pos_moneyness_triple_series
    {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q ζ T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ × ℕ × ℕ ↦ Real.exp ((γ - r) * T) *
        tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n.1 n.2.1 n.2.2 (-k) lamNeg)
      (tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ k
  have hsum := (summable_tsOptionSeries_triple hαNeg hlamNeg hαPos hlamPos hT hdio.symm
    hlamNeg (by rw [tsLamSum_def]; linarith) hk).mul_left (Real.exp ((γ - r) * T))
  rw [show tsLamSum lamNeg lamPos = ubarLam by
    dsimp [ubarLam]; rw [tsLamSum_def, tsLamSum_def]; ring] at hsum
  have hiter := hasSum_tsCNPrice_pos_moneyness_series (S₀ := S₀) (K := K) (r := r) (q := q)
    (ζ := ζ) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio.isNonResonant hk
  refine hasSum_triple_of_summable_of_iterated hsum ?_
  simpa only [tsum_mul_left] using hiter

/-- **Remark 6**, unconditional triple `tsum` over
$\mathbb{N}^3$ for $k > 0$. -/
theorem tsCNPrice_pos_moneyness_eq_tsum_triple
    {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg)
    (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q ζ T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      Real.exp ((γ - r) * T) * ∑' n : ℕ × ℕ × ℕ,
        tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n.1 n.2.1 n.2.2 (-k) lamNeg := by
  intro ubarLam γ k
  have h := (hasSum_tsCNPrice_pos_moneyness_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    (ζ := ζ) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk).tsum_eq
  rw [tsum_mul_left] at h; exact h.symm

/-- **Proposition 4.4**, unconditional triple-series `HasSum` over
$\mathbb{N}^3$ for $k < 0$ and $\lambda_+ > 1$. -/
theorem hasSum_tsANPrice_triple_series {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ × ℕ × ℕ ↦ K * Real.exp (k + (γ - r) * T) *
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n.1 n.2.1 n.2.2 k (lamPos - 1))
      (K * Real.exp (k - (ζ + r) * T) -
        tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  have hsum := (summable_tsOptionSeries_triple hαPos (zero_lt_one.trans hlamPos) hαNeg hlamNeg hT
    hdio (sub_pos.mpr hlamPos) (by rw [tsLamSum_def]; linarith)
    (neg_pos.mpr hk)).mul_left (K * Real.exp (k + (γ - r) * T))
  have hiter := hasSum_tsANPrice_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio.isNonResonant hk
  refine hasSum_triple_of_summable_of_iterated (by simpa only [neg_neg] using hsum) ?_
  simpa only [tsum_mul_left] using hiter

/-- **Proposition 4.4**, unconditional triple `tsum` over
$\mathbb{N}^3$ for $k < 0$ and $\lambda_+ > 1$. -/
theorem tsANPrice_eq_tsum_triple {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (k - (ζ + r) * T) - K * Real.exp (k + (γ - r) * T) * ∑' n : ℕ × ℕ × ℕ,
        tsOptionSeriesTerm αPos βPos αNeg βNeg ubarLam T n.1 n.2.1 n.2.2 k (lamPos - 1) := by
  intro ubarLam γ ζ k
  have h := (hasSum_tsANPrice_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk).tsum_eq
  rw [tsum_mul_left] at h; linarith

/-- **Remark 7**, unconditional triple-series `HasSum` over
$\mathbb{N}^3$ for $k > 0$ and $\lambda_+ > 1$. -/
theorem hasSum_tsANPrice_pos_moneyness_triple_series
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ × ℕ × ℕ ↦ K * Real.exp (k + (γ - r) * T) *
        tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n.1 n.2.1 n.2.2 (-k) (lamNeg + 1))
      (tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  have hsum := (summable_tsOptionSeries_triple hαNeg hlamNeg hαPos (zero_lt_one.trans hlamPos) hT
    hdio.symm (by linarith : 0 < lamNeg + 1) (by rw [tsLamSum_def]; linarith) hk).mul_left
    (K * Real.exp (k + (γ - r) * T))
  rw [show tsLamSum lamNeg lamPos = ubarLam by
    dsimp [ubarLam]; rw [tsLamSum_def, tsLamSum_def]; ring] at hsum
  have hiter := hasSum_tsANPrice_pos_moneyness_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio.isNonResonant hk
  refine hasSum_triple_of_summable_of_iterated hsum ?_
  simpa only [tsum_mul_left] using hiter

/-- **Remark 7**, unconditional triple `tsum` over
$\mathbb{N}^3$ for $k > 0$ and $\lambda_+ > 1$. -/
theorem tsANPrice_pos_moneyness_eq_tsum_triple
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (k + (γ - r) * T) * ∑' n : ℕ × ℕ × ℕ,
        tsOptionSeriesTerm αNeg βNeg αPos βPos ubarLam T n.1 n.2.1 n.2.2 (-k) (lamNeg + 1) := by
  intro ubarLam γ ζ k
  have h := (hasSum_tsANPrice_pos_moneyness_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk).tsum_eq
  rw [tsum_mul_left] at h; exact h.symm

/-- **Proposition 4.5** (`\label{prop:eur-series-gts}`, `\eqref{eur-series-gts}`), unconditional
triple-series `HasSum` over $\mathbb{N}^3$ for $k < 0$ and $\lambda_+ > 1$. -/
theorem hasSum_tsEURPrice_triple_series {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ × ℕ × ℕ ↦ K * Real.exp ((γ - r) * T) *
        (((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
          (tsScalePos αPos βPos * T) ^ n.2.1 * (tsScaleNeg αNeg βNeg * T) ^ n.2.2 *
          tsOptionEURCoeff βPos βNeg ubarLam n.1 n.2.1 n.2.2 k lamPos))
      (K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1) -
        tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hdio.isNonResonant
  have han := hasSum_tsANPrice_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk
  have hcn := (hasSum_tsCNPrice_triple_series (S₀ := S₀) (K := K) (r := r) (q := q) (ζ := ζ)
    hS₀ hK hαPos (zero_lt_one.trans hlamPos) hαNeg hlamNeg hT hdio hk).mul_left K
  have hdiff := han.sub hcn
  have hlim : (K * Real.exp (k - (ζ + r) * T) -
        tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) -
      K * (Real.exp (-r * T) - tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1) -
        tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T := by
    rw [tsEURPrice_eq_tsANPrice_sub hαPos hβPos0 hβPos1 hlamPos.le hαNeg hβNeg0 hβNeg1 hlamNeg hT,
      show Real.exp (k - (ζ + r) * T) = Real.exp (-r * T) * Real.exp (k - ζ * T) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [hlim] at hdiff
  refine hdiff.congr_fun fun ⟨n₁, n₂, n₃⟩ ↦ ?_
  dsimp only; rw [tsOptionSeriesTerm_def, tsOptionSeriesTerm_def, tsOptionEURCoeff_def,
    show Real.exp (k + (γ - r) * T) = Real.exp ((γ - r) * T) * Real.exp k by
      rw [← Real.exp_add]; congr 1; ring]
  ring

/-- **Proposition 4.5** (`\label{prop:eur-series-gts}`, `\eqref{eur-series-gts}`), unconditional
triple `tsum` over $\mathbb{N}^3$ for $k < 0$ and $\lambda_+ > 1$ (with the corrected
`- e^{\gamma T}` sign and without the duplicate outer `(-1)^{n₁}/n₁!`). -/
theorem tsEURPrice_eq_tsum_triple {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 - Real.exp (γ * T) *
        ∑' n : ℕ × ℕ × ℕ,
          ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
            (tsScalePos αPos βPos * T) ^ n.2.1 * (tsScaleNeg αNeg βNeg * T) ^ n.2.2 *
            tsOptionEURCoeff βPos βNeg ubarLam n.1 n.2.1 n.2.2 k lamPos) := by
  intro ubarLam γ ζ k
  have h := (hasSum_tsEURPrice_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk).tsum_eq
  rw [tsum_mul_left, show K * Real.exp ((γ - r) * T) = K * Real.exp (-r * T) * Real.exp (γ * T) by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at h
  linarith

/-- Positive-moneyness ($k > 0$) European call unconditional triple-series `HasSum` over
$\mathbb{N}^3$. -/
theorem hasSum_tsEURPrice_pos_moneyness_triple_series
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ × ℕ × ℕ ↦ K * Real.exp ((γ - r) * T) *
        (((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
          (tsScaleNeg αNeg βNeg * T) ^ n.2.1 * (tsScalePos αPos βPos * T) ^ n.2.2 *
          (Real.exp k * tsOptionCoeff βNeg βPos ubarLam n.1 n.2.1 n.2.2 (-k) (lamNeg + 1) -
            tsOptionCoeff βNeg βPos ubarLam n.1 n.2.1 n.2.2 (-k) lamNeg)))
      (tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T) := by
  intro ubarLam γ ζ k
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hdio.isNonResonant
  have han := hasSum_tsANPrice_pos_moneyness_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk
  have hcn := (hasSum_tsCNPrice_pos_moneyness_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    (ζ := ζ) hS₀ hK hαPos (zero_lt_one.trans hlamPos) hαNeg hlamNeg hT hdio hk).mul_left K
  have hdiff := han.sub hcn
  rw [← tsEURPrice_eq_tsANPrice_sub hαPos hβPos0 hβPos1 hlamPos.le hαNeg hβNeg0 hβNeg1
    hlamNeg hT] at hdiff
  refine hdiff.congr_fun fun ⟨n₁, n₂, n₃⟩ ↦ ?_
  dsimp only; rw [tsOptionSeriesTerm_def, tsOptionSeriesTerm_def,
    show tsScalePos αNeg βNeg = tsScaleNeg αNeg βNeg by rw [tsScalePos_def, tsScaleNeg_def],
    show tsScaleNeg αPos βPos = tsScalePos αPos βPos by rw [tsScaleNeg_def, tsScalePos_def],
    show Real.exp (k + (γ - r) * T) = Real.exp ((γ - r) * T) * Real.exp k by
      rw [← Real.exp_add]; congr 1; ring]
  ring

/-- Positive-moneyness ($k > 0$) European call unconditional triple `tsum` over $\mathbb{N}^3$. -/
theorem tsEURPrice_pos_moneyness_eq_tsum_triple
    {S₀ K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hdio : IsDiophantineBetaPair βPos βNeg)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T) :
    let ubarLam := tsLamSum lamPos lamNeg
    let γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg
    let ζ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    tsEURPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      K * Real.exp ((γ - r) * T) * ∑' n : ℕ × ℕ × ℕ,
        ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
          (tsScaleNeg αNeg βNeg * T) ^ n.2.1 * (tsScalePos αPos βPos * T) ^ n.2.2 *
          (Real.exp k * tsOptionCoeff βNeg βPos ubarLam n.1 n.2.1 n.2.2 (-k) (lamNeg + 1) -
            tsOptionCoeff βNeg βPos ubarLam n.1 n.2.1 n.2.2 (-k) lamNeg) := by
  intro ubarLam γ ζ k
  have h := (hasSum_tsEURPrice_pos_moneyness_triple_series (S₀ := S₀) (K := K) (r := r) (q := q)
    hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk).tsum_eq
  rw [tsum_mul_left] at h; exact h.symm

/-! ### Part 5: Discrepancy witness for the extraneous outer `(-1)^{n₁} / n₁!` factor -/

/-- **Compiled source discrepancy** (`sections/4_option_pricing_ts.tex`, lines 613, 645, 710;
`sections/6_particular_cases.tex`, lines 18, 43; `arXiv:2510.01211v2`): Eq. `(4.13)` already
incorporates `(-1)^{n₁}/n₁!` inside `c_{\bm{n}}` on `c^{(1)} + c^{(2)}` while leaving `c^{(3)}`
unmultiplied. Multiplying `c_{\bm{n}}` by an extra outer `(-1)^{n₁}/n₁!` corrupts the `n₁`-sum
already on the `(n₂, n₃) = (0, 1)` fiber for every `0 < βNeg < 1` and `0 < x₂ < ubarLam`:
the true fiber sum is `(ubarLam - x₂)^{βNeg} < ubarLam^{βNeg}`, whereas the doubly-weighted sum
is strictly greater than `ubarLam^{βNeg}`. -/
theorem tsOptionCoeff_extra_inv_factorial_ne {βPos βNeg ubarLam y x₂ : ℝ}
    (hnr : IsNonResonantBetaPair βPos βNeg) (hubar : 0 < ubarLam)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y) :
    (∑' n₁ : ℕ, ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) *
        tsOptionCoeff βPos βNeg ubarLam n₁ 0 1 (-y) x₂) ≠
      (∑' n₁ : ℕ, tsOptionCoeff βPos βNeg ubarLam n₁ 0 1 (-y) x₂) := by
  obtain ⟨_, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  have htrue : (∑' n₁ : ℕ, tsOptionCoeff βPos βNeg ubarLam n₁ 0 1 (-y) x₂) =
      (ubarLam - x₂) ^ βNeg := by
    have hs := (hasSum_tsOptionCoeff_n1 hnr hubar hx₂ hx₂_lt hy 0 1).tsum_eq
    simpa only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, Nat.cast_one, mul_one,
      Real.Gamma_zero, zero_mul, div_zero, sub_zero] using hs
  have hlt_ubar : (ubarLam - x₂) ^ βNeg < ubarLam ^ βNeg :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hβNeg0
  have hGneg : Real.Gamma (-βNeg) < 0 := by
    have h1 : Real.Gamma (1 - βNeg) = (-βNeg) * Real.Gamma (-βNeg) := by
      simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (show -βNeg ≠ 0 by linarith)
    have hpos : 0 < Real.Gamma (1 - βNeg) := Real.Gamma_pos_of_pos (by linarith)
    nlinarith
  let f : ℕ → ℝ := fun n₁ ↦ ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) *
    tsOptionCoeff βPos βNeg ubarLam n₁ 0 1 (-y) x₂
  have hf_val : ∀ n₁ : ℕ, f n₁ =
      ((-1 : ℝ) ^ n₁ / ((n₁.factorial : ℝ) ^ 2)) *
        (Real.Gamma ((n₁ : ℝ) - βNeg) / Real.Gamma (-βNeg)) *
        ubarLam ^ (-(n₁ : ℝ) + βNeg) * x₂ ^ n₁ := fun n₁ ↦ by
    dsimp [f]
    rw [tsOptionCoeff_def, tsOptionCoeffOne_n2_zero_of_pos _ _ _ n₁ one_ne_zero,
      tsOptionCoeffTwo_n2_zero, add_zero, mul_zero, zero_add, tsOptionCoeffThree_def]
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Nat.cast_one, mul_one, one_ne_zero,
      and_false, ↓reduceIte, sq]
    have h1 : Real.Gamma (1 + (n₁ : ℝ)) = (n₁.factorial : ℝ) := by
      rw [show (1 : ℝ) + n₁ = (n₁ : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
    rw [h1]; ring
  have hf0 : f 0 = ubarLam ^ βNeg := by
    rw [hf_val 0]; simp [div_self hGneg.ne]
  have hf_sum : Summable f := by
    have hs := (hasSum_tsOptionCoeff_n1 hnr hubar hx₂ hx₂_lt hy 0 1).summable
    have htrue_abs : Summable fun n₁ : ℕ ↦ |tsOptionCoeff βPos βNeg ubarLam n₁ 0 1 (-y) x₂| := by
      have heq_neg : ∀ n₁ ≥ 1, tsOptionCoeff βPos βNeg ubarLam n₁ 0 1 (-y) x₂ ≤ 0 := fun n₁ hn₁ ↦ by
        rw [tsOptionCoeff_def, tsOptionCoeffOne_n2_zero_of_pos _ _ _ n₁ one_ne_zero,
          tsOptionCoeffTwo_n2_zero, add_zero, mul_zero, zero_add, tsOptionCoeffThree_def]
        simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Nat.cast_one, mul_one, one_ne_zero,
          and_false, ↓reduceIte]
        have hGn : 0 < Real.Gamma ((n₁ : ℝ) - βNeg) :=
          Real.Gamma_pos_of_pos (by linarith [show (1 : ℝ) ≤ n₁ by exact_mod_cast hn₁])
        have hG1 : 0 < Real.Gamma (1 + (n₁ : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
        have hdiv : Real.Gamma ((n₁ : ℝ) - βNeg) /
            (Real.Gamma (1 + (n₁ : ℝ)) * Real.Gamma (-βNeg)) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hGn.le (mul_nonpos_of_nonneg_of_nonpos hG1.le hGneg.le)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hdiv (Real.rpow_nonneg hubar.le _)) (pow_nonneg hx₂.le _)
      rw [← summable_nat_add_iff 1]
      exact (summable_nat_add_iff 1).mpr hs.neg |>.congr fun k ↦ by
        rw [abs_of_nonpos (heq_neg (k + 1) (by omega))]
    exact htrue_abs.of_norm_bounded fun n₁ ↦ by
      dsimp [f]; rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr n₁.factorial_pos)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (div_le_one_of_le₀ (by exact_mod_cast n₁.factorial_pos) (by positivity))
  have hpair_pos : ∀ m : ℕ, 0 < f (2 * m + 1) + f (2 * m + 2) := fun m ↦ by
    let k : ℕ := 2 * m + 1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hGk : 0 < Real.Gamma ((k : ℝ) - βNeg) := Real.Gamma_pos_of_pos (by linarith)
    have hGk1 : Real.Gamma ((k + 1 : ℕ) - βNeg) =
        ((k : ℝ) - βNeg) * Real.Gamma ((k : ℝ) - βNeg) := by
      rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 - βNeg = ((k : ℝ) - βNeg) + 1 by ring,
        Real.Gamma_add_one (by linarith)]
    have hf_odd : f k = (Real.Gamma ((k : ℝ) - βNeg) / (-Real.Gamma (-βNeg))) /
        ((k.factorial : ℝ) ^ 2) * ubarLam ^ (-(k : ℝ) + βNeg) * x₂ ^ k := by
      rw [hf_val k, show (-1 : ℝ) ^ k = -1 by dsimp [k]; rw [pow_add, pow_mul]; norm_num]
      ring
    have hf_even : f (k + 1) = -((k : ℝ) - βNeg) / ((k + 1 : ℝ) ^ 2) * (x₂ / ubarLam) * f k := by
      rw [hf_val (k + 1), hf_odd, hGk1,
        show (-1 : ℝ) ^ (k + 1) = 1 by
          dsimp [k]; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num,
        Nat.factorial_succ, Nat.cast_mul, mul_pow,
        show -((k + 1 : ℕ) : ℝ) + βNeg = (-(k : ℝ) + βNeg) + (-1) by push_cast; ring,
        Real.rpow_add hubar, Real.rpow_neg_one, pow_succ]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1' : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast; field_simp [hkf, hk1', hGneg.ne, hubar.ne']; ring
    have hGneg' : 0 < -Real.Gamma (-βNeg) := neg_pos.mpr hGneg
    have hfk_pos : 0 < f k := by rw [hf_odd]; positivity
    have hrat_lt : ((k : ℝ) - βNeg) / ((k + 1 : ℝ) ^ 2) * (x₂ / ubarLam) < 1 := by
      have h1 : ((k : ℝ) - βNeg) / ((k + 1 : ℝ) ^ 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by nlinarith)
      have h2 : x₂ / ubarLam < 1 := (div_lt_one hubar).mpr hx₂_lt
      nlinarith [div_nonneg (show 0 ≤ (k : ℝ) - βNeg by linarith) (sq_nonneg ((k : ℝ) + 1)),
        div_nonneg hx₂.le hubar.le]
    have h1m : 0 < 1 - ((k : ℝ) - βNeg) / ((k + 1 : ℝ) ^ 2) * (x₂ / ubarLam) := by linarith
    have hsum_eq : f k + f (k + 1) =
        (1 - ((k : ℝ) - βNeg) / ((k + 1 : ℝ) ^ 2) * (x₂ / ubarLam)) * f k := by
      rw [hf_even]; ring
    rw [show 2 * m + 2 = k + 1 by omega, show 2 * m + 1 = k by rfl, hsum_eq]
    exact mul_pos h1m hfk_pos
  have hgt_ubar : ubarLam ^ βNeg < ∑' n₁ : ℕ, f n₁ := by
    have htail_sum : Summable fun m : ℕ ↦ f (2 * m + 1) + f (2 * m + 2) := by
      have hs1 : Summable fun m : ℕ ↦ f (2 * m + 1) :=
        hf_sum.comp_injective fun a b h ↦ by omega
      have hs2 : Summable fun m : ℕ ↦ f (2 * m + 2) :=
        hf_sum.comp_injective fun a b h ↦ by omega
      exact hs1.add hs2
    have hshift : (∑' n₁ : ℕ, f n₁) = f 0 + ∑' m : ℕ, (f (2 * m + 1) + f (2 * m + 2)) := by
      rw [hf_sum.tsum_eq_zero_add]
      congr 1
      have h1 : Summable fun j : ℕ ↦ f (j + 1) := (summable_nat_add_iff 1).mpr hf_sum
      have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N), f (j + 1) =
          ∑ m ∈ Finset.range N, (f (2 * m + 1) + f (2 * m + 2)) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ]; ring
      have hlim1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (2 * N), f (j + 1)) atTop
          (𝓝 (∑' j : ℕ, f (j + 1))) :=
        h1.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
          fun b ↦ ⟨b, by omega⟩)
      have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (f (2 * m + 1) + f (2 * m + 2)))
          atTop (𝓝 (∑' m : ℕ, (f (2 * m + 1) + f (2 * m + 2)))) :=
        htail_sum.hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique hlim1 (by simpa only [hpart] using hlim2)
    have htail_pos : 0 < ∑' m : ℕ, (f (2 * m + 1) + f (2 * m + 2)) :=
      (hpair_pos 0).trans_le (htail_sum.le_tsum 0 fun m _ ↦ (hpair_pos m).le)
    rw [hshift, hf0]; linarith
  rw [htrue]; exact ne_of_gt (hlt_ubar.trans hgt_ubar)

end Papers.arxiv_2510_01211
