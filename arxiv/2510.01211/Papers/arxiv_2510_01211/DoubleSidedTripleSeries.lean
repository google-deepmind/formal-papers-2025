module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v1), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.DoubleSidedDensity

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2510_01211.DoubleSidedSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Double-Sided Tempered Stable Triple Series, Corollary 3.0.1, and Discrepancy Witnesses

Continuation of `DoubleSidedSeries.lean` for Section 3.3 (`sections/3_series_ts_new_notations.tex`,
lines 502–623) of Agazzotti and Aguilar (`arXiv:2510.01211v1`) under standard Lean axioms:

- **Proposition 3.4** (`\label{prop:series_density_GTS}`, `\eqref{eq:serie-gts-density}`),
  unconditional triple-series convergence over $\mathbb{N}^3$ under `IsDiophantineBetaPair`:
  `summable_tsDensity_triple_series`, `hasSum_tsDensity_triple_series`, `tsDensity_eq_tsum_triple`.
- **Corollary 3.0.1**: `tsDensity_neg_eq_tsum_iterated` and
  `tsDensity_neg_eq_tsum_triple` extending the series expansion to $x < 0$.
- **Formalization notes**: pole-coordinate `/2` omission, $n_3 = 0$ slice
  vanishing, and irrationality vs. non-resonance (`exists_isIrrationalBetaPair_not_isNonResonant`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Diophantine, Gamma, Pochhammer, and summability bounds -/

private lemma abs_ascPochhammer_neg_div_factorial_le {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    |(ascPochhammer ℝ n).eval (-b)| / (n.factorial : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil b + n) := by
  let M : ℕ := Nat.ceil b
  have hbM : b ≤ M := Nat.le_ceil b
  have heval : (ascPochhammer ℝ n).eval (-b) = ∏ k ∈ Finset.range n, (-b + (k : ℝ)) := by
    clear hb hbM; induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Finset.prod_range_succ, ih]
  have hprod_nat : ∏ k ∈ Finset.range n, (M + k) ≤ n.factorial * (M + n).choose n := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    refine (Finset.prod_le_prod (fun k _ ↦ by omega) :
      ∏ k ∈ Finset.range n, (M + k) ≤ ∏ k ∈ Finset.range n, (M + k + 1)).trans_eq ?_
    clear heval; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← Nat.add_assoc, Nat.succ_descFactorial_succ, mul_comm]
  have hchoose : (M + n).choose n ≤ 2 ^ (M + n) := by
    rw [← Nat.sum_range_choose (M + n)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left n M)))
  rw [div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos), heval, Finset.abs_prod]
  calc ∏ k ∈ Finset.range n, |-b + (k : ℝ)|
      ≤ ∏ k ∈ Finset.range n, ((M + k : ℕ) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
          abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    _ = ((∏ k ∈ Finset.range n, (M + k) : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ((n.factorial * (M + n).choose n : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    _ ≤ ((n.factorial * 2 ^ (M + n) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left _ hchoose
    _ = (2 : ℝ) ^ (M + n) * (n.factorial : ℝ) := by push_cast; ring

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

private lemma rpow_le_max_inv_pow {x t : ℝ} {K : ℕ} (hx : 0 < x) (ht : |t| ≤ K) :
    x ^ t ≤ (max x x⁻¹) ^ K := by
  let M : ℝ := max x x⁻¹
  have hM1 : 1 ≤ M := by
    rcases le_or_gt 1 x with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ hx).mpr h.le).trans (le_max_right _ _)
  rcases le_or_gt 0 t with ht0 | ht0
  · calc x ^ t ≤ M ^ t := Real.rpow_le_rpow hx.le (le_max_left _ _) ht0
      _ ≤ M ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 ((abs_of_nonneg ht0) ▸ ht)
      _ = M ^ K := Real.rpow_natCast M K
  · calc x ^ t = (x⁻¹) ^ (-t) := by rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]
      _ ≤ M ^ (-t) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
      _ ≤ M ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 ((abs_of_neg ht0) ▸ ht)
      _ = M ^ K := Real.rpow_natCast M K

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

private lemma exists_bdd_floor_mul_factorial_div {β R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 ≤ R) (τ : ℕ) :
    ∃ C₁ > 0, ∀ N : ℕ, ((Nat.floor (β * N) + 1).factorial : ℝ) / (N.factorial : ℝ) *
      R ^ N * (N + 2 : ℝ) ^ τ ≤ C₁ := by
  have hsum : Summable fun N : ℕ ↦
      ((Nat.floor (β * N) + 1).factorial : ℝ) / (N.factorial : ℝ) * R ^ N * (N + 2 : ℝ) ^ τ := by
    let h₁ := summable_floor_mul_factorial_div_factorial_mul_pow hβ0 hβ1 hR τ
    let h₀ := summable_floor_mul_factorial_div_factorial_mul_pow hβ0 hβ1 hR 0
    refine ((h₁.mul_left ((2 : ℝ) ^ τ)).add
      (h₀.mul_left ((4 : ℝ) ^ τ))).of_nonneg_of_le (fun _ ↦ by positivity) fun N ↦ ?_
    have hpow_N : (N + 2 : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (N : ℝ) ^ τ + (4 : ℝ) ^ τ * (N : ℝ) ^ 0 := by
      rcases le_or_gt N 2 with hN2 | hN2
      · have h2 : (N + 2 : ℝ) ^ τ ≤ (4 : ℝ) ^ τ :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N + 2 ≤ 4)) _
        simp only [pow_zero, mul_one]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ τ * (N : ℝ) ^ τ by positivity]
      · have h2 : (N + 2 : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (N : ℝ) ^ τ := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (by omega : N + 2 ≤ 2 * N)) _
        linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ τ * (N : ℝ) ^ 0 by positivity]
    calc ((Nat.floor (β * N) + 1).factorial : ℝ) / (N.factorial : ℝ) * R ^ N * (N + 2 : ℝ) ^ τ
        ≤ ((Nat.floor (β * N) + 1).factorial : ℝ) / (N.factorial : ℝ) * R ^ N *
            ((2 : ℝ) ^ τ * (N : ℝ) ^ τ + (4 : ℝ) ^ τ * (N : ℝ) ^ 0) := by gcongr
      _ = _ := by ring
  obtain ⟨M, hM⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  exact ⟨max M 1, by positivity, fun N ↦ (hM ⟨N, rfl⟩).trans (le_max_left _ _)⟩

private lemma summable_add_one_pow_mul_pow_div_factorial {R : ℝ} (hR : 0 ≤ R) (τ : ℕ) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ τ * R ^ n / (n.factorial : ℝ) := by
  have h1 := summable_floor_mul_factorial_div_factorial_mul_pow le_rfl zero_lt_one hR τ
  have h0 := summable_floor_mul_factorial_div_factorial_mul_pow le_rfl zero_lt_one hR 0
  refine ((h1.mul_left ((2 : ℝ) ^ τ)).add (h0.mul_left 1)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  simp only [zero_mul, Nat.floor_zero, zero_add, Nat.factorial_one, Nat.cast_one, pow_zero,
    mul_one, one_mul]
  have hpow : (n + 1 : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (n : ℝ) ^ τ + 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have h2 : (n + 1 : ℝ) ^ τ ≤ (2 * (n : ℝ)) ^ τ :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at h2; linarith
  calc (n + 1 : ℝ) ^ τ * R ^ n / (n.factorial : ℝ)
      ≤ ((2 : ℝ) ^ τ * (n : ℝ) ^ τ + 1) * (R ^ n / (n.factorial : ℝ)) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

/-! ### Part 2: Proposition 3.4 — Unconditional triple-series summability -/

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

private lemma add_pow_le_add_one_mul_pow (n₂ n₃ τ : ℕ) :
    (n₂ + n₃ : ℝ) ^ τ ≤ (n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (by nlinarith : n₂ + n₃ ≤ (n₂ + 1) * (n₃ + 1))) τ

private lemma abs_tsDensityCoeffTwo_le {aPos aNeg βPos βNeg ubarLam x C : ℝ} {τ : ℕ}
    (haPos : 0 < aPos) (haNeg : 0 < aNeg) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hubar : 0 < ubarLam) (hx : 0 < x) (hC : 0 < C)
    (hbd : ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ,
      C / ((n₂ : ℝ) + n₃) ^ τ ≤ |(n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - m|)
    (hnr : ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ, (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg ≠ m)
    {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) :
    (aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        |tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ x| ≤
      (Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹) * ubarLam) *
        (((ubarLam * x) ^ n₁ / (n₁.factorial : ℝ)) *
          ((n₂ + 1 : ℝ) ^ τ * (max aPos aNeg * max 1 ubarLam) ^ n₂ / (n₂.factorial : ℝ)) *
          ((n₃ + 1 : ℝ) ^ τ * (max aPos aNeg * max 1 ubarLam) ^ n₃ / (n₃.factorial : ℝ))) := by
  rcases eq_or_ne n₃ 0 with rfl | hn₃_ne
  · simp only [tsDensityCoeffTwo_def, Nat.cast_zero, mul_zero, Real.Gamma_zero, div_zero,
      zero_mul, abs_zero, mul_zero]; positivity
  let a : ℝ := βPos * n₂; let b : ℝ := βNeg * n₃
  have ha : 0 < a := mul_pos hβPos0 (by exact_mod_cast hn₂)
  have hb : 0 < b := mul_pos hβNeg0 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₃_ne)
  have hS : 0 < n₂ + n₃ := by omega
  have hab : ∀ m : ℤ, a + b ≠ m := fun m h ↦ hnr n₂ n₃ hS m (by dsimp [a, b] at h; linarith)
  have hG_m1 : |Real.Gamma (-1 - (n₁ : ℝ) - a - b)| =
      Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) := by
    have h := abs_Gamma_one_sub_eq (t := 2 + (n₁ : ℝ) + a + b) fun m hm ↦
      hab (m - 2 - n₁) (by push_cast; linarith)
    rw [show 1 - (2 + (n₁ : ℝ) + a + b) = -1 - (n₁ : ℝ) - a - b by ring,
      show Real.pi * (2 + (n₁ : ℝ) + a + b) =
        Real.pi * (a + b) + ((n₁ + 2 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
    exact h
  have hG_b := abs_inv_Gamma_neg_le hb
  have hbeta := beta_gamma_div_le_one (p := 1 + (n₁ : ℝ) + a) (q := 1 + b)
    (by linarith [Nat.cast_nonneg (α := ℝ) n₁]) (by linarith)
  rw [show (1 + (n₁ : ℝ) + a) + (1 + b) = 2 + (n₁ : ℝ) + a + b by ring] at hbeta
  have hGa := abs_inv_Gamma_add_one_mul_Gamma_neg_le a
  have hsin := abs_sin_pi_mul_inv_le_dioph hC hbd hS
  have hG1 : 0 < Real.Gamma (1 + (n₁ : ℝ) + a) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (2 + (n₁ : ℝ) + a + b) := Real.Gamma_pos_of_pos (by positivity)
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hgam : Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) *
        Real.Gamma (1 + (n₁ : ℝ) + a) /
      (|Real.Gamma (-a) * Real.Gamma (1 + a)| * |Real.Gamma (-b)|) ≤
      Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ)) := by
    have hbet : Real.Gamma (1 + (n₁ : ℝ) + a) * |(Real.Gamma (-b))⁻¹| /
        Real.Gamma (2 + (n₁ : ℝ) + a + b) ≤ 1 :=
      calc _ ≤ Real.Gamma (1 + (n₁ : ℝ) + a) * (Real.pi⁻¹ * Real.Gamma (1 + b)) /
              Real.Gamma (2 + (n₁ : ℝ) + a + b) := by gcongr
        _ = Real.pi⁻¹ * (Real.Gamma (1 + (n₁ : ℝ) + a) * Real.Gamma (1 + b) /
              Real.Gamma (2 + (n₁ : ℝ) + a + b)) := by ring
        _ ≤ 1 * 1 := mul_le_mul hpi1 hbeta (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hsin' : Real.pi * |Real.sin (Real.pi * (a + b))|⁻¹ ≤
        Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ) := by
      calc Real.pi * |Real.sin (Real.pi * (a + b))|⁻¹
          ≤ Real.pi * ((2 * C)⁻¹ * (n₂ + n₃ : ℝ) ^ τ) := by gcongr
        _ ≤ Real.pi * ((2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ)) := by
            gcongr; exact add_pow_le_add_one_mul_pow n₂ n₃ τ
        _ = _ := by ring
    calc Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) *
            Real.Gamma (1 + (n₁ : ℝ) + a) /
          (|Real.Gamma (-a) * Real.Gamma (1 + a)| * |Real.Gamma (-b)|)
        = |(Real.Gamma (1 + a) * Real.Gamma (-a))⁻¹| *
            (Real.pi * |Real.sin (Real.pi * (a + b))|⁻¹) *
            (Real.Gamma (1 + (n₁ : ℝ) + a) * |(Real.Gamma (-b))⁻¹| /
              Real.Gamma (2 + (n₁ : ℝ) + a + b)) := by
          rw [abs_of_pos hG2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
            mul_comm (Real.Gamma (-a)), abs_inv, abs_inv]
          ring
      _ ≤ (Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ))) * 1 := by
            exact mul_le_mul (mul_le_mul hGa hsin' (by positivity) (by positivity))
              hbet (by positivity) (by positivity)
      _ = _ := mul_one _
  have hM_u1 : 1 ≤ max 1 ubarLam := le_max_left _ _
  have hubar_pow : ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x ^ n₁ ≤
      ubarLam * (ubarLam * x) ^ n₁ * (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃ := by
    rw [show 1 + (n₁ : ℝ) + a + b = 1 + (n₁ : ℝ) + (a + b) by ring,
      Real.rpow_add hubar, Real.rpow_add hubar, Real.rpow_one, Real.rpow_natCast,
      Real.rpow_add hubar, mul_pow]
    have hpa : ubarLam ^ a ≤ (max 1 ubarLam) ^ n₂ :=
      (Real.rpow_le_rpow hubar.le (le_max_right _ _) ha.le).trans
        ((Real.rpow_le_rpow_of_exponent_le hM_u1 (by dsimp [a]; nlinarith [hβPos1.le])).trans_eq
          (Real.rpow_natCast _ _))
    have hpb : ubarLam ^ b ≤ (max 1 ubarLam) ^ n₃ :=
      (Real.rpow_le_rpow hubar.le (le_max_right _ _) hb.le).trans
        ((Real.rpow_le_rpow_of_exponent_le hM_u1 (by dsimp [b]; nlinarith [hβNeg1.le])).trans_eq
          (Real.rpow_natCast _ _))
    calc ubarLam * ubarLam ^ n₁ * (ubarLam ^ a * ubarLam ^ b) * x ^ n₁
        ≤ ubarLam * ubarLam ^ n₁ * ((max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃) * x ^ n₁ := by
          gcongr
      _ = _ := by ring
  rw [tsDensityCoeffTwo_def, show -βPos * (n₂ : ℝ) = -a by ring,
    show -βNeg * (n₃ : ℝ) = -b by ring,
    show (1 + βPos * (n₂ : ℝ) : ℝ) = 1 + a by rfl,
    show 1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃ = 1 + (n₁ : ℝ) + a + b by ring,
    abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hG1,
    abs_of_nonneg (Real.rpow_nonneg hubar.le _), abs_of_pos (pow_pos hx n₁), hG_m1]
  have haP : aPos ≤ max aPos aNeg := le_max_left _ _
  have haN : aNeg ≤ max aPos aNeg := le_max_right _ _
  have hpref_le : aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial) ≤
      (max aPos aNeg) ^ n₂ * (max aPos aNeg) ^ n₃ /
        ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial) := by gcongr
  have hmid_le : (Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (2 + (n₁ : ℝ) + a + b)|) *
        Real.Gamma (1 + (n₁ : ℝ) + a) /
      (|Real.Gamma (-a) * Real.Gamma (1 + a)| * |Real.Gamma (-b)|)) *
      (ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x ^ n₁) ≤
      (Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ))) *
      (ubarLam * (ubarLam * x) ^ n₁ * (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃) :=
    mul_le_mul hgam hubar_pow (by positivity) (by positivity)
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
            (ubarLam * (ubarLam * x) ^ n₁ * (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃)) :=
          mul_le_mul hpref_le hmid_le (by positivity) (by positivity)
    _ = (Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹) * ubarLam) *
          (((ubarLam * x) ^ n₁ / (n₁.factorial : ℝ)) *
            ((n₂ + 1 : ℝ) ^ τ * (max aPos aNeg * max 1 ubarLam) ^ n₂ / (n₂.factorial : ℝ)) *
            ((n₃ + 1 : ℝ) ^ τ * (max aPos aNeg * max 1 ubarLam) ^ n₃ / (n₃.factorial : ℝ))) := by
          simp only [mul_pow]; ring

private lemma abs_tsDensityCoeffOne_tail_le {aPos aNeg βPos βNeg ubarLam x C C_G : ℝ} {τ : ℕ}
    (haPos : 0 < aPos) (haNeg : 0 < aNeg) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hubar : 0 < ubarLam) (hx : 0 < x)
    (hC : 0 < C) (_hC_G0 : 0 < C_G) (hC_G : ∀ {s : ℝ}, 0 < s → |(Real.Gamma s)⁻¹| ≤ C_G)
    (hbd : ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ,
      C / ((n₂ : ℝ) + n₃) ^ τ ≤ |(n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - m|)
    (hnr : ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ, (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg ≠ m)
    {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) (hge : n₂ + n₃ + 2 ≤ n₁) :
    (aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        |tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x| ≤
      (4 * Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * C_G) * ((max 1 ubarLam) ^ 2 * max x x⁻¹)) *
        (((2 * ubarLam * x) ^ (n₁ - (n₂ + n₃ + 2)) /
            ((n₁ - (n₂ + n₃ + 2)).factorial : ℝ)) *
          ((n₂ + 1 : ℝ) ^ τ * (4 * max aPos aNeg * (max 1 ubarLam * max x x⁻¹)) ^ n₂ /
            (n₂.factorial : ℝ)) *
          ((n₃ + 1 : ℝ) ^ τ * (4 * max aPos aNeg * (max 1 ubarLam * max x x⁻¹)) ^ n₃ /
            (n₃.factorial : ℝ))) := by
  rcases eq_or_ne n₃ 0 with rfl | hn₃_ne
  · rw [(tsDensityCoeffOne_n3_zero (βNeg := βNeg) (ubarLam := ubarLam) (x := x) hβPos0 n₂).1 n₁
      (by omega), abs_zero, mul_zero]; positivity
  let k₁ : ℕ := n₁ - (n₂ + n₃ + 2)
  have hn₁_eq : n₁ = k₁ + (n₂ + n₃ + 2) := by omega
  let a : ℝ := βPos * n₂; let b : ℝ := βNeg * n₃
  have hb0 : 0 ≤ b := by positivity
  have hS : 0 < n₂ + n₃ := by omega
  have hab : ∀ m : ℤ, a + b ≠ m := fun m h ↦ hnr n₂ n₃ hS m (by dsimp [a, b] at h; linarith)
  have hpoch_le : |(ascPochhammer ℝ n₁).eval (-b)| / (n₁.factorial : ℝ) ≤
      (2 : ℝ) ^ k₁ * 4 * (2 : ℝ) ^ n₂ * (4 : ℝ) ^ n₃ := by
    have h1 := abs_ascPochhammer_neg_div_factorial_le hb0 n₁
    have hceil : Nat.ceil b ≤ n₃ := Nat.ceil_le.mpr (by dsimp [b]; nlinarith [hβNeg1.le])
    refine h1.trans ((pow_le_pow_right₀ (by norm_num)
      (by omega : Nat.ceil b + n₁ ≤ k₁ + 2 + n₂ + 2 * n₃)).trans_eq ?_)
    rw [pow_add, pow_add, pow_add, pow_mul]; norm_num
  have hG_ref : |Real.Gamma (1 - (n₁ : ℝ) + a + b)| =
      Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma ((n₁ : ℝ) - a - b)|) := by
    have h := abs_Gamma_one_sub_eq (t := (n₁ : ℝ) - a - b) fun m hm ↦
      hab (n₁ - m) (by push_cast; linarith)
    rw [show 1 - ((n₁ : ℝ) - a - b) = 1 - (n₁ : ℝ) + a + b by ring,
      show Real.pi * ((n₁ : ℝ) - a - b) = -(Real.pi * (a + b)) + (n₁ : ℝ) * Real.pi by ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Real.sin_neg, abs_neg] at h
    exact h
  have hG_k1 : |(Real.Gamma ((n₁ : ℝ) - a - b))⁻¹| ≤ C_G / (k₁.factorial : ℝ) := by
    let s₀ : ℝ := (n₂ : ℝ) + n₃ + 2 - a - b
    have hs₀ : 1 ≤ s₀ := by
      dsimp [s₀, a, b]; nlinarith [hβPos1.le, hβNeg1.le,
        (Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂), (Nat.cast_nonneg n₃ : (0 : ℝ) ≤ n₃)]
    have htau := Complex.norm_inv_Gamma_add_natCast_le (s := (s₀ : ℂ)) (by simpa using hs₀) k₁
    have h1 : ‖(Complex.Gamma ((s₀ : ℂ) + k₁))⁻¹‖ = |(Real.Gamma ((n₁ : ℝ) - a - b))⁻¹| := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
        show s₀ + k₁ = (n₁ : ℝ) - a - b by rw [hn₁_eq]; push_cast; dsimp [s₀]; ring,
        Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(Complex.Gamma (s₀ : ℂ))⁻¹‖ = |(Real.Gamma s₀)⁻¹| := by
      rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, h2] at htau
    exact htau.trans (div_le_div_of_nonneg_right (hC_G (by linarith)) (Nat.cast_nonneg _))
  have hux_pow : |ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - a - b)| ≤
      ((max 1 ubarLam) ^ 2 * max x x⁻¹) *
        (max 1 ubarLam * max x x⁻¹) ^ n₂ * (max 1 ubarLam * max x x⁻¹) ^ n₃ *
        (ubarLam * x) ^ k₁ := by
    rw [abs_mul, abs_of_pos (pow_pos hubar _), abs_of_pos (Real.rpow_pos_of_pos hx _),
      hn₁_eq, pow_add, pow_add, pow_add,
      show -1 + ((k₁ + (n₂ + n₃ + 2) : ℕ) : ℝ) - a - b =
        (k₁ : ℝ) + ((n₂ : ℝ) - a + (n₃ : ℝ) - b + 1) by push_cast; ring,
      Real.rpow_add hx, Real.rpow_natCast]
    have hu_le : ubarLam ^ n₂ * ubarLam ^ n₃ * ubarLam ^ 2 ≤
        (max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃ * (max 1 ubarLam) ^ 2 := by
      gcongr <;> exact le_max_right _ _
    have hx_tail : x ^ ((n₂ : ℝ) - a + (n₃ : ℝ) - b + 1) ≤ (max x x⁻¹) ^ (n₂ + n₃ + 1) := by
      apply rpow_le_max_inv_pow hx
      rw [abs_of_nonneg (by dsimp [a, b]; nlinarith [hβPos1.le, hβNeg1.le,
        (Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂), (Nat.cast_nonneg n₃ : (0 : ℝ) ≤ n₃)])]
      dsimp [a, b]; push_cast; linarith [mul_nonneg hβPos0.le (Nat.cast_nonneg n₂), hb0]
    rw [pow_succ, pow_add] at hx_tail
    calc (ubarLam ^ k₁ * (ubarLam ^ n₂ * ubarLam ^ n₃ * ubarLam ^ 2)) *
            (x ^ k₁ * x ^ ((n₂ : ℝ) - a + (n₃ : ℝ) - b + 1))
        ≤ (ubarLam ^ k₁ * ((max 1 ubarLam) ^ n₂ * (max 1 ubarLam) ^ n₃ * (max 1 ubarLam) ^ 2)) *
            (x ^ k₁ * ((max x x⁻¹) ^ n₂ * (max x x⁻¹) ^ n₃ * max x x⁻¹)) := by gcongr
      _ = _ := by simp only [mul_pow]; ring
  have hsin := abs_sin_pi_mul_inv_le_dioph hC hbd hS
  have hGa := abs_inv_Gamma_add_one_mul_Gamma_neg_le a
  have hN := add_pow_le_add_one_mul_pow n₂ n₃ τ
  have hgam_bd : Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma ((n₁ : ℝ) - a - b)|) /
        |Real.Gamma (1 + a) * Real.Gamma (-a)| ≤
      Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * C_G) *
        ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ) / (k₁.factorial : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv,
      show (|Real.Gamma ((n₁ : ℝ) - a - b)|)⁻¹ = |(Real.Gamma ((n₁ : ℝ) - a - b))⁻¹| from
        (abs_inv _).symm,
      show (|Real.Gamma (1 + a) * Real.Gamma (-a)|)⁻¹ = |(Real.Gamma (1 + a) * Real.Gamma (-a))⁻¹|
        from (abs_inv _).symm]
    calc Real.pi * (|Real.sin (Real.pi * (a + b))|⁻¹ * |(Real.Gamma ((n₁ : ℝ) - a - b))⁻¹|) *
            |(Real.Gamma (1 + a) * Real.Gamma (-a))⁻¹|
        ≤ Real.pi * (((2 * C)⁻¹ * ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ)) *
              (C_G / (k₁.factorial : ℝ))) * Real.pi⁻¹ := by gcongr; exact hsin.trans (by gcongr)
      _ = _ := by ring
  rw [tsDensityCoeffOne_def, show (1 + βPos * (n₂ : ℝ) : ℝ) = 1 + a by rfl,
    show -βPos * (n₂ : ℝ) = -a by ring,
    show -βNeg * (n₃ : ℝ) = -b by ring,
    show 1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃ = 1 - (n₁ : ℝ) + a + b by ring,
    show -1 + (n₁ : ℝ) - βPos * n₂ - βNeg * n₃ = -1 + (n₁ : ℝ) - a - b by ring,
    abs_mul, abs_mul, abs_mul, abs_div, hG_ref]
  have haP : aPos ≤ max aPos aNeg := le_max_left _ _
  have haN : aNeg ≤ max aPos aNeg := le_max_right _ _
  have h2_le_4 : (2 : ℝ) ^ n₂ ≤ (4 : ℝ) ^ n₂ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc (aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
          (|(ascPochhammer ℝ n₁).eval (-b)| *
            (Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma ((n₁ : ℝ) - a - b)|) /
              |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
            |ubarLam ^ n₁| * |x ^ (-1 + (n₁ : ℝ) - a - b)|)
      = (aPos ^ n₂ * aNeg ^ n₃ / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (|(ascPochhammer ℝ n₁).eval (-b)| / (n₁.factorial : ℝ)) *
          (Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma ((n₁ : ℝ) - a - b)|) /
            |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
          |ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - a - b)| := by rw [abs_mul (ubarLam ^ n₁)]; ring
    _ ≤ ((max aPos aNeg) ^ n₂ * (max aPos aNeg) ^ n₃ / ((n₂.factorial : ℝ) * n₃.factorial)) *
          ((2 : ℝ) ^ k₁ * 4 * (4 : ℝ) ^ n₂ * (4 : ℝ) ^ n₃) *
          (Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * C_G) *
            ((n₂ + 1 : ℝ) ^ τ * (n₃ + 1 : ℝ) ^ τ) / (k₁.factorial : ℝ)) *
          (((max 1 ubarLam) ^ 2 * max x x⁻¹) *
            (max 1 ubarLam * max x x⁻¹) ^ n₂ * (max 1 ubarLam * max x x⁻¹) ^ n₃ *
            (ubarLam * x) ^ k₁) := by gcongr; exact hpoch_le.trans (by gcongr)
    _ = (4 * Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * C_G) * ((max 1 ubarLam) ^ 2 * max x x⁻¹)) *
          (((2 * ubarLam * x) ^ (n₁ - (n₂ + n₃ + 2)) /
              ((n₁ - (n₂ + n₃ + 2)).factorial : ℝ)) *
            ((n₂ + 1 : ℝ) ^ τ * (4 * max aPos aNeg * (max 1 ubarLam * max x x⁻¹)) ^ n₂ /
              (n₂.factorial : ℝ)) *
            ((n₃ + 1 : ℝ) ^ τ * (4 * max aPos aNeg * (max 1 ubarLam * max x x⁻¹)) ^ n₃ /
              (n₃.factorial : ℝ))) := by
          have hk : (2 * ubarLam * x) ^ k₁ = (2 : ℝ) ^ k₁ * (ubarLam * x) ^ k₁ := by
            rw [mul_assoc, mul_pow]
          simp only [show n₁ - (n₂ + n₃ + 2) = k₁ by rfl, hk, mul_pow]; ring

private lemma abs_tsDensityCoeffOne_head_le {aPos aNeg βPos βNeg ubarLam x C C_G C₁ : ℝ} {τ : ℕ}
    (haPos : 0 < aPos) (haNeg : 0 < aNeg) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hubar : 0 < ubarLam) (hx : 0 < x)
    (hC : 0 < C) (_hC_G0 : 0 < C_G) (hC_G : ∀ {s : ℝ}, 0 < s → |(Real.Gamma s)⁻¹| ≤ C_G)
    (hbd : ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ,
      C / ((n₂ : ℝ) + n₃) ^ τ ≤ |(n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - m|)
    (hnr : ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ, (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg ≠ m)
    (hC₁ : ∀ N : ℕ, ((Nat.floor (max βPos βNeg * N) + 1).factorial : ℝ) / (N.factorial : ℝ) *
      (4 * (8 * max aPos aNeg * (max 1 ubarLam * max x x⁻¹))) ^ N * (N + 2 : ℝ) ^ τ ≤ C₁)
    {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) (hle : n₁ ≤ n₂ + n₃ + 1) :
    (aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        |tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x| ≤
      (2 * Real.pi⁻¹ * (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) *
          (max 1 ubarLam * max x x⁻¹)) * C₁ * ((1 / 4 : ℝ) ^ n₂ * (1 / 4 : ℝ) ^ n₃) := by
  let N : ℕ := n₂ + n₃; let βMax : ℝ := max βPos βNeg
  let a : ℝ := βPos * n₂; let b : ℝ := βNeg * n₃
  have hS : 0 < N := by dsimp [N]; omega
  have hab : ∀ m : ℤ, a + b ≠ m := fun m h ↦ hnr n₂ n₃ hS m (by dsimp [a, b] at h; linarith)
  have hpoch_le : |(ascPochhammer ℝ n₁).eval (-b)| / (n₁.factorial : ℝ) ≤ 2 * (4 : ℝ) ^ N := by
    have h1 := abs_ascPochhammer_neg_div_factorial_le (by positivity : 0 ≤ b) n₁
    have hceil : Nat.ceil b ≤ n₃ := Nat.ceil_le.mpr (by dsimp [b]; nlinarith [hβNeg1.le])
    refine h1.trans ((pow_le_pow_right₀ (by norm_num) (by dsimp [N]; omega :
      Nat.ceil b + n₁ ≤ 2 * N + 1)).trans_eq ?_)
    rw [pow_succ, pow_mul]; norm_num; ring
  have hG_bd : |Real.Gamma (1 - (n₁ : ℝ) + a + b)| ≤
      ((Nat.floor (βMax * N) + 1).factorial : ℝ) *
        (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) * (N + 2 : ℝ) ^ τ := by
    let s : ℝ := 1 - (n₁ : ℝ) + a + b
    have hs_ne : s ≠ 0 := fun h0 ↦ hab (n₁ - 1 : ℤ) (by push_cast; dsimp [s] at h0; linarith)
    have hfac1 : (1 : ℝ) ≤ ((Nat.floor (βMax * N) + 1).factorial : ℝ) := by
      exact_mod_cast (Nat.floor (βMax * N) + 1).factorial_pos
    have hN_pow1 : (1 : ℝ) ≤ (N + 2 : ℝ) ^ τ :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hN_tau : (N : ℝ) ^ τ ≤ (N + 2 : ℝ) ^ τ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) τ
    have hK_ge1 : (1 : ℝ) ≤ 1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) := by
      have : 0 ≤ C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G := by positivity
      linarith
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · have hG_ref : |Real.Gamma s| =
          Real.pi / (|Real.sin (Real.pi * (a + b))| * |Real.Gamma (-s + 1)|) := by
        have h := abs_Gamma_one_sub_eq (t := 1 - s) fun m hm ↦
          hab (n₁ - m) (by push_cast; dsimp [s] at hm; linarith)
        rw [show Real.pi * (1 - s) = -(Real.pi * (a + b)) + (n₁ : ℝ) * Real.pi by
            dsimp [s]; ring,
          Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          Real.sin_neg, abs_neg, show 1 - (1 - s) = s by ring, show 1 - s = -s + 1 by ring] at h
        exact h
      have hsin : |Real.sin (Real.pi * (a + b))|⁻¹ ≤ (2 * C)⁻¹ * (N : ℝ) ^ τ := by
        simpa only [a, b, N, Nat.cast_add] using abs_sin_pi_mul_inv_le_dioph hC hbd hS
      have hC_s : |(Real.Gamma (-s + 1))⁻¹| ≤ C_G := hC_G (by linarith)
      rw [hG_ref, div_eq_mul_inv, mul_inv,
        show (|Real.Gamma (-s + 1)|)⁻¹ = |(Real.Gamma (-s + 1))⁻¹| from (abs_inv _).symm]
      calc Real.pi * (|Real.sin (Real.pi * (a + b))|⁻¹ * |(Real.Gamma (-s + 1))⁻¹|)
          ≤ Real.pi * (((2 * C)⁻¹ * (N : ℝ) ^ τ) * C_G) := by gcongr
        _ = 1 * (Real.pi * (2 * C)⁻¹ * C_G) * (N : ℝ) ^ τ := by ring
        _ ≤ ((Nat.floor (βMax * N) + 1).factorial : ℝ) *
              (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) * (N + 2 : ℝ) ^ τ := by
            have : Real.pi * (2 * C)⁻¹ * C_G ≤ 1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) := by
              linarith [inv_pos.mpr hC]
            gcongr
    · rcases le_or_gt 1 s with hs1 | hs1
      · have hsy : s ≤ 1 + βMax * N := by
          have h1 : βPos * n₂ ≤ βMax * n₂ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
          have h2 : βNeg * n₃ ≤ βMax * n₃ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
          have h3 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
          dsimp [s, a, b, N]; push_cast; linarith
        rw [abs_of_pos (Real.Gamma_pos_of_pos hs_pos)]
        calc Real.Gamma s ≤ ((Nat.floor (βMax * N) + 1).factorial : ℝ) :=
              Gamma_le_factorial_of_Icc hs1 hsy
          _ = ((Nat.floor (βMax * N) + 1).factorial : ℝ) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      · have hrec : Real.Gamma s = Real.Gamma (s + 1) / s := by
          rw [Real.Gamma_add_one hs_pos.ne', mul_div_cancel_left₀ _ hs_pos.ne']
        have hG1 : Real.Gamma (s + 1) ≤ 1 := Gamma_le_one_of_Icc (by linarith) (by linarith)
        have hs_dist : C / ((N : ℝ) ^ τ) ≤ s := by
          have h := hbd n₂ n₃ hS (n₁ - 1 : ℤ)
          rw [show (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - ((n₁ - 1 : ℤ) : ℝ) = s by
            dsimp [s, a, b]; push_cast; ring, abs_of_pos hs_pos] at h
          dsimp [N]; push_cast; exact h
        rw [abs_of_pos (Real.Gamma_pos_of_pos hs_pos), hrec]
        calc Real.Gamma (s + 1) / s ≤ 1 / (C / (N : ℝ) ^ τ) :=
              div_le_div₀ zero_le_one hG1 (by positivity) hs_dist
          _ = 1 * C⁻¹ * (N : ℝ) ^ τ := by rw [one_div, inv_div, div_eq_mul_inv]; ring
          _ ≤ ((Nat.floor (βMax * N) + 1).factorial : ℝ) *
                (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) * (N + 2 : ℝ) ^ τ := by
              have : C⁻¹ ≤ 1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G) := by
                have : 0 ≤ Real.pi * (2 * C)⁻¹ * C_G := by positivity
                linarith
              gcongr
  have hux_pow : |ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - a - b)| ≤
      (max 1 ubarLam * max x x⁻¹) * (max 1 ubarLam * max x x⁻¹) ^ N := by
    rw [abs_mul, abs_of_pos (pow_pos hubar _), abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have hu_le : ubarLam ^ n₁ ≤ max 1 ubarLam * (max 1 ubarLam) ^ N :=
      (pow_le_pow_left₀ hubar.le (le_max_right _ _) _).trans
        ((pow_le_pow_right₀ (le_max_left _ _) hle).trans_eq (pow_succ' _ _))
    have hx_le : x ^ (-1 + (n₁ : ℝ) - a - b) ≤ max x x⁻¹ * (max x x⁻¹) ^ N := by
      have hexp_ge : -((N : ℝ) + 1) ≤ -1 + (n₁ : ℝ) - a - b := by
        dsimp [a, b, N]; push_cast; nlinarith [hβPos1.le, hβNeg1.le,
          (Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁), (Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂),
          (Nat.cast_nonneg n₃ : (0 : ℝ) ≤ n₃)]
      have hexp_le : -1 + (n₁ : ℝ) - a - b ≤ (N : ℝ) + 1 := by
        dsimp [a, b, N]; push_cast; have : (n₁ : ℝ) ≤ n₂ + n₃ + 1 := by exact_mod_cast hle
        linarith [mul_nonneg hβPos0.le (Nat.cast_nonneg n₂),
          mul_nonneg hβNeg0.le (Nat.cast_nonneg n₃)]
      exact (rpow_le_max_inv_pow (K := N + 1) hx
        (by push_cast; exact abs_le.mpr ⟨hexp_ge, hexp_le⟩)).trans_eq (pow_succ' _ _)
    calc ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - a - b)
        ≤ (max 1 ubarLam * (max 1 ubarLam) ^ N) * (max x x⁻¹ * (max x x⁻¹) ^ N) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hfac_split : (n₂.factorial : ℝ)⁻¹ * (n₃.factorial : ℝ)⁻¹ ≤
      (2 : ℝ) ^ N / (N.factorial : ℝ) := by
    have hch_nat : N.choose n₂ ≤ 2 ^ N := by
      rw [← Nat.sum_range_choose N]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right n₂ n₃)))
    have hch : (N.choose n₂ : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hch_nat
    have hfacN : (N.factorial : ℝ) = (n₂.factorial : ℝ) * n₃.factorial * N.choose n₂ := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₂ n₃)
      simp only [Nat.add_sub_cancel_left] at h
      have hnat : N.factorial = n₂.factorial * n₃.factorial * N.choose n₂ := by
        dsimp [N]; rw [← h]; ring
      exact_mod_cast hnat
    rw [hfacN, div_eq_mul_inv, mul_inv, mul_inv]
    have hch_pos : (0 : ℝ) < N.choose n₂ :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n₂ n₃))
    calc (n₂.factorial : ℝ)⁻¹ * (n₃.factorial : ℝ)⁻¹
        = (N.choose n₂ : ℝ) * ((N.choose n₂ : ℝ)⁻¹ * (n₃.factorial : ℝ)⁻¹ *
            (n₂.factorial : ℝ)⁻¹) := by field_simp [hch_pos.ne']
      _ ≤ (2 : ℝ) ^ N * _ := by gcongr
      _ = _ := by ring
  have hGa := abs_inv_Gamma_add_one_mul_Gamma_neg_le a
  have haP : aPos ≤ max aPos aNeg := le_max_left _ _
  have haN : aNeg ≤ max aPos aNeg := le_max_right _ _
  rw [tsDensityCoeffOne_def, show (1 + βPos * (n₂ : ℝ) : ℝ) = 1 + a by rfl,
    show -βPos * (n₂ : ℝ) = -a by ring,
    show -βNeg * (n₃ : ℝ) = -b by ring,
    show 1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃ = 1 - (n₁ : ℝ) + a + b by ring,
    show -1 + (n₁ : ℝ) - βPos * n₂ - βNeg * n₃ = -1 + (n₁ : ℝ) - a - b by ring,
    abs_mul, abs_mul, abs_mul, abs_div]
  calc (aPos ^ n₂ * aNeg ^ n₃ / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
          (|(ascPochhammer ℝ n₁).eval (-b)| *
            (|Real.Gamma (1 - (n₁ : ℝ) + a + b)| / |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
            |ubarLam ^ n₁| * |x ^ (-1 + (n₁ : ℝ) - a - b)|)
      = (aPos ^ n₂ * aNeg ^ n₃) * ((n₂.factorial : ℝ)⁻¹ * (n₃.factorial : ℝ)⁻¹) *
          (|(ascPochhammer ℝ n₁).eval (-b)| / (n₁.factorial : ℝ)) *
          |Real.Gamma (1 - (n₁ : ℝ) + a + b)| * |(Real.Gamma (1 + a) * Real.Gamma (-a))⁻¹| *
          |ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - a - b)| := by
          rw [div_eq_mul_inv (|Real.Gamma (1 - (n₁ : ℝ) + a + b)|),
            ← abs_inv (Real.Gamma (1 + a) * Real.Gamma (-a)), abs_mul (ubarLam ^ n₁)]; ring
    _ ≤ (max aPos aNeg) ^ N * ((2 : ℝ) ^ N / (N.factorial : ℝ)) * (2 * (4 : ℝ) ^ N) *
          (((Nat.floor (βMax * N) + 1).factorial : ℝ) *
            (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) * (N + 2 : ℝ) ^ τ) * Real.pi⁻¹ *
          ((max 1 ubarLam * max x x⁻¹) * (max 1 ubarLam * max x x⁻¹) ^ N) := by
          have haPN : aPos ^ n₂ * aNeg ^ n₃ ≤ (max aPos aNeg) ^ N :=
            (mul_le_mul (pow_le_pow_left₀ haPos.le haP _) (pow_le_pow_left₀ haNeg.le haN _)
              (by positivity) (by positivity)).trans_eq (pow_add _ _ _).symm
          gcongr
    _ = (2 * Real.pi⁻¹ * (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) *
            (max 1 ubarLam * max x x⁻¹)) *
          (((Nat.floor (βMax * N) + 1).factorial : ℝ) / (N.factorial : ℝ) *
            (4 * (8 * max aPos aNeg * (max 1 ubarLam * max x x⁻¹))) ^ N * (N + 2 : ℝ) ^ τ) *
          (1 / 4 : ℝ) ^ N := by
          have h44 : (4 : ℝ) ^ N * (1 / 4 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
          have h8 : (8 : ℝ) = 2 * 4 := by norm_num
          simp only [h8, mul_pow]
          calc _ = 2 * Real.pi⁻¹ * (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) *
                  (max 1 ubarLam * max x x⁻¹) *
                  (((Nat.floor (βMax * N) + 1).factorial : ℝ) / (N.factorial : ℝ) *
                    (2 ^ N * 4 ^ N * (max aPos aNeg) ^ N *
                      ((max 1 ubarLam) ^ N * (max x x⁻¹) ^ N)) * (N + 2 : ℝ) ^ τ) *
                  ((4 : ℝ) ^ N * (1 / 4 : ℝ) ^ N) := by rw [h44]; ring
            _ = _ := by ring
    _ ≤ _ := by have := hC₁ N; rw [← pow_add]; dsimp [N] at *; gcongr

/-- Under `IsDiophantineBetaPair βPos βNeg`, the unrolled triple series `(n₁, n₂, n₃) ∈ ℕ³` of
`tsDensitySeriesTerm` is unconditionally summable for every $x > 0$. -/
theorem summable_tsDensity_triple_series {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hdio : IsDiophantineBetaPair βPos βNeg) (hx : 0 < x) :
    Summable fun n : ℕ × ℕ × ℕ ↦
      tsDensitySeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) n.1 n.2.1 n.2.2 x := by
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, C, hC, τ, hbd⟩ := isDiophantineBetaPair_iff.mp hdio
  have hnr_eq := (isNonResonantBetaPair_iff.mp hdio.isNonResonant).2.2
  have haPos : 0 < tsScalePos αPos βPos := tsScalePos_pos hαPos hβPos0 hβPos1
  have haNeg : 0 < tsScaleNeg αNeg βNeg := tsScaleNeg_pos hαNeg hβNeg0 hβNeg1
  have hubar : 0 < tsLamSum lamPos lamNeg := tsLamSum_pos hlamPos hlamNeg
  obtain ⟨C_G, hC_G0, hC_G⟩ := exists_abs_inv_Gamma_Ioi_le
  let R₁ : ℝ := 8 * max (tsScalePos αPos βPos) (tsScaleNeg αNeg βNeg) *
    (max 1 (tsLamSum lamPos lamNeg) * max x x⁻¹)
  obtain ⟨C₁, _, hC₁_bd⟩ := exists_bdd_floor_mul_factorial_div
    (lt_max_of_lt_left hβPos0).le (max_lt hβPos1 hβNeg1) (by positivity : 0 ≤ 4 * R₁) τ
  let K₁ : ℝ := 2 * Real.pi⁻¹ * (1 + (C⁻¹ + Real.pi * (2 * C)⁻¹ * C_G)) *
    (max 1 (tsLamSum lamPos lamNeg) * max x x⁻¹)
  let B₁ : ℕ × ℕ × ℕ → ℝ := fun n ↦
    if n.1 ≤ n.2.1 + n.2.2 + 1 then K₁ * C₁ * ((1 / 4 : ℝ) ^ n.2.1 * (1 / 4 : ℝ) ^ n.2.2) else 0
  let R₂ : ℝ := max (tsScalePos αPos βPos) (tsScaleNeg αNeg βNeg) * max 1 (tsLamSum lamPos lamNeg)
  let K₂ : ℝ := Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹) * tsLamSum lamPos lamNeg
  let B₂ : ℕ × ℕ × ℕ → ℝ := fun n ↦
    K₂ * (((tsLamSum lamPos lamNeg * x) ^ n.1 / (n.1.factorial : ℝ)) *
      ((n.2.1 + 1 : ℝ) ^ τ * R₂ ^ n.2.1 / (n.2.1.factorial : ℝ)) *
      ((n.2.2 + 1 : ℝ) ^ τ * R₂ ^ n.2.2 / (n.2.2.factorial : ℝ)))
  let R₃ : ℝ := 4 * max (tsScalePos αPos βPos) (tsScaleNeg αNeg βNeg) *
    (max 1 (tsLamSum lamPos lamNeg) * max x x⁻¹)
  let K₃ : ℝ := 4 * Real.pi⁻¹ * (Real.pi * (2 * C)⁻¹ * C_G) *
    ((max 1 (tsLamSum lamPos lamNeg)) ^ 2 * max x x⁻¹)
  let B₃ : ℕ × ℕ × ℕ → ℝ := fun n ↦
    if n.2.1 + n.2.2 + 2 ≤ n.1 then
      K₃ * (((2 * tsLamSum lamPos lamNeg * x) ^ (n.1 - (n.2.1 + n.2.2 + 2)) /
          ((n.1 - (n.2.1 + n.2.2 + 2)).factorial : ℝ)) *
        ((n.2.1 + 1 : ℝ) ^ τ * R₃ ^ n.2.1 / (n.2.1.factorial : ℝ)) *
        ((n.2.2 + 1 : ℝ) ^ τ * R₃ ^ n.2.2 / (n.2.2.factorial : ℝ)))
    else 0
  have hterm_le : ∀ n : ℕ × ℕ × ℕ,
      ‖tsDensitySeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) n.1 n.2.1 n.2.2 x‖ ≤
        B₁ n + B₂ n + B₃ n := fun ⟨n₁, n₂, n₃⟩ ↦ by
    rcases eq_or_ne n₂ 0 with rfl | hn₂_ne
    · simp only [tsDensitySeriesTerm_def, tsDensityCoeffOne_def, tsDensityCoeffTwo_def,
        Nat.cast_zero, mul_zero, Real.Gamma_zero, zero_mul, div_zero, add_zero, norm_zero]
      have : 0 ≤ B₁ (n₁, 0, n₃) := by dsimp [B₁]; split_ifs <;> positivity
      have : 0 ≤ B₂ (n₁, 0, n₃) := by dsimp [B₂]; positivity
      have : 0 ≤ B₃ (n₁, 0, n₃) := by dsimp [B₃]; split_ifs <;> positivity
      linarith
    have hn₂ : 1 ≤ n₂ := Nat.one_le_iff_ne_zero.mpr hn₂_ne
    have h2 := abs_tsDensityCoeffTwo_le haPos haNeg hβPos0 hβPos1 hβNeg0 hβNeg1 hubar hx hC
      hbd hnr_eq (n₁ := n₁) (n₃ := n₃) hn₂
    dsimp only; rw [tsDensitySeriesTerm_def, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos haPos _), abs_of_pos (pow_pos haNeg _), abs_mul, abs_mul,
      abs_of_pos (Nat.cast_pos.mpr n₁.factorial_pos),
      abs_of_pos (Nat.cast_pos.mpr n₂.factorial_pos),
      abs_of_pos (Nat.cast_pos.mpr n₃.factorial_pos)]
    have htri := mul_le_mul_of_nonneg_left
      (abs_add_le (tsDensityCoeffOne βPos βNeg (tsLamSum lamPos lamNeg) n₁ n₂ n₃ x)
        (tsDensityCoeffTwo βPos βNeg (tsLamSum lamPos lamNeg) n₁ n₂ n₃ x))
      (by positivity : 0 ≤ tsScalePos αPos βPos ^ n₂ * tsScaleNeg αNeg βNeg ^ n₃ /
        ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial))
    rw [mul_add] at htri
    rcases le_or_gt n₁ (n₂ + n₃ + 1) with hle | hgt
    · have h1 := abs_tsDensityCoeffOne_head_le haPos haNeg hβPos0 hβPos1 hβNeg0 hβNeg1 hubar hx
        hC hC_G0 hC_G hbd hnr_eq hC₁_bd hn₂ hle
      have hB1 : B₁ (n₁, n₂, n₃) = K₁ * C₁ * ((1 / 4 : ℝ) ^ n₂ * (1 / 4 : ℝ) ^ n₃) := by
        dsimp [B₁]; rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
      have : 0 ≤ B₃ (n₁, n₂, n₃) := by dsimp [B₃]; split_ifs <;> positivity
      linarith
    · have h3 := abs_tsDensityCoeffOne_tail_le haPos haNeg hβPos0 hβPos1 hβNeg0 hβNeg1 hubar hx
        hC hC_G0 hC_G hbd hnr_eq hn₂ (by omega : n₂ + n₃ + 2 ≤ n₁)
      have hB3 : B₃ (n₁, n₂, n₃) = K₃ * (((2 * tsLamSum lamPos lamNeg * x) ^
            (n₁ - (n₂ + n₃ + 2)) / ((n₁ - (n₂ + n₃ + 2)).factorial : ℝ)) *
          ((n₂ + 1 : ℝ) ^ τ * R₃ ^ n₂ / (n₂.factorial : ℝ)) *
          ((n₃ + 1 : ℝ) ^ τ * R₃ ^ n₃ / (n₃.factorial : ℝ))) := by
        dsimp [B₃]; rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
      have : 0 ≤ B₁ (n₁, n₂, n₃) := by dsimp [B₁]; split_ifs <;> positivity
      linarith
  have hsum_B₁ : Summable B₁ := by
    have hgeo : Summable fun n : ℕ × ℕ × ℕ ↦
        (2 * K₁ * C₁) * ((1 / 2 : ℝ) ^ n.1 * (1 / 2 : ℝ) ^ n.2.1 * (1 / 2 : ℝ) ^ n.2.2) := by
      have hg := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      exact ((hg.mul_of_nonneg (hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity))
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (2 * K₁ * C₁)).congr
        fun _ ↦ by ring
    refine hgeo.of_nonneg_of_le (fun n ↦ by dsimp [B₁]; split_ifs <;> positivity) fun n ↦ ?_
    dsimp only [B₁]; split_ifs with hle
    · have h1 : (1 / 2 : ℝ) ^ (n.2.1 + n.2.2) ≤ (1 / 2 : ℝ) ^ (n.1 - 1) := by
        by_cases hn1 : n.1 = 0
        · simp only [hn1, Nat.zero_sub, pow_zero]
          exact pow_le_one₀ (by norm_num) (by norm_num)
        · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (1 / 2 : ℝ) ^ (n.1 - 1) ≤ 2 * (1 / 2 : ℝ) ^ n.1 := by
        rcases eq_or_ne n.1 0 with h0 | hne
        · simp [h0]
        · have hsub : n.1 = n.1 - 1 + 1 :=
            (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)).symm
          conv_rhs => rw [hsub, pow_succ']
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n.1 - 1)]
      calc K₁ * C₁ * ((1 / 4 : ℝ) ^ n.2.1 * (1 / 4 : ℝ) ^ n.2.2)
          = K₁ * C₁ * ((1 / 2 : ℝ) ^ (n.2.1 + n.2.2) *
              ((1 / 2 : ℝ) ^ n.2.1 * (1 / 2 : ℝ) ^ n.2.2)) := by
            rw [pow_add, show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow, mul_pow]; ring
        _ ≤ K₁ * C₁ * ((2 * (1 / 2 : ℝ) ^ n.1) * ((1 / 2 : ℝ) ^ n.2.1 * (1 / 2 : ℝ) ^ n.2.2)) := by
            gcongr; exact h1.trans h2
        _ = _ := by ring
    · positivity
  have hsum_prod_aux : ∀ (U R : ℝ), 0 ≤ U → 0 ≤ R →
      Summable fun m : ℕ × ℕ × ℕ ↦
        (U ^ m.1 / (m.1.factorial : ℝ)) *
          ((m.2.1 + 1 : ℝ) ^ τ * R ^ m.2.1 / (m.2.1.factorial : ℝ)) *
          ((m.2.2 + 1 : ℝ) ^ τ * R ^ m.2.2 / (m.2.2.factorial : ℝ)) := fun U R hU hR ↦ by
    have h1 := Real.summable_pow_div_factorial U
    have h2 := summable_add_one_pow_mul_pow_div_factorial hR τ
    have hnn : ∀ k : ℕ, 0 ≤ (k + 1 : ℝ) ^ τ * R ^ k / (k.factorial : ℝ) := fun k ↦
      div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hR _)) (Nat.cast_nonneg _)
    exact (h1.mul_of_nonneg (h2.mul_of_nonneg h2 hnn hnn) (fun _ ↦ by positivity)
      (fun m ↦ mul_nonneg (hnn m.1) (hnn m.2))).congr fun m ↦ by ring
  have hsum_B₂ : Summable B₂ :=
    ((hsum_prod_aux (tsLamSum lamPos lamNeg * x) R₂ (by positivity) (by positivity)).mul_left
      K₂).congr fun _ ↦ rfl
  have hsum_B₃ : Summable B₃ := by
    let ψ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun m ↦ (m.1 + (m.2.1 + m.2.2 + 2), m.2.1, m.2.2)
    have hψ_inj : Function.Injective ψ := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ hm ↦ by
      have h1 := congrArg Prod.fst hm
      have h2 := congrArg (fun p ↦ p.2.1) hm
      have h3 := congrArg (fun p ↦ p.2.2) hm
      dsimp [ψ] at h1 h2 h3; subst h2; subst h3; simp only [add_left_inj] at h1; subst h1; rfl
    have hB₃_zero : ∀ n ∉ Set.range ψ, B₃ n = 0 := fun n hn ↦ by
      dsimp [B₃]; split_ifs with hle
      · exfalso; exact hn ⟨(n.1 - (n.2.1 + n.2.2 + 2), n.2.1, n.2.2), by
          rcases n with ⟨a₁, a₂, a₃⟩; dsimp [ψ] at *; simp; omega⟩
      · rfl
    rw [← hψ_inj.summable_iff hB₃_zero]
    refine ((hsum_prod_aux (2 * tsLamSum lamPos lamNeg * x) R₃ (by positivity)
      (by positivity)).mul_left K₃).congr fun m ↦ ?_
    dsimp [B₃, ψ]; rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), Nat.add_sub_cancel]
  exact Summable.of_norm ((hsum_B₁.add hsum_B₂ |>.add hsum_B₃).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hterm_le)

/-- **Proposition 3.4**, unconditional triple `HasSum` over
$\mathbb{N}^3$ under `IsDiophantineBetaPair βPos βNeg`. -/
theorem hasSum_tsDensity_triple_series {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hdio : IsDiophantineBetaPair βPos βNeg) (hx : 0 < x) :
    HasSum (fun n : ℕ × ℕ × ℕ ↦
        tsDensitySeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) n.1 n.2.1 n.2.2 x)
      (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) := by
  have hsum := summable_tsDensity_triple_series hαPos hlamPos hαNeg hlamNeg hdio hx
  have hiter := hasSum_tsDensity_iterated_series hαPos hlamPos hαNeg hlamNeg hdio.isNonResonant hx
  let f : ℕ → ℕ → ℕ → ℝ := fun n₁ n₂ n₃ ↦
    tsDensitySeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) n₁ n₂ n₃ x
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × ℕ × ℕ :=
    ⟨fun p ↦ (p.2.2, p.1, p.2.1), fun n ↦ (n.2.1, n.2.2, n.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hsum_e : Summable fun p : ℕ × (ℕ × ℕ) ↦ f p.2.2 p.1 p.2.1 :=
    hsum.comp_injective e.injective
  have htsum_eq : (∑' n : ℕ × ℕ × ℕ, f n.1 n.2.1 n.2.2) =
      Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
        tsDensity αPos βPos lamPos αNeg βNeg lamNeg x := by
    rw [← Equiv.tsum_eq e (fun n : ℕ × ℕ × ℕ ↦ f n.1 n.2.1 n.2.2)]
    change (∑' p : ℕ × (ℕ × ℕ), f p.2.2 p.1 p.2.1) = _
    rw [hsum_e.tsum_prod' (fun n₂ ↦ hsum_e.prod_factor n₂)]
    have hinner : ∀ n₂ : ℕ, (∑' p : ℕ × ℕ, f p.2 n₂ p.1) = ∑' n₃ : ℕ, ∑' n₁ : ℕ, f n₁ n₂ n₃ :=
      fun n₂ ↦ (hsum_e.prod_factor n₂).tsum_prod' (fun n₃ ↦ (hsum_e.prod_factor n₂).prod_factor n₃)
    simp_rw [hinner]
    exact hiter.tsum_eq
  exact hsum.hasSum_iff.mpr htsum_eq

/-- **Proposition 3.4** (`\label{prop:series_density_GTS}`, `\eqref{eq:serie-gts-density}`),
unconditional triple `tsum` over $\mathbb{N}^3$ under `IsDiophantineBetaPair βPos βNeg`. -/
theorem tsDensity_eq_tsum_triple {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hdio : IsDiophantineBetaPair βPos βNeg) (hx : 0 < x) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) *
        ∑' n : ℕ × ℕ × ℕ,
          tsDensitySeriesTerm αPos βPos αNeg βNeg (tsLamSum lamPos lamNeg) n.1 n.2.1 n.2.2 x := by
  have htsum := (hasSum_tsDensity_triple_series hαPos hlamPos hαNeg hlamNeg hdio hx).tsum_eq
  calc tsDensity αPos βPos lamPos αNeg βNeg lamNeg x
      = Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) *
          (Real.exp (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) *
            tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) := by
        rw [← mul_assoc, ← Real.exp_add,
          show tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x +
            (-tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg + lamPos * x) = 0 by ring,
          Real.exp_zero, one_mul]
    _ = _ := by rw [← htsum]

/-! ### Part 3: Corollary 3.0.1 — Negative half-line series expansion -/

/-- Symmetry of `IsNonResonantBetaPair` under
$(\beta_+, \beta_-) \leftrightarrow (\beta_-, \beta_+)$. -/
theorem IsNonResonantBetaPair.symm {βPos βNeg : ℝ} (h : IsNonResonantBetaPair βPos βNeg) :
    IsNonResonantBetaPair βNeg βPos := by
  obtain ⟨hPos, hNeg, hnr⟩ := isNonResonantBetaPair_iff.mp h
  exact isNonResonantBetaPair_iff.mpr ⟨hNeg, hPos, fun n₂ n₃ hn m hm ↦
    hnr n₃ n₂ (by omega) m (by linarith)⟩

/-- Symmetry of `IsDiophantineBetaPair` under
$(\beta_+, \beta_-) \leftrightarrow (\beta_-, \beta_+)$. -/
theorem IsDiophantineBetaPair.symm {βPos βNeg : ℝ} (h : IsDiophantineBetaPair βPos βNeg) :
    IsDiophantineBetaPair βNeg βPos := by
  obtain ⟨hPos, hNeg, C, hC, τ, hbd⟩ := isDiophantineBetaPair_iff.mp h
  refine isDiophantineBetaPair_iff.mpr ⟨hNeg, hPos, C, hC, τ, fun n₂ n₃ hn m ↦ ?_⟩
  simpa [add_comm (n₂ : ℝ) n₃, add_comm ((n₂ : ℝ) * βNeg) ((n₃ : ℝ) * βPos)] using
    hbd n₃ n₂ (by omega) m

/-- **Corollary 3.0.1**, iterated form for $x < 0$. -/
theorem tsDensity_neg_eq_tsum_iterated {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hnr : IsNonResonantBetaPair βPos βNeg) (hx : x < 0) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      Real.exp (tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos - lamNeg * (-x)) *
        ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          tsDensitySeriesTerm αNeg βNeg αPos βPos (tsLamSum lamNeg lamPos) n₁ n₂ n₃ (-x) := by
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isNonResonantBetaPair_iff.mp hnr
  conv_lhs => rw [← neg_neg x, tsDensity_neg hαPos hβPos0.le hβPos1 hlamPos
    hαNeg hβNeg0.le hβNeg1 hlamNeg]
  exact tsDensity_eq_tsum_iterated hαNeg hlamNeg hαPos hlamPos hnr.symm (neg_pos.mpr hx)

/-- **Corollary 3.0.1**, triple-series form for $x < 0$. -/
theorem tsDensity_neg_eq_tsum_triple {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hdio : IsDiophantineBetaPair βPos βNeg) (hx : x < 0) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      Real.exp (tsGammaParam αNeg βNeg lamNeg αPos βPos lamPos - lamNeg * (-x)) *
        ∑' n : ℕ × ℕ × ℕ,
          tsDensitySeriesTerm
            αNeg βNeg αPos βPos (tsLamSum lamNeg lamPos) n.1 n.2.1 n.2.2 (-x) := by
  obtain ⟨⟨hβPos0, hβPos1⟩, ⟨hβNeg0, hβNeg1⟩, _⟩ := isDiophantineBetaPair_iff.mp hdio
  conv_lhs => rw [← neg_neg x, tsDensity_neg hαPos hβPos0.le hβPos1 hlamPos
    hαNeg hβNeg0.le hβNeg1 hlamNeg]
  exact tsDensity_eq_tsum_triple hαNeg hlamNeg hαPos hlamPos hdio.symm (neg_pos.mpr hx)

/-! ### Part 4: Discrepancy witnesses and pole verification -/

/-- Exact pole family $P_1(\bm{n})$ solving
$(U_{\mathrm{TS}}\bm{s} + \bm{u}_{\mathrm{TS}})_{\{0,3,4\}} = -\bm{n}$, including the $/2$ factors
on $\beta_+ n_2$ and $\beta_- n_3$. -/
theorem tsDensity_P1_true_solves {βPos βNeg : ℝ} (hβPos : βPos ≠ 0) (hβNeg : βNeg ≠ 0)
    (n : Fin 3 → ℕ) :
    affGammaArg (rowSubmatrix (tsDensityMatrixU βPos βNeg) ![0, 3, 4])
        (tsDensityVecU ∘ ![0, 3, 4])
        ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
          -(n 0 : ℂ) + (βPos * n 1 : ℂ) / 2 + (βNeg * n 2 : ℂ) / 2] =
      fun i ↦ -(n i : ℂ) := by
  ext i; fin_cases i <;>
    simp [affGammaArg_apply, rowSubmatrix_apply, tsDensityMatrixU_def, tsDensityVecU_def,
      Fin.sum_univ_three]
  · ring
  · have hC : (βPos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβPos; field_simp [hC]
  · have hC : (βNeg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβNeg; field_simp [hC]

/-- Exact pole family $P_2(\bm{n})$ solving
$(U_{\mathrm{TS}}\bm{s} + \bm{u}_{\mathrm{TS}})_{\{1,3,4\}} = -\bm{n}$, including the $/2$ factors
on $\beta_+ n_2$ and $\beta_- n_3$. -/
theorem tsDensity_P2_true_solves {βPos βNeg : ℝ} (hβPos : βPos ≠ 0) (hβNeg : βNeg ≠ 0)
    (n : Fin 3 → ℕ) :
    affGammaArg (rowSubmatrix (tsDensityMatrixU βPos βNeg) ![1, 3, 4])
        (tsDensityVecU ∘ ![1, 3, 4])
        ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
          -1 - (n 0 : ℂ) - (βPos * n 1 : ℂ) / 2 - (βNeg * n 2 : ℂ) / 2] =
      fun i ↦ -(n i : ℂ) := by
  ext i; fin_cases i <;>
    simp [affGammaArg_apply, rowSubmatrix_apply, tsDensityMatrixU_def, tsDensityVecU_def,
      Fin.sum_univ_three]
  · ring
  · have hC : (βPos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβPos; field_simp [hC]
  · have hC : (βNeg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβNeg; field_simp [hC]

/-- Both true pole families $P_1(\bm{n})$ and $P_2(\bm{n})$ belong to the admissible half-space
$\Pi_{\bm{\Delta}}$ for every admissible contour `c` and every $\bm{n} \in \mathbb{N}^3$. -/
theorem tsDensity_poles_mem_mbAdmissibleHalfSpace {βPos βNeg : ℝ}
    (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1)
    {c : Fin 3 → ℝ} (hc : IsTsDensityContour βPos βNeg c) (n : Fin 3 → ℕ) :
    ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
        -(n 0 : ℂ) + (βPos * n 1 : ℂ) / 2 + (βNeg * n 2 : ℂ) / 2] ∈
        mbAdmissibleHalfSpace (mbCharVec (n := 3) le_rfl (by decide : 2 ≤ 3)
          (tsDensityMatrixU βPos βNeg) tsDensityMatrixD) c ∧
      ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
        -1 - (n 0 : ℂ) - (βPos * n 1 : ℂ) / 2 - (βNeg * n 2 : ℂ) / 2] ∈
        mbAdmissibleHalfSpace (mbCharVec (n := 3) le_rfl (by decide : 2 ≤ 3)
          (tsDensityMatrixU βPos βNeg) tsDensityMatrixD) c := by
  obtain ⟨hc0, hc1, hmax, _⟩ := (isTsDensityContour_iff hβPos0 hβNeg0 c).mp hc
  have hmax1 : (c 0 + c 1) / 2 < c 2 := (max_lt_iff.mp hmax).1
  have hRHS_pos : 0 < ∑ i : Fin 3, mbCharVec (n := 3) le_rfl (by decide : 2 ≤ 3)
      (tsDensityMatrixU βPos βNeg) tsDensityMatrixD i * c i := by
    rw [tsDensity_mbCharVec, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : 0 < (1 - βPos⁻¹) * c 0 :=
      mul_pos_of_neg_of_neg (sub_neg.mpr ((one_lt_inv₀ hβPos0).mpr hβPos1)) hc0
    have h2 : 0 < (1 - βNeg⁻¹) * c 1 :=
      mul_pos_of_neg_of_neg (sub_neg.mpr ((one_lt_inv₀ hβNeg0).mpr hβNeg1)) hc1
    linarith
  have hre1 : (∑ i : Fin 3, (mbCharVec (n := 3) le_rfl (by decide : 2 ≤ 3)
        (tsDensityMatrixU βPos βNeg) tsDensityMatrixD i : ℂ) *
      ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
        -(n 0 : ℂ) + (βPos * n 1 : ℂ) / 2 + (βNeg * n 2 : ℂ) / 2] i).re ≤ 0 := by
    rw [tsDensity_mbCharVec, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.add_re,
      Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.neg_re, zero_mul, sub_zero]
    rw [show (1 / 2 - βPos⁻¹) * (βPos * n 1) + (1 / 2 - βNeg⁻¹) * (βNeg * n 2) +
        1 * (-(n 0 : ℝ) + βPos * n 1 / 2 + βNeg * n 2 / 2) =
      (βPos - 1) * n 1 + (βNeg - 1) * n 2 - n 0 by field_simp [hβPos0.ne', hβNeg0.ne']; ring]
    have h1 : (βPos - 1) * n 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    have h2 : (βNeg - 1) * n 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) (n 0)]
  have hre2 : (∑ i : Fin 3, (mbCharVec (n := 3) le_rfl (by decide : 2 ≤ 3)
        (tsDensityMatrixU βPos βNeg) tsDensityMatrixD i : ℂ) *
      ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
        -1 - (n 0 : ℂ) - (βPos * n 1 : ℂ) / 2 - (βNeg * n 2 : ℂ) / 2] i).re ≤ 0 := by
    rw [tsDensity_mbCharVec, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.neg_re, Complex.one_re, zero_mul, sub_zero]
    rw [show (1 / 2 - βPos⁻¹) * (βPos * n 1) + (1 / 2 - βNeg⁻¹) * (βNeg * n 2) +
        1 * (-1 - (n 0 : ℝ) - βPos * n 1 / 2 - βNeg * n 2 / 2) =
      -1 - (n 0 : ℝ) - n 1 - n 2 by field_simp [hβPos0.ne', hβNeg0.ne']; ring]
    linarith [Nat.cast_nonneg (α := ℝ) (n 0), Nat.cast_nonneg (α := ℝ) (n 1),
      Nat.cast_nonneg (α := ℝ) (n 2)]
  exact ⟨mem_mbAdmissibleHalfSpace_iff.mpr (by linarith),
    mem_mbAdmissibleHalfSpace_iff.mpr (by linarith)⟩

/-- Discrepancy witness for `sections/3_series_ts_new_notations.tex` (line 563): omitting `/2` from
$-n_1 + \beta_+ n_2 / 2 + \beta_- n_3 / 2$ fails to solve the linear system
$(U_{\mathrm{TS}}\bm{s} + \bm{u}_{\mathrm{TS}})_{\{0,3,4\}} = -\bm{n}$ whenever $n_2 + n_3 > 0$. -/
theorem tsDensity_P1_source_missing_half_ne_root {βPos βNeg : ℝ}
    (hβPos : 0 < βPos) (hβNeg : 0 < βNeg) (n : Fin 3 → ℕ) (hn : 0 < n 1 + n 2) :
    affGammaArg (rowSubmatrix (tsDensityMatrixU βPos βNeg) ![0, 3, 4])
        (tsDensityVecU ∘ ![0, 3, 4])
        ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
          -(n 0 : ℂ) + (βPos * n 1 : ℂ) + (βNeg * n 2 : ℂ)] ≠
      fun i ↦ -(n i : ℂ) := by
  intro h
  have h0 := congrArg Complex.re (congrFun h 0)
  simp only [affGammaArg_apply, rowSubmatrix_apply, tsDensityMatrixU_def, tsDensityVecU_def,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Function.comp_apply, Matrix.of_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.natCast_re, zero_mul, sub_zero] at h0
  rcases eq_or_ne (n 1) 0 with h1 | h1
  · have h2 : (1 : ℝ) ≤ n 2 := by exact_mod_cast (by omega : 1 ≤ n 2)
    nlinarith
  · have h1' : (1 : ℝ) ≤ n 1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
    have h2' : (0 : ℝ) ≤ n 2 := Nat.cast_nonneg _
    nlinarith

/-- Discrepancy witness for `sections/3_series_ts_new_notations.tex` (line 564): omitting `/2` from
$-1 - n_1 - \beta_+ n_2 / 2 - \beta_- n_3 / 2$ fails to solve the linear system
$(U_{\mathrm{TS}}\bm{s} + \bm{u}_{\mathrm{TS}})_{\{1,3,4\}} = -\bm{n}$ whenever $n_2 + n_3 > 0$. -/
theorem tsDensity_P2_source_missing_half_ne_root {βPos βNeg : ℝ}
    (hβPos : 0 < βPos) (hβNeg : 0 < βNeg) (n : Fin 3 → ℕ) (hn : 0 < n 1 + n 2) :
    affGammaArg (rowSubmatrix (tsDensityMatrixU βPos βNeg) ![1, 3, 4])
        (tsDensityVecU ∘ ![1, 3, 4])
        ![(βPos * n 1 : ℂ), (βNeg * n 2 : ℂ),
          -1 - (n 0 : ℂ) - (βPos * n 1 : ℂ) - (βNeg * n 2 : ℂ)] ≠
      fun i ↦ -(n i : ℂ) := by
  intro h
  have h0 := congrArg Complex.re (congrFun h 0)
  simp only [affGammaArg_apply, rowSubmatrix_apply, tsDensityMatrixU_def, tsDensityVecU_def,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Function.comp_apply, Matrix.of_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.neg_re,
    Complex.natCast_re, zero_mul, sub_zero] at h0
  rcases eq_or_ne (n 1) 0 with h1 | h1
  · have h2 : (1 : ℝ) ≤ n 2 := by exact_mod_cast (by omega : 1 ≤ n 2)
    nlinarith
  · have h1' : (1 : ℝ) ≤ n 1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
    have h2' : (0 : ℝ) ≤ n 2 := Nat.cast_nonneg _
    nlinarith

/-- Discrepancy witness for `sections/3_series_ts_new_notations.tex`
(`\eqref{eq:serie-gts-density}`, lines 525–526): the literal ratio
$\Gamma(n_1 - \beta_- n_3)/\Gamma(-\beta_- n_3)$ vanishes identically on the $n_3 = 0$ boundary
slice under $\Gamma(0) = 0$, whereas the true coefficient `tsDensityCoeffOne` at
$(n_1, n_2, n_3) = (0, 1, 0)$ is nonzero for every $x > 0$ and $\beta_+ \in (0, 1)$. -/
theorem tsDensityCoeffOne_literal_source_slice_n3_zero_eq_zero
    {βPos βNeg ubarLam x : ℝ} (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hx : 0 < x) :
    (∀ n₁ n₂ : ℕ,
      (Real.Gamma ((n₁ : ℝ) - βNeg * (0 : ℕ)) / Real.Gamma (-βNeg * (0 : ℕ))) *
        (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * (0 : ℕ)) /
          (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
        ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - βPos * n₂ - βNeg * (0 : ℕ)) = 0) ∧
      tsDensityCoeffOne βPos βNeg ubarLam 0 1 0 x ≠ 0 := by
  refine ⟨fun _ _ ↦ by simp [Real.Gamma_zero], ?_⟩
  rw [(tsDensityCoeffOne_n3_zero (βNeg := βNeg) (ubarLam := ubarLam) (x := x) hβPos0 1).2]
  have hGne : Real.Gamma (-βPos * (1 : ℕ)) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦ by
    rw [Nat.cast_one, mul_one] at hk
    rcases k with _ | k
    · rw [Nat.cast_zero, neg_zero] at hk; linarith
    · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
  exact div_ne_zero (Real.rpow_pos_of_pos hx _).ne' hGne

/-- Discrepancy witness for Assumption 1 (`\label{assum:beta-irra}`, lines 502–506):
irrationality of both $\beta_+, \beta_- \in (0, 1)$ alone does not exclude integer pole collisions
$n_2 \beta_+ + n_3 \beta_- \in \mathbb{Z}$, as witnessed by
$\beta_+ = \sqrt{2} - 1$ and $\beta_- = 2 - \sqrt{2}$. -/
theorem exists_isIrrationalBetaPair_not_isNonResonant :
    ∃ βPos βNeg : ℝ, IsIrrationalBetaPair βPos βNeg ∧ ¬ IsNonResonantBetaPair βPos βNeg := by
  have h2_lo : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2_hi : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨Real.sqrt 2 - 1, 2 - Real.sqrt 2, ?_, ?_⟩
  · rw [isIrrationalBetaPair_iff]
    exact ⟨⟨by linarith, by linarith⟩,
      by simpa using (irrational_sub_ratCast_iff (q := 1)).mpr irrational_sqrt_two,
      ⟨by linarith, by linarith⟩,
      by simpa using (irrational_ratCast_sub_iff (q := 2)).mpr irrational_sqrt_two⟩
  · intro hnr
    apply (isNonResonantBetaPair_iff.mp hnr).2.2 1 1 (by omega) 1
    norm_num

end Papers.arxiv_2510_01211
