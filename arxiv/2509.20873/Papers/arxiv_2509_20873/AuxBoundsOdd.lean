module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20873.Defs
public import Papers.arxiv_2509_20873.StechkinLemmas

import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Explicit Bounds for the Odd Auxiliary Stechkin Differences $j_{f, 1}$ and $j_{f, 3}$

This module formalizes Lemmas 5.2, 5.5, and 5.6 of Creech, Hamieh, Khunger, Sinha, Streipel, and
Tsang (*Explicit zero-free regions for automorphic $L$-functions*, `arXiv:2509.20873v1`):

1. **Lemma 5.2** (`stechkinDiff_one_ge_bound`, `stechkinDiff_one_lt_bound`,
   `stechkinDiff_one_zero_bound`): unconditional upper bounds on $j_{f, 1}(\sigma, t)$ and
   $j_{f, 1}(\sigma, 0)$ for any positive even-weight newform with trivial nebentypus (`f.χ = 1`),
   proved under standard Lean axioms.
2. **Simple real-zero counterexample to the abstract zero-sum step** (`simpleRealZeroLData`,
   `simpleRealZeroLData_props`, `simpleRealZeroLData_completed_three_fourths`,
   `simpleRealZeroLData_completedZeroMult_three_fourths`,
   `simpleRealZeroLData_stechkin_pair_step_false`): a concrete self-dual entire order-$\le 1$
   `AnalyticLFunctionData` record demonstrating that the abstract conjugate-pair zero-isolation
   step Eq. `(eqn:sum-zeros-jf(sigma,0))` at $t = 0$ fails when $\rho_0 \in (1/2, 1)$ is a simple
   real zero (proved under standard Lean axioms). This refutes only that proof step on general
   `AnalyticLFunctionData`, not Lemma 5.2 or Theorem 1.1 for `HeckeRing.GL2.Newform N k`.
3. **Lemmas 5.5 and 5.6** (`stechkinDiff_three_ge_bound`, `stechkinDiff_three_lt_bound`,
   `stechkinDiff_three_three_mul_ge_bound`, `stechkinDiff_three_three_mul_lt_bound`): explicit
   upper bounds on $j_{f, 3}(\sigma, t)$ and $j_{f, 3}(\sigma, 3t)$ for squarefree level $N$,
   positive even weight $k$, and trivial nebentypus `f.χ = 1`.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex ComplexConjugate Real Filter Set TauCeti.LFunctions PaperLib.LSeries

/-! ### Shared Arithmetic and Sharpened Digamma Helpers -/

private lemma two_le_of_pos_even_odd {k : ℤ} (hk : 0 < k) (hkeven : Even k) : 2 ≤ k := by
  obtain ⟨r, rfl⟩ := hkeven; omega

private lemma stechkinKappa_mul_log_two_pi_ge :
    (0.55278640 : ℝ) * 1.8378770 ≤ Real.stechkinKappa * Real.log (2 * Real.pi) :=
  mul_le_mul stechkinKappa_bounds.1.le log_two_pi_bounds.1.le (by norm_num)
    Real.stechkinKappa_pos.le

private lemma re_inv_ofReal_sub_add_im (x y : ℝ) :
    ((((x : ℂ) + (y : ℂ) * Complex.I)⁻¹).re) = x / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_re]
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have hns : Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I) = x ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hre, hns]

private lemma digamma_stechkin_sharp_drop {σ a t : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (ha : 1 / 2 ≤ a) (m : ℕ) :
    (Complex.digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re -
      (1 / Real.sqrt 5) *
        (Complex.digamma
          ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re ≤
      (Real.stechkinKappa / 2) * Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) +
        1 / (Real.sqrt 2 * ((1 + a) ^ 2 + ((m : ℝ) * t) ^ 2)) := by
  have h := Complex.re_digamma_stechkin_diff_le_sharp_uniform hσ₁ hσ₂ (by linarith) m (t := t)
  set D : ℝ := (Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2
  have hD : 0 < D := by
    have : 0 < Real.goldenRatio + a := by linarith [Real.goldenRatio_pos]
    positivity
  have hφa : (1.6180339 + 1 / 2 : ℝ) ≤ Real.goldenRatio + a := by linarith [goldenRatio_bounds.1]
  have hcoef_lo : (0.55278640 : ℝ) * (1.6180339 + 1 / 2) / 2 ≤
      Real.stechkinKappa * (Real.goldenRatio + a) / 2 := by
    have h1 := mul_le_mul stechkinKappa_bounds.1.le hφa (by norm_num) Real.stechkinKappa_pos.le
    linarith
  have hcoef_hi : 1 / (Real.sqrt 5 * Real.sqrt 2) ≤ 1 / (2.2360679 * 1.4142135) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (mul_le_mul sqrt_five_bounds.1.le sqrt_two_bounds.1.le (by norm_num) (by positivity))
  have hnum : 1 / (Real.sqrt 5 * Real.sqrt 2) ≤ Real.stechkinKappa * (Real.goldenRatio + a) / 2 :=
    hcoef_hi.trans ((by norm_num : (1 : ℝ) / (2.2360679 * 1.4142135) ≤
      0.55278640 * (1.6180339 + 1 / 2) / 2).trans hcoef_lo)
  have hdrop : 1 / (Real.sqrt 5 * Real.sqrt 2 * D) ≤
      Real.stechkinKappa * ((Real.goldenRatio + a) / (2 * D)) := by
    have h1 : 1 / (Real.sqrt 5 * Real.sqrt 2 * D) = (1 / (Real.sqrt 5 * Real.sqrt 2)) / D := by
      rw [div_div]
    have h2 : Real.stechkinKappa * ((Real.goldenRatio + a) / (2 * D)) =
        (Real.stechkinKappa * (Real.goldenRatio + a) / 2) / D := by
      rw [div_div, mul_div_assoc]
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hnum hD.le
  linarith

private lemma digamma_stechkin_sharp_ge {σ k a a₀ c t L : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (hk : 2 ≤ k) (ha : 1 / 2 ≤ a) (ha₀ : 0 < a₀)
    (ha₀_le : a₀ ≤ 1 + a) (hc : (Real.goldenRatio + a) / k ≤ c) (m : ℕ) (ht : 1 ≤ |t|)
    (hL : Real.log (c ^ 2 + (m : ℝ) ^ 2 / 4) ≤ L) (hL_nn : 0 ≤ L) :
    (Complex.digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re -
      (1 / Real.sqrt 5) *
        (Complex.digamma
          ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re ≤
      Real.stechkinKappa * Real.log |t| + Real.stechkinKappa * Real.log k +
        (0.55278641 / 2) * L + 1 / (1.4142135 * (a₀ ^ 2 + (m : ℝ) ^ 2)) := by
  have hdrop := digamma_stechkin_sharp_drop hσ₁ hσ₂ ha m (t := t)
  have hk_pos : 0 < k := by linarith
  have ht_pos : 0 < |t| := by linarith
  have hφa_pos : 0 < Real.goldenRatio + a := by linarith [Real.goldenRatio_pos]
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos hφa_pos hk_pos) hc
  have hratio : (Real.goldenRatio + a) / (k * |t|) ≤ c :=
    (div_le_div_of_nonneg_left hφa_pos.le hk_pos (le_mul_of_one_le_right hk_pos.le ht)).trans hc
  have hm_ratio : (m : ℝ) / k ≤ (m : ℝ) / 2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) zero_lt_two hk
  have harg_eq : (Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2 =
      (k * |t|) ^ 2 * (((Real.goldenRatio + a) / (k * |t|)) ^ 2 + ((m : ℝ) / k) ^ 2) := by
    have hkt : k * |t| ≠ 0 := (mul_pos hk_pos ht_pos).ne'
    have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    field_simp [hkt, hk_pos.ne']
    rw [htsq]
  have hsq_le : ((Real.goldenRatio + a) / (k * |t|)) ^ 2 + ((m : ℝ) / k) ^ 2 ≤
      c ^ 2 + (m : ℝ) ^ 2 / 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hratio 2
    have h2 := pow_le_pow_left₀ (by positivity) hm_ratio 2
    linarith [show ((m : ℝ) / 2) ^ 2 = (m : ℝ) ^ 2 / 4 by ring]
  have hlog : Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) ≤
      2 * Real.log k + 2 * Real.log |t| + L := by
    rw [harg_eq, Real.log_mul (pow_ne_zero 2 (mul_pos hk_pos ht_pos).ne') (by positivity),
      Real.log_pow, Real.log_mul hk_pos.ne' ht_pos.ne']
    have hl := (Real.log_le_log (by positivity) hsq_le).trans hL
    push_cast; linarith
  have hmain : (Real.stechkinKappa / 2) *
        Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) ≤
      Real.stechkinKappa * Real.log |t| + Real.stechkinKappa * Real.log k +
        (0.55278641 / 2) * L := by
    have h1 := mul_le_mul_of_nonneg_left hlog (a := Real.stechkinKappa / 2)
      (by linarith [Real.stechkinKappa_pos])
    have h2 : (Real.stechkinKappa / 2) * L ≤ (0.55278641 / 2) * L :=
      mul_le_mul_of_nonneg_right (by linarith [stechkinKappa_bounds.2]) hL_nn
    linarith
  have herr : 1 / (Real.sqrt 2 * ((1 + a) ^ 2 + ((m : ℝ) * t) ^ 2)) ≤
      1 / (1.4142135 * (a₀ ^ 2 + (m : ℝ) ^ 2)) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have ht_sq : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have hden : a₀ ^ 2 + (m : ℝ) ^ 2 ≤ (1 + a) ^ 2 + ((m : ℝ) * t) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (m : ℝ)]
    exact mul_le_mul sqrt_two_bounds.1.le hden (by positivity) (by positivity)
  linarith

private lemma digamma_stechkin_sharp_lt {σ k a a₀ c t L : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (hk : 2 ≤ k) (ha : 1 / 2 ≤ a) (ha₀ : 0 < a₀)
    (ha₀_le : a₀ ≤ 1 + a) (hc : (Real.goldenRatio + a) / k ≤ c) (m : ℕ) (ht : |t| < 1)
    (hL : Real.log (c ^ 2 + (m : ℝ) ^ 2 / 4) ≤ L) (hL_nn : 0 ≤ L) :
    (Complex.digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re -
      (1 / Real.sqrt 5) *
        (Complex.digamma
          ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re ≤
      Real.stechkinKappa * Real.log k + (0.55278641 / 2) * L + 1 / (1.4142135 * a₀ ^ 2) := by
  have hdrop := digamma_stechkin_sharp_drop hσ₁ hσ₂ ha m (t := t)
  have hk_pos : 0 < k := by linarith
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  have hφa_pos : 0 < Real.goldenRatio + a := by linarith [Real.goldenRatio_pos]
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos hφa_pos hk_pos) hc
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have harg_le : (Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2 ≤
      k ^ 2 * (c ^ 2 + (m : ℝ) ^ 2 / 4) := by
    have h1 : (Real.goldenRatio + a) ^ 2 ≤ (k * c) ^ 2 := by
      have : Real.goldenRatio + a ≤ k * c := by
        have := mul_le_mul_of_nonneg_left hc hk_pos.le
        rwa [mul_div_cancel₀ _ hk_pos.ne'] at this
      exact pow_le_pow_left₀ hφa_pos.le this 2
    have h2 : ((m : ℝ) * t) ^ 2 ≤ k ^ 2 * ((m : ℝ) ^ 2 / 4) := by
      rw [mul_pow]; nlinarith [sq_nonneg (m : ℝ)]
    rw [mul_pow] at h1; linarith
  have hlog : Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) ≤ 2 * Real.log k + L := by
    have hl := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (pow_ne_zero 2 hk_pos.ne') (by positivity), Real.log_pow] at hl
    push_cast at hl; linarith
  have hmain : (Real.stechkinKappa / 2) *
        Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) ≤
      Real.stechkinKappa * Real.log k + (0.55278641 / 2) * L := by
    have h1 := mul_le_mul_of_nonneg_left hlog (a := Real.stechkinKappa / 2)
      (by linarith [Real.stechkinKappa_pos])
    have h2 : (Real.stechkinKappa / 2) * L ≤ (0.55278641 / 2) * L :=
      mul_le_mul_of_nonneg_right (by linarith [stechkinKappa_bounds.2]) hL_nn
    linarith
  have herr : 1 / (Real.sqrt 2 * ((1 + a) ^ 2 + ((m : ℝ) * t) ^ 2)) ≤
      1 / (1.4142135 * a₀ ^ 2) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hden : a₀ ^ 2 ≤ (1 + a) ^ 2 + ((m : ℝ) * t) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) * t)]
    exact mul_le_mul sqrt_two_bounds.1.le hden (by positivity) (by positivity)
  linarith

private lemma shift_one_ratio_le {k : ℤ} (hk : 2 ≤ k) :
    (Real.goldenRatio + ((k : ℝ) - 1) / 2) / (k : ℝ) ≤ 1.059017 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ (by linarith)]; linarith [goldenRatio_bounds.2]

private lemma shift_three_ratio_le {k : ℤ} (hk : 2 ≤ k) :
    (Real.goldenRatio + 3 / 2 * ((k : ℝ) - 1)) / (k : ℝ) ≤ 1.559017 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ (by linarith)]; linarith [goldenRatio_bounds.2]

private lemma log_c1_m1_le : Real.log ((1.059017 : ℝ) ^ 2 + (1 : ℝ) ^ 2 / 4) ≤ 0.31593 := by
  have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.059017 : ℝ) ^ 2 + (1 : ℝ) ^ 2 / 4))
    (r := (0.31593 : ℝ)) (by norm_num) 0 (by norm_num) (by norm_num)
  linarith

private lemma log_c2_m1_le : Real.log ((1.559017 : ℝ) ^ 2 + (1 : ℝ) ^ 2 / 4) ≤ 0.98602719 := by
  have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.559017 : ℝ) ^ 2 + (1 : ℝ) ^ 2 / 4))
    (r := (0.29288 : ℝ)) (by norm_num) 1 (by norm_num) (by norm_num)
  linarith

private lemma log_c1_m3_le : Real.log ((1.059017 : ℝ) ^ 2 + (3 : ℝ) ^ 2 / 4) ≤ 1.21537719 := by
  have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.059017 : ℝ) ^ 2 + (3 : ℝ) ^ 2 / 4))
    (r := (0.52223 : ℝ)) (by norm_num) 1 (by norm_num) (by norm_num)
  linarith

private lemma log_c2_m3_le : Real.log ((1.559017 : ℝ) ^ 2 + (3 : ℝ) ^ 2 / 4) ≤ 1.54342438 := by
  have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.559017 : ℝ) ^ 2 + (3 : ℝ) ^ 2 / 4))
    (r := (0.15713 : ℝ)) (by norm_num) 2 (by norm_num) (by norm_num)
  linarith

/-! ### Section 1: Lemma 5.2 (Unconditional Bounds on $j_{f, 1}(\sigma, t)$) -/

private lemma symmPowerLData_one_lFunction_zero_iff_completed_zero {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 0 < k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {s : ℂ} (hs : 0 < s.re) :
    lFunction (f.symmPowerLData 1) s = 0 ↔ (f.symmPowerLData 1).completed s = 0 := by
  have hγ := f.symmPowerLData_gammaFactor_ne_zero_of_re_pos hk 1 hs
  have hpow : (((f.symmPowerLData 1).conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Nat.cast_ne_zero.mpr (f.symmPowerLData 1).conductor.ne_zero))
  rw [HasMeromorphicContinuation.completed_eq_mul_lFunction
      (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ) (by simp) hγ, mul_eq_zero,
    or_iff_right (mul_ne_zero hpow hγ)]

private lemma stechkinDiff_one_eq {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    stechkinDiff f 1 σ t =
      (Real.stechkinKappa / 2) * Real.log N - Real.stechkinKappa * Real.log (2 * Real.pi) +
        ((Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re -
          (1 / Real.sqrt 5) *
            (Complex.digamma
              ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re) -
        ((∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
            ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
              (((σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
          (1 / Real.sqrt 5) *
            ∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
              ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
                (((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) := by
  have hre_s : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ]
  have hre_s₁ : 1 < ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simpa using hσ.trans (Real.lt_stechkinSigma₁ σ)
  have hf1 : auxLFunction f 1 = lFunction (f.symmPowerLData 1) := funext (auxLFunction_one f)
  rw [stechkinDiff_eq_neg_re_sub, hf1,
    logDeriv_symmPowerLData_one_lFunction_eq_LSeries hk f hχ hre_s,
    logDeriv_symmPowerLData_one_lFunction_eq_LSeries hk f hχ hre_s₁,
    f.neg_re_logDeriv_symmPower_one_LSeries_eq_tsum hk hχ hre_s,
    f.neg_re_logDeriv_symmPower_one_LSeries_eq_tsum hk hχ hre_s₁, Real.stechkinKappa_def]
  ring

private lemma symmPower_one_zero_sum_le_neg_single {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {σ y : ℝ} (hσ : 1 < σ) {ρ₀ : ℂ}
    (hρ₀ : (f.symmPowerLData 1).completed ρ₀ = 0) (hre : 1 / 2 < ρ₀.re) :
    -((∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
          ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
            (((σ : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) *
          ∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
            ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
              (((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) ≤
      -(Complex.stechkinKernel ((σ : ℂ) + (y : ℂ) * Complex.I) ρ₀ -
        (1 / Real.sqrt 5) *
          Complex.stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I) ρ₀) :=
  neg_completedZero_stechkin_tsum_le_neg_single (d := f.symmPowerLData 1) (by simp)
    (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ 1).isSelfDualOffZero
    (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ)
    (f.symmPowerLData_one_hasFunctionalEquation hk hχ)
    (f.symmPowerLData_one_orderLE hk hχ)
    (f.symmPowerLData_one_zero_strip hk hχ) hσ y hρ₀ hre

private lemma symmPower_one_zero_sum_le_neg_inv {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β₀ t σ : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ : 1 < σ) :
    -((∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
          ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
            (((σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) *
          ∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
            ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
              (((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) ≤
      -(1 / (σ - β₀)) := by
  set ρ₀ : ℂ := (β₀ : ℂ) + (t : ℂ) * Complex.I
  have hρ₀ : (f.symmPowerLData 1).completed ρ₀ = 0 :=
    (symmPowerLData_one_lFunction_zero_iff_completed_zero hk f hχ (by simp [ρ₀]; linarith)).mp hz
  have hstrip := f.symmPowerLData_one_zero_strip hk hχ ρ₀ hρ₀
  have hiso := symmPower_one_zero_sum_le_neg_single hk f hχ hσ (y := t) hρ₀ (by simpa [ρ₀] using hβ)
  have hsb := stechkin_lemma_b hσ (t := t) (z := ρ₀) (by simp [ρ₀]; linarith) hstrip.2
    (by simp [ρ₀])
  have hmain : (((σ : ℂ) + (t : ℂ) * Complex.I - ρ₀)⁻¹).re = 1 / (σ - β₀) := by
    have heq : (σ : ℂ) + (t : ℂ) * Complex.I - ρ₀ = ((σ - β₀ : ℝ) : ℂ) := by
      dsimp [ρ₀]; push_cast; ring
    rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hker : Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ =
      1 / (σ - β₀) + (((σ : ℂ) + (t : ℂ) * Complex.I - 1 + starRingEnd ℂ ρ₀)⁻¹).re := by
    rw [Complex.stechkinKernel_def, Complex.add_re, hmain]
  rw [hker] at hiso
  linarith

private lemma digamma_one_lt_comb {k : ℤ} (hk : 2 ≤ k) {σ t : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (ht : |t| < 1) :
    -Real.stechkinKappa * Real.log (2 * Real.pi) +
      ((Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re) ≤
      Real.stechkinKappa * Real.log k - 0.596438 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdig := digamma_stechkin_sharp_lt hσ₁ hσ₂ hkR (a := ((k : ℝ) - 1) / 2)
    (by linarith) (a₀ := 1.5) (by norm_num) (by linarith) (shift_one_ratio_le hk) 1 ht
    (by simpa using log_c1_m1_le) (by norm_num)
  have harg : ∀ u : ℝ, (u : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2 =
      (u : ℂ) + ((1 : ℕ) : ℂ) * (t : ℂ) * Complex.I + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) :=
    fun u ↦ by push_cast; ring
  rw [harg σ, harg (Real.stechkinSigma₁ σ)]
  have h2pi := stechkinKappa_mul_log_two_pi_ge
  linarith [show -(0.55278640 : ℝ) * 1.8378770 + (0.55278641 / 2) * 0.31593 +
    1 / (1.4142135 * 1.5 ^ 2) ≤ -0.596438 by norm_num]

/-- Lemma 5.2 (case `|t| ≥ 1`): unconditional Stechkin-difference upper bound on
`stechkinDiff f 1 σ t` for `1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_one_ge_bound {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (hkeven : Even k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β₀ t σ : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) (ht : 1 ≤ |t|) :
    stechkinDiff f 1 σ t ≤
      (Real.stechkinKappa / 2) * Real.log N + Real.stechkinKappa * Real.log |t| +
        Real.stechkinKappa * Real.log k - 1 / (σ - β₀) - 0.48973 := by
  have hk2 := two_le_of_pos_even_odd hk hkeven
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hid := stechkinDiff_one_eq hk f hχ hσ₁ t
  have hzero := symmPower_one_zero_sum_le_neg_inv hk f hχ hz hβ hσ₁
  have hdig := digamma_stechkin_sharp_ge hσ₁ hσ₂ hkR (a := ((k : ℝ) - 1) / 2)
    (by linarith) (a₀ := 1.5) (by norm_num) (by linarith) (shift_one_ratio_le hk2) 1 ht
    (by simpa using log_c1_m1_le) (by norm_num)
  have harg : ∀ u : ℝ, (u : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2 =
      (u : ℂ) + ((1 : ℕ) : ℂ) * (t : ℂ) * Complex.I + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) :=
    fun u ↦ by push_cast; ring
  rw [harg σ, harg (Real.stechkinSigma₁ σ)] at hid
  have h2pi := stechkinKappa_mul_log_two_pi_ge
  simp only [Nat.cast_one] at hdig
  have harg' : ∀ u : ℝ, (u : ℂ) + ((1 : ℕ) : ℂ) * (t : ℂ) * Complex.I +
        ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) =
      (u : ℂ) + 1 * (t : ℂ) * Complex.I + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) := fun _ ↦ by norm_num
  rw [harg' σ, harg' (Real.stechkinSigma₁ σ)] at hid
  linarith [show -(0.55278640 : ℝ) * 1.8378770 + (0.55278641 / 2) * 0.31593 +
    1 / (1.4142135 * (1.5 ^ 2 + 1 ^ 2)) ≤ -0.48973 by norm_num]

/-- Lemma 5.2 (case `|t| < 1`): unconditional Stechkin-difference upper bound on
`stechkinDiff f 1 σ t` for `1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_one_lt_bound {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (hkeven : Even k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β₀ t σ : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) (ht : |t| < 1) :
    stechkinDiff f 1 σ t ≤
      (Real.stechkinKappa / 2) * Real.log N + Real.stechkinKappa * Real.log k -
        1 / (σ - β₀) - 0.596438 := by
  have hid := stechkinDiff_one_eq hk f hχ hσ₁ t
  have hzero := symmPower_one_zero_sum_le_neg_inv hk f hχ hz hβ hσ₁
  have hdig := digamma_one_lt_comb (two_le_of_pos_even_odd hk hkeven) hσ₁ hσ₂ ht
  linarith

/-- Lemma 5.2 (case `t = 0`, `|t₀| < 1`, under non-real zero or multiplicity `≥ 2`): unconditional
Stechkin-difference upper bound on `stechkinDiff f 1 σ 0` for `1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_one_zero_bound {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (hkeven : Even k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β₀ t₀ σ : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t₀ : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) (ht₀ : |t₀| < 1)
    (hcase : t₀ ≠ 0 ∨
      2 ≤ (f.symmPowerLData 1).completedZeroMult ((β₀ : ℂ) + (t₀ : ℂ) * Complex.I)) :
    stechkinDiff f 1 σ 0 ≤
      (Real.stechkinKappa / 2) * Real.log N + Real.stechkinKappa * Real.log k -
        2 * (σ - β₀) / ((σ - β₀) ^ 2 + t₀ ^ 2) + 0.603562 := by
  have hid := stechkinDiff_one_eq hk f hχ hσ₁ 0
  have hdig := digamma_one_lt_comb (two_le_of_pos_even_odd hk hkeven) hσ₁ hσ₂ (t := 0)
    (by norm_num)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hid hdig
  set ρ₀ : ℂ := (β₀ : ℂ) + (t₀ : ℂ) * Complex.I
  have hρ₀ : (f.symmPowerLData 1).completed ρ₀ = 0 :=
    (symmPowerLData_one_lFunction_zero_iff_completed_zero hk f hχ (by simp [ρ₀]; linarith)).mp hz
  have hstrip := f.symmPowerLData_one_zero_strip hk hχ ρ₀ hρ₀
  have hcase' : ρ₀.im ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult ρ₀ := by
    simpa [ρ₀] using hcase
  have hiso := neg_completedZero_stechkin_tsum_le_neg_pair_of_im_ne_zero_or_two_le
    (d := f.symmPowerLData 1) (by simp)
    (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ 1).isSelfDualOffZero
    (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ)
    (f.symmPowerLData_one_hasFunctionalEquation hk hχ)
    (f.symmPowerLData_one_orderLE hk hχ)
    (f.symmPowerLData_one_zero_strip hk hχ) hσ₁ hρ₀ (by simpa [ρ₀] using hβ) hcase'
  have hm1 := mccurley_eq22_lemma hσ₁ hσ₂ (z := ρ₀) (by simp [ρ₀]; linarith) hstrip.2
    (by simpa [ρ₀] using ht₀)
  have hm2 := mccurley_eq22_lemma hσ₁ hσ₂ (z := starRingEnd ℂ ρ₀)
    (by simp [ρ₀]; linarith) (by simp [ρ₀]; simpa [ρ₀] using hstrip.2)
    (by simpa [ρ₀, abs_neg] using ht₀)
  have hk1 : Complex.stechkinKernel (σ : ℂ) ρ₀ =
      (σ - β₀) / ((σ - β₀) ^ 2 + t₀ ^ 2) + (((σ : ℂ) - 1 + starRingEnd ℂ ρ₀)⁻¹).re := by
    rw [Complex.stechkinKernel_def, Complex.add_re]
    have heq : (σ : ℂ) - ρ₀ = ((σ - β₀ : ℝ) : ℂ) + ((-t₀ : ℝ) : ℂ) * Complex.I := by
      dsimp [ρ₀]; push_cast; ring
    rw [heq, re_inv_ofReal_sub_add_im, neg_sq]
  have hk2 : Complex.stechkinKernel (σ : ℂ) (starRingEnd ℂ ρ₀) =
      (σ - β₀) / ((σ - β₀) ^ 2 + t₀ ^ 2) +
        (((σ : ℂ) - 1 + starRingEnd ℂ (starRingEnd ℂ ρ₀))⁻¹).re := by
    rw [Complex.stechkinKernel_def, Complex.add_re]
    have heq : (σ : ℂ) - starRingEnd ℂ ρ₀ = ((σ - β₀ : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I := by
      dsimp [ρ₀]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [heq, re_inv_ofReal_sub_add_im]
  rw [hk1, hk2] at hiso
  have h2 : 2 * (σ - β₀) / ((σ - β₀) ^ 2 + t₀ ^ 2) =
      (σ - β₀) / ((σ - β₀) ^ 2 + t₀ ^ 2) + (σ - β₀) / ((σ - β₀) ^ 2 + t₀ ^ 2) := by ring
  rw [neg_mul] at hdig
  linarith

/-! ### Section 2: Counterexample to the Abstract Simple Real-Zero Pair Step at $t = 0$ -/

/-- A concrete entire, self-dual, order-$\le 1$ `AnalyticLFunctionData` record whose completed
function `(s - 3 / 4) * (s - 1 / 4)` has simple real zeros at `3 / 4` and `1 / 4`. Used only to
refute the abstract zero-sum inequality step Eq. `(eqn:sum-zeros-jf(sigma,0))` on general
`AnalyticLFunctionData`, not Lemma 5.2 or Theorem 1.1 on `HeckeRing.GL2.Newform N k`. -/
noncomputable def simpleRealZeroLData : TauCeti.LFunctions.AnalyticLFunctionData where
  coeff := fun n ↦ if n = 1 then 1 else 0
  conductor := 1
  gammaR := 0
  gammaC := 0
  rootNumber := 1
  completed := fun s ↦ (s - 3 / 4) * (s - 1 / 4)
  polarOrder := 0

/-- Definitional expansion of `simpleRealZeroLData`. -/
theorem simpleRealZeroLData_def :
    simpleRealZeroLData =
      { coeff := fun n ↦ if n = 1 then 1 else 0
        conductor := 1
        gammaR := 0
        gammaC := 0
        rootNumber := 1
        completed := fun s ↦ (s - 3 / 4) * (s - 1 / 4)
        polarOrder := 0 } := by rfl

/-- `simpleRealZeroLData` is pole-free, self-dual, entire with functional equation and growth order
at most `1`, and all zeros of its completed function lie in `0 ≤ ρ.re ≤ 1`. -/
theorem simpleRealZeroLData_props :
    simpleRealZeroLData.polarOrder = 0 ∧
      IsSelfDual simpleRealZeroLData ∧
      simpleRealZeroLData.HasMeromorphicContinuation ∧
      simpleRealZeroLData.HasFunctionalEquation ∧
      TauCeti.OrderLE simpleRealZeroLData.entireCompletion 1 ∧
      ∀ ρ : ℂ, simpleRealZeroLData.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1 := by
  have hsd : IsSelfDual simpleRealZeroLData := by
    rw [isSelfDual_iff_components]
    refine ⟨fun n ↦ ?_, by simp [simpleRealZeroLData], by simp [simpleRealZeroLData],
      by simp [simpleRealZeroLData], fun s ↦ by simp [simpleRealZeroLData, map_ofNat],
      fun s ↦ by simp [simpleRealZeroLData]⟩
    dsimp [simpleRealZeroLData]; split_ifs <;> simp
  have hM : simpleRealZeroLData.HasMeromorphicContinuation :=
    ⟨fun _ ↦ ((analyticAt_id.sub analyticAt_const).mul
        (analyticAt_id.sub analyticAt_const)).meromorphicAt,
      fun _ hp ↦ absurd rfl hp,
      fun _ _ ↦ (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)⟩
  have hfe : simpleRealZeroLData.HasFunctionalEquation :=
    { norm_rootNumber := by simp [simpleRealZeroLData]
      polarOrder_one_sub_conj := fun _ ↦ rfl
      completed_eq := fun s _ _ ↦ by
        simp only [simpleRealZeroLData, AnalyticLFunctionData.dual_completed_apply, map_mul,
          map_sub, map_one, map_div₀, map_ofNat, Complex.conj_conj]; ring }
  have hent : simpleRealZeroLData.entireCompletion = simpleRealZeroLData.completed :=
    simpleRealZeroLData.entireCompletion_eq_completed_of_polarOrder_eq_zero rfl hM
  have hord : TauCeti.OrderLE simpleRealZeroLData.entireCompletion 1 := by
    let p : Polynomial ℂ :=
      (Polynomial.X - Polynomial.C (3 / 4 : ℂ)) * (Polynomial.X - Polynomial.C (1 / 4 : ℂ))
    have hp : simpleRealZeroLData.entireCompletion = p.eval := by
      ext s; rw [hent]; simp [p, simpleRealZeroLData]
    rw [hp]
    exact (Polynomial.orderLE_eval p).mono (by norm_num)
  have hstrip : ∀ ρ : ℂ, simpleRealZeroLData.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1 := by
    intro ρ hρ
    simp only [simpleRealZeroLData, mul_eq_zero, sub_eq_zero] at hρ
    rcases hρ with rfl | rfl <;> norm_num
  exact ⟨rfl, hsd, hM, hfe, hord, hstrip⟩

/-- `3 / 4` is a zero of `simpleRealZeroLData.completed`. -/
theorem simpleRealZeroLData_completed_three_fourths :
    simpleRealZeroLData.completed (3 / 4 : ℂ) = 0 := by
  simp [simpleRealZeroLData]

/-- `3 / 4` is a simple zero (`completedZeroMult = 1`) of `simpleRealZeroLData`. -/
theorem simpleRealZeroLData_completedZeroMult_three_fourths :
    simpleRealZeroLData.completedZeroMult (3 / 4 : ℂ) = 1 := by
  have hM := simpleRealZeroLData_props.2.2.1
  have hent : simpleRealZeroLData.entireCompletion = simpleRealZeroLData.completed :=
    simpleRealZeroLData.entireCompletion_eq_completed_of_polarOrder_eq_zero rfl hM
  have hd := MeromorphicOn.divisor_eq_analyticOrderNatAt hM.meromorphicOn_entireCompletion
    (hM.analyticAt_entireCompletion (3 / 4 : ℂ)) (Set.mem_univ (3 / 4 : ℂ))
  rw [AnalyticLFunctionData.completedZeroMult_def, hd, Int.toNat_natCast]
  let f₁ : ℂ → ℂ := fun s ↦ (s - 3 / 4) ^ 1
  let f₂ : ℂ → ℂ := fun s ↦ s - 1 / 4
  have hfac : simpleRealZeroLData.entireCompletion = f₁ * f₂ := by
    ext s; rw [hent]; simp [simpleRealZeroLData, f₁, f₂]
  have hf₁ : AnalyticAt ℂ f₁ (3 / 4 : ℂ) := (analyticAt_id.sub analyticAt_const).pow 1
  have hf₂ : AnalyticAt ℂ f₂ (3 / 4 : ℂ) := analyticAt_id.sub analyticAt_const
  have ho₁ : analyticOrderAt f₁ (3 / 4 : ℂ) = 1 :=
    analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := (3 / 4 : ℂ)) (n := 1)
  have ho₂ : analyticOrderAt f₂ (3 / 4 : ℂ) = 0 :=
    hf₂.analyticOrderAt_eq_zero.mpr (by dsimp [f₂]; norm_num)
  rw [analyticOrderNatAt, hfac, analyticOrderAt_mul hf₁ hf₂, ho₁, ho₂, add_zero]
  rfl

/-- At `σ = 1.1` and the simple real zero `ρ₀ = 3 / 4` of `simpleRealZeroLData`, the abstract
conjugate-pair Stechkin zero-sum inequality Eq. `(eqn:sum-zeros-jf(sigma,0))` at `t = 0` fails.
This refutes only that abstract proof step on general self-dual order-`≤ 1` `AnalyticLFunctionData`,
not Lemma 5.2 or Theorem 1.1 on `HeckeRing.GL2.Newform N k`. -/
theorem simpleRealZeroLData_stechkin_pair_step_false :
    let σ : ℝ := 1.1
    let ρ₀ : ℂ := (3 / 4 : ℂ)
    (1 < σ ∧ σ < Real.goldenRatio) ∧
    simpleRealZeroLData.completed ρ₀ = 0 ∧
    1 / 2 < ρ₀.re ∧ |ρ₀.im| < 1 ∧
    ¬ (-((∑' ρ : simpleRealZeroLData.completedZeroSupport,
          (simpleRealZeroLData.completedZeroMult ρ : ℝ) * (((σ : ℂ) - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) * ∑' ρ : simpleRealZeroLData.completedZeroSupport,
          (simpleRealZeroLData.completedZeroMult ρ : ℝ) *
            (((Real.stechkinSigma₁ σ : ℂ) - (ρ : ℂ))⁻¹).re) ≤
      -2 * (σ - ρ₀.re) / ((σ - ρ₀.re) ^ 2 + ρ₀.im ^ 2) + 1.2) := by
  intro σ ρ₀
  obtain ⟨hp, hsd, hM, hfe, -, -⟩ := simpleRealZeroLData_props
  have hent := simpleRealZeroLData.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM
  have hne : ∃ z : ℂ, simpleRealZeroLData.entireCompletion z ≠ 0 :=
    ⟨2, by rw [hent]; norm_num [simpleRealZeroLData]⟩
  have hmem₀ : (3 / 4 : ℂ) ∈ simpleRealZeroLData.completedZeroSupport :=
    (simpleRealZeroLData.mem_completedZeroSupport_iff hM hne).mpr
      (by rw [hent]; exact simpleRealZeroLData_completed_three_fourths)
  have hmem₁ : (1 / 4 : ℂ) ∈ simpleRealZeroLData.completedZeroSupport :=
    (simpleRealZeroLData.mem_completedZeroSupport_iff hM hne).mpr
      (by rw [hent]; simp [simpleRealZeroLData])
  let x₀ : simpleRealZeroLData.completedZeroSupport := ⟨3 / 4, hmem₀⟩
  let x₁ : simpleRealZeroLData.completedZeroSupport := ⟨1 / 4, hmem₁⟩
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [x₀, x₁] at hv
  have huniv : ∀ x : simpleRealZeroLData.completedZeroSupport, x ∈ ({x₀, x₁} : Finset _) := by
    intro x
    have hx0 := (simpleRealZeroLData.mem_completedZeroSupport_iff hM hne).mp x.2
    rw [hent] at hx0; simp only [simpleRealZeroLData, mul_eq_zero, sub_eq_zero] at hx0
    rcases hx0 with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h))
  have hm₀ := simpleRealZeroLData_completedZeroMult_three_fourths
  have hm₁ : simpleRealZeroLData.completedZeroMult (1 / 4 : ℂ) = 1 := by
    have h1 := simpleRealZeroLData.completedZeroMult_one_sub hsd.isSelfDualOffZero hM hfe (3 / 4)
    rw [show (1 : ℂ) - 3 / 4 = 1 / 4 by norm_num] at h1; exact h1.trans hm₀
  have hsum_σ : ∑' ρ : simpleRealZeroLData.completedZeroSupport,
      (simpleRealZeroLData.completedZeroMult ρ : ℝ) * (((σ : ℂ) - (ρ : ℂ))⁻¹).re =
      1 / (1.1 - 3 / 4) + 1 / (1.1 - 1 / 4) := by
    rw [tsum_eq_sum (s := ({x₀, x₁} : Finset _)) (fun x hx ↦ (hx (huniv x)).elim),
      Finset.sum_pair hx₀₁]
    have hsub : ∀ r : ℝ, (((σ : ℂ) - (r : ℂ))⁻¹).re = 1 / (1.1 - r) := fun r ↦ by
      have : (σ : ℂ) - (r : ℂ) = ((1.1 - r : ℝ) : ℂ) := by dsimp [σ]; push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, inv_eq_one_div]
    dsimp [x₀, x₁]
    rw [hm₀, hm₁, show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, hsub, hsub]; norm_num
  have hsum_σ₁_nn : 0 ≤ ∑' ρ : simpleRealZeroLData.completedZeroSupport,
      (simpleRealZeroLData.completedZeroMult ρ : ℝ) *
        (((Real.stechkinSigma₁ σ : ℂ) - (ρ : ℂ))⁻¹).re := by
    refine tsum_nonneg fun ρ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
    have hρ := simpleRealZeroLData_props.2.2.2.2.2 (ρ : ℂ)
      (by rw [← hent]; exact (simpleRealZeroLData.mem_completedZeroSupport_iff hM hne).mp ρ.2)
    have hσ₁ : (1 : ℝ) < Real.stechkinSigma₁ σ :=
      (by norm_num [σ] : (1 : ℝ) < σ).trans (Real.lt_stechkinSigma₁ σ)
    rw [Complex.inv_re]; exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  have hre : ρ₀.re = 3 / 4 := by norm_num [ρ₀]
  have him : ρ₀.im = 0 := by norm_num [ρ₀]
  refine ⟨⟨by norm_num [σ], by dsimp only [σ]; linarith [goldenRatio_bounds.1]⟩,
    simpleRealZeroLData_completed_three_fourths, by rw [hre]; norm_num, by rw [him]; norm_num, ?_⟩
  intro hle; rw [hsum_σ, hre, him] at hle
  have hpos_term : 0 ≤ (1 / Real.sqrt 5) * ∑' ρ : simpleRealZeroLData.completedZeroSupport,
      (simpleRealZeroLData.completedZeroMult ρ : ℝ) *
        (((Real.stechkinSigma₁ σ : ℂ) - (ρ : ℂ))⁻¹).re :=
    mul_nonneg (by positivity) hsum_σ₁_nn
  dsimp only [σ] at hle hpos_term
  linarith [show -(1 / ((1.1 : ℝ) - 3 / 4) + 1 / (1.1 - 1 / 4)) >
    -2 * (1.1 - 3 / 4) / ((1.1 - 3 / 4) ^ 2 + 0 ^ 2) + 1.2 by norm_num]

/-! ### Section 3: Lemmas 5.5 and 5.6 ($j_{f, 3}(\sigma, t)$ and $j_{f, 3}(\sigma, 3t)$) -/

private lemma badPrime_term_three_abs_re_le {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {p : ℕ} (hp : p ∈ N.primeFactors)
    {z : ℂ} (hz : 1 < z.re) :
    |(2 * (Real.log p : ℂ) / ((p : ℂ) ^ z * (f.symmPowerCoeff 1 p)⁻¹ - 1)).re| ≤
      2 * Real.log p / ((p : ℝ) ^ (z.re + 1 / 2) - 1) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
  have hnorm_inv : ‖(f.symmPowerCoeff 1 p)⁻¹‖ = (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [norm_inv, norm_symmPowerCoeff_one_prime_of_dvd hN f hχ hpp
      (Nat.dvd_of_mem_primeFactors hp), inv_inv, Real.sqrt_eq_rpow]
  have hnorm_prod : ‖(p : ℂ) ^ z * (f.symmPowerCoeff 1 p)⁻¹‖ = (p : ℝ) ^ (z.re + 1 / 2) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpp.pos, hnorm_inv, Real.rpow_add hp_pos]
  have hden_pos : 0 < (p : ℝ) ^ (z.re + 1 / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hp_gt1 (by linarith))
  have hden_le : (p : ℝ) ^ (z.re + 1 / 2) - 1 ≤ ‖(p : ℂ) ^ z * (f.symmPowerCoeff 1 p)⁻¹ - 1‖ := by
    have htri := norm_sub_norm_le ((p : ℂ) ^ z * (f.symmPowerCoeff 1 p)⁻¹) (1 : ℂ)
    rwa [hnorm_prod, norm_one] at htri
  have hlog_nn : 0 ≤ Real.log p := (Real.log_pos hp_gt1).le
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

private lemma badPrime_stechkin_three_le_ramifiedSumR {N : ℕ} [NeZero N] (hN : Squarefree N)
    {k : ℤ} (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    -(∑ p ∈ N.primeFactors,
        (2 * (Real.log p : ℂ) /
          ((p : ℂ) ^ ((σ : ℂ) + (y : ℂ) * Complex.I) * (f.symmPowerCoeff 1 p)⁻¹ - 1)).re) +
      (1 / Real.sqrt 5) * ∑ p ∈ N.primeFactors,
        (2 * (Real.log p : ℂ) /
          ((p : ℂ) ^ ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I) *
            (f.symmPowerCoeff 1 p)⁻¹ - 1)).re ≤
      ramifiedSumR N σ := by
  have hs_re : 1 < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simp [hσ]
  have hs₁_re : 1 < ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I).re := by
    simpa using hσ.trans (Real.lt_stechkinSigma₁ σ)
  rw [ramifiedSumR_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have h1 := (neg_le_abs _).trans (badPrime_term_three_abs_re_le hN f hχ hp hs_re)
  have h2 := (le_abs_self _).trans (badPrime_term_three_abs_re_le hN f hχ hp hs₁_re)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero] at h1 h2
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 5)
  have hrew : 2 * Real.log p / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
      (1 / Real.sqrt 5) * (2 * Real.log p / ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1)) =
      2 * Real.log p * (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1))) := by
    rw [← one_div_mul_one_div]; ring
  linarith

private lemma stechkinDiff_three_le_base {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    stechkinDiff f 3 σ y ≤
      (5 / 2 : ℝ) * Real.stechkinKappa * Real.log N -
        4 * Real.stechkinKappa * Real.log (2 * Real.pi) +
        3 * ((Complex.digamma ((σ : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re -
          (1 / Real.sqrt 5) *
            (Complex.digamma
              ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re) +
        ((Complex.digamma ((σ : ℂ) + (y : ℂ) * Complex.I + 3 / 2 * ((k : ℂ) - 1))).re -
          (1 / Real.sqrt 5) *
            (Complex.digamma
              ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I +
                3 / 2 * ((k : ℂ) - 1))).re) -
        2 * ((∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
            ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
              (((σ : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
          (1 / Real.sqrt 5) *
            ∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
              ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
                (((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) +
        ramifiedSumR N σ := by
  have hk2 := two_le_of_pos_even_odd hk hkeven
  have hpoint : ∀ u : ℝ, 1 < u →
      -(logDeriv (auxLFunction f 3) ((u : ℂ) + (y : ℂ) * Complex.I)).re =
        (5 / 2 : ℝ) * Real.log N - 4 * Real.log (2 * Real.pi) +
          3 * (Complex.digamma ((u : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re +
          (Complex.digamma ((u : ℂ) + (y : ℂ) * Complex.I + 3 / 2 * ((k : ℂ) - 1))).re -
          2 * ∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
            ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
              (((u : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re -
          ∑' ρ : (f.symmPowerLData 3).completedZeroSupport,
            ((f.symmPowerLData 3).completedZeroMult ρ : ℝ) *
              (((u : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re -
          ∑ p ∈ N.primeFactors,
            (2 * (Real.log p : ℂ) /
              ((p : ℂ) ^ ((u : ℂ) + (y : ℂ) * Complex.I) * (f.symmPowerCoeff 1 p)⁻¹ - 1)).re := by
    intro u hu
    set z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    have hre : 1 < z.re := by simp [z, hu]
    have hfac := congrArg Complex.re (neg_logDeriv_auxLFunction_three hN hk hkeven f hχ hre)
    have hmul2 : ((-2 : ℂ) * logDeriv (lFunction (f.symmPowerLData 1)) z).re =
        (-2 : ℝ) * (logDeriv (lFunction (f.symmPowerLData 1)) z).re := by
      rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    simp only [Complex.neg_re, Complex.sub_re, Complex.re_sum, hmul2] at hfac
    rw [logDeriv_symmPowerLData_one_lFunction_eq_LSeries hk f hχ hre,
      logDeriv_symmPowerLData_lFunction_eq_LSeries hN hk hkeven f hχ (by norm_num : 1 ≤ 3) hre]
      at hfac
    have h1 := f.neg_re_logDeriv_symmPower_one_LSeries_eq_tsum hk hχ hre
    have h3 := f.neg_re_logDeriv_LSeries_symmPowerCoeff_three_eq_tsum hN hk2 hkeven hχ hre
    linarith
  have hz3 := neg_completedZero_stechkin_tsum_le_zero (d := f.symmPowerLData 3) (by simp)
    (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ 3).isSelfDualOffZero
    (f.symmPowerLData_hasMeromorphicContinuation hN hk2 hkeven hχ (by norm_num))
    (f.symmPowerLData_hasFunctionalEquation hN hk2 hkeven hχ (by norm_num))
    (f.symmPowerLData_orderLE hN hk2 hkeven hχ (by norm_num))
    (f.symmPowerLData_zero_mem_strip hN hk2 hkeven hχ (by norm_num)) hσ y
  have hbad := badPrime_stechkin_three_le_ramifiedSumR hN f hχ hσ y
  rw [stechkinDiff_eq_neg_re_sub, hpoint σ hσ,
    hpoint (Real.stechkinSigma₁ σ) (hσ.trans (Real.lt_stechkinSigma₁ σ)), Real.stechkinKappa_def]
  linarith

private lemma symmPower_one_zero_sum_three_mul_le {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β₀ t σ : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ : 1 < σ) :
    -((∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
          ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
            (((σ : ℂ) + ((3 * t : ℝ) : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) *
          ∑' ρ : (f.symmPowerLData 1).completedZeroSupport,
            ((f.symmPowerLData 1).completedZeroMult ρ : ℝ) *
              (((Real.stechkinSigma₁ σ : ℂ) + ((3 * t : ℝ) : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) ≤
      -(σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2) + 1.12361 := by
  set ρ₀ : ℂ := (β₀ : ℂ) + (t : ℂ) * Complex.I
  have hρ₀ : (f.symmPowerLData 1).completed ρ₀ = 0 :=
    (symmPowerLData_one_lFunction_zero_iff_completed_zero hk f hχ (by simp [ρ₀]; linarith)).mp hz
  have hstrip := f.symmPowerLData_one_zero_strip hk hχ ρ₀ hρ₀
  have hiso := symmPower_one_zero_sum_le_neg_single hk f hχ hσ (y := 3 * t) hρ₀
    (by simpa [ρ₀] using hβ)
  have h3t := stechkin_three_t_lemma hσ (z := ρ₀) (by simp [ρ₀]; linarith) hstrip.2
  have him : ρ₀.im = t := by simp [ρ₀]
  rw [him] at h3t
  have hker : Complex.stechkinKernel ((σ : ℂ) + ((3 * t : ℝ) : ℂ) * Complex.I) ρ₀ =
      (σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2) +
        (((σ : ℂ) + ((3 * t : ℝ) : ℂ) * Complex.I - 1 + starRingEnd ℂ ρ₀)⁻¹).re := by
    rw [Complex.stechkinKernel_def, Complex.add_re]
    have heq : (σ : ℂ) + ((3 * t : ℝ) : ℂ) * Complex.I - ρ₀ =
        ((σ - β₀ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by dsimp [ρ₀]; push_cast; ring
    rw [heq, re_inv_ofReal_sub_add_im, show (2 * t) ^ 2 = 4 * t ^ 2 by ring]
  rw [hker] at hiso
  have hneg : -(σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2) =
      -((σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2)) := by ring
  linarith [h3t.1, h3t.2]

private lemma digamma_three_comb_ge {k : ℤ} (hk : 2 ≤ k) {σ t y L₁ L₂ : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (m : ℕ) (hy : y = (m : ℝ) * t) (ht : 1 ≤ |t|)
    (hL₁ : Real.log ((1.059017 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4) ≤ L₁) (hL₁_nn : 0 ≤ L₁)
    (hL₂ : Real.log ((1.559017 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4) ≤ L₂) (hL₂_nn : 0 ≤ L₂) :
    -4 * Real.stechkinKappa * Real.log (2 * Real.pi) +
      3 * ((Complex.digamma ((σ : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re) +
      ((Complex.digamma ((σ : ℂ) + (y : ℂ) * Complex.I + 3 / 2 * ((k : ℂ) - 1))).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I +
              3 / 2 * ((k : ℂ) - 1))).re) ≤
      4 * Real.stechkinKappa * Real.log |t| + 4 * Real.stechkinKappa * Real.log k -
        4 * (0.55278640 : ℝ) * 1.8378770 +
        3 * ((0.55278641 / 2) * L₁ + 1 / (1.4142135 * (1.5 ^ 2 + (m : ℝ) ^ 2))) +
        ((0.55278641 / 2) * L₂ + 1 / (1.4142135 * (2.5 ^ 2 + (m : ℝ) ^ 2))) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 := digamma_stechkin_sharp_ge hσ₁ hσ₂ hkR (a := ((k : ℝ) - 1) / 2)
    (by linarith) (a₀ := 1.5) (by norm_num) (by linarith) (shift_one_ratio_le hk) m ht hL₁ hL₁_nn
  have hd2 := digamma_stechkin_sharp_ge hσ₁ hσ₂ hkR (a := 3 / 2 * ((k : ℝ) - 1))
    (by linarith) (a₀ := 2.5) (by norm_num) (by linarith) (shift_three_ratio_le hk) m ht hL₂ hL₂_nn
  have ha : ∀ u : ℝ, (u : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2 =
      (u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) := fun u ↦ by
    subst hy; push_cast; ring
  have hb : ∀ u : ℝ, (u : ℂ) + (y : ℂ) * Complex.I + 3 / 2 * ((k : ℂ) - 1) =
      (u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + ((3 / 2 * ((k : ℝ) - 1) : ℝ) : ℂ) := fun u ↦ by
    subst hy; push_cast; ring
  rw [ha σ, ha (Real.stechkinSigma₁ σ), hb σ, hb (Real.stechkinSigma₁ σ)]
  linarith [stechkinKappa_mul_log_two_pi_ge]

private lemma digamma_three_comb_lt {k : ℤ} (hk : 2 ≤ k) {σ t y L₁ L₂ : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (m : ℕ) (hy : y = (m : ℝ) * t) (ht : |t| < 1)
    (hL₁ : Real.log ((1.059017 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4) ≤ L₁) (hL₁_nn : 0 ≤ L₁)
    (hL₂ : Real.log ((1.559017 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4) ≤ L₂) (hL₂_nn : 0 ≤ L₂) :
    -4 * Real.stechkinKappa * Real.log (2 * Real.pi) +
      3 * ((Complex.digamma ((σ : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2)).re) +
      ((Complex.digamma ((σ : ℂ) + (y : ℂ) * Complex.I + 3 / 2 * ((k : ℂ) - 1))).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I +
              3 / 2 * ((k : ℂ) - 1))).re) ≤
      4 * Real.stechkinKappa * Real.log k - 4 * (0.55278640 : ℝ) * 1.8378770 +
        3 * ((0.55278641 / 2) * L₁ + 1 / (1.4142135 * 1.5 ^ 2)) +
        ((0.55278641 / 2) * L₂ + 1 / (1.4142135 * 2.5 ^ 2)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 := digamma_stechkin_sharp_lt hσ₁ hσ₂ hkR (a := ((k : ℝ) - 1) / 2)
    (by linarith) (a₀ := 1.5) (by norm_num) (by linarith) (shift_one_ratio_le hk) m ht hL₁ hL₁_nn
  have hd2 := digamma_stechkin_sharp_lt hσ₁ hσ₂ hkR (a := 3 / 2 * ((k : ℝ) - 1))
    (by linarith) (a₀ := 2.5) (by norm_num) (by linarith) (shift_three_ratio_le hk) m ht hL₂ hL₂_nn
  have ha : ∀ u : ℝ, (u : ℂ) + (y : ℂ) * Complex.I + ((k : ℂ) - 1) / 2 =
      (u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) := fun u ↦ by
    subst hy; push_cast; ring
  have hb : ∀ u : ℝ, (u : ℂ) + (y : ℂ) * Complex.I + 3 / 2 * ((k : ℂ) - 1) =
      (u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + ((3 / 2 * ((k : ℝ) - 1) : ℝ) : ℂ) := fun u ↦ by
    subst hy; push_cast; ring
  rw [ha σ, ha (Real.stechkinSigma₁ σ), hb σ, hb (Real.stechkinSigma₁ σ)]
  linarith [stechkinKappa_mul_log_two_pi_ge]

/-- Lemma 5.5 (case `|t| ≥ 1`): explicit Stechkin-difference upper bound on `stechkinDiff f 3 σ t`
for `1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_three_ge_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β₀ t σ : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) (ht : 1 ≤ |t|) :
    stechkinDiff f 3 σ t ≤
      (5 / 2 : ℝ) * Real.stechkinKappa * Real.log N + 4 * Real.stechkinKappa * Real.log |t| +
        4 * Real.stechkinKappa * Real.log k - 2 / (σ - β₀) - 1.9409 + ramifiedSumR N σ := by
  have hbase := stechkinDiff_three_le_base hN hk hkeven f hχ hσ₁ t
  have hzero := symmPower_one_zero_sum_le_neg_inv hk f hχ hz hβ hσ₁
  have hdig := digamma_three_comb_ge (two_le_of_pos_even_odd hk hkeven) hσ₁ hσ₂ 1
    (y := t) (by ring) ht (by simpa using log_c1_m1_le) (by norm_num)
    (by simpa using log_c2_m1_le) (by norm_num)
  have h2 : 2 * (1 / (σ - β₀)) = 2 / (σ - β₀) := by ring
  linarith [show -4 * (0.55278640 : ℝ) * 1.8378770 +
    3 * ((0.55278641 / 2) * 0.31593 + 1 / (1.4142135 * (1.5 ^ 2 + ((1 : ℕ) : ℝ) ^ 2))) +
    ((0.55278641 / 2) * 0.98602719 + 1 / (1.4142135 * (2.5 ^ 2 + ((1 : ℕ) : ℝ) ^ 2))) ≤
    -1.9409 by norm_num]

/-- Lemma 5.5 (case `|t| < 1`): explicit Stechkin-difference upper bound on `stechkinDiff f 3 σ t`
for `1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_three_lt_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β₀ t σ : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) (ht : |t| < 1) :
    stechkinDiff f 3 σ t ≤
      (5 / 2 : ℝ) * Real.stechkinKappa * Real.log N + 4 * Real.stechkinKappa * Real.log k -
        2 / (σ - β₀) - 2.3414 + ramifiedSumR N σ := by
  have hbase := stechkinDiff_three_le_base hN hk hkeven f hχ hσ₁ t
  have hzero := symmPower_one_zero_sum_le_neg_inv hk f hχ hz hβ hσ₁
  have hdig := digamma_three_comb_lt (two_le_of_pos_even_odd hk hkeven) hσ₁ hσ₂ 1
    (y := t) (by ring) ht (by simpa using log_c1_m1_le) (by norm_num)
    (by simpa using log_c2_m1_le) (by norm_num)
  have h2 : 2 * (1 / (σ - β₀)) = 2 / (σ - β₀) := by ring
  linarith [show -4 * (0.55278640 : ℝ) * 1.8378770 +
    3 * ((0.55278641 / 2) * 0.31593 + 1 / (1.4142135 * 1.5 ^ 2)) +
    ((0.55278641 / 2) * 0.98602719 + 1 / (1.4142135 * 2.5 ^ 2)) ≤ -2.3414 by norm_num]

/-- Lemma 5.6 (case `|t| ≥ 1`): explicit Stechkin-difference upper bound on
`stechkinDiff f 3 σ (3 * t)` for `1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_three_three_mul_ge_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {β₀ t σ : ℝ} (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) (ht : 1 ≤ |t|) :
    stechkinDiff f 3 σ (3 * t) ≤
      (5 / 2 : ℝ) * Real.stechkinKappa * Real.log N + 4 * Real.stechkinKappa * Real.log |t| +
        4 * Real.stechkinKappa * Real.log k + 1.20626 + ramifiedSumR N σ := by
  have hbase := stechkinDiff_three_le_base hN hk hkeven f hχ hσ₁ (3 * t)
  have hzero := symmPower_one_zero_sum_three_mul_le hk f hχ hz hβ hσ₁
  have hρ₀ := (symmPowerLData_one_lFunction_zero_iff_completed_zero hk f hχ
    (by simp; linarith)).mp hz
  have hβ1 : β₀ ≤ 1 := by simpa using (f.symmPowerLData_one_zero_strip hk hχ _ hρ₀).2
  have hterm_nn : 0 ≤ (σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have hdig := digamma_three_comb_ge (two_le_of_pos_even_odd hk hkeven) hσ₁ hσ₂ 3
    (y := 3 * t) (by push_cast; ring) ht (by simpa using log_c1_m3_le) (by norm_num)
    (by simpa using log_c2_m3_le) (by norm_num)
  have hneg : -(σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2) =
      -((σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2)) := by ring
  linarith [show -4 * (0.55278640 : ℝ) * 1.8378770 +
    3 * ((0.55278641 / 2) * 1.21537719 + 1 / (1.4142135 * (1.5 ^ 2 + ((3 : ℕ) : ℝ) ^ 2))) +
    ((0.55278641 / 2) * 1.54342438 + 1 / (1.4142135 * (2.5 ^ 2 + ((3 : ℕ) : ℝ) ^ 2))) +
    2 * 1.12361 ≤ 1.20626 by norm_num]

/-- Lemma 5.6 (case `|t| < 1`): explicit Stechkin-difference upper bound on
`stechkinDiff f 3 σ (3 * t)` for `1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_three_three_mul_lt_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {β₀ t σ : ℝ} (hz : lFunction (f.symmPowerLData 1) ((β₀ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β₀) (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) (ht : |t| < 1) :
    stechkinDiff f 3 σ (3 * t) ≤
      (5 / 2 : ℝ) * Real.stechkinKappa * Real.log N + 4 * Real.stechkinKappa * Real.log k -
        2 * (σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2) + 1.03 + ramifiedSumR N σ := by
  have hbase := stechkinDiff_three_le_base hN hk hkeven f hχ hσ₁ (3 * t)
  have hzero := symmPower_one_zero_sum_three_mul_le hk f hχ hz hβ hσ₁
  have hdig := digamma_three_comb_lt (two_le_of_pos_even_odd hk hkeven) hσ₁ hσ₂ 3
    (y := 3 * t) (by push_cast; ring) ht (by simpa using log_c1_m3_le) (by norm_num)
    (by simpa using log_c2_m3_le) (by norm_num)
  have hrew : 2 * (-(σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2)) =
      -(2 * (σ - β₀) / ((σ - β₀) ^ 2 + 4 * t ^ 2)) := by ring
  linarith [show -4 * (0.55278640 : ℝ) * 1.8378770 +
    3 * ((0.55278641 / 2) * 1.21537719 + 1 / (1.4142135 * 1.5 ^ 2)) +
    ((0.55278641 / 2) * 1.54342438 + 1 / (1.4142135 * 2.5 ^ 2)) + 2 * 1.12361 ≤
    1.03 by norm_num]

end Papers.arxiv_2509_20873
