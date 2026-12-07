module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22371.ConcentrationBounds

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Universal Lower Bounds on Centered Gamma Absolute-Deviation Quantiles

Proves the two-regime Zhang–Zhou upper-tail lower bound for `Gamma(k, 1)`, small-deviation
anti-concentration of `|Z_k - 1|` for `Z_k ~ Gamma(k, k)`, and the universal sub-gamma quantile
lower bound on `hillDevV k δ` with explicit constants `gammaLowerC1 = 1 / 90` and
`gammaLowerC2 = √2`.

## Main declarations

* `Papers.«arxiv-2505.22371».gammaLowerC1`, `Papers.«arxiv-2505.22371».gammaLowerC2`,
  `Papers.«arxiv-2505.22371».gammaLowerC1_bounds`, `Papers.«arxiv-2505.22371».gammaLowerC2_bounds`,
  `Papers.«arxiv-2505.22371».gammaLowerC2_sq_div_four`
* `Papers.«arxiv-2505.22371».gammaMeasure_one_add_lt_ge_max`
* `Papers.«arxiv-2505.22371».gammaMeasure_abs_sub_one_gt_inv_ten_sqrt_ge`
* `Papers.«arxiv-2505.22371».gammaLowerBound_le_hillDevV`
* `Papers.«arxiv-2505.22371».exists_gamma_quantile_lower_constants`

## Source correspondence

Corresponds to `arXiv:2505.22371v2` (`Contents2/SecondOrder.tex`
and `Proofs.tex`): `\label{lem:gamma_quantile_lower}` and `\label{sce:proof_gamma_quantile_lower}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_2505_22371

/-- Universal lower-bound prefactor `c₁ = 1 / 90` for the Gamma absolute-deviation quantile. -/
noncomputable def gammaLowerC1 : ℝ := 1 / 90

lemma gammaLowerC1_def : gammaLowerC1 = 1 / 90 := by rfl

/-- Universal logarithmic scale constant `c₂ = √2` for the Gamma absolute-deviation quantile. -/
noncomputable def gammaLowerC2 : ℝ := √2

lemma gammaLowerC2_def : gammaLowerC2 = √2 := by rfl

/-- Range bounds `0 < gammaLowerC1 ≤ 1`. -/
theorem gammaLowerC1_bounds : 0 < gammaLowerC1 ∧ gammaLowerC1 ≤ 1 := by
  rw [gammaLowerC1_def]; constructor <;> norm_num

/-- Range bounds `0 < gammaLowerC2 ≤ 2`. -/
theorem gammaLowerC2_bounds : 0 < gammaLowerC2 ∧ gammaLowerC2 ≤ 2 := by
  rw [gammaLowerC2_def]
  exact ⟨Real.sqrt_pos.mpr (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Exact identity `gammaLowerC2 ^ 2 / 4 = 1 / 2`. -/
theorem gammaLowerC2_sq_div_four : gammaLowerC2 ^ 2 / 4 = 1 / 2 := by
  rw [gammaLowerC2_def, Real.sq_sqrt (by norm_num)]; norm_num

private lemma mono_Ici {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ici a, 0 ≤ f' t) : MonotoneOn f (Set.Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnn t (interior_subset ht))

private lemma anti_Ici {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Ici a, f' t ≤ 0) : AntitoneOn f (Set.Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnp t (interior_subset ht))

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-t)) t :=
  ((hasDerivAt_id' t).neg.exp).congr_deriv (by simp)

private lemma div_one_add_half_le_log_one_add {z : ℝ} (hz : 0 ≤ z) :
    z / (1 + z / 2) ≤ Real.log (1 + z) := by
  have hle := mono_Ici (f := fun t ↦ Real.log (1 + t) - t / (1 + t / 2))
    (f' := fun t ↦ t ^ 2 / (4 * (1 + t) * (1 + t / 2) ^ 2))
    (fun t (ht : 0 ≤ t) ↦ by
      have h1t : (0 : ℝ) < 1 + t := by linarith
      have h1h : (0 : ℝ) < 1 + t / 2 := by linarith
      refine ((((hasDerivAt_id' t).const_add 1).log h1t.ne').sub
        ((hasDerivAt_id' t).div (((hasDerivAt_id' t).div_const 2).const_add 1)
          h1h.ne')).congr_deriv ?_; field_simp [h1t.ne', h1h.ne']; ring)
    (fun t (ht : 0 ≤ t) ↦ by positivity) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hz hz
  dsimp only at hle; rw [add_zero, Real.log_one] at hle; norm_num at hle; linarith

private lemma exp_neg_one_mul_factorial_pred_le {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-1) * (((k - 1).factorial : ℕ) : ℝ) ≤
      √(k : ℝ) * (k : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have hst : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hpow : ((((m + 1 : ℕ) : ℝ)) / Real.exp 1) ^ (m + 1) =
      (((m + 1 : ℕ) : ℝ)) ^ (m + 1) * Real.exp (-(((m + 1 : ℕ) : ℝ))) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg]
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one, Nat.factorial_succ, Nat.cast_mul,
    div_le_iff₀ (by positivity), hpow, Real.sqrt_mul (by norm_num)] at hst
  have hmul' := mul_le_mul_of_nonneg_right hst (Real.exp_pos (-1)).le
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hrhs : Real.exp 1 / √2 * (√2 * √(((m + 1 : ℕ) : ℝ)) *
      ((((m + 1 : ℕ) : ℝ)) ^ (m + 1) * Real.exp (-(((m + 1 : ℕ) : ℝ))))) * Real.exp (-1) =
      (((m + 1 : ℕ) : ℝ)) * (√(((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ)) ^ m *
        Real.exp (-(((m + 1 : ℕ) : ℝ)))) := by
    rw [pow_succ']
    calc Real.exp 1 / √2 * (√2 * √(((m + 1 : ℕ) : ℝ)) * ((((m + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ)) ^ m * Real.exp (-(((m + 1 : ℕ) : ℝ))))) * Real.exp (-1)
        = (Real.exp 1 * Real.exp (-1)) * (√2 / √2) * ((((m + 1 : ℕ) : ℝ)) *
            (√(((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ)) ^ m *
              Real.exp (-(((m + 1 : ℕ) : ℝ))))) := by ring
      _ = _ := by rw [hexp, div_self hsqrt2, one_mul, one_mul]
  exact le_of_mul_le_mul_left (by linarith) hk_pos

/-- Zhang–Zhou two-regime Gamma tail lower bound: for all `1 ≤ k` and `0 < x`,
`(gammaMeasure k 1).real {t | k + x < t} ≥ max (exp (-5) * exp (-3 * x))
(exp (-5) * exp (-x ^ 2 / k))`. -/
theorem gammaMeasure_one_add_lt_ge_max {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    max (Real.exp (-5) * Real.exp (-3 * x)) (Real.exp (-5) * Real.exp (-(x ^ 2 / (k : ℝ)))) ≤
      (gammaMeasure (k : ℝ) 1).real {t : ℝ | (k : ℝ) + x < t} := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hk_pos zero_lt_one
  set a : ℝ := (k : ℝ) + x; set y : ℝ := x + √(k : ℝ); set b : ℝ := (k : ℝ) + y
  have hab : a ≤ b := by dsimp [a, b, y]; linarith [Real.sqrt_nonneg (k : ℝ)]
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let g : ℝ → ℝ := fun t ↦ t ^ (k - 1) * Real.exp (-t) / ((k - 1).factorial : ℝ)
  have hg_anti : ∀ t ∈ Set.Icc a b, g b ≤ g t := fun t ht ↦ by
    dsimp [g]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases eq_or_ne k 1 with rfl | hne1
    · simp only [Nat.sub_self, pow_zero, one_mul]; exact Real.exp_le_exp.mpr (neg_le_neg ht.2)
    · exact anti_Ici (f' := fun u ↦ u ^ (k - 2) * (((k - 1 : ℕ) : ℝ) - u) * Real.exp (-u))
        (fun u _ ↦ by
          refine ((hasDerivAt_pow (k - 1) u).mul (hasDerivAt_exp_neg u)).congr_deriv ?_
          rw [show k - 1 - 1 = k - 2 by omega, show u ^ (k - 1) = u ^ (k - 2) * u by
            rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]]; ring)
        (fun u (hau : a ≤ u) ↦ mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (ha_pos.le.trans hau) _)
            (by rw [Nat.cast_sub hk, Nat.cast_one]; dsimp [a] at hau; linarith))
          (Real.exp_pos _).le) ht.1 hab ht.2
  have hdiff_ge : √(k : ℝ) * g b ≤
      TauCeti.regularizedGamma (k : ℝ) b - TauCeti.regularizedGamma (k : ℝ) a := by
    have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f := fun t ↦ TauCeti.regularizedGamma (k : ℝ) t - g b * t) (by fun_prop)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hdR := TauCeti.hasDerivAt_regularizedGamma hk_pos (ha_pos.trans ht.1)
        have hgeq : t ^ ((k : ℝ) - 1) * Real.exp (-t) / Real.Gamma (k : ℝ) = g t := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
          rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, Real.rpow_natCast,
            Nat.cast_succ, Real.Gamma_nat_eq_factorial]; rfl
        rw [hgeq] at hdR
        exact (hdR.sub (((hasDerivAt_id' t).const_mul (g b)).congr_deriv (mul_one _))
          ).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (hg_anti t (interior_subset ht)))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hba : b - a = √(k : ℝ) := by dsimp [a, b, y]; ring
    nlinarith
  set z : ℝ := y / (k : ℝ)
  have hz_pos : 0 < z := by dsimp [z, y]; positivity
  have hy_eq : y = (k : ℝ) * z := by dsimp [z]; field_simp [hk_pos.ne']
  have hfac_lb : Real.exp (-1) * (1 + z) ^ (k - 1) * Real.exp (-y) ≤ √(k : ℝ) * g b := by
    dsimp [g]
    have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
    rw [show b = (k : ℝ) * (1 + z) by dsimp [b]; rw [hy_eq]; ring, mul_pow,
      show Real.exp (-((k : ℝ) * (1 + z))) = Real.exp (-(k : ℝ)) * Real.exp (-y) by
        rw [← Real.exp_add, hy_eq]; congr 1; ring, mul_div_assoc', le_div_iff₀ hfac_pos]
    calc Real.exp (-1) * (1 + z) ^ (k - 1) * Real.exp (-y) * ((k - 1).factorial : ℝ)
        = (Real.exp (-1) * ((k - 1).factorial : ℝ)) * ((1 + z) ^ (k - 1) * Real.exp (-y)) := by ring
      _ ≤ (√(k : ℝ) * (k : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ))) *
            ((1 + z) ^ (k - 1) * Real.exp (-y)) :=
          mul_le_mul_of_nonneg_right (exp_neg_one_mul_factorial_pred_le hk) (by positivity)
      _ = _ := by ring
  have hexp_z : Real.exp (-1 - (2 * z + (k : ℝ) * z ^ 2) / (2 + z)) ≤
      Real.exp (-1) * (1 + z) ^ (k - 1) * Real.exp (-y) := by
    rw [← Real.rpow_natCast (1 + z), Real.rpow_def_of_pos (by linarith), Nat.cast_sub hk,
      Nat.cast_one, mul_comm, ← Real.exp_add, ← Real.exp_add, hy_eq]
    refine Real.exp_le_exp.mpr ?_
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog := mul_le_mul_of_nonneg_left (div_one_add_half_le_log_one_add hz_pos.le)
      (by linarith : 0 ≤ (k : ℝ) - 1)
    have halg : -1 + ((k : ℝ) - 1) * (z / (1 + z / 2)) + -((k : ℝ) * z) =
        -1 - (2 * z + (k : ℝ) * z ^ 2) / (2 + z) := by
      field_simp [(by positivity : (1 + z / 2) ≠ 0), (by positivity : (2 + z) ≠ 0)]; ring
    rw [mul_comm (Real.log (1 + z)), mul_comm z 2]; linarith
  have hmeas_Ioc : (gammaMeasure (k : ℝ) 1).real (Set.Ioc a b) =
      TauCeti.regularizedGamma (k : ℝ) b - TauCeti.regularizedGamma (k : ℝ) a := by
    rw [TauCeti.Probability.measureReal_Ioc_gammaMeasure hk_pos zero_lt_one hab, one_mul, one_mul]
  have htail_ge : Real.exp (-1 - (2 * z + (k : ℝ) * z ^ 2) / (2 + z)) ≤
      (gammaMeasure (k : ℝ) 1).real {t : ℝ | (k : ℝ) + x < t} :=
    hexp_z.trans (hfac_lb.trans (hdiff_ge.trans (hmeas_Ioc ▸ measureReal_mono fun _ ht ↦ ht.1)))
  have h2z : 2 * z / (2 + z) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsplit : (2 * z + (k : ℝ) * z ^ 2) / (2 + z) =
      2 * z / (2 + z) + (k : ℝ) * z ^ 2 / (2 + z) := add_div _ _ _
  have hquad_exp : -4 - x ^ 2 / (k : ℝ) ≤ -1 - (2 * z + (k : ℝ) * z ^ 2) / (2 + z) := by
    have h1 : (k : ℝ) * z ^ 2 / (2 + z) ≤ (x + √(k : ℝ)) ^ 2 / (2 * (k : ℝ)) :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith : (2 : ℝ) ≤ 2 + z)
        ).trans_eq (by dsimp [z, y]; field_simp [hk_pos.ne'])
    have hsq_sum : (x + √(k : ℝ)) ^ 2 ≤ 2 * x ^ 2 + 2 * (k : ℝ) := by
      nlinarith [sq_nonneg (x - √(k : ℝ)), Real.sq_sqrt hk_pos.le]
    have h2 : (x + √(k : ℝ)) ^ 2 / (2 * (k : ℝ)) ≤ x ^ 2 / (k : ℝ) + 1 :=
      (div_le_div_of_nonneg_right hsq_sum (by positivity)).trans_eq (by field_simp [hk_pos.ne'])
    linarith
  have hlin_exp : -5 - 3 * x ≤ -1 - (2 * z + (k : ℝ) * z ^ 2) / (2 + z) := by
    rcases le_or_gt x (3 * (k : ℝ)) with hx_le | hx_gt
    · have : x ^ 2 / (k : ℝ) ≤ 3 * x := by rw [div_le_iff₀ hk_pos]; nlinarith
      linarith
    · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hsqrt_le : √(k : ℝ) ≤ (k : ℝ) := Real.sqrt_le_iff.mpr ⟨hk_pos.le, by nlinarith⟩
      have hkz_le : (k : ℝ) * z ^ 2 / (2 + z) ≤ 2 * x :=
        ((div_le_div_of_nonneg_left (by positivity) hz_pos (by linarith : z ≤ 2 + z)).trans_eq
          (by rw [show (k : ℝ) * z ^ 2 / z = (k : ℝ) * z by field_simp [hz_pos.ne'], ← hy_eq])
          ).trans (by linarith)
      linarith
  refine max_le ?_ ?_
  · rw [← Real.exp_add, show (-5 : ℝ) + -3 * x = -5 - 3 * x by ring]
    exact (Real.exp_le_exp.mpr hlin_exp).trans htail_ge
  · rw [← Real.exp_add, show (-5 : ℝ) + -(x ^ 2 / (k : ℝ)) = -5 - x ^ 2 / (k : ℝ) by ring]
    exact (Real.exp_le_exp.mpr (by linarith)).trans htail_ge

private lemma gammaPDFReal_le_inv_sqrt {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    gammaPDFReal (k : ℝ) 1 t ≤ 1 / √(k : ℝ) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [gammaPDFReal, ite_eq_right (not_le.mpr ht)]; positivity
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hk ht, one_pow, one_mul]
  rcases eq_or_ne k 1 with rfl | hne1
  · simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
      Real.sqrt_one, one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    rw [show m + 2 - 1 = m + 1 by omega]
    set M : ℝ := ((m + 1 : ℕ) : ℝ)
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hM_ge1 : 1 ≤ M := by dsimp [M]; exact_mod_cast Nat.succ_pos m
    have hmode : t ^ (m + 1) * Real.exp (-t) ≤ M ^ (m + 1) * Real.exp (-M) := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
          zero_pow, zero_mul]; positivity
      · have hpow := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (t / M - 1)] : t / M ≤ Real.exp (t / M - 1)) (m + 1)
        rw [div_pow, ← Real.exp_nat_mul,
          show ((m + 1 : ℕ) : ℝ) * (t / M - 1) = t - M by
            change M * (t / M - 1) = t - M; field_simp [hM_pos.ne']] at hpow
        calc t ^ (m + 1) * Real.exp (-t)
            ≤ Real.exp (t - M) * M ^ (m + 1) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hM_pos _)).mp hpow)
                (Real.exp_pos _).le
          _ = M ^ (m + 1) * (Real.exp (t - M) * Real.exp (-t)) := by ring
          _ = M ^ (m + 1) * Real.exp (-M) := by rw [← Real.exp_add]; congr 2; ring
    have hfac : M ^ (m + 1) * Real.exp (-M) * √(M + 1) ≤ (((m + 1).factorial : ℕ) : ℝ) := by
      have hsq : √(M + 1) ≤ √(2 * Real.pi * M) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
      calc M ^ (m + 1) * Real.exp (-M) * √(M + 1)
          ≤ √(2 * Real.pi * M) * (M ^ (m + 1) * Real.exp (-M)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = √(2 * Real.pi * M) * (M / Real.exp 1) ^ (m + 1) := by
            rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg]
        _ ≤ (((m + 1).factorial : ℕ) : ℝ) := Stirling.le_factorial_stirling (m + 1)
    rw [show (((m + 2 : ℕ) : ℝ)) = M + 1 by dsimp [M]; push_cast; ring,
      show 1 / (((m + 1).factorial : ℕ) : ℝ) * t ^ (m + 1) * Real.exp (-t) =
        (t ^ (m + 1) * Real.exp (-t)) / (((m + 1).factorial : ℕ) : ℝ) by ring,
      div_le_iff₀ (by positivity)]
    calc t ^ (m + 1) * Real.exp (-t) ≤ M ^ (m + 1) * Real.exp (-M) := hmode
      _ = (1 / √(M + 1)) * (M ^ (m + 1) * Real.exp (-M) * √(M + 1)) := by
          field_simp [(by positivity : √(M + 1) ≠ 0)]
      _ ≤ (1 / √(M + 1)) * (((m + 1).factorial : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)

private lemma cdf_gammaAbsDevLaw_inv_ten_sqrt_le {k : ℕ} (hk : 1 ≤ k) :
    cdf (gammaAbsDevLaw k) (1 / (10 * √(k : ℝ))) ≤ 1 / 5 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrt_le : √(k : ℝ) ≤ (k : ℝ) := Real.sqrt_le_iff.mpr ⟨hk_pos.le, by nlinarith⟩
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) (k : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hk_pos zero_lt_one
  set a : ℝ := (k : ℝ) - √(k : ℝ) / 10; set b : ℝ := (k : ℝ) + √(k : ℝ) / 10
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hscale : (gammaMeasure (k : ℝ) (k : ℝ)).map ((k : ℝ) * ·) = gammaMeasure (k : ℝ) 1 := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul hk_pos, div_self hk_pos.ne']
  have hpre : ((k : ℝ) * ·) ⁻¹' Set.Icc a b = {z : ℝ | |z - 1| ≤ 1 / (10 * √(k : ℝ))} := by
    ext z
    have hdiv : √(k : ℝ) / 10 / (k : ℝ) = 1 / (10 * √(k : ℝ)) := by
      have hsq : (√(k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      field_simp [hk_pos.ne', hsqrt_pos.ne']; linarith
    have habs_k : |(k : ℝ) * z - (k : ℝ)| = (k : ℝ) * |z - 1| := by
      rw [show (k : ℝ) * z - (k : ℝ) = (k : ℝ) * (z - 1) by ring, abs_mul, abs_of_pos hk_pos]
    have hIcc : (k : ℝ) * z ∈ Set.Icc a b ↔ |(k : ℝ) * z - (k : ℝ)| ≤ √(k : ℝ) / 10 := by
      simp only [Set.mem_Icc, abs_le]; dsimp [a, b]
      constructor <;> intro h <;> constructor <;> linarith
    simp only [Set.mem_preimage, hIcc, habs_k, Set.mem_ofPred_eq, ← le_div_iff₀' hk_pos, hdiv]
  rw [cdf_gammaAbsDevLaw_eq_measureReal hk, ← hpre,
    ← map_measureReal_apply (measurable_const_mul (k : ℝ)) measurableSet_Icc, hscale,
    ← measureReal_congr (Ioc_ae_eq_Icc (a := a) (b := b)),
    TauCeti.Probability.measureReal_Ioc_gammaMeasure hk_pos zero_lt_one hab, one_mul, one_mul]
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f := fun t ↦ (1 / √(k : ℝ)) * t - TauCeti.regularizedGamma (k : ℝ) t) (by fun_prop)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := ha_pos.trans ht.1
      have hdR := TauCeti.hasDerivAt_regularizedGamma hk_pos ht_pos
      rw [show t ^ ((k : ℝ) - 1) * Real.exp (-t) / Real.Gamma (k : ℝ) = gammaPDFReal (k : ℝ) 1 t by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht_pos.le, one_rpow, one_mul]; ring] at hdR
      exact ((((hasDerivAt_id' t).const_mul (1 / √(k : ℝ))).congr_deriv (mul_one _)).sub
        hdR).hasDerivWithinAt)
    (fun t _ ↦ sub_nonneg.mpr (gammaPDFReal_le_inv_sqrt hk t)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hwidth : (1 / √(k : ℝ)) * (b - a) = 1 / 5 := by
    dsimp [a, b]; field_simp [hsqrt_pos.ne']; ring
  linarith

/-- Small-deviation anti-concentration for centered Gamma averages: for all `1 ≤ k`,
`(gammaMeasure k k).real {z | 1 / (10 * √k) < |z - 1|} ≥ 4 / 5`. -/
theorem gammaMeasure_abs_sub_one_gt_inv_ten_sqrt_ge {k : ℕ} (hk : 1 ≤ k) :
    4 / 5 ≤ (gammaMeasure (k : ℝ) (k : ℝ)).real {z : ℝ | 1 / (10 * √(k : ℝ)) < |z - 1|} := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) (k : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  have hmeas_le : MeasurableSet {z : ℝ | |z - 1| ≤ 1 / (10 * √(k : ℝ))} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
      measurable_const
  have hcompl : {z : ℝ | 1 / (10 * √(k : ℝ)) < |z - 1|} =
      {z : ℝ | |z - 1| ≤ 1 / (10 * √(k : ℝ))}ᶜ := by ext z; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas_le, ← cdf_gammaAbsDevLaw_eq_measureReal hk]
  linarith [cdf_gammaAbsDevLaw_inv_ten_sqrt_le hk]

/-- Universal sub-gamma quantile lower bound on `hillDevV k δ`: for all `1 ≤ k` and `0 < δ`,
`gammaLowerC1 * (√((max 0 (log (gammaLowerC2 / δ))) / k) + log (gammaLowerC2 / δ) / k) ≤
hillDevV k δ`. -/
theorem gammaLowerBound_le_hillDevV {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    gammaLowerC1 * (√((max 0 (Real.log (gammaLowerC2 / δ))) / (k : ℝ)) +
      Real.log (gammaLowerC2 / δ) / (k : ℝ)) ≤ hillDevV k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrt_le_k : √(k : ℝ) ≤ (k : ℝ) := Real.sqrt_le_iff.mpr ⟨hk_pos.le, by nlinarith⟩
  rw [gammaLowerC1_def, gammaLowerC2_def]
  rcases le_or_gt (√2) δ with hδ_ge | hδ_lt
  · have hlog_np : Real.log (√2 / δ) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one hδ).mpr hδ_ge)
    rw [max_eq_left hlog_np, zero_div, Real.sqrt_zero, zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg hlog_np hk_pos.le)).trans (hillDevV_nonneg hk δ)
  · set L : ℝ := Real.log (√2 / δ)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ).mpr hδ_lt)
    rw [max_eq_right hL_pos.le]
    rcases lt_or_ge (2 * Real.exp (-6)) δ with hδ_mid | hδ_small
    · have hsqrt2_lt : √2 < 8 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hv_ge : 1 / (10 * √(k : ℝ)) ≤ hillDevV k δ := by
        rw [hillDevV_def, gammaAbsDevQuantile_def]
        exact ((Measure.lt_quantile_iff (gammaAbsDevLaw k) (by linarith) (by linarith)).mpr
          ((cdf_gammaAbsDevLaw_inv_ten_sqrt_le hk).trans_lt (by linarith))).le
      have hL_lt6 : L < 6 := (Real.log_lt_log (by positivity) (by
        calc √2 / δ < 2 / δ := div_lt_div_of_pos_right (by linarith) hδ
          _ < 2 / (2 * Real.exp (-6)) := div_lt_div_of_pos_left zero_lt_two (by positivity) hδ_mid
          _ = Real.exp 6 := by
            rw [div_mul_eq_div_div, div_self two_ne_zero, one_div, ← Real.exp_neg, neg_neg])
        ).trans_eq (Real.log_exp 6)
      have h1 : √(L / (k : ℝ)) ≤ 3 / √(k : ℝ) := by
        rw [Real.sqrt_div hL_pos.le]
        exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
          hsqrt_pos.le
      have h2 : L / (k : ℝ) ≤ 6 / √(k : ℝ) :=
        (div_le_div_of_nonneg_left hL_pos.le hsqrt_pos hsqrt_le_k).trans
          (div_le_div_of_nonneg_right hL_lt6.le hsqrt_pos.le)
      calc (1 / 90) * (√(L / (k : ℝ)) + L / (k : ℝ))
          ≤ (1 / 90) * (3 / √(k : ℝ) + 6 / √(k : ℝ)) := by gcongr
        _ = 1 / (10 * √(k : ℝ)) := by ring
        _ ≤ hillDevV k δ := hv_ge
    · set c : ℝ := Real.exp (-5); have hc_pos : 0 < c := Real.exp_pos _
      set L₂ : ℝ := Real.log (2 * c / δ)
      have hL₂_ge1 : 1 ≤ L₂ := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ hδ).mpr ((mul_le_mul_of_nonneg_left hδ_small (Real.exp_pos _).le).trans_eq
          (by dsimp [c]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring))))
      have hL_le6 : L ≤ 6 * L₂ := by
        have hprod : √2 / δ ≤ Real.exp 5 * (2 * c / δ) :=
          (div_le_div_of_nonneg_right
            (Real.sqrt_le_iff.mpr ⟨show (0 : ℝ) ≤ 2 by norm_num, by norm_num⟩)
            hδ.le).trans_eq (by dsimp [c]; rw [← mul_div_assoc, mul_left_comm, ← Real.exp_add,
              add_neg_cancel, Real.exp_zero, mul_one])
        have hlog_le : L ≤ 5 + L₂ := (Real.log_le_log (by positivity) hprod).trans_eq
          (by rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp])
        linarith
      set v : ℝ := hillDevV k δ; have hv_nn : 0 ≤ v := hillDevV_nonneg hk δ
      have hδ_lt1 : δ < 1 := by
        have h6 : (2 : ℝ) < Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
        have : 2 * Real.exp (-6) < 1 := by
          rw [Real.exp_neg]; exact (mul_inv_lt_iff₀ (Real.exp_pos 6)).mpr (by linarith)
        linarith
      have hcdf_v : 1 - δ / 2 ≤ cdf (gammaAbsDevLaw k) v := by
        dsimp [v]; rw [hillDevV_def, gammaAbsDevQuantile_def]
        exact Measure.le_cdf_quantile (gammaAbsDevLaw k) (by linarith)
      have hv_pos : 0 < v := lt_of_le_of_ne hv_nn fun h0 ↦ by
        rw [← h0, cdf_gammaAbsDevLaw_of_nonpos hk le_rfl] at hcdf_v; linarith
      let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) (k : ℝ)) :=
        isProbabilityMeasure_gammaMeasure hk_pos hk_pos
      let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) 1) :=
        isProbabilityMeasure_gammaMeasure hk_pos zero_lt_one
      have htail_v : (gammaMeasure (k : ℝ) (k : ℝ)).real {z : ℝ | v < |z - 1|} ≤ δ / 2 := by
        have hmeas_le : MeasurableSet {z : ℝ | |z - 1| ≤ v} :=
          measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
            measurable_const
        have hcompl : {z : ℝ | v < |z - 1|} = {z : ℝ | |z - 1| ≤ v}ᶜ := by ext z; simp [not_le]
        rw [hcompl, probReal_compl_eq_one_sub hmeas_le, ← cdf_gammaAbsDevLaw_eq_measureReal hk]
        linarith
      have hzz : max (c * Real.exp (-3 * ((k : ℝ) * v)))
          (c * Real.exp (-(((k : ℝ) * v) ^ 2 / (k : ℝ)))) ≤ c * Real.exp (-L₂) := by
        rw [show c * Real.exp (-L₂) = δ / 2 by
          dsimp [L₂]; rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp [hδ.ne', hc_pos.ne']]
        refine (gammaMeasure_one_add_lt_ge_max hk (mul_pos hk_pos hv_pos)).trans ?_
        have hscale : (gammaMeasure (k : ℝ) (k : ℝ)).map ((k : ℝ) * ·) = gammaMeasure (k : ℝ) 1 :=
          by rw [TauCeti.Probability.gammaMeasure_map_const_mul hk_pos, div_self hk_pos.ne']
        change (gammaMeasure (k : ℝ) 1).real (Set.Ioi ((k : ℝ) + (k : ℝ) * v)) ≤ δ / 2
        rw [← hscale, map_measureReal_apply (measurable_const_mul (k : ℝ)) measurableSet_Ioi]
        refine (measureReal_mono fun z hz ↦ ?_).trans htail_v
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq] at hz ⊢
        exact ((mul_lt_mul_iff_right₀ hk_pos).mp (by linarith : (k : ℝ) * v < (k : ℝ) * (z - 1))
          ).trans_le (le_abs_self _)
      have hv_lin : L₂ / (3 * (k : ℝ)) ≤ v := by
        have h1 := Real.exp_le_exp.mp (le_of_mul_le_mul_left ((le_max_left _ _).trans hzz) hc_pos)
        rw [div_le_iff₀ (by positivity)]; linarith
      have hv_quad : √(L₂ / (k : ℝ)) ≤ v := by
        have h1 := Real.exp_le_exp.mp (le_of_mul_le_mul_left ((le_max_right _ _).trans hzz) hc_pos)
        have : ((k : ℝ) * v) ^ 2 / (k : ℝ) = (k : ℝ) * v ^ 2 := by field_simp [hk_pos.ne']
        exact Real.sqrt_le_iff.mpr ⟨hv_nn, by rw [div_le_iff₀ hk_pos]; linarith⟩
      have hsqrt_cmp : √(L / (k : ℝ)) ≤ 3 * √(L₂ / (k : ℝ)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [mul_pow, Real.sq_sqrt (by positivity),
            show (3 : ℝ) ^ 2 * (L₂ / (k : ℝ)) = 9 * L₂ / (k : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hk_pos.le⟩
      have hlin_cmp : L / (k : ℝ) ≤ 18 * (L₂ / (3 * (k : ℝ))) :=
        (div_le_div_of_nonneg_right hL_le6 hk_pos.le).trans_eq (by ring)
      linarith

/-- Existential formulation of the universal Gamma absolute-deviation quantile lower bound: there
exist universal constants `0 < c₁ ≤ 1` and `0 < c₂ ≤ 2` such that for all `k ≥ 1` and `δ > 0`,
`c₁ * (√((max 0 (log (c₂ / δ))) / k) + log (c₂ / δ) / k) ≤ hillDevV k δ`. -/
theorem exists_gamma_quantile_lower_constants :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₂ ∧ c₂ ≤ 2 ∧
      ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ →
        c₁ * (√((max 0 (Real.log (c₂ / δ))) / (k : ℝ)) + Real.log (c₂ / δ) / (k : ℝ)) ≤
          hillDevV k δ :=
  ⟨gammaLowerC1, gammaLowerC2, gammaLowerC1_bounds.1, gammaLowerC1_bounds.2,
    gammaLowerC2_bounds.1, gammaLowerC2_bounds.2,
    fun _ hk _ hδ ↦ gammaLowerBound_le_hillDevV hk hδ⟩

end Papers.arxiv_2505_22371
